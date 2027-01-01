{-# LANGUAGE LambdaCase, ViewPatterns, BlockArguments #-}
module Main where

import Prelude hiding (Word)
import System.Environment (getArgs)
import System.IO
import System.CPUTime
import Control.Monad (forM, forM_, when)
import Data.Char (isDigit)
import Data.List (sort)
import Data.Maybe (fromMaybe)
import Data.List.Split (splitOn)
import Text.Printf (printf, hPrintf)
import qualified Data.Text as T
import qualified Data.Text.IO as T

import System.Directory (createDirectoryIfMissing)

import qualified MAlonzo.Code.Iliagda.ToHaskell as AGDA
import Explanation (Explanation (..), Fact (..), ruleName, ruleNames)
import Explanation.ToText
import Explanation.ToJson (verseJson, bookJson)
import Explanation.Check
import Corpus (Poem, readPoem, folder, books)

type Letter   = Char
type Syllable = String
type Word     = [Syllable]
type Verse    = [Word]
type Book     = [(Int, Verse)]

-- ** indexing books & verses

data VerseIndex = Int :.: Int

instance Show VerseIndex where
  show (b :.: v) = show b <> "." <> show v

readVerseIndex :: String -> VerseIndex
readVerseIndex s
  | (b,'.':v) <- break (== '.') s
  = read b :.: read v
  | otherwise
  = error "Input verse in `BOOK.VERSE` format."

getVerse :: Poem -> VerseIndex -> Verse
getVerse poem i@(b :.: v) = fromMaybe missing (lookup v (books poem !! (b - 1)))
  where missing = error ("No verse " <> show i <> " in the text.")

allIndices :: Poem -> [VerseIndex]
allIndices poem = [b :.: v | (b, vs) <- zip [1 ..] (books poem), (v, _) <- vs]

-- ** computing derivations

type Derivations = [[T.Text]]

derivations :: Verse -> Derivations
derivations = AGDA.checkVerseMin

showDerivations :: Verse -> Derivations -> T.Text
showDerivations v (concat -> ds)
  | null ds   = T.pack "∅\n" <> AGDA.debugVerse v
  | otherwise = T.unlines $ map (<> T.pack "\n") ds

reportDerivations :: [Int] -> String
reportDerivations ns
  | null ns   = "×"
  | otherwise = "✓ " <> show ns

reportStats :: [[Int]] -> String
reportStats nss = unlines (byFeet ++ [""] ++ bySpurious)
  where
  byFeet = let fs = map length nss in
    flip map [0..maximum fs] $ \f ->
     show f <> "-meter derivations: " <> show (length $ filter (== f) fs)
  bySpurious = let ns = concat nss in
    flip map [1..maximum ns] $ \n ->
     show n <> "-parse derivations: " <> show (length $ filter (== n) ns)

-- ** USAGE **
--
-- <POEM> is either `iliad` or `odyssey`.
--
-- Write the explanations and coverage of a book (or of all books) to artifacts/<POEM>/:
--    $ iliagda <POEM> [BOOK]
--
-- Check a single verse from one of the books:
--    $ iliagda <POEM> <BOOK>.<VERSE>
--
-- Explain a single verse from one of the books, or a given one:
--    $ iliagda <POEM> --explain <BOOK>.<VERSE>
--    $ iliagda --explain sy₁-sy₂-...-syₙ <WORD₂> ... <WORDₘ>
--
-- Check the Explanation invariants over a book (or a whole poem):
--    $ iliagda <POEM> --check [BOOK]
--
-- Check a single given verse (syllables separated by '-'):
--    $ iliagda sy₁-sy₂-...-syₙ <WORD₂> ... <WORDₘ>
--
main :: IO ()
main = getArgs >>= \case
  (readPoem -> Just poem) : as -> onPoem poem as
  "--explain" : as -> explainVerse (map (splitOn "-") as)
  as -> checkVerse (map (splitOn "-") as)
 where
  onPoem :: Poem -> [String] -> IO ()
  onPoem poem = \case
    [] -> mapM_ (emitBook poem) [1 .. length (books poem)]
    ["--explain", s] -> explainVerse =<< readVerse poem s
    ["--check"] -> checkAll poem (allIndices poem)
    ["--check", b] -> checkAll poem [i | i@(b' :.: _) <- allIndices poem, b' == read b]
    [s] | all isDigit s -> emitBook poem (read s)
        | otherwise -> checkVerse =<< readVerse poem s
    _ -> error "Too many arguments."

  checkAll :: Poem -> [VerseIndex] -> IO ()
  checkAll poem ixs = do
    fired <- fmap concat $ forM ixs $ \i -> do
      let ds = AGDA.explainVerse (getVerse poem i)
      fmap concat $ forM ds $ \d@(Explanation _ _ _ _ fs) -> do
        mapM_ (\v -> T.putStrLn (T.pack (show i <> ": ") <> v)) (violations d)
        return [ruleName r | Fact _ r _ _ <- fs]
    putStrLn "--------------------------------"
    forM_ ruleNames $ \r ->
      putStrLn $ T.unpack r <> ": " <> case length (filter (== r) fired) of
        0 -> "NEVER FIRED"
        k -> show k

  emitBook :: Poem -> Int -> IO ()
  emitBook poem b = do
    createDirectoryIfMissing True (folder poem <> "/explanations")
    createDirectoryIfMissing True (folder poem <> "/coverage")
    start <- getCPUTime
    cov <- openFile (folder poem <> "/coverage/" <> show b <> ".txt") WriteMode
    hSetEncoding cov utf8
    vs <- forM (books poem !! (b - 1)) $ \(n, v) -> do
      let es  = AGDA.explainVerse v
          ns  = [fromInteger p | Explanation p _ _ _ _ <- es]
          t   = verseJson n es
          bad = concatMap violations es
          fired = [ruleName r | Explanation _ _ _ _ fs <- es, Fact _ r _ _ <- fs]
      T.length t `seq` hPutStrLn cov (show b <> "." <> show n <> ": " <> reportDerivations ns)
      mapM_ (\m -> T.hPutStrLn stderr (T.pack (show b <> "." <> show n <> ": ") <> m)) bad
      hFlush cov
      return (t, ns, length bad, fired)
    let path = folder poem <> "/explanations/" <> show b <> ".json"
        vio  = sum [x | (_, _, x, _) <- vs]
        fired = concat [x | (_, _, _, x) <- vs]
        nss  = [x | (_, x, _, _) <- vs]
    T.writeFile path (bookJson b [t | (t, _, _, _) <- vs])
    end <- getCPUTime
    hPrintf cov ("\n** STATS **\n\n" <> "wrote %s: %d verses, %d unscanned, %d violations, %0.1f sec\n")
      path (length vs) (length [() | (_, x, _, _) <- vs, null x]) vio
      ((fromIntegral (end - start) / 10 ^ (12 :: Int)) :: Double)
    hPutStrLn cov (reportStats nss)
    forM_ ruleNames $ \r ->
      hPutStrLn cov $ "  " <> T.unpack r <> ": " <> case length (filter (== r) fired) of
        0 -> "NEVER FIRED"
        k -> show k
    hClose cov

  readVerse :: Poem -> String -> IO Verse
  readVerse poem s = do
    let i = readVerseIndex s
    putStrLn $ "\nv" <> show i <> ")\n"
    return $ getVerse poem i

  explainVerse :: Verse -> IO ()
  explainVerse v = case AGDA.explainVerse v of
    [] -> putStrLn "∅"
    ds -> sequence_
      [ do putStrLn ("  derivation " <> show i <> " of " <> show (length ds))
           T.putStrLn (printExplanations d)
      | (i, d) <- zip [1 :: Int ..] ds ]

  checkVerse :: Verse -> IO ()
  checkVerse v = do
    let ds = AGDA.checkVerseMin v
    T.putStrLn $ showDerivations v ds
