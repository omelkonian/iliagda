module Main where

import Prelude hiding (Word)
import Data.Char (isAlpha, toLower)
import Data.List (inits, tails)
import System.Environment (getArgs)
import System.IO

type Syllable = String
type Word     = String

vowel :: Char -> Bool
vowel c = isAlpha c && toLower c `notElem` "βγδζθκλμνξπρῤῥσςτφχψ"

diphthong :: String -> Bool
diphthong (a : b : _) = toLower a `elem` "αεου"  && b `elem` "ιίὶῖἰἱἴἵἲἳἶἷ"
                     || toLower a `elem` "αεηοω" && b `elem` "υύὺῦὐὑὔὕὒὓὖὗ"
diphthong _           = False

wordInitial :: [String]
wordInitial = words
  "βδ βλ βρ γδ γλ γν γρ δμ δν δρ θλ θν θρ κλ κν κρ κτ μν πλ πν πρ πτ \
  \σβ σθ σκ σμ σπ στ σφ σχ τλ τμ τρ φθ φλ φρ χθ χλ χν χρ σκλ σπλ στρ"

splitCluster :: String -> (String, String)
splitCluster c = head [s | s@(_, onset) <- zip (inits c) (tails c), begins onset]
  where begins onset = length onset <= 1 || map toLower onset `elem` wordInitial

syllables :: Word -> [Syllable]
syllables w
  | null rest = [w]
  | otherwise = (onset <> nucleus <> coda) : syllables (onset' <> rest)
  where
  (onset, vowels)  = break vowel w
  (nucleus, after) = splitAt (if diphthong vowels then 2 else 1) vowels
  (cluster, rest)  = break vowel after
  (coda, onset')   = splitCluster cluster

joinElided :: [Word] -> [Word]
joinElided (w : w' : ws) | not (any vowel w) = joinElided ((w <> w') : ws)
joinElided (w : ws) = w : joinElided ws
joinElided []       = []

syllabify :: String -> String
syllabify = unwords . map (hyphenate . syllables) . joinElided . words . map blank
  where
  blank c   = if c `elem` ",.;·—" then ' ' else c
  hyphenate = foldr1 (\s s' -> s <> "-" <> s')

main :: IO ()
main = do
  [poem] <- getArgs
  mapM_ (book ("artifacts/" <> poem)) [1 .. 24 :: Int]
  where
  book dir n = do
    verses <- lines <$> readUtf8 (dir <> "/raw/book_" <> show n <> ".txt")
    writeUtf8 (dir <> "/syllabified/" <> show n <> ".txt") $ unlines (map syllabify verses)
  readUtf8 path = do
    h <- openFile path ReadMode
    hSetEncoding h utf8
    hGetContents h
  writeUtf8 path s = withFile path WriteMode $ \h -> hSetEncoding h utf8 >> hPutStr h s
