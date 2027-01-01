{-# LANGUAGE OverloadedStrings #-}
module Corpus (Poem (..), poems, name, readPoem, folder, books) where

import Data.Char (toLower)
import Data.List (find)
import System.IO.Unsafe (unsafePerformIO)
import qualified Data.Text as T
import qualified Data.Text.IO as T

data Poem = Iliad | Odyssey
  deriving (Eq, Show, Enum, Bounded)

poems :: [Poem]
poems = [minBound ..]

name :: Poem -> String
name = map toLower . show

readPoem :: String -> Maybe Poem
readPoem s = find ((== s) . name) poems

folder :: Poem -> FilePath
folder poem = "artifacts/" <> name poem

books :: Poem -> [[(Int, [[String]])]]
books poem = map (readBook poem) [1 .. 24]

readBook :: Poem -> Int -> [(Int, [[String]])]
readBook poem b = unsafePerformIO $
  filter (not . null . snd) . zip [1 ..]
    . map (map (map T.unpack . T.splitOn "-") . T.words) . T.lines
    <$> T.readFile (folder poem <> "/syllabified/" <> show b <> ".txt")
{-# NOINLINE readBook #-}
