{-# OPTIONS --safe #-}
module Iliagda.Lexicon where

open import Iliagda.Init
open import Iliagda.Morphology
open import Iliagda.Prosody.Core
open import Iliagda.Dec.Core

-- ** the lexicon

data Locus : Type where
  from-start from-end : ℕ → Locus

data Mode : Type where
  exact  : Locus → Mode
  prefix : ℕ → Mode

record Entry : Type where
  constructor mkEntry
  field key  : Letters
        mode : Mode
        qty  : Quantity
open Entry public

lexicon : List Entry
lexicon
  -- Pharr leaves short doubtful vowels unmarked (§520)
  = mkEntry [ Ἀ ⨾ φ ⨾ ρ ⨾ ο ⨾ δ ⨾ ί ⨾ τ ] (prefix 0) · -- Monro, Homeric Grammar, §370; Cunliffe, s.v. Ἀφροδίτη
  ∷ mkEntry [ ἀ ⨾ μ ⨾ φ ⨾ ι ] (prefix 1) · -- Pharr pg.345
  ∷ mkEntry [ ἀ ⨾ μ ⨾ φ ⨾ ὶ ] (prefix 1) · -- Pharr pg.345
  ∷ mkEntry [ Ἀ ⨾ μ ⨾ φ ⨾ ι ] (prefix 1) · -- as ἀμφί in Pharr pg.345
  ∷ mkEntry [ ἀ ⨾ ƛ ⨾ ƛ ⨾ ὰ ] (exact (from-end 0)) · -- Pharr pg.344
  ∷ mkEntry [ ὀ ⨾ ξ ⨾ ὺ ] (exact (from-end 0)) · -- Pharr pg.368
  ∷ mkEntry [ ῥ ⨾ α ] (exact (from-end 0)) · -- Pharr pg.373; LSJ, s.v. ῥά
  ∷ mkEntry [ ῥ ⨾ ά ] (exact (from-end 0)) · -- Pharr pg.373; LSJ, s.v. ῥά
  ∷ mkEntry [ ἔ ⨾ ρ ⨾ γ ⨾ α ] (exact (from-end 0)) · -- neuter plural, as τά in Pharr pg.374
  ∷ mkEntry [ δ ⨾ ο ⨾ υ ⨾ ρ ⨾ ὶ ] (exact (from-end 0)) · -- Pharr pg.352
  ∷ mkEntry [ π ⨾ ο ⨾ ƛ ⨾ ƛ ⨾ ὰ ] (exact (from-end 0)) · -- neuter plural, as τά in Pharr pg.374
  ∷ mkEntry [ ἄ ⨾ ν ⨾ τ ⨾ α ] (exact (from-end 0)) · -- elided in ἄντ᾽ ὀφθαλμοῖιν (LSJ, s.v. ἄντα), hence short by Pharr §575
  ∷ mkEntry [ κ ⨾ α ⨾ ƛ ⨾ ὰ ] (exact (from-end 0)) · -- neuter plural, as τά in Pharr pg.374
  ∷ mkEntry [ ἐ ⨾ ƛ ⨾ ε ⨾ ε ⨾ ι ⨾ ν ⨾ ὰ ] (exact (from-end 0)) · -- neuter plural, as τά in Pharr pg.374
  ∷ mkEntry [ ἐ ⨾ σ ⨾ σ ⨾ ι ] (exact (from-end 0)) · -- Pharr pg.357
  ∷ mkEntry [ ἐ ⨾ σ ⨾ τ ⨾ ὶ ] (exact (from-end 0)) · -- Pharr pg.357
  ∷ mkEntry [ ἐ ⨾ σ ⨾ τ ⨾ ι ] (exact (from-end 0)) · -- Pharr pg.357
  ∷ mkEntry [ τ ⨾ ι ⨾ ν ⨾ α ] (exact (from-end 0)) · -- elided in τιν᾽, hence short by Pharr §575
  ∷ mkEntry [ χ ⨾ ά ⨾ ρ ⨾ μ ⨾ α ] (exact (from-end 0)) · -- neuter in -μα, as δῶμα in Pharr §707
  ∷ mkEntry [ ὅ ⨾ θ ⨾ ι ] (exact (from-end 0)) · -- LSJ, s.v. ὅθι
  ∷ mkEntry [ ε ⨾ ἰ ⨾ ν ⨾ ὶ ] (exact (from-end 0)) · -- as ἐνί in Pharr pg.354; LSJ, s.v. εἰνί
  ∷ mkEntry [ γ ⨾ υ ⨾ μ ⨾ ν ⨾ ω ⨾ θ ⨾ έ ⨾ ν ⨾ τ ⨾ α ] (exact (from-end 0)) · -- as ἐόντα in Pharr pg.354
  ∷ mkEntry [ τ ⨾ ε ⨾ ι ⨾ χ ⨾ ε ⨾ σ ⨾ ι ⨾ π ⨾ ƛ ⨾ ῆ ⨾ τ ⨾ α ] (exact (from-start 2)) · -- Monro, Homeric Grammar, §370
  ∷ mkEntry [ ἀ ⨾ β ⨾ ρ ⨾ ό ⨾ τ ⨾ η ] (exact (from-start 0)) · -- Monro, Homeric Grammar, §370
  ∷ mkEntry [ ἀ ⨾ β ⨾ ρ ⨾ ο ⨾ τ ⨾ ά ⨾ ξ ⨾ ο ⨾ μ ⨾ ε ⨾ ν ] (exact (from-start 0)) · -- Monro, Homeric Grammar, pg.402 (on §370)
  ∷ mkEntry [ ἀ ⨾ ν ⨾ δ ⨾ ρ ⨾ ο ⨾ τ ⨾ ῆ ⨾ τ ] (prefix 0) · -- Monro, Homeric Grammar, §370; LSJ, s.v. ἀνδροτής
  ∷ mkEntry [ κ ⨾ ή ⨾ ρ ⨾ υ ⨾ κ ] (prefix 1) ─ -- LSJ, s.v. κῆρυξ
  ∷ mkEntry [ κ ⨾ η ⨾ ρ ⨾ ύ ⨾ κ ] (prefix 1) ─ -- LSJ, s.v. κῆρυξ
  ∷ mkEntry [ π ⨾ α ⨾ σ ⨾ έ ⨾ ω ⨾ ν ] (exact (from-start 0)) ─ -- LSJ, s.v. πᾶς
  ∷ mkEntry [ ἠ ⨾ γ ⨾ ί ⨾ ν ] (prefix 1) ─ -- LSJ, s.v. ἀγινέω
  ∷ mkEntry [ ἀ ⨾ γ ⨾ ί ⨾ ν ] (prefix 1) ─ -- LSJ, s.v. ἀγινέω
  ∷ mkEntry [ ἀ ⨾ γ ⨾ ι ⨾ ν ] (prefix 1) ─ -- LSJ, s.v. ἀγινέω
  -- (["φί","λε"]:ws) -> (["φη","λε"]:ws)
  -- (["ἐ","πεὶ"]:ws) -> (["η","πεὶ"]:ws)

  -- from the Odyssey
  ∷ mkEntry [ ἄ ⨾ ƛ ⨾ ƛ ⨾ α ] (exact (from-end 0)) · -- neuter plural, Pharr §656
  ∷ mkEntry [ τ ⨾ ό ⨾ σ ⨾ σ ⨾ α ] (exact (from-end 0)) · -- neuter plural, Pharr §656
  ∷ mkEntry [ π ⨾ ά ⨾ ν ⨾ τ ⨾ α ] (exact (from-end 0)) · -- neuter plural, Pharr §656; accusative singular, Pharr §598
  ∷ mkEntry [ ἐ ⨾ ρ ⨾ ε ⨾ τ ⨾ μ ⨾ ὰ ] (exact (from-end 0)) · -- neuter plural, Pharr §656
  ∷ mkEntry [ ἐ ⨾ ρ ⨾ ε ⨾ τ ⨾ μ ⨾ ά ] (exact (from-end 0)) · -- neuter plural, Pharr §656
  ∷ mkEntry [ β ⨾ ά ⨾ ν ⨾ τ ⨾ α ] (exact (from-end 0)) · -- accusative singular, Pharr §598
  ∷ mkEntry [ Ζ ⨾ η ⨾ ν ⨾ ὶ ] (exact (from-end 0)) · -- dative singular, as φρενί in Pharr §696
  ∷ mkEntry [ Ζ ⨾ η ⨾ ν ⨾ ί ] (exact (from-end 0)) · -- dative singular, as φρενί in Pharr §696
  ∷ mkEntry [ ἀ ⨾ ν ⨾ δ ⨾ ρ ⨾ ὶ ] (exact (from-end 0)) · -- Pharr §697
  ∷ mkEntry [ ἀ ⨾ ν ⨾ δ ⨾ ρ ⨾ ί ] (exact (from-end 0)) · -- Pharr §697
  ∷ mkEntry [ χ ⨾ ε ⨾ ρ ⨾ σ ⨾ ὶ ] (exact (from-end 0)) · -- Pharr §696
  ∷ mkEntry [ χ ⨾ ε ⨾ ρ ⨾ σ ⨾ ί ] (exact (from-end 0)) · -- Pharr §696
  ∷ mkEntry [ ἄ ⨾ μ ⨾ μ ⨾ ι ] (exact (from-end 0)) · -- Pharr §760
  ∷ mkEntry [ σ ⨾ ὺ ] (exact (from-end 0)) · -- Pharr §760; LSJ, s.v. σύ
  ∷ mkEntry [ σ ⨾ ύ ] (exact (from-end 0)) · -- Pharr §760; LSJ, s.v. σύ
  ∷ mkEntry [ τ ⨾ ι ] (exact (from-end 0)) · -- Pharr §769
  ∷ mkEntry [ τ ⨾ ί ] (exact (from-end 0)) · -- Pharr §769
  ∷ mkEntry [ κ ⨾ α ⨾ τ ⨾ ὰ ] (exact (from-end 0)) · -- LSJ, s.v. κατά
  ∷ mkEntry [ κ ⨾ α ⨾ τ ⨾ ά ] (exact (from-end 0)) · -- LSJ, s.v. κατά
  ∷ mkEntry [ ἀ ⨾ μ ⨾ φ ⨾ ί ] (exact (from-end 0)) · -- Pharr pg.345
  ∷ mkEntry [ ἐ ⨾ π ⨾ ι ⨾ φ ⨾ ρ ] (prefix 1) · -- elided in ἐπ᾽ ὤμων (Pharr §575), hence short
  ∷ mkEntry [ ἄ ⨾ ρ ⨾ α ] (exact (from-end 0)) · -- LSJ, s.v. ἄρα
  ∷ mkEntry [ ἄ ⨾ γ ⨾ χ ⨾ ι ] (exact (from-end 0)) · -- LSJ, s.v. ἄγχι
  ∷ mkEntry [ ἀ ⨾ π ⨾ ο ⨾ ν ⨾ ό ⨾ σ ⨾ φ ⨾ ι ] (exact (from-end 0)) · -- Pharr pg.347
  ∷ mkEntry [ μ ⨾ έ ⨾ ƛ ⨾ ι ] (exact (from-end 0)) · -- LSJ, s.v. μέλι
  ∷ mkEntry [ δ ⨾ ά ⨾ κ ⨾ ρ ⨾ υ ] (prefix 0) · -- as δακρυπλώω in Cunliffe
  ∷ mkEntry [ δ ⨾ α ⨾ κ ⨾ ρ ⨾ υ ] (prefix 0) · -- Cunliffe, s.v. δακρυπλώω
  ∷ mkEntry [ δ ⨾ α ⨾ κ ⨾ ρ ⨾ ύ ] (prefix 0) · -- as δακρυπλώω in Cunliffe
  ∷ mkEntry [ χ ⨾ ρ ⨾ ύ ⨾ σ ] (prefix 0) ─ -- Cunliffe, s.v. χρύσεος
  ∷ mkEntry [ χ ⨾ ρ ⨾ υ ⨾ σ ] (prefix 0) ─ -- Cunliffe, s.v. χρύσεος
  ∷ mkEntry [ ὑ ⨾ μ ⨾ έ ⨾ α ⨾ ς ] (exact (from-start 0)) ─ -- Pharr §760
  ∷ mkEntry [ ὑ ⨾ μ ⨾ έ ⨾ ω ⨾ ν ] (exact (from-start 0)) ─ -- Pharr §760
  ∷ mkEntry [ σ ⨾ υ ⨾ κ ⨾ έ ] (prefix 0) ─ -- Cunliffe, s.v. συκέη
  ∷ mkEntry [ ἴ ⨾ σ ⨾ α ⨾ σ ⨾ ι ] (prefix 1) ─ -- Cunliffe, s.v. ἴσασι
  ∷ []

stripProclitic : Letters → Letters
stripProclitic (_ ∷ ᾽ ∷ ls) = ls
stripProclitic ls = ls

lexLookup : Letters → Maybe Entry
lexLookup ls = L.findᵇ (matchesE ls) lexicon
  where
  _isPrefixOf_ : Letters → Letters → Bool
  []       isPrefixOf _        = true
  (_ ∷ _)  isPrefixOf []       = false
  (k ∷ ks) isPrefixOf (l ∷ ls) = (⌊ k ≟ l ⌋) 𝔹.∧ (ks isPrefixOf ls)

  matchesE : Letters → Entry → Bool
  matchesE ls e = case e .mode of λ where
   (exact _)  → ⌊ e .key ≟ stripProclitic ls ⌋
   (prefix _) → e .key isPrefixOf stripProclitic ls

-- ** locus information

locusOf : Mode → Locus
locusOf = λ where
  (exact l)  → l
  (prefix k) → from-start k

locusIx : Locus → (n : ℕ) → Maybe (Fin n)
locusIx (from-start k) n with k Nat.<? n
... | yes k<n = just (Fi.fromℕ< k<n)
... | no  _   = nothing
locusIx (from-end k) n with k Nat.<? n
... | yes k<n = just (Fi.opposite (Fi.fromℕ< k<n))
... | no  _   = nothing

record LexHit {n} (sys : Syllables n) : Type where
  constructor lexHit
  field
    entry   : Entry
    ix      : Fin n
    found   : lexLookup (unsyllables sys) ≡ just entry
    atLocus : locusIx (locusOf (entry .mode)) n ≡ just ix
open LexHit public

-- specific words that preclude the firing of [522] (c.f. Level2)

-- Monro, Homeric Grammar, §370; Autenrieth, s.v. Ζάκυνθος, Ζέλεια
¬doubleConsonantWords : List Letters
¬doubleConsonantWords =
  [ [ Ζ ⨾ ά ⨾ κ ⨾ υ ⨾ ν ⨾ θ ⨾ ο ⨾ ν ]
  ⨾ [ Ζ ⨾ έ ⨾ ƛ ⨾ ε ⨾ ι ⨾ α ⨾ ν ]
  ⨾ [ Ζ ⨾ ε ⨾ ƛ ⨾ ε ⨾ ί ⨾ η ⨾ ς ]
  ⨾ [ Ζ ⨾ ε ⨾ ƛ ⨾ ε ⨾ ί ⨾ η ⨾ ς ]
  -- from the Odyssey
  ⨾ [ Ζ ⨾ ά ⨾ κ ⨾ υ ⨾ ν ⨾ θ ⨾ ο ⨾ ς ]
  ⨾ [ Ζ ⨾ α ⨾ κ ⨾ ύ ⨾ ν ⨾ θ ⨾ ο ⨾ υ ]
  ⨾ [ Ζ ⨾ α ⨾ κ ⨾ ύ ⨾ ν ⨾ θ ⨾ ῳ ]
  ]

-- Monro, Homeric Grammar, §370; LSJ, s.v. Σκάμανδρος
¬twoConsonantWords : List Letters
¬twoConsonantWords =
  [ [ Σ ⨾ κ ⨾ α ⨾ μ ⨾ ά ⨾ ν ⨾ δ ⨾ ρ ⨾ ι ⨾ ο ⨾ ν ]
  ⨾ [ Σ ⨾ κ ⨾ α ⨾ μ ⨾ α ⨾ ν ⨾ δ ⨾ ρ ⨾ ί ⨾ ῳ ]
  ⨾ [ Σ ⨾ κ ⨾ α ⨾ μ ⨾ ά ⨾ ν ⨾ δ ⨾ ρ ⨾ ῳ ]
  ⨾ [ Σ ⨾ κ ⨾ α ⨾ μ ⨾ ά ⨾ ν ⨾ δ ⨾ ρ ⨾ ο ⨾ υ ]
  ⨾ [ Σ ⨾ κ ⨾ ά ⨾ μ ⨾ α ⨾ ν ⨾ δ ⨾ ρ ⨾ ο ⨾ ς ]
  ⨾ [ Σ ⨾ κ ⨾ α ⨾ μ ⨾ ά ⨾ ν ⨾ δ ⨾ ρ ⨾ ι ⨾ ο ⨾ ν ]
  ⨾ [ Σ ⨾ κ ⨾ ά ⨾ μ ⨾ α ⨾ ν ⨾ δ ⨾ ρ ⨾ ο ⨾ ν ]
  ⨾ [ Σ ⨾ κ ⨾ ά ⨾ μ ⨾ α ⨾ ν ⨾ δ ⨾ ρ ⨾ ο ⨾ ς ]
  ⨾ [ Σ ⨾ κ ⨾ ά ⨾ μ ⨾ α ⨾ ν ⨾ δ ⨾ ρ ⨾ ε ]
  ⨾ [ Σ ⨾ κ ⨾ ά ⨾ μ ⨾ α ⨾ ν ⨾ δ ⨾ ρ ⨾ ο ⨾ ς ]
  -- from the Odyssey; Pape, LSJ, s.v. σκέπαρνον
  ⨾ [ σ ⨾ κ ⨾ έ ⨾ π ⨾ α ⨾ ρ ⨾ ν ⨾ ο ⨾ ν ]
  ]
