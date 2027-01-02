{-# OPTIONS --safe #-}
module Iliagda.Prosody.Rules.Level2 where

open import Iliagda.Init
open import Prelude.Vectors

open import Iliagda.Morphology
open import Iliagda.Prosody.Core
open import Iliagda.Dec.Core
open import Iliagda.Prosody.Rules.Core
open import Iliagda.Prosody.Rules.Level1
open import Iliagda.Lexicon

-- ** LEVEL 2: lexical structure

CircumflexPenult : Pred₀ (Word (2 + n))
CircumflexPenult (word w)
  with _ ∷ penult ∷ _ ← V.reverse w
  = Any HasCircumflex penult

circumflexPenult? : (w : Word (2 + n)) → Dec (CircumflexPenult w)
circumflexPenult? (word w)
  with _ ∷ penult ∷ _ ← V.reverse w
  = dec

-- (547) final αι/oι are counted short *only* for accent
FinalDiphthong : Pred₀ (Letter × Letter)
FinalDiphthong (l , l′)
  = (fst-α l × snd-ι l′)  -- αι
  ⊎ (fst-ο l × snd-ι l′)  -- οι

-- (1164) exception rules

EndsInFinalDiphthong : Syllables n → Type
EndsInFinalDiphthong = InUlt (Last× FinalDiphthong)

-- (575) exception rules
EndsInApostrophe : Syllables n → Type
EndsInApostrophe = InUlt (Last⁺ (_≡ ᾽))

HasAccentSy : Syllable → Type
HasAccentSy = Any HasAccent ∘ toList

SingleAccents : Syllables n → Type
SingleAccents =
  LastThree $  Affinely HasAccentSy
            ∩¹ All (Affinely⁺ HasAccent)

infix 1 _⊨_~%′_ _⊨_~%_

data _⊨_~%′_ : Quantities n → Syllables n → Op₁ (Quantities n) → Type where

  -- The vowel of the ultima in every word
  -- having the circumflex on the penult is short (545).
  [1160] :
    InPenult (Any HasCircumflex) sys
    ────────────────────────────────
    mqs ⊨ sys ~%′ (_≔ₙ single ·)

  -- If a long penult has the acute accent,
  -- then the ultima must be long also.
  [1161] :
    ∙ InPenult (_≡ single ─) mqs
    ∙ InPenult (Any HasAcute) sys
      ───────────────────────────
      mqs ⊨ sys ~%′ (_≔ₙ single ─)

  -- If the ultima is short and the penult has the acute accent,
  -- then the penult must be short also.
  [1162] :
    ∙ InUlt (_≡ single ·) mqs
    ∙ InPenult (_≢ single ─) mqs -- NB: to avoid clash with [1161]
    ∙ InPenult (Any HasAcute) sys
      ─────────────────────────────
      mqs ⊨ sys ~%′ (_≔ₙ₋₁ single ·)

  -- If the antepenult has the accent,
  -- the vowel of the ultima must be short (544).
  [1163] :
    InAntepenult (Any HasAccent) sys
    ────────────────────────────────
    mqs ⊨ sys ~%′ (_≔ₙ single ·)

IsCompound : Syllables n → Type
IsCompound sys = stripProclitic (unsyllables sys) ∈
  [ [ ο ⨾ ὔ ⨾ τ ⨾ ε ]
  ⨾ [ μ ⨾ ή ⨾ τ ⨾ ε ]
  ⨾ [ ο ⨾ ὔ ⨾ τ ⨾ ι ⨾ ς ]
  ⨾ [ μ ⨾ ή ⨾ τ ⨾ ι ⨾ ς ]
  ⨾ [ ἥ ⨾ δ ⨾ ε ]
  ⨾ [ ἤ ⨾ τ ⨾ ε ]
  ⨾ [ ο ⨾ ἵ ⨾ δ ⨾ ε ]
  ⨾ [ α ⨾ ἵ ⨾ δ ⨾ ε ]
  ⨾ [ τ ⨾ ο ⨾ ύ ⨾ σ ⨾ δ ⨾ ε ]
  ⨾ [ τ ⨾ ά ⨾ σ ⨾ δ ⨾ ε ]
  ⨾ [ τ ⨾ ώ ⨾ δ ⨾ ε ]
  ⨾ [ τ ⨾ ή ⨾ ν ⨾ δ ⨾ ε ]
  ⨾ [ α ⨾ ἴ ⨾ θ ⨾ ε ]
  -- INCOMPLETE: add as needed
  -- c.f. https://el.wiktionary.org/wiki/ὅδε

  -- from the Odyssey
  ⨾ [ τ ⨾ ο ⨾ ι ⨾ ή ⨾ δ ⨾ ε ] -- Pharr §775
  ⨾ [ τ ⨾ ο ⨾ ι ⨾ ο ⨾ ί ⨾ δ ⨾ ε ] -- Pharr §775
  ⨾ [ τ ⨾ ο ⨾ ι ⨾ α ⨾ ί ⨾ δ ⨾ ε ] -- Pharr §775
  ⨾ [ τ ⨾ ο ⨾ ι ⨾ ο ⨾ ύ ⨾ σ ⨾ δ ⨾ ε ] -- Pharr §775
  ⨾ [ τ ⨾ ο ⨾ σ ⨾ σ ⨾ ή ⨾ ν ⨾ δ ⨾ ε ] -- Pharr §775
  ⨾ [ ἀ ⨾ γ ⨾ ο ⨾ ρ ⨾ ή ⨾ ν ⨾ δ ⨾ ε ] -- Pharr §713
  ⨾ [ ε ⨾ ἴ ⨾ τ ⨾ ε ] -- as οὔτε in Pharr §1165
  ⨾ [ ὥ ⨾ σ ⨾ τ ⨾ ε ] -- as οὔτε in Pharr §1165
  ]

data ApparentException : Syllables n → Type where
  [1165] : IsCompound sys → ApparentException sys

data _⊨_~%_ : Quantities n → Syllables n → Op₁ (Quantities n) → Type where

  [1164] :
    EndsInFinalDiphthong sys
    ────────────────────────
    mqs ⊨ sys ~% id

  [574] :
    ApparentException sys
    ─────────────────────
    mqs ⊨ sys ~% id

  -- (575/583) Elision has taken place.
  [575] :
    EndsInApostrophe sys
    ────────────────────
    mqs ⊨ sys ~% id

  fromBelow : ∀ {f} →
    ∙ ¬ EndsInFinalDiphthong sys
    ∙ ¬ ApparentException sys
    ∙ ¬ EndsInApostrophe sys
    ∙ SingleAccents sys
    ∙ mqs ⊨ sys ~%′ f
      ───────────────────────────
      mqs ⊨ sys ~% f

  noop :
    ∙ (¬ SingleAccents sys)
    ⊎ (∀ {f} → ¬ (mqs ⊨ sys ~%′ f))
      ─────────────────────────────────
      mqs ⊨ sys ~% id

data _~L_ : Syllables n → Op₁ (Quantities n) → Type where

  lexHit :
    ∀ (h : LexHit sys) →
    ─────────────────────────────────────────────
    sys ~L (V._[ h .ix ]≔ single (h .entry .qty))

  lexMiss :
    ¬ LexHit sys
    ────────────
    sys ~L id

data _~ʷ_ : Word n → Quantities n → Type where

  𝟙-then-L-then-𝟚 : ∀ {f g} → let sys = unword w in
    ∙ sys ~ mqs
    ∙ sys ~L f
    ∙ f mqs ⊨ sys ~% g
      ────────────────
      w ~ʷ g (f mqs)

instance
  Complies-W-MQs : Word n -compliesWith- Quantities n
  Complies-W-MQs ._~_ = _~ʷ_

data _~²_ : Words n → Quantities n → Type where

  [] :
    ────────
    [] ~² []

  _∷_ : ∀ {w : Word n}
          {mqs : Quantities n}
          {ws : Words n′}
          {mqs′ : Quantities n′}
          {mqs₀ : Quantities (n + n′)}
          ⦃ _ : mqs₀ ≡ mqs V.++ mqs′ ⦄ →

    ∙ w ~ʷ mqs
    ∙ ws ~² mqs′
      ────────────────
      (w ∷ ws) ~² mqs₀
