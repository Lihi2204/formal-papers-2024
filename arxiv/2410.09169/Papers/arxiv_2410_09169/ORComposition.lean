module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleksandr Kuznetsov, Emanuele Frontoni,
   Marco Arnesano, Kateryna Kuznetsova, "Efficient Zero-Knowledge Proofs for Set Membership in
   Blockchain-Based Sensor Networks: A Novel OR-Aggregation Approach", arXiv:2410.09169,
   https://arxiv.org/abs/2410.09169, DOI: https://doi.org/10.3390/jsan13060078. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Protocols.SigmaProtocol.Composition
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.Efficient
public import CslibFrontier.Foundations.Data.BitString.Basic
public import Papers.arxiv_2410_09169.Defs
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.Uniform.Translate

/-!
# Theorem 1: OR-Composition of Sigma Protocols (`arXiv:2410.09169`, Section 3.2)

Formalization of Theorem 1 (`paper.md:196-205`): given Sigma
protocols `Π₀` and `Π₁` for relations `R₀` and `R₁` over a finite additive challenge group `C`
(in particular `Cslib.BitString m`, where `+` and `-` coincide with bitwise XOR `⊕`), there
exists a Sigma protocol `Π` for the disjunctive relation.

We provide both:
1. Direct 1:1 recalls of `CslibFrontier.Crypto.Protocols.SigmaProtocol.Composition` and
   `CslibFrontier.Crypto.Protocols.SigmaProtocol.Efficient` for the canonical sum-witness
   OR-composition (`orProof`, `orRelation`, `orExtract`, `orSimulate`, including polynomial-time
   extraction and strict-PPT simulation preservation).
2. The exact paired-witness, four-component response `(c₀, c₁, z₀, z₁)` formulation matching
   `paper.md:196-205` verbatim, where the prover sends `(c₀, c₁, z₀, z₁)` and the verifier
   checks `c = c₀ + c₁` (bitwise XOR on `Cslib.BitString m`) alongside both component transcripts.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `orRelation`, `orProof`, `orExtract`, `orSimulate`: canonical `CslibFrontier` OR-composition.
- `pairedOrRelation`, `pairedOrProof`, `pairedOrExtract`, `pairedOrSimulate`: verbatim
  paired-witness `(w₀, w₁)` and four-component response `(c₀, c₁, z₀, z₁)` OR-composition.

## Main results

- `theorem_1_or_composition_complete`, `theorem_1_or_composition_specialSoundness`,
  `theorem_1_or_composition_specialHVZK`,
  `theorem_1_or_composition_efficient_specialSoundness`,
  `theorem_1_or_composition_efficient_specialHVZK`: Theorem 1 via `CslibFrontier`.
- `theorem_1_paired_or_complete`, `theorem_1_paired_or_specialSoundness`,
  `theorem_1_paired_or_specialHVZK`: Theorem 1 on paired witnesses `(w₀, w₁)` with explicit
  `(c₀, c₁, z₀, z₁)` challenge-split verification.
- `bitString_challenge_split_iff`: over `Cslib.BitString m`, `c = c₀ + c₁` and `c_b = c - c_{1-b}`
  are literally coordinatewise XOR `^^`.
-/

public section

namespace Papers.arxiv_2410_09169

open Cslib.Crypto.Protocols
open Cslib.Crypto.Protocols.SigmaProtocol
open Cslib.Probability
open Turing.MultiTapeTM

/-! ### Canonical `CslibFrontier` Recalls for Theorem 1 -/

/-- The disjunctive (OR) relation on `X₀ ⊕ X₁` and `Y₀ × Y₁` (`paper.md:196`), recalling
`Cslib.Crypto.Protocols.SigmaProtocol.orRelation`. -/
abbrev orRelation := @SigmaProtocol.orRelation

/-- The canonical OR-composition Sigma protocol (`paper.md:196-205`), recalling
`Cslib.Crypto.Protocols.SigmaProtocol.orProof`. -/
noncomputable abbrev orProof := @SigmaProtocol.orProof

/-- The canonical OR-composition witness extractor, recalling
`Cslib.Crypto.Protocols.SigmaProtocol.orExtract`. -/
abbrev orExtract := @SigmaProtocol.orExtract

/-- The canonical OR-composition simulator, recalling
`Cslib.Crypto.Protocols.SigmaProtocol.orSimulate`. -/
noncomputable abbrev orSimulate := @SigmaProtocol.orSimulate

section CanonicalRecall

universe u

variable {X₀ Y₀ T₀ Z₀ X₁ Y₁ T₁ Z₁ C : Type u} [AddCommGroup C]
  {P₀ : SigmaProtocol X₀ Y₀ T₀ C Z₀} {P₁ : SigmaProtocol X₁ Y₁ T₁ C Z₁}
  {R₀ : X₀ → Y₀ → Prop} {R₁ : X₁ → Y₁ → Prop}
  {simulate₀ : Y₀ → C → PMF (T₀ × Z₀)} {simulate₁ : Y₁ → C → PMF (T₁ × Z₁)}

/-- **Theorem 1 (OR-composition), completeness** (`paper.md:196-205`): OR-composition preserves
completeness when both component protocols are complete and special HVZK. -/
theorem theorem_1_or_composition_complete [Fintype C]
    (h₀ : P₀.Complete R₀) (h₁ : P₁.Complete R₁)
    (hs₀ : P₀.SpecialHVZK R₀ simulate₀) (hs₁ : P₁.SpecialHVZK R₁ simulate₁) :
    (SigmaProtocol.orProof P₀ P₁ simulate₀ simulate₁).Complete
      (SigmaProtocol.orRelation R₀ R₁) :=
  SigmaProtocol.orProof_complete h₀ h₁ hs₀ hs₁

/-- **Theorem 1 (OR-composition), special soundness** (`paper.md:196-205`): OR-composition
preserves special soundness. -/
theorem theorem_1_or_composition_specialSoundness [Fintype C] [DecidableEq C]
    {W₀ W₁ : Type u} {R₀' : W₀ → Y₀ → Prop} {R₁' : W₁ → Y₁ → Prop}
    {extract₀ : Y₀ → T₀ → C → Z₀ → C → Z₀ → W₀}
    {extract₁ : Y₁ → T₁ → C → Z₁ → C → Z₁ → W₁}
    (h₀ : P₀.SpecialSoundness R₀' extract₀) (h₁ : P₁.SpecialSoundness R₁' extract₁) :
    (SigmaProtocol.orProof P₀ P₁ simulate₀ simulate₁).SpecialSoundness
      (SigmaProtocol.orRelation R₀' R₁') (SigmaProtocol.orExtract extract₀ extract₁) :=
  SigmaProtocol.orProofWith_specialSoundness h₀ h₁

/-- **Theorem 1 (OR-composition), special HVZK** (`paper.md:196-205`): OR-composition preserves
special honest-verifier zero-knowledge. -/
theorem theorem_1_or_composition_specialHVZK [Fintype C]
    (hs₀ : P₀.SpecialHVZK R₀ simulate₀) (hs₁ : P₁.SpecialHVZK R₁ simulate₁) :
    (SigmaProtocol.orProof P₀ P₁ simulate₀ simulate₁).SpecialHVZK
      (SigmaProtocol.orRelation R₀ R₁) (SigmaProtocol.orSimulate simulate₀ simulate₁) :=
  SigmaProtocol.orProof_specialHVZK hs₀ hs₁

end CanonicalRecall

/-- **Theorem 1 (OR-composition), efficient special soundness** (`paper.md:196-205`): recalling
`Cslib.Crypto.Protocols.SigmaProtocol.EfficientSpecialSoundness.orProof`. -/
theorem theorem_1_or_composition_efficient_specialSoundness
    {I : Type} {X₀ Y₀ T₀ Z₀ W₀ X₁ Y₁ T₁ Z₁ W₁ C : I → Type}
    [∀ i, AddCommGroup (C i)] [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)]
    {P₀ : ∀ i, SigmaProtocol (X₀ i) (Y₀ i) (T₀ i) (C i) (Z₀ i)}
    {P₁ : ∀ i, SigmaProtocol (X₁ i) (Y₁ i) (T₁ i) (C i) (Z₁ i)}
    {simulate₀ : ∀ i, Y₀ i → C i → PMF (T₀ i × Z₀ i)}
    {simulate₁ : ∀ i, Y₁ i → C i → PMF (T₁ i × Z₁ i)}
    {R₀ : ∀ i, W₀ i → Y₀ i → Prop} {R₁ : ∀ i, W₁ i → Y₁ i → Prop}
    {enc₀ : Encoding I Y₀ T₀ C Z₀} {enc₁ : Encoding I Y₁ T₁ C Z₁}
    {encW₀ : ∀ i, W₀ i ↪ List Bool} {encW₁ : ∀ i, W₁ i ↪ List Bool}
    {extract₀ : ∀ i, Y₀ i → T₀ i → C i → Z₀ i → C i → Z₀ i → W₀ i}
    {extract₁ : ∀ i, Y₁ i → T₁ i → C i → Z₁ i → C i → Z₁ i → W₁ i}
    {subWord : I × List Bool × List Bool → List Bool}
    (hI : enc₀.index = enc₁.index) (hC : ∀ i, enc₀.challenge i = enc₁.challenge i)
    (hsub : ComputableInPolyTime subWord
      (encSubChallengeWordInput enc₀.index) encBits)
    (hsub_eq : ∀ i (c c₀ : C i),
      subWord (i, enc₀.challenge i c, enc₀.challenge i c₀) = enc₀.challenge i (c - c₀))
    (h₀ : EfficientSpecialSoundness P₀ R₀ enc₀ encW₀ extract₀)
    (h₁ : EfficientSpecialSoundness P₁ R₁ enc₁ encW₁ extract₁) :
    EfficientSpecialSoundness
      (fun i ↦ SigmaProtocol.orProof (P₀ i) (P₁ i) (simulate₀ i) (simulate₁ i))
      (fun i ↦ SigmaProtocol.orRelation (R₀ i) (R₁ i))
      (enc₀.orProof enc₁) (fun i ↦ encSum (encW₀ i) (encW₁ i))
      (fun i ↦ SigmaProtocol.orExtract (extract₀ i) (extract₁ i)) :=
  EfficientSpecialSoundness.orProof hI hC hsub hsub_eq h₀ h₁

/-- **Theorem 1 (OR-composition), efficient special HVZK** (`paper.md:196-205`): recalling
`Cslib.Crypto.Protocols.SigmaProtocol.EfficientSpecialHVZK.orProof`. -/
theorem theorem_1_or_composition_efficient_specialHVZK
    {I : Type} {X₀ Y₀ T₀ Z₀ X₁ Y₁ T₁ Z₁ C : I → Type}
    [∀ i, AddCommGroup (C i)] [∀ i, Fintype (C i)]
    {P₀ : ∀ i, SigmaProtocol (X₀ i) (Y₀ i) (T₀ i) (C i) (Z₀ i)}
    {P₁ : ∀ i, SigmaProtocol (X₁ i) (Y₁ i) (T₁ i) (C i) (Z₁ i)}
    {R₀ : ∀ i, X₀ i → Y₀ i → Prop} {R₁ : ∀ i, X₁ i → Y₁ i → Prop}
    {enc₀ : Encoding I Y₀ T₀ C Z₀} {enc₁ : Encoding I Y₁ T₁ C Z₁}
    {sampleChallenge : ∀ i, Cslib.ProbComp (C i)}
    {subWord : I × List Bool × List Bool → List Bool}
    {simulate₀ : ∀ i, Y₀ i → C i → PMF (T₀ i × Z₀ i)}
    {simulate₁ : ∀ i, Y₁ i → C i → PMF (T₁ i × Z₁ i)}
    {δC δ₀ δ₁ : I → ENNReal}
    (hI : enc₀.index = enc₁.index) (hC : ∀ i, enc₀.challenge i = enc₁.challenge i)
    (hsample_ppt : IsPPTOn enc₀.index encBits
      (fun i ↦ enc₀.challenge i <$> sampleChallenge i))
    (hsample_close : ∀ i, CloseTo (PMF.uniformOfFintype (C i))
      (Cslib.ProbComp.eval (sampleChallenge i)) (δC i))
    (hsub : ComputableInPolyTime subWord
      (encSubChallengeWordInput enc₀.index) encBits)
    (hsub_eq : ∀ i (c c₀ : C i),
      subWord (i, enc₀.challenge i c, enc₀.challenge i c₀) = enc₀.challenge i (c - c₀))
    (h₀ : EfficientSpecialHVZK P₀ R₀ enc₀ simulate₀ δ₀)
    (h₁ : EfficientSpecialHVZK P₁ R₁ enc₁ simulate₁ δ₁) :
    EfficientSpecialHVZK
      (fun i ↦ SigmaProtocol.orProof (P₀ i) (P₁ i) (simulate₀ i) (simulate₁ i))
      (fun i ↦ SigmaProtocol.orRelation (R₀ i) (R₁ i))
      (enc₀.orProof enc₁) (fun i ↦ SigmaProtocol.orSimulate (simulate₀ i) (simulate₁ i))
      (fun i ↦ δC i + (δ₀ i + δ₁ i)) :=
  EfficientSpecialHVZK.orProof hI hC hsample_ppt hsample_close hsub hsub_eq h₀ h₁

/-! ### Bitstring XOR Challenge Splitting (`paper.md:203-204`) -/

/-- Over `Cslib.BitString m`, additive challenge splitting `c = c₀ + c₁` and `c_b = c - c_{1-b}`
is literally coordinatewise XOR `^^` (`paper.md:203-204`). -/
theorem bitString_challenge_split_iff {m : ℕ} (c c₀ c₁ : Cslib.BitString m) :
    (c = c₀ + c₁ ↔ ∀ i : Fin m, c i = (c₀ i ^^ c₁ i)) ∧
      (∀ i : Fin m, (c - c₁) i = (c i ^^ c₁ i)) := by
  constructor
  · constructor
    · intro h i
      exact congrFun h i
    · intro h
      funext i
      exact h i
  · intro i
    have hsub : c - c₁ = c + c₁ := by
      funext j
      change (c j ^^ c₁ j) = (c j ^^ c₁ j)
      rfl
    rw [hsub]
    rfl

/-! ### Paired-Witness, Explicit `(c₀, c₁, z₀, z₁)` Formulation of Theorem 1 -/

section PairedOr

universe u

variable {X₀ Y₀ T₀ Z₀ X₁ Y₁ T₁ Z₁ C : Type u}

/-- The paired-witness disjunctive relation matching `paper.md:196` verbatim:
`R((x₀, x₁), (w₀, w₁)) ↔ R₀ w₀ x₀ ∨ R₁ w₁ x₁`. -/
def pairedOrRelation (R₀ : X₀ → Y₀ → Prop) (R₁ : X₁ → Y₁ → Prop) :
    X₀ × X₁ → Y₀ × Y₁ → Prop :=
  fun w y ↦ R₀ w.1 y.1 ∨ R₁ w.2 y.2

/-- Characterization of `pairedOrRelation`. -/
theorem pairedOrRelation_iff (R₀ : X₀ → Y₀ → Prop) (R₁ : X₁ → Y₁ → Prop)
    (w : X₀ × X₁) (y : Y₀ × Y₁) :
    pairedOrRelation R₀ R₁ w y ↔ R₀ w.1 y.1 ∨ R₁ w.2 y.2 :=
  Iff.rfl

variable [AddCommGroup C] [Fintype C] [DecidableEq C]

/-- The verbatim five-step OR-composition protocol from `paper.md:198-204`:
the prover takes a witness pair `(w₀, w₁)` with `R₀ w₀ x₀ ∨ R₁ w₁ x₁`, simulates the branch
without a witness, commits honestly on the witnessed branch, sends `(a₀, a₁)`, answers challenge
`c` with `(c₀, c₁, z₀, z₁)` satisfying `c = c₀ + c₁`, and the verifier checks `c = c₀ + c₁` and
both accepting component transcripts `(a₀, c₀, z₀)` and `(a₁, c₁, z₁)`. -/
noncomputable def pairedOrProof (R₀ : X₀ → Y₀ → Prop)
    (P₀ : SigmaProtocol X₀ Y₀ T₀ C Z₀) (P₁ : SigmaProtocol X₁ Y₁ T₁ C Z₁)
    (simulate₀ : Y₀ → C → PMF (T₀ × Z₀)) (simulate₁ : Y₁ → C → PMF (T₁ × Z₁)) :
    SigmaProtocol (X₀ × X₁) (Y₀ × Y₁) (T₀ × T₁) C (C × C × Z₀ × Z₁) where
  State := (P₀.State × C × Z₁) ⊕ (P₁.State × C × Z₀)
  commit w y := by
    classical
    exact if R₀ w.1 y.1 then
      do
        let c₁ ← PMF.uniformOfFintype C
        let b ← simulate₁ y.2 c₁
        let a ← P₀.commit w.1 y.1
        return ((a.1, b.1), .inl (a.2, c₁, b.2))
    else
      do
        let c₀ ← PMF.uniformOfFintype C
        let a ← simulate₀ y.1 c₀
        let b ← P₁.commit w.2 y.2
        return ((a.1, b.1), .inr (b.2, c₀, a.2))
  respond w y s c := match s with
    | .inl (s₀, c₁, z₁) => (c - c₁, c₁, P₀.respond w.1 y.1 s₀ (c - c₁), z₁)
    | .inr (s₁, c₀, z₀) => (c₀, c - c₀, z₀, P₁.respond w.2 y.2 s₁ (c - c₀))
  verify y t c
    | (c₀, c₁, z₀, z₁) =>
      decide (c = c₀ + c₁) && P₀.verify y.1 t.1 c₀ z₀ && P₁.verify y.2 t.2 c₁ z₁

/-- The paired-witness extractor for `pairedOrProof`: given two accepting transcripts with
distinct challenges `c ≠ c'`, either `c₀ ≠ c₀'` (extracting `w₀` for `R₀`) or `c₁ ≠ c₁'`
(extracting `w₁` for `R₁`), filling the unused slot with `default`. -/
def pairedOrExtract {W₀ W₁ : Type u} [Inhabited W₀] [Inhabited W₁]
    (extract₀ : Y₀ → T₀ → C → Z₀ → C → Z₀ → W₀)
    (extract₁ : Y₁ → T₁ → C → Z₁ → C → Z₁ → W₁)
    (y : Y₀ × Y₁) (t : T₀ × T₁) (_ : C) (z : C × C × Z₀ × Z₁)
    (_ : C) (z' : C × C × Z₀ × Z₁) : W₀ × W₁ :=
  let (c₀, c₁, z₀, z₁) := z
  let (c₀', c₁', z₀', z₁') := z'
  if c₀ = c₀' then
    (default, extract₁ y.2 t.2 c₁ z₁ c₁' z₁')
  else
    (extract₀ y.1 t.1 c₀ z₀ c₀' z₀', default)

/-- The simulator for `pairedOrProof`: sample uniform `c₀`, set `c₁ = c - c₀`, and run both
component simulators independently. -/
noncomputable def pairedOrSimulate
    (simulate₀ : Y₀ → C → PMF (T₀ × Z₀)) (simulate₁ : Y₁ → C → PMF (T₁ × Z₁))
    (y : Y₀ × Y₁) (c : C) : PMF ((T₀ × T₁) × C × C × Z₀ × Z₁) := do
  let c₀ ← PMF.uniformOfFintype C
  let a ← simulate₀ y.1 c₀
  let b ← simulate₁ y.2 (c - c₀)
  return ((a.1, b.1), c₀, c - c₀, a.2, b.2)

variable {P₀ : SigmaProtocol X₀ Y₀ T₀ C Z₀} {P₁ : SigmaProtocol X₁ Y₁ T₁ C Z₁}
  {R₀ : X₀ → Y₀ → Prop} {R₁ : X₁ → Y₁ → Prop}
  {simulate₀ : Y₀ → C → PMF (T₀ × Z₀)} {simulate₁ : Y₁ → C → PMF (T₁ × Z₁)}

/-- Acceptance characterization of `pairedOrProof` (`paper.md:204`): `c = c₀ + c₁` and both
component conversations `(a₀, c₀, z₀)` and `(a₁, c₁, z₁)` accept. -/
theorem pairedOrProof_accepts_iff {y : Y₀ × Y₁} {t : T₀ × T₁} {c c₀ c₁ : C}
    {z₀ : Z₀} {z₁ : Z₁} :
    (pairedOrProof R₀ P₀ P₁ simulate₀ simulate₁).Accepts y t c (c₀, c₁, z₀, z₁) ↔
      c = c₀ + c₁ ∧ P₀.Accepts y.1 t.1 c₀ z₀ ∧ P₁.Accepts y.2 t.2 c₁ z₁ := by
  simp only [Accepts, pairedOrProof, Bool.and_eq_true, decide_eq_true_eq, and_assoc]

private theorem pairedOrProof_transcript_of_left {w : X₀ × X₁} {y : Y₀ × Y₁}
    (hw₀ : R₀ w.1 y.1) (c : C) :
    (pairedOrProof R₀ P₀ P₁ simulate₀ simulate₁).transcript w y c = do
      let c₁ ← PMF.uniformOfFintype C
      let b ← simulate₁ y.2 c₁
      let a ← P₀.transcript w.1 y.1 (c - c₁)
      return ((a.1, b.1), c - c₁, c₁, a.2, b.2) := by
  classical
  simp only [pmf_norm, SigmaProtocol.transcript, pairedOrProof, hw₀, ↓reduceIte]

private theorem pairedOrProof_transcript_of_not_left {w : X₀ × X₁} {y : Y₀ × Y₁}
    (hw₀ : ¬ R₀ w.1 y.1) (c : C) :
    (pairedOrProof R₀ P₀ P₁ simulate₀ simulate₁).transcript w y c = do
      let c₀ ← PMF.uniformOfFintype C
      let a ← simulate₀ y.1 c₀
      let b ← P₁.transcript w.2 y.2 (c - c₀)
      return ((a.1, b.1), c₀, c - c₀, a.2, b.2) := by
  classical
  simp only [pmf_norm, SigmaProtocol.transcript, pairedOrProof, hw₀, ↓reduceIte]

/-- **Theorem 1 (paired-witness OR-composition), completeness** (`paper.md:196-205`). -/
theorem theorem_1_paired_or_complete
    (h₀ : P₀.Complete R₀) (h₁ : P₁.Complete R₁)
    (hs₀ : P₀.SpecialHVZK R₀ simulate₀) (hs₁ : P₁.SpecialHVZK R₁ simulate₁) :
    (pairedOrProof R₀ P₀ P₁ simulate₀ simulate₁).Complete (pairedOrRelation R₀ R₁) := by
  intro w y hwy c tz htz
  by_cases hw₀ : R₀ w.1 y.1
  · rw [pairedOrProof_transcript_of_left hw₀] at htz
    simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at htz
    obtain ⟨c₁, -, b, hb, a, ha, rfl⟩ := htz
    exact pairedOrProof_accepts_iff.mpr
      ⟨(sub_add_cancel c c₁).symm, h₀ w.1 y.1 hw₀ (c - c₁) a ha, hs₁.accepts y.2 c₁ b hb⟩
  · have hw₁ : R₁ w.2 y.2 := hwy.resolve_left hw₀
    rw [pairedOrProof_transcript_of_not_left hw₀] at htz
    simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at htz
    obtain ⟨c₀, -, a, ha, b, hb, rfl⟩ := htz
    exact pairedOrProof_accepts_iff.mpr
      ⟨(add_sub_cancel c₀ c).symm, hs₀.accepts y.1 c₀ a ha, h₁ w.2 y.2 hw₁ (c - c₀) b hb⟩

/-- **Theorem 1 (paired-witness OR-composition), special soundness** (`paper.md:196-205`). -/
theorem theorem_1_paired_or_specialSoundness
    {W₀ W₁ : Type u} [Inhabited W₀] [Inhabited W₁]
    {R₀' : W₀ → Y₀ → Prop} {R₁' : W₁ → Y₁ → Prop}
    {extract₀ : Y₀ → T₀ → C → Z₀ → C → Z₀ → W₀}
    {extract₁ : Y₁ → T₁ → C → Z₁ → C → Z₁ → W₁}
    (h₀ : P₀.SpecialSoundness R₀' extract₀) (h₁ : P₁.SpecialSoundness R₁' extract₁) :
    (pairedOrProof R₀ P₀ P₁ simulate₀ simulate₁).SpecialSoundness
      (pairedOrRelation R₀' R₁') (pairedOrExtract extract₀ extract₁) := by
  rintro y t c ⟨c₀, c₁, z₀, z₁⟩ c' ⟨c₀', c₁', z₀', z₁'⟩ hc hz hz'
  rw [pairedOrProof_accepts_iff] at hz hz'
  obtain ⟨hc_eq, ha₀, ha₁⟩ := hz
  obtain ⟨hc'_eq, ha₀', ha₁'⟩ := hz'
  by_cases h0 : c₀ = c₀'
  · have h1 : c₁ ≠ c₁' := by
      intro heq
      apply hc
      rw [hc_eq, hc'_eq, h0, heq]
    right
    simp only [pairedOrExtract, h0, ↓reduceIte]
    exact h₁ y.2 t.2 c₁ z₁ c₁' z₁' h1 ha₁ ha₁'
  · left
    simp only [pairedOrExtract, h0, ↓reduceIte]
    exact h₀ y.1 t.1 c₀ z₀ c₀' z₀' h0 ha₀ ha₀'

/-- **Theorem 1 (paired-witness OR-composition), special HVZK** (`paper.md:196-205`). -/
theorem theorem_1_paired_or_specialHVZK
    (hs₀ : P₀.SpecialHVZK R₀ simulate₀) (hs₁ : P₁.SpecialHVZK R₁ simulate₁) :
    (pairedOrProof R₀ P₀ P₁ simulate₀ simulate₁).SpecialHVZK
      (pairedOrRelation R₀ R₁) (pairedOrSimulate simulate₀ simulate₁) where
  accepts y c tz htz := by
    simp only [pairedOrSimulate, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at htz
    obtain ⟨c₀, -, a, ha, b, hb, rfl⟩ := htz
    exact pairedOrProof_accepts_iff.mpr
      ⟨(add_sub_cancel c₀ c).symm, hs₀.accepts y.1 c₀ a ha, hs₁.accepts y.2 (c - c₀) b hb⟩
  transcript_eq w y hwy c := by
    by_cases hw₀ : R₀ w.1 y.1
    · rw [pairedOrProof_transcript_of_left hw₀, pairedOrSimulate]
      simp only [← hs₀.transcript_eq w.1 y.1 hw₀, PMF.monad_bind_eq_bind,
        PMF.monad_pure_eq_pure]
      conv_lhs => rw [← PMF.uniformOfFintype_map_sub_left c, PMF.bind_map]
      simp only [Function.comp_def, sub_sub_cancel]
      exact congrArg _ (funext fun _ ↦ PMF.bind_comm _ _ _)
    · have hw₁ : R₁ w.2 y.2 := hwy.resolve_left hw₀
      rw [pairedOrProof_transcript_of_not_left hw₀, pairedOrSimulate]
      simp only [hs₁.transcript_eq w.2 y.2 hw₁]

end PairedOr

end Papers.arxiv_2410_09169
