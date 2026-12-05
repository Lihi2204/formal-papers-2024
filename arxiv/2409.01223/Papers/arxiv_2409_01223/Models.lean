module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan Hao Ling, Jonathan Scarlett, "Exact
   Error Exponents of Concatenated Codes for DNA Storage", arXiv:2409.01223,
   https://arxiv.org/abs/2409.01223, DOI: https://doi.org/10.1109/tit.2025.3581559. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import TauCeti.Probability.Distributions.Uniform.Finite
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Concatenated DNA Storage Coding Models and Sequencing Error Channels

This module formalizes the mathematical objects and core structural properties of the
concatenated coding class for DNA storage introduced by Ling and Scarlett (`arXiv:2409.01223`)
under standard Lean axioms:

1. **Sequencing channels and inner codes**: discrete sequencing channels `W : (Fin L → 𝒳) → PMF 𝒴`
   with arbitrary output spaces `𝒴`, distinct-codeword inner codes `InnerCode 𝒳 L 𝒴 Q`, induced
   inner transition kernels `innerTransition`, per-codeword and maximal inner error probabilities
   `innerCodewordErrProb` and `maxInnerErrProb`, and achievable inner rates `AchievesInnerRate` /
   `IsAchievableInnerRate`.
2. **Outer codebooks, multinomial sampling, and separate inner/outer coding protocols**:
   multiset outer codewords `OuterCodeword Q M` and codebooks `OuterCodebook Q M J`, multiset-free
   (`IsMultisetFree`) and index-based (`IsIndexBased`) codebooks with `IsIndexBased.isMultisetFree`,
   single-draw multinomial sampling `singleSamplePMF`, finite product sampling `sampleLaw` (bridged
   to `Measure.pi` and `ProbabilityTheory.uniformOn`), product kernels `prodKernelPMF`, channel
   output laws `outputLaw` and joint sample-output laws `jointSampleOutputLaw`, conditional and
   average error probabilities `condErrProb` / `avgErrProb`, deterministic decoder optimality
   (`exists_detDecoder_avgErrProb_le`), Markov post-processing (`avgErrProb_postprocess`),
   and optimal error probabilities `optErrProb`, `optErrProbNoMultiset`, `optErrProbIndexBased`,
   `optConcatErrProb`, and `optConcatErrProbIndexBased`.
3. **Sequencing error channel families**: noiseless (`noiselessChannel`), erasure
   (`erasureChannel`), random replacement (`randomChannel`), and worst-case adversarial
   (`IsAdversarialStrategy`, `bernoulliErrorsPMF`, `advOutputLaw`, `advErrProb`,
   `worstCaseAdvErrProb`, `optAdversarialErrProb`, `optAdversarialErrProbNoMultiset`) channels,
   together with exact ordering inequalities (`optNoiselessErrProb_le_optConcatErrProb`,
   `optErasureErrProb_le_optRandomErrProb`, `optNoiselessErrProb_le_optAdversarialErrProb`,
   `optRandomErrProb_le_optAdversarialErrProb`).
4. **Non-vacuity witnesses**: an explicit index-based codebook for `Q = 4, M = 2, J = 4, N = 2`
   exhibiting joint satisfiability across all channel classes.

## Main declarations

- `Papers.arxiv_2409_01223.InnerCode`, `Papers.arxiv_2409_01223.innerTransition`,
  `Papers.arxiv_2409_01223.innerCodewordErrProb`,
  `Papers.arxiv_2409_01223.innerCodewordErrProb_eq_measureReal`,
  `Papers.arxiv_2409_01223.maxInnerErrProb`,
  `Papers.arxiv_2409_01223.AchievesInnerRate`,
  `Papers.arxiv_2409_01223.IsAchievableInnerRate`.
- `Papers.arxiv_2409_01223.OuterCodeword`, `Papers.arxiv_2409_01223.OuterCodebook`,
  `Papers.arxiv_2409_01223.IsMultisetFree`, `Papers.arxiv_2409_01223.IsIndexBased`,
  `Papers.arxiv_2409_01223.IsIndexBased.isMultisetFree`,
  `Papers.arxiv_2409_01223.uniformFinPMF`, `Papers.arxiv_2409_01223.singleSamplePMF`,
  `Papers.arxiv_2409_01223.singleSamplePMF_eq_map_uniform`,
  `Papers.arxiv_2409_01223.sampleLaw`, `Papers.arxiv_2409_01223.prodKernelPMF`,
  `Papers.arxiv_2409_01223.sampleLaw_toMeasure`,
  `Papers.arxiv_2409_01223.sampleLaw_uniform_toMeasure`,
  `Papers.arxiv_2409_01223.outputLaw`, `Papers.arxiv_2409_01223.jointSampleOutputLaw`.
- `Papers.arxiv_2409_01223.condErrProb`, `Papers.arxiv_2409_01223.avgErrProb`,
  `Papers.arxiv_2409_01223.detDecoder`,
  `Papers.arxiv_2409_01223.exists_detDecoder_avgErrProb_le`,
  `Papers.arxiv_2409_01223.avgErrProb_postprocess`,
  `Papers.arxiv_2409_01223.optErrProb`, `Papers.arxiv_2409_01223.optErrProbNoMultiset`,
  `Papers.arxiv_2409_01223.optErrProbIndexBased`,
  `Papers.arxiv_2409_01223.optConcatErrProb`,
  `Papers.arxiv_2409_01223.optConcatErrProbIndexBased`,
  `Papers.arxiv_2409_01223.optErrProb_mono_postprocess`.
- `Papers.arxiv_2409_01223.noiselessChannel`, `Papers.arxiv_2409_01223.erasureChannel`,
  `Papers.arxiv_2409_01223.randomChannel`,
  `Papers.arxiv_2409_01223.erasureChannel_bind_fill_eq_randomChannel`,
  `Papers.arxiv_2409_01223.optErasureErrProb_le_optRandomErrProb`,
  `Papers.arxiv_2409_01223.IsAdversarialStrategy`,
  `Papers.arxiv_2409_01223.bernoulliErrorsPMF`, `Papers.arxiv_2409_01223.advOutputLaw`,
  `Papers.arxiv_2409_01223.advErrProb`, `Papers.arxiv_2409_01223.worstCaseAdvErrProb`,
  `Papers.arxiv_2409_01223.optAdversarialErrProb`,
  `Papers.arxiv_2409_01223.optRandomErrProb_le_optAdversarialErrProb`.
- `Papers.arxiv_2409_01223.witnessIndexBasedCodebook`,
  `Papers.arxiv_2409_01223.witnessIndexBasedCodebook_isIndexBased`,
  `Papers.arxiv_2409_01223.witness_channel_ordering`.

## Source correspondence

- `isit_part.tex` (`arXiv:2409.01223`):
  - `\label{def:concat_class}`: `InnerCode`, `innerTransition`, `innerCodewordErrProb`,
    `maxInnerErrProb`, `AchievesInnerRate`, `IsAchievableInnerRate`.
  - `\label{dfn:use_inner}`: `OuterCodeword`, `OuterCodebook`, `singleSamplePMF`, `sampleLaw`,
    `outputLaw`, `condErrProb`, `avgErrProb`, `optConcatErrProb`.
  - `\label{dfn:index_based}`: `IsIndexBased`, `IsIndexBased.isMultisetFree`,
    `optErrProbIndexBased`, `optConcatErrProbIndexBased`.
- `main.tex` (`arXiv:2409.01223`):
  - `\label{sec:lowrate_seq}` (Erasure, Adversarial, Random models): `erasureChannel`,
    `optErasureErrProb`, `randomChannel`, `optRandomErrProb`, `IsAdversarialStrategy`,
    `bernoulliErrorsPMF`, `advOutputLaw`, `advErrProb`, `worstCaseAdvErrProb`,
    `optAdversarialErrProb`.

## Formalization Notes

None in this definitions and structural-properties module.
-/

public section

namespace Papers.arxiv_2409_01223

open Filter MeasureTheory ProbabilityTheory unitInterval
open scoped BigOperators ENNReal Finset Function NNReal Topology

private lemma sum_pmf_eq_one {α : Type*} [Fintype α] (P : PMF α) : ∑ a : α, P a = 1 :=
  (tsum_fintype (L := SummationFilter.unconditional α) (fun a ↦ P a)).symm.trans P.tsum_coe

private lemma one_sub_pmf_toReal_nonneg {α : Type*} (P : PMF α) (a : α) :
    0 ≤ 1 - (P a).toReal := by
  have hle : (P a).toReal ≤ 1 :=
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using P.coe_le_one a)
  linarith

private lemma one_sub_pmf_toReal_le_one {α : Type*} (P : PMF α) (a : α) :
    1 - (P a).toReal ≤ 1 := by
  linarith [ENNReal.toReal_nonneg (a := P a)]

private lemma avg_le_one_of_le_one {J : ℕ} {f : Fin J → ℝ} (hf : ∀ m, f m ≤ 1) :
    (J : ℝ)⁻¹ * ∑ m : Fin J, f m ≤ 1 := by
  rcases Nat.eq_zero_or_pos J with rfl | hJ
  · simp
  · have hsum : ∑ m : Fin J, f m ≤ J :=
      (Finset.sum_le_sum fun m _ ↦ hf m).trans_eq (by simp)
    calc
      (J : ℝ)⁻¹ * ∑ m : Fin J, f m ≤ (J : ℝ)⁻¹ * J :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 1 := inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hJ.ne')

private lemma toNNReal_add_symm (p : I) :
    (unitInterval.toNNReal p : ℝ≥0∞) + (unitInterval.toNNReal (σ p) : ℝ≥0∞) = 1 := by
  rw [← ENNReal.coe_add]
  have hadd : unitInterval.toNNReal p + unitInterval.toNNReal (σ p) = 1 := by
    ext
    change (p : ℝ) + (1 - (p : ℝ)) = 1
    ring
  rw [hadd, ENNReal.coe_one]

/-! ### 1. Sequencing Channels and Inner Codes -/

section InnerCode

/-- An inner code of size `Q` for a sequencing channel with molecule length `L`, input alphabet
`𝒳`, and arbitrary output space `𝒴`: an injection of `Q` distinct length-`L` molecules together
with an inner decoding function from `𝒴` to `Fin Q`. -/
@[ext]
structure InnerCode (𝒳 : Type*) (L : ℕ) (𝒴 : Type*) (Q : ℕ) where
  /-- Injection assigning each inner codeword index to a distinct length-`L` molecule. -/
  codebook : Fin Q ↪ (Fin L → 𝒳)
  /-- Inner decoder mapping a sequencing channel output back to an inner codeword index. -/
  decode : 𝒴 → Fin Q

/-- The effective `Fin Q → PMF (Fin Q)` transition kernel obtained by transmitting an inner
codeword through sequencing channel `W` and applying the inner decoder `C.decode`. -/
noncomputable def innerTransition {𝒳 𝒴 : Type*} {L Q : ℕ}
    (W : (Fin L → 𝒳) → PMF 𝒴) (C : InnerCode 𝒳 L 𝒴 Q) : Fin Q → PMF (Fin Q) :=
  fun x ↦ (W (C.codebook x)).map C.decode

theorem innerTransition_def {𝒳 𝒴 : Type*} {L Q : ℕ}
    (W : (Fin L → 𝒳) → PMF 𝒴) (C : InnerCode 𝒳 L 𝒴 Q) (x : Fin Q) :
    innerTransition W C x = (W (C.codebook x)).map C.decode := by rfl

/-- The inner decoding error probability for codeword `x : Fin Q` under sequencing channel `W` and
inner code `C`: `1 - P(D(Y) = x | X = codebook x)`. -/
noncomputable def innerCodewordErrProb {𝒳 𝒴 : Type*} {L Q : ℕ}
    (W : (Fin L → 𝒳) → PMF 𝒴) (C : InnerCode 𝒳 L 𝒴 Q) (x : Fin Q) : ℝ :=
  1 - (innerTransition W C x x).toReal

theorem innerCodewordErrProb_def {𝒳 𝒴 : Type*} {L Q : ℕ}
    (W : (Fin L → 𝒳) → PMF 𝒴) (C : InnerCode 𝒳 L 𝒴 Q) (x : Fin Q) :
    innerCodewordErrProb W C x = 1 - (innerTransition W C x x).toReal := by rfl

/-- `innerCodewordErrProb W C x` is nonnegative. -/
theorem innerCodewordErrProb_nonneg {𝒳 𝒴 : Type*} {L Q : ℕ}
    (W : (Fin L → 𝒳) → PMF 𝒴) (C : InnerCode 𝒳 L 𝒴 Q) (x : Fin Q) :
    0 ≤ innerCodewordErrProb W C x :=
  one_sub_pmf_toReal_nonneg _ _

/-- `innerCodewordErrProb W C x` is at most `1`. -/
theorem innerCodewordErrProb_le_one {𝒳 𝒴 : Type*} {L Q : ℕ}
    (W : (Fin L → 𝒳) → PMF 𝒴) (C : InnerCode 𝒳 L 𝒴 Q) (x : Fin Q) :
    innerCodewordErrProb W C x ≤ 1 :=
  one_sub_pmf_toReal_le_one _ _

/-- When `𝒴` carries a discrete measurable space (every set measurable), the inner codeword error
probability equals the real measure of `{y | C.decode y ≠ x}` under `(W (C.codebook x)).toMeasure`.
-/
theorem innerCodewordErrProb_eq_measureReal {𝒳 𝒴 : Type*} [MeasurableSpace 𝒴]
    [DiscreteMeasurableSpace 𝒴] {L Q : ℕ}
    (W : (Fin L → 𝒳) → PMF 𝒴) (C : InnerCode 𝒳 L 𝒴 Q) (x : Fin Q) :
    innerCodewordErrProb W C x = (W (C.codebook x)).toMeasure.real {y | C.decode y ≠ x} := by
  have : IsProbabilityMeasure (W (C.codebook x)).toMeasure := PMF.toMeasure.isProbabilityMeasure _
  have hcompl : {y : 𝒴 | C.decode y ≠ x} = (C.decode ⁻¹' {x})ᶜ := by ext y; simp
  have hmeas : Measurable C.decode := fun _ _ ↦ MeasurableSet.of_discrete
  rw [innerCodewordErrProb_def, hcompl, probReal_compl_eq_one_sub MeasurableSet.of_discrete]
  congr 1
  rw [Measure.real, ← PMF.toMeasure_map_apply C.decode (W (C.codebook x)) {x} hmeas
    (measurableSet_singleton x),
    PMF.toMeasure_apply_singleton _ x (measurableSet_singleton x), innerTransition_def]

/-- Maximal inner decoding error probability over all `Q` codewords of `C` (`0` when `Q = 0`). -/
noncomputable def maxInnerErrProb {𝒳 𝒴 : Type*} {L Q : ℕ}
    (W : (Fin L → 𝒳) → PMF 𝒴) (C : InnerCode 𝒳 L 𝒴 Q) : ℝ :=
  if h : 0 < Q then
    Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp h))
      (fun x ↦ innerCodewordErrProb W C x)
  else 0

theorem maxInnerErrProb_def {𝒳 𝒴 : Type*} {L Q : ℕ}
    (W : (Fin L → 𝒳) → PMF 𝒴) (C : InnerCode 𝒳 L 𝒴 Q) :
    maxInnerErrProb W C =
      if h : 0 < Q then
        Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp h))
          (fun x ↦ innerCodewordErrProb W C x)
      else 0 := by rfl

/-- Every codeword's inner error probability is bounded above by `maxInnerErrProb`. -/
theorem innerCodewordErrProb_le_maxInnerErrProb {𝒳 𝒴 : Type*} {L Q : ℕ}
    (W : (Fin L → 𝒳) → PMF 𝒴) (C : InnerCode 𝒳 L 𝒴 Q) (x : Fin Q) :
    innerCodewordErrProb W C x ≤ maxInnerErrProb W C := by
  rw [maxInnerErrProb_def, dite_eq_left (Fin.pos x)]
  exact Finset.le_sup' (fun x ↦ innerCodewordErrProb W C x) (Finset.mem_univ x)

/-- `maxInnerErrProb W C` is nonnegative. -/
theorem maxInnerErrProb_nonneg {𝒳 𝒴 : Type*} {L Q : ℕ}
    (W : (Fin L → 𝒳) → PMF 𝒴) (C : InnerCode 𝒳 L 𝒴 Q) :
    0 ≤ maxInnerErrProb W C := by
  rw [maxInnerErrProb_def]
  split_ifs with hQ
  · exact (innerCodewordErrProb_nonneg W C ⟨0, hQ⟩).trans
      (Finset.le_sup' (fun x ↦ innerCodewordErrProb W C x) (Finset.mem_univ ⟨0, hQ⟩))
  · exact le_rfl

/-- `maxInnerErrProb W C` is at most `1`. -/
theorem maxInnerErrProb_le_one {𝒳 𝒴 : Type*} {L Q : ℕ}
    (W : (Fin L → 𝒳) → PMF 𝒴) (C : InnerCode 𝒳 L 𝒴 Q) :
    maxInnerErrProb W C ≤ 1 := by
  rw [maxInnerErrProb_def]
  split_ifs with hQ
  · exact Finset.sup'_le _ _ fun x _ ↦ innerCodewordErrProb_le_one W C x
  · exact zero_le_one

/-- For `0 < Q`, `maxInnerErrProb W C ≤ b` iff every codeword has error probability at most `b`. -/
theorem maxInnerErrProb_le_iff {𝒳 𝒴 : Type*} {L Q : ℕ} (hQ : 0 < Q)
    (W : (Fin L → 𝒳) → PMF 𝒴) (C : InnerCode 𝒳 L 𝒴 Q) {b : ℝ} :
    maxInnerErrProb W C ≤ b ↔ ∀ x : Fin Q, innerCodewordErrProb W C x ≤ b := by
  rw [maxInnerErrProb_def, dite_eq_left hQ, Finset.sup'_le_iff]
  simp

/-- A sequence of inner codes `C L` of size `⌊exp (R_in * L)⌋₊` achieves inner rate `R_in` on the
family of sequencing channels `W L` if its maximal inner error probability vanishes as `L → ∞`. -/
def AchievesInnerRate {𝒳 : Type*} {𝒴 : ℕ → Type*}
    (W : ∀ L, (Fin L → 𝒳) → PMF (𝒴 L)) (R_in : ℝ)
    (C : ∀ L, InnerCode 𝒳 L (𝒴 L) ⌊Real.exp (R_in * L)⌋₊) : Prop :=
  Tendsto (fun L ↦ maxInnerErrProb (W L) (C L)) atTop (𝓝 0)

@[simp, grind =]
theorem achievesInnerRate_iff {𝒳 : Type*} {𝒴 : ℕ → Type*}
    (W : ∀ L, (Fin L → 𝒳) → PMF (𝒴 L)) (R_in : ℝ)
    (C : ∀ L, InnerCode 𝒳 L (𝒴 L) ⌊Real.exp (R_in * L)⌋₊) :
    AchievesInnerRate W R_in C ↔ Tendsto (fun L ↦ maxInnerErrProb (W L) (C L)) atTop (𝓝 0) := by rfl

/-- An inner rate `R_in` is achievable for the sequencing channel family `W` if there exists a
sequence of inner codes achieving `R_in`. -/
def IsAchievableInnerRate {𝒳 : Type*} {𝒴 : ℕ → Type*}
    (W : ∀ L, (Fin L → 𝒳) → PMF (𝒴 L)) (R_in : ℝ) : Prop :=
  ∃ C : ∀ L, InnerCode 𝒳 L (𝒴 L) ⌊Real.exp (R_in * L)⌋₊, AchievesInnerRate W R_in C

@[simp, grind =]
theorem isAchievableInnerRate_iff {𝒳 : Type*} {𝒴 : ℕ → Type*}
    (W : ∀ L, (Fin L → 𝒳) → PMF (𝒴 L)) (R_in : ℝ) :
    IsAchievableInnerRate W R_in ↔
      ∃ C : ∀ L, InnerCode 𝒳 L (𝒴 L) ⌊Real.exp (R_in * L)⌋₊, AchievesInnerRate W R_in C := by rfl

end InnerCode

/-! ### 2. Outer Codebooks, Multinomial Sampling, and Separate Coding Protocols -/

section OuterCodebooks

/-- An outer codeword over `Q` inner molecules: a multiset of `M` elements of `Fin Q`. -/
abbrev OuterCodeword (Q M : ℕ) := {A : Multiset (Fin Q) // A.card = M}

/-- An outer codebook encoding `J` messages into size-`M` multisets over `Fin Q`. -/
abbrev OuterCodebook (Q M J : ℕ) := Fin J → OuterCodeword Q M

/-- An outer codebook is multiset-free (simple) if every codeword has no repeated molecules. -/
def IsMultisetFree {Q M J : ℕ} (C : OuterCodebook Q M J) : Prop :=
  ∀ m : Fin J, (C m).1.Nodup

@[simp, grind =]
theorem isMultisetFree_iff {Q M J : ℕ} (C : OuterCodebook Q M J) :
    IsMultisetFree C ↔ ∀ m : Fin J, (C m).1.Nodup := by rfl

/-- Convert a family of size-`M` `Finset`s over `Fin Q` into a multiset-free `OuterCodebook`. -/
def outerCodebookOfFinsets {Q M J : ℕ} (A : Fin J → {s : Finset (Fin Q) // s.card = M}) :
    OuterCodebook Q M J :=
  fun m ↦ ⟨(A m).1.val, (A m).2⟩

@[simp, grind =]
theorem outerCodebookOfFinsets_apply {Q M J : ℕ}
    (A : Fin J → {s : Finset (Fin Q) // s.card = M}) (m : Fin J) :
    (outerCodebookOfFinsets A m).1 = (A m).1.val := by rfl

/-- Every outer codebook constructed from `Finset`s is multiset-free. -/
theorem isMultisetFree_outerCodebookOfFinsets {Q M J : ℕ}
    (A : Fin J → {s : Finset (Fin Q) // s.card = M}) :
    IsMultisetFree (outerCodebookOfFinsets A) :=
  fun m ↦ (A m).1.nodup

/-- Extract a family of size-`M` `Finset`s from a multiset-free `OuterCodebook`. -/
def finsetsOfIsMultisetFree {Q M J : ℕ} {C : OuterCodebook Q M J} (hC : IsMultisetFree C) :
    Fin J → {s : Finset (Fin Q) // s.card = M} :=
  fun m ↦ ⟨⟨(C m).1, hC m⟩, (C m).2⟩

@[simp, grind =]
theorem outerCodebookOfFinsets_finsetsOfIsMultisetFree {Q M J : ℕ}
    {C : OuterCodebook Q M J} (hC : IsMultisetFree C) :
    outerCodebookOfFinsets (finsetsOfIsMultisetFree hC) = C := by
  funext m
  exact Subtype.ext rfl

/-- An outer codebook `C` is index-based if there exist `M` pairwise disjoint equal-size blocks
`B : Fin M → Finset (Fin Q)` such that every codeword picks exactly one molecule from each `B i`.
-/
def IsIndexBased {Q M J : ℕ} (C : OuterCodebook Q M J) : Prop :=
  ∃ (B : Fin M → Finset (Fin Q)) (b : ℕ),
    Pairwise (Disjoint on B) ∧ (∀ i, (B i).card = b) ∧
      ∀ m, ∃ f : Fin M → Fin Q, (∀ i, f i ∈ B i) ∧ (C m).1 = Finset.univ.val.map f

@[simp, grind =]
theorem isIndexBased_iff {Q M J : ℕ} (C : OuterCodebook Q M J) :
    IsIndexBased C ↔
      ∃ (B : Fin M → Finset (Fin Q)) (b : ℕ),
        Pairwise (Disjoint on B) ∧ (∀ i, (B i).card = b) ∧
          ∀ m, ∃ f : Fin M → Fin Q, (∀ i, f i ∈ B i) ∧ (C m).1 = Finset.univ.val.map f := by rfl

/-- Every index-based outer codebook is multiset-free: distinct blocks are disjoint, so picking
one molecule per block yields `M` distinct molecules per codeword. -/
theorem IsIndexBased.isMultisetFree {Q M J : ℕ} {C : OuterCodebook Q M J}
    (hC : IsIndexBased C) : IsMultisetFree C := by
  rcases hC with ⟨B, _, hdisj, _, hmem⟩
  intro m
  rcases hmem m with ⟨f, hfB, hCm⟩
  rw [hCm]
  refine (Multiset.nodup_map_iff_of_injective ?_).mpr Finset.univ.nodup
  intro i j hij
  by_contra hne
  exact Finset.disjoint_left.mp (hdisj hne) (hfB i) (hij ▸ hfB j)

end OuterCodebooks

section SamplingLaws

/-- The uniform probability mass function on `Fin n` for `0 < n`. -/
noncomputable def uniformFinPMF {n : ℕ} (hn : 0 < n) : PMF (Fin n) :=
  PMF.ofFintype (fun _ ↦ (n : ℝ≥0∞)⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hn.ne') (ENNReal.natCast_ne_top n))

@[simp, grind =]
theorem uniformFinPMF_apply {n : ℕ} (hn : 0 < n) (i : Fin n) :
    uniformFinPMF hn i = (n : ℝ≥0∞)⁻¹ := by rfl

/-- Any multiset `A` of cardinality `M` admits an explicit listing `ℓ : Fin M → α` whose image
multiset equals `A`. -/
theorem exists_listing {α : Type*} {M : ℕ} (A : Multiset α) (hA : A.card = M) :
    ∃ ℓ : Fin M → α, Finset.univ.val.map ℓ = A := by
  obtain ⟨l, rfl⟩ := Quotient.exists_rep A
  have hl : l.length = M := hA
  refine ⟨fun i ↦ l.get (i.cast hl.symm), ?_⟩
  have hfin : (Finset.univ.val : Multiset (Fin M)) = (List.finRange M : Multiset (Fin M)) := rfl
  rw [hfin, Multiset.map_coe]
  congr 1
  exact List.ext_get (by simp [hl]) fun k _ _ ↦ by simp

/-- Single-draw multinomial sampling distribution from a nonempty multiset `A` of size `M > 0`:
each molecule `x : Fin Q` is drawn with probability `A.count x / M`. -/
noncomputable def singleSamplePMF {Q M : ℕ} (A : Multiset (Fin Q)) (hA : A.card = M) (hM : 0 < M) :
    PMF (Fin Q) :=
  PMF.ofFintype (fun x ↦ (A.count x : ℝ≥0∞) / M) (by
    have hsum : ∑ x : Fin Q, A.count x = M := by
      have hcard : A.card = ∑ x ∈ Finset.univ, A.count x := by
        rw [← Multiset.toFinset_sum_count_eq A]
        refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx ↦ ?_
        exact Multiset.count_eq_zero.mpr (by simpa using hx)
      exact hcard.symm.trans hA
    have hsumE : (∑ x : Fin Q, (A.count x : ℝ≥0∞)) = (M : ℝ≥0∞) := by
      rw [← Nat.cast_sum, hsum]
    simp_rw [ENNReal.div_eq_inv_mul]
    rw [← Finset.mul_sum, hsumE,
      ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hM.ne') (ENNReal.natCast_ne_top M)])

@[simp, grind =]
theorem singleSamplePMF_apply {Q M : ℕ} (A : Multiset (Fin Q)) (hA : A.card = M) (hM : 0 < M)
    (x : Fin Q) :
    singleSamplePMF A hA hM x = (A.count x : ℝ≥0∞) / M := by rfl

/-- Pushing `uniformFinPMF hM` forward along any listing `ℓ : Fin M → Fin Q` of `A` yields
`singleSamplePMF A hA hM`. -/
theorem singleSamplePMF_eq_map_uniform {Q M : ℕ} (A : Multiset (Fin Q)) (hA : A.card = M)
    (hM : 0 < M) {ℓ : Fin M → Fin Q} (hℓ : Finset.univ.val.map ℓ = A) :
    singleSamplePMF A hA hM = (uniformFinPMF hM).map ℓ := by
  ext x
  rw [singleSamplePMF_apply, PMF.map_apply, tsum_fintype]
  have hcount : A.count x = #{i : Fin M | ℓ i = x} := by
    rw [← hℓ, Multiset.count_map]
    simp only [Finset.card_filter]
    change (Finset.univ.val.filter fun i : Fin M ↦ x = ℓ i).card =
      ∑ i : Fin M, if ℓ i = x then 1 else 0
    rw [← Finset.card_filter]
    congr 1
    ext i
    simp [eq_comm]
  rw [hcount]
  calc
    ((#{i : Fin M | ℓ i = x} : ℕ) : ℝ≥0∞) / M
      = ∑ i : Fin M with ℓ i = x, (M : ℝ≥0∞)⁻¹ := by
        rw [Finset.sum_const, nsmul_eq_mul, ENNReal.div_eq_inv_mul, mul_comm]
    _ = ∑ i : Fin M, if x = ℓ i then uniformFinPMF hM i else 0 := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hix : ℓ i = x
        · simp [hix]
        · have hxne : x ≠ ℓ i := fun h ↦ hix h.symm
          simp [hix, hxne]
    _ = _ := Finset.sum_congr rfl fun i _ ↦ by
        by_cases h : x = ℓ i <;> simp [h]

/-- Product distribution of `N` independent draws from a `PMF` on a finite type `α`. -/
noncomputable def sampleLaw {α : Type*} [Fintype α] (N : ℕ) (P : PMF α) : PMF (Fin N → α) :=
  PMF.ofFintype (fun s ↦ ∏ r : Fin N, P (s r)) (by
    rw [← Fintype.prod_sum (fun _ : Fin N ↦ fun a : α ↦ P a)]
    exact Finset.prod_eq_one fun _ _ ↦ sum_pmf_eq_one P)

@[simp, grind =]
theorem sampleLaw_apply {α : Type*} [Fintype α] (N : ℕ) (P : PMF α) (s : Fin N → α) :
    sampleLaw N P s = ∏ r : Fin N, P (s r) := by rfl

/-- Coordinatewise `N`-fold product of a discrete Markov kernel `K : α → PMF β`. -/
noncomputable def prodKernelPMF {α β : Type*} [Fintype β] {N : ℕ}
    (K : α → PMF β) (s : Fin N → α) : PMF (Fin N → β) :=
  PMF.ofFintype (fun y ↦ ∏ r : Fin N, K (s r) (y r)) (by
    rw [← Fintype.prod_sum (fun r : Fin N ↦ fun b : β ↦ K (s r) b)]
    exact Finset.prod_eq_one fun r _ ↦ sum_pmf_eq_one (K (s r)))

@[simp, grind =]
theorem prodKernelPMF_apply {α β : Type*} [Fintype β] {N : ℕ}
    (K : α → PMF β) (s : Fin N → α) (y : Fin N → β) :
    prodKernelPMF K s y = ∏ r : Fin N, K (s r) (y r) := by rfl

/-- `sampleLaw` commutes with coordinatewise deterministic maps. -/
theorem sampleLaw_map {α β : Type*} [Fintype α] [Fintype β] (N : ℕ) (P : PMF α) (f : α → β) :
    (sampleLaw N P).map (fun s r ↦ f (s r)) = sampleLaw N (P.map f) := by
  classical
  ext y
  rw [PMF.map_apply, tsum_fintype, sampleLaw_apply]
  have hterm : ∀ r : Fin N, (P.map f) (y r) = ∑ a : α, if y r = f a then P a else 0 := fun r ↦ by
    rw [PMF.map_apply, tsum_fintype]
  simp_rw [hterm]
  rw [Fintype.prod_sum (fun r : Fin N ↦ fun a : α ↦ if y r = f a then P a else 0)]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  by_cases hsy : y = fun r ↦ f (s r)
  · rw [ite_eq_left hsy, sampleLaw_apply]
    exact Finset.prod_congr rfl fun r _ ↦ (ite_eq_left (congrFun hsy r)).symm
  · rw [ite_eq_right hsy]
    have hex : ∃ r : Fin N, y r ≠ f (s r) := by
      by_contra hall
      push Not at hall
      exact hsy (funext hall)
    rcases hex with ⟨r, hr⟩
    exact (Finset.prod_eq_zero (Finset.mem_univ r) (ite_eq_right hr)).symm

/-- `sampleLaw` commutes with coordinatewise Markov kernels (`PMF.bind`). -/
theorem sampleLaw_bind {α β : Type*} [Fintype α] [Fintype β] (N : ℕ) (P : PMF α)
    (K : α → PMF β) :
    (sampleLaw N P).bind (prodKernelPMF K) = sampleLaw N (P.bind K) := by
  ext y
  rw [PMF.bind_apply, tsum_fintype, sampleLaw_apply]
  have hterm : ∀ r : Fin N, (P.bind K) (y r) = ∑ a : α, P a * K a (y r) := fun r ↦ by
    rw [PMF.bind_apply, tsum_fintype]
  simp_rw [hterm]
  rw [Fintype.prod_sum (fun r : Fin N ↦ fun a : α ↦ P a * K a (y r))]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [sampleLaw_apply, prodKernelPMF_apply, Finset.prod_mul_distrib]

/-- The measure associated to `sampleLaw N P` equals the product measure `Measure.pi` of `N` copies
of `P.toMeasure`. -/
theorem sampleLaw_toMeasure {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (N : ℕ) (P : PMF α) :
    (sampleLaw N P).toMeasure = Measure.pi fun _ : Fin N ↦ P.toMeasure := by
  have : ∀ _ : Fin N, IsProbabilityMeasure P.toMeasure := fun _ ↦
    PMF.toMeasure.isProbabilityMeasure P
  refine Measure.ext_of_singleton fun s ↦ ?_
  rw [PMF.toMeasure_apply_singleton _ s (measurableSet_singleton s), sampleLaw_apply,
    Measure.pi_singleton]
  exact Finset.prod_congr rfl fun r _ ↦
    (PMF.toMeasure_apply_singleton _ (s r) (measurableSet_singleton (s r))).symm

/-- Pushing `sampleLaw N (uniformFinPMF hM)` to a measure recovers the uniform probability measure
on `Fin N → Fin M`, bridging directly to `ProbabilityTheory.ballsBinsLeProb`. -/
theorem sampleLaw_uniform_toMeasure {M : ℕ} (hM : 0 < M) (N : ℕ) :
    (sampleLaw N (uniformFinPMF hM)).toMeasure =
      uniformOn (Set.univ : Set (Fin N → Fin M)) := by
  have : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
  refine Measure.ext_of_singleton fun s ↦ ?_
  rw [PMF.toMeasure_apply_singleton _ s (measurableSet_singleton s), sampleLaw_apply,
    ← Finset.coe_univ, Finset.uniformOn_coe_finset_apply_singleton,
    ite_eq_left (Finset.mem_univ s), Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin]
  simp [uniformFinPMF_apply, ENNReal.inv_pow]

/-- Output distribution on `Fin N → β` obtained by drawing `N` i.i.d. molecules from `A` and
passing each independently through a discrete channel `T : Fin Q → PMF β`. -/
noncomputable def outputLaw {β : Type*} [Fintype β] {Q M : ℕ} (N : ℕ)
    (A : Multiset (Fin Q)) (hA : A.card = M) (hM : 0 < M) (T : Fin Q → PMF β) : PMF (Fin N → β) :=
  sampleLaw N ((singleSamplePMF A hA hM).bind T)

theorem outputLaw_def {β : Type*} [Fintype β] {Q M : ℕ} (N : ℕ)
    (A : Multiset (Fin Q)) (hA : A.card = M) (hM : 0 < M) (T : Fin Q → PMF β) :
    outputLaw N A hA hM T = sampleLaw N ((singleSamplePMF A hA hM).bind T) := by rfl

/-- Joint distribution on `Fin N → Fin Q × β` of the `N` sampled input molecules and their
channel outputs. -/
noncomputable def jointSampleOutputLaw {β : Type*} [Fintype β] {Q M : ℕ} (N : ℕ)
    (A : Multiset (Fin Q)) (hA : A.card = M) (hM : 0 < M) (T : Fin Q → PMF β) :
    PMF (Fin N → Fin Q × β) :=
  sampleLaw N ((singleSamplePMF A hA hM).bind fun x ↦ (T x).map fun y ↦ (x, y))

/-- The input-molecule marginal of `jointSampleOutputLaw` equals
`sampleLaw N (singleSamplePMF A hA hM)`. -/
theorem jointSampleOutputLaw_map_fst {β : Type*} [Fintype β] {Q M : ℕ} (N : ℕ)
    (A : Multiset (Fin Q)) (hA : A.card = M) (hM : 0 < M) (T : Fin Q → PMF β) :
    (jointSampleOutputLaw N A hA hM T).map (fun z r ↦ (z r).1) =
      sampleLaw N (singleSamplePMF A hA hM) := by
  rw [jointSampleOutputLaw, sampleLaw_map]
  congr 1
  rw [PMF.map_bind]
  have hfun : (fun a : Fin Q ↦ ((T a).map fun y ↦ (a, y)).map Prod.fst) = PMF.pure := by
    funext a
    rw [PMF.map_comp]
    exact PMF.map_const (T a) a
  rw [hfun, PMF.bind_pure]

/-- The channel-output marginal of `jointSampleOutputLaw` is `outputLaw N A hA hM T`. -/
theorem jointSampleOutputLaw_map_snd {β : Type*} [Fintype β] {Q M : ℕ} (N : ℕ)
    (A : Multiset (Fin Q)) (hA : A.card = M) (hM : 0 < M) (T : Fin Q → PMF β) :
    (jointSampleOutputLaw N A hA hM T).map (fun z r ↦ (z r).2) = outputLaw N A hA hM T := by
  rw [jointSampleOutputLaw, outputLaw_def, sampleLaw_map]
  congr 1
  rw [PMF.map_bind]
  have hfun : (fun a : Fin Q ↦ ((T a).map fun y ↦ (a, y)).map Prod.snd) = T := by
    funext a
    rw [PMF.map_comp]
    exact PMF.map_id (T a)
  rw [hfun]

end SamplingLaws

section ErrorProbabilities

/-- Conditional decoding error probability for message `m` when outer codeword `A` is transmitted
over `N` independent draws followed by channel `T` and randomized decoder `dec`. -/
noncomputable def condErrProb {β : Type*} [Fintype β] {Q M J N : ℕ}
    (hM : 0 < M) (A : OuterCodeword Q M) (T : Fin Q → PMF β)
    (dec : (Fin N → β) → PMF (Fin J)) (m : Fin J) : ℝ :=
  1 - (((outputLaw N A.1 A.2 hM T).bind dec) m).toReal

theorem condErrProb_def {β : Type*} [Fintype β] {Q M J N : ℕ}
    (hM : 0 < M) (A : OuterCodeword Q M) (T : Fin Q → PMF β)
    (dec : (Fin N → β) → PMF (Fin J)) (m : Fin J) :
    condErrProb hM A T dec m = 1 - (((outputLaw N A.1 A.2 hM T).bind dec) m).toReal := by rfl

/-- `condErrProb` is nonnegative. -/
theorem condErrProb_nonneg {β : Type*} [Fintype β] {Q M J N : ℕ}
    (hM : 0 < M) (A : OuterCodeword Q M) (T : Fin Q → PMF β)
    (dec : (Fin N → β) → PMF (Fin J)) (m : Fin J) :
    0 ≤ condErrProb hM A T dec m :=
  one_sub_pmf_toReal_nonneg _ _

/-- `condErrProb` is at most `1`. -/
theorem condErrProb_le_one {β : Type*} [Fintype β] {Q M J N : ℕ}
    (hM : 0 < M) (A : OuterCodeword Q M) (T : Fin Q → PMF β)
    (dec : (Fin N → β) → PMF (Fin J)) (m : Fin J) :
    condErrProb hM A T dec m ≤ 1 :=
  one_sub_pmf_toReal_le_one _ _

/-- Average decoding error probability across a uniformly random message `m : Fin J`. -/
noncomputable def avgErrProb {β : Type*} [Fintype β] {Q M J N : ℕ}
    (hM : 0 < M) (C : OuterCodebook Q M J) (T : Fin Q → PMF β)
    (dec : (Fin N → β) → PMF (Fin J)) : ℝ :=
  (J : ℝ)⁻¹ * ∑ m : Fin J, condErrProb hM (C m) T dec m

theorem avgErrProb_def {β : Type*} [Fintype β] {Q M J N : ℕ}
    (hM : 0 < M) (C : OuterCodebook Q M J) (T : Fin Q → PMF β)
    (dec : (Fin N → β) → PMF (Fin J)) :
    avgErrProb hM C T dec = (J : ℝ)⁻¹ * ∑ m : Fin J, condErrProb hM (C m) T dec m := by rfl

/-- `avgErrProb` is nonnegative. -/
theorem avgErrProb_nonneg {β : Type*} [Fintype β] {Q M J N : ℕ}
    (hM : 0 < M) (C : OuterCodebook Q M J) (T : Fin Q → PMF β)
    (dec : (Fin N → β) → PMF (Fin J)) :
    0 ≤ avgErrProb hM C T dec :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun m _ ↦ condErrProb_nonneg hM (C m) T dec m)

/-- `avgErrProb` is at most `1`. -/
theorem avgErrProb_le_one {β : Type*} [Fintype β] {Q M J N : ℕ}
    (hM : 0 < M) (C : OuterCodebook Q M J) (T : Fin Q → PMF β)
    (dec : (Fin N → β) → PMF (Fin J)) :
    avgErrProb hM C T dec ≤ 1 :=
  avg_le_one_of_le_one fun m ↦ condErrProb_le_one hM (C m) T dec m

/-- Embed a deterministic decoder `d : (Fin N → β) → Fin J` as a point-mass randomized decoder. -/
noncomputable def detDecoder {β : Type*} {J N : ℕ} (d : (Fin N → β) → Fin J) :
    (Fin N → β) → PMF (Fin J) :=
  fun y ↦ PMF.pure (d y)

@[simp, grind =]
theorem detDecoder_apply {β : Type*} {J N : ℕ} (d : (Fin N → β) → Fin J) (y : Fin N → β) :
    detDecoder d y = PMF.pure (d y) := by rfl

/-- For a deterministic decoder `d`, the conditional error probability equals the real measure of
the error event `{y | d y ≠ m}` under `(outputLaw N A.1 A.2 hM T).toMeasure`. -/
theorem condErrProb_detDecoder {β : Type*} [Fintype β] [MeasurableSpace β]
    [DiscreteMeasurableSpace β] {Q M J N : ℕ}
    (hM : 0 < M) (A : OuterCodeword Q M) (T : Fin Q → PMF β)
    (d : (Fin N → β) → Fin J) (m : Fin J) :
    condErrProb hM A T (detDecoder d) m =
      (outputLaw N A.1 A.2 hM T).toMeasure.real {y | d y ≠ m} := by
  have : IsProbabilityMeasure (outputLaw N A.1 A.2 hM T).toMeasure :=
    PMF.toMeasure.isProbabilityMeasure _
  have hcompl : {y : Fin N → β | d y ≠ m} = (d ⁻¹' {m})ᶜ := by ext y; simp
  rw [condErrProb_def, hcompl, probReal_compl_eq_one_sub MeasurableSet.of_discrete]
  congr 1
  have hbind : (outputLaw N A.1 A.2 hM T).bind (detDecoder d) =
      (outputLaw N A.1 A.2 hM T).map d := rfl
  rw [hbind, Measure.real,
    ← PMF.toMeasure_map_apply d (outputLaw N A.1 A.2 hM T) {m}
      (measurable_of_finite d) (measurableSet_singleton m),
    PMF.toMeasure_apply_singleton _ m (measurableSet_singleton m)]

/-- Yao's minimax / MAP deterministic optimality: for `0 < J`, every randomized decoder can be
replaced by a deterministic decoder with average error probability no larger. -/
theorem exists_detDecoder_avgErrProb_le {β : Type*} [Fintype β] {Q M J N : ℕ}
    (hM : 0 < M) (hJ : 0 < J) (C : OuterCodebook Q M J) (T : Fin Q → PMF β)
    (dec : (Fin N → β) → PMF (Fin J)) :
    ∃ d : (Fin N → β) → Fin J,
      avgErrProb hM C T (detDecoder d) ≤ avgErrProb hM C T dec := by
  classical
  have : Nonempty (Fin J) := Fin.pos_iff_nonempty.mp hJ
  have hmax : ∀ y : Fin N → β, ∃ m₀ : Fin J, ∀ m : Fin J,
      (outputLaw N (C m).1 (C m).2 hM T y).toReal ≤
        (outputLaw N (C m₀).1 (C m₀).2 hM T y).toReal := fun y ↦
    Finset.exists_max_image Finset.univ
      (fun m ↦ (outputLaw N (C m).1 (C m).2 hM T y).toReal) Finset.univ_nonempty |>.imp
        fun m₀ hm₀ ↦ fun m ↦ hm₀.2 m (Finset.mem_univ m)
  choose d hd using hmax
  refine ⟨d, ?_⟩
  rw [avgErrProb_def, avgErrProb_def]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hrewrite : ∀ (dec' : (Fin N → β) → PMF (Fin J)),
      ∑ m : Fin J, condErrProb hM (C m) T dec' m =
        (J : ℝ) - ∑ y : Fin N → β,
          ∑ m : Fin J, (outputLaw N (C m).1 (C m).2 hM T y).toReal * (dec' y m).toReal := by
    intro dec'
    simp_rw [condErrProb_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [PMF.bind_apply, tsum_fintype,
      ENNReal.toReal_sum fun y _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ y) (PMF.apply_ne_top _ m)]
    refine Finset.sum_congr rfl fun y _ ↦ ENNReal.toReal_mul
  rw [hrewrite (detDecoder d), hrewrite dec]
  refine sub_le_sub_left (Finset.sum_le_sum fun y _ ↦ ?_) _
  calc
    ∑ m : Fin J, (outputLaw N (C m).1 (C m).2 hM T y).toReal * (dec y m).toReal
      ≤ ∑ m : Fin J, (outputLaw N (C (d y)).1 (C (d y)).2 hM T y).toReal * (dec y m).toReal :=
        Finset.sum_le_sum fun m _ ↦
          mul_le_mul_of_nonneg_right (hd y m) ENNReal.toReal_nonneg
    _ = (outputLaw N (C (d y)).1 (C (d y)).2 hM T y).toReal * ∑ m : Fin J, (dec y m).toReal := by
        rw [Finset.mul_sum]
    _ = (outputLaw N (C (d y)).1 (C (d y)).2 hM T y).toReal := by
        rw [PMF.sum_toReal_eq_one, mul_one]
    _ = ∑ m : Fin J, (outputLaw N (C m).1 (C m).2 hM T y).toReal * (detDecoder d y m).toReal := by
        rw [Finset.sum_eq_single (d y)]
        · simp [detDecoder_apply]
        · intro m _ hm
          simp [detDecoder_apply, PMF.pure_apply, hm]
        · intro hmem
          exact absurd (Finset.mem_univ (d y)) hmem

/-- Markov post-processing (data-processing invariance): any decoder on the degraded channel
`fun x ↦ (T x).bind K` can be simulated on `T` with identical average error probability. -/
theorem avgErrProb_postprocess {β γ : Type*} [Fintype β] [Fintype γ] {Q M J N : ℕ}
    (hM : 0 < M) (C : OuterCodebook Q M J) (T : Fin Q → PMF β) (K : β → PMF γ)
    (dec' : (Fin N → γ) → PMF (Fin J)) :
    ∃ dec : (Fin N → β) → PMF (Fin J),
      avgErrProb hM C T dec = avgErrProb hM C (fun x ↦ (T x).bind K) dec' := by
  refine ⟨fun y ↦ (prodKernelPMF K y).bind dec', ?_⟩
  rw [avgErrProb_def, avgErrProb_def]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [condErrProb_def, condErrProb_def, outputLaw_def, outputLaw_def]
  have hbind : (sampleLaw N ((singleSamplePMF (C m).1 (C m).2 hM).bind T)).bind
      (fun y ↦ (prodKernelPMF K y).bind dec') =
      (sampleLaw N ((singleSamplePMF (C m).1 (C m).2 hM).bind fun x ↦ (T x).bind K)).bind dec' := by
    rw [← PMF.bind_bind, sampleLaw_bind, PMF.bind_bind]
  rw [hbind]

/-- Optimal average error probability over all outer codebooks (allowing multisets) and all
randomized decoders on channel `T`. -/
noncomputable def optErrProb {β : Type*} [Fintype β] (Q M J N : ℕ)
    (hM : 0 < M) (T : Fin Q → PMF β) : ℝ :=
  sInf {e | ∃ (C : OuterCodebook Q M J) (dec : (Fin N → β) → PMF (Fin J)),
    e = avgErrProb hM C T dec}

/-- Optimal average error probability over all multiset-free outer codebooks and all randomized
decoders on channel `T`. -/
noncomputable def optErrProbNoMultiset {β : Type*} [Fintype β] (Q M J N : ℕ)
    (hM : 0 < M) (T : Fin Q → PMF β) : ℝ :=
  sInf {e | ∃ (C : OuterCodebook Q M J) (dec : (Fin N → β) → PMF (Fin J)),
    IsMultisetFree C ∧ e = avgErrProb hM C T dec}

/-- Optimal average error probability over all index-based outer codebooks and all randomized
decoders on channel `T`. -/
noncomputable def optErrProbIndexBased {β : Type*} [Fintype β] (Q M J N : ℕ)
    (hM : 0 < M) (T : Fin Q → PMF β) : ℝ :=
  sInf {e | ∃ (C : OuterCodebook Q M J) (dec : (Fin N → β) → PMF (Fin J)),
    IsIndexBased C ∧ e = avgErrProb hM C T dec}

/-- Optimal average error probability over all separate inner/outer concatenated coding protocols
using an inner code of size `Q` on sequencing channel `W`. -/
noncomputable def optConcatErrProb {𝒳 𝒴 : Type*} {L : ℕ}
    (W : (Fin L → 𝒳) → PMF 𝒴) (Q M J N : ℕ) (hM : 0 < M) : ℝ :=
  sInf {e | ∃ (IC : InnerCode 𝒳 L 𝒴 Q) (C : OuterCodebook Q M J)
    (dec : (Fin N → Fin Q) → PMF (Fin J)),
    e = avgErrProb hM C (innerTransition W IC) dec}

/-- Optimal average error probability over all index-based separate inner/outer concatenated coding
protocols using an inner code of size `Q` on sequencing channel `W`. -/
noncomputable def optConcatErrProbIndexBased {𝒳 𝒴 : Type*} {L : ℕ}
    (W : (Fin L → 𝒳) → PMF 𝒴) (Q M J N : ℕ) (hM : 0 < M) : ℝ :=
  sInf {e | ∃ (IC : InnerCode 𝒳 L 𝒴 Q) (C : OuterCodebook Q M J)
    (dec : (Fin N → Fin Q) → PMF (Fin J)),
    IsIndexBased C ∧ e = avgErrProb hM C (innerTransition W IC) dec}

/-- `optErrProb` is nonnegative. -/
theorem optErrProb_nonneg {β : Type*} [Fintype β] (Q M J N : ℕ)
    (hM : 0 < M) (T : Fin Q → PMF β) : 0 ≤ optErrProb Q M J N hM T :=
  Real.sInf_nonneg fun _ ⟨C, dec, he⟩ ↦ he ▸ avgErrProb_nonneg hM C T dec

/-- `optErrProbNoMultiset` is nonnegative. -/
theorem optErrProbNoMultiset_nonneg {β : Type*} [Fintype β] (Q M J N : ℕ)
    (hM : 0 < M) (T : Fin Q → PMF β) : 0 ≤ optErrProbNoMultiset Q M J N hM T :=
  Real.sInf_nonneg fun _ ⟨C, dec, _, he⟩ ↦ he ▸ avgErrProb_nonneg hM C T dec

/-- `optErrProbIndexBased` is nonnegative. -/
theorem optErrProbIndexBased_nonneg {β : Type*} [Fintype β] (Q M J N : ℕ)
    (hM : 0 < M) (T : Fin Q → PMF β) : 0 ≤ optErrProbIndexBased Q M J N hM T :=
  Real.sInf_nonneg fun _ ⟨C, dec, _, he⟩ ↦ he ▸ avgErrProb_nonneg hM C T dec

/-- `optConcatErrProb` is nonnegative. -/
theorem optConcatErrProb_nonneg {𝒳 𝒴 : Type*} {L : ℕ}
    (W : (Fin L → 𝒳) → PMF 𝒴) (Q M J N : ℕ) (hM : 0 < M) :
    0 ≤ optConcatErrProb W Q M J N hM :=
  Real.sInf_nonneg fun _ ⟨IC, C, dec, he⟩ ↦ he ▸ avgErrProb_nonneg hM C (innerTransition W IC) dec

/-- `optConcatErrProbIndexBased` is nonnegative. -/
theorem optConcatErrProbIndexBased_nonneg {𝒳 𝒴 : Type*} {L : ℕ}
    (W : (Fin L → 𝒳) → PMF 𝒴) (Q M J N : ℕ) (hM : 0 < M) :
    0 ≤ optConcatErrProbIndexBased W Q M J N hM :=
  Real.sInf_nonneg fun _ ⟨IC, C, dec, _, he⟩ ↦
    he ▸ avgErrProb_nonneg hM C (innerTransition W IC) dec

/-- `optErrProb` is bounded above by the average error probability of any outer codebook and
decoder. -/
theorem optErrProb_le_avgErrProb {β : Type*} [Fintype β] {Q M J N : ℕ}
    (hM : 0 < M) (T : Fin Q → PMF β) (C : OuterCodebook Q M J)
    (dec : (Fin N → β) → PMF (Fin J)) :
    optErrProb Q M J N hM T ≤ avgErrProb hM C T dec :=
  csInf_le ⟨0, fun _ ⟨C', dec', he⟩ ↦ he ▸ avgErrProb_nonneg hM C' T dec'⟩ ⟨C, dec, rfl⟩

/-- `optErrProbNoMultiset` is bounded above by the average error probability of any multiset-free
outer codebook and decoder. -/
theorem optErrProbNoMultiset_le_avgErrProb {β : Type*} [Fintype β] {Q M J N : ℕ}
    (hM : 0 < M) (T : Fin Q → PMF β) {C : OuterCodebook Q M J} (hC : IsMultisetFree C)
    (dec : (Fin N → β) → PMF (Fin J)) :
    optErrProbNoMultiset Q M J N hM T ≤ avgErrProb hM C T dec :=
  csInf_le ⟨0, fun _ ⟨C', dec', _, he⟩ ↦ he ▸ avgErrProb_nonneg hM C' T dec'⟩ ⟨C, dec, hC, rfl⟩

/-- `optErrProbIndexBased` is bounded above by the average error probability of any index-based
outer codebook and decoder. -/
theorem optErrProbIndexBased_le_avgErrProb {β : Type*} [Fintype β] {Q M J N : ℕ}
    (hM : 0 < M) (T : Fin Q → PMF β) {C : OuterCodebook Q M J} (hC : IsIndexBased C)
    (dec : (Fin N → β) → PMF (Fin J)) :
    optErrProbIndexBased Q M J N hM T ≤ avgErrProb hM C T dec :=
  csInf_le ⟨0, fun _ ⟨C', dec', _, he⟩ ↦ he ▸ avgErrProb_nonneg hM C' T dec'⟩ ⟨C, dec, hC, rfl⟩

/-- `optConcatErrProb` is bounded above by the average error probability of any inner code, outer
codebook, and decoder. -/
theorem optConcatErrProb_le_avgErrProb {𝒳 𝒴 : Type*} {L Q M J N : ℕ}
    (hM : 0 < M) (W : (Fin L → 𝒳) → PMF 𝒴) (IC : InnerCode 𝒳 L 𝒴 Q) (C : OuterCodebook Q M J)
    (dec : (Fin N → Fin Q) → PMF (Fin J)) :
    optConcatErrProb W Q M J N hM ≤ avgErrProb hM C (innerTransition W IC) dec :=
  csInf_le ⟨0, fun _ ⟨IC', C', dec', he⟩ ↦
    he ▸ avgErrProb_nonneg hM C' (innerTransition W IC') dec'⟩ ⟨IC, C, dec, rfl⟩

/-- `optConcatErrProbIndexBased` is bounded above by the average error probability of any inner
code, index-based outer codebook, and decoder. -/
theorem optConcatErrProbIndexBased_le_avgErrProb {𝒳 𝒴 : Type*} {L Q M J N : ℕ}
    (hM : 0 < M) (W : (Fin L → 𝒳) → PMF 𝒴) (IC : InnerCode 𝒳 L 𝒴 Q) {C : OuterCodebook Q M J}
    (hC : IsIndexBased C) (dec : (Fin N → Fin Q) → PMF (Fin J)) :
    optConcatErrProbIndexBased W Q M J N hM ≤ avgErrProb hM C (innerTransition W IC) dec :=
  csInf_le ⟨0, fun _ ⟨IC', C', dec', _, he⟩ ↦
    he ▸ avgErrProb_nonneg hM C' (innerTransition W IC') dec'⟩ ⟨IC, C, dec, hC, rfl⟩

private def constOuterCodebook {Q M J : ℕ} (hQ : 0 < Q) : OuterCodebook Q M J :=
  fun _ ↦ ⟨Multiset.replicate M ⟨0, hQ⟩, Multiset.card_replicate M _⟩

private def canonicalIndexBasedCodebook {Q M J : ℕ} (hMQ : M ≤ Q) : OuterCodebook Q M J :=
  fun _ ↦ ⟨Finset.univ.val.map (Fin.castLE hMQ), by simp⟩

private lemma canonicalIndexBasedCodebook_isIndexBased {Q M J : ℕ} (hMQ : M ≤ Q) :
    IsIndexBased (canonicalIndexBasedCodebook (J := J) hMQ) := by
  let B : Fin M → Finset (Fin Q) := fun i ↦ {Fin.castLE hMQ i}
  refine ⟨B, 1, ?_, fun _ ↦ Finset.card_singleton _,
    fun _ ↦ ⟨Fin.castLE hMQ, fun _ ↦ Finset.mem_singleton_self _, rfl⟩⟩
  intro i j hij
  exact Finset.disjoint_singleton.mpr fun h ↦ hij (Fin.castLE_injective hMQ h)

/-- For `0 < Q` and `0 < J`, `b ≤ optErrProb Q M J N hM T` iff every outer codebook and decoder
has average error probability at least `b`. -/
theorem le_optErrProb_iff {β : Type*} [Fintype β] {Q M J N : ℕ}
    (hQ : 0 < Q) (hM : 0 < M) (hJ : 0 < J) (T : Fin Q → PMF β) {b : ℝ} :
    b ≤ optErrProb Q M J N hM T ↔
      ∀ (C : OuterCodebook Q M J) (dec : (Fin N → β) → PMF (Fin J)),
        b ≤ avgErrProb hM C T dec := by
  have hne : ({e | ∃ (C : OuterCodebook Q M J) (dec : (Fin N → β) → PMF (Fin J)),
      e = avgErrProb hM C T dec}).Nonempty :=
    ⟨_, constOuterCodebook hQ, fun _ ↦ PMF.pure ⟨0, hJ⟩, rfl⟩
  have hbdd : BddBelow {e | ∃ (C : OuterCodebook Q M J) (dec : (Fin N → β) → PMF (Fin J)),
      e = avgErrProb hM C T dec} :=
    ⟨0, fun _ ⟨C, dec, he⟩ ↦ he ▸ avgErrProb_nonneg hM C T dec⟩
  rw [optErrProb, le_csInf_iff hbdd hne]
  exact ⟨fun h C dec ↦ h _ ⟨C, dec, rfl⟩, fun h _ ⟨C, dec, he⟩ ↦ he ▸ h C dec⟩

/-- For `M ≤ Q` and `0 < J`, `b ≤ optErrProbNoMultiset Q M J N hM T` iff every multiset-free
outer codebook and decoder has average error probability at least `b`. -/
theorem le_optErrProbNoMultiset_iff {β : Type*} [Fintype β] {Q M J N : ℕ}
    (hMQ : M ≤ Q) (hM : 0 < M) (hJ : 0 < J) (T : Fin Q → PMF β) {b : ℝ} :
    b ≤ optErrProbNoMultiset Q M J N hM T ↔
      ∀ (C : OuterCodebook Q M J) (dec : (Fin N → β) → PMF (Fin J)),
        IsMultisetFree C → b ≤ avgErrProb hM C T dec := by
  have hne : ({e | ∃ (C : OuterCodebook Q M J) (dec : (Fin N → β) → PMF (Fin J)),
      IsMultisetFree C ∧ e = avgErrProb hM C T dec}).Nonempty :=
    ⟨_, canonicalIndexBasedCodebook hMQ,
      fun _ ↦ PMF.pure ⟨0, hJ⟩, (canonicalIndexBasedCodebook_isIndexBased hMQ).isMultisetFree, rfl⟩
  have hbdd : BddBelow {e | ∃ (C : OuterCodebook Q M J) (dec : (Fin N → β) → PMF (Fin J)),
      IsMultisetFree C ∧ e = avgErrProb hM C T dec} :=
    ⟨0, fun _ ⟨C, dec, _, he⟩ ↦ he ▸ avgErrProb_nonneg hM C T dec⟩
  rw [optErrProbNoMultiset, le_csInf_iff hbdd hne]
  exact ⟨fun h C dec hC ↦ h _ ⟨C, dec, hC, rfl⟩, fun h _ ⟨C, dec, hC, he⟩ ↦ he ▸ h C dec hC⟩

/-- Allowing multisets can only decrease optimal error probability relative to multiset-free
codebooks (when `M ≤ Q` and `0 < J`). -/
theorem optErrProb_le_optErrProbNoMultiset {β : Type*} [Fintype β] {Q M J N : ℕ}
    (hMQ : M ≤ Q) (hM : 0 < M) (hJ : 0 < J) (T : Fin Q → PMF β) :
    optErrProb Q M J N hM T ≤ optErrProbNoMultiset Q M J N hM T := by
  rw [le_optErrProbNoMultiset_iff hMQ hM hJ T]
  exact fun C dec _ ↦ optErrProb_le_avgErrProb hM T C dec

/-- Restricting to index-based codebooks can only increase optimal error probability relative to
multiset-free codebooks (when `M ≤ Q` and `0 < J`). -/
theorem optErrProbNoMultiset_le_optErrProbIndexBased {β : Type*} [Fintype β] {Q M J N : ℕ}
    (hMQ : M ≤ Q) (hM : 0 < M) (hJ : 0 < J) (T : Fin Q → PMF β) :
    optErrProbNoMultiset Q M J N hM T ≤ optErrProbIndexBased Q M J N hM T := by
  have hne : ({e | ∃ (C : OuterCodebook Q M J) (dec : (Fin N → β) → PMF (Fin J)),
      IsIndexBased C ∧ e = avgErrProb hM C T dec}).Nonempty :=
    ⟨_, canonicalIndexBasedCodebook hMQ,
      fun _ ↦ PMF.pure ⟨0, hJ⟩, canonicalIndexBasedCodebook_isIndexBased hMQ, rfl⟩
  refine le_csInf hne fun _ ⟨C, dec, hC, he⟩ ↦
    he ▸ optErrProbNoMultiset_le_avgErrProb hM T hC.isMultisetFree dec

/-- Data-processing inequality for optimal error probability: degrading channel `T` by a Markov
kernel `K` cannot decrease `optErrProb`. -/
theorem optErrProb_mono_postprocess {β γ : Type*} [Fintype β] [Fintype γ] {Q M J N : ℕ}
    (hQ : 0 < Q) (hM : 0 < M) (hJ : 0 < J) (T : Fin Q → PMF β) (K : β → PMF γ) :
    optErrProb Q M J N hM T ≤ optErrProb Q M J N hM (fun x ↦ (T x).bind K) := by
  rw [le_optErrProb_iff hQ hM hJ]
  intro C dec'
  obtain ⟨dec, hdec⟩ := avgErrProb_postprocess hM C T K dec'
  rw [← hdec]
  exact optErrProb_le_avgErrProb hM T C dec

/-- Data-processing inequality for multiset-free optimal error probability. -/
theorem optErrProbNoMultiset_mono_postprocess {β γ : Type*} [Fintype β] [Fintype γ] {Q M J N : ℕ}
    (hMQ : M ≤ Q) (hM : 0 < M) (hJ : 0 < J) (T : Fin Q → PMF β) (K : β → PMF γ) :
    optErrProbNoMultiset Q M J N hM T ≤
      optErrProbNoMultiset Q M J N hM (fun x ↦ (T x).bind K) := by
  rw [le_optErrProbNoMultiset_iff hMQ hM hJ]
  intro C dec' hC
  obtain ⟨dec, hdec⟩ := avgErrProb_postprocess hM C T K dec'
  rw [← hdec]
  exact optErrProbNoMultiset_le_avgErrProb hM T hC dec

end ErrorProbabilities

/-! ### 3. Sequencing Error Channel Models -/

section ErrorChannels

/-- The noiseless sequencing channel on `Fin Q`: every sampled molecule is observed verbatim. -/
noncomputable def noiselessChannel (Q : ℕ) : Fin Q → PMF (Fin Q) := PMF.pure

@[simp, grind =]
theorem noiselessChannel_apply (Q : ℕ) (x : Fin Q) : noiselessChannel Q x = PMF.pure x := by rfl

/-- Optimal error probability over all outer codebooks (allowing multisets) under the noiseless
channel. -/
noncomputable def optNoiselessErrProb (Q M J N : ℕ) (hM : 0 < M) : ℝ :=
  optErrProb Q M J N hM (noiselessChannel Q)

theorem optNoiselessErrProb_def (Q M J N : ℕ) (hM : 0 < M) :
    optNoiselessErrProb Q M J N hM = optErrProb Q M J N hM (noiselessChannel Q) := by rfl

/-- Optimal error probability over multiset-free outer codebooks under the noiseless channel. -/
noncomputable def optNoiselessErrProbNoMultiset (Q M J N : ℕ) (hM : 0 < M) : ℝ :=
  optErrProbNoMultiset Q M J N hM (noiselessChannel Q)

theorem optNoiselessErrProbNoMultiset_def (Q M J N : ℕ) (hM : 0 < M) :
    optNoiselessErrProbNoMultiset Q M J N hM =
      optErrProbNoMultiset Q M J N hM (noiselessChannel Q) := by rfl

/-- `optNoiselessErrProb` is nonnegative. -/
theorem optNoiselessErrProb_nonneg (Q M J N : ℕ) (hM : 0 < M) :
    0 ≤ optNoiselessErrProb Q M J N hM :=
  optErrProb_nonneg Q M J N hM (noiselessChannel Q)

/-- `optNoiselessErrProbNoMultiset` is nonnegative. -/
theorem optNoiselessErrProbNoMultiset_nonneg (Q M J N : ℕ) (hM : 0 < M) :
    0 ≤ optNoiselessErrProbNoMultiset Q M J N hM :=
  optErrProbNoMultiset_nonneg Q M J N hM (noiselessChannel Q)

/-- For `0 < Q` and `0 < J`, `b ≤ optConcatErrProb W Q M J N hM` iff every inner code, outer
codebook, and decoder achieves average error probability at least `b`. -/
theorem le_optConcatErrProb_iff {𝒳 𝒴 : Type*} {L Q M J N : ℕ}
    (hM : 0 < M) (hJ : 0 < J) (W : (Fin L → 𝒳) → PMF 𝒴)
    (hIC : Nonempty (InnerCode 𝒳 L 𝒴 Q)) (hQ : 0 < Q) {b : ℝ} :
    b ≤ optConcatErrProb W Q M J N hM ↔
      ∀ (IC : InnerCode 𝒳 L 𝒴 Q) (C : OuterCodebook Q M J)
        (dec : (Fin N → Fin Q) → PMF (Fin J)),
        b ≤ avgErrProb hM C (innerTransition W IC) dec := by
  obtain ⟨IC₀⟩ := hIC
  have hne : ({e | ∃ (IC : InnerCode 𝒳 L 𝒴 Q) (C : OuterCodebook Q M J)
      (dec : (Fin N → Fin Q) → PMF (Fin J)),
      e = avgErrProb hM C (innerTransition W IC) dec}).Nonempty :=
    ⟨_, IC₀, constOuterCodebook hQ, fun _ ↦ PMF.pure ⟨0, hJ⟩, rfl⟩
  have hbdd : BddBelow {e | ∃ (IC : InnerCode 𝒳 L 𝒴 Q) (C : OuterCodebook Q M J)
      (dec : (Fin N → Fin Q) → PMF (Fin J)),
      e = avgErrProb hM C (innerTransition W IC) dec} :=
    ⟨0, fun _ ⟨IC, C, dec, he⟩ ↦ he ▸ avgErrProb_nonneg hM C (innerTransition W IC) dec⟩
  rw [optConcatErrProb, le_csInf_iff hbdd hne]
  exact ⟨fun h IC C dec ↦ h _ ⟨IC, C, dec, rfl⟩,
    fun h _ ⟨IC, C, dec, he⟩ ↦ he ▸ h IC C dec⟩

/-- `optNoiselessErrProb ≤ optNoiselessErrProbNoMultiset` when `M ≤ Q` and `0 < J`. -/
theorem optNoiselessErrProb_le_optNoiselessErrProbNoMultiset {Q M J N : ℕ}
    (hMQ : M ≤ Q) (hM : 0 < M) (hJ : 0 < J) :
    optNoiselessErrProb Q M J N hM ≤ optNoiselessErrProbNoMultiset Q M J N hM :=
  optErrProb_le_optErrProbNoMultiset hMQ hM hJ (noiselessChannel Q)

/-- The noiseless optimal error probability lower-bounds `optErrProb` for any discrete channel `T`.
-/
theorem optNoiselessErrProb_le_optErrProb {β : Type*} [Fintype β] {Q M J N : ℕ}
    (hQ : 0 < Q) (hM : 0 < M) (hJ : 0 < J) (T : Fin Q → PMF β) :
    optNoiselessErrProb Q M J N hM ≤ optErrProb Q M J N hM T := by
  have hT : (fun x : Fin Q ↦ (noiselessChannel Q x).bind T) = T :=
    funext fun x ↦ PMF.pure_bind x T
  simpa [optNoiselessErrProb, hT] using
    optErrProb_mono_postprocess hQ hM hJ (noiselessChannel Q) T

/-- The noiseless optimal error probability lower-bounds `optConcatErrProb` whenever at least one
inner code of size `Q` exists and `0 < J`. -/
theorem optNoiselessErrProb_le_optConcatErrProb {𝒳 𝒴 : Type*} {L Q M J N : ℕ}
    (hQ : 0 < Q) (hM : 0 < M) (hJ : 0 < J) (W : (Fin L → 𝒳) → PMF 𝒴)
    (hIC : Nonempty (InnerCode 𝒳 L 𝒴 Q)) :
    optNoiselessErrProb Q M J N hM ≤ optConcatErrProb W Q M J N hM := by
  obtain ⟨IC₀⟩ := hIC
  have hne : ({e | ∃ (IC : InnerCode 𝒳 L 𝒴 Q) (C : OuterCodebook Q M J)
      (dec : (Fin N → Fin Q) → PMF (Fin J)),
      e = avgErrProb hM C (innerTransition W IC) dec}).Nonempty :=
    ⟨_, IC₀, constOuterCodebook hQ, fun _ ↦ PMF.pure ⟨0, hJ⟩, rfl⟩
  refine le_csInf hne fun _ ⟨IC, C, dec, he⟩ ↦ he ▸
    (optNoiselessErrProb_le_optErrProb hQ hM hJ (innerTransition W IC)).trans
      (optErrProb_le_avgErrProb hM (innerTransition W IC) C dec)

/-- Restricting concatenated coding to index-based outer codebooks cannot decrease optimal error
probability (when `M ≤ Q`, `0 < J`, and an inner code of size `Q` exists). -/
theorem optConcatErrProb_le_optConcatErrProbIndexBased {𝒳 𝒴 : Type*} {L Q M J N : ℕ}
    (hMQ : M ≤ Q) (hM : 0 < M) (hJ : 0 < J) (W : (Fin L → 𝒳) → PMF 𝒴)
    (hIC : Nonempty (InnerCode 𝒳 L 𝒴 Q)) :
    optConcatErrProb W Q M J N hM ≤ optConcatErrProbIndexBased W Q M J N hM := by
  obtain ⟨IC₀⟩ := hIC
  have hne : ({e | ∃ (IC : InnerCode 𝒳 L 𝒴 Q) (C : OuterCodebook Q M J)
      (dec : (Fin N → Fin Q) → PMF (Fin J)),
      IsIndexBased C ∧ e = avgErrProb hM C (innerTransition W IC) dec}).Nonempty :=
    ⟨_, IC₀, canonicalIndexBasedCodebook hMQ, fun _ ↦ PMF.pure ⟨0, hJ⟩,
      canonicalIndexBasedCodebook_isIndexBased hMQ, rfl⟩
  refine le_csInf hne fun _ ⟨IC, C, dec, _, he⟩ ↦
    he ▸ optConcatErrProb_le_avgErrProb hM W IC C dec

/-- The erasure sequencing error channel with erasure probability `p ∈ [0, 1]`: outputs `none`
with probability `p` and `some x` with probability `1 - p`. -/
noncomputable def erasureChannel (Q : ℕ) (p : I) : Fin Q → PMF (Option (Fin Q)) :=
  fun x ↦
    PMF.ofFintype
      (fun o ↦ match o with
        | none => (unitInterval.toNNReal p : ℝ≥0∞)
        | some x' => if x' = x then (unitInterval.toNNReal (σ p) : ℝ≥0∞) else 0)
      (by
        classical
        rw [Fintype.sum_option, Finset.sum_ite_eq' Finset.univ x,
          ite_eq_left (Finset.mem_univ x), toNNReal_add_symm])

@[simp, grind =]
theorem erasureChannel_apply_none (Q : ℕ) (p : I) (x : Fin Q) :
    erasureChannel Q p x none = (unitInterval.toNNReal p : ℝ≥0∞) := by rfl

@[simp, grind =]
theorem erasureChannel_apply_some (Q : ℕ) (p : I) (x x' : Fin Q) :
    erasureChannel Q p x (some x') =
      if x' = x then (unitInterval.toNNReal (σ p) : ℝ≥0∞) else 0 := by rfl

/-- Optimal error probability over all outer codebooks under the erasure sequencing error channel.
-/
noncomputable def optErasureErrProb (Q M J N : ℕ) (hM : 0 < M) (p : I) : ℝ :=
  optErrProb Q M J N hM (erasureChannel Q p)

theorem optErasureErrProb_def (Q M J N : ℕ) (hM : 0 < M) (p : I) :
    optErasureErrProb Q M J N hM p = optErrProb Q M J N hM (erasureChannel Q p) := by rfl

/-- Optimal error probability over multiset-free outer codebooks under the erasure sequencing error
channel. -/
noncomputable def optErasureErrProbNoMultiset (Q M J N : ℕ) (hM : 0 < M) (p : I) : ℝ :=
  optErrProbNoMultiset Q M J N hM (erasureChannel Q p)

theorem optErasureErrProbNoMultiset_def (Q M J N : ℕ) (hM : 0 < M) (p : I) :
    optErasureErrProbNoMultiset Q M J N hM p =
      optErrProbNoMultiset Q M J N hM (erasureChannel Q p) := by rfl

/-- The random replacement sequencing error channel for `0 < Q` with error probability `p ∈ [0, 1]`:
outputs `x` with probability `1 - p` and a uniformly random molecule in `Fin Q` with probability
`p`. -/
noncomputable def randomChannel (Q : ℕ) (hQ : 0 < Q) (p : I) : Fin Q → PMF (Fin Q) :=
  fun x ↦
    PMF.ofFintype
      (fun x' ↦ (if x' = x then (unitInterval.toNNReal (σ p) : ℝ≥0∞) else 0) +
        (unitInterval.toNNReal p : ℝ≥0∞) * (Q : ℝ≥0∞)⁻¹)
      (by
        classical
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ x,
          ite_eq_left (Finset.mem_univ x), Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, ← mul_assoc, mul_comm (Q : ℝ≥0∞), mul_assoc,
          ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hQ.ne') (ENNReal.natCast_ne_top Q),
          mul_one, add_comm, toNNReal_add_symm])

@[simp, grind =]
theorem randomChannel_apply (Q : ℕ) (hQ : 0 < Q) (p : I) (x x' : Fin Q) :
    randomChannel Q hQ p x x' =
      (if x' = x then (unitInterval.toNNReal (σ p) : ℝ≥0∞) else 0) +
        (unitInterval.toNNReal p : ℝ≥0∞) * (Q : ℝ≥0∞)⁻¹ := by rfl

/-- Optimal error probability over all outer codebooks under the random sequencing error channel.
-/
noncomputable def optRandomErrProb (Q M J N : ℕ) (hM : 0 < M) (hQ : 0 < Q) (p : I) : ℝ :=
  optErrProb Q M J N hM (randomChannel Q hQ p)

theorem optRandomErrProb_def (Q M J N : ℕ) (hM : 0 < M) (hQ : 0 < Q) (p : I) :
    optRandomErrProb Q M J N hM hQ p = optErrProb Q M J N hM (randomChannel Q hQ p) := by rfl

/-- Optimal error probability over multiset-free outer codebooks under the random sequencing error
channel. -/
noncomputable def optRandomErrProbNoMultiset (Q M J N : ℕ) (hM : 0 < M) (hQ : 0 < Q) (p : I) : ℝ :=
  optErrProbNoMultiset Q M J N hM (randomChannel Q hQ p)

theorem optRandomErrProbNoMultiset_def (Q M J N : ℕ) (hM : 0 < M) (hQ : 0 < Q) (p : I) :
    optRandomErrProbNoMultiset Q M J N hM hQ p =
      optErrProbNoMultiset Q M J N hM (randomChannel Q hQ p) := by rfl

/-- Replacing each erasure (`none`) by a uniformly random molecule in `Fin Q` turns the erasure
channel into the random replacement channel. -/
theorem erasureChannel_bind_fill_eq_randomChannel (Q : ℕ) (hQ : 0 < Q) (p : I) (x : Fin Q) :
    (erasureChannel Q p x).bind (fun o ↦ match o with
      | none => uniformFinPMF hQ
      | some x' => PMF.pure x') = randomChannel Q hQ p x := by
  classical
  ext x'
  rw [PMF.bind_apply, tsum_fintype, Fintype.sum_option, erasureChannel_apply_none,
    uniformFinPMF_apply, randomChannel_apply, add_comm]
  congr 1
  rw [Finset.sum_eq_single x]
  · simp [erasureChannel_apply_some, PMF.pure_apply]
  · intro y _ hy
    simp [erasureChannel_apply_some, hy]
  · intro hmem
    exact absurd (Finset.mem_univ x) hmem

/-- Optimal erasure error probability is at most optimal random-replacement error probability. -/
theorem optErasureErrProb_le_optRandomErrProb {Q M J N : ℕ}
    (hQ : 0 < Q) (hM : 0 < M) (hJ : 0 < J) (p : I) :
    optErasureErrProb Q M J N hM p ≤ optRandomErrProb Q M J N hM hQ p := by
  let fill : Option (Fin Q) → PMF (Fin Q) := fun o ↦ match o with
    | none => uniformFinPMF hQ
    | some x' => PMF.pure x'
  have hcomp : (fun x : Fin Q ↦ (erasureChannel Q p x).bind fill) = randomChannel Q hQ p :=
    funext fun x ↦ erasureChannel_bind_fill_eq_randomChannel Q hQ p x
  simpa [optErasureErrProb, optRandomErrProb, hcomp] using
    optErrProb_mono_postprocess hQ hM hJ (erasureChannel Q p) fill

/-- Multiset-free optimal erasure error probability is at most multiset-free optimal
random-replacement error probability. -/
theorem optErasureErrProbNoMultiset_le_optRandomErrProbNoMultiset {Q M J N : ℕ}
    (hMQ : M ≤ Q) (hM : 0 < M) (hJ : 0 < J) (p : I) :
    optErasureErrProbNoMultiset Q M J N hM p ≤
      optRandomErrProbNoMultiset Q M J N hM (lt_of_lt_of_le hM hMQ) p := by
  have hQ : 0 < Q := lt_of_lt_of_le hM hMQ
  let fill : Option (Fin Q) → PMF (Fin Q) := fun o ↦ match o with
    | none => uniformFinPMF hQ
    | some x' => PMF.pure x'
  have hcomp : (fun x : Fin Q ↦ (erasureChannel Q p x).bind fill) = randomChannel Q hQ p :=
    funext fun x ↦ erasureChannel_bind_fill_eq_randomChannel Q hQ p x
  simpa [optErasureErrProbNoMultiset, optRandomErrProbNoMultiset, hcomp] using
    optErrProbNoMultiset_mono_postprocess hMQ hM hJ (erasureChannel Q p) fill

/-- Bernoulli `PMF` on `Bool` assigning probability `p` to `true` and `1 - p` to `false`. -/
noncomputable def bernoulliBoolPMF (p : I) : PMF Bool :=
  PMF.ofFintype (fun b ↦ if b then (unitInterval.toNNReal p : ℝ≥0∞)
      else (unitInterval.toNNReal (σ p) : ℝ≥0∞)) (by
    rw [Fintype.sum_bool]
    simpa only [↓reduceIte, Bool.false_eq_true] using toNNReal_add_symm p)

@[simp, grind =]
theorem bernoulliBoolPMF_true (p : I) :
    bernoulliBoolPMF p true = (unitInterval.toNNReal p : ℝ≥0∞) := by rfl

@[simp, grind =]
theorem bernoulliBoolPMF_false (p : I) :
    bernoulliBoolPMF p false = (unitInterval.toNNReal (σ p) : ℝ≥0∞) := by rfl

/-- Distribution of `N` independent Bernoulli(`p`) sequencing-error indicators on `Fin N → Bool`.
-/
noncomputable def bernoulliErrorsPMF (N : ℕ) (p : I) : PMF (Fin N → Bool) :=
  sampleLaw N (bernoulliBoolPMF p)

theorem bernoulliErrorsPMF_def (N : ℕ) (p : I) :
    bernoulliErrorsPMF N p = sampleLaw N (bernoulliBoolPMF p) := by rfl

/-- An adversarial corruption kernel `adv m x e` (which may depend on the true message `m`, the
sampled molecules `x`, and the error mask `e`) is a valid adversarial strategy if every coordinate
with `e r = false` (no sequencing error) is left unchanged with probability `1`. -/
def IsAdversarialStrategy {Q J N : ℕ}
    (adv : Fin J → (Fin N → Fin Q) → (Fin N → Bool) → PMF (Fin N → Fin Q)) : Prop :=
  ∀ m x e y, adv m x e y ≠ 0 → ∀ r, e r = false → y r = x r

@[simp, grind =]
theorem isAdversarialStrategy_iff {Q J N : ℕ}
    (adv : Fin J → (Fin N → Fin Q) → (Fin N → Bool) → PMF (Fin N → Fin Q)) :
    IsAdversarialStrategy adv ↔
      ∀ m x e y, adv m x e y ≠ 0 → ∀ r, e r = false → y r = x r := by rfl

/-- Output distribution under message `m`, codeword `A`, error rate `p`, and adversarial strategy
`adv`. -/
noncomputable def advOutputLaw {Q M J : ℕ} (N : ℕ) (hM : 0 < M) (A : OuterCodeword Q M) (p : I)
    (adv : Fin J → (Fin N → Fin Q) → (Fin N → Bool) → PMF (Fin N → Fin Q)) (m : Fin J) :
    PMF (Fin N → Fin Q) :=
  (sampleLaw N (singleSamplePMF A.1 A.2 hM)).bind fun x ↦
    (bernoulliErrorsPMF N p).bind fun e ↦ adv m x e

theorem advOutputLaw_def {Q M J : ℕ} (N : ℕ) (hM : 0 < M) (A : OuterCodeword Q M) (p : I)
    (adv : Fin J → (Fin N → Fin Q) → (Fin N → Bool) → PMF (Fin N → Fin Q)) (m : Fin J) :
    advOutputLaw N hM A p adv m =
      (sampleLaw N (singleSamplePMF A.1 A.2 hM)).bind fun x ↦
        (bernoulliErrorsPMF N p).bind fun e ↦ adv m x e := by rfl

/-- Average error probability of codebook `C` and decoder `dec` against a fixed adversarial
strategy `adv` at error rate `p`. -/
noncomputable def advErrProb {Q M J N : ℕ} (hM : 0 < M) (C : OuterCodebook Q M J)
    (dec : (Fin N → Fin Q) → PMF (Fin J)) (p : I)
    (adv : Fin J → (Fin N → Fin Q) → (Fin N → Bool) → PMF (Fin N → Fin Q)) : ℝ :=
  (J : ℝ)⁻¹ * ∑ m : Fin J, (1 - ((advOutputLaw N hM (C m) p adv m).bind dec m).toReal)

theorem advErrProb_def {Q M J N : ℕ} (hM : 0 < M) (C : OuterCodebook Q M J)
    (dec : (Fin N → Fin Q) → PMF (Fin J)) (p : I)
    (adv : Fin J → (Fin N → Fin Q) → (Fin N → Bool) → PMF (Fin N → Fin Q)) :
    advErrProb hM C dec p adv =
      (J : ℝ)⁻¹ * ∑ m : Fin J,
        (1 - ((advOutputLaw N hM (C m) p adv m).bind dec m).toReal) := by rfl

/-- `advErrProb` is nonnegative. -/
theorem advErrProb_nonneg {Q M J N : ℕ} (hM : 0 < M) (C : OuterCodebook Q M J)
    (dec : (Fin N → Fin Q) → PMF (Fin J)) (p : I)
    (adv : Fin J → (Fin N → Fin Q) → (Fin N → Bool) → PMF (Fin N → Fin Q)) :
    0 ≤ advErrProb hM C dec p adv :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun m _ ↦ one_sub_pmf_toReal_nonneg _ m)

/-- `advErrProb` is at most `1`. -/
theorem advErrProb_le_one {Q M J N : ℕ} (hM : 0 < M) (C : OuterCodebook Q M J)
    (dec : (Fin N → Fin Q) → PMF (Fin J)) (p : I)
    (adv : Fin J → (Fin N → Fin Q) → (Fin N → Bool) → PMF (Fin N → Fin Q)) :
    advErrProb hM C dec p adv ≤ 1 :=
  avg_le_one_of_le_one fun m ↦ one_sub_pmf_toReal_le_one _ m

/-- Worst-case average error probability of codebook `C` and decoder `dec` over all valid
adversarial strategies at error rate `p`. -/
noncomputable def worstCaseAdvErrProb {Q M J N : ℕ} (hM : 0 < M) (C : OuterCodebook Q M J)
    (dec : (Fin N → Fin Q) → PMF (Fin J)) (p : I) : ℝ :=
  sSup {e | ∃ adv, IsAdversarialStrategy adv ∧ e = advErrProb hM C dec p adv}

/-- Optimal worst-case adversarial error probability over all outer codebooks (allowing multisets)
and all randomized decoders. -/
noncomputable def optAdversarialErrProb (Q M J N : ℕ) (hM : 0 < M) (p : I) : ℝ :=
  sInf {e | ∃ (C : OuterCodebook Q M J) (dec : (Fin N → Fin Q) → PMF (Fin J)),
    e = worstCaseAdvErrProb hM C dec p}

theorem optAdversarialErrProb_def (Q M J N : ℕ) (hM : 0 < M) (p : I) :
    optAdversarialErrProb Q M J N hM p =
      sInf {e | ∃ (C : OuterCodebook Q M J) (dec : (Fin N → Fin Q) → PMF (Fin J)),
        e = worstCaseAdvErrProb hM C dec p} := by rfl

/-- Optimal worst-case adversarial error probability over multiset-free outer codebooks and all
randomized decoders. -/
noncomputable def optAdversarialErrProbNoMultiset (Q M J N : ℕ) (hM : 0 < M) (p : I) : ℝ :=
  sInf {e | ∃ (C : OuterCodebook Q M J) (dec : (Fin N → Fin Q) → PMF (Fin J)),
    IsMultisetFree C ∧ e = worstCaseAdvErrProb hM C dec p}

theorem optAdversarialErrProbNoMultiset_def (Q M J N : ℕ) (hM : 0 < M) (p : I) :
    optAdversarialErrProbNoMultiset Q M J N hM p =
      sInf {e | ∃ (C : OuterCodebook Q M J) (dec : (Fin N → Fin Q) → PMF (Fin J)),
        IsMultisetFree C ∧ e = worstCaseAdvErrProb hM C dec p} := by rfl

/-- The identity adversary (leaving every sampled molecule unchanged) is a valid adversarial
strategy. -/
theorem isAdversarialStrategy_id {Q J N : ℕ} :
    IsAdversarialStrategy
      (fun (_ : Fin J) (x : Fin N → Fin Q) (_ : Fin N → Bool) ↦ PMF.pure x) := by
  intro _ x _ y hy r _
  have hyx : y = x := by
    by_contra hne
    exact hy (by simp [PMF.pure_apply, hne])
  rw [hyx]

/-- Every valid adversarial strategy achieves error probability at most `worstCaseAdvErrProb`. -/
theorem advErrProb_le_worstCaseAdvErrProb {Q M J N : ℕ} (hM : 0 < M) (C : OuterCodebook Q M J)
    (dec : (Fin N → Fin Q) → PMF (Fin J)) (p : I)
    {adv : Fin J → (Fin N → Fin Q) → (Fin N → Bool) → PMF (Fin N → Fin Q)}
    (hadv : IsAdversarialStrategy adv) :
    advErrProb hM C dec p adv ≤ worstCaseAdvErrProb hM C dec p :=
  le_csSup ⟨1, fun _ ⟨adv', _, he⟩ ↦ he ▸ advErrProb_le_one hM C dec p adv'⟩ ⟨adv, hadv, rfl⟩

/-- `worstCaseAdvErrProb` is at most `b` whenever every valid adversarial strategy has error
probability at most `b`. -/
theorem worstCaseAdvErrProb_le_of_forall {Q M J N : ℕ} (hM : 0 < M) (C : OuterCodebook Q M J)
    (dec : (Fin N → Fin Q) → PMF (Fin J)) (p : I) {b : ℝ}
    (hb : ∀ adv, IsAdversarialStrategy adv → advErrProb hM C dec p adv ≤ b) :
    worstCaseAdvErrProb hM C dec p ≤ b :=
  csSup_le ⟨_, _, isAdversarialStrategy_id, rfl⟩ fun _ ⟨adv, hadv, he⟩ ↦ he ▸ hb adv hadv

/-- `worstCaseAdvErrProb` is nonnegative. -/
theorem worstCaseAdvErrProb_nonneg {Q M J N : ℕ} (hM : 0 < M) (C : OuterCodebook Q M J)
    (dec : (Fin N → Fin Q) → PMF (Fin J)) (p : I) :
    0 ≤ worstCaseAdvErrProb hM C dec p :=
  (advErrProb_nonneg hM C dec p (fun _ x _ ↦ PMF.pure x)).trans
    (advErrProb_le_worstCaseAdvErrProb hM C dec p isAdversarialStrategy_id)

/-- `optAdversarialErrProb` is bounded above by `worstCaseAdvErrProb hM C dec p` for any codebook
and decoder. -/
theorem optAdversarialErrProb_le_worstCaseAdvErrProb {Q M J N : ℕ} (hM : 0 < M) (p : I)
    (C : OuterCodebook Q M J) (dec : (Fin N → Fin Q) → PMF (Fin J)) :
    optAdversarialErrProb Q M J N hM p ≤ worstCaseAdvErrProb hM C dec p :=
  csInf_le ⟨0, fun _ ⟨C', dec', he⟩ ↦ he ▸ worstCaseAdvErrProb_nonneg hM C' dec' p⟩ ⟨C, dec, rfl⟩

/-- `optAdversarialErrProbNoMultiset` is bounded above by `worstCaseAdvErrProb hM C dec p` for any
multiset-free codebook and decoder. -/
theorem optAdversarialErrProbNoMultiset_le_worstCaseAdvErrProb {Q M J N : ℕ} (hM : 0 < M) (p : I)
    {C : OuterCodebook Q M J} (hC : IsMultisetFree C) (dec : (Fin N → Fin Q) → PMF (Fin J)) :
    optAdversarialErrProbNoMultiset Q M J N hM p ≤ worstCaseAdvErrProb hM C dec p :=
  csInf_le ⟨0, fun _ ⟨C', dec', _, he⟩ ↦ he ▸ worstCaseAdvErrProb_nonneg hM C' dec' p⟩
    ⟨C, dec, hC, rfl⟩

/-- The noiseless optimal error probability is at most the adversarial optimal error probability.
-/
theorem optNoiselessErrProb_le_optAdversarialErrProb {Q M J N : ℕ}
    (hQ : 0 < Q) (hM : 0 < M) (hJ : 0 < J) (p : I) :
    optNoiselessErrProb Q M J N hM ≤ optAdversarialErrProb Q M J N hM p := by
  have hne : ({e | ∃ (C : OuterCodebook Q M J) (dec : (Fin N → Fin Q) → PMF (Fin J)),
      e = worstCaseAdvErrProb hM C dec p}).Nonempty :=
    ⟨_, constOuterCodebook hQ, fun _ ↦ PMF.pure ⟨0, hJ⟩, rfl⟩
  refine le_csInf hne ?_
  rintro e ⟨C, dec, rfl⟩
  have hid : avgErrProb hM C (noiselessChannel Q) dec =
      advErrProb hM C dec p (fun _ x _ ↦ PMF.pure x) := by
    rw [avgErrProb_def, advErrProb]
    congr 1
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [condErrProb_def, outputLaw_def, advOutputLaw]
    have hlaw : (sampleLaw N (singleSamplePMF (C m).1 (C m).2 hM)).bind
        (fun x ↦ (bernoulliErrorsPMF N p).bind fun _ ↦ PMF.pure x) =
        sampleLaw N ((singleSamplePMF (C m).1 (C m).2 hM).bind (noiselessChannel Q)) := by
      simp [noiselessChannel, PMF.bind_const, PMF.bind_pure]
    rw [hlaw]
  calc
    optNoiselessErrProb Q M J N hM ≤ avgErrProb hM C (noiselessChannel Q) dec :=
      optErrProb_le_avgErrProb hM (noiselessChannel Q) C dec
    _ = advErrProb hM C dec p (fun _ x _ ↦ PMF.pure x) := hid
    _ ≤ worstCaseAdvErrProb hM C dec p :=
      advErrProb_le_worstCaseAdvErrProb hM C dec p isAdversarialStrategy_id

/-- The random-replacement optimal error probability is at most the adversarial optimal error
probability, because random replacement on errored coordinates is a valid adversarial strategy. -/
theorem optRandomErrProb_le_optAdversarialErrProb {Q M J N : ℕ}
    (hQ : 0 < Q) (hM : 0 < M) (hJ : 0 < J) (p : I) :
    optRandomErrProb Q M J N hM hQ p ≤ optAdversarialErrProb Q M J N hM p := by
  classical
  let randStep : Fin Q → Bool → PMF (Fin Q) :=
    fun x b ↦ if b then uniformFinPMF hQ else PMF.pure x
  let randAdv : Fin J → (Fin N → Fin Q) → (Fin N → Bool) → PMF (Fin N → Fin Q) :=
    fun _ x e ↦ prodKernelPMF (fun q : Fin Q × Bool ↦ randStep q.1 q.2) (fun r ↦ (x r, e r))
  have hrandAdv : IsAdversarialStrategy randAdv := by
    intro m x e y hy r hr
    by_contra hne
    apply hy
    rw [prodKernelPMF_apply]
    exact Finset.prod_eq_zero (Finset.mem_univ r) (by simp [randStep, hr, PMF.pure_apply, hne])
  have hlaw : ∀ (A : OuterCodeword Q M) (m : Fin J),
      advOutputLaw N hM A p randAdv m = outputLaw N A.1 A.2 hM (randomChannel Q hQ p) := by
    intro A m
    have hinner : ∀ x : Fin N → Fin Q,
        (bernoulliErrorsPMF N p).bind (fun e ↦ randAdv m x e) =
          prodKernelPMF (randomChannel Q hQ p) x := by
      intro x
      ext y
      rw [PMF.bind_apply, tsum_fintype, prodKernelPMF_apply]
      have hcoord : ∀ r : Fin N,
          randomChannel Q hQ p (x r) (y r) =
            ∑ b : Bool, bernoulliBoolPMF p b * randStep (x r) b (y r) := fun r ↦ by
        rw [Fintype.sum_bool, bernoulliBoolPMF_true, bernoulliBoolPMF_false, randomChannel_apply,
          add_comm]
        simp [randStep, uniformFinPMF_apply, PMF.pure_apply]
      simp_rw [hcoord]
      rw [Fintype.prod_sum (fun r : Fin N ↦ fun b : Bool ↦
        bernoulliBoolPMF p b * randStep (x r) b (y r))]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [bernoulliErrorsPMF_def, sampleLaw_apply, prodKernelPMF_apply, Finset.prod_mul_distrib]
    rw [advOutputLaw, outputLaw_def]
    simp_rw [hinner]
    exact sampleLaw_bind N (singleSamplePMF A.1 A.2 hM) (randomChannel Q hQ p)
  have hne : ({e | ∃ (C : OuterCodebook Q M J) (dec : (Fin N → Fin Q) → PMF (Fin J)),
      e = worstCaseAdvErrProb hM C dec p}).Nonempty :=
    ⟨_, constOuterCodebook hQ, fun _ ↦ PMF.pure ⟨0, hJ⟩, rfl⟩
  refine le_csInf hne ?_
  rintro e ⟨C, dec, rfl⟩
  have heq : avgErrProb hM C (randomChannel Q hQ p) dec = advErrProb hM C dec p randAdv := by
    rw [avgErrProb_def, advErrProb]
    congr 1
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [condErrProb_def, hlaw (C m) m]
  calc
    optRandomErrProb Q M J N hM hQ p ≤ avgErrProb hM C (randomChannel Q hQ p) dec :=
      optErrProb_le_avgErrProb hM (randomChannel Q hQ p) C dec
    _ = advErrProb hM C dec p randAdv := heq
    _ ≤ worstCaseAdvErrProb hM C dec p :=
      advErrProb_le_worstCaseAdvErrProb hM C dec p hrandAdv

/-- `optAdversarialErrProb` is nonnegative. -/
theorem optAdversarialErrProb_nonneg (Q M J N : ℕ) (hM : 0 < M) (p : I) :
    0 ≤ optAdversarialErrProb Q M J N hM p :=
  Real.sInf_nonneg fun _ ⟨C, dec, he⟩ ↦ he ▸ worstCaseAdvErrProb_nonneg hM C dec p

/-- `optAdversarialErrProbNoMultiset` is nonnegative. -/
theorem optAdversarialErrProbNoMultiset_nonneg (Q M J N : ℕ) (hM : 0 < M) (p : I) :
    0 ≤ optAdversarialErrProbNoMultiset Q M J N hM p :=
  Real.sInf_nonneg fun _ ⟨C, dec, _, he⟩ ↦ he ▸ worstCaseAdvErrProb_nonneg hM C dec p

/-- For `0 < Q` and `0 < J`, `b ≤ optAdversarialErrProb Q M J N hM p` iff every outer codebook and
decoder has worst-case adversarial error probability at least `b`. -/
theorem le_optAdversarialErrProb_iff {Q M J N : ℕ}
    (hQ : 0 < Q) (hM : 0 < M) (hJ : 0 < J) (p : I) {b : ℝ} :
    b ≤ optAdversarialErrProb Q M J N hM p ↔
      ∀ (C : OuterCodebook Q M J) (dec : (Fin N → Fin Q) → PMF (Fin J)),
        b ≤ worstCaseAdvErrProb hM C dec p := by
  have hne : ({e | ∃ (C : OuterCodebook Q M J) (dec : (Fin N → Fin Q) → PMF (Fin J)),
      e = worstCaseAdvErrProb hM C dec p}).Nonempty :=
    ⟨_, constOuterCodebook hQ, fun _ ↦ PMF.pure ⟨0, hJ⟩, rfl⟩
  have hbdd : BddBelow {e | ∃ (C : OuterCodebook Q M J) (dec : (Fin N → Fin Q) → PMF (Fin J)),
      e = worstCaseAdvErrProb hM C dec p} :=
    ⟨0, fun _ ⟨C, dec, he⟩ ↦ he ▸ worstCaseAdvErrProb_nonneg hM C dec p⟩
  rw [optAdversarialErrProb, le_csInf_iff hbdd hne]
  exact ⟨fun h C dec ↦ h _ ⟨C, dec, rfl⟩, fun h _ ⟨C, dec, he⟩ ↦ he ▸ h C dec⟩

/-- For `M ≤ Q` and `0 < J`, `b ≤ optAdversarialErrProbNoMultiset Q M J N hM p` iff every
multiset-free outer codebook and decoder has worst-case adversarial error probability at least `b`.
-/
theorem le_optAdversarialErrProbNoMultiset_iff {Q M J N : ℕ}
    (hMQ : M ≤ Q) (hM : 0 < M) (hJ : 0 < J) (p : I) {b : ℝ} :
    b ≤ optAdversarialErrProbNoMultiset Q M J N hM p ↔
      ∀ (C : OuterCodebook Q M J) (dec : (Fin N → Fin Q) → PMF (Fin J)),
        IsMultisetFree C → b ≤ worstCaseAdvErrProb hM C dec p := by
  have hne : ({e | ∃ (C : OuterCodebook Q M J) (dec : (Fin N → Fin Q) → PMF (Fin J)),
      IsMultisetFree C ∧ e = worstCaseAdvErrProb hM C dec p}).Nonempty :=
    ⟨_, canonicalIndexBasedCodebook hMQ, fun _ ↦ PMF.pure ⟨0, hJ⟩,
      (canonicalIndexBasedCodebook_isIndexBased hMQ).isMultisetFree, rfl⟩
  have hbdd : BddBelow {e | ∃ (C : OuterCodebook Q M J) (dec : (Fin N → Fin Q) → PMF (Fin J)),
      IsMultisetFree C ∧ e = worstCaseAdvErrProb hM C dec p} :=
    ⟨0, fun _ ⟨C, dec, _, he⟩ ↦ he ▸ worstCaseAdvErrProb_nonneg hM C dec p⟩
  rw [optAdversarialErrProbNoMultiset, le_csInf_iff hbdd hne]
  exact ⟨fun h C dec hC ↦ h _ ⟨C, dec, hC, rfl⟩, fun h _ ⟨C, dec, hC, he⟩ ↦ he ▸ h C dec hC⟩

/-- Allowing multisets can only decrease optimal worst-case adversarial error probability relative
to multiset-free codebooks (when `M ≤ Q` and `0 < J`). -/
theorem optAdversarialErrProb_le_optAdversarialErrProbNoMultiset {Q M J N : ℕ}
    (hMQ : M ≤ Q) (hM : 0 < M) (hJ : 0 < J) (p : I) :
    optAdversarialErrProb Q M J N hM p ≤ optAdversarialErrProbNoMultiset Q M J N hM p := by
  have hne : ({e | ∃ (C : OuterCodebook Q M J) (dec : (Fin N → Fin Q) → PMF (Fin J)),
      IsMultisetFree C ∧ e = worstCaseAdvErrProb hM C dec p}).Nonempty :=
    ⟨_, canonicalIndexBasedCodebook hMQ, fun _ ↦ PMF.pure ⟨0, hJ⟩,
      (canonicalIndexBasedCodebook_isIndexBased hMQ).isMultisetFree, rfl⟩
  refine le_csInf hne fun _ ⟨C, dec, _, he⟩ ↦
    he ▸ optAdversarialErrProb_le_worstCaseAdvErrProb hM p C dec

end ErrorChannels

/-! ### 4. Non-Vacuity Witnesses -/

section Witnesses

/-- Explicit index-based outer codebook for `Q = 4, M = 2, J = 4`, using blocks
`B 0 = {0, 1}` and `B 1 = {2, 3}` and all four cross-block pairs. -/
def witnessIndexBasedCodebook : OuterCodebook 4 2 4
  | ⟨0, _⟩ => ⟨({(0 : Fin 4), 2} : Finset (Fin 4)).val, by decide⟩
  | ⟨1, _⟩ => ⟨({(0 : Fin 4), 3} : Finset (Fin 4)).val, by decide⟩
  | ⟨2, _⟩ => ⟨({(1 : Fin 4), 2} : Finset (Fin 4)).val, by decide⟩
  | ⟨3, _⟩ => ⟨({(1 : Fin 4), 3} : Finset (Fin 4)).val, by decide⟩

/-- `witnessIndexBasedCodebook` is genuinely index-based (and hence multiset-free). -/
theorem witnessIndexBasedCodebook_isIndexBased : IsIndexBased witnessIndexBasedCodebook := by
  let B : Fin 2 → Finset (Fin 4)
    | ⟨0, _⟩ => {0, 1}
    | ⟨1, _⟩ => {2, 3}
  refine ⟨B, 2, ?_, fun i ↦ by fin_cases i <;> decide, fun m ↦ ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [Function.onFun, B]
  · fin_cases m
    · exact ⟨![0, 2], fun i ↦ by fin_cases i <;> decide, by decide⟩
    · exact ⟨![0, 3], fun i ↦ by fin_cases i <;> decide, by decide⟩
    · exact ⟨![1, 2], fun i ↦ by fin_cases i <;> decide, by decide⟩
    · exact ⟨![1, 3], fun i ↦ by fin_cases i <;> decide, by decide⟩

/-- Non-vacuity witness showing the full channel ordering chain on `(Q, M, J, N) = (4, 2, 4, 2)`
for `p = 1 / 2`: `0 ≤ optNoiseless ≤ optErasure ≤ optRandom ≤ optAdversarial`. -/
theorem witness_channel_ordering :
    let p : I := ⟨1 / 2, by norm_num, by norm_num⟩
    0 ≤ optNoiselessErrProb 4 2 4 2 (by decide) ∧
      optNoiselessErrProb 4 2 4 2 (by decide) ≤ optErasureErrProb 4 2 4 2 (by decide) p ∧
      optErasureErrProb 4 2 4 2 (by decide) p ≤
        optRandomErrProb 4 2 4 2 (by decide) (by decide) p ∧
      optRandomErrProb 4 2 4 2 (by decide) (by decide) p ≤
        optAdversarialErrProb 4 2 4 2 (by decide) p := by
  intro p
  exact ⟨optErrProb_nonneg 4 2 4 2 (by decide) _,
    optNoiselessErrProb_le_optErrProb (by decide) (by decide) (by decide) (erasureChannel 4 p),
    optErasureErrProb_le_optRandomErrProb (by decide) (by decide) (by decide) p,
    optRandomErrProb_le_optAdversarialErrProb (by decide) (by decide) (by decide) p⟩

end Witnesses

end Papers.arxiv_2409_01223
