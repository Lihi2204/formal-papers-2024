module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paweł Sawicki, "Compactness in Lorentz
   sequence spaces", arXiv:2406.09565, https://arxiv.org/abs/2406.09565. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Operator.Basic

/-!
# Core Definitions for Lorentz Sequence Spaces (`arXiv:2406.09565`)

This module defines the foundational carriers and guarded Lorentz norms from Section 2 of Paweł
Sawicki's paper *Compactness in Lorentz sequence spaces* (`arXiv:2406.09565`), using `0`-indexed
sequences `ℕ → ℝ` and standard Lean axioms.

## Main declarations

* `WeightSequence`: positive, nonincreasing sequences `w : ℕ → ℝ` with `w 0 = 1`,
  `w i → 0`, and `¬ Summable w`.
* `eLorentzPermSum` and `eLorentzNorm`: the `ℝ≥0∞`-valued permutation sum and guarded Lorentz
  `(p, w)`-norm.
* `MemLorentzSeq`: membership predicate `eLorentzNorm p w a < ⊤`.
* `LorentzSeq`: the subtype `{a : ℕ → ℝ // MemLorentzSeq p w a}` for `1 ≤ p` and
  `w : WeightSequence`.
-/

@[expose] public section

namespace Papers.arxiv_2406_09565

open Filter Finset
open scoped NNReal ENNReal

/-! ### Weight sequences -/

/-- A weight sequence for a Lorentz sequence space: a strictly positive, nonincreasing sequence
`w : ℕ → ℝ` satisfying `w 0 = 1`, `w i → 0` as `i → ∞`, and divergent series `∑' i, w i`. -/
structure WeightSequence where
  /-- The underlying sequence `ℕ → ℝ`. -/
  toFun : ℕ → ℝ
  /-- Every entry of a weight sequence is strictly positive. -/
  pos' : ∀ i : ℕ, 0 < toFun i
  /-- Normalization at the initial index: `w 0 = 1`. -/
  zero_eq_one' : toFun 0 = 1
  /-- Monotonicity: `w` is antitone. -/
  antitone' : Antitone toFun
  /-- Asymptotic decay: `w i → 0` as `i → ∞`. -/
  tendsto_zero' : Tendsto toFun atTop (nhds 0)
  /-- Divergence of the weight series. -/
  not_summable' : ¬ Summable toFun

namespace WeightSequence

/-- View a `WeightSequence` as a function `ℕ → ℝ`. -/
instance instFunLike : DFunLike WeightSequence ℕ (fun _ ↦ ℝ) where
  coe := WeightSequence.toFun
  coe_injective w₁ w₂ h := by
    cases w₁
    cases w₂
    congr

/-- Extensionality for `WeightSequence`: two weight sequences are equal if they agree pointwise. -/
@[ext]
theorem ext {w₁ w₂ : WeightSequence} (h : ∀ i : ℕ, w₁ i = w₂ i) : w₁ = w₂ :=
  DFunLike.ext w₁ w₂ h

@[simp]
theorem coe_mk (f : ℕ → ℝ) (hpos : ∀ i : ℕ, 0 < f i) (h0 : f 0 = 1) (hant : Antitone f)
    (htend : Tendsto f atTop (nhds 0)) (hnsum : ¬ Summable f) :
    ⇑(WeightSequence.mk f hpos h0 hant htend hnsum) = f :=
  rfl

@[simp]
theorem toFun_eq_coe (w : WeightSequence) : w.toFun = w :=
  rfl

/-- Every entry of a weight sequence is strictly positive. -/
theorem pos (w : WeightSequence) (i : ℕ) : 0 < w i :=
  w.pos' i

/-- Every entry of a weight sequence is nonnegative. -/
theorem nonneg (w : WeightSequence) (i : ℕ) : 0 ≤ w i :=
  (w.pos i).le

/-- Every entry of a weight sequence is nonzero. -/
theorem ne_zero (w : WeightSequence) (i : ℕ) : w i ≠ 0 :=
  (w.pos i).ne'

/-- A weight sequence satisfies `w 0 = 1`. -/
@[simp]
theorem zero_eq_one (w : WeightSequence) : w 0 = 1 :=
  w.zero_eq_one'

/-- A weight sequence is antitone (nonincreasing). -/
theorem antitone (w : WeightSequence) : Antitone w :=
  w.antitone'

/-- Every entry of a weight sequence is at most `1`. -/
theorem le_one (w : WeightSequence) (i : ℕ) : w i ≤ 1 := by
  calc
    w i ≤ w 0 := w.antitone (Nat.zero_le i)
    _ = 1 := w.zero_eq_one

/-- A weight sequence converges to `0` at infinity. -/
theorem tendsto_zero (w : WeightSequence) : Tendsto w atTop (nhds 0) :=
  w.tendsto_zero'

/-- The series of a weight sequence diverges. -/
theorem not_summable (w : WeightSequence) : ¬ Summable w :=
  w.not_summable'

/-- The partial sums of a weight sequence diverge to `+∞`. -/
theorem tendsto_partialSums_atTop (w : WeightSequence) :
    Tendsto (fun n : ℕ ↦ ∑ i ∈ range n, w i) atTop atTop :=
  (not_summable_iff_tendsto_nat_atTop_of_nonneg w.nonneg).mp w.not_summable

/-- For any real bound `M`, some partial sum of a weight sequence strictly exceeds `M`. -/
theorem exists_sum_gt (w : WeightSequence) (M : ℝ) : ∃ n : ℕ, M < ∑ i ∈ range n, w i :=
  (w.tendsto_partialSums_atTop.eventually_gt_atTop M).exists

end WeightSequence

/-! ### Guarded `ℝ≥0∞`-valued Lorentz norm and membership predicate -/

/-- The `ℝ≥0∞`-valued weighted `p`-sum of `a` along a map `σ : ℕ → ℕ`. -/
noncomputable def eLorentzPermSum (a : ℕ → ℝ) (p : ℝ) (w : ℕ → ℝ) (σ : ℕ → ℕ) : ℝ≥0∞ :=
  ∑' i : ℕ, ENNReal.ofReal (|a (σ i)| ^ p * w i)

/-- Definitional unfolding of `eLorentzPermSum`. -/
theorem eLorentzPermSum_def (a : ℕ → ℝ) (p : ℝ) (w : ℕ → ℝ) (σ : ℕ → ℕ) :
    eLorentzPermSum a p w σ = ∑' i : ℕ, ENNReal.ofReal (|a (σ i)| ^ p * w i) :=
  rfl

/-- The `ℝ≥0∞`-valued Lorentz `(p, w)`-norm of a sequence `a : ℕ → ℝ`. -/
noncomputable def eLorentzNorm (p : ℝ) (w : ℕ → ℝ) (a : ℕ → ℝ) : ℝ≥0∞ :=
  (⨆ σ : Equiv.Perm ℕ, eLorentzPermSum a p w σ) ^ (1 / p)

/-- Definitional unfolding of `eLorentzNorm`. -/
theorem eLorentzNorm_def (p : ℝ) (w : ℕ → ℝ) (a : ℕ → ℝ) :
    eLorentzNorm p w a = (⨆ σ : Equiv.Perm ℕ, eLorentzPermSum a p w σ) ^ (1 / p) :=
  rfl

/-- Predicate asserting that `a : ℕ → ℝ` belongs to the Lorentz `(p, w)`-space, i.e., has finite
`eLorentzNorm p w a`. -/
def MemLorentzSeq (p : ℝ) (w : ℕ → ℝ) (a : ℕ → ℝ) : Prop :=
  eLorentzNorm p w a < ⊤

/-- Definitional unfolding of `MemLorentzSeq`. -/
theorem memLorentzSeq_def (p : ℝ) (w : ℕ → ℝ) (a : ℕ → ℝ) :
    MemLorentzSeq p w a = (eLorentzNorm p w a < ⊤) :=
  rfl

/-- Characterization of `MemLorentzSeq`. -/
@[simp, grind =]
theorem memLorentzSeq_iff {p : ℝ} {w : ℕ → ℝ} {a : ℕ → ℝ} :
    MemLorentzSeq p w a ↔ eLorentzNorm p w a < ⊤ :=
  Iff.rfl

/-! ### The Lorentz sequence space carrier `LorentzSeq p hp w` -/

/-- The Lorentz sequence space `L_{p, w}` of sequences `a : ℕ → ℝ` with finite Lorentz
`(p, w)`-norm for `1 ≤ p` and `w : WeightSequence`. -/
structure LorentzSeq (p : ℝ) (hp : 1 ≤ p) (w : WeightSequence) where
  /-- The underlying real-valued sequence. -/
  toFun : ℕ → ℝ
  /-- Membership proof: `eLorentzNorm p w toFun < ⊤`. -/
  mem_lorentz' : MemLorentzSeq p w toFun

namespace LorentzSeq

variable {p : ℝ} {hp : 1 ≤ p} {w : WeightSequence}

/-- View an element of `LorentzSeq p hp w` as a function `ℕ → ℝ`. -/
instance instFunLike : DFunLike (LorentzSeq p hp w) ℕ (fun _ ↦ ℝ) where
  coe := LorentzSeq.toFun
  coe_injective a b h := by
    cases a
    cases b
    congr

/-- Extensionality for `LorentzSeq`: two elements are equal if they agree pointwise. -/
@[ext]
theorem ext {a b : LorentzSeq p hp w} (h : ∀ i : ℕ, a i = b i) : a = b :=
  DFunLike.ext a b h

@[simp]
theorem coe_mk (f : ℕ → ℝ) (hf : MemLorentzSeq p w f) :
    ⇑(LorentzSeq.mk f hf : LorentzSeq p hp w) = f :=
  rfl

@[simp]
theorem toFun_eq_coe (a : LorentzSeq p hp w) : a.toFun = a :=
  rfl

/-- Membership property of `a : LorentzSeq p hp w`. -/
theorem mem_lorentz (a : LorentzSeq p hp w) : MemLorentzSeq p w a :=
  a.mem_lorentz'

end LorentzSeq

end Papers.arxiv_2406_09565
