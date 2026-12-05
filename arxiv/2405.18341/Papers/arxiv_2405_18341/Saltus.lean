module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Cruz-Uribe, Jacob Glidewell, "The
   Ross-Darboux-Stieltjes Integral", arXiv:2405.18341, https://arxiv.org/abs/2405.18341.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: David Cruz-Uribe, OFS and Jacob Glidewell,
"The Ross-Darboux-Stieltjes Integral", arXiv:2405.18341 (v1), https://arxiv.org/abs/2405.18341.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2405_18341/README.md.
-/

public import Papers.arxiv_2405_18341.OneSidedLimits

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Real
import TauCeti.Topology.EMetricSpace.BoundedVariation

/-!
# Saltus Sets, Saltus Functions, and Partial-Sum Approximations

This module formalizes saltus sets, left- and right-continuous saltus functions, reduced saltus
functions, bounded variation, and uniform and `bvNorm` approximation by finite partial sums on
`[a, b]` for David Cruz-Uribe, OFS and Jacob Glidewell, *The Ross-Darboux-Stieltjes Integral*
(`arXiv:2405.18341v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2405_18341.SaltusSet`, `SaltusSet.empty`, `SaltusSet.ofSeq`,
  `SaltusSet.saltusFun`, `SaltusSet.IsReduced`, `IsLeftContinuousSaltusFun`,
  `IsRightContinuousSaltusFun`, `IsReducedSaltusFun`: saltus sets and reduced saltus functions.
* `Papers.arxiv_2405_18341.SaltusSet.partialSum`, `SaltusSet.approxFinset`,
  `SaltusSet.approxFun`, `SaltusSet.tendstoUniformlyOn_approxFun`,
  `SaltusSet.tendstoBVNorm_approxFun`: finite partial-sum approximations in uniform and `BV` norms.

## Source correspondence

* Section 7, Definition 7.2: `SaltusSet`, `SaltusSet.ofSeq`,
  `SaltusSet.saltusFun`, `SaltusSet.IsLeftContParam`, `IsLeftContinuousSaltusFun`,
  `IsRightContinuousSaltusFun`, `SaltusSet.IsReduced`, `IsReducedSaltusFun`.
* Section 7 partial-sum and variation infrastructure: `SaltusSet.boundedVariationOn_saltusFun`,
  `SaltusSet.tendstoUniformlyOn_approxFun`, `SaltusSet.tendstoBVNorm_approxFun`,
  `SaltusSet.tendsto_sum_approxFinset_mul`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2405_18341

open Filter Set
open scoped Topology ENNReal NNReal

/-! ### Saltus sets and saltus functions -/

/-- A saltus set in `[a, b]`, consisting of a countable subset of `[a, b]` equipped with nonzero,
absolutely summable jump weights. -/
structure SaltusSet (a b : ℝ) where
  /-- Set of jump points in `[a, b]`. -/
  pts : Set ℝ
  /-- Every jump point lies in `[a, b]`. -/
  pts_subset : pts ⊆ Set.Icc a b
  /-- Countability of the set of jump points. -/
  countable_pts : pts.Countable
  /-- Nonzero jump weight assigned to each point of `pts`. -/
  weight : pts → ℝ
  /-- Every jump weight in the saltus set is nonzero. -/
  weight_ne_zero : ∀ p : pts, weight p ≠ 0
  /-- Absolute summability of the jump weights. -/
  summable_abs_weight : Summable fun p : pts ↦ |weight p|

namespace SaltusSet

section Basic

variable {a b : ℝ}

/-- Countability of the subtype `S.pts` of jump points of a saltus set `S`. -/
instance instCountablePts (S : SaltusSet a b) : Countable S.pts := S.countable_pts.to_subtype

/-- Summability of the jump weights of a saltus set `S`. -/
theorem summable_weight (S : SaltusSet a b) : Summable S.weight := S.summable_abs_weight.of_norm

/-- The empty saltus set in `[a, b]`. -/
def empty (a b : ℝ) : SaltusSet a b where
  pts := ∅
  pts_subset := Set.empty_subset _
  countable_pts := Set.countable_empty
  weight p := p.2.elim
  weight_ne_zero p := p.2.elim
  summable_abs_weight := summable_empty

@[simp, grind =]
theorem pts_empty (a b : ℝ) : (empty a b).pts = ∅ := rfl

/-- Saltus set in `[a, b]` constructed from an injective sequence of jump points `x : ℕ → ℝ` in
`[a, b]` and an absolutely summable sequence of nonzero weights `w : ℕ → ℝ`. -/
def ofSeq (x : ℕ → ℝ) (hx_inj : Function.Injective x) (hx_mem : ∀ i, x i ∈ Set.Icc a b)
    (w : ℕ → ℝ) (hw_ne : ∀ i, w i ≠ 0) (hw_sum : Summable fun i ↦ |w i|) : SaltusSet a b where
  pts := Set.range x
  pts_subset := Set.range_subset_iff.mpr hx_mem
  countable_pts := Set.countable_range x
  weight p := w ((Equiv.ofInjective x hx_inj).symm p)
  weight_ne_zero _ := hw_ne _
  summable_abs_weight := (Equiv.ofInjective x hx_inj).symm.summable_iff.mpr hw_sum

@[simp, grind =]
theorem pts_ofSeq (x : ℕ → ℝ) (hx_inj : Function.Injective x) (hx_mem : ∀ i, x i ∈ Set.Icc a b)
    (w : ℕ → ℝ) (hw_ne : ∀ i, w i ≠ 0) (hw_sum : Summable fun i ↦ |w i|) :
    (ofSeq x hx_inj hx_mem w hw_ne hw_sum).pts = Set.range x := rfl

@[simp]
theorem weight_ofSeq_apply (x : ℕ → ℝ) (hx_inj : Function.Injective x)
    (hx_mem : ∀ i, x i ∈ Set.Icc a b) (w : ℕ → ℝ) (hw_ne : ∀ i, w i ≠ 0)
    (hw_sum : Summable fun i ↦ |w i|) (i : ℕ) :
    (ofSeq x hx_inj hx_mem w hw_ne hw_sum).weight ⟨x i, Set.mem_range_self i⟩ = w i := by
  change w ((Equiv.ofInjective x hx_inj).symm (Equiv.ofInjective x hx_inj i)) = w i; simp

/-- The saltus function `x ↦ ∑'_{p ∈ S.pts} w(p) H_c(x - p)` associated to `S` and `c ∈ ℝ`. -/
def saltusFun (S : SaltusSet a b) (c x : ℝ) : ℝ :=
  ∑' p : S.pts, S.weight p * heavisideFun c (x - p.1)

theorem saltusFun_def (S : SaltusSet a b) (c x : ℝ) :
    S.saltusFun c x = ∑' p : S.pts, S.weight p * heavisideFun c (x - p.1) := rfl

private lemma abs_heavisideFun_le_max (c t : ℝ) : |heavisideFun c t| ≤ max 1 |c| := by
  rcases lt_trichotomy t 0 with ht | rfl | ht <;> simp [*, zero_le_one]

/-- Summability of the terms `w(p) H_c(x - p)` defining `S.saltusFun c x`. -/
theorem summable_weight_mul_heavisideFun (S : SaltusSet a b) (c x : ℝ) :
    Summable fun p : S.pts ↦ S.weight p * heavisideFun c (x - p.1) := by
  refine Summable.of_norm_bounded (S.summable_abs_weight.mul_left (max 1 |c|)) fun p ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, mul_comm (max 1 |c|)]
  exact mul_le_mul_of_nonneg_left (abs_heavisideFun_le_max c (x - p.1)) (abs_nonneg _)

@[simp, grind =]
theorem saltusFun_empty (a b c x : ℝ) : (empty a b).saltusFun c x = 0 := by simp [saltusFun, empty]

@[simp, grind =]
theorem saltusFun_ofSeq (x : ℕ → ℝ) (hx_inj : Function.Injective x)
    (hx_mem : ∀ i, x i ∈ Set.Icc a b) (w : ℕ → ℝ) (hw_ne : ∀ i, w i ≠ 0)
    (hw_sum : Summable fun i ↦ |w i|) (c t : ℝ) :
    (ofSeq x hx_inj hx_mem w hw_ne hw_sum).saltusFun c t =
      ∑' i : ℕ, w i * heavisideFun c (t - x i) :=
  ((Equiv.ofInjective x hx_inj).tsum_eq
    (fun p : (ofSeq x hx_inj hx_mem w hw_ne hw_sum).pts ↦
      (ofSeq x hx_inj hx_mem w hw_ne hw_sum).weight p * heavisideFun c (t - p.1))).symm.trans
    (tsum_congr fun _ ↦ by simp [ofSeq])

/-- Evaluation of `∑' p, w(p) f(p)` for a sequence-constructed saltus set `ofSeq`. -/
theorem tsum_weight_mul_ofSeq (x : ℕ → ℝ) (hx_inj : Function.Injective x)
    (hx_mem : ∀ i, x i ∈ Set.Icc a b) (w : ℕ → ℝ) (hw_ne : ∀ i, w i ≠ 0)
    (hw_sum : Summable fun i ↦ |w i|) (f : ℝ → ℝ) :
    (∑' p : (ofSeq x hx_inj hx_mem w hw_ne hw_sum).pts,
      (ofSeq x hx_inj hx_mem w hw_ne hw_sum).weight p * f p.1) = ∑' i : ℕ, w i * f (x i) :=
  ((Equiv.ofInjective x hx_inj).tsum_eq
    (fun p : (ofSeq x hx_inj hx_mem w hw_ne hw_sum).pts ↦
      (ofSeq x hx_inj hx_mem w hw_ne hw_sum).weight p * f p.1)).symm.trans
    (tsum_congr fun _ ↦ by simp [ofSeq])

/-- Parameter condition `c = 0` characterizing left-continuous Heaviside saltus series. -/
def IsLeftContParam (c : ℝ) : Prop := c = 0

theorem isLeftContParam_def (c : ℝ) : IsLeftContParam c = (c = 0) := rfl

@[simp, grind =]
theorem isLeftContParam_iff (c : ℝ) : IsLeftContParam c ↔ c = 0 := Iff.rfl

/-- Reducedness of `(S, c)`: either `c = 1` and `a ∉ S.pts`, or `c = 0` and `b ∉ S.pts`. -/
def IsReduced (S : SaltusSet a b) (c : ℝ) : Prop :=
  (c = 1 ∧ ∀ p : S.pts, p.1 ≠ a) ∨ (c = 0 ∧ ∀ p : S.pts, p.1 ≠ b)

theorem isReduced_def (S : SaltusSet a b) (c : ℝ) :
    S.IsReduced c = ((c = 1 ∧ ∀ p : S.pts, p.1 ≠ a) ∨ (c = 0 ∧ ∀ p : S.pts, p.1 ≠ b)) := rfl

@[simp, grind =]
theorem isReduced_iff (S : SaltusSet a b) (c : ℝ) :
    S.IsReduced c ↔ (c = 1 ∧ ∀ p : S.pts, p.1 ≠ a) ∨ (c = 0 ∧ ∀ p : S.pts, p.1 ≠ b) := Iff.rfl

/-- For a reduced pair `(S, c)`, every jump point `p ∈ S.pts` lies in `(a, b)` or is one of the
two admissible endpoint configurations `(a, 0)` or `(b, 1)`. -/
theorem IsReduced.cases_mem {c : ℝ} {S : SaltusSet a b} (hred : S.IsReduced c) (p : S.pts) :
    p.1 ∈ Set.Ioo a b ∨ (p.1 = a ∧ c = 0) ∨ (p.1 = b ∧ c = 1) := by
  have hp := S.pts_subset p.2
  rcases hred with ⟨rfl, hna⟩ | ⟨rfl, hnb⟩
  · rcases hp.2.eq_or_lt with heq | hlt
    · exact Or.inr (Or.inr ⟨heq, rfl⟩)
    · exact Or.inl ⟨lt_of_le_of_ne hp.1 (hna p).symm, hlt⟩
  · rcases hp.1.eq_or_lt with heq | hlt
    · exact Or.inr (Or.inl ⟨heq.symm, rfl⟩)
    · exact Or.inl ⟨hlt, lt_of_le_of_ne hp.2 (hnb p)⟩

end Basic

end SaltusSet

/-- `f` is a left-continuous saltus function on `[a, b]` if it agrees on `[a, b]` with
`S.saltusFun 0` for some `S : SaltusSet a b`. -/
def IsLeftContinuousSaltusFun (a b : ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ S : SaltusSet a b, ∀ x ∈ Set.Icc a b, f x = S.saltusFun 0 x

theorem isLeftContinuousSaltusFun_def (a b : ℝ) (f : ℝ → ℝ) :
    IsLeftContinuousSaltusFun a b f =
      ∃ S : SaltusSet a b, ∀ x ∈ Set.Icc a b, f x = S.saltusFun 0 x := rfl

@[simp, grind =]
theorem isLeftContinuousSaltusFun_iff (a b : ℝ) (f : ℝ → ℝ) :
    IsLeftContinuousSaltusFun a b f ↔
      ∃ S : SaltusSet a b, ∀ x ∈ Set.Icc a b, f x = S.saltusFun 0 x := Iff.rfl

/-- `f` is a right-continuous saltus function on `[a, b]` if it agrees on `[a, b]` with
`S.saltusFun 1` for some `S : SaltusSet a b`. -/
def IsRightContinuousSaltusFun (a b : ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ S : SaltusSet a b, ∀ x ∈ Set.Icc a b, f x = S.saltusFun 1 x

theorem isRightContinuousSaltusFun_def (a b : ℝ) (f : ℝ → ℝ) :
    IsRightContinuousSaltusFun a b f =
      ∃ S : SaltusSet a b, ∀ x ∈ Set.Icc a b, f x = S.saltusFun 1 x := rfl

@[simp, grind =]
theorem isRightContinuousSaltusFun_iff (a b : ℝ) (f : ℝ → ℝ) :
    IsRightContinuousSaltusFun a b f ↔
      ∃ S : SaltusSet a b, ∀ x ∈ Set.Icc a b, f x = S.saltusFun 1 x := Iff.rfl

/-- `f` is a reduced saltus function on `[a, b]` if it agrees on `[a, b]` with `S.saltusFun c` for
some `S : SaltusSet a b` and `c` satisfying `S.IsReduced c`. -/
def IsReducedSaltusFun (a b : ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ (S : SaltusSet a b) (c : ℝ), S.IsReduced c ∧ ∀ x ∈ Set.Icc a b, f x = S.saltusFun c x

theorem isReducedSaltusFun_def (a b : ℝ) (f : ℝ → ℝ) :
    IsReducedSaltusFun a b f =
      ∃ (S : SaltusSet a b) (c : ℝ), S.IsReduced c ∧ ∀ x ∈ Set.Icc a b, f x = S.saltusFun c x :=
  rfl

@[simp, grind =]
theorem isReducedSaltusFun_iff (a b : ℝ) (f : ℝ → ℝ) :
    IsReducedSaltusFun a b f ↔
      ∃ (S : SaltusSet a b) (c : ℝ), S.IsReduced c ∧ ∀ x ∈ Set.Icc a b, f x = S.saltusFun c x :=
  Iff.rfl

/-! ### Finite partial sums, bounded variation, and sequential approximation -/

namespace SaltusSet

section Approx

variable {a b : ℝ} (S : SaltusSet a b)

/-- Finite partial sum `∑_{p ∈ F} w(p) H_c(x - p)` of `S.saltusFun c` over `F : Finset S.pts`. -/
def partialSum (F : Finset S.pts) (c x : ℝ) : ℝ :=
  ∑ p ∈ F, S.weight p * heavisideFun c (x - p.1)

theorem partialSum_def (F : Finset S.pts) (c x : ℝ) :
    S.partialSum F c x = ∑ p ∈ F, S.weight p * heavisideFun c (x - p.1) := rfl

@[simp, grind =]
theorem partialSum_empty (c x : ℝ) : S.partialSum ∅ c x = 0 := by simp [partialSum]

private lemma boundedVariationOn_const_mul_Icc (r : ℝ) {f : ℝ → ℝ}
    (hf : BoundedVariationOn f (Set.Icc a b)) :
    BoundedVariationOn (fun x ↦ r * f x) (Set.Icc a b) :=
  (LipschitzWith.of_dist_le_mul (K := Real.toNNReal |r|) fun x y ↦ by
    simp [Real.dist_eq, ← mul_sub, abs_mul]).comp_boundedVariationOn hf

/-- Every finite partial sum `S.partialSum F c` has bounded variation on `[a, b]`. -/
theorem boundedVariationOn_partialSum (F : Finset S.pts) (c : ℝ) :
    BoundedVariationOn (S.partialSum F c) (Set.Icc a b) := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    exact (MonotoneOn.boundedVariationOn (f := fun _ : ℝ ↦ (0 : ℝ)) (C := 0)
      (fun _ _ _ _ _ ↦ le_rfl) (fun _ _ ↦ by simp)).congr fun x _ ↦ (S.partialSum_empty c x).symm
  | @insert p F hp ih =>
    exact ((boundedVariationOn_const_mul_Icc (S.weight p)
      (boundedVariationOn_heavisideFun_sub c p.1 a b)).add ih).congr fun x _ ↦ by
      simp [partialSum, Finset.sum_insert hp]

private lemma saltusFun_sub_partialSum_eq_tsum (F : Finset S.pts) (c x : ℝ) :
    S.saltusFun c x - S.partialSum F c x =
      ∑' p : {q : S.pts // q ∉ F}, S.weight p.1 * heavisideFun c (x - p.1.1) := by
  have h := (S.summable_weight_mul_heavisideFun c x).sum_add_tsum_subtype_compl F
  rw [saltusFun, partialSum, ← h]; ring

/-- Uniform tail estimate for `S.saltusFun c - S.partialSum F c` at any `x ∈ ℝ`. -/
theorem abs_saltusFun_sub_partialSum_le (F : Finset S.pts) (c x : ℝ) :
    |S.saltusFun c x - S.partialSum F c x| ≤
      max 1 |c| * ∑' p : {q : S.pts // q ∉ F}, |S.weight p.1| := by
  rw [S.saltusFun_sub_partialSum_eq_tsum F c x, ← tsum_mul_left, ← Real.norm_eq_abs]
  refine tsum_of_norm_bounded
    ((S.summable_abs_weight.subtype (· ∉ F)).mul_left (max 1 |c|)).hasSum fun p ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, mul_comm (max 1 |c|)]
  exact mul_le_mul_of_nonneg_left (abs_heavisideFun_le_max c (x - p.1.1)) (abs_nonneg _)

private lemma sum_abs_heavisideFun_chain_le (c x₀ : ℝ) {u : ℕ → ℝ} (hu : Monotone u) (n : ℕ) :
    ∑ i ∈ Finset.range n, |heavisideFun c (u (i + 1) - x₀) - heavisideFun c (u i - x₀)| ≤
      1 + 2 * |c| := by
  have hcomb (t : ℝ) : heavisideFun c t = (1 - c) * heavisideFun 0 t + c * heavisideFun 1 t := by
    simp only [heavisideFun_def]; split_ifs <;> ring
  have hchain (d : ℝ) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) :
      ∑ i ∈ Finset.range n, (heavisideFun d (u (i + 1) - x₀) - heavisideFun d (u i - x₀)) ≤ 1 := by
    rw [Finset.sum_range_sub (fun i ↦ heavisideFun d (u i - x₀)) n]
    have h1 : heavisideFun d (u n - x₀) ≤ 1 := by
      simp only [heavisideFun_def]; split_ifs <;> linarith
    have h0 : 0 ≤ heavisideFun d (u 0 - x₀) := by
      simp only [heavisideFun_def]; split_ifs <;> linarith
    linarith
  have hstep (i : ℕ) : |heavisideFun c (u (i + 1) - x₀) - heavisideFun c (u i - x₀)| ≤
      |1 - c| * (heavisideFun 0 (u (i + 1) - x₀) - heavisideFun 0 (u i - x₀)) +
        |c| * (heavisideFun 1 (u (i + 1) - x₀) - heavisideFun 1 (u i - x₀)) := by
    have hm0 := sub_nonneg.mpr (monotone_heavisideFun le_rfl zero_le_one
      (sub_le_sub_right (hu (Nat.le_succ i)) x₀))
    have hm1 := sub_nonneg.mpr (monotone_heavisideFun zero_le_one le_rfl
      (sub_le_sub_right (hu (Nat.le_succ i)) x₀))
    have hdiff : heavisideFun c (u (i + 1) - x₀) - heavisideFun c (u i - x₀) =
        (1 - c) * (heavisideFun 0 (u (i + 1) - x₀) - heavisideFun 0 (u i - x₀)) +
          c * (heavisideFun 1 (u (i + 1) - x₀) - heavisideFun 1 (u i - x₀)) := by
      rw [hcomb, hcomb]; ring
    rw [hdiff]
    exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg hm0, abs_of_nonneg hm1])
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.range n) ↦ hstep i
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  have hc0 := mul_le_mul_of_nonneg_left (hchain 0 le_rfl zero_le_one) (abs_nonneg (1 - c))
  have hc1 := mul_le_mul_of_nonneg_left (hchain 1 zero_le_one le_rfl) (abs_nonneg c)
  have htri : |1 - c| ≤ 1 + |c| := by simpa [sub_eq_add_neg] using abs_add_le (1 : ℝ) (-c)
  linarith

/-- Extended-real variation bound on the tail `S.saltusFun c - S.partialSum F c` on `[a, b]`. -/
theorem eVariationOn_saltusFun_sub_partialSum_le (F : Finset S.pts) (c : ℝ) :
    eVariationOn (S.saltusFun c - S.partialSum F c) (Set.Icc a b) ≤
      ENNReal.ofReal ((1 + 2 * |c|) * ∑' p : {q : S.pts // q ∉ F}, |S.weight p.1|) := by
  refine iSup_le fun ⟨n, u, hu, _⟩ ↦ ?_
  let T := {q : S.pts // q ∉ F}
  have hwT : Summable fun p : T ↦ |S.weight p.1| := S.summable_abs_weight.subtype (· ∉ F)
  have hs_each (i : ℕ) : Summable fun p : T ↦
      |S.weight p.1| * |heavisideFun c (u (i + 1) - p.1.1) - heavisideFun c (u i - p.1.1)| :=
    Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _))
      (fun p ↦ by
        have hd : |heavisideFun c (u (i + 1) - p.1.1) - heavisideFun c (u i - p.1.1)| ≤
            2 * max 1 |c| := (abs_sub _ _).trans (by
          linarith [abs_heavisideFun_le_max c (u (i + 1) - p.1.1),
            abs_heavisideFun_le_max c (u i - p.1.1)])
        linarith [mul_le_mul_of_nonneg_left hd (abs_nonneg (S.weight p.1))])
      (hwT.mul_left (2 * max 1 |c|))
  have hterm_le (i : ℕ) : |(S.saltusFun c - S.partialSum F c) (u (i + 1)) -
      (S.saltusFun c - S.partialSum F c) (u i)| ≤
      ∑' p : T, |S.weight p.1| *
        |heavisideFun c (u (i + 1) - p.1.1) - heavisideFun c (u i - p.1.1)| := by
    simp only [Pi.sub_apply, S.saltusFun_sub_partialSum_eq_tsum F c]
    have hs1 : Summable fun p : T ↦ S.weight p.1 * heavisideFun c (u (i + 1) - p.1.1) :=
      (S.summable_weight_mul_heavisideFun c (u (i + 1))).subtype (· ∉ F)
    have hs0 : Summable fun p : T ↦ S.weight p.1 * heavisideFun c (u i - p.1.1) :=
      (S.summable_weight_mul_heavisideFun c (u i)).subtype (· ∉ F)
    rw [← hs1.tsum_sub hs0, ← Real.norm_eq_abs]
    exact tsum_of_norm_bounded (hs_each i).hasSum fun p ↦ by
      rw [Real.norm_eq_abs, ← mul_sub, abs_mul]
  have hsum_real : ∑ i ∈ Finset.range n,
      |(S.saltusFun c - S.partialSum F c) (u (i + 1)) -
        (S.saltusFun c - S.partialSum F c) (u i)| ≤ (1 + 2 * |c|) * ∑' p : T, |S.weight p.1| :=
    (Finset.sum_le_sum fun i _ ↦ hterm_le i).trans <|
      ((Summable.tsum_finsetSum fun i _ ↦ hs_each i).symm.trans_le
        (Summable.tsum_le_tsum
          (fun p ↦ by
            rw [← Finset.mul_sum]
            exact mul_le_mul_of_nonneg_left (sum_abs_heavisideFun_chain_le c p.1.1 hu n)
              (abs_nonneg _))
          (summable_sum fun i _ ↦ hs_each i) (hwT.mul_right (1 + 2 * |c|)))).trans_eq
        (by rw [tsum_mul_right, mul_comm])
  rw [show ∑ i ∈ Finset.range n, edist ((S.saltusFun c - S.partialSum F c) (u (i + 1)))
      ((S.saltusFun c - S.partialSum F c) (u i)) = ENNReal.ofReal (∑ i ∈ Finset.range n,
        |(S.saltusFun c - S.partialSum F c) (u (i + 1)) -
          (S.saltusFun c - S.partialSum F c) (u i)|) by
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ abs_nonneg _]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [edist_dist, Real.dist_eq]]
  exact ENNReal.ofReal_le_ofReal hsum_real

/-- Every saltus function `S.saltusFun c` has bounded variation on `[a, b]`. -/
theorem boundedVariationOn_saltusFun (c : ℝ) :
    BoundedVariationOn (S.saltusFun c) (Set.Icc a b) := by
  have heq : S.saltusFun c = S.saltusFun c - S.partialSum ∅ c := by ext x; simp [partialSum]
  rw [BoundedVariationOn, heq]
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (S.eVariationOn_saltusFun_sub_partialSum_le ∅ c)

/-- Real total variation bound `(eVariationOn (S.saltusFun c) (Set.Icc a b)).toReal ≤
(1 + 2 * |c|) * ∑' p : S.pts, |S.weight p|`. -/
theorem toReal_eVariationOn_saltusFun_le (c : ℝ) :
    (eVariationOn (S.saltusFun c) (Set.Icc a b)).toReal ≤
      (1 + 2 * |c|) * ∑' p : S.pts, |S.weight p| := by
  have heq : S.saltusFun c = S.saltusFun c - S.partialSum ∅ c := by ext x; simp [partialSum]
  have htsum : (∑' p : {q : S.pts // q ∉ (∅ : Finset S.pts)}, |S.weight p.1|) =
      ∑' p : S.pts, |S.weight p| := by
    simpa using S.summable_abs_weight.sum_add_tsum_subtype_compl ∅
  have hvar := S.eVariationOn_saltusFun_sub_partialSum_le ∅ c
  rw [← heq, htsum] at hvar
  have hnn : 0 ≤ (1 + 2 * |c|) * ∑' p : S.pts, |S.weight p| :=
    mul_nonneg (by positivity) (tsum_nonneg fun _ ↦ abs_nonneg _)
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hvar).trans_eq (ENNReal.toReal_ofReal hnn)

/-- Monotone sequence of finite subsets exhausting `S.pts`. -/
def approxFinset (n : ℕ) : Finset S.pts :=
  by
    classical
    exact (Finset.range n).biUnion fun k ↦
      if h : ∃ p : S.pts, (Countable.exists_injective_nat S.pts).choose p = k then {h.choose} else ∅

private lemma mem_approxFinset_iff (n : ℕ) (p : S.pts) :
    p ∈ S.approxFinset n ↔ (Countable.exists_injective_nat S.pts).choose p < n := by
  classical
  let e := (Countable.exists_injective_nat S.pts).choose
  have hinj : Function.Injective e := (Countable.exists_injective_nat S.pts).choose_spec
  simp only [approxFinset, Finset.mem_biUnion, Finset.mem_range]
  refine ⟨?_, fun hlt ↦ ?_⟩
  · rintro ⟨k, hk, hp⟩
    split_ifs at hp with h
    · simp only [Finset.mem_singleton] at hp; rwa [hp, h.choose_spec]
    · simp at hp
  · have hex : ∃ q : S.pts, e q = e p := ⟨p, rfl⟩
    refine ⟨e p, hlt, ?_⟩
    simp only [e, hex, ↓reduceDIte, Finset.mem_singleton]
    exact hinj hex.choose_spec.symm

/-- Monotonicity of `S.approxFinset`. -/
theorem monotone_approxFinset : Monotone S.approxFinset :=
  fun _ _ hmn p hp ↦ (S.mem_approxFinset_iff _ p).mpr
    (((S.mem_approxFinset_iff _ p).mp hp).trans_le hmn)

/-- Every jump point of `S` eventually belongs to `S.approxFinset n`. -/
theorem exists_mem_approxFinset (p : S.pts) : ∃ N : ℕ, ∀ n ≥ N, p ∈ S.approxFinset n :=
  ⟨(Countable.exists_injective_nat S.pts).choose p + 1,
    fun n hn ↦ (S.mem_approxFinset_iff n p).mpr (by omega)⟩

/-- `S.approxFinset` tends to `atTop` in the directed order of finite subsets of `S.pts`. -/
theorem tendsto_approxFinset_atTop : Filter.Tendsto S.approxFinset Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  let e := (Countable.exists_injective_nat S.pts).choose
  intro F
  refine ⟨F.sup e + 1, fun n hn p hp ↦ (S.mem_approxFinset_iff n p).mpr ?_⟩
  have hle : e p ≤ F.sup e := Finset.le_sup (f := e) hp
  dsimp only [e] at hle hn ⊢; omega

/-- Finite partial sums over `S.approxFinset n` converge to `∑' p, g p` for any summable `g`. -/
theorem tendsto_sum_approxFinset_of_summable {g : S.pts → ℝ} (hg : Summable g) :
    Filter.Tendsto (fun n ↦ ∑ p ∈ S.approxFinset n, g p) Filter.atTop (nhds (∑' p : S.pts, g p)) :=
  hg.hasSum.comp S.tendsto_approxFinset_atTop

/-- Summability of `p ↦ S.weight p * f p` when `f` is bounded on `[a, b]`. -/
theorem summable_weight_mul_of_isBounded {f : ℝ → ℝ}
    (hf : Bornology.IsBounded (f '' Set.Icc a b)) :
    Summable fun p : S.pts ↦ S.weight p * f p.1 := by
  obtain ⟨M, hM⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mp hf
  refine Summable.of_norm_bounded (S.summable_abs_weight.mul_left (max M 0)) fun p ↦ ?_
  have hball : f p.1 ∈ Metric.closedBall (0 : ℝ) M := hM ⟨p.1, S.pts_subset p.2, rfl⟩
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hball
  rw [Real.norm_eq_abs, abs_mul, mul_comm (max M 0)]
  exact mul_le_mul_of_nonneg_left (hball.trans (le_max_left M 0)) (abs_nonneg _)

/-- Convergence of `∑_{p ∈ S.approxFinset n} w(p) f(p)` to `∑' p, w(p) f(p)` for any `f` bounded on
`[a, b]`. -/
theorem tendsto_sum_approxFinset_mul {f : ℝ → ℝ} (hf : Bornology.IsBounded (f '' Set.Icc a b)) :
    Filter.Tendsto (fun n ↦ ∑ p ∈ S.approxFinset n, S.weight p * f p.1) Filter.atTop
      (nhds (∑' p : S.pts, S.weight p * f p.1)) :=
  S.tendsto_sum_approxFinset_of_summable (S.summable_weight_mul_of_isBounded hf)

private lemma tendsto_tsum_compl_approxFinset_abs_weight :
    Filter.Tendsto (fun n ↦ ∑' p : {q : S.pts // q ∉ S.approxFinset n}, |S.weight p.1|)
      Filter.atTop (nhds 0) := by
  have hsub : Filter.Tendsto
      (fun n ↦ (∑' p : S.pts, |S.weight p|) - ∑ p ∈ S.approxFinset n, |S.weight p|)
      Filter.atTop (nhds 0) := by
    simpa [sub_self] using (tendsto_const_nhds (x := ∑' p : S.pts, |S.weight p|)).sub
      (S.tendsto_sum_approxFinset_of_summable S.summable_abs_weight)
  exact hsub.congr fun n ↦ by
    linarith [S.summable_abs_weight.sum_add_tsum_subtype_compl (S.approxFinset n)]

/-- Sequential step-function approximants `S.approxFun c n := S.partialSum (S.approxFinset n) c` to
`S.saltusFun c`. -/
def approxFun (c : ℝ) (n : ℕ) : ℝ → ℝ := S.partialSum (S.approxFinset n) c

theorem approxFun_def (c : ℝ) (n : ℕ) (x : ℝ) :
    S.approxFun c n x = S.partialSum (S.approxFinset n) c x := rfl

/-- Each approximant `S.approxFun c n` has bounded variation on `[a, b]`. -/
theorem boundedVariationOn_approxFun (c : ℝ) (n : ℕ) :
    BoundedVariationOn (S.approxFun c n) (Set.Icc a b) :=
  S.boundedVariationOn_partialSum (S.approxFinset n) c

/-- Uniform convergence of `S.approxFun c` to `S.saltusFun c` on `[a, b]`. -/
theorem tendstoUniformlyOn_approxFun (c : ℝ) :
    TendstoUniformlyOn (S.approxFun c) (S.saltusFun c) Filter.atTop (Set.Icc a b) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hzero : Filter.Tendsto
      (fun n ↦ max 1 |c| * ∑' p : {q : S.pts // q ∉ S.approxFinset n}, |S.weight p.1|)
      Filter.atTop (nhds 0) := by
    simpa using S.tendsto_tsum_compl_approxFinset_abs_weight.const_mul (max 1 |c|)
  filter_upwards [(tendsto_order.mp hzero).2 ε hε] with n hn x _
  exact (Real.dist_eq _ _).trans_lt ((S.abs_saltusFun_sub_partialSum_le _ c x).trans_lt hn)

/-- Convergence of `S.approxFun c` to `S.saltusFun c` in `bvNorm` on `[a, b]` (`a ≤ b`). -/
theorem tendstoBVNorm_approxFun (hab : a ≤ b) (c : ℝ) :
    TendstoBVNorm a b (S.approxFun c) (S.saltusFun c) := by
  refine ⟨S.boundedVariationOn_saltusFun c, ?_⟩
  have hzero : Filter.Tendsto
      (fun n ↦ (max 1 |c| + (1 + 2 * |c|)) *
        ∑' p : {q : S.pts // q ∉ S.approxFinset n}, |S.weight p.1|)
      Filter.atTop (nhds 0) := by
    simpa using S.tendsto_tsum_compl_approxFinset_abs_weight.const_mul (max 1 |c| + (1 + 2 * |c|))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hzero
    (fun n ↦ bvNorm_nonneg hab _) fun n ↦ ?_
  rw [bvNorm_sub_comm, bvNorm_def]
  have hsup : bvSupNorm a b (S.saltusFun c - S.approxFun c n) ≤
      max 1 |c| * ∑' p : {q : S.pts // q ∉ S.approxFinset n}, |S.weight p.1| :=
    bvSupNorm_le_of_forall_le hab fun x _ ↦
      S.abs_saltusFun_sub_partialSum_le (S.approxFinset n) c x
  have hnn : 0 ≤ (1 + 2 * |c|) *
      ∑' p : {q : S.pts // q ∉ S.approxFinset n}, |S.weight p.1| :=
    mul_nonneg (by positivity) (tsum_nonneg fun _ ↦ abs_nonneg _)
  have hvar : (eVariationOn (S.saltusFun c - S.approxFun c n) (Set.Icc a b)).toReal ≤
      (1 + 2 * |c|) * ∑' p : {q : S.pts // q ∉ S.approxFinset n}, |S.weight p.1| :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (S.eVariationOn_saltusFun_sub_partialSum_le (S.approxFinset n) c)).trans_eq
      (ENNReal.toReal_ofReal hnn)
  linarith


end Approx

end SaltusSet

end Papers.arxiv_2405_18341
