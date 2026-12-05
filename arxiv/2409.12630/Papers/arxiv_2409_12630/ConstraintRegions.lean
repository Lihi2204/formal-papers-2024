module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jannis Kurtz, "Bounding the Optimal Number
   of Policies for Robust K-Adaptability", arXiv:2409.12630, https://arxiv.org/abs/2409.12630v2.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_12630.ConstraintUncertainty
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

import PaperLib.Geometry.HyperplaneArrangement.Regions
import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.Normed.Lp.WithLp
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Topology.LocallyFinite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Recourse-Stable Region Bounds for Constraint Uncertainty

Formalization of Section 4.1 (items 1--4: `\mathcal{H}(x)`, `\eta`, rank-quotient Buck covers,
policy bounds, and Example 2 / Fig. 2) of Jannis Kurtz, *"Bounding the Optimal Number of
Policies for Robust K-Adaptability"*, `arXiv:2409.12630v2` (`main.tex:494-591`).

## Main declarations

- **Hyperplanes & `\eta` (`main.tex:509-518`)**: `hyperplaneSet`, `finite_hyperplaneSet`,
  `hyperplaneSet_ncard_le_*`, `maxHyperplaneCount`, `one_le_maxHyperplaneCount`,
  `hyperplaneSet_ncard_le_maxHyperplaneCount`, `maxHyperplaneCount_le_of_forall`.
- **Covers & rank (`lem:bound_regions_constraint_uncertainty`, `lem:bound_fixed_recourse`,
  `rem:bound_k_constraint_rank`)**: `sum_choose_le_three_mul_pow`, `exists_recourseStable_cover_*`,
  `fixedRecourseMatrix`, `maxFixedRecourseRank`, `rank_fixedRecourseMatrix_le_*`.
- **Policy bounds (`thm:bounds_k_constraint_uncertainty`) & Example 2**: optimal-value/optimality
  equivalences (`twoStageConstrOptVal_eq_*`, `isTwoStageConstrOptimal_iff_*`) and `exPlot*`.

## Source correspondence & errata

`main.tex:509-590`. Errata: None for this file.
-/

public section

namespace Papers.arxiv_2409_12630

open scoped BigOperators Finset Matrix RealInnerProductSpace

/-! ### 1. Hyperplane Family `\mathcal{H}(x)` and Maximum Count `\eta` -/

section HyperplaneFamily

/-- The family `\mathcal{H}(x)` of affine hyperplanes
`{ξ | ⟪sys.normalVec x y l, ξ⟫ = sys.rhsScalar x y l}` from `l : Fin m`, `y ∈ Yset x` meeting `U`.
-/
noncomputable def hyperplaneSet {n_x n_y n_ξ m : ℕ}
    (sys : AffineConstrSystem n_x n_y n_ξ m) (U : Set (EuclidVec n_ξ))
    (Yset : EuclidVec n_x → Set (Fin n_y → ℤ)) (x : EuclidVec n_x) :
    Set (Set (EuclidVec n_ξ)) :=
  {P : Set (EuclidVec n_ξ) | ∃ y ∈ Yset x, ∃ l : Fin m,
    P = {ξ : EuclidVec n_ξ | ⟪sys.normalVec x y l, ξ⟫ = sys.rhsScalar x y l} ∧ (P ∩ U).Nonempty}

lemma hyperplaneSet_def {n_x n_y n_ξ m : ℕ} (sys : AffineConstrSystem n_x n_y n_ξ m)
    (U : Set (EuclidVec n_ξ)) (Yset : EuclidVec n_x → Set (Fin n_y → ℤ)) (x : EuclidVec n_x) :
    hyperplaneSet sys U Yset x = {P : Set (EuclidVec n_ξ) | ∃ y ∈ Yset x, ∃ l : Fin m,
      P = {ξ : EuclidVec n_ξ | ⟪sys.normalVec x y l, ξ⟫ = sys.rhsScalar x y l} ∧
      (P ∩ U).Nonempty} := by simp only [hyperplaneSet]

@[simp] lemma mem_hyperplaneSet_iff {n_x n_y n_ξ m : ℕ}
    {sys : AffineConstrSystem n_x n_y n_ξ m} {U : Set (EuclidVec n_ξ)}
    {Yset : EuclidVec n_x → Set (Fin n_y → ℤ)} {x : EuclidVec n_x} {P : Set (EuclidVec n_ξ)} :
    P ∈ hyperplaneSet sys U Yset x ↔ ∃ y ∈ Yset x, ∃ l : Fin m,
      P = {ξ : EuclidVec n_ξ | ⟪sys.normalVec x y l, ξ⟫ = sys.rhsScalar x y l} ∧
      (P ∩ U).Nonempty := hyperplaneSet_def sys U Yset x ▸ Iff.rfl

/-- When `Yset x` is finite, `hyperplaneSet sys U Yset x` is finite. -/
theorem finite_hyperplaneSet {n_x n_y n_ξ m : ℕ} (sys : AffineConstrSystem n_x n_y n_ξ m)
    (U : Set (EuclidVec n_ξ)) (Yset : EuclidVec n_x → Set (Fin n_y → ℤ)) {x : EuclidVec n_x}
    (hY_fin : (Yset x).Finite) : (hyperplaneSet sys U Yset x).Finite := by
  refine ((hY_fin.prod Set.finite_univ).image fun p : (Fin n_y → ℤ) × Fin m ↦
    {ξ : EuclidVec n_ξ | ⟪sys.normalVec x p.1 p.2, ξ⟫ = sys.rhsScalar x p.1 p.2}).subset ?_
  rintro P hP; obtain ⟨y, hy, l, rfl, -⟩ := mem_hyperplaneSet_iff.mp hP
  exact ⟨(y, l), ⟨hy, Set.mem_univ l⟩, rfl⟩

/-- Upper bound on `(hyperplaneSet sys U Yset x).ncard` from a finite set `S` of normal-RHS pairs
covering every hyperplane in `hyperplaneSet sys U Yset x`. -/
theorem hyperplaneSet_ncard_le_of_finset {n_x n_y n_ξ m : ℕ}
    (sys : AffineConstrSystem n_x n_y n_ξ m) (U : Set (EuclidVec n_ξ))
    (Yset : EuclidVec n_x → Set (Fin n_y → ℤ)) (x : EuclidVec n_x)
    (S : Finset (EuclidVec n_ξ × ℝ)) (hS : ∀ P ∈ hyperplaneSet sys U Yset x,
      ∃ p ∈ S, P = {ξ : EuclidVec n_ξ | ⟪p.1, ξ⟫ = p.2}) :
    (hyperplaneSet sys U Yset x).ncard ≤ S.card := by
  let f : EuclidVec n_ξ × ℝ → Set (EuclidVec n_ξ) := fun p ↦ {ξ | ⟪p.1, ξ⟫ = p.2}
  refine (Set.ncard_le_ncard (fun P hP ↦ ?_) (S.finite_toSet.image f)).trans
    ((Set.ncard_image_le S.finite_toSet).trans_eq (Set.ncard_coe_finset S))
  obtain ⟨p, hpS, hPe⟩ := hS P hP; exact ⟨p, hpS, hPe.symm⟩

/-- Upper bound on `(hyperplaneSet sys U Yset x).ncard` when every `U`-intersecting constraint
pair `(sys.normalVec x y l, sys.rhsScalar x y l)` belongs to `S`. -/
theorem hyperplaneSet_ncard_le_of_pairs {n_x n_y n_ξ m : ℕ}
    (sys : AffineConstrSystem n_x n_y n_ξ m) (U : Set (EuclidVec n_ξ))
    (Yset : EuclidVec n_x → Set (Fin n_y → ℤ)) (x : EuclidVec n_x)
    (S : Finset (EuclidVec n_ξ × ℝ)) (hS : ∀ y ∈ Yset x, ∀ l : Fin m,
      ({ξ : EuclidVec n_ξ | ⟪sys.normalVec x y l, ξ⟫ = sys.rhsScalar x y l} ∩ U).Nonempty →
      (sys.normalVec x y l, sys.rhsScalar x y l) ∈ S) :
    (hyperplaneSet sys U Yset x).ncard ≤ S.card :=
  hyperplaneSet_ncard_le_of_finset sys U Yset x S fun P hP ↦ by
    obtain ⟨y, hy, l, rfl, hne⟩ := mem_hyperplaneSet_iff.mp hP; exact ⟨_, hS y hy l hne, rfl⟩

/-- If `Yset x ⊆ Y₀` with `Y₀` finite, then `(hyperplaneSet sys U Yset x).ncard ≤ Y₀.ncard * m`.
-/
theorem hyperplaneSet_ncard_le_mul {n_x n_y n_ξ m : ℕ} (sys : AffineConstrSystem n_x n_y n_ξ m)
    (U : Set (EuclidVec n_ξ)) (Yset : EuclidVec n_x → Set (Fin n_y → ℤ))
    {Y₀ : Set (Fin n_y → ℤ)} (hY₀_fin : Y₀.Finite) {x : EuclidVec n_x} (hYx : Yset x ⊆ Y₀) :
    (hyperplaneSet sys U Yset x).ncard ≤ Y₀.ncard * m := by
  classical
  let S := (hY₀_fin.toFinset ×ˢ (Finset.univ : Finset (Fin m))).image
    fun p ↦ (sys.normalVec x p.1 p.2, sys.rhsScalar x p.1 p.2)
  refine (hyperplaneSet_ncard_le_of_pairs sys U Yset x S fun y hy l _ ↦ Finset.mem_image.mpr
    ⟨(y, l), Finset.mem_product.mpr ⟨hY₀_fin.mem_toFinset.mpr (hYx hy), Finset.mem_univ l⟩,
      rfl⟩).trans (Finset.card_image_le.trans_eq
    (by simp [Finset.card_product, Set.ncard_eq_toFinset_card Y₀ hY₀_fin]))

/-- Maximum hyperplane count `\eta := \max\{1, \sup_{x \in X_{\mathrm{feas}}} |\mathcal{H}(x)|\}`
over all `(2RO-C)`-feasible first-stage decisions `x ∈ X`. -/
noncomputable def maxHyperplaneCount {n_x n_y n_ξ m : ℕ}
    (sys : AffineConstrSystem n_x n_y n_ξ m) (X : Set (EuclidVec n_x))
    (U : Set (EuclidVec n_ξ)) (Yset : EuclidVec n_x → Set (Fin n_y → ℤ)) : ℕ :=
  max 1 (sSup ((fun x ↦ (hyperplaneSet sys U Yset x).ncard) ''
    {x ∈ X | IsConstrFeasible sys U Yset x}))

lemma maxHyperplaneCount_def {n_x n_y n_ξ m : ℕ} (sys : AffineConstrSystem n_x n_y n_ξ m)
    (X : Set (EuclidVec n_x)) (U : Set (EuclidVec n_ξ))
    (Yset : EuclidVec n_x → Set (Fin n_y → ℤ)) : maxHyperplaneCount sys X U Yset =
      max 1 (sSup ((fun x ↦ (hyperplaneSet sys U Yset x).ncard) ''
        {x ∈ X | IsConstrFeasible sys U Yset x})) := by simp only [maxHyperplaneCount]

/-- By definition, `1 ≤ maxHyperplaneCount sys X U Yset`. -/
theorem one_le_maxHyperplaneCount {n_x n_y n_ξ m : ℕ} (sys : AffineConstrSystem n_x n_y n_ξ m)
    (X : Set (EuclidVec n_x)) (U : Set (EuclidVec n_ξ))
    (Yset : EuclidVec n_x → Set (Fin n_y → ℤ)) : 1 ≤ maxHyperplaneCount sys X U Yset :=
  maxHyperplaneCount_def sys X U Yset ▸ le_max_left _ _

/-- When `Yset x ⊆ Y₀` for all `x ∈ X` and `Y₀` is bounded, every `(2RO-C)`-feasible `x ∈ X`
satisfies `(hyperplaneSet sys U Yset x).ncard ≤ maxHyperplaneCount sys X U Yset`. -/
theorem hyperplaneSet_ncard_le_maxHyperplaneCount {n_x n_y n_ξ m : ℕ}
    (sys : AffineConstrSystem n_x n_y n_ξ m) (X : Set (EuclidVec n_x))
    (U : Set (EuclidVec n_ξ)) {Y₀ : Set (Fin n_y → ℤ)}
    (hY₀ : Bornology.IsBounded (intToEuclid '' Y₀))
    (Yset : EuclidVec n_x → Set (Fin n_y → ℤ)) (hYx : ∀ x ∈ X, Yset x ⊆ Y₀)
    {x : EuclidVec n_x} (hx : x ∈ X) (hfeas : IsConstrFeasible sys U Yset x) :
    (hyperplaneSet sys U Yset x).ncard ≤ maxHyperplaneCount sys X U Yset := by
  have hbdd : BddAbove ((fun x' ↦ (hyperplaneSet sys U Yset x').ncard) ''
      {x' ∈ X | IsConstrFeasible sys U Yset x'}) :=
    ⟨Y₀.ncard * m, fun _ ⟨x', ⟨hx', _⟩, h⟩ ↦ h ▸ hyperplaneSet_ncard_le_mul sys U Yset
      (finite_of_isBounded_intToEuclid hY₀) (hYx x' hx')⟩
  rw [maxHyperplaneCount_def]; exact (le_csSup hbdd ⟨x, ⟨hx, hfeas⟩, rfl⟩).trans (le_max_right _ _)

/-- Uniform upper bound on `maxHyperplaneCount`: if `1 ≤ M` and `(hyperplaneSet sys U Yset x).ncard
≤ M` for every `(2RO-C)`-feasible `x ∈ X`, then `maxHyperplaneCount sys X U Yset ≤ M`. -/
theorem maxHyperplaneCount_le_of_forall {n_x n_y n_ξ m : ℕ}
    (sys : AffineConstrSystem n_x n_y n_ξ m) (X : Set (EuclidVec n_x))
    (U : Set (EuclidVec n_ξ)) (Yset : EuclidVec n_x → Set (Fin n_y → ℤ)) {M : ℕ} (hM_pos : 1 ≤ M)
    (hM : ∀ x ∈ X, IsConstrFeasible sys U Yset x → (hyperplaneSet sys U Yset x).ncard ≤ M) :
    maxHyperplaneCount sys X U Yset ≤ M := by
  rw [maxHyperplaneCount_def]
  exact max_le hM_pos (csSup_le' fun _ ⟨x, ⟨hx, hfeas⟩, h⟩ ↦ h ▸ hM x hx hfeas)

end HyperplaneFamily

/-! ### 2. Buck Bound and Rank-Quotient Recourse-Stable Cover -/

section RankQuotientCover

private lemma two_pow_pred_le_factorial : ∀ i : ℕ, 1 ≤ i → 2 ^ (i - 1) ≤ i.factorial
  | 0, h => absurd h (by omega)
  | 1, _ => by decide
  | i + 2, _ => by
    rw [show i + 2 - 1 = (i + 1 - 1) + 1 by omega, pow_succ', Nat.factorial_succ]
    exact Nat.mul_le_mul (by omega) (two_pow_pred_le_factorial (i + 1) (by omega))

private lemma two_pow_mul_choose_le {η r i : ℕ} (hη : 1 ≤ η) (hi : i ≤ r) :
    2 ^ r * η.choose i ≤ 2 ^ (r + 1 - i) * η ^ r := by
  rcases Nat.eq_zero_or_pos i with rfl | hi_pos
  · simp only [Nat.choose_zero_right, mul_one, Nat.sub_zero, pow_succ']
    simpa only [mul_one] using Nat.mul_le_mul (by omega : 2 ^ r ≤ 2 * 2 ^ r) (one_le_pow₀ hη)
  · have hpow_i : 2 ^ (i - 1) * η.choose i ≤ η ^ r :=
      (Nat.mul_le_mul_right _ (two_pow_pred_le_factorial i hi_pos)).trans <|
        ((Nat.descFactorial_eq_factorial_mul_choose η i).symm ▸
          Nat.descFactorial_le_pow η i).trans (Nat.pow_le_pow_right hη hi)
    calc 2 ^ r * η.choose i
      _ = 2 ^ (r + 1 - i) * (2 ^ (i - 1) * η.choose i) := by
          rw [← mul_assoc, ← pow_add, show (r + 1 - i) + (i - 1) = r by omega]
      _ ≤ 2 ^ (r + 1 - i) * η ^ r := Nat.mul_le_mul_left _ hpow_i

private lemma sum_two_pow_sub_eq (r : ℕ) :
    ∑ i ∈ Finset.Ico 1 (r + 1), 2 ^ (r + 1 - i) + 2 = 2 ^ (r + 1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ r + 1), Finset.sum_congr rfl (fun i hi ↦ by
      have := (Finset.mem_Ico.mp hi).2
      rw [show r + 1 + 1 - i = (r + 1 - i) + 1 by omega, pow_succ']),
      show r + 1 + 1 - (r + 1) = 1 by omega, pow_one, ← Finset.mul_sum, pow_succ']; omega

/-- Elementary Buck polynomial bound: for any `η ≥ 1` and `r : ℕ`,
`∑_{i=0}^r \binom{η}{i} ≤ 3 * η ^ r`. -/
theorem sum_choose_le_three_mul_pow {η : ℕ} (hη : 1 ≤ η) (r : ℕ) :
    ∑ i ∈ Finset.range (r + 1), η.choose i ≤ 3 * η ^ r := by
  rcases Nat.eq_zero_or_pos r with rfl | _
  · simp
  · refine Nat.le_of_mul_le_mul_left ?_ (pow_pos (by norm_num : 0 < 2) r)
    have hsplit : Finset.range (r + 1) = insert 0 (Finset.Ico 1 (r + 1)) := by
      ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [Finset.mul_sum, hsplit, Finset.sum_insert (by simp)]
    have h0_le : 2 ^ r * η.choose 0 ≤ 2 ^ r * η ^ r := by
      simpa using Nat.mul_le_mul_left (2 ^ r) (one_le_pow₀ hη)
    have htail : ∑ i ∈ Finset.Ico 1 (r + 1), 2 ^ r * η.choose i ≤
        ∑ i ∈ Finset.Ico 1 (r + 1), 2 ^ (r + 1 - i) * η ^ r := Finset.sum_le_sum fun i hi ↦
      two_pow_mul_choose_le hη (Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hi).2)
    have hpow2 : 2 ^ r + ∑ i ∈ Finset.Ico 1 (r + 1), 2 ^ (r + 1 - i) ≤ 3 * 2 ^ r := by
      have := sum_two_pow_sub_eq r; rw [pow_succ'] at this; omega
    calc 2 ^ r * η.choose 0 + ∑ i ∈ Finset.Ico 1 (r + 1), 2 ^ r * η.choose i
      _ ≤ (2 ^ r + ∑ i ∈ Finset.Ico 1 (r + 1), 2 ^ (r + 1 - i)) * η ^ r := by
          rw [add_mul, Finset.sum_mul]; exact Nat.add_le_add h0_le htail
      _ ≤ 2 ^ r * (3 * η ^ r) := (Nat.mul_le_mul_right _ hpow2).trans_eq (by ring)

private lemma affine_ge_of_convex_ne {n : ℕ} {S : Set (EuclidVec n)} (hS : Convex ℝ S)
    (a : EuclidVec n) (c : ℝ) (hne : ∀ ξ ∈ S, ⟪a, ξ⟫ ≠ c) {ξ₁ ξ₂ : EuclidVec n}
    (h₁ : ξ₁ ∈ S) (h₂ : ξ₂ ∈ S) (hle : c ≤ ⟪a, ξ₁⟫) : c ≤ ⟪a, ξ₂⟫ := by
  by_contra hlt; push Not at hlt
  let d : ℝ := ⟪a, ξ₁⟫ - ⟪a, ξ₂⟫; have hd : 0 < d := by linarith
  let t : ℝ := (c - ⟪a, ξ₂⟫) / d
  have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ((div_le_one hd).mpr (by dsimp [d]; linarith))
  refine hne (t • ξ₁ + (1 - t) • ξ₂) (hS h₁ h₂ (div_nonneg (by linarith) hd.le) ht1 (by ring)) ?_
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
    show ⟪a, ξ₁⟫ = ⟪a, ξ₂⟫ + d by dsimp [d]; ring]
  linarith [div_mul_cancel₀ (c - ⟪a, ξ₂⟫) hd.ne',
    show t * (⟪a, ξ₂⟫ + d) + (1 - t) * ⟪a, ξ₂⟫ = ⟪a, ξ₂⟫ + t * d by ring]

private lemma convex_intrinsicInterior {n : ℕ} {U : Set (EuclidVec n)}
    (hU : Convex ℝ U) : Convex ℝ (intrinsicInterior ℝ U) := fun x hx y hy a b ha hb hab ↦ by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · rw [zero_add] at hab; subst hab; simpa using hy
  · rcases eq_or_lt_of_le hb with rfl | hb_pos
    · rw [add_zero] at hab; subst hab; simpa using hx
    · exact hU.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior hx
        (subset_intrinsicClosure (intrinsicInterior_subset hy)) ⟨a, b, ha_pos, hb_pos, hab, rfl⟩

private lemma exists_ball_subset_intrinsicInterior {n : ℕ} {U : Set (EuclidVec n)}
    {ξ : EuclidVec n} (hξ : ξ ∈ intrinsicInterior ℝ U) :
    ∃ δ > 0, ∀ v ∈ vectorSpan ℝ U, ‖v‖ < δ → ξ + v ∈ intrinsicInterior ℝ U := by
  rcases mem_intrinsicInterior.mp hξ with ⟨y, hy_int, hy_eq⟩
  let _ : Nonempty (affineSpan ℝ U) := ⟨y⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp isOpen_interior y hy_int
  refine ⟨δ, hδ, fun v hv hnorm ↦ mem_intrinsicInterior.mpr ⟨(⟨v, by
    rwa [direction_affineSpan]⟩ : (affineSpan ℝ U).direction) +ᵥ y, hball (by
      simpa [Subtype.dist_eq, dist_eq_norm] using hnorm), by
        change v + (y : EuclidVec n) = ξ + v; rw [hy_eq, add_comm]⟩⟩

private lemma exists_forall_ne_zero_of_finite_linearMap {S : Type*} [AddCommGroup S] [Module ℝ S]
    {α : Type*} (s : Finset α) (φ : α → (S →ₗ[ℝ] ℝ)) (hφ : ∀ a ∈ s, φ a ≠ 0) :
    ∃ v : S, ∀ a ∈ s, φ a v ≠ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun _ ha ↦ (Finset.notMem_empty _ ha).elim⟩
  | @insert a s _ ih =>
    obtain ⟨v, hv⟩ := ih fun b hb ↦ hφ b (Finset.mem_insert_of_mem hb)
    obtain ⟨w, hw⟩ : ∃ w : S, φ a w ≠ 0 := by
      by_contra h; push Not at h; exact hφ a (Finset.mem_insert_self a s) (LinearMap.ext h)
    let bad : Finset ℝ := (insert a s).image fun b ↦ -(φ b v) / (φ b w)
    obtain ⟨t, -, ht⟩ := Set.Infinite.exists_notMem_finset Set.infinite_univ bad
    refine ⟨v + t • w, fun b hb ↦ ?_⟩
    rw [map_add, map_smul, smul_eq_mul]
    by_cases hbw : φ b w = 0
    · rcases Finset.mem_insert.mp hb with rfl | hbs; · exact (hw hbw).elim
      rw [hbw, mul_zero, add_zero]; exact hv b hbs
    · intro hz; exact ht (Finset.mem_image.mpr ⟨b, hb, ((eq_div_iff hbw).mpr (by linarith)).symm⟩)

private lemma faceDim_eq_finrank_of_eval_ne_zero {ι V : Type*} [AddCommGroup V] [Module ℝ V]
    [Finite ι] (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) (q : V)
    (hq : ∀ i : ι, (A i).1 ≠ 0 → HyperplaneArrangement.eval (A i) q ≠ 0) :
    HyperplaneArrangement.faceDim (HyperplaneArrangement.faceAt A q).1 = Module.finrank ℝ V := by
  classical
  have := Fintype.ofFinite ι
  rw [HyperplaneArrangement.faceDim_def]
  have htop : vectorSpan ℝ (HyperplaneArrangement.faceAt A q).1 = ⊤ := by
    rw [eq_top_iff]; intro w _
    let rad : ι → ℝ := fun i ↦
      if (A i).1 = 0 then 1 else |HyperplaneArrangement.eval (A i) q| / (|(A i).1 w| + 1)
    let S : Finset ℝ := insert 1 (Finset.univ.image rad)
    let ε : ℝ := S.min' (Finset.insert_nonempty 1 _)
    have hε : 0 < ε := by
      dsimp only [ε]
      rcases Finset.mem_insert.mp (Finset.min'_mem S (Finset.insert_nonempty 1 _)) with h1 | hr'
      · rw [h1]; exact zero_lt_one
      · obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hr'; rw [← hi]; dsimp only [rad]
        split_ifs with hi0
        · exact zero_lt_one
        · exact div_pos (abs_pos.mpr (hq i hi0)) (by positivity)
    have hmem : q + (ε / 2) • w ∈ (HyperplaneArrangement.faceAt A q).1 := by
      rw [HyperplaneArrangement.coe_faceAt, HyperplaneArrangement.mem_faceOfPoint_iff]; funext i
      rw [HyperplaneArrangement.signVector_apply, HyperplaneArrangement.signVector_apply,
        HyperplaneArrangement.eval_add_smul]
      by_cases hi0 : (A i).1 = 0; · simp [hi0]
      have hhalf : ε / 2 < rad i := lt_of_lt_of_le (half_lt_self hε) (Finset.min'_le S _
        (Finset.mem_insert_of_mem (Finset.mem_image_of_mem rad (Finset.mem_univ i))))
      simp only [rad, hi0, ↓reduceIte] at hhalf
      have hbd := (lt_div_iff₀ (by positivity : 0 < |(A i).1 w| + 1)).mp hhalf
      have habs : |(ε / 2) * (A i).1 w| < |HyperplaneArrangement.eval (A i) q| := by
        rw [abs_mul, abs_of_pos (half_pos hε)]; nlinarith [abs_nonneg ((A i).1 w)]
      rcases lt_or_gt_of_ne (hq i hi0) with hneg | hpos
      · rw [abs_of_neg hneg] at habs
        rw [sign_neg hneg, sign_neg (by linarith [(abs_lt.mp habs).2])]
      · rw [abs_of_pos hpos] at habs
        rw [sign_pos hpos, sign_pos (by linarith [(abs_lt.mp habs).1])]
    have hsm := (vectorSpan ℝ (HyperplaneArrangement.faceAt A q).1).smul_mem (ε / 2)⁻¹ (by
      simpa [vsub_eq_sub] using
        vsub_mem_vectorSpan ℝ hmem (HyperplaneArrangement.self_mem_faceOfPoint A q))
    rwa [smul_smul, inv_mul_cancel₀ (half_pos hε).ne', one_smul] at hsm
  rw [htop, finrank_top]

private lemma closure_intrinsicInterior_superset {n : ℕ} {U : Set (EuclidVec n)}
    (hU_ne : U.Nonempty) (hU_conv : Convex ℝ U) : U ⊆ closure (intrinsicInterior ℝ U) := by
  obtain ⟨ξ₀, hξ₀⟩ := hU_ne.intrinsicInterior hU_conv
  intro y hy; rw [Metric.mem_closure_iff]; intro ε hε
  let t : ℝ := min (1 / 2 : ℝ) (ε / (2 * (‖ξ₀ - y‖ + 1)))
  have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
  refine ⟨t • ξ₀ + (1 - t) • y,
    hU_conv.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior
      hξ₀ (subset_intrinsicClosure hy) ⟨t, 1 - t, ht_pos,
        sub_pos.mpr (lt_of_le_of_lt (min_le_left _ _) (by norm_num)), by ring, rfl⟩, ?_⟩
  rw [dist_eq_norm, show y - (t • ξ₀ + (1 - t) • y) = t • (y - ξ₀) by
    rw [sub_add_eq_sub_sub, smul_sub, sub_smul, one_smul]; abel,
    norm_smul, Real.norm_of_nonneg ht_pos.le, norm_sub_rev]
  have hbd : t * (2 * (‖ξ₀ - y‖ + 1)) ≤ ε :=
    (le_div_iff₀ (by positivity : 0 < 2 * (‖ξ₀ - y‖ + 1))).mp (min_le_right _ _)
  nlinarith [norm_nonneg (ξ₀ - y)]

private def quotRegion {n : ℕ} {Q : Type*} [AddCommGroup Q] [Module ℝ Q]
    (U : Set (EuclidVec n)) (V₀ : Submodule ℝ (EuclidVec n)) (π₀ : V₀ →ₗ[ℝ] Q)
    (ξ₀ : EuclidVec n) (S : Set Q) : Set (EuclidVec n) :=
  {ξ ∈ intrinsicInterior ℝ U | ∃ hmem : ξ - ξ₀ ∈ V₀, π₀ ⟨ξ - ξ₀, hmem⟩ ∈ S}

private lemma convex_quotRegion {n : ℕ} {Q : Type*} [AddCommGroup Q] [Module ℝ Q]
    {U : Set (EuclidVec n)} (hU_conv : Convex ℝ U) (V₀ : Submodule ℝ (EuclidVec n))
    (π₀ : V₀ →ₗ[ℝ] Q) (ξ₀ : EuclidVec n) {S : Set Q} (hS : Convex ℝ S) :
    Convex ℝ (quotRegion U V₀ π₀ ξ₀ S) := by
  rintro ξ₁ ⟨hξ₁_int, hmem₁, hF₁⟩ ξ₂ ⟨hξ₂_int, hmem₂, hF₂⟩ a b ha hb hab
  have hsub_eq : (a • ξ₁ + b • ξ₂) - ξ₀ = a • (ξ₁ - ξ₀) + b • (ξ₂ - ξ₀) := by
    conv_lhs => rw [← one_smul ℝ ξ₀, ← hab, add_smul]
    rw [smul_sub, smul_sub]; abel
  have hmem : (a • ξ₁ + b • ξ₂) - ξ₀ ∈ V₀ :=
    hsub_eq ▸ V₀.add_mem (V₀.smul_mem a hmem₁) (V₀.smul_mem b hmem₂)
  refine ⟨convex_intrinsicInterior hU_conv hξ₁_int hξ₂_int ha hb hab, hmem, ?_⟩
  rw [show (⟨(a • ξ₁ + b • ξ₂) - ξ₀, hmem⟩ : V₀) =
      a • ⟨ξ₁ - ξ₀, hmem₁⟩ + b • ⟨ξ₂ - ξ₀, hmem₂⟩ from Subtype.ext hsub_eq,
    map_add, map_smul, map_smul]; exact hS hF₁ hF₂ ha hb hab

private lemma isRecourseStable_quotRegion {n_x n_y n_ξ m : ℕ} {ι Q : Type*}
    [AddCommGroup Q] [Module ℝ Q] [FiniteDimensional ℝ Q]
    (sys : AffineConstrSystem n_x n_y n_ξ m) {U : Set (EuclidVec n_ξ)} (hU_conv : Convex ℝ U)
    (Yset : EuclidVec n_x → Set (Fin n_y → ℤ)) (x : EuclidVec n_x)
    (V₀ : Submodule ℝ (EuclidVec n_ξ)) (π₀ : V₀ →ₗ[ℝ] Q) (toHyper : ι → EuclidVec n_ξ × ℝ)
    (hH_cov : ∀ P ∈ hyperplaneSet sys U Yset x,
      ∃ i : ι, P = {ξ : EuclidVec n_ξ | ⟪(toHyper i).1, ξ⟫ = (toHyper i).2})
    (ξ₀ : EuclidVec n_ξ) (A : ι → (Q →ₗ[ℝ] ℝ) × ℝ)
    (hA_eval : ∀ (i : ι) (v : V₀),
      HyperplaneArrangement.eval (A i) (π₀ v) = ⟪(toHyper i).1, ξ₀ + v.1⟫ - (toHyper i).2)
    (hA_zero : ∀ i : ι, (A i).1 = 0 → ∀ ξ ∈ U, ⟪(toHyper i).1, ξ⟫ = ⟪(toHyper i).1, ξ₀⟫)
    (F : HyperplaneArrangement.FaceOfDim A (Module.finrank ℝ Q))
    (hF_ne : (quotRegion U V₀ π₀ ξ₀ F.1.1).Nonempty) :
    IsRecourseStable sys U Yset x (quotRegion U V₀ π₀ ξ₀ F.1.1) := by
  let reg := quotRegion U V₀ π₀ ξ₀ F.1.1
  have hsub : reg ⊆ U := fun _ hξ ↦ intrinsicInterior_subset hξ.1
  rw [isRecourseStable_iff]
  refine ⟨hsub, convex_quotRegion hU_conv V₀ π₀ ξ₀ F.1.2.convex, Set.Subset.antisymm ?_ ?_⟩
  · intro y ⟨hy_Yx, ξ₁, hξ₁_reg, hy_feas₁⟩; refine ⟨hy_Yx, fun ξ₂ hξ₂_reg ↦ ?_⟩
    rw [AffineConstrSystem.isFeasible_iff_inner_ge] at hy_feas₁ ⊢; intro l
    let a := sys.normalVec x y l; let c := sys.rhsScalar x y l
    let P : Set (EuclidVec n_ξ) := {ξ | ⟪a, ξ⟫ = c}
    by_cases hPU : (P ∩ U).Nonempty
    · obtain ⟨i, hP_eq⟩ := hH_cov P (mem_hyperplaneSet_iff.mpr ⟨y, hy_Yx, l, rfl, hPU⟩)
      by_cases hf0 : (A i).1 = 0
      · obtain ⟨ξ_u, hξ_uP, hξ_uU⟩ := hPU
        have hξ_uP' : ⟪(toHyper i).1, ξ_u⟫ = (toHyper i).2 := by rwa [hP_eq] at hξ_uP
        have hξ₂_P : ξ₂ ∈ P := hP_eq ▸ (hA_zero i hf0 ξ₂ (hsub hξ₂_reg)).trans
          (hξ_uP'.symm.trans (hA_zero i hf0 ξ_u hξ_uU)).symm
        exact (show ⟪a, ξ₂⟫ = c from hξ₂_P).ge
      · have hev_ne : ∀ q ∈ F.1.1, HyperplaneArrangement.eval (A i) q ≠ 0 := fun q hqF hq0 ↦ by
          have hfz : ∀ q' ∈ F.1.1, HyperplaneArrangement.eval (A i) q' = 0 := fun q' hq'F ↦
            sign_eq_zero_iff.mp <| (congrFun ((HyperplaneArrangement.signOfFace_eq_signVector
              hq'F).symm.trans (HyperplaneArrangement.signOfFace_eq_signVector hqF)) i).trans
              (by simp [HyperplaneArrangement.signVector_apply, hq0])
          have hle_ker : vectorSpan ℝ F.1.1 ≤ LinearMap.ker (A i).1 := by
            rw [vectorSpan_def, Submodule.span_le]; rintro w ⟨q₁, hq₁, q₂, hq₂, rfl⟩
            simp [LinearMap.mem_ker, vsub_eq_sub, ← HyperplaneArrangement.eval_sub_eq,
              hfz q₁ hq₁, hfz q₂ hq₂]
          have hfin_le := Submodule.finrank_mono hle_ker
          rw [← HyperplaneArrangement.faceDim_def, F.2] at hfin_le
          have hne_top : LinearMap.ker (A i).1 ≠ ⊤ := fun htop ↦ hf0 <|
            LinearMap.ext fun q' ↦ LinearMap.mem_ker.mp (htop ▸ Submodule.mem_top)
          have hker_lt := Submodule.finrank_lt hne_top; omega
        have hne_reg : ∀ ξ ∈ reg, ⟪a, ξ⟫ ≠ c := fun ξ ⟨_, hmem, hF⟩ hξ_ac ↦ hev_ne _ hF <| by
          have hξ_P : ξ ∈ P := hξ_ac; rw [hP_eq] at hξ_P
          rw [hA_eval i ⟨ξ - ξ₀, hmem⟩, add_sub_cancel, sub_eq_zero]; exact hξ_P
        exact affine_ge_of_convex_ne (convex_quotRegion hU_conv V₀ π₀ ξ₀ F.1.2.convex)
          a c hne_reg hξ₁_reg hξ₂_reg (hy_feas₁ l)
    · rw [Set.not_nonempty_iff_eq_empty] at hPU
      refine affine_ge_of_convex_ne hU_conv a c (fun ξ hξU hξ_ac ↦
        Set.eq_empty_iff_forall_notMem.mp hPU ξ ⟨hξ_ac, hξU⟩)
        (hsub hξ₁_reg) (hsub hξ₂_reg) (hy_feas₁ l)
  · intro y ⟨hy_Yx, hy_all⟩; obtain ⟨ξ₁, hξ₁⟩ := hF_ne; exact ⟨hy_Yx, ξ₁, hξ₁, hy_all ξ₁ hξ₁⟩

private lemma intrinsicInterior_subset_closure_iUnion_quotRegion {n : ℕ} {ι Q : Type*}
    [AddCommGroup Q] [Module ℝ Q] [Finite ι]
    {U : Set (EuclidVec n)} (V₀ : Submodule ℝ (EuclidVec n)) (hV₀ : V₀ = vectorSpan ℝ U)
    (π₀ : V₀ →ₗ[ℝ] Q) (hπ₀ : Function.Surjective π₀) (ξ₀ : EuclidVec n) (hξ₀_U : ξ₀ ∈ U)
    (A : ι → (Q →ₗ[ℝ] ℝ) × ℝ) :
    intrinsicInterior ℝ U ⊆ closure (⋃ F : HyperplaneArrangement.FaceOfDim A (Module.finrank ℝ Q),
      quotRegion U V₀ π₀ ξ₀ F.1.1) := by
  classical
  have := Fintype.ofFinite ι
  intro ξ hξ_int; rw [Metric.mem_closure_iff]; intro ε hε
  obtain ⟨δ, hδ, hball⟩ := exists_ball_subset_intrinsicInterior hξ_int
  let δ' : ℝ := min δ ε; have hδ' : 0 < δ' := lt_min hδ hε
  let M : Finset ι := Finset.univ.filter fun i ↦ (A i).1 ≠ 0
  have hv₀ : ξ - ξ₀ ∈ V₀ := hV₀ ▸ by
    simpa [vsub_eq_sub] using vsub_mem_vectorSpan ℝ (intrinsicInterior_subset hξ_int) hξ₀_U
  have hξ'_ex : ∃ ξ' ∈ intrinsicInterior ℝ U, dist ξ ξ' < ε ∧ ∀ i ∈ M,
      ∃ hmem : ξ' - ξ₀ ∈ V₀, HyperplaneArrangement.eval (A i) (π₀ ⟨ξ' - ξ₀, hmem⟩) ≠ 0 := by
    by_cases hM : M.Nonempty
    · have hφ_ne : ∀ i ∈ M, (A i).1.comp π₀ ≠ 0 := fun i hiM hzero ↦
        (Finset.mem_filter.mp hiM).2 <| LinearMap.ext fun q ↦ by
          obtain ⟨v, rfl⟩ := hπ₀ q; exact LinearMap.congr_fun hzero v
      obtain ⟨w, hw⟩ := exists_forall_ne_zero_of_finite_linearMap M (fun i ↦ (A i).1.comp π₀) hφ_ne
      let v₀ : V₀ := ⟨ξ - ξ₀, hv₀⟩
      let bad : Finset ℝ := M.image fun i ↦
        -(HyperplaneArrangement.eval (A i) (π₀ v₀)) / ((A i).1 (π₀ w))
      let r_t : ℝ := δ' / (‖w.1‖ + 1); have hr_t : 0 < r_t := by positivity
      obtain ⟨t, ht_Ioo, ht_bad⟩ :=
        Set.Infinite.exists_notMem_finset (Set.Ioo_infinite (by linarith : -r_t < r_t)) bad
      have htw_norm : ‖t • w.1‖ < δ' := by
        rw [norm_smul, Real.norm_eq_abs]
        have hbd : |t| * (‖w.1‖ + 1) < δ' := (lt_div_iff₀ (by positivity)).mp (abs_lt.mpr ht_Ioo)
        nlinarith [abs_nonneg t, norm_nonneg w.1]
      refine ⟨ξ + t • w.1,
        hball (t • w.1) (hV₀ ▸ V₀.smul_mem t w.2) (lt_of_lt_of_le htw_norm (min_le_left _ _)),
        by rw [dist_eq_norm, sub_add_cancel_left, norm_neg]
           exact lt_of_lt_of_le htw_norm (min_le_right _ _), fun i hiM ↦ ?_⟩
      have hmem' : (ξ + t • w.1) - ξ₀ ∈ V₀ :=
        add_sub_right_comm ξ (t • w.1) ξ₀ ▸ V₀.add_mem hv₀ (V₀.smul_mem t w.2)
      refine ⟨hmem', ?_⟩
      rw [show (⟨(ξ + t • w.1) - ξ₀, hmem'⟩ : V₀) = v₀ + t • w from
        Subtype.ext (by simp [v₀, add_sub_right_comm]),
        map_add, map_smul, HyperplaneArrangement.eval_add_smul]
      exact fun hz ↦ ht_bad (Finset.mem_image.mpr
        ⟨i, hiM, ((eq_div_iff (show (A i).1 (π₀ w) ≠ 0 from hw i hiM)).mpr (by linarith)).symm⟩)
    · rw [Finset.not_nonempty_iff_eq_empty] at hM
      exact ⟨ξ, hξ_int, by simpa using hε, fun i hiM ↦ (by simp [hM] at hiM)⟩
  obtain ⟨ξ', hξ'_int, hξ'_dist, hξ'_ne⟩ := hξ'_ex
  have hmem' : ξ' - ξ₀ ∈ V₀ := hV₀ ▸ by
    simpa [vsub_eq_sub] using vsub_mem_vectorSpan ℝ (intrinsicInterior_subset hξ'_int) hξ₀_U
  let q' : Q := π₀ ⟨ξ' - ξ₀, hmem'⟩
  refine ⟨ξ', Set.mem_iUnion.mpr ⟨⟨HyperplaneArrangement.faceAt A q',
    faceDim_eq_finrank_of_eval_ne_zero A q' fun i hi ↦
      (hξ'_ne i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)).2⟩,
    ⟨hξ'_int, hmem', HyperplaneArrangement.self_mem_faceOfPoint A q'⟩⟩,
    by simpa [dist_comm] using hξ'_dist⟩

private lemma exists_recourseStable_cover_of_quot {n_x n_y n_ξ m : ℕ} {ι Q : Type*}
    [AddCommGroup Q] [Module ℝ Q] [FiniteDimensional ℝ Q] [Finite ι]
    (sys : AffineConstrSystem n_x n_y n_ξ m) {U : Set (EuclidVec n_ξ)}
    (hU_ne : U.Nonempty) (hU_conv : Convex ℝ U)
    (Yset : EuclidVec n_x → Set (Fin n_y → ℤ)) (x : EuclidVec n_x)
    (V₀ : Submodule ℝ (EuclidVec n_ξ)) (hV₀ : V₀ = vectorSpan ℝ U)
    (π₀ : V₀ →ₗ[ℝ] Q) (hπ₀ : Function.Surjective π₀) (toHyper : ι → EuclidVec n_ξ × ℝ)
    (hH_cov : ∀ P ∈ hyperplaneSet sys U Yset x,
      ∃ i : ι, P = {ξ : EuclidVec n_ξ | ⟪(toHyper i).1, ξ⟫ = (toHyper i).2})
    (ξ₀ : EuclidVec n_ξ) (hξ₀_U : ξ₀ ∈ U) (A : ι → (Q →ₗ[ℝ] ℝ) × ℝ)
    (hA_eval : ∀ (i : ι) (v : V₀),
      HyperplaneArrangement.eval (A i) (π₀ v) = ⟪(toHyper i).1, ξ₀ + v.1⟫ - (toHyper i).2)
    (hA_zero : ∀ i : ι, (A i).1 = 0 → ∀ ξ ∈ U, ⟪(toHyper i).1, ξ⟫ = ⟪(toHyper i).1, ξ₀⟫)
    {r : ℕ} (hrank : Module.finrank ℝ Q ≤ r)
    {N : ℕ} (hcard : @Fintype.card ι (Fintype.ofFinite ι) = N) :
    ∃ R : ℕ, 1 ≤ R ∧ R ≤ ∑ i ∈ Finset.range (r + 1), N.choose i ∧
      ∃ D : Fin R → Set (EuclidVec n_ξ),
        (∀ i : Fin R, IsRecourseStable sys U Yset x (D i)) ∧ U ⊆ ⋃ i : Fin R, closure (D i) := by
  classical
  let region : HyperplaneArrangement.FaceOfDim A (Module.finrank ℝ Q) → Set (EuclidVec n_ξ) :=
    fun F ↦ quotRegion U V₀ π₀ ξ₀ F.1.1
  have hcov_U : U ⊆ ⋃ F : HyperplaneArrangement.FaceOfDim A (Module.finrank ℝ Q),
      closure (region F) :=
    (closure_intrinsicInterior_superset hU_ne hU_conv).trans <| (closure_mono
      (intrinsicInterior_subset_closure_iUnion_quotRegion V₀ hV₀ π₀ hπ₀ ξ₀ hξ₀_U A)).trans_eq
        (closure_closure.trans (locallyFinite_of_finite _).closure_iUnion)
  let NF := {F : HyperplaneArrangement.FaceOfDim A (Module.finrank ℝ Q) // (region F).Nonempty}
  let R : ℕ := Fintype.card NF
  have hR_pos : 1 ≤ R := by
    obtain ⟨ξu, hξu⟩ := hU_ne; obtain ⟨F₀, hF₀⟩ := Set.mem_iUnion.mp (hcov_U hξu)
    have : Nonempty NF := ⟨⟨F₀, closure_nonempty_iff.mp ⟨ξu, hF₀⟩⟩⟩; exact Fintype.card_pos
  have hbuck := HyperplaneArrangement.card_faceOfDim_top_le A
  dsimp only at hbuck; rw [hcard] at hbuck
  have hR_le : R ≤ ∑ i ∈ Finset.range (r + 1), N.choose i := (Fintype.card_subtype_le _).trans
    (hbuck.trans (Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ hrank))))
  let e : Fin R ≃ NF := (Fintype.equivFin NF).symm
  refine ⟨R, hR_pos, hR_le, fun i ↦ region (e i).1, fun i ↦ isRecourseStable_quotRegion sys
    hU_conv Yset x V₀ π₀ toHyper hH_cov ξ₀ A hA_eval hA_zero (e i).1 (e i).2, fun ξ hξU ↦ ?_⟩
  obtain ⟨F, hF⟩ := Set.mem_iUnion.mp (hcov_U hξU)
  refine Set.mem_iUnion.mpr ⟨e.symm ⟨F, closure_nonempty_iff.mp ⟨ξ, hF⟩⟩, ?_⟩
  dsimp only; rw [Equiv.apply_symm_apply]; exact hF

/-- Key rank-quotient cover theorem: if `H_eff` covers all `U`-intersecting hyperplanes in
`hyperplaneSet sys U Yset x` and `V₀ ⧸ K₀` (`V₀ = vectorSpan ℝ U`, `K₀` common kernel) has
dimension `≤ r`, then `U` is covered by `1 ≤ R ≤ ∑_{i=0}^r \binom{|H_eff|}{i}` convex
recourse-stable regions. -/
theorem exists_recourseStable_cover_of_rank_le {n_x n_y n_ξ m : ℕ}
    (sys : AffineConstrSystem n_x n_y n_ξ m) {U : Set (EuclidVec n_ξ)}
    (hU_ne : U.Nonempty) (hU_conv : Convex ℝ U) (Yset : EuclidVec n_x → Set (Fin n_y → ℤ))
    (x : EuclidVec n_x) (H_eff : Finset (EuclidVec n_ξ × ℝ))
    (hH_cov : ∀ P ∈ hyperplaneSet sys U Yset x,
      ∃ h ∈ H_eff, P = {ξ : EuclidVec n_ξ | ⟪h.1, ξ⟫ = h.2}) {r : ℕ}
    (hrank : Module.finrank ℝ (vectorSpan ℝ U ⧸
      ⨅ h ∈ H_eff, LinearMap.ker ((innerSL ℝ h.1).toLinearMap.comp (vectorSpan ℝ U).subtype)) ≤ r) :
    ∃ R : ℕ, 1 ≤ R ∧ R ≤ ∑ i ∈ Finset.range (r + 1), H_eff.card.choose i ∧
      ∃ D : Fin R → Set (EuclidVec n_ξ),
        (∀ i : Fin R, IsRecourseStable sys U Yset x (D i)) ∧ U ⊆ ⋃ i : Fin R, closure (D i) := by
  classical
  let V₀ : Submodule ℝ (EuclidVec n_ξ) := vectorSpan ℝ U
  let φ : EuclidVec n_ξ → (V₀ →ₗ[ℝ] ℝ) := fun a ↦ (innerSL ℝ a).toLinearMap.comp V₀.subtype
  let K₀ : Submodule ℝ V₀ := ⨅ h ∈ H_eff, LinearMap.ker (φ h.1)
  obtain ⟨ξ₀, hξ₀⟩ := hU_ne.intrinsicInterior hU_conv
  have hξ₀_U : ξ₀ ∈ U := intrinsicInterior_subset hξ₀
  let fFun : H_eff → (V₀ ⧸ K₀ →ₗ[ℝ] ℝ) :=
    fun h ↦ K₀.liftQ (φ h.1.1) (iInf_le_of_le h.1 (iInf_le _ h.2))
  let A : H_eff → (V₀ ⧸ K₀ →ₗ[ℝ] ℝ) × ℝ := fun h ↦ (fFun h, h.1.2 - ⟪h.1.1, ξ₀⟫)
  have hA_eval : ∀ (h : H_eff) (v : V₀),
      HyperplaneArrangement.eval (A h) (K₀.mkQ v) = ⟪h.1.1, ξ₀ + v.1⟫ - h.1.2 := fun h v ↦ by
    rw [HyperplaneArrangement.eval_mk, show fFun h (K₀.mkQ v) = ⟪h.1.1, v.1⟫ by
      dsimp only [fFun]; rw [Submodule.mkQ_apply, Submodule.liftQ_apply]; simp [φ], inner_add_right]
    ring
  have hA_zero : ∀ h : H_eff, (A h).1 = 0 → ∀ ξ ∈ U, ⟪h.1.1, ξ⟫ = ⟪h.1.1, ξ₀⟫ :=
    fun h hf0 ξ hξU ↦ by
      have hv : ξ - ξ₀ ∈ V₀ := by simpa [V₀, vsub_eq_sub] using vsub_mem_vectorSpan ℝ hξU hξ₀_U
      have h0 : fFun h (K₀.mkQ ⟨ξ - ξ₀, hv⟩) = 0 := LinearMap.congr_fun hf0 _
      dsimp only [fFun] at h0; rw [Submodule.mkQ_apply, Submodule.liftQ_apply] at h0
      simp only [φ, LinearMap.comp_apply, Submodule.subtype_apply, ContinuousLinearMap.coe_coe,
        innerSL_apply_apply, inner_sub_right] at h0; linarith
  have hcard : @Fintype.card H_eff (Fintype.ofFinite H_eff) = H_eff.card := by
    rw [Subsingleton.elim (Fintype.ofFinite H_eff) inferInstance, Fintype.card_coe]
  exact exists_recourseStable_cover_of_quot sys hU_ne hU_conv Yset x V₀ rfl K₀.mkQ
    (Submodule.mkQ_surjective K₀) Subtype.val
    (fun P hP ↦ let ⟨h, hh, hPe⟩ := hH_cov P hP; ⟨⟨h, hh⟩, hPe⟩)
    ξ₀ hξ₀_U A hA_eval hA_zero hrank hcard

/-- Padding lemma: any `R₀`-element recourse-stable cover (`1 ≤ R₀ ≤ R`) extends to a
`Fin R`-indexed recourse-stable cover by repeating the first region. -/
theorem exists_recourseStable_cover_of_le {n_x n_y n_ξ m R₀ R : ℕ}
    {sys : AffineConstrSystem n_x n_y n_ξ m} {U : Set (EuclidVec n_ξ)}
    {Yset : EuclidVec n_x → Set (Fin n_y → ℤ)} {x : EuclidVec n_x} (hR₀_pos : 1 ≤ R₀)
    (hR : R₀ ≤ R) (D₀ : Fin R₀ → Set (EuclidVec n_ξ))
    (hD₀ : ∀ i : Fin R₀, IsRecourseStable sys U Yset x (D₀ i))
    (hcov₀ : U ⊆ ⋃ i : Fin R₀, closure (D₀ i)) : ∃ D : Fin R → Set (EuclidVec n_ξ),
      (∀ i : Fin R, IsRecourseStable sys U Yset x (D i)) ∧ U ⊆ ⋃ i : Fin R, closure (D i) := by
  let D : Fin R → Set (EuclidVec n_ξ) :=
    fun i ↦ if hi : i.1 < R₀ then D₀ ⟨i.1, hi⟩ else D₀ ⟨0, hR₀_pos⟩
  refine ⟨D, fun i ↦ by dsimp only [D]; split_ifs <;> [exact hD₀ _; exact hD₀ ⟨0, hR₀_pos⟩],
    fun ξ hξU ↦ ?_⟩
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hcov₀ hξU)
  exact Set.mem_iUnion.mpr ⟨⟨j.1, lt_of_lt_of_le j.2 hR⟩,
    (show D ⟨j.1, lt_of_lt_of_le j.2 hR⟩ = D₀ j by dsimp only [D]; simp [j.2]).symm ▸ hj⟩

/-- Polynomial-sized rank-quotient cover theorem: `U` admits a recourse-stable cover of size
`3 * (max 1 H_eff.card) ^ r` under the hypotheses of `exists_recourseStable_cover_of_rank_le`. -/
theorem exists_recourseStable_cover_of_rank_le_pow {n_x n_y n_ξ m : ℕ}
    (sys : AffineConstrSystem n_x n_y n_ξ m) {U : Set (EuclidVec n_ξ)}
    (hU_ne : U.Nonempty) (hU_conv : Convex ℝ U) (Yset : EuclidVec n_x → Set (Fin n_y → ℤ))
    (x : EuclidVec n_x) (H_eff : Finset (EuclidVec n_ξ × ℝ))
    (hH_cov : ∀ P ∈ hyperplaneSet sys U Yset x,
      ∃ h ∈ H_eff, P = {ξ : EuclidVec n_ξ | ⟪h.1, ξ⟫ = h.2}) {r : ℕ}
    (hrank : Module.finrank ℝ (vectorSpan ℝ U ⧸
      ⨅ h ∈ H_eff, LinearMap.ker ((innerSL ℝ h.1).toLinearMap.comp (vectorSpan ℝ U).subtype)) ≤ r) :
    ∃ D : Fin (3 * (max 1 H_eff.card) ^ r) → Set (EuclidVec n_ξ),
      (∀ i, IsRecourseStable sys U Yset x (D i)) ∧ U ⊆ ⋃ i, closure (D i) := by
  obtain ⟨R₀, hR₀_pos, hR₀_le, D₀, hD₀, hcov₀⟩ :=
    exists_recourseStable_cover_of_rank_le sys hU_ne hU_conv Yset x H_eff hH_cov hrank
  have hsum : ∑ i ∈ Finset.range (r + 1), H_eff.card.choose i ≤
      ∑ i ∈ Finset.range (r + 1), (max 1 H_eff.card).choose i :=
    Finset.sum_le_sum fun i _ ↦ Nat.choose_le_choose i (le_max_right 1 H_eff.card)
  exact exists_recourseStable_cover_of_le hR₀_pos (hR₀_le.trans (hsum.trans
    (sum_choose_le_three_mul_pow (le_max_left 1 H_eff.card) r))) D₀ hD₀ hcov₀

private lemma exists_rep_finset_of_finite {n_x n_y n_ξ m : ℕ}
    (sys : AffineConstrSystem n_x n_y n_ξ m) (U : Set (EuclidVec n_ξ))
    (Yset : EuclidVec n_x → Set (Fin n_y → ℤ)) {x : EuclidVec n_x} (hY_fin : (Yset x).Finite) :
    ∃ H_eff : Finset (EuclidVec n_ξ × ℝ), H_eff.card ≤ (hyperplaneSet sys U Yset x).ncard ∧
      (∀ P ∈ hyperplaneSet sys U Yset x, ∃ h ∈ H_eff, P = {ξ : EuclidVec n_ξ | ⟪h.1, ξ⟫ = h.2}) ∧
      (∀ h ∈ H_eff, ∃ y ∈ Yset x, ∃ l : Fin m, h.1 = sys.normalVec x y l) := by
  classical
  have hH_fin := finite_hyperplaneSet sys U Yset hY_fin
  let rep : Set (EuclidVec n_ξ) → EuclidVec n_ξ × ℝ := fun P ↦
    if hP : P ∈ hyperplaneSet sys U Yset x then let hw := mem_hyperplaneSet_iff.mp hP
      (sys.normalVec x hw.choose hw.choose_spec.2.choose,
        sys.rhsScalar x hw.choose hw.choose_spec.2.choose)
    else (0, 0)
  refine ⟨hH_fin.toFinset.image rep, Finset.card_image_le.trans_eq
    (Set.ncard_eq_toFinset_card _ hH_fin).symm, fun P hP ↦ ⟨rep P, Finset.mem_image_of_mem rep
      (hH_fin.mem_toFinset.mpr hP), ?_⟩, fun h hh ↦ ?_⟩
  · simp only [rep, hP, ↓reduceDIte]
    exact (mem_hyperplaneSet_iff.mp hP).choose_spec.2.choose_spec.1
  · obtain ⟨P, hP_fin, rfl⟩ := Finset.mem_image.mp hh
    have hP := hH_fin.mem_toFinset.mp hP_fin; simp only [rep, hP, ↓reduceDIte]
    exact ⟨_, (mem_hyperplaneSet_iff.mp hP).choose_spec.1, _, rfl⟩

private lemma exists_recourseStable_cover_of_rank_bound {n_x n_y n_ξ m : ℕ}
    (X : Set (EuclidVec n_x)) (sys : AffineConstrSystem n_x n_y n_ξ m) {U : Set (EuclidVec n_ξ)}
    (hU_ne : U.Nonempty) (hU_conv : Convex ℝ U) {Y₀ : Set (Fin n_y → ℤ)}
    (hY₀ : Bornology.IsBounded (intToEuclid '' Y₀)) (Yset : EuclidVec n_x → Set (Fin n_y → ℤ))
    (hYx : ∀ x ∈ X, Yset x ⊆ Y₀) {x : EuclidVec n_x} (hx : x ∈ X)
    (hfeas : IsConstrFeasible sys U Yset x) {r : ℕ}
    (hrank : ∀ H_eff : Finset (EuclidVec n_ξ × ℝ),
      (∀ h ∈ H_eff, ∃ y ∈ Yset x, ∃ l : Fin m, h.1 = sys.normalVec x y l) →
      Module.finrank ℝ (vectorSpan ℝ U ⧸ ⨅ h ∈ H_eff,
        LinearMap.ker ((innerSL ℝ h.1).toLinearMap.comp (vectorSpan ℝ U).subtype)) ≤ r) :
    ∃ D : Fin (3 * (maxHyperplaneCount sys X U Yset) ^ r) → Set (EuclidVec n_ξ),
      (∀ i, IsRecourseStable sys U Yset x (D i)) ∧ U ⊆ ⋃ i, closure (D i) := by
  obtain ⟨H_eff, hH_card, hH_cov, hH_norm⟩ := exists_rep_finset_of_finite sys U Yset
    ((finite_of_isBounded_intToEuclid hY₀).subset (hYx x hx))
  obtain ⟨D₀, hD₀, hcov₀⟩ := exists_recourseStable_cover_of_rank_le_pow sys hU_ne hU_conv Yset x
    H_eff hH_cov (hrank H_eff hH_norm)
  have hη : max 1 H_eff.card ≤ maxHyperplaneCount sys X U Yset :=
    max_le (one_le_maxHyperplaneCount sys X U Yset)
      (hH_card.trans (hyperplaneSet_ncard_le_maxHyperplaneCount sys X U hY₀ Yset hYx hx hfeas))
  exact exists_recourseStable_cover_of_le
    (Nat.mul_pos (by omega) (Nat.pow_pos (lt_of_lt_of_le (by omega) (le_max_left 1 _))))
    (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left hη r)) D₀ hD₀ hcov₀

/-- **Lemma**: for any `(2RO-C)`-feasible
`x ∈ X`, there exists a cover of `U` by `3 * η ^ n_ξ` convex recourse-stable regions. -/
theorem exists_recourseStable_cover_of_isConstrFeasible {n_x n_y n_ξ m : ℕ}
    (X : Set (EuclidVec n_x)) (sys : AffineConstrSystem n_x n_y n_ξ m) {U : Set (EuclidVec n_ξ)}
    (hU_ne : U.Nonempty) (hU_conv : Convex ℝ U) {Y₀ : Set (Fin n_y → ℤ)}
    (hY₀ : Bornology.IsBounded (intToEuclid '' Y₀)) (Yset : EuclidVec n_x → Set (Fin n_y → ℤ))
    (hYx : ∀ x ∈ X, Yset x ⊆ Y₀) {x : EuclidVec n_x} (hx : x ∈ X)
    (hfeas : IsConstrFeasible sys U Yset x) :
    ∃ D : Fin (3 * (maxHyperplaneCount sys X U Yset) ^ n_ξ) → Set (EuclidVec n_ξ),
      (∀ i, IsRecourseStable sys U Yset x (D i)) ∧ U ⊆ ⋃ i, closure (D i) :=
  exists_recourseStable_cover_of_rank_bound X sys hU_ne hU_conv hY₀ Yset hYx hx hfeas fun _ _ ↦
    (Submodule.finrank_quotient_le _).trans
      ((Submodule.finrank_le _).trans_eq finrank_euclideanSpace_fin)

/-- Fixed-recourse normal matrix `A(x) = (A^1 x - H_1, ..., A^{n_ξ} x - H_{n_ξ})` from
`\label{rem:bound_k_constraint_rank}`. -/
noncomputable def fixedRecourseMatrix {n_x n_y n_ξ m : ℕ}
    (sys : AffineConstrSystem n_x n_y n_ξ m) (x : EuclidVec n_x) :
    Matrix (Fin m) (Fin n_ξ) ℝ := Matrix.of fun l i ↦ (sys.Ai i *ᵥ x.ofLp) l - sys.Hi l i

lemma fixedRecourseMatrix_def {n_x n_y n_ξ m : ℕ} (sys : AffineConstrSystem n_x n_y n_ξ m)
    (x : EuclidVec n_x) : fixedRecourseMatrix sys x =
      Matrix.of fun l i ↦ (sys.Ai i *ᵥ x.ofLp) l - sys.Hi l i := by simp only [fixedRecourseMatrix]

@[simp] lemma fixedRecourseMatrix_apply {n_x n_y n_ξ m : ℕ}
    (sys : AffineConstrSystem n_x n_y n_ξ m) (x : EuclidVec n_x) (l : Fin m) (i : Fin n_ξ) :
    fixedRecourseMatrix sys x l i = (sys.Ai i *ᵥ x.ofLp) l - sys.Hi l i := by
  simp only [fixedRecourseMatrix, Matrix.of_apply]

/-- Under fixed recourse, `sys.normalVec x y l` equals the `l`-th row of `fixedRecourseMatrix sys x`
independently of `y`. -/
theorem normalVec_eq_fixedRecourseMatrix_row {n_x n_y n_ξ m : ℕ}
    {sys : AffineConstrSystem n_x n_y n_ξ m} (hfr : sys.IsFixedRecourse) (x : EuclidVec n_x)
    (y : Fin n_y → ℤ) (l : Fin m) :
    sys.normalVec x y l = WithLp.toLp 2 (fixedRecourseMatrix sys x l) := by
  ext i; simp [AffineConstrSystem.normalVec_apply, AffineConstrSystem.isFixedRecourse_iff.mp hfr i,
    fixedRecourseMatrix_apply]

/-- Maximum fixed-recourse matrix rank `\omega := \sup_{x \in X} \mathrm{rank}(A(x))`. -/
noncomputable def maxFixedRecourseRank {n_x n_y n_ξ m : ℕ}
    (sys : AffineConstrSystem n_x n_y n_ξ m) (X : Set (EuclidVec n_x)) : ℕ :=
  sSup ((fun x ↦ (fixedRecourseMatrix sys x).rank) '' X)

lemma maxFixedRecourseRank_def {n_x n_y n_ξ m : ℕ} (sys : AffineConstrSystem n_x n_y n_ξ m)
    (X : Set (EuclidVec n_x)) : maxFixedRecourseRank sys X =
      sSup ((fun x ↦ (fixedRecourseMatrix sys x).rank) '' X) := by simp only [maxFixedRecourseRank]

/-- The rank of `fixedRecourseMatrix sys x` is at most `min m n_ξ`. -/
theorem rank_fixedRecourseMatrix_le_min {n_x n_y n_ξ m : ℕ}
    (sys : AffineConstrSystem n_x n_y n_ξ m) (x : EuclidVec n_x) :
    (fixedRecourseMatrix sys x).rank ≤ min m n_ξ :=
  le_min (fixedRecourseMatrix sys x).rank_le_height (fixedRecourseMatrix sys x).rank_le_width

/-- Every `x ∈ X` satisfies `(fixedRecourseMatrix sys x).rank ≤ maxFixedRecourseRank sys X`. -/
theorem rank_fixedRecourseMatrix_le_maxFixedRecourseRank {n_x n_y n_ξ m : ℕ}
    (sys : AffineConstrSystem n_x n_y n_ξ m) {X : Set (EuclidVec n_x)} {x : EuclidVec n_x}
    (hx : x ∈ X) : (fixedRecourseMatrix sys x).rank ≤ maxFixedRecourseRank sys X := by
  have hbdd : BddAbove ((fun x' ↦ (fixedRecourseMatrix sys x').rank) '' X) :=
    ⟨min m n_ξ, fun _ ⟨x', _, h⟩ ↦ h ▸ rank_fixedRecourseMatrix_le_min sys x'⟩
  rw [maxFixedRecourseRank_def]; exact le_csSup hbdd ⟨x, hx, rfl⟩

/-- The maximum fixed-recourse rank satisfies `maxFixedRecourseRank sys X ≤ min m n_ξ`. -/
theorem maxFixedRecourseRank_le_min {n_x n_y n_ξ m : ℕ}
    (sys : AffineConstrSystem n_x n_y n_ξ m) (X : Set (EuclidVec n_x)) :
    maxFixedRecourseRank sys X ≤ min m n_ξ := by
  rw [maxFixedRecourseRank_def]
  exact csSup_le' fun _ ⟨x, _, h⟩ ↦ h ▸ rank_fixedRecourseMatrix_le_min sys x

private lemma finrank_quotient_le_rank_fixedRecourseMatrix {n_x n_y n_ξ m : ℕ}
    {sys : AffineConstrSystem n_x n_y n_ξ m} (hfr : sys.IsFixedRecourse) (U : Set (EuclidVec n_ξ))
    (x : EuclidVec n_x) (H_eff : Finset (EuclidVec n_ξ × ℝ))
    (hH_norm : ∀ h ∈ H_eff, ∃ y l, h.1 = sys.normalVec x y l) :
    Module.finrank ℝ (vectorSpan ℝ U ⧸
      ⨅ h ∈ H_eff, LinearMap.ker ((innerSL ℝ h.1).toLinearMap.comp (vectorSpan ℝ U).subtype)) ≤
      (fixedRecourseMatrix sys x).rank := by
  let V₀ : Submodule ℝ (EuclidVec n_ξ) := vectorSpan ℝ U
  let K₀ : Submodule ℝ V₀ :=
    ⨅ h ∈ H_eff, LinearMap.ker ((innerSL ℝ h.1).toLinearMap.comp V₀.subtype)
  let A : Matrix (Fin m) (Fin n_ξ) ℝ := fixedRecourseMatrix sys x
  let toFun := (WithLp.linearEquiv 2 ℝ (Fin n_ξ → ℝ)).toLinearMap
  let T : V₀ →ₗ[ℝ] (Fin m → ℝ) := A.mulVecLin.comp (toFun.comp V₀.subtype)
  have hker_le : LinearMap.ker T ≤ K₀ := fun v hv ↦ by
    simp only [K₀, Submodule.mem_iInf]; intro h hh
    obtain ⟨y, l, hh_eq⟩ := hH_norm h hh
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.subtype_apply,
      ContinuousLinearMap.coe_coe, innerSL_apply_apply, hh_eq,
      normalVec_eq_fixedRecourseMatrix_row hfr]
    have hrow : ⟪WithLp.toLp 2 (A l), v.1⟫ = (A *ᵥ v.1.ofLp) l := by
      simp only [PiLp.inner_apply, Matrix.mulVec, dotProduct, RCLike.inner_apply, conj_trivial]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    exact hrow.trans (congrFun (LinearMap.mem_ker.mp hv) l)
  have hle2 : Module.finrank ℝ (LinearMap.range T) ≤
      Module.finrank ℝ (LinearMap.range A.mulVecLin) :=
    Submodule.finrank_mono fun _ ⟨v, hv⟩ ↦ hv ▸ ⟨toFun v.1, rfl⟩
  exact (LinearMap.finrank_le_finrank_of_surjective (f := Submodule.factor hker_le) fun q ↦ by
    obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective K₀ q; exact ⟨(LinearMap.ker T).mkQ v, rfl⟩).trans
    ((LinearEquiv.finrank_eq (LinearMap.quotKerEquivRange T)) ▸ (hle2.trans_eq
      (by rw [Matrix.range_mulVecLin, Matrix.rank_eq_finrank_span_cols])))

/-- **Rank-sharpened cover bound**: under fixed recourse,
any `(2RO-C)`-feasible `x ∈ X` admits a cover of `U` by `3 * η ^ (fixedRecourseMatrix sys x).rank`
convex recourse-stable regions. -/
theorem exists_recourseStable_cover_of_fixedRecourse_rank {n_x n_y n_ξ m : ℕ}
    (X : Set (EuclidVec n_x)) (sys : AffineConstrSystem n_x n_y n_ξ m)
    (hfr : sys.IsFixedRecourse) {U : Set (EuclidVec n_ξ)} (hU_ne : U.Nonempty)
    (hU_conv : Convex ℝ U) {Y₀ : Set (Fin n_y → ℤ)}
    (hY₀ : Bornology.IsBounded (intToEuclid '' Y₀)) (Yset : EuclidVec n_x → Set (Fin n_y → ℤ))
    (hYx : ∀ x ∈ X, Yset x ⊆ Y₀) {x : EuclidVec n_x} (hx : x ∈ X)
    (hfeas : IsConstrFeasible sys U Yset x) :
    ∃ D : Fin (3 * (maxHyperplaneCount sys X U Yset) ^ (fixedRecourseMatrix sys x).rank) →
        Set (EuclidVec n_ξ),
      (∀ i, IsRecourseStable sys U Yset x (D i)) ∧ U ⊆ ⋃ i, closure (D i) :=
  exists_recourseStable_cover_of_rank_bound X sys hU_ne hU_conv hY₀ Yset hYx hx hfeas
    fun H_eff hH_norm ↦ finrank_quotient_le_rank_fixedRecourseMatrix hfr U x H_eff
      fun h hh ↦ let ⟨y, _, l, hl⟩ := hH_norm h hh; ⟨y, l, hl⟩

private lemma exists_recourseStable_cover_of_fixedRecourse_rank_le {n_x n_y n_ξ m : ℕ}
    (X : Set (EuclidVec n_x)) (sys : AffineConstrSystem n_x n_y n_ξ m)
    (hfr : sys.IsFixedRecourse) {U : Set (EuclidVec n_ξ)} (hU_ne : U.Nonempty)
    (hU_conv : Convex ℝ U) {Y₀ : Set (Fin n_y → ℤ)}
    (hY₀ : Bornology.IsBounded (intToEuclid '' Y₀)) (Yset : EuclidVec n_x → Set (Fin n_y → ℤ))
    (hYx : ∀ x ∈ X, Yset x ⊆ Y₀) {ω : ℕ} {x : EuclidVec n_x} (hx : x ∈ X)
    (hfeas : IsConstrFeasible sys U Yset x) (hω : (fixedRecourseMatrix sys x).rank ≤ ω) :
    ∃ D : Fin (3 * (maxHyperplaneCount sys X U Yset) ^ ω) → Set (EuclidVec n_ξ),
      (∀ i, IsRecourseStable sys U Yset x (D i)) ∧ U ⊆ ⋃ i, closure (D i) := by
  obtain ⟨D₀, hD₀, hcov₀⟩ := exists_recourseStable_cover_of_fixedRecourse_rank X sys hfr hU_ne
    hU_conv hY₀ Yset hYx hx hfeas
  have hη_pos : 1 ≤ maxHyperplaneCount sys X U Yset := one_le_maxHyperplaneCount sys X U Yset
  exact exists_recourseStable_cover_of_le (Nat.mul_pos (by omega) (Nat.pow_pos hη_pos))
    (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_right hη_pos hω)) D₀ hD₀ hcov₀

/-- **Lemma**: under fixed recourse, any `(2RO-C)`-feasible
`x ∈ X` admits a cover of `U` by `3 * η ^ (min m n_ξ)` convex recourse-stable regions. -/
theorem exists_recourseStable_cover_of_fixedRecourse {n_x n_y n_ξ m : ℕ}
    (X : Set (EuclidVec n_x)) (sys : AffineConstrSystem n_x n_y n_ξ m)
    (hfr : sys.IsFixedRecourse) {U : Set (EuclidVec n_ξ)} (hU_ne : U.Nonempty)
    (hU_conv : Convex ℝ U) {Y₀ : Set (Fin n_y → ℤ)}
    (hY₀ : Bornology.IsBounded (intToEuclid '' Y₀)) (Yset : EuclidVec n_x → Set (Fin n_y → ℤ))
    (hYx : ∀ x ∈ X, Yset x ⊆ Y₀) {x : EuclidVec n_x} (hx : x ∈ X)
    (hfeas : IsConstrFeasible sys U Yset x) :
    ∃ D : Fin (3 * (maxHyperplaneCount sys X U Yset) ^ (min m n_ξ)) → Set (EuclidVec n_ξ),
      (∀ i, IsRecourseStable sys U Yset x (D i)) ∧ U ⊆ ⋃ i, closure (D i) :=
  exists_recourseStable_cover_of_fixedRecourse_rank_le X sys hfr hU_ne hU_conv hY₀ Yset hYx
    hx hfeas (rank_fixedRecourseMatrix_le_min sys x)

end RankQuotientCover

/-! ### 3. Policy Bounds (`thm:bounds_k_constraint_uncertainty` and Remarks) -/

section PolicyBounds

variable {n_x n_y n_ξ m : ℕ} (X : Set (EuclidVec n_x)) (sys : AffineConstrSystem n_x n_y n_ξ m)

/-- `\label{thm:bounds_k_constraint_uncertainty}` (random recourse, optimal value). -/
theorem twoStageConstrOptVal_eq_kAdaptConstrOptVal_of_randomRecourse {U : Set (EuclidVec n_ξ)}
    (hU_ne : U.Nonempty) (hU_comp : IsCompact U) (hU_conv : Convex ℝ U)
    {Y₀ : Set (Fin n_y → ℤ)} (hY₀ : Bornology.IsBounded (intToEuclid '' Y₀))
    {Yset : EuclidVec n_x → Set (Fin n_y → ℤ)}
    (g : EuclidVec n_x → (Fin n_y → ℤ) → EuclidVec n_ξ → ℝ) (hYx : ∀ x ∈ X, Yset x ⊆ Y₀)
    (hg_cont : ∀ x ∈ X, ∀ y ∈ Yset x, ContinuousOn (g x y) U)
    (hg_conc : ∀ x ∈ X, ∀ y ∈ Yset x, ConcaveOn ℝ U (g x y)) {k : ℕ}
    (hk : min (3 * (maxHyperplaneCount sys X U Yset) ^ n_ξ * (n_ξ + 1)) Y₀.ncard ≤ k) :
    twoStageConstrOptVal X U Yset (constrObj g sys) =
      kAdaptConstrOptVal X U Yset (constrObj g sys) k :=
  twoStageConstrOptVal_eq_kAdaptConstrOptVal_of_cover_feasible X hU_ne hU_comp hY₀ g hYx hg_cont
    hg_conc (fun _ hx hf ↦ exists_recourseStable_cover_of_isConstrFeasible X sys hU_ne hU_conv
      hY₀ Yset hYx hx hf) hk

/-- `\label{thm:bounds_k_constraint_uncertainty}` (random recourse, optimality). -/
theorem isTwoStageConstrOptimal_iff_isKAdaptConstrOptimal_of_randomRecourse
    {U : Set (EuclidVec n_ξ)} (hU_ne : U.Nonempty) (hU_comp : IsCompact U) (hU_conv : Convex ℝ U)
    {Y₀ : Set (Fin n_y → ℤ)} (hY₀ : Bornology.IsBounded (intToEuclid '' Y₀))
    {Yset : EuclidVec n_x → Set (Fin n_y → ℤ)}
    (g : EuclidVec n_x → (Fin n_y → ℤ) → EuclidVec n_ξ → ℝ) (hYx : ∀ x ∈ X, Yset x ⊆ Y₀)
    (hg_cont : ∀ x ∈ X, ∀ y ∈ Yset x, ContinuousOn (g x y) U)
    (hg_conc : ∀ x ∈ X, ∀ y ∈ Yset x, ConcaveOn ℝ U (g x y)) {k : ℕ}
    (hk : min (3 * (maxHyperplaneCount sys X U Yset) ^ n_ξ * (n_ξ + 1)) Y₀.ncard ≤ k)
    (x : EuclidVec n_x) :
    IsTwoStageConstrOptimal X U Yset (constrObj g sys) x ↔
      IsKAdaptConstrOptimal X U Yset (constrObj g sys) k x :=
  isTwoStageConstrOptimal_iff_isKAdaptConstrOptimal_of_cover_feasible X hU_ne hU_comp hY₀ g hYx
    hg_cont hg_conc (fun _ hx hf ↦ exists_recourseStable_cover_of_isConstrFeasible X sys hU_ne
      hU_conv hY₀ Yset hYx hx hf) hk x

/-- `\label{thm:bounds_k_constraint_uncertainty}` (fixed recourse, optimal value). -/
theorem twoStageConstrOptVal_eq_kAdaptConstrOptVal_of_fixedRecourse (hfr : sys.IsFixedRecourse)
    {U : Set (EuclidVec n_ξ)} (hU_ne : U.Nonempty) (hU_comp : IsCompact U) (hU_conv : Convex ℝ U)
    {Y₀ : Set (Fin n_y → ℤ)} (hY₀ : Bornology.IsBounded (intToEuclid '' Y₀))
    {Yset : EuclidVec n_x → Set (Fin n_y → ℤ)}
    (g : EuclidVec n_x → (Fin n_y → ℤ) → EuclidVec n_ξ → ℝ) (hYx : ∀ x ∈ X, Yset x ⊆ Y₀)
    (hg_cont : ∀ x ∈ X, ∀ y ∈ Yset x, ContinuousOn (g x y) U)
    (hg_conc : ∀ x ∈ X, ∀ y ∈ Yset x, ConcaveOn ℝ U (g x y)) {k : ℕ}
    (hk : min (3 * (maxHyperplaneCount sys X U Yset) ^ (min m n_ξ) * (n_ξ + 1)) Y₀.ncard ≤ k) :
    twoStageConstrOptVal X U Yset (constrObj g sys) =
      kAdaptConstrOptVal X U Yset (constrObj g sys) k :=
  twoStageConstrOptVal_eq_kAdaptConstrOptVal_of_cover_feasible X hU_ne hU_comp hY₀ g hYx hg_cont
    hg_conc (fun _ hx hf ↦ exists_recourseStable_cover_of_fixedRecourse X sys hfr hU_ne hU_conv
      hY₀ Yset hYx hx hf) hk

/-- `\label{thm:bounds_k_constraint_uncertainty}` (fixed recourse, optimality). -/
theorem isTwoStageConstrOptimal_iff_isKAdaptConstrOptimal_of_fixedRecourse
    (hfr : sys.IsFixedRecourse) {U : Set (EuclidVec n_ξ)} (hU_ne : U.Nonempty)
    (hU_comp : IsCompact U) (hU_conv : Convex ℝ U) {Y₀ : Set (Fin n_y → ℤ)}
    (hY₀ : Bornology.IsBounded (intToEuclid '' Y₀)) {Yset : EuclidVec n_x → Set (Fin n_y → ℤ)}
    (g : EuclidVec n_x → (Fin n_y → ℤ) → EuclidVec n_ξ → ℝ) (hYx : ∀ x ∈ X, Yset x ⊆ Y₀)
    (hg_cont : ∀ x ∈ X, ∀ y ∈ Yset x, ContinuousOn (g x y) U)
    (hg_conc : ∀ x ∈ X, ∀ y ∈ Yset x, ConcaveOn ℝ U (g x y)) {k : ℕ}
    (hk : min (3 * (maxHyperplaneCount sys X U Yset) ^ (min m n_ξ) * (n_ξ + 1)) Y₀.ncard ≤ k)
    (x : EuclidVec n_x) :
    IsTwoStageConstrOptimal X U Yset (constrObj g sys) x ↔
      IsKAdaptConstrOptimal X U Yset (constrObj g sys) k x :=
  isTwoStageConstrOptimal_iff_isKAdaptConstrOptimal_of_cover_feasible X hU_ne hU_comp hY₀ g hYx
    hg_cont hg_conc (fun _ hx hf ↦ exists_recourseStable_cover_of_fixedRecourse X sys hfr hU_ne
      hU_conv hY₀ Yset hYx hx hf) hk x

/-- Remark (`main.tex:574-576`, random recourse, `ξ`-indep. objective, optimal value). -/
theorem twoStageConstrOptVal_eq_kAdaptConstrOptVal_of_randomRecourse_obj_indep
    {U : Set (EuclidVec n_ξ)} (hU_ne : U.Nonempty) (hU_conv : Convex ℝ U) {Y₀ : Set (Fin n_y → ℤ)}
    (hY₀ : Bornology.IsBounded (intToEuclid '' Y₀)) {Yset : EuclidVec n_x → Set (Fin n_y → ℤ)}
    (gBar : EuclidVec n_x → (Fin n_y → ℤ) → ℝ) (hYx : ∀ x ∈ X, Yset x ⊆ Y₀) {k : ℕ}
    (hk : min (3 * (maxHyperplaneCount sys X U Yset) ^ n_ξ) Y₀.ncard ≤ k) :
    twoStageConstrOptVal X U Yset (constrObj (fun x y _ ↦ gBar x y) sys) =
      kAdaptConstrOptVal X U Yset (constrObj (fun x y _ ↦ gBar x y) sys) k :=
  twoStageConstrOptVal_eq_kAdaptConstrOptVal_of_obj_indep_feasible X hU_ne hY₀ gBar hYx
    (fun _ hx hf ↦ exists_recourseStable_cover_of_isConstrFeasible X sys hU_ne hU_conv hY₀
      Yset hYx hx hf) hk

/-- Remark (`main.tex:574-576`, random recourse, `ξ`-indep. objective, optimality). -/
theorem isTwoStageConstrOptimal_iff_isKAdaptConstrOptimal_of_randomRecourse_obj_indep
    {U : Set (EuclidVec n_ξ)} (hU_ne : U.Nonempty) (hU_conv : Convex ℝ U) {Y₀ : Set (Fin n_y → ℤ)}
    (hY₀ : Bornology.IsBounded (intToEuclid '' Y₀)) {Yset : EuclidVec n_x → Set (Fin n_y → ℤ)}
    (gBar : EuclidVec n_x → (Fin n_y → ℤ) → ℝ) (hYx : ∀ x ∈ X, Yset x ⊆ Y₀) {k : ℕ}
    (hk : min (3 * (maxHyperplaneCount sys X U Yset) ^ n_ξ) Y₀.ncard ≤ k) (x : EuclidVec n_x) :
    IsTwoStageConstrOptimal X U Yset (constrObj (fun x y _ ↦ gBar x y) sys) x ↔
      IsKAdaptConstrOptimal X U Yset (constrObj (fun x y _ ↦ gBar x y) sys) k x :=
  isTwoStageConstrOptimal_iff_isKAdaptConstrOptimal_of_obj_indep_feasible X hU_ne hY₀ gBar hYx
    (fun _ hx hf ↦ exists_recourseStable_cover_of_isConstrFeasible X sys hU_ne hU_conv hY₀
      Yset hYx hx hf) hk x

/-- Remark (`main.tex:574-576`, fixed recourse, `ξ`-indep. objective, optimal value). -/
theorem twoStageConstrOptVal_eq_kAdaptConstrOptVal_of_fixedRecourse_obj_indep
    (hfr : sys.IsFixedRecourse) {U : Set (EuclidVec n_ξ)} (hU_ne : U.Nonempty)
    (hU_conv : Convex ℝ U) {Y₀ : Set (Fin n_y → ℤ)}
    (hY₀ : Bornology.IsBounded (intToEuclid '' Y₀)) {Yset : EuclidVec n_x → Set (Fin n_y → ℤ)}
    (gBar : EuclidVec n_x → (Fin n_y → ℤ) → ℝ) (hYx : ∀ x ∈ X, Yset x ⊆ Y₀) {k : ℕ}
    (hk : min (3 * (maxHyperplaneCount sys X U Yset) ^ (min m n_ξ)) Y₀.ncard ≤ k) :
    twoStageConstrOptVal X U Yset (constrObj (fun x y _ ↦ gBar x y) sys) =
      kAdaptConstrOptVal X U Yset (constrObj (fun x y _ ↦ gBar x y) sys) k :=
  twoStageConstrOptVal_eq_kAdaptConstrOptVal_of_obj_indep_feasible X hU_ne hY₀ gBar hYx
    (fun _ hx hf ↦ exists_recourseStable_cover_of_fixedRecourse X sys hfr hU_ne hU_conv hY₀
      Yset hYx hx hf) hk

/-- Remark (`main.tex:574-576`, fixed recourse, `ξ`-indep. objective, optimality). -/
theorem isTwoStageConstrOptimal_iff_isKAdaptConstrOptimal_of_fixedRecourse_obj_indep
    (hfr : sys.IsFixedRecourse) {U : Set (EuclidVec n_ξ)} (hU_ne : U.Nonempty)
    (hU_conv : Convex ℝ U) {Y₀ : Set (Fin n_y → ℤ)}
    (hY₀ : Bornology.IsBounded (intToEuclid '' Y₀)) {Yset : EuclidVec n_x → Set (Fin n_y → ℤ)}
    (gBar : EuclidVec n_x → (Fin n_y → ℤ) → ℝ) (hYx : ∀ x ∈ X, Yset x ⊆ Y₀) {k : ℕ}
    (hk : min (3 * (maxHyperplaneCount sys X U Yset) ^ (min m n_ξ)) Y₀.ncard ≤ k)
    (x : EuclidVec n_x) :
    IsTwoStageConstrOptimal X U Yset (constrObj (fun x y _ ↦ gBar x y) sys) x ↔
      IsKAdaptConstrOptimal X U Yset (constrObj (fun x y _ ↦ gBar x y) sys) k x :=
  isTwoStageConstrOptimal_iff_isKAdaptConstrOptimal_of_obj_indep_feasible X hU_ne hY₀ gBar hYx
    (fun _ hx hf ↦ exists_recourseStable_cover_of_fixedRecourse X sys hfr hU_ne hU_conv hY₀
      Yset hYx hx hf) hk x

/-- `\label{rem:bound_k_constraint_rank}` (fixed recourse rank bound `ω`, optimal value). -/
theorem twoStageConstrOptVal_eq_kAdaptConstrOptVal_of_fixedRecourse_rank
    (hfr : sys.IsFixedRecourse) {U : Set (EuclidVec n_ξ)} (hU_ne : U.Nonempty)
    (hU_comp : IsCompact U) (hU_conv : Convex ℝ U) {Y₀ : Set (Fin n_y → ℤ)}
    (hY₀ : Bornology.IsBounded (intToEuclid '' Y₀)) {Yset : EuclidVec n_x → Set (Fin n_y → ℤ)}
    (g : EuclidVec n_x → (Fin n_y → ℤ) → EuclidVec n_ξ → ℝ) (hYx : ∀ x ∈ X, Yset x ⊆ Y₀)
    (hg_cont : ∀ x ∈ X, ∀ y ∈ Yset x, ContinuousOn (g x y) U)
    (hg_conc : ∀ x ∈ X, ∀ y ∈ Yset x, ConcaveOn ℝ U (g x y)) {ω : ℕ}
    (hω : ∀ x ∈ X, IsConstrFeasible sys U Yset x → (fixedRecourseMatrix sys x).rank ≤ ω) {k : ℕ}
    (hk : min (3 * (maxHyperplaneCount sys X U Yset) ^ ω * (n_ξ + 1)) Y₀.ncard ≤ k) :
    twoStageConstrOptVal X U Yset (constrObj g sys) =
      kAdaptConstrOptVal X U Yset (constrObj g sys) k :=
  twoStageConstrOptVal_eq_kAdaptConstrOptVal_of_cover_feasible X hU_ne hU_comp hY₀ g hYx hg_cont
    hg_conc (fun x hx hf ↦ exists_recourseStable_cover_of_fixedRecourse_rank_le X sys hfr hU_ne
      hU_conv hY₀ Yset hYx hx hf (hω x hx hf)) hk

/-- `\label{rem:bound_k_constraint_rank}` (fixed recourse rank bound `ω`, optimality). -/
theorem isTwoStageConstrOptimal_iff_isKAdaptConstrOptimal_of_fixedRecourse_rank
    (hfr : sys.IsFixedRecourse) {U : Set (EuclidVec n_ξ)} (hU_ne : U.Nonempty)
    (hU_comp : IsCompact U) (hU_conv : Convex ℝ U) {Y₀ : Set (Fin n_y → ℤ)}
    (hY₀ : Bornology.IsBounded (intToEuclid '' Y₀)) {Yset : EuclidVec n_x → Set (Fin n_y → ℤ)}
    (g : EuclidVec n_x → (Fin n_y → ℤ) → EuclidVec n_ξ → ℝ) (hYx : ∀ x ∈ X, Yset x ⊆ Y₀)
    (hg_cont : ∀ x ∈ X, ∀ y ∈ Yset x, ContinuousOn (g x y) U)
    (hg_conc : ∀ x ∈ X, ∀ y ∈ Yset x, ConcaveOn ℝ U (g x y)) {ω : ℕ}
    (hω : ∀ x ∈ X, IsConstrFeasible sys U Yset x → (fixedRecourseMatrix sys x).rank ≤ ω) {k : ℕ}
    (hk : min (3 * (maxHyperplaneCount sys X U Yset) ^ ω * (n_ξ + 1)) Y₀.ncard ≤ k)
    (x : EuclidVec n_x) :
    IsTwoStageConstrOptimal X U Yset (constrObj g sys) x ↔
      IsKAdaptConstrOptimal X U Yset (constrObj g sys) k x :=
  isTwoStageConstrOptimal_iff_isKAdaptConstrOptimal_of_cover_feasible X hU_ne hU_comp hY₀ g hYx
    hg_cont hg_conc (fun x hx hf ↦ exists_recourseStable_cover_of_fixedRecourse_rank_le X sys hfr
      hU_ne hU_conv hY₀ Yset hYx hx hf (hω x hx hf)) hk x

/-- `\label{rem:bound_k_constraint_rank}` (rank `ω`, `ξ`-indep. objective, optimal value). -/
theorem twoStageConstrOptVal_eq_kAdaptConstrOptVal_of_fixedRecourse_rank_obj_indep
    (hfr : sys.IsFixedRecourse) {U : Set (EuclidVec n_ξ)} (hU_ne : U.Nonempty)
    (hU_conv : Convex ℝ U) {Y₀ : Set (Fin n_y → ℤ)}
    (hY₀ : Bornology.IsBounded (intToEuclid '' Y₀)) {Yset : EuclidVec n_x → Set (Fin n_y → ℤ)}
    (gBar : EuclidVec n_x → (Fin n_y → ℤ) → ℝ) (hYx : ∀ x ∈ X, Yset x ⊆ Y₀) {ω : ℕ}
    (hω : ∀ x ∈ X, IsConstrFeasible sys U Yset x → (fixedRecourseMatrix sys x).rank ≤ ω) {k : ℕ}
    (hk : min (3 * (maxHyperplaneCount sys X U Yset) ^ ω) Y₀.ncard ≤ k) :
    twoStageConstrOptVal X U Yset (constrObj (fun x y _ ↦ gBar x y) sys) =
      kAdaptConstrOptVal X U Yset (constrObj (fun x y _ ↦ gBar x y) sys) k :=
  twoStageConstrOptVal_eq_kAdaptConstrOptVal_of_obj_indep_feasible X hU_ne hY₀ gBar hYx
    (fun x hx hf ↦ exists_recourseStable_cover_of_fixedRecourse_rank_le X sys hfr hU_ne hU_conv
      hY₀ Yset hYx hx hf (hω x hx hf)) hk

/-- `\label{rem:bound_k_constraint_rank}` (rank `ω`, `ξ`-indep. objective, optimality). -/
theorem isTwoStageConstrOptimal_iff_isKAdaptConstrOptimal_of_fixedRecourse_rank_obj_indep
    (hfr : sys.IsFixedRecourse) {U : Set (EuclidVec n_ξ)} (hU_ne : U.Nonempty)
    (hU_conv : Convex ℝ U) {Y₀ : Set (Fin n_y → ℤ)}
    (hY₀ : Bornology.IsBounded (intToEuclid '' Y₀)) {Yset : EuclidVec n_x → Set (Fin n_y → ℤ)}
    (gBar : EuclidVec n_x → (Fin n_y → ℤ) → ℝ) (hYx : ∀ x ∈ X, Yset x ⊆ Y₀) {ω : ℕ}
    (hω : ∀ x ∈ X, IsConstrFeasible sys U Yset x → (fixedRecourseMatrix sys x).rank ≤ ω) {k : ℕ}
    (hk : min (3 * (maxHyperplaneCount sys X U Yset) ^ ω) Y₀.ncard ≤ k) (x : EuclidVec n_x) :
    IsTwoStageConstrOptimal X U Yset (constrObj (fun x y _ ↦ gBar x y) sys) x ↔
      IsKAdaptConstrOptimal X U Yset (constrObj (fun x y _ ↦ gBar x y) sys) k x :=
  isTwoStageConstrOptimal_iff_isKAdaptConstrOptimal_of_obj_indep_feasible X hU_ne hY₀ gBar hYx
    (fun x hx hf ↦ exists_recourseStable_cover_of_fixedRecourse_rank_le X sys hfr hU_ne hU_conv
      hY₀ Yset hYx hx hf (hω x hx hf)) hk x

/-- Specialization at `ω = maxFixedRecourseRank sys X` (optimal value). -/
theorem twoStageConstrOptVal_eq_kAdaptConstrOptVal_of_maxFixedRecourseRank
    (hfr : sys.IsFixedRecourse) {U : Set (EuclidVec n_ξ)} (hU_ne : U.Nonempty)
    (hU_comp : IsCompact U) (hU_conv : Convex ℝ U) {Y₀ : Set (Fin n_y → ℤ)}
    (hY₀ : Bornology.IsBounded (intToEuclid '' Y₀)) {Yset : EuclidVec n_x → Set (Fin n_y → ℤ)}
    (g : EuclidVec n_x → (Fin n_y → ℤ) → EuclidVec n_ξ → ℝ) (hYx : ∀ x ∈ X, Yset x ⊆ Y₀)
    (hg_cont : ∀ x ∈ X, ∀ y ∈ Yset x, ContinuousOn (g x y) U)
    (hg_conc : ∀ x ∈ X, ∀ y ∈ Yset x, ConcaveOn ℝ U (g x y)) {k : ℕ}
    (hk : min (3 * (maxHyperplaneCount sys X U Yset) ^ (maxFixedRecourseRank sys X) * (n_ξ + 1))
      Y₀.ncard ≤ k) :
    twoStageConstrOptVal X U Yset (constrObj g sys) =
      kAdaptConstrOptVal X U Yset (constrObj g sys) k :=
  twoStageConstrOptVal_eq_kAdaptConstrOptVal_of_fixedRecourse_rank X sys hfr hU_ne hU_comp
    hU_conv hY₀ g hYx hg_cont hg_conc
    (fun _ hx' _ ↦ rank_fixedRecourseMatrix_le_maxFixedRecourseRank sys hx') hk

/-- Specialization at `ω = maxFixedRecourseRank sys X` (optimality). -/
theorem isTwoStageConstrOptimal_iff_isKAdaptConstrOptimal_of_maxFixedRecourseRank
    (hfr : sys.IsFixedRecourse) {U : Set (EuclidVec n_ξ)} (hU_ne : U.Nonempty)
    (hU_comp : IsCompact U) (hU_conv : Convex ℝ U) {Y₀ : Set (Fin n_y → ℤ)}
    (hY₀ : Bornology.IsBounded (intToEuclid '' Y₀)) {Yset : EuclidVec n_x → Set (Fin n_y → ℤ)}
    (g : EuclidVec n_x → (Fin n_y → ℤ) → EuclidVec n_ξ → ℝ) (hYx : ∀ x ∈ X, Yset x ⊆ Y₀)
    (hg_cont : ∀ x ∈ X, ∀ y ∈ Yset x, ContinuousOn (g x y) U)
    (hg_conc : ∀ x ∈ X, ∀ y ∈ Yset x, ConcaveOn ℝ U (g x y)) {k : ℕ}
    (hk : min (3 * (maxHyperplaneCount sys X U Yset) ^ (maxFixedRecourseRank sys X) * (n_ξ + 1))
      Y₀.ncard ≤ k) (x : EuclidVec n_x) :
    IsTwoStageConstrOptimal X U Yset (constrObj g sys) x ↔
      IsKAdaptConstrOptimal X U Yset (constrObj g sys) k x :=
  isTwoStageConstrOptimal_iff_isKAdaptConstrOptimal_of_fixedRecourse_rank X sys hfr hU_ne hU_comp
    hU_conv hY₀ g hYx hg_cont hg_conc
    (fun _ hx' _ ↦ rank_fixedRecourseMatrix_le_maxFixedRecourseRank sys hx') hk x

/-- Specialization at `ω = maxFixedRecourseRank sys X` (`ξ`-indep. objective, optimal value). -/
theorem twoStageConstrOptVal_eq_kAdaptConstrOptVal_of_maxFixedRecourseRank_obj_indep
    (hfr : sys.IsFixedRecourse) {U : Set (EuclidVec n_ξ)} (hU_ne : U.Nonempty)
    (hU_conv : Convex ℝ U) {Y₀ : Set (Fin n_y → ℤ)}
    (hY₀ : Bornology.IsBounded (intToEuclid '' Y₀)) {Yset : EuclidVec n_x → Set (Fin n_y → ℤ)}
    (gBar : EuclidVec n_x → (Fin n_y → ℤ) → ℝ) (hYx : ∀ x ∈ X, Yset x ⊆ Y₀) {k : ℕ}
    (hk : min (3 * (maxHyperplaneCount sys X U Yset) ^ (maxFixedRecourseRank sys X))
      Y₀.ncard ≤ k) :
    twoStageConstrOptVal X U Yset (constrObj (fun x y _ ↦ gBar x y) sys) =
      kAdaptConstrOptVal X U Yset (constrObj (fun x y _ ↦ gBar x y) sys) k :=
  twoStageConstrOptVal_eq_kAdaptConstrOptVal_of_fixedRecourse_rank_obj_indep X sys hfr
    hU_ne hU_conv hY₀ gBar hYx
    (fun _ hx' _ ↦ rank_fixedRecourseMatrix_le_maxFixedRecourseRank sys hx') hk

/-- Specialization at `ω = maxFixedRecourseRank sys X` (`ξ`-indep. objective, optimality). -/
theorem isTwoStageConstrOptimal_iff_isKAdaptConstrOptimal_of_maxFixedRecourseRank_obj_indep
    (hfr : sys.IsFixedRecourse) {U : Set (EuclidVec n_ξ)} (hU_ne : U.Nonempty)
    (hU_conv : Convex ℝ U) {Y₀ : Set (Fin n_y → ℤ)}
    (hY₀ : Bornology.IsBounded (intToEuclid '' Y₀)) {Yset : EuclidVec n_x → Set (Fin n_y → ℤ)}
    (gBar : EuclidVec n_x → (Fin n_y → ℤ) → ℝ) (hYx : ∀ x ∈ X, Yset x ⊆ Y₀) {k : ℕ}
    (hk : min (3 * (maxHyperplaneCount sys X U Yset) ^ (maxFixedRecourseRank sys X))
      Y₀.ncard ≤ k) (x : EuclidVec n_x) :
    IsTwoStageConstrOptimal X U Yset (constrObj (fun x y _ ↦ gBar x y) sys) x ↔
      IsKAdaptConstrOptimal X U Yset (constrObj (fun x y _ ↦ gBar x y) sys) k x :=
  isTwoStageConstrOptimal_iff_isKAdaptConstrOptimal_of_fixedRecourse_rank_obj_indep X sys hfr
    hU_ne hU_conv hY₀ gBar hYx
    (fun _ hx' _ ↦ rank_fixedRecourseMatrix_le_maxFixedRecourseRank sys hx') hk x

end PolicyBounds

/-! ### 4. Motivating 2D Example (`ex:plot_recourse-stable_regions`, Figure 2) -/

section MotivatingExample

/-- Affine constraint system of `\label{ex:plot_recourse-stable_regions}` (`main.tex:524`):
`-y₁ + ξ₂ y₂ ≤ ξ₁` and `y₁ + 3 y₂ ≥ ξ₂` with no first-stage variables. -/
noncomputable def exPlotSys : AffineConstrSystem 0 2 2 2 := {
  A0 := 0, Ai := 0, h0 := 0,
  B0 := Matrix.of fun l j ↦ if l = 0 then (if j = 0 then 1 else 0) else (if j = 0 then 1 else 3),
  Bi := fun i ↦ if i = 0 then 0 else Matrix.of fun l j ↦ if l = 0 ∧ j = 1 then -1 else 0,
  Hi := Matrix.of fun l i ↦ if l = 0 then (if i = 0 then -1 else 0) else (if i = 0 then 0 else 1) }

lemma exPlotSys_def : exPlotSys = {
  A0 := 0, Ai := 0, h0 := 0,
  B0 := Matrix.of fun l j ↦ if l = 0 then (if j = 0 then 1 else 0) else (if j = 0 then 1 else 3),
  Bi := fun i ↦ if i = 0 then 0 else Matrix.of fun l j ↦ if l = 0 ∧ j = 1 then -1 else 0,
  Hi := Matrix.of fun l i ↦ if l = 0 then (if i = 0 then -1 else 0) else (if i = 0 then 0 else 1)
  } := by simp only [exPlotSys]

/-- Uncertainty box `U = [3/2, 7/2] × [1/2, 2]` of `\label{ex:plot_recourse-stable_regions}`. -/
def exPlotU : Set (EuclidVec 2) :=
  {ξ : EuclidVec 2 | ξ 0 ∈ Set.Icc (3 / 2 : ℝ) (7 / 2) ∧ ξ 1 ∈ Set.Icc (1 / 2 : ℝ) 2}

lemma exPlotU_def : exPlotU = {ξ : EuclidVec 2 | ξ 0 ∈ Set.Icc (3 / 2 : ℝ) (7 / 2) ∧
    ξ 1 ∈ Set.Icc (1 / 2 : ℝ) 2} := by simp only [exPlotU]

@[simp] lemma mem_exPlotU_iff {ξ : EuclidVec 2} : ξ ∈ exPlotU ↔
    ξ 0 ∈ Set.Icc (3 / 2 : ℝ) (7 / 2) ∧ ξ 1 ∈ Set.Icc (1 / 2 : ℝ) 2 := exPlotU_def ▸ Iff.rfl

/-- Second-stage binary domain `Y = {0, 1}²` of `\label{ex:plot_recourse-stable_regions}`. -/
def exPlotY : Set (Fin 2 → ℤ) := {y : Fin 2 → ℤ | ∀ i : Fin 2, y i = 0 ∨ y i = 1}

lemma exPlotY_def : exPlotY = {y : Fin 2 → ℤ | ∀ i : Fin 2, y i = 0 ∨ y i = 1} := by
  simp only [exPlotY]

@[simp] lemma mem_exPlotY_iff {y : Fin 2 → ℤ} :
    y ∈ exPlotY ↔ ∀ i : Fin 2, y i = 0 ∨ y i = 1 := exPlotY_def ▸ Iff.rfl

/-- Exact feasibility equivalence for `exPlotSys`: `-y₁ + ξ₂ y₂ ≤ ξ₁` and `y₁ + 3 y₂ ≥ ξ₂`. -/
theorem exPlotSys_isFeasible_iff (x : EuclidVec 0) (y : Fin 2 → ℤ) (ξ : EuclidVec 2) :
    exPlotSys.IsFeasible x y ξ ↔
      -(y 0 : ℝ) + ξ 1 * (y 1 : ℝ) ≤ ξ 0 ∧ ξ 1 ≤ (y 0 : ℝ) + 3 * (y 1 : ℝ) := by
  rw [AffineConstrSystem.isFeasible_iff, Fin.forall_fin_two]
  simp only [exPlotSys, AffineConstrSystem.evalH_def, AffineConstrSystem.evalA_def,
    AffineConstrSystem.evalB_def, Pi.add_apply, Pi.zero_apply, zero_add, Fin.sum_univ_zero,
    Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
    Matrix.mulVec, dotProduct, Fin.isValue, Fin.reduceEq, ↓reduceIte, zero_mul, mul_zero,
    add_zero, and_true, and_false, intToEuclid_apply, Matrix.zero_apply]
  constructor <;> rintro ⟨h0, h1⟩ <;> exact ⟨by linarith, by linarith⟩

/-- Nonemptiness of `exPlotU`. -/
theorem exPlotU_nonempty : exPlotU.Nonempty :=
  ⟨WithLp.toLp 2 ![2, 1], mem_exPlotU_iff.mpr ⟨by norm_num, by norm_num⟩⟩

/-- Convexity of `exPlotU`. -/
theorem exPlotU_convex : Convex ℝ exPlotU := fun _ h₁ _ h₂ _ _ ha hb hab ↦
  ⟨convex_Icc _ _ (mem_exPlotU_iff.mp h₁).1 (mem_exPlotU_iff.mp h₂).1 ha hb hab,
   convex_Icc _ _ (mem_exPlotU_iff.mp h₁).2 (mem_exPlotU_iff.mp h₂).2 ha hb hab⟩

/-- Region `D₁` from Figure 2: `(3/2, 7/2) × (1/2, 2)` intersected with `ξ₁ < ξ₂`. -/
def exPlotD1 : Set (EuclidVec 2) :=
  {ξ : EuclidVec 2 | ξ 0 ∈ Set.Ioo (3 / 2 : ℝ) (7 / 2) ∧ ξ 1 ∈ Set.Ioo (1 / 2 : ℝ) 2 ∧ ξ 0 < ξ 1}

lemma exPlotD1_def : exPlotD1 = {ξ : EuclidVec 2 | ξ 0 ∈ Set.Ioo (3 / 2 : ℝ) (7 / 2) ∧
    ξ 1 ∈ Set.Ioo (1 / 2 : ℝ) 2 ∧ ξ 0 < ξ 1} := by simp only [exPlotD1]

@[simp] lemma mem_exPlotD1_iff {ξ : EuclidVec 2} :
    ξ ∈ exPlotD1 ↔ ξ 0 ∈ Set.Ioo (3 / 2 : ℝ) (7 / 2) ∧
      ξ 1 ∈ Set.Ioo (1 / 2 : ℝ) 2 ∧ ξ 0 < ξ 1 := exPlotD1_def ▸ Iff.rfl

/-- Region `D₂` from Figure 2: `(3/2, 7/2) × (1/2, 2)` with `ξ₂ < ξ₁` and `1 < ξ₂`. -/
def exPlotD2 : Set (EuclidVec 2) := {ξ : EuclidVec 2 |
  ξ 0 ∈ Set.Ioo (3 / 2 : ℝ) (7 / 2) ∧ ξ 1 ∈ Set.Ioo (1 / 2 : ℝ) 2 ∧ ξ 1 < ξ 0 ∧ 1 < ξ 1}

lemma exPlotD2_def : exPlotD2 = {ξ : EuclidVec 2 | ξ 0 ∈ Set.Ioo (3 / 2 : ℝ) (7 / 2) ∧
    ξ 1 ∈ Set.Ioo (1 / 2 : ℝ) 2 ∧ ξ 1 < ξ 0 ∧ 1 < ξ 1} := by simp only [exPlotD2]

@[simp] lemma mem_exPlotD2_iff {ξ : EuclidVec 2} :
    ξ ∈ exPlotD2 ↔ ξ 0 ∈ Set.Ioo (3 / 2 : ℝ) (7 / 2) ∧
      ξ 1 ∈ Set.Ioo (1 / 2 : ℝ) 2 ∧ ξ 1 < ξ 0 ∧ 1 < ξ 1 := exPlotD2_def ▸ Iff.rfl

/-- Region `D₃` from Figure 2: `(3/2, 7/2) × (1/2, 2)` intersected with `ξ₂ < 1`. -/
def exPlotD3 : Set (EuclidVec 2) :=
  {ξ : EuclidVec 2 | ξ 0 ∈ Set.Ioo (3 / 2 : ℝ) (7 / 2) ∧ ξ 1 ∈ Set.Ioo (1 / 2 : ℝ) 2 ∧ ξ 1 < 1}

lemma exPlotD3_def : exPlotD3 = {ξ : EuclidVec 2 | ξ 0 ∈ Set.Ioo (3 / 2 : ℝ) (7 / 2) ∧
    ξ 1 ∈ Set.Ioo (1 / 2 : ℝ) 2 ∧ ξ 1 < 1} := by simp only [exPlotD3]

@[simp] lemma mem_exPlotD3_iff {ξ : EuclidVec 2} :
    ξ ∈ exPlotD3 ↔ ξ 0 ∈ Set.Ioo (3 / 2 : ℝ) (7 / 2) ∧
      ξ 1 ∈ Set.Ioo (1 / 2 : ℝ) 2 ∧ ξ 1 < 1 := exPlotD3_def ▸ Iff.rfl

private lemma combo_lt {a b u₁ v₁ u₂ v₂ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (h₁ : u₁ < v₁) (h₂ : u₂ < v₂) : a * u₁ + b * u₂ < a * v₁ + b * v₂ := by
  rcases eq_or_lt_of_le ha with rfl | ha'
  · rw [zero_add] at hab; subst hab; simpa using h₂
  · nlinarith [mul_pos ha' (sub_pos.mpr h₁), mul_nonneg hb (sub_pos.mpr h₂).le]

private lemma convex_exPlot_box {P : EuclidVec 2 → Prop}
    (hP : ∀ {a b : ℝ} {ξ₁ ξ₂ : EuclidVec 2}, 0 ≤ a → 0 ≤ b → a + b = 1 →
      P ξ₁ → P ξ₂ → P (a • ξ₁ + b • ξ₂)) :
    Convex ℝ {ξ : EuclidVec 2 |
      ξ 0 ∈ Set.Ioo (3 / 2 : ℝ) (7 / 2) ∧ ξ 1 ∈ Set.Ioo (1 / 2 : ℝ) 2 ∧ P ξ} :=
  fun _ h₁ _ h₂ _ _ ha hb hab ↦ ⟨convex_Ioo _ _ h₁.1 h₂.1 ha hb hab,
    convex_Ioo _ _ h₁.2.1 h₂.2.1 ha hb hab, hP ha hb hab h₁.2.2 h₂.2.2⟩

/-- Nonemptiness of `exPlotD1`. -/
theorem exPlotD1_nonempty : exPlotD1.Nonempty :=
  ⟨WithLp.toLp 2 ![7 / 4, 15 / 8], mem_exPlotD1_iff.mpr ⟨by norm_num, by norm_num, by norm_num⟩⟩

/-- Nonemptiness of `exPlotD2`. -/
theorem exPlotD2_nonempty : exPlotD2.Nonempty :=
  ⟨WithLp.toLp 2 ![5 / 2, 3 / 2], mem_exPlotD2_iff.mpr (by simp; norm_num)⟩

/-- Nonemptiness of `exPlotD3`. -/
theorem exPlotD3_nonempty : exPlotD3.Nonempty :=
  ⟨WithLp.toLp 2 ![5 / 2, 3 / 4], mem_exPlotD3_iff.mpr ⟨by norm_num, by norm_num, by norm_num⟩⟩

private lemma exPlotY_cases {y : Fin 2 → ℤ} (hy : y ∈ exPlotY) :
    y = ![0, 0] ∨ y = ![1, 0] ∨ y = ![0, 1] ∨ y = ![1, 1] := by
  rw [mem_exPlotY_iff] at hy
  rcases hy 0 with h0 | h0 <;> rcases hy 1 with h1 | h1 <;>
    simp [funext_iff, Fin.forall_fin_two, h0, h1]

private lemma mem_exPlotY_pair {a b : ℤ} (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) :
    ![a, b] ∈ exPlotY := mem_exPlotY_iff.mpr fun i ↦ by fin_cases i <;> assumption

private lemma exPlotSys_feas_pair (a b : ℤ) (ξ : EuclidVec 2) :
    exPlotSys.IsFeasible 0 ![a, b] ξ ↔
      -(a : ℝ) + ξ 1 * (b : ℝ) ≤ ξ 0 ∧ ξ 1 ≤ (a : ℝ) + 3 * (b : ℝ) := by
  rw [exPlotSys_isFeasible_iff]; simp

private lemma exPlot_feas_D1 {y : Fin 2 → ℤ} (hy : y ∈ exPlotY) {ξ : EuclidVec 2}
    (hξ : ξ ∈ exPlotD1) : exPlotSys.IsFeasible 0 y ξ ↔ y = ![1, 1] := by
  rcases mem_exPlotD1_iff.mp hξ with ⟨⟨h0a, _⟩, ⟨h1a, h1b⟩, hlt⟩
  rcases exPlotY_cases hy with rfl | rfl | rfl | rfl <;> rw [exPlotSys_feas_pair] <;>
    simp only [Int.cast_zero, Int.cast_one, neg_zero, mul_zero, mul_one, zero_add, add_zero] <;>
    (first | exact ⟨fun _ ↦ by decide, fun _ ↦ ⟨by linarith, by linarith⟩⟩
           | exact ⟨fun ⟨_, _⟩ ↦ by linarith, fun h ↦ absurd h (by decide)⟩)

private lemma exPlot_feas_D2 {y : Fin 2 → ℤ} (hy : y ∈ exPlotY) {ξ : EuclidVec 2}
    (hξ : ξ ∈ exPlotD2) : exPlotSys.IsFeasible 0 y ξ ↔ y = ![0, 1] ∨ y = ![1, 1] := by
  rcases mem_exPlotD2_iff.mp hξ with ⟨⟨h0a, _⟩, ⟨h1a, h1b⟩, hlt, hgt⟩
  rcases exPlotY_cases hy with rfl | rfl | rfl | rfl <;> rw [exPlotSys_feas_pair] <;>
    simp only [Int.cast_zero, Int.cast_one, neg_zero, mul_zero, mul_one, zero_add, add_zero] <;>
    (first | exact ⟨fun _ ↦ by decide, fun _ ↦ ⟨by linarith, by linarith⟩⟩
           | exact ⟨fun ⟨_, _⟩ ↦ by linarith, fun h ↦ absurd h (by decide)⟩)

private lemma exPlot_feas_D3 {y : Fin 2 → ℤ} (hy : y ∈ exPlotY) {ξ : EuclidVec 2}
    (hξ : ξ ∈ exPlotD3) : exPlotSys.IsFeasible 0 y ξ ↔ y = ![1, 0] ∨ y = ![0, 1] ∨ y = ![1, 1] := by
  rcases mem_exPlotD3_iff.mp hξ with ⟨⟨h0a, _⟩, ⟨h1a, h1b⟩, hlt⟩
  rcases exPlotY_cases hy with rfl | rfl | rfl | rfl <;> rw [exPlotSys_feas_pair] <;>
    simp only [Int.cast_zero, Int.cast_one, neg_zero, mul_zero, mul_one, zero_add, add_zero] <;>
    (first | exact ⟨fun _ ↦ by decide, fun _ ↦ ⟨by linarith, by linarith⟩⟩
           | exact ⟨fun ⟨_, _⟩ ↦ by linarith, fun h ↦ absurd h (by decide)⟩)

private lemma exPlot_box_isRecourseStable {D : Set (EuclidVec 2)} {Q : EuclidVec 2 → Prop}
    (hD : D = {ξ : EuclidVec 2 |
      ξ 0 ∈ Set.Ioo (3 / 2 : ℝ) (7 / 2) ∧ ξ 1 ∈ Set.Ioo (1 / 2 : ℝ) 2 ∧ Q ξ})
    (hQ : ∀ {a b : ℝ} {ξ₁ ξ₂ : EuclidVec 2}, 0 ≤ a → 0 ≤ b → a + b = 1 →
      Q ξ₁ → Q ξ₂ → Q (a • ξ₁ + b • ξ₂))
    (hne : D.Nonempty) {P : (Fin 2 → ℤ) → Prop}
    (hiff : ∀ y ∈ exPlotY, ∀ ξ ∈ D, exPlotSys.IsFeasible 0 y ξ ↔ P y) :
    IsRecourseStable exPlotSys exPlotU (fun _ ↦ exPlotY) 0 D := by
  rw [isRecourseStable_iff]; refine ⟨fun _ h ↦ ?_, hD ▸ convex_exPlot_box hQ, ?_⟩
  · rw [hD] at h; exact mem_exPlotU_iff.mpr ⟨⟨h.1.1.le, h.1.2.le⟩, ⟨h.2.1.1.le, h.2.1.2.le⟩⟩
  · ext y; constructor
    · rintro ⟨hy, ξ₁, hξ₁, h⟩
      exact ⟨hy, fun ξ₂ hξ₂ ↦ (hiff y hy ξ₂ hξ₂).mpr ((hiff y hy ξ₁ hξ₁).mp h)⟩
    · rintro ⟨hy, hall⟩; obtain ⟨ξ₁, hξ₁⟩ := hne; exact ⟨hy, ξ₁, hξ₁, hall ξ₁ hξ₁⟩

private lemma exPlot_feasibleSecondStageOn_of_iff {D : Set (EuclidVec 2)} (hne : D.Nonempty)
    (S : Set (Fin 2 → ℤ)) (hS : S ⊆ exPlotY)
    (hiff : ∀ y ∈ exPlotY, ∀ ξ ∈ D, exPlotSys.IsFeasible 0 y ξ ↔ y ∈ S) :
    feasibleSecondStageOn exPlotSys (fun _ ↦ exPlotY) 0 D = S := by
  ext y; rw [mem_feasibleSecondStageOn_iff]
  refine ⟨fun ⟨hy, hall⟩ ↦ ?_, fun hyS ↦ ⟨hS hyS, fun ξ hξ ↦ (hiff y (hS hyS) ξ hξ).mpr hyS⟩⟩
  obtain ⟨ξ, hξ⟩ := hne; exact (hiff y hy ξ hξ).mp (hall ξ hξ)

/-- Recourse stability of `exPlotD1`. -/
theorem exPlotD1_isRecourseStable :
    IsRecourseStable exPlotSys exPlotU (fun _ ↦ exPlotY) 0 exPlotD1 :=
  exPlot_box_isRecourseStable exPlotD1_def (fun ha hb hab h₁ h₂ ↦ by
    simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using combo_lt ha hb hab h₁ h₂)
    exPlotD1_nonempty fun _ hy _ hξ ↦ exPlot_feas_D1 hy hξ

/-- Recourse stability of `exPlotD2`. -/
theorem exPlotD2_isRecourseStable :
    IsRecourseStable exPlotSys exPlotU (fun _ ↦ exPlotY) 0 exPlotD2 :=
  exPlot_box_isRecourseStable exPlotD2_def (fun ha hb hab h₁ h₂ ↦ by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact ⟨combo_lt ha hb hab h₁.1 h₂.1, by linarith [combo_lt ha hb hab h₁.2 h₂.2]⟩)
    exPlotD2_nonempty fun _ hy _ hξ ↦ exPlot_feas_D2 hy hξ

/-- Recourse stability of `exPlotD3`. -/
theorem exPlotD3_isRecourseStable :
    IsRecourseStable exPlotSys exPlotU (fun _ ↦ exPlotY) 0 exPlotD3 :=
  exPlot_box_isRecourseStable exPlotD3_def (fun ha hb hab h₁ h₂ ↦ by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linarith [combo_lt ha hb hab h₁ h₂]) exPlotD3_nonempty fun _ hy _ hξ ↦ exPlot_feas_D3 hy hξ

private lemma mem_closure_exPlot_box {P : EuclidVec 2 → Prop} (p ξ : EuclidVec 2)
    (hp : p 0 ∈ Set.Ioo (3 / 2 : ℝ) (7 / 2) ∧ p 1 ∈ Set.Ioo (1 / 2 : ℝ) 2)
    (hξ : ξ 0 ∈ Set.Icc (3 / 2 : ℝ) (7 / 2) ∧ ξ 1 ∈ Set.Icc (1 / 2 : ℝ) 2)
    (hP : ∀ t : ℝ, 0 < t → t ≤ 1 → P ((1 - t) • ξ + t • p)) :
    ξ ∈ closure {η : EuclidVec 2 |
      η 0 ∈ Set.Ioo (3 / 2 : ℝ) (7 / 2) ∧ η 1 ∈ Set.Ioo (1 / 2 : ℝ) 2 ∧ P η} := by
  rw [Metric.mem_closure_iff]; intro ε hε
  let t : ℝ := min 1 (ε / (2 * (‖p - ξ‖ + 1)))
  have ht0 : 0 < t := lt_min zero_lt_one (by positivity)
  have ht1 : t ≤ 1 := min_le_left _ _
  have hIoo : ∀ {a b x y : ℝ}, a < x → x < b → a ≤ y → y ≤ b →
      (1 - t) * y + t * x ∈ Set.Ioo a b := fun hax hxb hay hyb ↦ ⟨by nlinarith, by nlinarith⟩
  refine ⟨(1 - t) • ξ + t • p,
    ⟨by simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using
        hIoo hp.1.1 hp.1.2 hξ.1.1 hξ.1.2,
     by simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using
        hIoo hp.2.1 hp.2.2 hξ.2.1 hξ.2.2, hP t ht0 ht1⟩, ?_⟩
  rw [dist_eq_norm, show ξ - ((1 - t) • ξ + t • p) = t • (ξ - p) by
    rw [sub_add_eq_sub_sub, sub_smul, one_smul, smul_sub]; abel,
    norm_smul, Real.norm_of_nonneg ht0.le, norm_sub_rev]
  have hbd : t * (2 * (‖p - ξ‖ + 1)) ≤ ε :=
    (le_div_iff₀ (by positivity : 0 < 2 * (‖p - ξ‖ + 1))).mp (min_le_right _ _)
  nlinarith [norm_nonneg (p - ξ)]

/-- The closures of `exPlotD1`, `exPlotD2`, and `exPlotD3` cover `exPlotU`. -/
theorem exPlotU_subset_closure_union :
    exPlotU ⊆ closure exPlotD1 ∪ closure exPlotD2 ∪ closure exPlotD3 := by
  intro ξ hξ; rw [mem_exPlotU_iff] at hξ
  rcases le_or_gt (ξ 1) 1 with h1 | h1
  · right; rw [exPlotD3_def]
    refine mem_closure_exPlot_box (WithLp.toLp 2 ![5 / 2, 3 / 4]) ξ (by norm_num) hξ
      fun t ht0 ht1 ↦ by simp; nlinarith [h1]
  · rcases le_or_gt (ξ 0) (ξ 1) with h01 | h10
    · left; left; rw [exPlotD1_def]
      refine mem_closure_exPlot_box (WithLp.toLp 2 ![7 / 4, 15 / 8]) ξ (by norm_num) hξ
        fun t ht0 ht1 ↦ by simp; nlinarith [h01]
    · left; right; rw [exPlotD2_def]
      refine mem_closure_exPlot_box (WithLp.toLp 2 ![5 / 2, 3 / 2]) ξ (by norm_num) hξ
        fun t ht0 ht1 ↦ ⟨by simp; nlinarith [h10], by simp; nlinarith [h1]⟩

/-- Exact feasible second-stage set on `D₁`: `{(1, 1)}`. -/
theorem exPlot_feasibleSecondStageOn_D1 :
    feasibleSecondStageOn exPlotSys (fun _ ↦ exPlotY) 0 exPlotD1 = {![1, 1]} :=
  exPlot_feasibleSecondStageOn_of_iff exPlotD1_nonempty {![1, 1]}
    (fun _ h ↦ h ▸ mem_exPlotY_pair (Or.inr rfl) (Or.inr rfl))
    fun _ hy _ hξ ↦ by simpa using exPlot_feas_D1 hy hξ

/-- Exact feasible second-stage set on `D₂`: `{(0, 1), (1, 1)}`. -/
theorem exPlot_feasibleSecondStageOn_D2 :
    feasibleSecondStageOn exPlotSys (fun _ ↦ exPlotY) 0 exPlotD2 = {![0, 1], ![1, 1]} :=
  exPlot_feasibleSecondStageOn_of_iff exPlotD2_nonempty {![0, 1], ![1, 1]}
    (by rintro y (rfl | rfl) <;> exact mem_exPlotY_pair (by omega) (by omega))
    fun _ hy _ hξ ↦ by simpa using exPlot_feas_D2 hy hξ

/-- Exact feasible second-stage set on `D₃`: `{(1, 0), (0, 1), (1, 1)}`. -/
theorem exPlot_feasibleSecondStageOn_D3 :
    feasibleSecondStageOn exPlotSys (fun _ ↦ exPlotY) 0 exPlotD3 =
      {![1, 0], ![0, 1], ![1, 1]} :=
  exPlot_feasibleSecondStageOn_of_iff exPlotD3_nonempty {![1, 0], ![0, 1], ![1, 1]}
    (by rintro y (rfl | rfl | rfl) <;> exact mem_exPlotY_pair (by omega) (by omega))
    fun _ hy _ hξ ↦ by simpa using exPlot_feas_D3 hy hξ

private lemma exPlotSys_hyp_iff (y : Fin 2 → ℤ) (l : Fin 2) (ξ : EuclidVec 2) :
    (⟪exPlotSys.normalVec 0 y l, ξ⟫ = exPlotSys.rhsScalar 0 y l) ↔
      if l = 0 then ξ 0 - (y 1 : ℝ) * ξ 1 = -(y 0 : ℝ)
      else -ξ 1 = -((y 0 : ℝ) + 3 * (y 1 : ℝ)) := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [exPlotSys, AffineConstrSystem.normalVec_apply, AffineConstrSystem.rhsScalar_def,
    Matrix.zero_apply, Pi.zero_apply, zero_sub, RCLike.inner_apply, conj_trivial, Matrix.mulVec,
    dotProduct, Matrix.of_apply, intToEuclid_apply, Fin.sum_univ_zero, Fin.sum_univ_two]
  rcases (by omega : l = 0 ∨ l = 1) with rfl | rfl <;>
  · simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, zero_mul, Matrix.zero_apply, Matrix.of_apply,
      and_true, and_false]; constructor <;> intro h <;> linarith

/-- Exactly two hyperplanes (`ξ₁ = ξ₂` and `ξ₂ = 1`) from `exPlotSys` intersect `exPlotU`, so
`|\mathcal{H}(0)| = 2`. -/
theorem exPlot_hyperplaneSet_ncard :
    (hyperplaneSet exPlotSys exPlotU (fun _ ↦ exPlotY) 0).ncard = 2 := by
  let P₁ : Set (EuclidVec 2) := {ξ : EuclidVec 2 | ξ 0 - ξ 1 = 0}
  let P₂ : Set (EuclidVec 2) := {ξ : EuclidVec 2 | -ξ 1 = -1}
  have heq : hyperplaneSet exPlotSys exPlotU (fun _ ↦ exPlotY) 0 = {P₁, P₂} := by
    ext P; rw [mem_hyperplaneSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff]; constructor
    · rintro ⟨y, hy, l, rfl, ξ, hξP, hξU⟩
      rw [mem_exPlotU_iff] at hξU; simp only [Set.mem_Icc] at hξU
      change ⟪exPlotSys.normalVec 0 y l, ξ⟫ = exPlotSys.rhsScalar 0 y l at hξP
      rw [exPlotSys_hyp_iff] at hξP
      rcases exPlotY_cases hy with rfl | rfl | rfl | rfl <;>
        rcases (by omega : l = 0 ∨ l = 1) with rfl | rfl <;>
        simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, Int.cast_zero, Int.cast_one, zero_mul,
          one_mul, mul_zero, mul_one, sub_zero, add_zero, zero_add, neg_zero] at hξP <;>
        try linarith [hξU.1.1, hξU.1.2, hξU.2.1, hξU.2.2]
      · right; ext η; simpa [P₂] using exPlotSys_hyp_iff ![1, 0] 1 η
      · left; ext η; simpa [P₁] using exPlotSys_hyp_iff ![0, 1] 0 η
    · rintro (rfl | rfl)
      · exact ⟨![0, 1], mem_exPlotY_pair (Or.inl rfl) (Or.inr rfl), 0,
          by ext η; simp [P₁, exPlotSys_hyp_iff], WithLp.toLp 2 ![2, 2], by simp [P₁],
          mem_exPlotU_iff.mpr ⟨by norm_num, by norm_num⟩⟩
      · exact ⟨![1, 0], mem_exPlotY_pair (Or.inr rfl) (Or.inl rfl), 1,
          by ext η; simp [P₂, exPlotSys_hyp_iff], WithLp.toLp 2 ![2, 1], by simp [P₂],
          mem_exPlotU_iff.mpr ⟨by norm_num, by norm_num⟩⟩
  rw [heq, Set.ncard_pair fun h ↦ by
    have h2 : WithLp.toLp 2 ![2, 2] ∈ P₂ := h ▸ (by simp [P₁]); simp [P₂] at h2]

end MotivatingExample

end Papers.arxiv_2409_12630
