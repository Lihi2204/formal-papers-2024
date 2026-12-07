module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduard Emelyanov, Nazife Erkursun-Ozcan,
   Svetlana Gorokhova, "Collective order boundedness of sets of operators between ordered vector
   spaces", arXiv:2410.17030 (v4), https://arxiv.org/abs/2410.17030v4. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_17030.Defs
public import Papers.arxiv_2410_17030.OrderBoundedness
public import PaperLib.Analysis.Normed.BanachLattice.LpOrder
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.LinearAlgebra.Basis.VectorSpace

import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.PSeries
import Mathlib.Data.Fintype.EquivFin

/-!
# Norm Boundedness of Collectively Order to Norm Bounded Operator Families

This module formalizes the second half of Section 2 of `arXiv:2410.17030v4`: uniform norm
boundedness of collectively order to norm bounded operator families on ordered Banach spaces with
closed generating cones, automatic continuity of order to norm bounded and order bounded operators,
the normal-cone characterization of uniform norm boundedness for collectively order bounded sets,
and the counterexamples showing closedness and generation of the domain cone are essential and that
collective order boundedness is strictly weaker than order boundedness. All results are proved
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `exists_norm_apply_le_of_isCollOrderToNormBounded`,
  `isBounded_clm_of_isCollOrderToNormBounded`: every collectively order to norm bounded set of
  linear operators from an ordered Banach space with a closed generating cone into a seminormed
  space is uniformly norm bounded.
- `exists_norm_apply_le_of_isOrderToNormBoundedOp`,
  `continuous_of_isOrderToNormBoundedOp`,
  `IsOrderToNormBoundedOp.toContinuousLinearMap`: every order to norm bounded linear operator from
  an ordered Banach space with a closed generating cone into a seminormed space is continuous.
- `continuous_of_isOrderBoundedOp`: every order bounded linear operator from an ordered Banach
  space with a closed generating cone into an ordered Banach space with a closed positive cone is
  continuous.
- `forall_isCollOrderBounded_bounded_iff_isNormalCone`: characterization of normality of the
  codomain cone via uniform norm boundedness of all collectively order bounded operator sets.
- `ZeroConeOrder`, `isClosed_nonneg_zeroConeOrder`, `not_isGeneratingCone_zeroConeOrder`,
  `isOrderBoundedOp_of_zeroConeOrder`, `isOrderToNormBoundedOp_of_zeroConeOrder`,
  `exists_discontinuous_zeroConeOrder`: the trivial zero cone on an infinite-dimensional Banach
  space (`X_+ = {0}`), showing the generating-cone assumption is essential.
- `HamelConeOrder`, `isGeneratingCone_hamelConeOrder`,
  `exists_discontinuous_pos_hamelConeOrder`, `not_isClosed_nonneg_hamelConeOrder`,
  `not_finiteDimensional_lp_infty`, `exists_discontinuous_zeroConeOrder_lpInfty`,
  `exists_discontinuous_pos_hamelConeOrder_lpInfty`: the Hamel-basis positive cone on an
  infinite-dimensional Banach space, showing closedness of the positive cone is essential, and
  concrete Banach-space instantiations on `ℓ^∞`.
- `isCollOrderBounded_of_bddAbove_op`, `lpInftyEval`, `isCollOrderBounded_eval_lpInfty`,
  `not_bddAbove_eval_lpInfty`: order-bounded subsets of operators into an ordered vector space
  are collectively order bounded, whereas `{δ^n : n ∈ ℕ}` on `ℓ^∞` is collectively order bounded
  but not order bounded.

## Source correspondence

- `Theorem 2.8` (`arXiv:2410.17030v4`, lines 322–339):
  `exists_norm_apply_le_of_isCollOrderToNormBounded`,
  `isBounded_clm_of_isCollOrderToNormBounded`.
- `Corollary 2.9` (`arXiv:2410.17030v4`, lines 341–343):
  `exists_norm_apply_le_of_isOrderToNormBoundedOp`,
  `continuous_of_isOrderToNormBoundedOp`,
  `IsOrderToNormBoundedOp.toContinuousLinearMap`.
- `Proposition 2.10` (`arXiv:2410.17030v4`, lines 357–371):
  `continuous_of_isOrderBoundedOp`.
- `Proposition 2.11` (`arXiv:2410.17030v4`, lines 376–397):
  `forall_isCollOrderBounded_bounded_iff_isNormalCone`.
- `Example 2.12` (`arXiv:2410.17030v4`, lines 402–416):
  `ZeroConeOrder`, `isClosed_nonneg_zeroConeOrder`, `not_isGeneratingCone_zeroConeOrder`,
  `isOrderBoundedOp_of_zeroConeOrder`, `isOrderToNormBoundedOp_of_zeroConeOrder`,
  `exists_discontinuous_zeroConeOrder`, `HamelConeOrder`, `isGeneratingCone_hamelConeOrder`,
  `exists_discontinuous_pos_hamelConeOrder`, `not_isClosed_nonneg_hamelConeOrder`,
  `not_finiteDimensional_lp_infty`, `exists_discontinuous_zeroConeOrder_lpInfty`,
  `exists_discontinuous_pos_hamelConeOrder_lpInfty`.
- `Example 2.13` (`arXiv:2410.17030v4`, lines 418–432):
  `isCollOrderBounded_of_bddAbove_op`, `lpInftyEval`, `isCollOrderBounded_eval_lpInfty`,
  `not_bddAbove_eval_lpInfty`.

## Formalization Notes

None.
-/

public section

open Filter Metric Set Topology
open scoped BigOperators ENNReal

universe u

namespace Papers.arxiv_2410_17030

/-! ### Private Helpers for Series in Closed Cones and Subsequence Extraction -/

section Helpers

/-- In a normed ordered space with a closed positive cone, every term of a summable sequence of
nonnegative elements is bounded above by the infinite sum. -/
private theorem term_le_tsum_of_nonneg {X : Type*} [NormedAddCommGroup X] [Preorder X]
    [IsOrderedAddMonoid X] (hclosed : IsClosed {x : X | 0 ≤ x}) {term : ℕ → X}
    (hnonneg : ∀ n : ℕ, 0 ≤ term n) (hsum : Summable term) (n : ℕ) :
    term n ≤ ∑' k : ℕ, term k := by
  have hlim : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range (N + n + 1), term k - term n)
      atTop (𝓝 ((∑' k : ℕ, term k) - term n)) :=
    (hsum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat (n + 1))).sub tendsto_const_nhds
  have hmem : ∀ N : ℕ,
      ∑ k ∈ Finset.range (N + n + 1), term k - term n ∈ {z : X | 0 ≤ z} := fun N ↦ by
    change 0 ≤ _
    have hmem_n : n ∈ Finset.range (N + n + 1) := Finset.mem_range.mpr (by omega)
    rw [← Finset.add_sum_erase _ _ hmem_n, add_sub_cancel_left]
    exact Finset.sum_nonneg fun k _ ↦ hnonneg k
  exact sub_nonneg.mp (hclosed.mem_of_tendsto hlim (Eventually.of_forall hmem))

/-- The shifted inverse-square series `∑' n, ((n + 1) ^ 2)⁻¹` is summable. -/
private theorem summable_inv_succ_sq :
    Summable (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹) := by
  have h : Summable (fun m : ℕ ↦ (1 : ℝ) / (m : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.2 (by norm_num : 1 < 2)
  convert h.comp_injective Nat.succ_injective using 1
  ext n
  simp

/-- Given a sequence `v : ℕ → X` converging to `0` and positive bounds `ε : ℕ → ℝ`, extract a
strictly monotone subsequence `φ : ℕ → ℕ` with `‖v (φ k)‖ ≤ ε k` for all `k`. -/
private theorem exists_subseq_norm_le {X : Type*} [SeminormedAddCommGroup X] {v : ℕ → X}
    (hv : Tendsto v atTop (𝓝 0)) {ε : ℕ → ℝ} (hε : ∀ k : ℕ, 0 < ε k) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k : ℕ, ‖v (φ k)‖ ≤ ε k := by
  have hex : ∀ (k m : ℕ), ∃ n : ℕ, m ≤ n ∧ ‖v n‖ ≤ ε k := fun k m ↦ by
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hv (ε k) (hε k)
    refine ⟨max m N, le_max_left m N, ?_⟩
    have hdist := hN (max m N) (le_max_right m N)
    rw [dist_zero_right] at hdist
    exact hdist.le
  let φ : ℕ → ℕ := Nat.rec
    (Classical.choose (hex 0 0))
    (fun k prev ↦ Classical.choose (hex (k + 1) (prev + 1)))
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦
    Nat.lt_of_lt_of_le (Nat.lt_succ_self (φ k)) (Classical.choose_spec (hex (k + 1) (φ k + 1))).1
  have hφ_bound : ∀ k : ℕ, ‖v (φ k)‖ ≤ ε k := fun k ↦ by
    cases k with
    | zero => exact (Classical.choose_spec (hex 0 0)).2
    | succ k => exact (Classical.choose_spec (hex (k + 1) (φ k + 1))).2
  exact ⟨φ, hφ_mono, hφ_bound⟩

end Helpers

/-! ### Uniform Norm Boundedness of Collectively Order to Norm Bounded Families -/

section NormBounded

/-- Every collectively order to norm bounded set `𝒯` of linear operators from an ordered Banach
space `X` with a closed generating positive cone into a seminormed space `Y` is uniformly norm
bounded. -/
theorem exists_norm_apply_le_of_isCollOrderToNormBounded {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [PartialOrder X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (hclosed : IsClosed {x : X | 0 ≤ x}) (hgen : IsGeneratingCone X)
    {𝒯 : Set (X →ₗ[ℝ] Y)} (h𝒯 : IsCollOrderToNormBounded 𝒯) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ T ∈ 𝒯, ∀ x : X, ‖T x‖ ≤ M * ‖x‖ := by
  obtain ⟨c, hc, hdecomp⟩ := exists_decomp_norm_le_of_isGeneratingCone hclosed hgen
  have hball : ∃ K : ℝ, 0 ≤ K ∧ ∀ T ∈ 𝒯, ∀ x : X, 0 ≤ x → ‖x‖ ≤ 1 → ‖T x‖ ≤ K := by
    by_contra! h_unb
    choose T hT x hx0 hxnorm hxT using fun n : ℕ ↦
      h_unb (((n + 1 : ℕ) : ℝ) ^ 3) (by positivity)
    let w : ℕ → ℝ := fun n ↦ (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹
    let term : ℕ → X := fun n ↦ w n • x n
    have hw_nonneg : ∀ n : ℕ, 0 ≤ w n := fun _ ↦ by positivity
    have hterm_nonneg : ∀ n : ℕ, 0 ≤ term n := fun n ↦ smul_nonneg (hw_nonneg n) (hx0 n)
    have hterm_summable : Summable term := by
      refine Summable.of_norm_bounded summable_inv_succ_sq fun n ↦ ?_
      dsimp only [term]
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw_nonneg n)]
      exact mul_le_of_le_one_right (hw_nonneg n) (hxnorm n)
    let x₀ : X := ∑' n : ℕ, term n
    have hterm_le : ∀ n : ℕ, term n ≤ x₀ :=
      term_le_tsum_of_nonneg hclosed hterm_nonneg hterm_summable
    obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp (h𝒯 0 x₀)
    obtain ⟨N, hN⟩ := exists_nat_gt M
    have hmem : T N (term N) ∈ ⋃ S ∈ 𝒯, S '' Set.Icc (0 : X) x₀ :=
      Set.mem_biUnion (hT N) ⟨term N, ⟨hterm_nonneg N, hterm_le N⟩, rfl⟩
    have hle_M : ‖T N (term N)‖ ≤ M := hM _ hmem
    have hgt_N : ((N : ℝ) + 1) < ‖T N (term N)‖ := by
      dsimp only [term, w]
      rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
      calc ((N : ℝ) + 1) = (((N + 1 : ℕ) : ℝ) ^ 2)⁻¹ * ((N + 1 : ℕ) : ℝ) ^ 3 := by
            push_cast
            field_simp [hpos.ne']
        _ < (((N + 1 : ℕ) : ℝ) ^ 2)⁻¹ * ‖T N (x N)‖ :=
            mul_lt_mul_of_pos_left (hxT N) (by positivity)
    linarith
  obtain ⟨K, hK0, hK⟩ := hball
  have hnonneg : ∀ S ∈ 𝒯, ∀ u : X, 0 ≤ u → ‖S u‖ ≤ K * ‖u‖ := fun S hS u hu ↦ by
    by_cases h0 : ‖u‖ = 0
    · rw [h0, mul_zero, norm_eq_zero.mp h0, map_zero, norm_zero]
    · have hupos : 0 < ‖u‖ := (norm_nonneg u).lt_of_ne' h0
      have hun1 : ‖‖u‖⁻¹ • u‖ ≤ 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hupos), inv_mul_cancel₀ h0]
      have hbound := hK S hS (‖u‖⁻¹ • u) (smul_nonneg (inv_nonneg.mpr hupos.le) hu) hun1
      rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hupos),
        inv_mul_le_iff₀ hupos, mul_comm] at hbound
      exact hbound
  refine ⟨K * c, mul_nonneg hK0 hc.le, fun S hS x ↦ ?_⟩
  obtain ⟨y, z, hy0, hz0, rfl, hyz⟩ := hdecomp x
  calc ‖S (y - z)‖ = ‖S y - S z‖ := by rw [map_sub]
    _ ≤ ‖S y‖ + ‖S z‖ := norm_sub_le _ _
    _ ≤ K * ‖y‖ + K * ‖z‖ := add_le_add (hnonneg S hS y hy0) (hnonneg S hS z hz0)
    _ = K * (‖y‖ + ‖z‖) := (mul_add K ‖y‖ ‖z‖).symm
    _ ≤ K * (c * ‖y - z‖) := mul_le_mul_of_nonneg_left hyz hK0
    _ = (K * c) * ‖y - z‖ := (mul_assoc K c _).symm

/-- A set `𝒯` of bounded linear operators from an ordered Banach space `X` with a closed
generating positive cone into a seminormed space `Y` is norm bounded whenever its underlying set of
linear maps is collectively order to norm bounded. -/
theorem isBounded_clm_of_isCollOrderToNormBounded {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [PartialOrder X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (hclosed : IsClosed {x : X | 0 ≤ x}) (hgen : IsGeneratingCone X)
    {𝒯 : Set (X →L[ℝ] Y)}
    (h𝒯 : IsCollOrderToNormBounded ((fun T : X →L[ℝ] Y ↦ (T : X →ₗ[ℝ] Y)) '' 𝒯)) :
    Bornology.IsBounded 𝒯 := by
  obtain ⟨M, hM0, hM⟩ := exists_norm_apply_le_of_isCollOrderToNormBounded hclosed hgen h𝒯
  refine isBounded_iff_forall_norm_le.mpr ⟨M, fun T hT ↦ ?_⟩
  exact ContinuousLinearMap.opNorm_le_bound T hM0 fun x ↦
    hM (T : X →ₗ[ℝ] Y) ⟨T, hT, rfl⟩ x

/-- Every order to norm bounded linear operator from an ordered Banach space `X` with a closed
generating positive cone into a seminormed space `Y` is norm bounded. -/
theorem exists_norm_apply_le_of_isOrderToNormBoundedOp {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [PartialOrder X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (hclosed : IsClosed {x : X | 0 ≤ x}) (hgen : IsGeneratingCone X)
    (T : X →ₗ[ℝ] Y) (hT : IsOrderToNormBoundedOp T) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : X, ‖T x‖ ≤ M * ‖x‖ := by
  obtain ⟨M, hM0, hM⟩ := exists_norm_apply_le_of_isCollOrderToNormBounded hclosed hgen
    ((isOrderToNormBoundedOp_iff_isCollOrderToNormBounded_singleton T).mp hT)
  exact ⟨M, hM0, fun x ↦ hM T (Set.mem_singleton T) x⟩

/-- Every order to norm bounded linear operator from an ordered Banach space `X` with a closed
generating positive cone into a seminormed space `Y` is continuous. -/
theorem continuous_of_isOrderToNormBoundedOp {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [PartialOrder X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (hclosed : IsClosed {x : X | 0 ≤ x}) (hgen : IsGeneratingCone X)
    (T : X →ₗ[ℝ] Y) (hT : IsOrderToNormBoundedOp T) : Continuous T := by
  obtain ⟨M, _, hM⟩ := exists_norm_apply_le_of_isOrderToNormBoundedOp hclosed hgen T hT
  exact (T.mkContinuous M hM).continuous

/-- Promote an order to norm bounded linear operator from an ordered Banach space `X` with a closed
generating positive cone into a seminormed space `Y` to a continuous linear map. -/
@[expose, nolint defsWithUnderscore]
noncomputable def IsOrderToNormBoundedOp.toContinuousLinearMap {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [PartialOrder X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (hclosed : IsClosed {x : X | 0 ≤ x}) (hgen : IsGeneratingCone X)
    {T : X →ₗ[ℝ] Y} (hT : IsOrderToNormBoundedOp T) : X →L[ℝ] Y :=
  { T with cont := continuous_of_isOrderToNormBoundedOp hclosed hgen T hT }

theorem IsOrderToNormBoundedOp.toContinuousLinearMap_def {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [PartialOrder X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (hclosed : IsClosed {x : X | 0 ≤ x}) (hgen : IsGeneratingCone X)
    {T : X →ₗ[ℝ] Y} (hT : IsOrderToNormBoundedOp T) :
    hT.toContinuousLinearMap hclosed hgen =
      { T with cont := continuous_of_isOrderToNormBoundedOp hclosed hgen T hT } := rfl

@[simp, grind =]
theorem IsOrderToNormBoundedOp.toContinuousLinearMap_apply {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [PartialOrder X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (hclosed : IsClosed {x : X | 0 ≤ x}) (hgen : IsGeneratingCone X)
    {T : X →ₗ[ℝ] Y} (hT : IsOrderToNormBoundedOp T) (x : X) :
    hT.toContinuousLinearMap hclosed hgen x = T x := rfl

end NormBounded

/-! ### Continuity of Order Bounded Operators Between Ordered Banach Spaces -/

section ContinuityOrderBounded

/-- Every order bounded linear operator from an ordered Banach space `X` with a closed generating
positive cone into an ordered Banach space `Y` with a closed positive cone is continuous. -/
theorem continuous_of_isOrderBoundedOp {X : Type u} {Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [PartialOrder X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [PartialOrder Y] [IsOrderedAddMonoid Y] [PosSMulMono ℝ Y]
    (hclosedX : IsClosed {x : X | 0 ≤ x}) (hgenX : IsGeneratingCone X)
    (hclosedY : IsClosed {y : Y | 0 ≤ y})
    (T : X →ₗ[ℝ] Y) (hT : IsOrderBoundedOp T) : Continuous T := by
  refine T.continuous_of_seq_closed_graph fun u x y hu hTu ↦ ?_
  let v : ℕ → X := fun n ↦ u n - x
  let z : Y := y - T x
  have hv : Tendsto v atTop (𝓝 0) := by
    simpa only [v, sub_self] using hu.sub (tendsto_const_nhds (x := x))
  have hTv : Tendsto (fun n ↦ T (v n)) atTop (𝓝 z) := by
    have hsub : Tendsto (fun n ↦ T (u n) - T x) atTop (𝓝 (y - T x)) := hTu.sub tendsto_const_nhds
    refine hsub.congr fun n ↦ ?_
    simp [v]
  obtain ⟨c, hc, hdecomp⟩ := exists_decomp_norm_le_of_isGeneratingCone hclosedX hgenX
  obtain ⟨φ, hφ_mono, hφ_bound⟩ := @exists_subseq_norm_le _ _ _ hv
    (fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ) ^ 3)⁻¹) (fun _ : ℕ ↦ by positivity)
  choose a b ha0 hb0 hdecomp_eq hnorm_ab using fun k : ℕ ↦ hdecomp (v (φ k))
  let term : ℕ → X := fun k ↦ ((k + 1 : ℕ) : ℝ) • (a k + b k)
  have hterm_nonneg : ∀ k : ℕ, 0 ≤ term k := fun k ↦
    smul_nonneg (by positivity) (add_nonneg (ha0 k) (hb0 k))
  have hterm_summable : Summable term := by
    refine Summable.of_norm_bounded (summable_inv_succ_sq.mul_left c) fun k ↦ ?_
    dsimp only [term]
    have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hk_pos]
    calc ((k + 1 : ℕ) : ℝ) * ‖a k + b k‖
        ≤ ((k + 1 : ℕ) : ℝ) * (‖a k‖ + ‖b k‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) hk_pos.le
      _ ≤ ((k + 1 : ℕ) : ℝ) * (c * ‖v (φ k)‖) :=
          mul_le_mul_of_nonneg_left (hnorm_ab k) hk_pos.le
      _ ≤ ((k + 1 : ℕ) : ℝ) * (c * (((k + 1 : ℕ) : ℝ) ^ 3)⁻¹) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hφ_bound k) hc.le) hk_pos.le
      _ = c * (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
          push_cast
          field_simp [hk_pos.ne']
  let w : X := ∑' k : ℕ, term k
  have hw0 : 0 ≤ w := hclosedX.mem_of_tendsto hterm_summable.hasSum.tendsto_sum_nat
    (Eventually.of_forall fun N ↦ Finset.sum_nonneg fun k _ ↦ hterm_nonneg k)
  have hterm_le : ∀ k : ℕ, term k ≤ w :=
    term_le_tsum_of_nonneg hclosedX hterm_nonneg hterm_summable
  have hv_ru : RuConverges (fun p : ULift.{u} ℕ ↦ v (φ p.down)) 0 := by
    refine ⟨w, hw0, ULift.up, fun m n hmn ↦ hmn, fun n p hp ↦ ?_⟩
    have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hnk_real : ((n + 1 : ℕ) : ℝ) ≤ ((p.down + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_le_succ hp
    have hsmul_le : ((n + 1 : ℕ) : ℝ) • (a p.down + b p.down) ≤ w := by
      have hdiff : 0 ≤ (((p.down + 1 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ)) • (a p.down + b p.down) :=
        smul_nonneg (sub_nonneg.mpr hnk_real) (add_nonneg (ha0 p.down) (hb0 p.down))
      rw [sub_smul] at hdiff
      exact (sub_nonneg.mp hdiff).trans (hterm_le p.down)
    have hab_le : a p.down + b p.down ≤ ((n + 1 : ℕ) : ℝ)⁻¹ • w := by
      have h1 := smul_le_smul_of_nonneg_left hsmul_le (inv_nonneg.mpr hn_pos.le)
      rwa [inv_smul_smul₀ hn_pos.ne'] at h1
    have hv_upper : v (φ p.down) ≤ a p.down + b p.down := by
      rw [hdecomp_eq p.down, sub_eq_add_neg]
      exact add_le_add_right (_root_.neg_le_self (hb0 p.down)) (a p.down)
    have hv_lower : -(a p.down + b p.down) ≤ v (φ p.down) := by
      rw [hdecomp_eq p.down, neg_add, sub_eq_add_neg]
      exact add_le_add_left (_root_.neg_le_self (ha0 p.down)) (-b p.down)
    rw [sub_zero]
    exact ⟨(neg_le_neg hab_le).trans hv_lower, hv_upper.trans hab_le⟩
  obtain ⟨uY, _, ψ, hψ_mono, hT_ru⟩ :=
    ((isOrderBoundedOp_iff_isRuContinuousOp hgenX T).mp hT)
      (ULift.{u} ℕ) (fun p : ULift.{u} ℕ ↦ v (φ p.down)) hv_ru
  let ψ' : ℕ → ULift.{u} ℕ := fun m ↦ ULift.up ((ψ m).down + m)
  have hψ'_strict : StrictMono (fun m ↦ (ψ' m).down) := fun m n hmn ↦
    Nat.add_lt_add_of_le_of_lt (hψ_mono hmn.le) hmn
  have hsub_tendsto : Tendsto (fun m : ℕ ↦ T (v (φ (ψ' m).down))) atTop (𝓝 z) :=
    hTv.comp (hφ_mono.comp hψ'_strict).tendsto_atTop
  have hinv_uY : Tendsto (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ)⁻¹ • uY) atTop (𝓝 0) := by
    have hinv : Tendsto (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.congr fun m ↦ by simp [one_div]
    simpa only [zero_smul] using hinv.smul_const uY
  have hz_nonneg : 0 ≤ z := by
    have hlim : Tendsto (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ)⁻¹ • uY + T (v (φ (ψ' m).down)))
        atTop (𝓝 (0 + z)) := hinv_uY.add hsub_tendsto
    rw [zero_add] at hlim
    refine hclosedY.mem_of_tendsto hlim (Eventually.of_forall fun m ↦ ?_)
    have hm := hT_ru m (ψ' m) (Nat.le_add_right (ψ m).down m)
    rw [sub_zero] at hm
    exact neg_le_iff_add_nonneg'.mp hm.1
  have hz_nonpos : z ≤ 0 := by
    have hlim : Tendsto (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ)⁻¹ • uY - T (v (φ (ψ' m).down)))
        atTop (𝓝 (0 - z)) := hinv_uY.sub hsub_tendsto
    rw [zero_sub] at hlim
    have hneg_nonneg : 0 ≤ -z := hclosedY.mem_of_tendsto hlim (Eventually.of_forall fun m ↦ ?_)
    · exact neg_nonneg.mp hneg_nonneg
    · have hm := hT_ru m (ψ' m) (Nat.le_add_right (ψ m).down m)
      rw [sub_zero] at hm
      exact sub_nonneg.mpr hm.2
  exact sub_eq_zero.mp (le_antisymm hz_nonpos hz_nonneg)

end ContinuityOrderBounded

/-! ### Normal-Cone Characterization of Uniform Norm Boundedness -/

section NormalConeCharacterization

/-- Let `X` be an ordered Banach space with a closed generating positive cone admitting a nonzero
order bounded linear functional, and let `Y` be an ordered Banach space with a closed positive
cone. Then every collectively order bounded set of linear operators `𝒯 ⊆ ℒ(X, Y)` is uniformly
norm bounded if and only if the positive cone of `Y` is normal. -/
theorem forall_isCollOrderBounded_bounded_iff_isNormalCone {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [PartialOrder X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [PartialOrder Y] [IsOrderedAddMonoid Y] [PosSMulMono ℝ Y]
    (hclosedX : IsClosed {x : X | 0 ≤ x}) (hgenX : IsGeneratingCone X)
    (hclosedY : IsClosed {y : Y | 0 ≤ y})
    (hf₀ : ∃ f₀ : X →ₗ[ℝ] ℝ, IsOrderBoundedOp f₀ ∧ f₀ ≠ 0) :
    (∀ 𝒯 : Set (X →ₗ[ℝ] Y), IsCollOrderBounded 𝒯 →
      ∃ M : ℝ, 0 ≤ M ∧ ∀ T ∈ 𝒯, ∀ x : X, ‖T x‖ ≤ M * ‖x‖) ↔ IsNormalCone Y := by
  refine ⟨fun h ↦ ?_, fun hnorm 𝒯 h𝒯 ↦ ?_⟩
  · by_contra hnot_norm
    rw [isNormalCone_iff] at hnot_norm
    push Not at hnot_norm
    choose u v hu0 huv hgt using fun n : ℕ ↦
      hnot_norm (((n + 1 : ℕ) : ℝ) * (2 : ℝ) ^ n) (by positivity)
    have hv_pos : ∀ n : ℕ, 0 < ‖v n‖ := fun n ↦ by
      refine (norm_nonneg (v n)).lt_of_ne' fun h0 ↦ ?_
      have hv0 : v n = 0 := norm_eq_zero.mp h0
      have hu_eq : u n = 0 := le_antisymm (hv0 ▸ huv n) (hu0 n)
      have hnonneg : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * (2 : ℝ) ^ n * ‖v n‖ := by positivity
      have hpos_u : 0 < ‖u n‖ := hnonneg.trans_lt (hgt n)
      rw [hu_eq, norm_zero] at hpos_u
      exact lt_irrefl 0 hpos_u
    let w : ℕ → Y := fun n ↦ ‖v n‖⁻¹ • u n
    let z : ℕ → Y := fun n ↦ ‖v n‖⁻¹ • v n
    have hw0 : ∀ n : ℕ, 0 ≤ w n := fun n ↦
      smul_nonneg (inv_nonneg.mpr (hv_pos n).le) (hu0 n)
    have hwz : ∀ n : ℕ, w n ≤ z n := fun n ↦
      smul_le_smul_of_nonneg_left (huv n) (inv_nonneg.mpr (hv_pos n).le)
    have hz_norm : ∀ n : ℕ, ‖z n‖ = 1 := fun n ↦ by
      dsimp only [z]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hv_pos n)),
        inv_mul_cancel₀ (hv_pos n).ne']
    have hw_gt : ∀ n : ℕ, ((n + 1 : ℕ) : ℝ) * (2 : ℝ) ^ n < ‖w n‖ := fun n ↦ by
      dsimp only [w]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hv_pos n)),
        lt_inv_mul_iff₀ (hv_pos n), mul_comm]
      exact hgt n
    let term : ℕ → Y := fun n ↦ (1 / 2 : ℝ) ^ n • z n
    have hhalf_nonneg : ∀ n : ℕ, 0 ≤ (1 / 2 : ℝ) ^ n := fun n ↦ pow_nonneg (by norm_num) n
    have hterm_nonneg : ∀ n : ℕ, 0 ≤ term n := fun n ↦
      smul_nonneg (hhalf_nonneg n) ((hw0 n).trans (hwz n))
    have hterm_summable : Summable term := by
      refine Summable.of_norm_bounded summable_geometric_two fun n ↦ ?_
      dsimp only [term]
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hhalf_nonneg n), hz_norm n, mul_one]
    let y₀ : Y := ∑' n : ℕ, term n
    have hterm_le : ∀ n : ℕ, term n ≤ y₀ :=
      term_le_tsum_of_nonneg hclosedY hterm_nonneg hterm_summable
    let yseq : ℕ → Y := fun n ↦ (1 / 2 : ℝ) ^ n • w n
    have hyseq_mem : ∀ n : ℕ, yseq n ∈ Set.Icc (0 : Y) y₀ := fun n ↦
      ⟨smul_nonneg (hhalf_nonneg n) (hw0 n),
       (smul_le_smul_of_nonneg_left (hwz n) (hhalf_nonneg n)).trans (hterm_le n)⟩
    have hyseq_norm : ∀ n : ℕ, ((n : ℝ) + 1) < ‖yseq n‖ := fun n ↦ by
      dsimp only [yseq]
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hhalf_nonneg n), one_div, inv_pow]
      have hpos2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      rw [inv_mul_eq_div, lt_div_iff₀ hpos2]
      exact_mod_cast hw_gt n
    obtain ⟨f₀, hf₀_ob, hf₀_ne⟩ := hf₀
    obtain ⟨x₁, hx₁⟩ := DFunLike.ne_iff.mp hf₀_ne
    let x₀ : X := (f₀ x₁)⁻¹ • x₁
    have hf₀_x₀ : f₀ x₀ = 1 := by
      simp [x₀, inv_mul_cancel₀ hx₁]
    let 𝒯 : Set (X →ₗ[ℝ] Y) :=
      { T : X →ₗ[ℝ] Y | ∃ y ∈ Set.Icc (0 : Y) y₀, T = f₀.smulRight y }
    have h𝒯_ob : IsCollOrderBounded 𝒯 := fun a b ↦ by
      obtain ⟨r₁, r₂, hr⟩ := hf₀_ob a b
      let R : ℝ := max |r₁| |r₂|
      have hR0 : 0 ≤ R := le_max_of_le_left (abs_nonneg r₁)
      refine ⟨-(R • y₀), R • y₀, fun T hT x hx ↦ ?_⟩
      obtain ⟨y, hy, rfl⟩ := hT
      have hfx_abs : |f₀ x| ≤ R := by
        have hfx := hr x hx
        rw [abs_le]
        refine ⟨?_, ?_⟩
        · have h1 : -R ≤ -|r₁| := neg_le_neg (le_max_left |r₁| |r₂|)
          have h2 : -|r₁| ≤ r₁ := neg_abs_le r₁
          linarith [hfx.1]
        · have h1 : r₂ ≤ |r₂| := le_abs_self r₂
          have h2 : |r₂| ≤ R := le_max_right |r₁| |r₂|
          linarith [hfx.2]
      have hfx_bounds := abs_le.mp hfx_abs
      simp only [LinearMap.smulRight_apply]
      refine ⟨?_, ?_⟩
      · have h1 : -(R • y₀) ≤ -(R • y) :=
          neg_le_neg (smul_le_smul_of_nonneg_left hy.2 hR0)
        have h2 : -(R • y) = (-R) • y := (neg_smul R y).symm
        have h3 : (-R) • y ≤ f₀ x • y :=
          smul_le_smul_of_nonneg_right hfx_bounds.1 hy.1
        exact h1.trans (h2.trans_le h3)
      · exact (smul_le_smul_of_nonneg_right hfx_bounds.2 hy.1).trans
          (smul_le_smul_of_nonneg_left hy.2 hR0)
    obtain ⟨M, _, hM⟩ := h 𝒯 h𝒯_ob
    obtain ⟨n, hn⟩ := exists_nat_gt (M * ‖x₀‖)
    have hTn_mem : f₀.smulRight (yseq n) ∈ 𝒯 := ⟨yseq n, hyseq_mem n, rfl⟩
    have hTn_x₀ : (f₀.smulRight (yseq n)) x₀ = yseq n := by
      simp [hf₀_x₀]
    have hbound := hM _ hTn_mem x₀
    rw [hTn_x₀] at hbound
    linarith [hyseq_norm n]
  · exact exists_norm_apply_le_of_isCollOrderToNormBounded hclosedX hgenX
      (isCollOrderToNormBounded_of_isCollAlmostOrderBounded hnorm h𝒯.isCollAlmostOrderBounded)

end NormalConeCharacterization

/-! ### Sharpness Counterexamples: Trivial Zero Cone and Hamel-Basis Cone -/

section ConeCounterexamples

/-- Wrapper equipping a real vector space `X` with the trivial cone order `a ≤ b ↔ a = b`
(`X_+ = {0}`). -/
@[nolint defsWithUnderscore]
structure ZeroConeOrder (X : Type*) where
  /-- The underlying vector in `X`. -/
  val : X

attribute [nolint defsWithUnderscore] ZeroConeOrder.val

namespace ZeroConeOrder

@[ext]
theorem ext {X : Type*} {a b : ZeroConeOrder X} (h : a.val = b.val) : a = b := by
  cases a
  cases b
  simp only [mk.injEq]
  exact h

theorem val_injective {X : Type*} : Function.Injective (ZeroConeOrder.val : ZeroConeOrder X → X) :=
  fun _ _ h ↦ ext h

@[nolint defsWithUnderscore]
instance instZero {X : Type*} [Zero X] : Zero (ZeroConeOrder X) where
  zero := ⟨0⟩

@[simp]
theorem val_zero {X : Type*} [Zero X] : (0 : ZeroConeOrder X).val = 0 := rfl

@[nolint defsWithUnderscore]
instance instAdd {X : Type*} [Add X] : Add (ZeroConeOrder X) where
  add a b := ⟨a.val + b.val⟩

@[simp]
theorem val_add {X : Type*} [Add X] (a b : ZeroConeOrder X) : (a + b).val = a.val + b.val := rfl

@[nolint defsWithUnderscore]
instance instNeg {X : Type*} [Neg X] : Neg (ZeroConeOrder X) where
  neg a := ⟨-a.val⟩

@[simp]
theorem val_neg {X : Type*} [Neg X] (a : ZeroConeOrder X) : (-a).val = -a.val := rfl

@[nolint defsWithUnderscore]
instance instSub {X : Type*} [Sub X] : Sub (ZeroConeOrder X) where
  sub a b := ⟨a.val - b.val⟩

@[simp]
theorem val_sub {X : Type*} [Sub X] (a b : ZeroConeOrder X) : (a - b).val = a.val - b.val := rfl

@[nolint defsWithUnderscore]
instance instSMul {R X : Type*} [SMul R X] : SMul R (ZeroConeOrder X) where
  smul r a := ⟨r • a.val⟩

@[simp]
theorem val_smul {R X : Type*} [SMul R X] (r : R) (a : ZeroConeOrder X) :
    (r • a).val = r • a.val := rfl

@[nolint defsWithUnderscore]
instance instAddCommGroup {X : Type*} [AddCommGroup X] : AddCommGroup (ZeroConeOrder X) :=
  val_injective.addCommGroup ZeroConeOrder.val val_zero val_add val_neg val_sub
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- The additive group isomorphism `ZeroConeOrder X ≃+ X`. -/
@[expose, nolint defsWithUnderscore]
def valAddMonoidHom {X : Type*} [AddCommGroup X] : ZeroConeOrder X →+ X where
  toFun := ZeroConeOrder.val
  map_zero' := val_zero
  map_add' := val_add

@[nolint defsWithUnderscore]
instance instModule {R X : Type*} [Semiring R] [AddCommGroup X] [Module R X] :
    Module R (ZeroConeOrder X) :=
  val_injective.module R valAddMonoidHom fun _ _ ↦ rfl

/-- The linear equivalence `ZeroConeOrder X ≃ₗ[ℝ] X`. -/
@[expose, nolint defsWithUnderscore]
def toLinearEquiv (X : Type*) [AddCommGroup X] [Module ℝ X] :
    ZeroConeOrder X ≃ₗ[ℝ] X where
  toFun := ZeroConeOrder.val
  map_add' := val_add
  map_smul' := val_smul
  invFun x := ⟨x⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem toLinearEquiv_apply {X : Type*} [AddCommGroup X] [Module ℝ X] (a : ZeroConeOrder X) :
    toLinearEquiv X a = a.val := rfl

@[simp]
theorem toLinearEquiv_symm_apply {X : Type*} [AddCommGroup X] [Module ℝ X] (x : X) :
    (toLinearEquiv X).symm x = ⟨x⟩ := rfl

@[nolint defsWithUnderscore]
noncomputable instance instNormedAddCommGroup {X : Type*} [NormedAddCommGroup X] :
    NormedAddCommGroup (ZeroConeOrder X) :=
  NormedAddCommGroup.induced (ZeroConeOrder X) X valAddMonoidHom val_injective

@[simp]
theorem norm_def {X : Type*} [NormedAddCommGroup X] (a : ZeroConeOrder X) : ‖a‖ = ‖a.val‖ := rfl

@[nolint defsWithUnderscore]
noncomputable instance instNormedSpace {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] :
    NormedSpace ℝ (ZeroConeOrder X) where
  norm_smul_le r a := by
    rw [norm_def, val_smul, norm_def]
    exact norm_smul_le r a.val

theorem isometry_val {X : Type*} [NormedAddCommGroup X] :
    Isometry (ZeroConeOrder.val : ZeroConeOrder X → X) :=
  Isometry.of_dist_eq fun _ _ ↦ rfl

instance instCompleteSpace {X : Type*} [NormedAddCommGroup X] [CompleteSpace X] :
    CompleteSpace (ZeroConeOrder X) := by
  have hrange : Set.range (ZeroConeOrder.val : ZeroConeOrder X → X) = Set.univ :=
    Set.eq_univ_of_forall fun x ↦ ⟨⟨x⟩, rfl⟩
  exact isometry_val.isUniformInducing.completeSpace (hrange ▸ isClosed_univ).isComplete

@[nolint defsWithUnderscore]
instance instPartialOrder {X : Type*} : PartialOrder (ZeroConeOrder X) where
  le a b := a = b
  le_refl _ := rfl
  le_trans _ _ _ h1 h2 := h1.trans h2
  le_antisymm _ _ h1 _ := h1

theorem le_def {X : Type*} (a b : ZeroConeOrder X) : (a ≤ b) = (a = b) := rfl

@[simp, grind =]
theorem le_iff {X : Type*} (a b : ZeroConeOrder X) : a ≤ b ↔ a = b := Iff.rfl

instance instIsOrderedAddMonoid {X : Type*} [AddCommGroup X] :
    IsOrderedAddMonoid (ZeroConeOrder X) where
  add_le_add_left _ _ hab _ := hab ▸ rfl

instance instPosSMulMono {X : Type*} [AddCommGroup X] [Module ℝ X] :
    PosSMulMono ℝ (ZeroConeOrder X) where
  smul_le_smul_of_nonneg_left _ _ _ _ hab := hab ▸ rfl

end ZeroConeOrder

/-- The trivial cone `{0}` in `ZeroConeOrder X` is closed in any normed space `X`. -/
theorem isClosed_nonneg_zeroConeOrder (X : Type*) [NormedAddCommGroup X] :
    IsClosed {x : ZeroConeOrder X | 0 ≤ x} := by
  have heq : {x : ZeroConeOrder X | 0 ≤ x} = {(0 : ZeroConeOrder X)} := by
    ext x
    simp [eq_comm]
  rw [heq]
  exact isClosed_singleton

/-- The trivial cone `{0}` in `ZeroConeOrder X` is not generating whenever `X` is
infinite-dimensional over `ℝ`. -/
theorem not_isGeneratingCone_zeroConeOrder {X : Type*} [AddCommGroup X] [Module ℝ X]
    (hinf : ¬ FiniteDimensional ℝ X) : ¬ IsGeneratingCone (ZeroConeOrder X) := by
  intro hgen
  have hnt : Nontrivial X := by
    by_contra hnot
    rw [not_nontrivial_iff_subsingleton] at hnot
    exact hinf inferInstance
  obtain ⟨v, hv⟩ := exists_ne (0 : X)
  obtain ⟨y, z, hy0, hz0, hxyz⟩ := hgen ⟨v⟩
  have hy_eq : y = 0 := (ZeroConeOrder.le_iff 0 y).mp hy0 |>.symm
  have hz_eq : z = 0 := (ZeroConeOrder.le_iff 0 z).mp hz0 |>.symm
  rw [hy_eq, hz_eq, sub_zero] at hxyz
  exact hv (congrArg ZeroConeOrder.val hxyz)

/-- Every linear operator out of `ZeroConeOrder X` is order bounded because order intervals are
empty or singletons. -/
theorem isOrderBoundedOp_of_zeroConeOrder {X Y : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [PartialOrder Y] [Module ℝ Y] (T : ZeroConeOrder X →ₗ[ℝ] Y) :
    IsOrderBoundedOp T := fun a b ↦
  ⟨T a, T a, fun x hx ↦ by
    have hxa : x = a := ((ZeroConeOrder.le_iff a x).mp hx.1).symm
    rw [hxa]
    exact ⟨le_rfl, le_rfl⟩⟩

/-- Every linear operator out of `ZeroConeOrder X` into a seminormed space is order to norm
bounded. -/
theorem isOrderToNormBoundedOp_of_zeroConeOrder {X Y : Type*} [AddCommGroup X] [Module ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] (T : ZeroConeOrder X →ₗ[ℝ] Y) :
    IsOrderToNormBoundedOp T := fun a b ↦
  Bornology.isBounded_singleton.subset fun _ hx ↦ by
    obtain ⟨x, hxIcc, rfl⟩ := hx
    have hxa : x = a := ((ZeroConeOrder.le_iff a x).mp hxIcc.1).symm
    rw [hxa]
    exact Set.mem_singleton (T a)

/-- On any infinite-dimensional normed space `X` equipped with the trivial cone `{0}`, there
exists a discontinuous linear operator `ZeroConeOrder X →ₗ[ℝ] ZeroConeOrder X` that is both
order bounded and order to norm bounded. -/
theorem exists_discontinuous_zeroConeOrder {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hinf : ¬ FiniteDimensional ℝ X) :
    ∃ T : ZeroConeOrder X →ₗ[ℝ] ZeroConeOrder X,
      IsOrderBoundedOp T ∧ IsOrderToNormBoundedOp T ∧ ¬ Continuous T := by
  classical
  let ι := Module.Free.ChooseBasisIndex ℝ X
  let b : Module.Basis ι ℝ X := Module.Free.chooseBasis ℝ X
  have hinf_idx : Infinite ι := by
    by_contra hnot
    rw [not_infinite_iff_finite] at hnot
    exact hinf (Module.Finite.of_basis b)
  let f : ℕ ↪ ι := Infinite.natEmbedding ι
  let g : ι → X := fun i ↦
    if h : ∃ n : ℕ, f n = i then
      (((Classical.choose h + 1 : ℕ) : ℝ) * ‖b (f (Classical.choose h))‖) • b (f 0)
    else 0
  let L : X →ₗ[ℝ] X := b.constr ℝ g
  have hL_apply : ∀ n : ℕ,
      L (b (f n)) = (((n + 1 : ℕ) : ℝ) * ‖b (f n)‖) • b (f 0) := fun n ↦ by
    have hex : ∃ m : ℕ, f m = f n := ⟨n, rfl⟩
    have hch : Classical.choose hex = n := f.injective (Classical.choose_spec hex)
    have hg_fn : g (f n) =
        (((Classical.choose hex + 1 : ℕ) : ℝ) * ‖b (f (Classical.choose hex))‖) • b (f 0) :=
      dite_eq_left hex
    simp only [L, Module.Basis.constr_basis, hg_fn, hch]
  let e := ZeroConeOrder.toLinearEquiv X
  let T : ZeroConeOrder X →ₗ[ℝ] ZeroConeOrder X := e.symm.toLinearMap.comp (L.comp e.toLinearMap)
  refine ⟨T, isOrderBoundedOp_of_zeroConeOrder T, isOrderToNormBoundedOp_of_zeroConeOrder T, ?_⟩
  intro hcont
  have hL_cont : Continuous L := by
    have he_cont : Continuous e := ZeroConeOrder.isometry_val.continuous
    have he_symm_cont : Continuous e.symm :=
      ZeroConeOrder.isometry_val.isEmbedding.continuous_iff.mpr continuous_id
    have hcomp : Continuous (fun x : X ↦ e (T (e.symm x))) :=
      he_cont.comp (hcont.comp he_symm_cont)
    simpa [T, Function.comp_def] using hcomp
  let CL : X →L[ℝ] X := { L with cont := hL_cont }
  have hb0_pos : 0 < ‖b (f 0)‖ := norm_pos_iff.mpr (b.ne_zero (f 0))
  obtain ⟨n, hn⟩ := exists_nat_gt (‖CL‖ / ‖b (f 0)‖)
  have hbn_pos : 0 < ‖b (f n)‖ := norm_pos_iff.mpr (b.ne_zero (f n))
  have hnorm_eq : ‖L (b (f n))‖ = ((n + 1 : ℕ) : ℝ) * ‖b (f n)‖ * ‖b (f 0)‖ := by
    rw [hL_apply n, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), mul_assoc]
  have hle_op : ‖L (b (f n))‖ ≤ ‖CL‖ * ‖b (f n)‖ := CL.le_opNorm (b (f n))
  rw [hnorm_eq] at hle_op
  have hle_div : ((n : ℝ) + 1) ≤ ‖CL‖ / ‖b (f 0)‖ := by
    rw [le_div_iff₀ hb0_pos]
    have h1 : (((n : ℝ) + 1) * ‖b (f 0)‖) * ‖b (f n)‖ ≤ ‖CL‖ * ‖b (f n)‖ := by
      push_cast at hle_op
      linarith
    exact le_of_mul_le_mul_right h1 hbn_pos
  linarith

/-- Wrapper equipping a real vector space `X` with the coordinatewise positive cone induced by a
Hamel basis `b : Module.Basis ι ℝ X`: `a ≤ c ↔ ∀ i : ι, 0 ≤ b.repr (c.val - a.val) i`. -/
@[nolint defsWithUnderscore]
structure HamelConeOrder {ι X : Type*} [AddCommGroup X] [Module ℝ X]
    (b : Module.Basis ι ℝ X) where
  /-- The underlying vector in `X`. -/
  val : X

attribute [nolint defsWithUnderscore] HamelConeOrder.val

namespace HamelConeOrder

@[ext]
theorem ext {ι X : Type*} [AddCommGroup X] [Module ℝ X] {b : Module.Basis ι ℝ X}
    {a c : HamelConeOrder b} (h : a.val = c.val) : a = c := by
  cases a
  cases c
  simp only [mk.injEq]
  exact h

theorem val_injective {ι X : Type*} [AddCommGroup X] [Module ℝ X] (b : Module.Basis ι ℝ X) :
    Function.Injective (HamelConeOrder.val : HamelConeOrder b → X) :=
  fun _ _ h ↦ ext h

@[nolint defsWithUnderscore]
instance instZero {ι X : Type*} [AddCommGroup X] [Module ℝ X] (b : Module.Basis ι ℝ X) :
    Zero (HamelConeOrder b) where
  zero := ⟨0⟩

@[simp]
theorem val_zero {ι X : Type*} [AddCommGroup X] [Module ℝ X] (b : Module.Basis ι ℝ X) :
    (0 : HamelConeOrder b).val = 0 := rfl

@[nolint defsWithUnderscore]
instance instAdd {ι X : Type*} [AddCommGroup X] [Module ℝ X] (b : Module.Basis ι ℝ X) :
    Add (HamelConeOrder b) where
  add a c := ⟨a.val + c.val⟩

@[simp]
theorem val_add {ι X : Type*} [AddCommGroup X] [Module ℝ X] {b : Module.Basis ι ℝ X}
    (a c : HamelConeOrder b) : (a + c).val = a.val + c.val := rfl

@[nolint defsWithUnderscore]
instance instNeg {ι X : Type*} [AddCommGroup X] [Module ℝ X] (b : Module.Basis ι ℝ X) :
    Neg (HamelConeOrder b) where
  neg a := ⟨-a.val⟩

@[simp]
theorem val_neg {ι X : Type*} [AddCommGroup X] [Module ℝ X] {b : Module.Basis ι ℝ X}
    (a : HamelConeOrder b) : (-a).val = -a.val := rfl

@[nolint defsWithUnderscore]
instance instSub {ι X : Type*} [AddCommGroup X] [Module ℝ X] (b : Module.Basis ι ℝ X) :
    Sub (HamelConeOrder b) where
  sub a c := ⟨a.val - c.val⟩

@[simp]
theorem val_sub {ι X : Type*} [AddCommGroup X] [Module ℝ X] {b : Module.Basis ι ℝ X}
    (a c : HamelConeOrder b) : (a - c).val = a.val - c.val := rfl

@[nolint defsWithUnderscore]
instance instSMul {ι R X : Type*} [AddCommGroup X] [Module ℝ X] [SMul R X]
    (b : Module.Basis ι ℝ X) : SMul R (HamelConeOrder b) where
  smul r a := ⟨r • a.val⟩

@[simp]
theorem val_smul {ι R X : Type*} [AddCommGroup X] [Module ℝ X] [SMul R X]
    {b : Module.Basis ι ℝ X} (r : R) (a : HamelConeOrder b) : (r • a).val = r • a.val := rfl

@[nolint defsWithUnderscore]
instance instAddCommGroup {ι X : Type*} [AddCommGroup X] [Module ℝ X] (b : Module.Basis ι ℝ X) :
    AddCommGroup (HamelConeOrder b) :=
  (val_injective b).addCommGroup HamelConeOrder.val (val_zero b) val_add val_neg val_sub
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- The additive group isomorphism `HamelConeOrder b ≃+ X`. -/
@[expose, nolint defsWithUnderscore]
def valAddMonoidHom {ι X : Type*} [AddCommGroup X] [Module ℝ X]
    (b : Module.Basis ι ℝ X) : HamelConeOrder b →+ X where
  toFun := HamelConeOrder.val
  map_zero' := val_zero b
  map_add' := val_add

@[nolint defsWithUnderscore]
instance instModule {ι R X : Type*} [Semiring R] [AddCommGroup X] [Module ℝ X] [Module R X]
    (b : Module.Basis ι ℝ X) : Module R (HamelConeOrder b) :=
  (val_injective b).module R (valAddMonoidHom b) fun _ _ ↦ rfl

/-- The linear equivalence `HamelConeOrder b ≃ₗ[ℝ] X`. -/
@[expose, nolint defsWithUnderscore]
def toLinearEquiv {ι X : Type*} [AddCommGroup X] [Module ℝ X] (b : Module.Basis ι ℝ X) :
    HamelConeOrder b ≃ₗ[ℝ] X where
  toFun := HamelConeOrder.val
  map_add' := val_add
  map_smul' := val_smul
  invFun x := ⟨x⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem toLinearEquiv_apply {ι X : Type*} [AddCommGroup X] [Module ℝ X] (b : Module.Basis ι ℝ X)
    (a : HamelConeOrder b) : toLinearEquiv b a = a.val := rfl

@[simp]
theorem toLinearEquiv_symm_apply {ι X : Type*} [AddCommGroup X] [Module ℝ X]
    (b : Module.Basis ι ℝ X) (x : X) : (toLinearEquiv b).symm x = ⟨x⟩ := rfl

@[nolint defsWithUnderscore]
noncomputable instance instNormedAddCommGroup {ι X : Type*} [NormedAddCommGroup X]
    [Module ℝ X] (b : Module.Basis ι ℝ X) : NormedAddCommGroup (HamelConeOrder b) :=
  NormedAddCommGroup.induced (HamelConeOrder b) X (valAddMonoidHom b) (val_injective b)

@[simp]
theorem norm_def {ι X : Type*} [NormedAddCommGroup X] [Module ℝ X] {b : Module.Basis ι ℝ X}
    (a : HamelConeOrder b) : ‖a‖ = ‖a.val‖ := rfl

@[nolint defsWithUnderscore]
noncomputable instance instNormedSpace {ι X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (b : Module.Basis ι ℝ X) : NormedSpace ℝ (HamelConeOrder b) where
  norm_smul_le r a := by
    rw [norm_def, val_smul, norm_def]
    exact norm_smul_le r a.val

theorem isometry_val {ι X : Type*} [NormedAddCommGroup X] [Module ℝ X] (b : Module.Basis ι ℝ X) :
    Isometry (HamelConeOrder.val : HamelConeOrder b → X) :=
  Isometry.of_dist_eq fun _ _ ↦ rfl

instance instCompleteSpace {ι X : Type*} [NormedAddCommGroup X] [Module ℝ X] [CompleteSpace X]
    (b : Module.Basis ι ℝ X) : CompleteSpace (HamelConeOrder b) := by
  have hrange : Set.range (HamelConeOrder.val : HamelConeOrder b → X) = Set.univ :=
    Set.eq_univ_of_forall fun x ↦ ⟨⟨x⟩, rfl⟩
  exact (isometry_val b).isUniformInducing.completeSpace (hrange ▸ isClosed_univ).isComplete

@[nolint defsWithUnderscore]
instance instPartialOrder {ι X : Type*} [AddCommGroup X] [Module ℝ X]
    (b : Module.Basis ι ℝ X) : PartialOrder (HamelConeOrder b) where
  le a c := ∀ i : ι, 0 ≤ b.repr (c.val - a.val) i
  le_refl a i := by simp
  le_trans a c d hac hcd i := by
    have heq : d.val - a.val = (d.val - c.val) + (c.val - a.val) := by abel
    rw [heq, map_add, Finsupp.add_apply]
    exact add_nonneg (hcd i) (hac i)
  le_antisymm a c hac hca := by
    apply ext
    rw [← sub_eq_zero]
    apply b.repr.injective
    rw [map_zero]
    ext i
    rw [Finsupp.zero_apply]
    have h1 := hac i
    have h2 := hca i
    have hneg : a.val - c.val = -(c.val - a.val) := by abel
    rw [hneg, map_neg, Finsupp.neg_apply] at h2
    rw [hneg, map_neg, Finsupp.neg_apply, neg_eq_zero]
    exact (le_antisymm h1 (neg_nonneg.mp h2)).symm

theorem le_def {ι X : Type*} [AddCommGroup X] [Module ℝ X] (b : Module.Basis ι ℝ X)
    (a c : HamelConeOrder b) : (a ≤ c) = (∀ i : ι, 0 ≤ b.repr (c.val - a.val) i) := rfl

@[simp, grind =]
theorem le_iff {ι X : Type*} [AddCommGroup X] [Module ℝ X] (b : Module.Basis ι ℝ X)
    (a c : HamelConeOrder b) : a ≤ c ↔ ∀ i : ι, 0 ≤ b.repr (c.val - a.val) i := Iff.rfl

instance instIsOrderedAddMonoid {ι X : Type*} [AddCommGroup X] [Module ℝ X]
    (b : Module.Basis ι ℝ X) : IsOrderedAddMonoid (HamelConeOrder b) where
  add_le_add_left a c hac d i := by
    change 0 ≤ b.repr ((c.val + d.val) - (a.val + d.val)) i
    have heq : (c.val + d.val) - (a.val + d.val) = c.val - a.val := by abel
    rw [heq]
    exact hac i

instance instPosSMulMono {ι X : Type*} [AddCommGroup X] [Module ℝ X] (b : Module.Basis ι ℝ X) :
    PosSMulMono ℝ (HamelConeOrder b) where
  smul_le_smul_of_nonneg_left r hr a c hac i := by
    change 0 ≤ b.repr (r • c.val - r • a.val) i
    rw [← smul_sub, map_smul, Finsupp.smul_apply, smul_eq_mul]
    exact mul_nonneg hr (hac i)

/-- Every basis vector `b i` is nonnegative in `HamelConeOrder b`. -/
theorem nonneg_basis {ι X : Type*} [AddCommGroup X] [Module ℝ X] (b : Module.Basis ι ℝ X) (i : ι) :
    (0 : HamelConeOrder b) ≤ ⟨b i⟩ := fun j ↦ by
  classical
  change 0 ≤ b.repr (b i - 0) j
  rw [sub_zero, Module.Basis.repr_self, Finsupp.single_apply]
  split_ifs
  · exact zero_le_one
  · exact le_rfl

end HamelConeOrder

/-- The Hamel-basis cone on `HamelConeOrder b` is generating (`X_+ - X_+ = X`). -/
theorem isGeneratingCone_hamelConeOrder {ι X : Type*} [AddCommGroup X] [Module ℝ X]
    (b : Module.Basis ι ℝ X) : IsGeneratingCone (HamelConeOrder b) := by
  classical
  intro x
  let posCoords : ι →₀ ℝ := Finsupp.onFinset (b.repr x.val).support
    (fun i ↦ max (b.repr x.val i) 0) fun i hi ↦ by
      rw [Finsupp.mem_support_iff]
      intro h0
      rw [h0] at hi
      simp at hi
  let negCoords : ι →₀ ℝ := Finsupp.onFinset (b.repr x.val).support
    (fun i ↦ max (-b.repr x.val i) 0) fun i hi ↦ by
      rw [Finsupp.mem_support_iff]
      intro h0
      rw [h0] at hi
      simp at hi
  let y : HamelConeOrder b := ⟨b.repr.symm posCoords⟩
  let z : HamelConeOrder b := ⟨b.repr.symm negCoords⟩
  refine ⟨y, z, fun i ↦ ?_, fun i ↦ ?_, ?_⟩
  · change 0 ≤ b.repr (b.repr.symm posCoords - 0) i
    rw [sub_zero, LinearEquiv.apply_symm_apply]
    exact le_max_right _ _
  · change 0 ≤ b.repr (b.repr.symm negCoords - 0) i
    rw [sub_zero, LinearEquiv.apply_symm_apply]
    exact le_max_right _ _
  · apply HamelConeOrder.ext
    change x.val = b.repr.symm posCoords - b.repr.symm negCoords
    apply b.repr.injective
    rw [map_sub, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    ext i
    simp only [posCoords, negCoords, Finsupp.sub_apply, Finsupp.onFinset_apply]
    by_cases hnonneg : 0 ≤ b.repr x.val i
    · rw [max_eq_left hnonneg, max_eq_right (neg_nonpos.mpr hnonneg), sub_zero]
    · push Not at hnonneg
      rw [max_eq_right hnonneg.le, max_eq_left (neg_nonneg.mpr hnonneg.le), zero_sub, neg_neg]

/-- On any infinite-dimensional normed space `X` equipped with a Hamel-basis positive cone, there
exists a positive, order to norm bounded, yet discontinuous linear operator
`T : HamelConeOrder b →ₗ[ℝ] HamelConeOrder b`. -/
theorem exists_discontinuous_pos_hamelConeOrder {ι X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (hinf : ¬ FiniteDimensional ℝ X) (b : Module.Basis ι ℝ X) :
    ∃ T : HamelConeOrder b →ₗ[ℝ] HamelConeOrder b,
      IsPositiveLinearMap T ∧ IsOrderToNormBoundedOp T ∧ ¬ Continuous T := by
  classical
  have hinf_idx : Infinite ι := by
    by_contra hnot
    rw [not_infinite_iff_finite] at hnot
    exact hinf (Module.Finite.of_basis b)
  let f : ℕ ↪ ι := Infinite.natEmbedding ι
  let coeff : ι → ℝ := fun i ↦
    if h : ∃ n : ℕ, f n = i then
      ((Classical.choose h + 1 : ℕ) : ℝ) * ‖b (f (Classical.choose h))‖
    else 0
  have hcoeff_nonneg : ∀ i : ι, 0 ≤ coeff i := fun i ↦ by
    dsimp only [coeff]
    split_ifs
    · positivity
    · exact le_rfl
  have hcoeff_apply : ∀ n : ℕ,
      coeff (f n) = ((n + 1 : ℕ) : ℝ) * ‖b (f n)‖ := fun n ↦ by
    have hex : ∃ m : ℕ, f m = f n := ⟨n, rfl⟩
    have hch : Classical.choose hex = n := f.injective (Classical.choose_spec hex)
    have hcoeff_fn : coeff (f n) =
        ((Classical.choose hex + 1 : ℕ) : ℝ) * ‖b (f (Classical.choose hex))‖ :=
      dite_eq_left hex
    simp only [hcoeff_fn, hch]
  let φ : HamelConeOrder b →ₗ[ℝ] ℝ :=
    (b.constr ℝ coeff).comp (HamelConeOrder.toLinearEquiv b).toLinearMap
  have hφ_nonneg : ∀ x : HamelConeOrder b, 0 ≤ x → 0 ≤ φ x := fun x hx ↦ by
    simp only [φ, LinearMap.comp_apply, LinearEquiv.coe_coe, HamelConeOrder.toLinearEquiv_apply,
      Module.Basis.constr_apply]
    refine Finsupp.sum_nonneg fun i _ ↦ ?_
    have hxi : 0 ≤ b.repr x.val i := by
      simpa using hx i
    exact mul_nonneg hxi (hcoeff_nonneg i)
  let e₀ : HamelConeOrder b := ⟨b (f 0)⟩
  have he₀_nonneg : 0 ≤ e₀ := HamelConeOrder.nonneg_basis b (f 0)
  let T : HamelConeOrder b →ₗ[ℝ] HamelConeOrder b := φ.smulRight e₀
  have hT_pos : IsPositiveLinearMap T := fun x hx ↦
    smul_nonneg (hφ_nonneg x hx) he₀_nonneg
  have hT_onb : IsOrderToNormBoundedOp T := fun a c ↦ by
    refine isBounded_iff_forall_norm_le.mpr
      ⟨max |φ a| |φ c| * ‖e₀‖, fun y hy ↦ ?_⟩
    obtain ⟨x, hx, rfl⟩ := hy
    have hax : 0 ≤ φ (x - a) := hφ_nonneg (x - a) (sub_nonneg.mpr hx.1)
    have hxc : 0 ≤ φ (c - x) := hφ_nonneg (c - x) (sub_nonneg.mpr hx.2)
    rw [map_sub, sub_nonneg] at hax hxc
    have habs : |φ x| ≤ max |φ a| |φ c| := by
      rw [abs_le]
      refine ⟨?_, ?_⟩
      · have h1 : -max |φ a| |φ c| ≤ -|φ a| := neg_le_neg (le_max_left _ _)
        linarith [neg_abs_le (φ a)]
      · exact hxc.trans ((le_abs_self (φ c)).trans (le_max_right _ _))
    simp only [T, LinearMap.smulRight_apply, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right habs (norm_nonneg e₀)
  refine ⟨T, hT_pos, hT_onb, fun hcont ↦ ?_⟩
  let CT : HamelConeOrder b →L[ℝ] HamelConeOrder b := { T with cont := hcont }
  have hb0_pos : 0 < ‖b (f 0)‖ := norm_pos_iff.mpr (b.ne_zero (f 0))
  obtain ⟨n, hn⟩ := exists_nat_gt (‖CT‖ / ‖b (f 0)‖)
  let en : HamelConeOrder b := ⟨b (f n)⟩
  have hen_ne : en ≠ 0 := fun h ↦ b.ne_zero (f n) (congrArg HamelConeOrder.val h)
  have hbn_pos : 0 < ‖en‖ := norm_pos_iff.mpr hen_ne
  have hTen : T en = (((n + 1 : ℕ) : ℝ) * ‖b (f n)‖) • e₀ := by
    simp only [T, LinearMap.smulRight_apply, φ, LinearMap.comp_apply, LinearEquiv.coe_coe,
      HamelConeOrder.toLinearEquiv_apply, en, Module.Basis.constr_basis, hcoeff_apply n]
  have hnorm_eq : ‖T en‖ = ((n + 1 : ℕ) : ℝ) * ‖en‖ * ‖b (f 0)‖ := by
    have hnonneg : 0 ≤ ((n + 1 : ℕ) : ℝ) * ‖b (f n)‖ := by positivity
    rw [hTen, norm_smul, Real.norm_eq_abs, abs_of_nonneg hnonneg]
    change (((n + 1 : ℕ) : ℝ) * ‖b (f n)‖) * ‖b (f 0)‖ = _
    rfl
  have hle_op : ‖T en‖ ≤ ‖CT‖ * ‖en‖ := CT.le_opNorm en
  rw [hnorm_eq] at hle_op
  have hle_div : ((n : ℝ) + 1) ≤ ‖CT‖ / ‖b (f 0)‖ := by
    rw [le_div_iff₀ hb0_pos]
    have h1 : (((n : ℝ) + 1) * ‖b (f 0)‖) * ‖en‖ ≤ ‖CT‖ * ‖en‖ := by
      push_cast at hle_op
      linarith
    exact le_of_mul_le_mul_right h1 hbn_pos
  linarith

/-- On any infinite-dimensional Banach space `X`, the positive cone induced by any Hamel basis `b`
is not closed. -/
theorem not_isClosed_nonneg_hamelConeOrder {ι X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] (hinf : ¬ FiniteDimensional ℝ X)
    (b : Module.Basis ι ℝ X) : ¬ IsClosed {x : HamelConeOrder b | 0 ≤ x} := by
  intro hclosed
  obtain ⟨T, _, hT_onb, hT_not_cont⟩ := exists_discontinuous_pos_hamelConeOrder hinf b
  exact hT_not_cont
    (continuous_of_isOrderToNormBoundedOp hclosed (isGeneratingCone_hamelConeOrder b) T hT_onb)

/-- The Banach space `ℓ^∞ = lp (fun _ : ℕ ↦ ℝ) ∞` is infinite-dimensional over `ℝ`. -/
theorem not_finiteDimensional_lp_infty :
    ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) ∞) := by
  intro hfin
  let n : ℕ := Module.finrank ℝ (lp (fun _ : ℕ ↦ ℝ) ∞) + 1
  have hsum_apply : ∀ (u : Fin n → ℝ) (s : Finset (Fin n)) (k : ℕ),
      (∑ j ∈ s, lp.single (E := fun _ : ℕ ↦ ℝ) ∞ j.1 (u j)) k =
        ∑ j ∈ s, (lp.single (E := fun _ : ℕ ↦ ℝ) ∞ j.1 (u j)) k := fun u s k ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, lp.coeFn_add, Pi.add_apply, ih]
  let f : (Fin n → ℝ) →ₗ[ℝ] lp (fun _ : ℕ ↦ ℝ) ∞ :=
    { toFun := fun v ↦ ∑ j : Fin n, lp.single (E := fun _ : ℕ ↦ ℝ) ∞ j.1 (v j)
      map_add' := fun v w ↦ lp.ext (funext fun k ↦ by
        rw [lp.coeFn_add, Pi.add_apply, hsum_apply, hsum_apply, hsum_apply,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [lp.single_apply, Pi.add_apply, Pi.single_apply]
        split_ifs <;> simp)
      map_smul' := fun r v ↦ lp.ext (funext fun k ↦ by
        simp only [RingHom.id_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
        rw [hsum_apply, hsum_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [lp.single_apply, Pi.single_apply]
        split_ifs <;> ring) }
  have hfinj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    ext i
    have hcoord : (∑ j : Fin n, lp.single (E := fun _ : ℕ ↦ ℝ) ∞ j.1 (v j)) i.1 = 0 := by
      have h0 : f v = 0 := hv
      change (f v) i.1 = (0 : lp (fun _ : ℕ ↦ ℝ) ∞) i.1
      rw [h0]
    rw [hsum_apply] at hcoord
    have heval :
        (∑ j : Fin n, (lp.single (E := fun _ : ℕ ↦ ℝ) ∞ j.1 (v j)) i.1) = v i := by
      rw [Finset.sum_eq_single i]
      · simp [lp.single_apply]
      · intro j _ hji
        have hne : i.1 ≠ j.1 := Fin.val_ne_of_ne hji.symm
        simp [lp.single_apply, hne]
      · intro hi_not
        exact False.elim (hi_not (Finset.mem_univ i))
    rw [heval] at hcoord
    exact hcoord
  have hle := LinearMap.finrank_le_finrank_of_injective hfinj
  rw [Module.finrank_pi ℝ, Fintype.card_fin] at hle
  dsimp only [n] at hle
  omega

/-- Concrete Banach witness: on `ℓ^∞` equipped with the trivial cone `{0}`, there exists a
discontinuous linear operator on `ZeroConeOrder (lp (fun _ : ℕ ↦ ℝ) ∞)` that is both order
bounded and order to norm bounded. -/
theorem exists_discontinuous_zeroConeOrder_lpInfty :
    ∃ T : ZeroConeOrder (lp (fun _ : ℕ ↦ ℝ) ∞) →ₗ[ℝ]
        ZeroConeOrder (lp (fun _ : ℕ ↦ ℝ) ∞),
      IsOrderBoundedOp T ∧ IsOrderToNormBoundedOp T ∧ ¬ Continuous T :=
  exists_discontinuous_zeroConeOrder not_finiteDimensional_lp_infty

/-- Concrete Banach witness: on `ℓ^∞` equipped with the Hamel-basis positive cone, the cone is
generating yet not closed, and there exists a positive, order to norm bounded, yet discontinuous
linear operator on it. -/
theorem exists_discontinuous_pos_hamelConeOrder_lpInfty :
    let b := Module.Free.chooseBasis ℝ (lp (fun _ : ℕ ↦ ℝ) ∞)
    IsGeneratingCone (HamelConeOrder b) ∧
      ¬ IsClosed {x : HamelConeOrder b | 0 ≤ x} ∧
      ∃ T : HamelConeOrder b →ₗ[ℝ] HamelConeOrder b,
        IsPositiveLinearMap T ∧ IsOrderToNormBoundedOp T ∧ ¬ Continuous T :=
  ⟨isGeneratingCone_hamelConeOrder _,
    not_isClosed_nonneg_hamelConeOrder not_finiteDimensional_lp_infty _,
    exists_discontinuous_pos_hamelConeOrder not_finiteDimensional_lp_infty _⟩

end ConeCounterexamples

/-! ### Collective Order Boundedness vs. Order Boundedness (`ℓ^∞` Counterexample) -/

section CollectiveVsOrderBounded

/-- Any subset `A ⊆ ℒ(X, Y)` that is order bounded in the operator order (`-T x ≤ S x ≤ T x` for
all `S ∈ A` and `0 ≤ x`) is collectively order bounded whenever `X` has a generating cone. -/
theorem isCollOrderBounded_of_bddAbove_op {X Y : Type*} [AddCommGroup X] [PartialOrder X]
    [IsOrderedAddMonoid X] [Module ℝ X] [AddCommGroup Y] [PartialOrder Y] [IsOrderedAddMonoid Y]
    [Module ℝ Y] [PosSMulMono ℝ Y] (hgen : IsGeneratingCone X)
    {A : Set (X →ₗ[ℝ] Y)} {T : X →ₗ[ℝ] Y}
    (hA : ∀ S ∈ A, ∀ x : X, 0 ≤ x → -T x ≤ S x ∧ S x ≤ T x) :
    IsCollOrderBounded A := by
  rcases Set.eq_empty_or_nonempty A with rfl | ⟨S₀, hS₀⟩
  · exact fun _ _ ↦ ⟨0, 0, fun _ hS ↦ False.elim hS⟩
  rw [isCollOrderBounded_iff_forall_nonneg hgen]
  intro x hx
  have hT_nonneg : ∀ w : X, 0 ≤ w → 0 ≤ T w := fun w hw ↦ by
    obtain ⟨h1, h2⟩ := hA S₀ hS₀ w hw
    have h2T : 0 ≤ (2 : ℝ) • T w := by
      rw [two_smul]
      have hneg_le : -T w ≤ T w := h1.trans h2
      have hadd := add_le_add_left hneg_le (T w)
      rwa [neg_add_cancel] at hadd
    have hhalf := smul_le_smul_of_nonneg_left h2T (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹)
    rwa [smul_zero, inv_smul_smul₀ (by norm_num : (2 : ℝ) ≠ 0)] at hhalf
  refine ⟨-(T x), T x, fun S hS z hz ↦ ?_⟩
  obtain ⟨hSz_lo, hSz_hi⟩ := hA S hS z hz.1
  have hTxz : 0 ≤ T (x - z) := hT_nonneg (x - z) (sub_nonneg.mpr hz.2)
  rw [map_sub, sub_nonneg] at hTxz
  exact ⟨(neg_le_neg hTxz).trans hSz_lo, hSz_hi.trans hTxz⟩

/-- Coordinate evaluation `δ^n(x) = x_n` on `ℓ^∞`. -/
@[expose, nolint defsWithUnderscore]
def lpInftyEval (n : ℕ) : lp (fun _ : ℕ ↦ ℝ) ∞ →ₗ[ℝ] ℝ where
  toFun x := x n
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem lpInftyEval_def (n : ℕ) :
    lpInftyEval n =
      { toFun := fun x : lp (fun _ : ℕ ↦ ℝ) ∞ ↦ x n
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl } := rfl

@[simp, grind =]
theorem lpInftyEval_apply (n : ℕ) (x : lp (fun _ : ℕ ↦ ℝ) ∞) : lpInftyEval n x = x n := rfl

/-- The family `{δ^n : n ∈ ℕ}` of coordinate functionals on `ℓ^∞` is collectively order bounded. -/
theorem isCollOrderBounded_eval_lpInfty :
    IsCollOrderBounded (Set.range lpInftyEval) := fun a b ↦ by
  let M : ℝ := max ‖a‖ ‖b‖
  refine ⟨-M, M, fun T hT x hx ↦ ?_⟩
  obtain ⟨n, rfl⟩ := hT
  have ha_le : -M ≤ a n := by
    have hnorm : |a n| ≤ ‖a‖ := lp.norm_apply_le_norm ENNReal.top_ne_zero a n
    have h1 : -M ≤ -‖a‖ := neg_le_neg (le_max_left ‖a‖ ‖b‖)
    linarith [(abs_le.mp hnorm).1]
  have hb_le : b n ≤ M := by
    have hnorm : |b n| ≤ ‖b‖ := lp.norm_apply_le_norm ENNReal.top_ne_zero b n
    linarith [(abs_le.mp hnorm).2, le_max_right ‖a‖ ‖b‖]
  exact ⟨ha_le.trans (lp.le_def.mp hx.1 n), (lp.le_def.mp hx.2 n).trans hb_le⟩

/-- The family `{δ^n : n ∈ ℕ}` of coordinate functionals on `ℓ^∞` has no upper bound in
`(ℓ^∞)^~` (hence is not order bounded). -/
theorem not_bddAbove_eval_lpInfty :
    ¬ ∃ f : lp (fun _ : ℕ ↦ ℝ) ∞ →ₗ[ℝ] ℝ,
      ∀ n : ℕ, ∀ x : lp (fun _ : ℕ ↦ ℝ) ∞, 0 ≤ x → lpInftyEval n x ≤ f x := by
  rintro ⟨f, hf⟩
  let oneSeq : lp (fun _ : ℕ ↦ ℝ) ∞ :=
    ⟨fun _ ↦ (1 : ℝ), memℓp_infty ⟨1, by rintro _ ⟨_, rfl⟩; simp⟩⟩
  let singleOne : ℕ → lp (fun _ : ℕ ↦ ℝ) ∞ := fun k ↦ lp.single ∞ k (1 : ℝ)
  obtain ⟨N, hN⟩ := exists_nat_gt (f oneSeq)
  let s : lp (fun _ : ℕ ↦ ℝ) ∞ := ∑ k ∈ Finset.range N, singleOne k
  have hs_le : s ≤ oneSeq := by
    rw [lp.le_def]
    intro i
    have hsum_apply : ∀ (F : Finset ℕ),
        (∑ k ∈ F, singleOne k) i = ∑ k ∈ F, (singleOne k) i := by
      intro F
      induction F using Finset.induction_on with
      | empty => simp
      | insert a F ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        exact congrArg ((singleOne a) i + ·) ih
    change (∑ k ∈ Finset.range N, singleOne k) i ≤ (1 : ℝ)
    rw [hsum_apply]
    simp only [singleOne, lp.single_apply, Pi.single_apply]
    by_cases hmem : i ∈ Finset.range N
    · have heq : ∑ k ∈ Finset.range N, (if i = k then (1 : ℝ) else 0) = 1 := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro k _ hki
          simp [Ne.symm hki]
        · intro hi_not
          exact False.elim (hi_not hmem)
      linarith
    · have heq : ∑ k ∈ Finset.range N, (if i = k then (1 : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          have hne : i ≠ k := fun heq ↦ hmem (heq ▸ hk)
          simp [hne]
      linarith
  have hdiff_nonneg : 0 ≤ oneSeq - s := sub_nonneg.mpr hs_le
  have hf_s_le : f s ≤ f oneSeq := by
    have h0 := hf 0 (oneSeq - s) hdiff_nonneg
    have h0_val : (0 : ℝ) ≤ lpInftyEval 0 (oneSeq - s) := lp.le_def.mp hdiff_nonneg 0
    rw [map_sub, map_sub] at h0
    rw [map_sub] at h0_val
    linarith
  have hN_le_fs : (N : ℝ) ≤ f s := by
    dsimp only [s]
    rw [map_sum]
    have hterm : ∀ k ∈ Finset.range N, (1 : ℝ) ≤ f (singleOne k) := fun k _ ↦ by
      have hk := hf k (singleOne k) ((lp.single_nonneg_iff (p := ∞)).mpr zero_le_one)
      simpa [singleOne, lp.single_apply] using hk
    calc (N : ℝ) = ∑ _ ∈ Finset.range N, (1 : ℝ) := by simp
      _ ≤ ∑ k ∈ Finset.range N, f (singleOne k) := Finset.sum_le_sum hterm
  linarith

end CollectiveVsOrderBounded

end Papers.arxiv_2410_17030

end
