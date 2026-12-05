module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joyce Oliveira dos Santos, Francisco Márcio
   Barboza, "Noise Removal in One-Dimensional Signals using Iterative Shrinkage Total Variation
   Algorithm", arXiv:2410.08404, https://arxiv.org/abs/2410.08404. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.FenchelRockafellar
public import Mathlib.Analysis.Convex.Strong
public import Papers.arxiv_2410_08404.Defs

import PaperLib.Optimization.FirstOrder.ConvexGradient
import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Operator Norm Bounds, Well-Posedness, and Fenchel–Rockafellar Duality for 1D TV Denoising

This module establishes the variational foundations for one-dimensional total variation (TV)
denoising from `arXiv:2410.08404` (*"Noise Removal in One-Dimensional Signals using Iterative
Shrinkage Total Variation Algorithm"*):

1. **Operator norm bounds and sharpness**: universal bounds `‖diffOp N x‖ ^ 2 ≤ 4 * ‖x‖ ^ 2` and
   `‖diffAdjoint N z‖ ^ 2 ≤ 4 * ‖z‖ ^ 2` (so `‖diffOp N‖ ≤ 2` and `‖diffAdjoint N‖ ≤ 2`), together
   with sharpness showing that for every `C < 4` there exist `N ≥ 2` and nonzero vectors violating
   the `C`-bound.
2. **Primal well-posedness**: convexity and continuity of `discreteTV`, `2`-strong convexity and
   continuity of `tvDenoiseObj y lam` for `0 ≤ lam`, and existence and uniqueness of the primal
   minimizer.
3. **Dual box geometry**: nonemptiness, convexity, closedness, and compactness of `dualBox N lam`,
   plus properness, epigraph convexity, and lower semicontinuity of its extended-real indicator.
4. **Weak duality, KKT characterization, and strong duality**: exact primal–dual quadratic gap
   identity, weak duality, KKT equivalence, quadratic primal error bound
   `‖primalFromDual y z - xStar‖ ^ 2 ≤ 2 * (dualHalfObj y z - dualHalfObj y zStar)`, and
   zero-gap Fenchel–Rockafellar strong duality via `TauCeti.fenchel_rockafellar_duality_innerₗ`.

## Main declarations

- `Papers.arxiv_2410_08404.norm_diffOp_sq_le`,
  `Papers.arxiv_2410_08404.opNorm_diffOp_le_two`,
  `Papers.arxiv_2410_08404.opNorm_diffAdjoint_le_two`,
  `Papers.arxiv_2410_08404.exists_norm_diffOp_sq_gt`,
  `Papers.arxiv_2410_08404.exists_norm_diffAdjoint_sq_gt`.
- `Papers.arxiv_2410_08404.convexOn_discreteTV`,
  `Papers.arxiv_2410_08404.strongConvexOn_tvDenoiseObj`,
  `Papers.arxiv_2410_08404.existsUnique_isMinOn_tvDenoiseObj`.
- `Papers.arxiv_2410_08404.isExtendedBox_dualBox`,
  `Papers.arxiv_2410_08404.isCompact_dualBox`.
- `Papers.arxiv_2410_08404.tvDenoiseObj_sub_tvDualObj_eq`,
  `Papers.arxiv_2410_08404.tvDualObj_add_norm_sub_sq_le_tvDenoiseObj`,
  `Papers.arxiv_2410_08404.tvDenoiseObj_eq_tvDualObj_iff`,
  `Papers.arxiv_2410_08404.norm_primalFromDual_sub_sq_le_of_eq`,
  `Papers.arxiv_2410_08404.exists_mem_dualBox_tvDualObj_eq_tvDenoiseObj`.

## Source correspondence

Anchored to `templateArxiv.tex` (`arXiv:2410.08404`):

- `\label{Função Custo}` and `\label{FunçaoCustoSimplificad}` (§§2.2–2.3): primal TV objective
  well-posedness (`strongConvexOn_tvDenoiseObj`, `existsUnique_isMinOn_tvDenoiseObj`).
- `\label{algoritmoRecorte}` (§3, Algorithm 1): sharp spectral norm bound `‖D‖ ≤ 2`
  (`‖Dᵀ D‖ ≤ 4`, motivating `α = 4`), dual box compactness, primal–dual reconstruction
  `x = y - Dᵀ z`, and strong Fenchel–Rockafellar duality.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2410_08404

/-! ### 1. Operator norm bounds and sharpness for `diffOp` and `diffAdjoint` -/

section OperatorBounds

/-- Universal squared-norm bound `‖diffOp N x‖ ^ 2 ≤ 4 * ‖x‖ ^ 2` for every dimension `N`. -/
theorem norm_diffOp_sq_le (N : ℕ) (x : EuclideanSpace ℝ (Fin N)) :
    ‖diffOp N x‖ ^ 2 ≤ 4 * ‖x‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  cases N with
  | zero => simp
  | succ m =>
    have hstep : ∀ i : Fin m, diffOp (m + 1) x i ^ 2 ≤
        2 * (x (Fin.succ i) ^ 2 + x (Fin.castSucc i) ^ 2) := fun i ↦ by
      rw [diffOp_apply]
      have hsucc : (⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ : Fin (m + 1)) = i.succ := rfl
      have hcast :
          (⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le (m + 1) 1)⟩ : Fin (m + 1)) =
            i.castSucc :=
        rfl
      rw [hsucc, hcast]
      nlinarith [sq_nonneg (x i.succ + x i.castSucc)]
    have hsum1 : ∑ i : Fin m, x (Fin.succ i) ^ 2 ≤ ∑ j : Fin (m + 1), x j ^ 2 := by
      rw [Fin.sum_univ_succ]
      exact le_add_of_nonneg_left (sq_nonneg _)
    have hsum2 : ∑ i : Fin m, x (Fin.castSucc i) ^ 2 ≤ ∑ j : Fin (m + 1), x j ^ 2 := by
      rw [Fin.sum_univ_castSucc]
      exact le_add_of_nonneg_right (sq_nonneg _)
    calc
      ∑ i : Fin m, diffOp (m + 1) x i ^ 2
          ≤ ∑ i : Fin m, 2 * (x (Fin.succ i) ^ 2 + x (Fin.castSucc i) ^ 2) :=
        Finset.sum_le_sum fun i _ ↦ hstep i
      _ = 2 * ((∑ i : Fin m, x (Fin.succ i) ^ 2) + (∑ i : Fin m, x (Fin.castSucc i) ^ 2)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ 2 * ((∑ j : Fin (m + 1), x j ^ 2) + (∑ j : Fin (m + 1), x j ^ 2)) := by
        gcongr
      _ = 4 * ∑ j : Fin (m + 1), x j ^ 2 := by ring

/-- Universal norm bound `‖diffOp N x‖ ≤ 2 * ‖x‖`. -/
theorem norm_diffOp_le_two (N : ℕ) (x : EuclideanSpace ℝ (Fin N)) :
    ‖diffOp N x‖ ≤ 2 * ‖x‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  calc
    ‖diffOp N x‖ ^ 2 ≤ 4 * ‖x‖ ^ 2 := norm_diffOp_sq_le N x
    _ = (2 * ‖x‖) ^ 2 := by ring

/-- Universal operator norm bound `‖diffOp N‖ ≤ 2`. -/
theorem opNorm_diffOp_le_two (N : ℕ) : ‖diffOp N‖ ≤ 2 :=
  ContinuousLinearMap.opNorm_le_bound (diffOp N) zero_le_two (norm_diffOp_le_two N)

/-- Universal operator norm bound `‖diffAdjoint N‖ ≤ 2`. -/
theorem opNorm_diffAdjoint_le_two (N : ℕ) : ‖diffAdjoint N‖ ≤ 2 := by
  rw [diffAdjoint_def, LinearIsometryEquiv.norm_map]
  exact opNorm_diffOp_le_two N

/-- Universal norm bound `‖diffAdjoint N z‖ ≤ 2 * ‖z‖`. -/
theorem norm_diffAdjoint_le_two (N : ℕ) (z : EuclideanSpace ℝ (Fin (N - 1))) :
    ‖diffAdjoint N z‖ ≤ 2 * ‖z‖ :=
  ((diffAdjoint N).le_opNorm z).trans
    (mul_le_mul_of_nonneg_right (opNorm_diffAdjoint_le_two N) (norm_nonneg z))

/-- Universal squared-norm bound `‖diffAdjoint N z‖ ^ 2 ≤ 4 * ‖z‖ ^ 2`. -/
theorem norm_diffAdjoint_sq_le (N : ℕ) (z : EuclideanSpace ℝ (Fin (N - 1))) :
    ‖diffAdjoint N z‖ ^ 2 ≤ 4 * ‖z‖ ^ 2 := by
  calc
    ‖diffAdjoint N z‖ ^ 2 ≤ (2 * ‖z‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_diffAdjoint_le_two N z) 2
    _ = 4 * ‖z‖ ^ 2 := by ring

private lemma neg_one_pow_sq (k : ℕ) : ((-1 : ℝ) ^ k) ^ 2 = 1 := by
  rw [← pow_mul, mul_comm, pow_mul]
  simp

/-- **Sharpness of `4` for `diffOp`**: for every `C < 4`, there exist `N ≥ 2` and a nonzero vector
`x : ℝ^N` with `C * ‖x‖ ^ 2 < ‖diffOp N x‖ ^ 2`. -/
theorem exists_norm_diffOp_sq_gt {C : ℝ} (hC : C < 4) :
    ∃ N ≥ 2, ∃ x : EuclideanSpace ℝ (Fin N), x ≠ 0 ∧ C * ‖x‖ ^ 2 < ‖diffOp N x‖ ^ 2 := by
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (4 / (4 - C))
  let N : ℕ := N₀ + 2
  have hN2 : 2 ≤ N := by omega
  let x : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 (fun j : Fin N ↦ (-1 : ℝ) ^ j.val)
  have hx_ne : x ≠ 0 := by
    intro h0
    have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin N) ↦ v ⟨0, by omega⟩) h0
    simp [x] at hcoord
  have hx_sq : ‖x‖ ^ 2 = (N : ℝ) := by
    rw [EuclideanSpace.real_norm_sq_eq]
    have hterm : ∀ j : Fin N, x j ^ 2 = 1 := fun j ↦ by
      change ((-1 : ℝ) ^ j.val) ^ 2 = 1
      exact neg_one_pow_sq j.val
    simp [hterm]
  have hDx_sq : ‖diffOp N x‖ ^ 2 = 4 * ((N : ℝ) - 1) := by
    rw [EuclideanSpace.real_norm_sq_eq]
    have hterm : ∀ i : Fin (N - 1), diffOp N x i ^ 2 = 4 := fun i ↦ by
      rw [diffOp_apply]
      have hdiff :
          x ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ -
              x ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le N 1)⟩ =
            -2 * (-1 : ℝ) ^ i.val := by
        change (-1 : ℝ) ^ (i.val + 1) - (-1 : ℝ) ^ i.val = -2 * (-1 : ℝ) ^ i.val
        rw [pow_succ]
        ring
      rw [hdiff]
      calc
        (-2 * (-1 : ℝ) ^ i.val) ^ 2 = 4 * ((-1 : ℝ) ^ i.val) ^ 2 := by ring
        _ = 4 := by rw [neg_one_pow_sq, mul_one]
    rw [Finset.sum_congr rfl (fun i _ ↦ hterm i), Finset.sum_const, Finset.card_fin,
      nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one, mul_comm]
  have h4N : 4 < (4 - C) * (N : ℝ) := by
    have hN₀_lt : 4 / (4 - C) < (N : ℝ) := by
      have : (N₀ : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : N₀ ≤ N)
      linarith
    have h4N' := (div_lt_iff₀ (sub_pos.mpr hC)).mp hN₀_lt
    linarith
  refine ⟨N, hN2, x, hx_ne, ?_⟩
  rw [hx_sq, hDx_sq]
  linarith

/-- **Sharpness of `4` for `diffAdjoint`**: for every `C < 4`, there exist `N ≥ 2` and a nonzero
dual vector `z : ℝ^{N - 1}` with `C * ‖z‖ ^ 2 < ‖diffAdjoint N z‖ ^ 2`. -/
theorem exists_norm_diffAdjoint_sq_gt {C : ℝ} (hC : C < 4) :
    ∃ N ≥ 2, ∃ z : EuclideanSpace ℝ (Fin (N - 1)),
      z ≠ 0 ∧ C * ‖z‖ ^ 2 < ‖diffAdjoint N z‖ ^ 2 := by
  let C' : ℝ := max C 0
  have hC' : C' < 4 := max_lt hC (by norm_num)
  have hC'0 : 0 ≤ C' := le_max_right C 0
  obtain ⟨N, hN2, x, hx_ne, hx_gt⟩ := exists_norm_diffOp_sq_gt hC'
  refine ⟨N, hN2, ?_⟩
  by_contra hno
  push Not at hno
  have hbound : ∀ z : EuclideanSpace ℝ (Fin (N - 1)),
      ‖diffAdjoint N z‖ ≤ Real.sqrt C' * ‖z‖ := fun z ↦ by
    by_cases hz : z = 0
    · simp [hz]
    · have hle := (hno z hz).trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (sq_nonneg _))
      refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
      rwa [mul_pow, Real.sq_sqrt hC'0]
  have hop : ‖diffOp N‖ ≤ Real.sqrt C' := by
    rw [← LinearIsometryEquiv.norm_map (ContinuousLinearMap.adjoint (𝕜 := ℝ)) (diffOp N),
      ← diffAdjoint_def]
    exact ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) hbound
  have hsq_x : ‖diffOp N x‖ ^ 2 ≤ C' * ‖x‖ ^ 2 := by
    have hx := ((diffOp N).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right hop (norm_nonneg x))
    calc
      ‖diffOp N x‖ ^ 2 ≤ (Real.sqrt C' * ‖x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx 2
      _ = C' * ‖x‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt hC'0]
  linarith

end OperatorBounds

/-! ### 2. Convexity, strong convexity, continuity, and primal minimizer existence -/

section PrimalWellPosedness

/-- Convexity of `discreteTV` on `Set.univ`. -/
theorem convexOn_discreteTV (N : ℕ) :
    ConvexOn ℝ (Set.univ : Set (EuclideanSpace ℝ (Fin N))) discreteTV := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [discreteTV_def, map_add, map_smul]
  exact (Optimization.convexOn_weightedL1 zero_le_one).2
    (Set.mem_univ _) (Set.mem_univ _) ha hb hab

/-- Continuity of `discreteTV`. -/
@[continuity, fun_prop]
theorem continuous_discreteTV (N : ℕ) : Continuous (discreteTV (N := N)) := by
  rw [show (discreteTV (N := N)) = fun x ↦ Optimization.weightedL1 1 (diffOp N x) from
    funext discreteTV_def]
  exact (Optimization.continuous_weightedL1 1).comp (diffOp N).continuous

private lemma strongConvexOn_norm_sq_sub {N : ℕ} (y : EuclideanSpace ℝ (Fin N)) :
    StrongConvexOn (Set.univ : Set (EuclideanSpace ℝ (Fin N))) 2 (fun x ↦ ‖y - x‖ ^ 2) := by
  rw [strongConvexOn_iff_convex]
  have heq : (fun x : EuclideanSpace ℝ (Fin N) ↦ ‖y - x‖ ^ 2 - 2 / 2 * ‖x‖ ^ 2) =
      fun x ↦ ‖y‖ ^ 2 - 2 * ⟪y, x⟫_ℝ := by
    ext x
    rw [norm_sub_sq_real]
    ring
  rw [heq]
  refine ⟨convex_univ, fun x₁ _ x₂ _ a b _ _ hab ↦ ?_⟩
  simp only [smul_eq_mul, inner_add_right, real_inner_smul_right]
  nlinarith

/-- For `0 ≤ lam`, `tvDenoiseObj y lam` is `2`-strongly convex on `Set.univ`. -/
theorem strongConvexOn_tvDenoiseObj {N : ℕ} (y : EuclideanSpace ℝ (Fin N)) {lam : ℝ}
    (hlam : 0 ≤ lam) :
    StrongConvexOn (Set.univ : Set (EuclideanSpace ℝ (Fin N))) 2 (tvDenoiseObj y lam) := by
  rw [strongConvexOn_iff_convex]
  have h1 := strongConvexOn_iff_convex.mp (strongConvexOn_norm_sq_sub y)
  have h2 : ConvexOn ℝ (Set.univ : Set (EuclideanSpace ℝ (Fin N)))
      (fun x ↦ Optimization.weightedL1 lam (diffOp N x)) := by
    refine ⟨convex_univ, fun x₁ _ x₂ _ a b ha hb hab ↦ ?_⟩
    simp only [map_add, map_smul]
    exact (Optimization.convexOn_weightedL1 hlam).2
      (Set.mem_univ _) (Set.mem_univ _) ha hb hab
  have heq : (fun x ↦ tvDenoiseObj y lam x - 2 / 2 * ‖x‖ ^ 2) =
      (fun x ↦ ‖y - x‖ ^ 2 - 2 / 2 * ‖x‖ ^ 2) +
        (fun x ↦ Optimization.weightedL1 lam (diffOp N x)) := by
    ext x
    rw [Pi.add_apply, tvDenoiseObj_eq_add_weightedL1]
    ring
  rw [heq]
  exact h1.add h2

/-- For `0 ≤ lam`, `tvDenoiseObj y lam` is convex on `Set.univ`. -/
theorem convexOn_tvDenoiseObj {N : ℕ} (y : EuclideanSpace ℝ (Fin N)) {lam : ℝ} (hlam : 0 ≤ lam) :
    ConvexOn ℝ (Set.univ : Set (EuclideanSpace ℝ (Fin N))) (tvDenoiseObj y lam) :=
  (strongConvexOn_tvDenoiseObj y hlam).convexOn (fun _ ↦ by positivity)

/-- Continuity of `tvDenoiseObj y lam`. -/
@[continuity, fun_prop]
theorem continuous_tvDenoiseObj {N : ℕ} (y : EuclideanSpace ℝ (Fin N)) (lam : ℝ) :
    Continuous (tvDenoiseObj y lam) := by
  rw [show tvDenoiseObj y lam = fun x ↦ ‖y - x‖ ^ 2 + lam * discreteTV x from
    funext (tvDenoiseObj_def y lam)]
  exact ((continuous_const.sub continuous_id).norm.pow 2).add
    (continuous_const.mul (continuous_discreteTV N))

/-- **Existence and uniqueness of the primal 1D TV denoising minimizer** for every `y` and
`0 ≤ lam`. -/
theorem existsUnique_isMinOn_tvDenoiseObj {N : ℕ} (y : EuclideanSpace ℝ (Fin N)) {lam : ℝ}
    (hlam : 0 ≤ lam) :
    ∃! xStar : EuclideanSpace ℝ (Fin N), IsMinOn (tvDenoiseObj y lam) Set.univ xStar :=
  PaperLib.Optimization.FirstOrder.existsUnique_isMinOn_of_strongConvexOn two_pos
    (strongConvexOn_tvDenoiseObj y hlam)

end PrimalWellPosedness

/-! ### 3. Dual box geometry and extended-real indicator properties -/

section DualBoxGeometry

/-- For `0 ≤ lam`, the dual box bounds satisfy `BoxProjection.IsExtendedBox`. -/
theorem isExtendedBox_dualBox (N : ℕ) {lam : ℝ} (hlam : 0 ≤ lam) :
    BoxProjection.IsExtendedBox (fun _ : Fin (N - 1) ↦ ((-(lam / 2) : ℝ) : EReal))
      (fun _ : Fin (N - 1) ↦ ((lam / 2 : ℝ) : EReal)) :=
  fun _ ↦ ⟨EReal.coe_le_coe_iff.mpr (by linarith), EReal.coe_ne_top _, EReal.coe_ne_bot _⟩

/-- Nonemptiness of `dualBox N lam` for `0 ≤ lam`. -/
theorem nonempty_dualBox (N : ℕ) {lam : ℝ} (hlam : 0 ≤ lam) : (dualBox N lam).Nonempty :=
  ⟨0, zero_mem_dualBox hlam⟩

/-- Convexity of `dualBox N lam`. -/
theorem convex_dualBox (N : ℕ) (lam : ℝ) : Convex ℝ (dualBox N lam) := by
  rw [dualBox_def]
  exact BoxProjection.convex_extendedBox _ _

/-- Closedness of `dualBox N lam`. -/
theorem isClosed_dualBox (N : ℕ) (lam : ℝ) : IsClosed (dualBox N lam) := by
  rw [dualBox_def]
  exact BoxProjection.isClosed_extendedBox _ _

/-- Compactness of `dualBox N lam` in `EuclideanSpace ℝ (Fin (N - 1))`. -/
theorem isCompact_dualBox (N : ℕ) (lam : ℝ) : IsCompact (dualBox N lam) := by
  let R : ℝ := (max lam 0 / 2) * Real.sqrt ((N - 1 : ℕ) : ℝ)
  have hsub : dualBox N lam ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (N - 1))) R := by
    intro z hz
    rw [mem_dualBox_iff_abs_le] at hz
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [EuclideanSpace.real_norm_sq_eq]
    have hmax : ∀ i : Fin (N - 1), z i ^ 2 ≤ (max lam 0 / 2) ^ 2 := fun i ↦ by
      rw [← sq_abs (z i)]
      exact pow_le_pow_left₀ (abs_nonneg _) ((hz i).trans (by gcongr; exact le_max_left lam 0)) 2
    calc
      ∑ i : Fin (N - 1), z i ^ 2 ≤ ∑ _i : Fin (N - 1), (max lam 0 / 2) ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ hmax i
      _ = (max lam 0 / 2) ^ 2 * ((N - 1 : ℕ) : ℝ) := by simp [mul_comm]
      _ = R ^ 2 := by
        dsimp only [R]
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  exact (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (N - 1))) R).of_isClosed_subset
    (isClosed_dualBox N lam) hsub

/-- Properness of `TauCeti.erealIndicator (dualBox N lam)` for `0 ≤ lam`. -/
theorem isProper_erealIndicator_dualBox {N : ℕ} {lam : ℝ} (hlam : 0 ≤ lam) :
    TauCeti.IsProper (TauCeti.erealIndicator (dualBox N lam)) :=
  TauCeti.isProper_erealIndicator_iff.mpr (nonempty_dualBox N hlam)

/-- Convexity of the real epigraph of `TauCeti.erealIndicator (dualBox N lam)`. -/
theorem convex_epigraph_erealIndicator_dualBox (N : ℕ) (lam : ℝ) :
    Convex ℝ
      {p : EuclideanSpace ℝ (Fin (N - 1)) × ℝ |
        TauCeti.erealIndicator (dualBox N lam) p.1 ≤ p.2} :=
  TauCeti.convex_epigraph_erealIndicator_iff.mpr (convex_dualBox N lam)

/-- Lower semicontinuity of `TauCeti.erealIndicator (dualBox N lam)`. -/
theorem lowerSemicontinuous_erealIndicator_dualBox (N : ℕ) (lam : ℝ) :
    LowerSemicontinuous (TauCeti.erealIndicator (dualBox N lam)) :=
  TauCeti.lowerSemicontinuous_erealIndicator_iff.mpr (isClosed_dualBox N lam)

end DualBoxGeometry

/-! ### 4. Weak duality, KKT characterization, and Fenchel–Rockafellar strong duality -/

section WeakAndStrongDuality

/-- Dual-box Hölder inequality `2 * ⟪diffOp N x, z⟫_ℝ ≤ lam * discreteTV x`. -/
theorem two_mul_inner_diffOp_le_mul_discreteTV {N : ℕ} {lam : ℝ}
    (x : EuclideanSpace ℝ (Fin N)) {z : EuclideanSpace ℝ (Fin (N - 1))}
    (hz : z ∈ dualBox N lam) :
    2 * ⟪diffOp N x, z⟫_ℝ ≤ lam * discreteTV x := by
  rw [mem_dualBox_iff_abs_le] at hz
  rw [PiLp.inner_apply, discreteTV_eq_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [RCLike.inner_apply, conj_trivial, diffOp_apply]
  have h1 : z i * (x ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ -
      x ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le N 1)⟩) ≤
      |x ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ -
        x ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le N 1)⟩| * |z i| := by
    rw [mul_comm]
    exact (le_abs_self _).trans_eq (abs_mul _ _)
  have h2 : |x ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ -
      x ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le N 1)⟩| * |z i| ≤
      |x ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ -
        x ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le N 1)⟩| * (lam / 2) :=
    mul_le_mul_of_nonneg_left (hz i) (abs_nonneg _)
  linarith

/-- Exact primal–dual identity holding unconditionally for all `x`, `y`, `lam`, and `z`. -/
theorem tvDenoiseObj_sub_tvDualObj_eq {N : ℕ} (y x : EuclideanSpace ℝ (Fin N)) (lam : ℝ)
    (z : EuclideanSpace ℝ (Fin (N - 1))) :
    tvDenoiseObj y lam x - tvDualObj y z =
      ‖x - primalFromDual y z‖ ^ 2 + (lam * discreteTV x - 2 * ⟪diffOp N x, z⟫_ℝ) := by
  rw [tvDenoiseObj_def, tvDualObj_def, primalFromDual_def]
  have h1 : ‖y - x‖ ^ 2 = ‖y‖ ^ 2 - 2 * ⟪y, x⟫_ℝ + ‖x‖ ^ 2 := norm_sub_sq_real y x
  have h2 : ‖x - (y - diffAdjoint N z)‖ ^ 2 =
      ‖x‖ ^ 2 - 2 * ⟪x, y - diffAdjoint N z⟫_ℝ + ‖y - diffAdjoint N z‖ ^ 2 :=
    norm_sub_sq_real x (y - diffAdjoint N z)
  have hinner : ⟪x, y - diffAdjoint N z⟫_ℝ = ⟪y, x⟫_ℝ - ⟪diffOp N x, z⟫_ℝ := by
    rw [inner_sub_right, real_inner_comm x y, inner_diffOp_eq_diffAdjoint]
  rw [h1, h2, hinner]
  ring

/-- **Stronger weak duality inequality**: for `z ∈ dualBox N lam`,
`tvDualObj y z + ‖x - primalFromDual y z‖ ^ 2 ≤ tvDenoiseObj y lam x`. -/
theorem tvDualObj_add_norm_sub_sq_le_tvDenoiseObj {N : ℕ} {lam : ℝ}
    (y x : EuclideanSpace ℝ (Fin N)) {z : EuclideanSpace ℝ (Fin (N - 1))}
    (hz : z ∈ dualBox N lam) :
    tvDualObj y z + ‖x - primalFromDual y z‖ ^ 2 ≤ tvDenoiseObj y lam x := by
  have hid := tvDenoiseObj_sub_tvDualObj_eq y x lam z
  have hgap := two_mul_inner_diffOp_le_mul_discreteTV x hz
  linarith

/-- **Weak duality**: for `z ∈ dualBox N lam`, `tvDualObj y z ≤ tvDenoiseObj y lam x`. -/
theorem tvDualObj_le_tvDenoiseObj {N : ℕ} {lam : ℝ} (y x : EuclideanSpace ℝ (Fin N))
    {z : EuclideanSpace ℝ (Fin (N - 1))} (hz : z ∈ dualBox N lam) :
    tvDualObj y z ≤ tvDenoiseObj y lam x :=
  (le_add_of_nonneg_right (sq_nonneg _)).trans
    (tvDualObj_add_norm_sub_sq_le_tvDenoiseObj y x hz)

/-- **KKT optimality characterization**: for `z ∈ dualBox N lam`, zero duality gap
`tvDenoiseObj y lam x = tvDualObj y z` holds if and only if `x = primalFromDual y z` and `z`
attains the signed boundary conditions at active differences of `diffOp N x`. -/
theorem tvDenoiseObj_eq_tvDualObj_iff {N : ℕ} {lam : ℝ} (y x : EuclideanSpace ℝ (Fin N))
    {z : EuclideanSpace ℝ (Fin (N - 1))} (hz : z ∈ dualBox N lam) :
    tvDenoiseObj y lam x = tvDualObj y z ↔
      x = primalFromDual y z ∧
        ∀ i : Fin (N - 1),
          (0 < diffOp N x i → z i = lam / 2) ∧ (diffOp N x i < 0 → z i = -(lam / 2)) := by
  have hbox := mem_dualBox_iff_abs_le.mp hz
  constructor
  · intro heq
    have hid := tvDenoiseObj_sub_tvDualObj_eq y x lam z
    have hgap := two_mul_inner_diffOp_le_mul_discreteTV x hz
    have hnorm0 : ‖x - primalFromDual y z‖ ^ 2 = 0 := by
      linarith [sq_nonneg ‖x - primalFromDual y z‖]
    have hx_eq : x = primalFromDual y z :=
      sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0))
    have hinner_eq : lam * discreteTV x - 2 * ⟪diffOp N x, z⟫_ℝ = 0 := by linarith
    have hsum_zero : ∑ i : Fin (N - 1),
        (lam * |diffOp N x i| - 2 * (z i * diffOp N x i)) = 0 := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have htv : lam * ∑ i : Fin (N - 1), |diffOp N x i| = lam * discreteTV x := by
        rw [discreteTV_def, Optimization.weightedL1_def, one_mul]
      have hin : 2 * ∑ i : Fin (N - 1), z i * diffOp N x i = 2 * ⟪diffOp N x, z⟫_ℝ := by
        rw [PiLp.inner_apply]
        simp only [RCLike.inner_apply, conj_trivial]
      rw [htv, hin, hinner_eq]
    have hterm_nn : ∀ i ∈ (Finset.univ : Finset (Fin (N - 1))),
        0 ≤ lam * |diffOp N x i| - 2 * (z i * diffOp N x i) := fun i _ ↦ by
      have h1 : z i * diffOp N x i ≤ |diffOp N x i| * |z i| := by
        rw [mul_comm]
        exact (le_abs_self _).trans_eq (abs_mul _ _)
      have h2 : |diffOp N x i| * |z i| ≤ |diffOp N x i| * (lam / 2) :=
        mul_le_mul_of_nonneg_left (hbox i) (abs_nonneg _)
      linarith
    have hzero_each :=
      (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hsum_zero
    refine ⟨hx_eq, fun i ↦ ?_⟩
    have hi := hzero_each i (Finset.mem_univ i)
    constructor
    · intro hpos
      rw [abs_of_pos hpos] at hi
      nlinarith
    · intro hneg
      rw [abs_of_neg hneg] at hi
      nlinarith
  · rintro ⟨hx_eq, hsign⟩
    have hsum_eq : lam * discreteTV x = 2 * ⟪diffOp N x, z⟫_ℝ := by
      rw [discreteTV_def, Optimization.weightedL1_def, one_mul, PiLp.inner_apply,
        Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [RCLike.inner_apply, conj_trivial]
      rcases lt_trichotomy (diffOp N x i) 0 with hneg | hzero | hpos
      · rw [abs_of_neg hneg, (hsign i).2 hneg]
        ring
      · simp [hzero]
      · rw [abs_of_pos hpos, (hsign i).1 hpos]
        ring
    have hid := tvDenoiseObj_sub_tvDualObj_eq y x lam z
    rw [hsum_eq, sub_self, hx_eq, sub_self, norm_zero, zero_pow two_ne_zero, add_zero] at hid
    rw [hx_eq, sub_eq_zero.mp hid]

/-- **Quadratic primal error bound from zero-gap dual point**: if `z ∈ dualBox N lam` and
`zStar` satisfies `tvDualObj y zStar = tvDenoiseObj y lam xStar`, then
`‖primalFromDual y z - xStar‖ ^ 2 ≤ 2 * (dualHalfObj y z - dualHalfObj y zStar)`. -/
theorem norm_primalFromDual_sub_sq_le_of_eq {N : ℕ} {lam : ℝ} {y xStar : EuclideanSpace ℝ (Fin N)}
    {zStar : EuclideanSpace ℝ (Fin (N - 1))}
    (hstrong : tvDualObj y zStar = tvDenoiseObj y lam xStar)
    {z : EuclideanSpace ℝ (Fin (N - 1))} (hz : z ∈ dualBox N lam) :
    ‖primalFromDual y z - xStar‖ ^ 2 ≤ 2 * (dualHalfObj y z - dualHalfObj y zStar) := by
  have hweak := tvDualObj_add_norm_sub_sq_le_tvDenoiseObj y xStar hz
  rw [← hstrong, tvDualObj_eq_norm_sq_sub_two_mul_dualHalfObj,
    tvDualObj_eq_norm_sq_sub_two_mul_dualHalfObj, norm_sub_rev] at hweak
  linarith

private lemma fenchelConjugate_norm_sq_sub {N : ℕ} (y u : EuclideanSpace ℝ (Fin N)) :
    TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin N)))
        (fun x ↦ ((‖y - x‖ ^ 2 : ℝ) : EReal)) u =
      ((⟪y, u⟫_ℝ + (1 / 4 : ℝ) * ‖u‖ ^ 2 : ℝ) : EReal) := by
  rw [TauCeti.fenchelConjugate_apply]
  refine le_antisymm ?_ ?_
  · refine iSup_le fun x ↦ ?_
    rw [innerₗ_apply_apply, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    have hsq : 0 ≤ ‖(x - y) - (1 / 2 : ℝ) • u‖ ^ 2 := sq_nonneg _
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg (by positivity),
      mul_pow] at hsq
    have hinner : ⟪x, u⟫_ℝ = ⟪y, u⟫_ℝ + ⟪x - y, u⟫_ℝ := by
      rw [inner_sub_left]
      ring
    have hnorm : ‖y - x‖ ^ 2 = ‖x - y‖ ^ 2 := by rw [norm_sub_rev]
    linarith
  · refine le_iSup_of_le (y + (1 / 2 : ℝ) • u) ?_
    rw [innerₗ_apply_apply, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    rw [sub_add_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow,
      inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    linarith

private lemma fenchelConjugate_weightedL1_eq_zero_of_ne_top {M : ℕ} {lam : ℝ}
    {v : EuclideanSpace ℝ (Fin M)}
    (hv : TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin M)))
      (fun w ↦ (Optimization.weightedL1 lam w : EReal)) v ≠ ⊤) :
    (∀ i : Fin M, |v i| ≤ lam) ∧
      TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin M)))
        (fun w ↦ (Optimization.weightedL1 lam w : EReal)) v = 0 := by
  have hbound : ∀ i : Fin M, |v i| ≤ lam := by
    by_contra hnot
    push Not at hnot
    obtain ⟨i₀, hi₀⟩ := hnot
    have hgap : 0 < |v i₀| - lam := sub_pos.mpr hi₀
    have hbot : TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin M)))
        (fun w ↦ (Optimization.weightedL1 lam w : EReal)) v ≠ ⊥ :=
      TauCeti.fenchelConjugate_ne_bot _ (x := 0)
        (EReal.coe_ne_top (Optimization.weightedL1 lam 0)) v
    let R : ℝ := (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin M)))
      (fun w ↦ (Optimization.weightedL1 lam w : EReal)) v).toReal
    let t : ℝ := (max R 0 + 1) / (|v i₀| - lam)
    have ht_pos : 0 < t := by positivity
    let s : ℝ := if 0 ≤ v i₀ then 1 else -1
    have hs_abs : |s| = 1 := by
      dsimp only [s]
      split_ifs <;> simp
    have hsv : s * v i₀ = |v i₀| := by
      dsimp only [s]
      split_ifs with hv0
      · rw [one_mul, abs_of_nonneg hv0]
      · rw [neg_one_mul, abs_of_neg (not_le.mp hv0)]
    let w : EuclideanSpace ℝ (Fin M) := (t * s) • EuclideanSpace.basisFun (Fin M) ℝ i₀
    have hw_eval : ∀ i : Fin M, w i = if i = i₀ then t * s else 0 := fun i ↦ by
      have he : ∀ j : Fin M,
          (EuclideanSpace.basisFun (Fin M) ℝ i₀) j = if j = i₀ then (1 : ℝ) else 0 := fun j ↦ by
        rw [← EuclideanSpace.basisFun_inner (Fin M) ℝ (EuclideanSpace.basisFun (Fin M) ℝ i₀) j]
        exact (EuclideanSpace.basisFun (Fin M) ℝ).inner_eq_ite j i₀
      change (t * s) * (EuclideanSpace.basisFun (Fin M) ℝ i₀) i = _
      rw [he]
      split_ifs <;> ring
    have hw_inner : ⟪w, v⟫_ℝ = t * |v i₀| := by
      rw [PiLp.inner_apply]
      simp only [RCLike.inner_apply, conj_trivial, hw_eval]
      rw [Finset.sum_eq_single i₀]
      · rw [ite_eq_left rfl, mul_left_comm, mul_comm (v i₀) s, hsv]
      · intro i _ hi
        simp [hi]
      · intro hi
        exact absurd (Finset.mem_univ i₀) hi
    have hw_l1 : Optimization.weightedL1 lam w = lam * t := by
      rw [Optimization.weightedL1_def]
      have hsum : ∑ i : Fin M, |w i| = t := by
        rw [Finset.sum_eq_single i₀]
        · simp [hw_eval, abs_mul, abs_of_pos ht_pos, hs_abs]
        · intro i _ hi
          simp [hw_eval, hi]
        · intro hi
          exact absurd (Finset.mem_univ i₀) hi
      rw [hsum]
    have hle := TauCeti.sub_le_fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin M)))
      (fun q ↦ (Optimization.weightedL1 lam q : EReal)) w v
    rw [innerₗ_apply_apply, ← EReal.coe_sub, ← EReal.coe_toReal hv hbot, EReal.coe_le_coe_iff]
      at hle
    have hdiff : ⟪w, v⟫_ℝ - Optimization.weightedL1 lam w = max R 0 + 1 := by
      rw [hw_inner, hw_l1]
      dsimp only [t]
      have hne : |v i₀| - lam ≠ 0 := hgap.ne'
      field_simp
    linarith [le_max_left R 0]
  refine ⟨hbound, le_antisymm ?_ ?_⟩
  · refine TauCeti.fenchelConjugate_le _ fun w ↦ ?_
    rw [innerₗ_apply_apply, ← EReal.coe_sub, ← EReal.coe_zero, EReal.coe_le_coe_iff, sub_nonpos,
      Optimization.weightedL1_def, PiLp.inner_apply, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [RCLike.inner_apply, conj_trivial]
    have h1 : v i * w i ≤ |w i| * |v i| := by
      rw [mul_comm]
      exact (le_abs_self _).trans_eq (abs_mul _ _)
    have h2 : |w i| * |v i| ≤ |w i| * lam := mul_le_mul_of_nonneg_left (hbound i) (abs_nonneg _)
    linarith
  · refine le_trans ?_ (TauCeti.sub_le_fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin M)))
      (fun q ↦ (Optimization.weightedL1 lam q : EReal)) 0 v)
    simp

/-- **Strong Fenchel–Rockafellar duality for 1D TV denoising**: for every `y : ℝ^N` and `0 ≤ lam`,
there exists a dual feasible vector `zStar ∈ dualBox N lam` satisfying
`tvDualObj y zStar = tvDenoiseObj y lam xStar` at the primal minimizer `xStar` (and hence
maximizing `tvDualObj y` on `dualBox N lam` with `xStar = primalFromDual y zStar`). -/
theorem exists_mem_dualBox_tvDualObj_eq_tvDenoiseObj {N : ℕ} (y : EuclideanSpace ℝ (Fin N))
    {lam : ℝ} (hlam : 0 ≤ lam) {xStar : EuclideanSpace ℝ (Fin N)}
    (hxStar : IsMinOn (tvDenoiseObj y lam) Set.univ xStar) :
    ∃ zStar ∈ dualBox N lam,
      tvDualObj y zStar = tvDenoiseObj y lam xStar ∧
      xStar = primalFromDual y zStar ∧
      IsMaxOn (tvDualObj y) (dualBox N lam) zStar := by
  let f : EuclideanSpace ℝ (Fin N) → EReal := fun x ↦ ((‖y - x‖ ^ 2 : ℝ) : EReal)
  let g : EuclideanSpace ℝ (Fin (N - 1)) → EReal :=
    fun w ↦ (Optimization.weightedL1 lam w : EReal)
  have hf_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin N) × ℝ | f p.1 ≤ p.2} := by
    change Convex ℝ {p : EuclideanSpace ℝ (Fin N) × ℝ | ((‖y - p.1‖ ^ 2 : ℝ) : EReal) ≤ p.2}
    simpa using (TauCeti.convexOn_iff_convex_epigraph_ite (Ω := Set.univ)
      (u := fun x : EuclideanSpace ℝ (Fin N) ↦ ‖y - x‖ ^ 2)).mp
      ((strongConvexOn_norm_sq_sub y).convexOn (fun _ ↦ by positivity))
  have hg_conv : Convex ℝ {q : EuclideanSpace ℝ (Fin (N - 1)) × ℝ | g q.1 ≤ q.2} :=
    Optimization.convex_epigraph_weightedL1_ereal hlam
  have hqual : ∃ x₀ : EuclideanSpace ℝ (Fin N), f x₀ ≠ ⊤ ∧ g (diffOp N x₀) ≠ ⊤ ∧
      ∃ M : ℝ, ∀ᶠ w in 𝓝 (diffOp N x₀), g w ≤ M := by
    refine ⟨0, EReal.coe_ne_top _, EReal.coe_ne_top _,
      Optimization.weightedL1 lam (diffOp N 0) + 1, ?_⟩
    have hcont : Continuous (fun w : EuclideanSpace ℝ (Fin (N - 1)) ↦
        Optimization.weightedL1 lam w) :=
      Optimization.continuous_weightedL1 lam
    refine ((hcont.tendsto (diffOp N 0)).eventually
      (isOpen_Iio.mem_nhds (lt_add_one (Optimization.weightedL1 lam (diffOp N 0))))).mono
      fun w hw ↦ ?_
    exact EReal.coe_le_coe_iff.mpr hw.le
  have hinf_eq : (⨅ x : EuclideanSpace ℝ (Fin N), (f x + g (diffOp N x))) =
      ((tvDenoiseObj y lam xStar : ℝ) : EReal) := by
    refine le_antisymm ?_ (le_iInf fun x ↦ ?_)
    · have hxle := iInf_le (fun x ↦ f x + g (diffOp N x)) xStar
      have hcoe : f xStar + g (diffOp N xStar) = ((tvDenoiseObj y lam xStar : ℝ) : EReal) := by
        dsimp only [f, g]
        rw [← EReal.coe_add, tvDenoiseObj_eq_add_weightedL1]
      exact hcoe ▸ hxle
    · dsimp only [f, g]
      rw [← EReal.coe_add, ← tvDenoiseObj_eq_add_weightedL1, EReal.coe_le_coe_iff]
      exact hxStar (Set.mem_univ x)
  have hμ_bot : (⨅ x : EuclideanSpace ℝ (Fin N), (f x + g (diffOp N x))) ≠ ⊥ := by
    rw [hinf_eq]
    exact EReal.coe_ne_bot _
  obtain ⟨_, ⟨wStar, hwf, hwg, hgap⟩, -⟩ :=
    TauCeti.fenchel_rockafellar_duality_innerₗ (diffOp N) hf_conv hg_conv
      (fun _ ↦ EReal.coe_ne_bot _) (fun _ ↦ EReal.coe_ne_bot _) hqual hμ_bot
  obtain ⟨hw_bound, hwg_zero⟩ := fenchelConjugate_weightedL1_eq_zero_of_ne_top hwg
  let zStar : EuclideanSpace ℝ (Fin (N - 1)) := -(1 / 2 : ℝ) • wStar
  have hw_eq : wStar = -((2 : ℝ) • zStar) := by
    dsimp only [zStar]
    module
  have hz_mem : zStar ∈ dualBox N lam := by
    rw [mem_dualBox_iff_abs_le]
    intro i
    have hvi : |(-wStar) i| ≤ lam := hw_bound i
    have hz_coord : zStar i = -(1 / 2 : ℝ) * wStar i := rfl
    rw [PiLp.neg_apply, abs_neg] at hvi
    rw [hz_coord, abs_mul, abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
    linarith
  have hconj_f : TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin N))) f
        (ContinuousLinearMap.adjoint (diffOp N) wStar) =
      ((‖y - diffAdjoint N zStar‖ ^ 2 - ‖y‖ ^ 2 : ℝ) : EReal) := by
    rw [fenchelConjugate_norm_sq_sub, EReal.coe_eq_coe_iff]
    rw [← diffAdjoint_def, hw_eq, map_neg, map_smul]
    have hnorm : ‖-((2 : ℝ) • diffAdjoint N zStar)‖ ^ 2 = 4 * ‖diffAdjoint N zStar‖ ^ 2 := by
      rw [norm_neg, norm_smul, Real.norm_of_nonneg zero_le_two, mul_pow]
      ring
    have hinner : ⟪y, -((2 : ℝ) • diffAdjoint N zStar)⟫_ℝ = -2 * ⟪y, diffAdjoint N zStar⟫_ℝ := by
      rw [inner_neg_right, real_inner_smul_right]
      ring
    rw [hnorm, hinner, norm_sub_sq_real]
    ring
  rw [hinf_eq, hconj_f, hwg_zero, sub_zero, ← EReal.coe_neg, EReal.coe_eq_coe_iff] at hgap
  have hstrong : tvDualObj y zStar = tvDenoiseObj y lam xStar := by
    rw [tvDualObj_def]
    linarith
  have hx_eq : xStar = primalFromDual y zStar :=
    ((tvDenoiseObj_eq_tvDualObj_iff y xStar hz_mem).mp hstrong.symm).1
  refine ⟨zStar, hz_mem, hstrong, hx_eq, fun z hz ↦ ?_⟩
  rw [hstrong]
  exact tvDualObj_le_tvDenoiseObj y xStar hz

end WeakAndStrongDuality

end Papers.arxiv_2410_08404
