module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ola Shorinwa, Mac Schwager, "Distributed
   Quasi-Newton Method for Multi-Agent Optimization", arXiv:2402.06778,
   https://arxiv.org/abs/2402.06778. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_06778.ConstrainedKKT

/-!
# Projected Inverse-Hessian and KKT Lifting Bounds for EC-DQN

Coercivity, upper quadratic bounds, lifting constants, and kernel-projection
characterizations for the local KKT saddle-point solver in `arXiv:2402.06778v1`.
-/

namespace Papers.arxiv_2402_06778

open scoped InnerProductSpace Matrix

public section

section Helpers

private lemma toEuclideanLin_mul_apply {l m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix l m ℝ) (B : Matrix m n ℝ)
    (x : EuclideanSpace ℝ n) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) :=
  WithLp.ofLp_injective 2 (Matrix.mulVec_mulVec _ _ _).symm

private lemma toEuclideanLin_one_apply {n : Type*} [Fintype n] [DecidableEq n]
    (x : EuclideanSpace ℝ n) :
    (1 : Matrix n n ℝ).toEuclideanLin x = x :=
  WithLp.ofLp_injective 2 (Matrix.one_mulVec _)

private lemma toEuclideanLin_zero_apply {m n : Type*} [Fintype n] [DecidableEq n]
    (x : EuclideanSpace ℝ n) :
    (0 : Matrix m n ℝ).toEuclideanLin x = 0 := by
  rw [map_zero, LinearMap.zero_apply]

private lemma inner_toEuclideanLin_eq {κ μ : Type*} [Fintype κ] [Fintype μ]
    [DecidableEq κ] [DecidableEq μ] (A : Matrix μ κ ℝ) (β : EuclideanSpace ℝ μ)
    (x : EuclideanSpace ℝ κ) :
    ⟪β, A.toEuclideanLin x⟫_ℝ = ⟪Aᵀ.toEuclideanLin β, x⟫_ℝ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, star_trivial]
  change (A *ᵥ x.ofLp) ⬝ᵥ β.ofLp = x.ofLp ⬝ᵥ (Aᵀ *ᵥ β.ofLp)
  rw [dotProduct_comm _ β.ofLp, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    dotProduct_comm]

private lemma inner_transpose_toEuclideanLin_right {κ μ : Type*} [Fintype κ] [Fintype μ]
    [DecidableEq κ] [DecidableEq μ] (A : Matrix μ κ ℝ) (x : EuclideanSpace ℝ κ)
    (β : EuclideanSpace ℝ μ) :
    ⟪x, Aᵀ.toEuclideanLin β⟫_ℝ = ⟪A.toEuclideanLin x, β⟫_ℝ := by
  rw [real_inner_comm, ← inner_toEuclideanLin_eq, real_inner_comm]

private lemma hasSpectralBounds_cauchy_schwarz {κ : Type*} [Fintype κ] [DecidableEq κ]
    {C : Matrix κ κ ℝ} {μ γ : ℝ} (hC : HasSpectralBounds C μ γ)
    (x y : EuclideanSpace ℝ κ) :
    ⟪x, C.toEuclideanLin y⟫_ℝ ^ 2 ≤ ⟪x, C.toEuclideanLin x⟫_ℝ * ⟪y, C.toEuclideanLin y⟫_ℝ := by
  rw [hasSpectralBounds_iff] at hC
  have hsymm : C.IsSymm := hC.1
  have hselfAdj : ∀ a b : EuclideanSpace ℝ κ,
      ⟪a, C.toEuclideanLin b⟫_ℝ = ⟪C.toEuclideanLin a, b⟫_ℝ := fun a b ↦ by
    rw [inner_toEuclideanLin_eq, hsymm.eq, real_inner_comm]
  have hdisc : ∀ t : ℝ, 0 ≤ ⟪x, C.toEuclideanLin x⟫_ℝ + 2 * t * ⟪x, C.toEuclideanLin y⟫_ℝ +
      t ^ 2 * ⟪y, C.toEuclideanLin y⟫_ℝ := fun t ↦ by
    have hnn : 0 ≤ ⟪x + t • y, C.toEuclideanLin (x + t • y)⟫_ℝ :=
      le_trans (mul_nonneg hC.2.1.le (sq_nonneg _)) (hC.2.2.2 (x + t • y)).1
    have hexp : ⟪x + t • y, C.toEuclideanLin (x + t • y)⟫_ℝ =
        ⟪x, C.toEuclideanLin x⟫_ℝ + 2 * t * ⟪x, C.toEuclideanLin y⟫_ℝ +
          t ^ 2 * ⟪y, C.toEuclideanLin y⟫_ℝ := by
      rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right, inner_smul_left,
        inner_smul_right, inner_smul_left, inner_smul_right, hselfAdj y x,
        real_inner_comm (C.toEuclideanLin y) x]
      simp only [RCLike.conj_to_real]; ring
    linarith
  by_cases hy : ⟪y, C.toEuclideanLin y⟫_ℝ = 0
  · have hy0 : ⟪x, C.toEuclideanLin y⟫_ℝ = 0 := by
      by_contra hne
      have := hdisc (-(⟪x, C.toEuclideanLin x⟫_ℝ + 1) / (2 * ⟪x, C.toEuclideanLin y⟫_ℝ))
      rw [hy, mul_zero, add_zero] at this
      have hcalc : 2 * (-(⟪x, C.toEuclideanLin x⟫_ℝ + 1) / (2 * ⟪x, C.toEuclideanLin y⟫_ℝ)) *
          ⟪x, C.toEuclideanLin y⟫_ℝ = -(⟪x, C.toEuclideanLin x⟫_ℝ + 1) := by
        field_simp [hne]
      linarith
    rw [hy0, hy]; norm_num
  · have hmin := hdisc (-⟪x, C.toEuclideanLin y⟫_ℝ / ⟪y, C.toEuclideanLin y⟫_ℝ)
    have hcalc : ⟪x, C.toEuclideanLin x⟫_ℝ +
        2 * (-⟪x, C.toEuclideanLin y⟫_ℝ / ⟪y, C.toEuclideanLin y⟫_ℝ) * ⟪x, C.toEuclideanLin y⟫_ℝ +
        (-⟪x, C.toEuclideanLin y⟫_ℝ / ⟪y, C.toEuclideanLin y⟫_ℝ) ^ 2 *
          ⟪y, C.toEuclideanLin y⟫_ℝ =
        (⟪x, C.toEuclideanLin x⟫_ℝ * ⟪y, C.toEuclideanLin y⟫_ℝ -
          ⟪x, C.toEuclideanLin y⟫_ℝ ^ 2) / ⟪y, C.toEuclideanLin y⟫_ℝ := by
      field_simp [hy]; ring
    rw [hcalc] at hmin
    have hypos : 0 < ⟪y, C.toEuclideanLin y⟫_ℝ :=
      lt_of_le_of_ne (le_trans (mul_nonneg hC.2.1.le (sq_nonneg _)) (hC.2.2.2 y).1) (Ne.symm hy)
    linarith [(div_nonneg_iff.mp hmin).resolve_right (fun h ↦ by linarith [h.2])]

end Helpers


section LocalKKTSolverBounds

/-- Coercivity lower bound of `kktProjectedInv B A` on `ker(A)`:
`γB⁻¹ * ‖(LinearMap.ker A.toEuclideanLin).starProjection u‖² ≤ ⟪u, (kktProjectedInv B A) u⟫`. -/
theorem inner_kktProjectedInv_ge {κ μ : Type*} [Fintype κ] [Fintype μ]
    [DecidableEq κ] [DecidableEq μ]
    {B : Matrix κ κ ℝ} {μB γB : ℝ} (hB : HasSpectralBounds B μB γB)
    {A : Matrix μ κ ℝ} (hA : Function.Injective Aᵀ.mulVec) (u : EuclideanSpace ℝ κ) :
    γB⁻¹ * ‖(LinearMap.ker A.toEuclideanLin).starProjection u‖ ^ 2 ≤
      ⟪u, (kktProjectedInv B A).toEuclideanLin u⟫_ℝ := by
  let w : EuclideanSpace ℝ κ := (kktProjectedInv B A).toEuclideanLin u
  let uKer : EuclideanSpace ℝ κ := (LinearMap.ker A.toEuclideanLin).starProjection u
  have hAw : A.toEuclideanLin w = 0 := by
    change A.toEuclideanLin ((kktProjectedInv B A).toEuclideanLin u) = 0
    rw [← toEuclideanLin_mul_apply, mul_kktProjectedInv hB hA, toEuclideanLin_zero_apply]
  have hAuKer : A.toEuclideanLin uKer = 0 :=
    LinearMap.mem_ker.mp
      (Submodule.starProjection_apply_mem (LinearMap.ker A.toEuclideanLin) u)
  have hBw : B.toEuclideanLin w =
      u - Aᵀ.toEuclideanLin (((A * B⁻¹ * Aᵀ)⁻¹ * A * B⁻¹).toEuclideanLin u) :=
    kktProjectedInv_action_eq hB A u
  have hw_eq : ⟪w, B.toEuclideanLin w⟫_ℝ = ⟪u, w⟫_ℝ := by
    rw [hBw, inner_sub_right, inner_transpose_toEuclideanLin_right, hAw, inner_zero_left,
      sub_zero, real_inner_comm]
  have huKer_Bw : ⟪uKer, B.toEuclideanLin w⟫_ℝ = ⟪uKer, u⟫_ℝ := by
    rw [hBw, inner_sub_right, inner_transpose_toEuclideanLin_right, hAuKer, inner_zero_left,
      sub_zero]
  have huKer_u : ⟪uKer, u⟫_ℝ = ‖uKer‖ ^ 2 := by
    dsimp only [uKer]
    simpa only [RCLike.re_to_real, Submodule.starProjection_apply, Submodule.norm_coe] using
      Submodule.re_inner_starProjection_eq_normSq (K := LinearMap.ker A.toEuclideanLin) u
  have hBspec := (hasSpectralBounds_iff B μB γB).mp hB
  have hγ : 0 < γB := hBspec.2.1.trans_le hBspec.2.2.1
  change γB⁻¹ * ‖uKer‖ ^ 2 ≤ ⟪u, w⟫_ℝ
  by_cases h0 : uKer = 0
  · rw [h0, norm_zero, sq, mul_zero, mul_zero, ← hw_eq]
    exact le_trans (mul_nonneg hBspec.2.1.le (sq_nonneg _)) (hBspec.2.2.2 w).1
  · have hpos : 0 < ‖uKer‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr h0)
    have hcs := hasSpectralBounds_cauchy_schwarz hB uKer w
    rw [huKer_Bw, huKer_u, hw_eq] at hcs
    have huKer_ub : ⟪uKer, B.toEuclideanLin uKer⟫_ℝ ≤ γB * ‖uKer‖ ^ 2 := (hBspec.2.2.2 uKer).2
    have hw_nn : 0 ≤ ⟪u, w⟫_ℝ := by
      rw [← hw_eq]
      exact le_trans (mul_nonneg hBspec.2.1.le (sq_nonneg _)) (hBspec.2.2.2 w).1
    have hbound : (‖uKer‖ ^ 2) ^ 2 ≤ (γB * ‖uKer‖ ^ 2) * ⟪u, w⟫_ℝ :=
      hcs.trans (mul_le_mul_of_nonneg_right huKer_ub hw_nn)
    have hmul : ‖uKer‖ ^ 2 ≤ γB * ⟪u, w⟫_ℝ := by nlinarith
    rwa [inv_mul_eq_div, div_le_iff₀' hγ]

theorem inner_kktProjectedInv_ge_of_ker {κ μ : Type*} [Fintype κ] [Fintype μ]
    [DecidableEq κ] [DecidableEq μ]
    {B : Matrix κ κ ℝ} {μB γB : ℝ} (hB : HasSpectralBounds B μB γB)
    {A : Matrix μ κ ℝ} (hA : Function.Injective Aᵀ.mulVec)
    {u : EuclideanSpace ℝ κ} (hu : A.toEuclideanLin u = 0) :
    γB⁻¹ * ‖u‖ ^ 2 ≤ ⟪u, (kktProjectedInv B A).toEuclideanLin u⟫_ℝ := by
  have hproj : (LinearMap.ker A.toEuclideanLin).starProjection u = u :=
    Submodule.starProjection_eq_self_iff.mpr (LinearMap.mem_ker.mpr hu)
  simpa only [hproj] using inner_kktProjectedInv_ge hB hA u

theorem inner_kktProjectedInv_le {κ μ : Type*} [Fintype κ] [Fintype μ]
    [DecidableEq κ] [DecidableEq μ]
    {B : Matrix κ κ ℝ} {μB γB : ℝ} (hB : HasSpectralBounds B μB γB)
    {A : Matrix μ κ ℝ} (hA : Function.Injective Aᵀ.mulVec) (u : EuclideanSpace ℝ κ) :
    ⟪u, (kktProjectedInv B A).toEuclideanLin u⟫_ℝ ≤ μB⁻¹ * ‖u‖ ^ 2 := by
  calc ⟪u, (kktProjectedInv B A).toEuclideanLin u⟫_ℝ
      ≤ ‖u‖ * ‖(kktProjectedInv B A).toEuclideanLin u‖ := real_inner_le_norm _ _
    _ ≤ ‖u‖ * (μB⁻¹ * ‖u‖) :=
        mul_le_mul_of_nonneg_left (norm_kktProjectedInv_le hB hA u) (norm_nonneg _)
    _ = μB⁻¹ * ‖u‖ ^ 2 := by ring

/-- Uniform operator-norm bound constant `√(γB / μB) * ‖Aᵀ (A Aᵀ)⁻¹‖` for `kktLiftInv B A`,
independent of the local Hessian estimate `B` as long as `HasSpectralBounds B μB γB`. -/
noncomputable def kktLiftConstant {κ μ : Type*} [Fintype κ] [Fintype μ] [DecidableEq μ]
    (A : Matrix μ κ ℝ) (μB γB : ℝ) : ℝ :=
  Real.sqrt (γB / μB) * ‖(Aᵀ * (A * Aᵀ)⁻¹).toEuclideanLin.toContinuousLinearMap‖

theorem kktLiftConstant_def {κ μ : Type*} [Fintype κ] [Fintype μ] [DecidableEq μ]
    (A : Matrix μ κ ℝ) (μB γB : ℝ) :
    kktLiftConstant A μB γB =
      Real.sqrt (γB / μB) * ‖(Aᵀ * (A * Aᵀ)⁻¹).toEuclideanLin.toContinuousLinearMap‖ := (rfl)

theorem kktLiftConstant_nonneg {κ μ : Type*} [Fintype κ] [Fintype μ] [DecidableEq μ]
    (A : Matrix μ κ ℝ) (μB γB : ℝ) : 0 ≤ kktLiftConstant A μB γB :=
  mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)

/-- Operator-norm bound `‖(kktLiftInv B A) r‖ ≤ kktLiftConstant A μB γB * ‖r‖` uniform across all
Hessian estimates `B` satisfying `HasSpectralBounds B μB γB`. -/
theorem norm_kktLiftInv_le {κ μ : Type*} [Fintype κ] [Fintype μ]
    [DecidableEq κ] [DecidableEq μ]
    {B : Matrix κ κ ℝ} {μB γB : ℝ} (hB : HasSpectralBounds B μB γB)
    {A : Matrix μ κ ℝ} (hA : Function.Injective Aᵀ.mulVec) (r : EuclideanSpace ℝ μ) :
    ‖(kktLiftInv B A).toEuclideanLin r‖ ≤ kktLiftConstant A μB γB * ‖r‖ := by
  let s : EuclideanSpace ℝ κ := (kktLiftInv B A).toEuclideanLin r
  let s₀ : EuclideanSpace ℝ κ := (Aᵀ * (A * Aᵀ)⁻¹).toEuclideanLin r
  have hAAt : (A * Aᵀ).PosDef := by
    have hinj : Function.Injective (Matrix.vecMul · A) := by
      simpa only [← Matrix.mulVec_transpose] using hA
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.PosDef.mul_conjTranspose_self A hinj
  have hrightInv : A * (Aᵀ * (A * Aᵀ)⁻¹) = 1 := by
    rw [← Matrix.mul_assoc]
    exact Matrix.mul_nonsing_inv (A * Aᵀ) ((Matrix.isUnit_iff_isUnit_det _).mp hAAt.isUnit)
  have hAs : A.toEuclideanLin s = r := toEuclideanLin_kktLiftInv hB hA r
  have hAs₀ : A.toEuclideanLin s₀ = r := by
    dsimp only [s₀]
    rw [← toEuclideanLin_mul_apply, hrightInv, toEuclideanLin_one_apply]
  have hA_diff : A.toEuclideanLin (s - s₀) = 0 := by rw [map_sub, hAs, hAs₀, sub_self]
  have hBs : B.toEuclideanLin s = Aᵀ.toEuclideanLin ((A * B⁻¹ * Aᵀ)⁻¹.toEuclideanLin r) := by
    dsimp only [s]
    have hB_unit : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hB.posDef.isUnit
    rw [← toEuclideanLin_mul_apply, kktLiftInv_def, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hB_unit, Matrix.one_mul, toEuclideanLin_mul_apply]
  have horth : ⟪s - s₀, B.toEuclideanLin s⟫_ℝ = 0 := by
    rw [hBs, inner_transpose_toEuclideanLin_right, hA_diff, inner_zero_left]
  have hBspec := (hasSpectralBounds_iff B μB γB).mp hB
  have hselfAdj : ⟪s₀, B.toEuclideanLin s⟫_ℝ = ⟪s, B.toEuclideanLin s₀⟫_ℝ := by
    rw [inner_toEuclideanLin_eq, hBspec.1.eq, real_inner_comm]
  have hinner_eq : ⟪s, B.toEuclideanLin s⟫_ℝ = ⟪s₀, B.toEuclideanLin s⟫_ℝ := by
    rw [inner_sub_left] at horth
    linarith
  have hdiff_nn : 0 ≤ ⟪s - s₀, B.toEuclideanLin (s - s₀)⟫_ℝ :=
    le_trans (mul_nonneg hBspec.2.1.le (sq_nonneg _)) (hBspec.2.2.2 (s - s₀)).1
  have hexp : ⟪s - s₀, B.toEuclideanLin (s - s₀)⟫_ℝ =
      ⟪s, B.toEuclideanLin s⟫_ℝ - 2 * ⟪s₀, B.toEuclideanLin s⟫_ℝ +
        ⟪s₀, B.toEuclideanLin s₀⟫_ℝ := by
    rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, hselfAdj]
    ring
  have hs_le_s₀ : ⟪s, B.toEuclideanLin s⟫_ℝ ≤ ⟪s₀, B.toEuclideanLin s₀⟫_ℝ := by linarith
  have hs₀_norm : ‖s₀‖ ≤ ‖(Aᵀ * (A * Aᵀ)⁻¹).toEuclideanLin.toContinuousLinearMap‖ * ‖r‖ :=
    (Aᵀ * (A * Aᵀ)⁻¹).toEuclideanLin.toContinuousLinearMap.le_opNorm r
  have hμ : 0 < μB := hBspec.2.1
  have hγ : 0 < γB := hμ.trans_le hBspec.2.2.1
  have hsq : ‖s‖ ^ 2 ≤ (kktLiftConstant A μB γB * ‖r‖) ^ 2 := by
    calc ‖s‖ ^ 2 ≤ μB⁻¹ * ⟪s, B.toEuclideanLin s⟫_ℝ := by
          rw [inv_mul_eq_div, le_div_iff₀' hμ]; exact (hBspec.2.2.2 s).1
      _ ≤ μB⁻¹ * ⟪s₀, B.toEuclideanLin s₀⟫_ℝ :=
          mul_le_mul_of_nonneg_left hs_le_s₀ (inv_nonneg.mpr hμ.le)
      _ ≤ μB⁻¹ * (γB * ‖s₀‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (hBspec.2.2.2 s₀).2 (inv_nonneg.mpr hμ.le)
      _ = (γB / μB) * ‖s₀‖ ^ 2 := by ring
      _ ≤ (γB / μB) * (‖(Aᵀ * (A * Aᵀ)⁻¹).toEuclideanLin.toContinuousLinearMap‖ * ‖r‖) ^ 2 := by
          refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hs₀_norm 2)
            (div_nonneg hγ.le hμ.le)
      _ = (Real.sqrt (γB / μB)) ^ 2 *
            (‖(Aᵀ * (A * Aᵀ)⁻¹).toEuclideanLin.toContinuousLinearMap‖ * ‖r‖) ^ 2 := by
          rw [Real.sq_sqrt (div_nonneg hγ.le hμ.le)]
      _ = (kktLiftConstant A μB γB * ‖r‖) ^ 2 := by
          rw [kktLiftConstant_def]; ring
  nlinarith [norm_nonneg s, mul_nonneg (kktLiftConstant_nonneg A μB γB) (norm_nonneg r)]

theorem kerProjector_starProjection_eq_zero_iff {κ μ : Type*} [Fintype κ] [Fintype μ]
    [DecidableEq κ] [DecidableEq μ] (A : Matrix μ κ ℝ) (u : EuclideanSpace ℝ κ) :
    (LinearMap.ker A.toEuclideanLin).starProjection u = 0 ↔
      ∃ β : EuclideanSpace ℝ μ, u + Aᵀ.toEuclideanLin β = 0 := by
  constructor
  · intro hproj
    let V : Submodule ℝ (EuclideanSpace ℝ κ) := LinearMap.range Aᵀ.toEuclideanLin
    let r : EuclideanSpace ℝ κ := u - V.starProjection u
    have hr_ker : r ∈ LinearMap.ker A.toEuclideanLin := by
      rw [LinearMap.mem_ker]
      have hinner : ∀ β : EuclideanSpace ℝ μ, ⟪A.toEuclideanLin r, β⟫_ℝ = 0 := fun β ↦ by
        rw [← inner_transpose_toEuclideanLin_right]
        exact Submodule.starProjection_inner_eq_zero (K := V) u
          (Aᵀ.toEuclideanLin β) ⟨β, rfl⟩
      have hself := hinner (A.toEuclideanLin r)
      rwa [real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at hself
    have hu_orth : ⟪u, r⟫_ℝ = 0 := by
      have h1 := Submodule.starProjection_inner_eq_zero u r hr_ker
      rwa [hproj, sub_zero] at h1
    have hV_orth : ⟪V.starProjection u, r⟫_ℝ = 0 := by
      rw [real_inner_comm]
      exact Submodule.starProjection_inner_eq_zero u (V.starProjection u)
        (V.starProjection_apply_mem u)
    have hr0 : r = 0 := by
      have hnorm : ‖r‖ ^ 2 = 0 := by
        rw [← real_inner_self_eq_norm_sq]
        have heq : ⟪r, r⟫_ℝ = ⟪u, r⟫_ℝ - ⟪V.starProjection u, r⟫_ℝ := inner_sub_left _ _ _
        linarith
      rwa [sq_eq_zero_iff, norm_eq_zero] at hnorm
    have hu_mem : u ∈ V := by
      rw [show u = V.starProjection u from (sub_eq_zero.mp hr0)]
      exact V.starProjection_apply_mem u
    obtain ⟨q, hq⟩ := hu_mem
    exact ⟨-q, by rw [map_neg, hq, add_neg_cancel]⟩
  · rintro ⟨β, hβ⟩
    have hu : u = -Aᵀ.toEuclideanLin β := eq_neg_of_add_eq_zero_left hβ
    let K := LinearMap.ker A.toEuclideanLin
    let p := K.starProjection u
    have hp_ker : A.toEuclideanLin p = 0 := LinearMap.mem_ker.mp (K.starProjection_apply_mem u)
    have hup : ⟪u, p⟫_ℝ = 0 := by
      rw [hu, inner_neg_left, ← inner_toEuclideanLin_eq, hp_ker, inner_zero_right, neg_zero]
    have horth : ⟪u - p, p⟫_ℝ = 0 :=
      Submodule.starProjection_inner_eq_zero (K := K) u p (K.starProjection_apply_mem u)
    have hp_sq : ‖p‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq]
      have hsub : ⟪u - p, p⟫_ℝ = ⟪u, p⟫_ℝ - ⟪p, p⟫_ℝ := inner_sub_left _ _ _
      linarith
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hp_sq)

theorem exists_isConstrainedKKT_iff_kerProjection {ι κ μ : Type*} [Fintype ι] [Fintype κ]
    [Fintype μ] [DecidableEq κ] [DecidableEq μ]
    (g : ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ) (A : Matrix μ κ ℝ)
    (b : EuclideanSpace ℝ μ) (x : EuclideanSpace ℝ κ) :
    (∃ β : EuclideanSpace ℝ μ, IsConstrainedKKT g A b x β) ↔
      (LinearMap.ker A.toEuclideanLin).starProjection (∑ i : ι, g i x) = 0 ∧
        A.toEuclideanLin x = b := by
  simp only [isConstrainedKKT_iff, kerProjector_starProjection_eq_zero_iff]
  exact ⟨fun ⟨β, h1, h2⟩ ↦ ⟨⟨β, h1⟩, h2⟩, fun ⟨⟨β, h1⟩, h2⟩ ↦ ⟨β, h1, h2⟩⟩

theorem inner_kktProjectedInv_eq_zero_iff {κ μ : Type*} [Fintype κ] [Fintype μ]
    [DecidableEq κ] [DecidableEq μ]
    {B : Matrix κ κ ℝ} {μB γB : ℝ} (hB : HasSpectralBounds B μB γB)
    {A : Matrix μ κ ℝ} (hA : Function.Injective Aᵀ.mulVec) (u : EuclideanSpace ℝ κ) :
    ⟪u, (kktProjectedInv B A).toEuclideanLin u⟫_ℝ = 0 ↔
      (LinearMap.ker A.toEuclideanLin).starProjection u = 0 := by
  constructor
  · intro h0
    have hge := inner_kktProjectedInv_ge hB hA u
    rw [h0] at hge
    have hγ : 0 < γB := (hasSpectralBounds_iff B μB γB).mp hB |>.2.1.trans_le
      ((hasSpectralBounds_iff B μB γB).mp hB |>.2.2.1)
    have hγinv : 0 < γB⁻¹ := inv_pos.mpr hγ
    have hsq0 : ‖(LinearMap.ker A.toEuclideanLin).starProjection u‖ ^ 2 ≤ 0 :=
      nonpos_of_mul_nonpos_right hge hγinv
    have heq0 : ‖(LinearMap.ker A.toEuclideanLin).starProjection u‖ ^ 2 = 0 :=
      le_antisymm hsq0 (sq_nonneg _)
    rwa [sq_eq_zero_iff, norm_eq_zero] at heq0
  · intro hproj
    obtain ⟨β, hβ⟩ := (kerProjector_starProjection_eq_zero_iff A u).mp hproj
    have hu : u = Aᵀ.toEuclideanLin (-β) := by
      rw [map_neg]; exact eq_neg_of_add_eq_zero_left hβ
    rw [hu, toEuclideanLin_kktProjectedInv_transpose hB hA (-β), inner_zero_right]

end LocalKKTSolverBounds

end

end Papers.arxiv_2402_06778
