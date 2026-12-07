module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martina Conte, Romina Travaglini, "A
   kinetic derivation of spatial distributed models for tumor-immune system interactions",
   arXiv:2410.17420 (v3), https://arxiv.org/abs/2410.17420, DOI:
   https://doi.org/10.1016/j.chaos.2025.116969. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Papers.arxiv_2410_17420.ProliferativeNonlinEquilibria
public import PaperLib.Analysis.ODE.PlanarEquilibrium
public import PaperLib.Analysis.ODE.FirstInstability
public import PaperLib.Analysis.Bifurcation.SimpleEigenvalue
public import PaperLib.Analysis.Bifurcation.CrandallRabinowitz

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import PaperLib.Analysis.ODE.CompactExit

/-!
# Proliferative Nonlinear Self-Diffusion System: Stability, Bifurcations, and Witnesses

Stability and bifurcation analysis of the homogeneous proliferative nonlinear self-diffusion
system (`Homo_2pop_Nonlin`) from Conte–Travaglini (`arXiv:2410.17420v3`): Jacobian matrix and
`C²` regularity, unconditional instability of `E₁` and `E₄`, stability and transcritical
bifurcation (`H = 1`) of `E₂`, stability and Hopf bifurcation (`B = B̄`) of `E₃` in the
`A = G, B = D` reduction, and parameter witnesses from Figures 2 and 3.
-/

public section

namespace Papers.arxiv_2410_17420

open Filter Matrix Polynomial Set Topology
open scoped ContDiff

/-! ### 1. Jacobian Matrix, Fréchet Derivative, and Characteristic Polynomial Bridge -/

/-- Jacobian matrix `𝒥(Y)` of `homoProlNonlinField p` at `Y = (Y₁, Y_N)`. -/
noncomputable def prolNonlinJacobian (p : ProlNonlinParams) (Y : ℝ × ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => Y.2 / (1 + p.P * Y.2) * (p.B * p.P * Y.2 - p.A) + 1
    | 0, 1 => Y.1 * (p.B - (p.A + p.B) / (1 + p.P * Y.2) ^ 2)
    | 1, 0 => -p.A * Y.2 / (1 + p.P * Y.2)
    | 1, 1 => p.D - (p.D + p.G + p.A * Y.1) / (1 + p.P * Y.2) ^ 2
theorem prolNonlinJacobian_def : prolNonlinJacobian = fun p Y ↦ Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => Y.2 / (1 + p.P * Y.2) * (p.B * p.P * Y.2 - p.A) + 1
    | 0, 1 => Y.1 * (p.B - (p.A + p.B) / (1 + p.P * Y.2) ^ 2)
    | 1, 0 => -p.A * Y.2 / (1 + p.P * Y.2)
    | 1, 1 => p.D - (p.D + p.G + p.A * Y.1) / (1 + p.P * Y.2) ^ 2 := by rfl
@[simp] theorem prolNonlinJacobian_apply_00 (p : ProlNonlinParams) (Y : ℝ × ℝ) :
    prolNonlinJacobian p Y 0 0 = Y.2 / (1 + p.P * Y.2) * (p.B * p.P * Y.2 - p.A) + 1 := by rfl
@[simp] theorem prolNonlinJacobian_apply_01 (p : ProlNonlinParams) (Y : ℝ × ℝ) :
    prolNonlinJacobian p Y 0 1 = Y.1 * (p.B - (p.A + p.B) / (1 + p.P * Y.2) ^ 2) := by rfl
@[simp] theorem prolNonlinJacobian_apply_10 (p : ProlNonlinParams) (Y : ℝ × ℝ) :
    prolNonlinJacobian p Y 1 0 = -p.A * Y.2 / (1 + p.P * Y.2) := by rfl
@[simp] theorem prolNonlinJacobian_apply_11 (p : ProlNonlinParams) (Y : ℝ × ℝ) :
    prolNonlinJacobian p Y 1 1 = p.D - (p.D + p.G + p.A * Y.1) / (1 + p.P * Y.2) ^ 2 := by rfl

/-- Wherever `1 + p.P * Y.2 ≠ 0`, `homoProlNonlinField p` is `C²` at `Y`. -/
theorem contDiffAt_homoProlNonlinField (p : ProlNonlinParams) {Y : ℝ × ℝ}
    (hden : 1 + p.P * Y.2 ≠ 0) : ContDiffAt ℝ 2 (homoProlNonlinField p) Y := by
  rw [homoProlNonlinField_def]
  have hd : ContDiffAt ℝ 2 (fun Z : ℝ × ℝ ↦ 1 + p.P * Z.2) Y :=
    contDiffAt_const.add (contDiffAt_const.mul contDiffAt_snd)
  exact ((((contDiffAt_fst.mul contDiffAt_snd).div hd hden).mul ((contDiffAt_const.mul
    contDiffAt_snd).sub contDiffAt_const)).add contDiffAt_fst).prodMk (((contDiffAt_snd.div
    hd hden).mul (((contDiffAt_const.mul contDiffAt_fst).add (contDiffAt_const.mul
    contDiffAt_snd)).sub contDiffAt_const)).add contDiffAt_const)

/-- Wherever `1 + p.P * Y.2 ≠ 0`, `homoProlNonlinField p` has Fréchet derivative
`ODE.prodMatrixCLM (prolNonlinJacobian p Y)` at `Y`. -/
theorem hasFDerivAt_homoProlNonlinField (p : ProlNonlinParams) {Y : ℝ × ℝ}
    (hden : 1 + p.P * Y.2 ≠ 0) :
    HasFDerivAt (homoProlNonlinField p) (ODE.prodMatrixCLM (prolNonlinJacobian p Y)) Y := by
  let L₁ := ContinuousLinearMap.fst ℝ ℝ ℝ; let L₂ := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hf : HasFDerivAt Prod.fst L₁ Y := hasFDerivAt_fst
  have hs : HasFDerivAt Prod.snd L₂ Y := hasFDerivAt_snd
  have hev : ∀ᶠ Z in 𝓝 Y, 1 + p.P * Z.2 ≠ 0 :=
    (continuousAt_const.add (continuousAt_const.mul continuousAt_snd)).eventually_ne hden
  have hq : HasFDerivAt (fun Z : ℝ × ℝ ↦ Z.2 / (1 + p.P * Z.2))
      ((1 / (1 + p.P * Y.2) ^ 2) • L₂) Y := (((hasDerivAt_id' Y.2).fun_div
    ((hasDerivAt_const Y.2 (1 : ℝ)).fun_add ((hasDerivAt_id' Y.2).const_mul p.P))
    hden).congr_deriv (by ring)).comp_hasFDerivAt Y hs
  have h1 : HasFDerivAt (fun Z : ℝ × ℝ ↦
        Z.1 * (p.B * Z.2 - (p.A + p.B) * (Z.2 / (1 + p.P * Z.2))) + Z.1)
      ((prolNonlinJacobian p Y 0 0) • L₁ + (prolNonlinJacobian p Y 0 1) • L₂) Y := by
    refine ((hf.fun_mul ((hs.const_mul p.B).fun_sub (hq.const_mul (p.A + p.B)))).fun_add
      hf).congr_fderiv ?_
    ext
    · have hden' : 1 + Y.2 * p.P ≠ 0 := by rwa [mul_comm]
      simp only [add_apply, ContinuousLinearMap.comp_apply, smul_apply, sub_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ContinuousLinearMap.inl_apply,
        L₁, L₂, smul_eq_mul, mul_zero, mul_one, sub_zero, add_zero, zero_add, one_div,
        prolNonlinJacobian_apply_00]
      field_simp [hden']; ring
    · simp only [add_apply, ContinuousLinearMap.comp_apply, smul_apply, sub_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ContinuousLinearMap.inr_apply,
        L₁, L₂, smul_eq_mul, mul_zero, mul_one, add_zero, zero_add,
        prolNonlinJacobian_apply_01, div_eq_mul_inv]
      ring
  have h2 : HasFDerivAt (fun Z : ℝ × ℝ ↦
        p.D * Z.2 - (p.D + p.G + p.A * Z.1) * (Z.2 / (1 + p.P * Z.2)) + p.H)
      ((prolNonlinJacobian p Y 1 0) • L₁ + (prolNonlinJacobian p Y 1 1) • L₂) Y := by
    refine (((hs.const_mul p.D).fun_sub ((((hasFDerivAt_const (p.D + p.G) Y).fun_add
      (hf.const_mul p.A)).fun_mul hq))).fun_add (hasFDerivAt_const p.H Y)).congr_fderiv ?_
    ext <;> dsimp only [L₁, L₂] <;> simp <;> ring
  rw [ODE.prodMatrixCLM_def]
  exact (h1.congr_of_eventuallyEq (hev.mono fun Z hZ ↦ by
    have hZ' : 1 + Z.2 * p.P ≠ 0 := by rwa [mul_comm]
    simp; field_simp [hZ']; ring)).prodMk (h2.congr_of_eventuallyEq (hev.mono fun Z hZ ↦ by
      have hZ' : 1 + Z.2 * p.P ≠ 0 := by rwa [mul_comm]
      simp; field_simp [hZ']; ring))

/-- Characteristic polynomial of `ODE.prodMatrixCLM M` equals `M.charpoly`. -/
theorem charpoly_prodMatrixCLM (M : Matrix (Fin 2) (Fin 2) ℝ) :
    ((ODE.prodMatrixCLM M : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)).charpoly =
      M.charpoly := by
  let b := Module.Basis.finTwoProd ℝ; rw [← LinearMap.charpoly_toMatrix _ b]; congr 1; ext i j
  fin_cases i <;> fin_cases j <;>
    simp [b, LinearMap.toMatrix_apply, Module.Basis.finTwoProd_zero, Module.Basis.finTwoProd_one]

private lemma aeval_diag11_of_zero01 (M : Matrix (Fin 2) (Fin 2) ℝ) (h01 : M 0 1 = 0) :
    aeval ((M 1 1 : ℝ) : ℂ) M.charpoly = 0 := by
  rw [Matrix.charpoly_fin_two]; simp only [map_add, map_sub, map_pow, map_mul, aeval_X, aeval_C,
    Matrix.trace_fin_two, Matrix.det_fin_two, h01, Complex.coe_algebraMap]; push_cast; ring

/-! ### 2. Unconditional Instability of the First Disease-Free Equilibrium `E₁` -/

private lemma quad_root_sq {a b c s x : ℝ} (ha : a ≠ 0) (hx : 2 * a * x = b + s)
    (hs : s ^ 2 = b ^ 2 - 4 * a * c) : a * x ^ 2 = b * x - c := by
  have h4 : 4 * a * (a * x ^ 2 - (b * x - c)) = (2 * a * x - b) ^ 2 - (b ^ 2 - 4 * a * c) := by
    ring
  rw [hx, add_sub_cancel_left, hs, sub_self] at h4
  linarith [(mul_eq_zero.mp h4).resolve_left (mul_ne_zero (by norm_num) ha)]

private lemma diag11_root_num {D G H P y t : ℝ} (h1 : 2 * D * P * y = G - H * P + t)
    (h2 : D * P * y ^ 2 = (G - H * P) * y - H) :
    D * (1 + P * y) ^ 2 - (D + G) = (1 + P * y) * t := by
  rw [show t = 2 * D * P * y - (G - H * P) by linarith]; linear_combination -P * h2

/-- At `E₁`, the `(0, 1)` Jacobian entry vanishes (lower triangular matrix). -/
theorem prolNonlinJacobian_E1_01 (p : ProlNonlinParams) :
    prolNonlinJacobian p (prolNonlinE1 p) 0 1 = 0 := by simp

/-- Exact `(1, 1)` Jacobian entry at `E₁`. -/
theorem prolNonlinJacobian_E1_11 (p : ProlNonlinParams) (hD : p.D ≤ nonlinDTilde p)
    (hden : 1 + p.P * (prolNonlinE1 p).2 ≠ 0) :
    prolNonlinJacobian p (prolNonlinE1 p) 1 1 =
      Real.sqrt ((p.G - p.H * p.P) ^ 2 - 4 * p.H * p.D * p.P) /
        (1 + p.P * (prolNonlinE1 p).2) := by
  have hH := p.H_pos; have hP := p.P_pos; have hD' := p.D_pos
  have hdisc : 0 ≤ (p.G - p.H * p.P) ^ 2 - 4 * p.H * p.D * p.P := by
    rw [nonlinDTilde_def, le_div_iff₀ (by positivity)] at hD; linarith
  set y := (prolNonlinE1 p).2; set s := Real.sqrt ((p.G - p.H * p.P) ^ 2 - 4 * p.H * p.D * p.P)
  have h1 : 2 * (p.D * p.P) * y = p.G - p.H * p.P + s := by
    dsimp [y]; rw [prolNonlinE1_snd, show 2 * (p.D * p.P) = 2 * p.D * p.P by ring,
      mul_div_cancel₀ _ (by positivity)]
  have hnum := diag11_root_num (t := s) (by dsimp [y]; linarith) (quad_root_sq (a := p.D * p.P)
    (b := p.G - p.H * p.P) (c := p.H) (mul_pos hD' hP).ne' h1 (by rw [Real.sq_sqrt hdisc]; ring))
  rw [prolNonlinJacobian_apply_11, prolNonlinE1_fst, mul_zero, add_zero,
    sub_div' (pow_ne_zero 2 hden)]
  exact (div_eq_div_iff (pow_ne_zero 2 hden) hden).mpr (by linear_combination (1 + p.P * y) * hnum)

/-- For `D < D̃` and `0 ≤ E₁.2`, `J(E₁)₁₁ > 0` and `E₁` is not Lyapunov stable. -/
theorem not_isLyapunovStable_E1_of_lt (p : ProlNonlinParams) (hD : p.D < nonlinDTilde p)
    (hy : 0 ≤ (prolNonlinE1 p).2) :
    0 < prolNonlinJacobian p (prolNonlinE1 p) 1 1 ∧
      ¬ ODE.IsLyapunovStable (homoProlNonlinField p) (prolNonlinE1 p) := by
  have hH := p.H_pos; have hP := p.P_pos
  have hden : 0 < 1 + p.P * (prolNonlinE1 p).2 := by nlinarith
  have hdisc : 0 < (p.G - p.H * p.P) ^ 2 - 4 * p.H * p.D * p.P := by
    rw [nonlinDTilde_def, lt_div_iff₀ (by positivity)] at hD; linarith
  have h11 : 0 < prolNonlinJacobian p (prolNonlinE1 p) 1 1 := by
    rw [prolNonlinJacobian_E1_11 p hD.le hden.ne']; exact div_pos (Real.sqrt_pos.mpr hdisc) hden
  refine ⟨h11, PaperLib.ODE.not_isLyapunovStable_of_contDiffAt_exists_re_pos ?_
    ((contDiffAt_homoProlNonlinField p hden.ne').of_le one_le_two)
    (hasFDerivAt_homoProlNonlinField p hden.ne')
    ⟨((prolNonlinJacobian p (prolNonlinE1 p) 1 1 : ℝ) : ℂ),
      by rw [charpoly_prodMatrixCLM]; exact aeval_diag11_of_zero01 _ (prolNonlinJacobian_E1_01 p),
      by rw [Complex.ofReal_re]; exact h11⟩⟩
  rw [show prolNonlinE1 p = (0, (prolNonlinE1 p).2) from Prod.ext (prolNonlinE1_fst p) rfl,
    homoProlNonlinField_diseaseFree_iff p hy]; exact ⟨hD.le, .inl rfl⟩

/-- On the degenerate boundary `D = D̃` (`H * P < G`), `E₁` remains nonlinearly unstable. -/
theorem not_isLyapunovStable_E1_of_eq (p : ProlNonlinParams) (hD : p.D = nonlinDTilde p)
    (hG : p.H * p.P < p.G) : ¬ ODE.IsLyapunovStable (homoProlNonlinField p) (prolNonlinE1 p) := by
  intro hstab; have hH := p.H_pos; have hP := p.P_pos; have hD' := p.D_pos
  have hdisc0 : (p.G - p.H * p.P) ^ 2 - 4 * p.H * p.D * p.P = 0 := by
    rw [hD, nonlinDTilde_def]; field_simp [hH.ne', hP.ne']; ring
  set y₀ := (prolNonlinE1 p).2
  have hy₀_eq : y₀ = (p.G - p.H * p.P) / (2 * p.D * p.P) := by
    dsimp [y₀]; rw [prolNonlinE1_snd, hdisc0, Real.sqrt_zero, add_zero]
  have hy₀_pos : 0 < y₀ := hy₀_eq ▸ div_pos (sub_pos.mpr hG) (by positivity)
  have hy₀_mul : 2 * p.D * p.P * y₀ = p.G - p.H * p.P := by
    rw [hy₀_eq, mul_div_cancel₀ _ (by positivity)]
  have hquad (y : ℝ) : p.D * p.P * y ^ 2 - (p.G - p.H * p.P) * y + p.H =
      p.D * p.P * (y - y₀) ^ 2 := by
    have h4 : 4 * p.D * p.P * (p.D * p.P * y ^ 2 - (p.G - p.H * p.P) * y + p.H -
        p.D * p.P * (y - y₀) ^ 2) = 0 := by
      linear_combination (2 * p.D * p.P * (2 * y - y₀) - (p.G - p.H * p.P)) * hy₀_mul - hdisc0
    linarith [(mul_eq_zero.mp h4).resolve_left (by positivity)]
  let ε : ℝ := (1 + p.P * y₀) / (2 * p.P)
  have hε : 0 < ε := div_pos (by nlinarith) (by positivity)
  obtain ⟨δ, hδ, hδ_stab⟩ := hstab.2 ε hε
  let s : ℝ := min (δ / 2) (ε / 2); have hs : 0 < s := lt_min (half_pos hδ) (half_pos hε)
  let x₀ : ℝ × ℝ := (0, y₀ + s)
  have hx₀_norm : ‖x₀ - prolNonlinE1 p‖ = s := by
    change max |x₀.1 - (prolNonlinE1 p).1| |x₀.2 - y₀| = s
    simp [x₀, abs_of_pos hs, max_eq_right hs.le]
  have hsub : ∀ Y ∈ Metric.closedBall (prolNonlinE1 p) ε, 0 < 1 + p.P * Y.2 := fun Y hY ↦ by
    have hlo : y₀ - ε ≤ Y.2 := by
      linarith [(abs_le.mp ((le_max_right _ _).trans (Metric.mem_closedBall.mp hY))).1]
    have hmul : p.P * ε = (1 + p.P * y₀) / 2 := by dsimp [ε]; field_simp [hP.ne']
    change 0 < 1 + p.P * Y.2; nlinarith [mul_le_mul_of_nonneg_left hlo hP.le]
  obtain ⟨x, hx_sol, hx_ball⟩ := ODE.exists_globalForwardODESol_of_compact_trap
    (isOpen_lt continuous_const (continuous_const.add (continuous_const.mul continuous_snd)))
    (fun _ hz ↦ let ⟨K, U, hU, hK⟩ := ((contDiffAt_homoProlNonlinField p (ne_of_gt hz)).of_le
      one_le_two).exists_lipschitzOnWith; ⟨K, U, nhdsWithin_le_nhds hU, hK⟩)
    (isCompact_closedBall _ _) hsub (Metric.mem_closedBall.mpr (by
      rw [dist_eq_norm, hx₀_norm]; exact (min_le_right _ _).trans (half_le_self hε.le)))
    fun T hT y hy t ht ↦ Metric.mem_closedBall.mpr (hδ_stab T hT y
      (by rw [hy.apply_zero]; exact hy.mono_domain (subset_univ _)) (by
        rw [hy.apply_zero, hx₀_norm]; exact (min_le_left _ _).trans_lt (half_lt_self hδ)) t ht).le
  have hbd : ∀ {t : ℝ}, 0 ≤ t → (x t).2 ≤ y₀ + ε := fun ht ↦ by
    linarith [(abs_le.mp ((le_max_right _ _).trans (Metric.mem_closedBall.mp (hx_ball _ ht)))).2]
  have hx_fst : ∀ t ≥ 0, (x t).1 = 0 := fst_eq_zero_of_isGlobalForwardODESol_of_denom_ne
    (hx_sol.apply_zero.symm ▸ hx_sol.mono_domain (subset_univ _))
    (by simp [hx_sol.apply_zero, x₀]) fun t ht ↦ (hx_sol.mem_domain ht).ne'
  have hy_deriv : ∀ t ≥ 0, HasDerivWithinAt (fun u ↦ (x u).2)
      (p.D * p.P * ((x t).2 - y₀) ^ 2 / (1 + p.P * (x t).2)) (Ici 0) t := fun t ht ↦ by
    refine ((hasFDerivAt_snd (𝕜 := ℝ)).comp_hasDerivWithinAt t
      (hx_sol.hasDerivWithinAt ht)).congr_deriv ?_
    have hden : 1 + p.P * (x t).2 ≠ 0 := (hx_sol.mem_domain ht).ne'
    dsimp only [ContinuousLinearMap.coe_snd']
    rw [homoProlNonlinField_apply, hx_fst t ht, zero_mul, zero_div, zero_mul, add_zero, mul_zero,
      zero_add, div_mul_eq_mul_div, div_add' _ _ _ hden, div_eq_div_iff hden hden]
    linear_combination (1 + p.P * (x t).2) * hquad (x t).2
  have hy_mono : MonotoneOn (fun u ↦ (x u).2) (Ici 0) := monotoneOn_of_hasDerivWithinAt_nonneg
    (convex_Ici 0) (continuous_snd.comp_continuousOn hx_sol.continuousOn)
    (fun t ht ↦ (hy_deriv t (interior_subset ht)).mono interior_subset) fun t ht ↦ div_nonneg
    (mul_nonneg (mul_nonneg hD'.le hP.le) (sq_nonneg _))
    (hx_sol.mem_domain (interior_subset ht)).le
  let c : ℝ := p.D * p.P * s ^ 2 / (1 + p.P * (y₀ + ε))
  have hc_pos : 0 < c := div_pos (mul_pos (mul_pos hD' hP) (sq_pos_of_pos hs)) (by nlinarith)
  have hz_mono : MonotoneOn (fun u ↦ (x u).2 - c * u) (Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) ((continuous_snd.comp_continuousOn
      hx_sol.continuousOn).sub (continuous_const.mul continuous_id).continuousOn)
      (fun t ht ↦ ((hy_deriv t (interior_subset ht)).sub
        ((hasDerivAt_id t).const_mul c).hasDerivWithinAt).mono interior_subset) fun t ht ↦ by
        have ht0 : 0 ≤ t := interior_subset ht
        have hlo : y₀ + s ≤ (x t).2 := by
          simpa [hx_sol.apply_zero, x₀] using hy_mono (le_rfl : (0 : ℝ) ∈ Ici 0) ht0 ht0
        have hhi := hbd ht0; have hden1 := hx_sol.mem_domain ht0
        have hsq' : s ^ 2 ≤ ((x t).2 - y₀) ^ 2 := by nlinarith
        have hge : c ≤ p.D * p.P * ((x t).2 - y₀) ^ 2 / (1 + p.P * (x t).2) := by
          dsimp [c]; gcongr
        linarith
  let T : ℝ := (ε + 1) / c; have hT : 0 ≤ T := by positivity
  have h1 : y₀ + s ≤ (x T).2 - c * T := by
    simpa [hx_sol.apply_zero, x₀] using hz_mono (le_rfl : (0 : ℝ) ∈ Ici 0) hT hT
  have h2 : c * T = ε + 1 := mul_div_cancel₀ _ hc_pos.ne'; have h3 := hbd hT; linarith

/-- Whenever `D ≤ D̃` and `H * P < G`, `E₁` is unstable (`¬ IsLyapunovStable`). -/
theorem not_isLyapunovStable_E1 (p : ProlNonlinParams) (hD : p.D ≤ nonlinDTilde p)
    (hG : p.H * p.P < p.G) : ¬ ODE.IsLyapunovStable (homoProlNonlinField p) (prolNonlinE1 p) := by
  have hD' := p.D_pos; have hP := p.P_pos
  have hy : 0 ≤ (prolNonlinE1 p).2 := by
    rw [prolNonlinE1_snd]
    exact div_nonneg (add_nonneg (sub_nonneg.mpr hG.le) (Real.sqrt_nonneg _)) (by positivity)
  rcases lt_or_eq_of_le hD with hlt | heq
  · exact (not_isLyapunovStable_E1_of_lt p hlt hy).2
  · exact not_isLyapunovStable_E1_of_eq p heq hG

/-! ### 3. General Coexistence Determinants & Unconditional Saddle Instability of `E₄` -/

private lemma prolNonlin_yn_pos (p : ProlNonlinParams) (hpA : p.P < p.A) :
    0 < prolNonlinYNMinus p ∧ prolNonlinYNMinus p ≤ prolNonlinYNPlus p := by
  have hB := p.B_pos; have hP := p.P_pos
  have hlt : Real.sqrt ((p.A - p.P) ^ 2 - 4 * p.B * p.P) < p.A - p.P :=
    (Real.sqrt_lt' (sub_pos.mpr hpA)).mpr (by nlinarith)
  rw [prolNonlinYNMinus_def, prolNonlinYNPlus_def]
  exact ⟨div_pos (sub_pos.mpr hlt) (by positivity), div_le_div_of_nonneg_right
    (by linarith [Real.sqrt_nonneg ((p.A - p.P) ^ 2 - 4 * p.B * p.P)]) (by positivity)⟩

private lemma prolNonlin_yn_quad (p : ProlNonlinParams) (hpB : p.B ≤ nonlinBTilde p) :
    let s := Real.sqrt ((p.A - p.P) ^ 2 - 4 * p.B * p.P)
    (2 * p.B * p.P * prolNonlinYNPlus p = p.A - p.P + s ∧
      p.B * p.P * prolNonlinYNPlus p ^ 2 = (p.A - p.P) * prolNonlinYNPlus p - 1) ∧
    (2 * p.B * p.P * prolNonlinYNMinus p = p.A - p.P - s ∧
      p.B * p.P * prolNonlinYNMinus p ^ 2 = (p.A - p.P) * prolNonlinYNMinus p - 1) := by
  intro s; have hB := p.B_pos; have hP := p.P_pos
  have hs : s ^ 2 = (p.A - p.P) ^ 2 - 4 * (p.B * p.P) * 1 := by
    rw [nonlinBTilde_def, le_div_iff₀ (by positivity)] at hpB
    rw [Real.sq_sqrt (by linarith)]; ring
  have hp : 2 * (p.B * p.P) * prolNonlinYNPlus p = p.A - p.P + s := by
    rw [prolNonlinYNPlus_def, show 2 * (p.B * p.P) = 2 * p.B * p.P by ring,
      mul_div_cancel₀ _ (by positivity)]
  have hm : 2 * (p.B * p.P) * prolNonlinYNMinus p = p.A - p.P + -s := by
    rw [prolNonlinYNMinus_def, show 2 * (p.B * p.P) = 2 * p.B * p.P by ring,
      mul_div_cancel₀ _ (by positivity)]; ring
  exact ⟨⟨by linarith, quad_root_sq (mul_pos hB hP).ne' hp hs⟩,
    ⟨by linarith, quad_root_sq (mul_pos hB hP).ne' hm (by rw [neg_sq]; exact hs)⟩⟩

/-- Along `Y_N ∈ {Y_N^+, Y_N^-}`, the `(0, 0)` entry of `prolNonlinJacobian` vanishes. -/
theorem prolNonlinJacobian_coexistence_00 (p : ProlNonlinParams) (hpB : p.B ≤ nonlinBTilde p)
    {YN : ℝ} (hYN : YN = prolNonlinYNPlus p ∨ YN = prolNonlinYNMinus p) (hden : 1 + p.P * YN ≠ 0) :
    YN / (1 + p.P * YN) * (p.B * p.P * YN - p.A) + 1 = 0 := by
  obtain ⟨⟨_, hp⟩, ⟨_, hm⟩⟩ := prolNonlin_yn_quad p hpB
  have hq : p.B * p.P * YN ^ 2 = (p.A - p.P) * YN - 1 := by rcases hYN with rfl | rfl <;> assumption
  rw [div_mul_eq_mul_div, div_add_one hden, div_eq_zero_iff]; left; linear_combination hq

/-- At `E₃`, `J(E₃)₀₀ = 0`. -/
theorem prolNonlinJacobian_E3_00 (p : ProlNonlinParams) (hpA : p.P < p.A)
    (hpB : p.B ≤ nonlinBTilde p) : prolNonlinJacobian p (prolNonlinE3 p) 0 0 = 0 := by
  have hpos := prolNonlin_yn_pos p hpA; rw [prolNonlinJacobian_apply_00, prolNonlinE3_snd]
  exact prolNonlinJacobian_coexistence_00 p hpB (.inl rfl) (by nlinarith [p.P_pos, hpos.1, hpos.2])

/-- At `E₄`, `J(E₄)₀₀ = 0`. -/
theorem prolNonlinJacobian_E4_00 (p : ProlNonlinParams) (hpA : p.P < p.A)
    (hpB : p.B ≤ nonlinBTilde p) : prolNonlinJacobian p (prolNonlinE4 p) 0 0 = 0 := by
  have hpos := prolNonlin_yn_pos p hpA; rw [prolNonlinJacobian_apply_00, prolNonlinE4_snd]
  exact prolNonlinJacobian_coexistence_00 p hpB (.inr rfl) (by nlinarith [p.P_pos, hpos.1])

private lemma prolNonlin_coex_det_aux {A B P x1 y t : ℝ} (hden : 1 + P * y ≠ 0)
    (h1 : 2 * B * P * y = A - P + t) (h2 : B * P * y ^ 2 = (A - P) * y - 1) :
    -(x1 * (B - (A + B) / (1 + P * y) ^ 2) * (-A * y / (1 + P * y))) =
      A * x1 * y * t / (1 + P * y) ^ 2 := by
  have hnum := diag11_root_num (D := B) (G := A) (H := 1) (P := P) (y := y) (t := t)
    (by rw [one_mul]; exact h1) (by rw [one_mul]; exact h2)
  have hsub : B - (A + B) / (1 + P * y) ^ 2 = t / (1 + P * y) := by
    rw [sub_div' (pow_ne_zero 2 hden), show B * (1 + P * y) ^ 2 - (A + B) =
      B * (1 + P * y) ^ 2 - (B + A) by ring, hnum]; field_simp [hden]
  rw [hsub]; simp only [div_eq_mul_inv, ← inv_pow]; ring

/-- Exact determinant formula for `J(E₃)`. -/
theorem prolNonlinJacobian_E3_det (p : ProlNonlinParams) (hpA : p.P < p.A)
    (hpB : p.B ≤ nonlinBTilde p) :
    (prolNonlinJacobian p (prolNonlinE3 p)).det =
      p.A * (prolNonlinE3 p).1 * prolNonlinYNPlus p *
        Real.sqrt ((p.A - p.P) ^ 2 - 4 * p.B * p.P) / (1 + p.P * prolNonlinYNPlus p) ^ 2 := by
  have hpos := prolNonlin_yn_pos p hpA; obtain ⟨⟨h1, h2⟩, -⟩ := prolNonlin_yn_quad p hpB
  rw [Matrix.det_fin_two, prolNonlinJacobian_E3_00 p hpA hpB, zero_mul, zero_sub,
    prolNonlinJacobian_apply_01, prolNonlinJacobian_apply_10, prolNonlinE3_snd]
  exact prolNonlin_coex_det_aux (by nlinarith [p.P_pos, hpos.1, hpos.2]) h1 h2

/-- Positivity of `det(J(E₃))` when `P < A`, `B < B̃`, and `0 < E₃.1`. -/
theorem prolNonlinJacobian_E3_det_pos (p : ProlNonlinParams) (hpA : p.P < p.A)
    (hpB : p.B < nonlinBTilde p) (hE3 : 0 < (prolNonlinE3 p).1) :
    0 < (prolNonlinJacobian p (prolNonlinE3 p)).det := by
  rw [prolNonlinJacobian_E3_det p hpA hpB.le]
  have hpos := prolNonlin_yn_pos p hpA; have hP := p.P_pos
  have hdisc : 0 < (p.A - p.P) ^ 2 - 4 * p.B * p.P := by
    rw [nonlinBTilde_def, lt_div_iff₀ (by positivity)] at hpB; linarith
  exact div_pos (mul_pos (mul_pos (mul_pos p.A_pos hE3) (hpos.1.trans_le hpos.2))
    (Real.sqrt_pos.mpr hdisc)) (sq_pos_of_pos (by nlinarith))

/-- Exact determinant formula for `J(E₄)`. -/
theorem prolNonlinJacobian_E4_det (p : ProlNonlinParams) (hpA : p.P < p.A)
    (hpB : p.B ≤ nonlinBTilde p) :
    (prolNonlinJacobian p (prolNonlinE4 p)).det =
      -p.A * (prolNonlinE4 p).1 * prolNonlinYNMinus p *
        Real.sqrt ((p.A - p.P) ^ 2 - 4 * p.B * p.P) / (1 + p.P * prolNonlinYNMinus p) ^ 2 := by
  have hpos := prolNonlin_yn_pos p hpA; obtain ⟨-, ⟨h1, h2⟩⟩ := prolNonlin_yn_quad p hpB
  rw [Matrix.det_fin_two, prolNonlinJacobian_E4_00 p hpA hpB, zero_mul, zero_sub,
    prolNonlinJacobian_apply_01, prolNonlinJacobian_apply_10, prolNonlinE4_snd]
  convert prolNonlin_coex_det_aux (by nlinarith [p.P_pos, hpos.1])
    (by linarith : 2 * p.B * p.P * prolNonlinYNMinus p =
      p.A - p.P + -Real.sqrt ((p.A - p.P) ^ 2 - 4 * p.B * p.P)) h2 using 1; ring

/-- Whenever `P < A`, `B < B̃`, and `0 < E₄.1`, `det(J(E₄)) < 0` and `E₄` is a saddle (unstable). -/
theorem not_isLyapunovStable_E4 (p : ProlNonlinParams) (hpA : p.P < p.A)
    (hpB : p.B < nonlinBTilde p) (hE4 : 0 < (prolNonlinE4 p).1) :
    (prolNonlinJacobian p (prolNonlinE4 p)).det < 0 ∧
      ¬ ODE.IsLyapunovStable (homoProlNonlinField p) (prolNonlinE4 p) := by
  have hpos := prolNonlin_yn_pos p hpA; have hP := p.P_pos
  have hden : 0 < 1 + p.P * (prolNonlinE4 p).2 := by rw [prolNonlinE4_snd]; nlinarith
  have hdisc : 0 < (p.A - p.P) ^ 2 - 4 * p.B * p.P := by
    rw [nonlinBTilde_def, lt_div_iff₀ (by positivity)] at hpB; linarith
  have hdet : (prolNonlinJacobian p (prolNonlinE4 p)).det < 0 := by
    rw [prolNonlinJacobian_E4_det p hpA hpB.le, neg_mul, neg_mul, neg_mul, neg_div]
    exact neg_neg_of_pos (div_pos (mul_pos (mul_pos (mul_pos p.A_pos hE4) hpos.1)
      (Real.sqrt_pos.mpr hdisc)) (sq_pos_of_pos (by rw [prolNonlinE4_snd] at hden; exact hden)))
  have hE4_eq : prolNonlinE4 p = ((prolNonlinE4 p).1, prolNonlinYNMinus p) :=
    Prod.ext rfl (prolNonlinE4_snd p)
  have hzero : homoProlNonlinField p (prolNonlinE4 p) = 0 := by
    rw [hE4_eq]; exact (homoProlNonlinField_coexistence_iff p hE4.ne' hpos.1.le).mpr
      ⟨hpB.le, hpA, .inr hE4_eq.symm⟩
  exact ⟨hdet, ODE.not_isLyapunovStable_of_contDiffAt_det_neg hzero
    ((contDiffAt_homoProlNonlinField p hden.ne').of_le one_le_two)
    (hasFDerivAt_homoProlNonlinField p hden.ne') hdet⟩

/-! ### 4. Diagonal Reduction `A = G, B = D`: Stability, Transcritical, and Hopf Bifurcations -/

/-- Hopf stability threshold `B̄ := (H / P) * (A - P)^2 / (H + 1)^2`. -/
noncomputable def nonlinBBar (p : ProlNonlinParams) : ℝ :=
  p.H / p.P * (p.A - p.P) ^ 2 / (p.H + 1) ^ 2
theorem nonlinBBar_def :
    nonlinBBar = fun p ↦ p.H / p.P * (p.A - p.P) ^ 2 / (p.H + 1) ^ 2 := by rfl
@[simp] theorem nonlinBBar_apply (p : ProlNonlinParams) :
    nonlinBBar p = p.H / p.P * (p.A - p.P) ^ 2 / (p.H + 1) ^ 2 := by rfl

/-- Whenever `P < A` and `H ≠ 1`, `B̄ < B̃`. -/
theorem nonlinBBar_lt_nonlinBTilde (p : ProlNonlinParams) (hpA : p.P < p.A) (hH : p.H ≠ 1) :
    nonlinBBar p < nonlinBTilde p := by
  have hH0 := p.H_pos; have hP := p.P_pos
  rw [nonlinBBar_apply, nonlinBTilde_def, ← sub_pos, show (p.A - p.P) ^ 2 / (4 * p.P) -
      p.H / p.P * (p.A - p.P) ^ 2 / (p.H + 1) ^ 2 =
    (p.A - p.P) ^ 2 * (p.H - 1) ^ 2 / (4 * p.P * (p.H + 1) ^ 2) by
      field_simp [hP.ne', (by positivity : p.H + 1 ≠ 0)]; ring]
  exact div_pos (mul_pos (sq_pos_of_pos (sub_pos.mpr hpA))
    (sq_pos_of_ne_zero (sub_ne_zero.mpr hH))) (by positivity)

/-- On the bifurcation boundary `A = G, H = 1`, `D̃ = B̃`. -/
theorem nonlinDTilde_eq_nonlinBTilde_of_G_eq_A_of_H_eq_one (p : ProlNonlinParams)
    (hAG : p.A = p.G) (hH : p.H = 1) : nonlinDTilde p = nonlinBTilde p := by
  rw [nonlinDTilde_def, nonlinBTilde_def, ← hAG, hH]; ring

private lemma prolNonlinE2_quad (p : ProlNonlinParams) (hD : p.D ≤ nonlinDTilde p) :
    let s := Real.sqrt ((p.G - p.H * p.P) ^ 2 - 4 * p.H * p.D * p.P)
    2 * p.D * p.P * (prolNonlinE2 p).2 = p.G - p.H * p.P - s ∧
    p.D * p.P * (prolNonlinE2 p).2 ^ 2 = (p.G - p.H * p.P) * (prolNonlinE2 p).2 - p.H := by
  intro s; have hH := p.H_pos; have hP := p.P_pos; have hD' := p.D_pos
  have hdisc : 0 ≤ (p.G - p.H * p.P) ^ 2 - 4 * p.H * p.D * p.P := by
    rw [nonlinDTilde_def, le_div_iff₀ (by positivity)] at hD; linarith
  have h1 : 2 * (p.D * p.P) * (prolNonlinE2 p).2 = p.G - p.H * p.P + -s := by
    rw [prolNonlinE2_snd, show 2 * (p.D * p.P) = 2 * p.D * p.P by ring,
      mul_div_cancel₀ _ (by positivity)]; ring
  exact ⟨by linarith,
    quad_root_sq (mul_pos hD' hP).ne' h1 (by rw [neg_sq, Real.sq_sqrt hdisc]; ring)⟩

/-- Under `A = G` and `B = D`, `J(E₂)₀₀ = 1 - H`. -/
theorem prolNonlinJacobian_E2_00_of_eq (p : ProlNonlinParams) (hAG : p.A = p.G)
    (hBD : p.B = p.D) (hD : p.D ≤ nonlinDTilde p) (hy : 0 ≤ (prolNonlinE2 p).2) :
    prolNonlinJacobian p (prolNonlinE2 p) 0 0 = 1 - p.H := by
  have hden : 1 + p.P * (prolNonlinE2 p).2 ≠ 0 := by nlinarith [p.P_pos, hy]
  rw [prolNonlinJacobian_apply_00, div_mul_eq_mul_div, div_add_one hden, div_eq_iff hden, hAG, hBD]
  linear_combination (prolNonlinE2_quad p hD).2

/-- Exact `(1, 1)` Jacobian entry at `E₂` for general parameters. -/
theorem prolNonlinJacobian_E2_11 (p : ProlNonlinParams) (hD : p.D ≤ nonlinDTilde p)
    (hy : 0 ≤ (prolNonlinE2 p).2) :
    prolNonlinJacobian p (prolNonlinE2 p) 1 1 =
      -Real.sqrt ((p.G - p.H * p.P) ^ 2 - 4 * p.H * p.D * p.P) /
        (1 + p.P * (prolNonlinE2 p).2) := by
  have hden : 1 + p.P * (prolNonlinE2 p).2 ≠ 0 := by nlinarith [p.P_pos, hy]
  obtain ⟨h1, h2⟩ := prolNonlinE2_quad p hD; set y := (prolNonlinE2 p).2
  set s := Real.sqrt ((p.G - p.H * p.P) ^ 2 - 4 * p.H * p.D * p.P)
  have hnum := diag11_root_num (t := -s) (by dsimp [y]; linarith) h2
  rw [prolNonlinJacobian_apply_11, prolNonlinE2_fst, mul_zero, add_zero,
    sub_div' (pow_ne_zero 2 hden)]
  exact (div_eq_div_iff (pow_ne_zero 2 hden) hden).mpr (by linear_combination (1 + p.P * y) * hnum)

private lemma prolNonlinE2_diag_data (p : ProlNonlinParams) (hAG : p.A = p.G)
    (hBD : p.B = p.D) (hD : p.D < nonlinDTilde p) (hG : p.H * p.P < p.G) :
    let M := prolNonlinJacobian p (prolNonlinE2 p)
    1 + p.P * (prolNonlinE2 p).2 ≠ 0 ∧ homoProlNonlinField p (prolNonlinE2 p) = 0 ∧
      M 0 0 = 1 - p.H ∧ M 0 1 = 0 ∧ M 1 1 < 0 := by
  have hH0 := p.H_pos; have hP := p.P_pos
  have hy := ((prolNonlinE1_E2_nonneg_iff p).mpr ⟨hD.le, hG⟩).2.2.2
  have hden : 0 < 1 + p.P * (prolNonlinE2 p).2 := by nlinarith
  have hdisc : 0 < (p.G - p.H * p.P) ^ 2 - 4 * p.H * p.D * p.P := by
    rw [nonlinDTilde_def, lt_div_iff₀ (by positivity)] at hD; linarith
  refine ⟨hden.ne', ((prolNonlinE1_E2_nonneg_iff p).mpr ⟨hD.le, hG⟩).2.1,
    prolNonlinJacobian_E2_00_of_eq p hAG hBD hD.le hy, by simp, ?_⟩
  rw [prolNonlinJacobian_E2_11 p hD.le hy]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos (Real.sqrt_pos.mpr hdisc)) hden

/-- Local asymptotic stability of `E₂` when `A = G, B = D`, `D < D̃`, `H * P < G`, and `1 < H`. -/
theorem isLocallyAsymptoticallyStable_E2 (p : ProlNonlinParams) (hAG : p.A = p.G)
    (hBD : p.B = p.D) (hD : p.D < nonlinDTilde p) (hG : p.H * p.P < p.G) (hH : 1 < p.H) :
    ODE.IsLocallyAsymptoticallyStable (homoProlNonlinField p) (prolNonlinE2 p) := by
  obtain ⟨hden, h0, h00, h01, h11⟩ := prolNonlinE2_diag_data p hAG hBD hD hG
  exact ODE.isLocallyAsymptoticallyStable_of_hasFDerivAt_hurwitz h0
    (hasFDerivAt_homoProlNonlinField p hden) (by rw [Matrix.trace_fin_two, h00]; linarith)
    (by rw [Matrix.det_fin_two, h00, h01, zero_mul, sub_zero]; nlinarith)

/-- Instability of `E₂` when `A = G, B = D`, `D < D̃`, `H * P < G`, and `H < 1`. -/
theorem not_isLyapunovStable_E2_of_lt_one (p : ProlNonlinParams) (hAG : p.A = p.G)
    (hBD : p.B = p.D) (hD : p.D < nonlinDTilde p) (hG : p.H * p.P < p.G) (hH : p.H < 1) :
    ¬ ODE.IsLyapunovStable (homoProlNonlinField p) (prolNonlinE2 p) := by
  obtain ⟨hden, h0, h00, h01, h11⟩ := prolNonlinE2_diag_data p hAG hBD hD hG
  exact ODE.not_isLyapunovStable_of_contDiffAt_det_neg h0 ((contDiffAt_homoProlNonlinField p
    hden).of_le one_le_two) (hasFDerivAt_homoProlNonlinField p hden)
    (by rw [Matrix.det_fin_two, h00, h01, zero_mul, sub_zero]; nlinarith)

/-- Diagonal-reduction (`A = G, B = D`) planar vector field parameterized by `H : ℝ`. -/
noncomputable def homoProlNonlinDiagField (A B P H : ℝ) (Y : ℝ × ℝ) : ℝ × ℝ :=
  (Y.1 * Y.2 / (1 + P * Y.2) * (B * P * Y.2 - A) + Y.1,
    Y.2 / (1 + P * Y.2) * (-A * Y.1 + B * P * Y.2 - A) + H)
theorem homoProlNonlinDiagField_def : homoProlNonlinDiagField = fun A B P H Y ↦
    (Y.1 * Y.2 / (1 + P * Y.2) * (B * P * Y.2 - A) + Y.1,
      Y.2 / (1 + P * Y.2) * (-A * Y.1 + B * P * Y.2 - A) + H) := by rfl
@[simp] theorem homoProlNonlinDiagField_apply (A B P H : ℝ) (Y : ℝ × ℝ) :
    homoProlNonlinDiagField A B P H Y = (Y.1 * Y.2 / (1 + P * Y.2) * (B * P * Y.2 - A) + Y.1,
      Y.2 / (1 + P * Y.2) * (-A * Y.1 + B * P * Y.2 - A) + H) := by rfl

/-- Disease-free equilibrium branch `E₂(H)` in the diagonal `A = G, B = D` reduction. -/
noncomputable def prolDiagE2Branch (A B P H : ℝ) : ℝ × ℝ :=
  (0, (A - H * P - Real.sqrt ((A - H * P) ^ 2 - 4 * H * B * P)) / (2 * B * P))
theorem prolDiagE2Branch_def : prolDiagE2Branch = fun A B P H ↦
    (0, (A - H * P - Real.sqrt ((A - H * P) ^ 2 - 4 * H * B * P)) / (2 * B * P)) := by rfl
@[simp] theorem prolDiagE2Branch_fst (A B P H : ℝ) : (prolDiagE2Branch A B P H).1 = 0 := by rfl
@[simp] theorem prolDiagE2Branch_snd (A B P H : ℝ) : (prolDiagE2Branch A B P H).2 =
    (A - H * P - Real.sqrt ((A - H * P) ^ 2 - 4 * H * B * P)) / (2 * B * P) := by rfl

private def diagParams {A B P H : ℝ} (hA : 0 < A) (hB : 0 < B) (hP : 0 < P) (hH : 0 < H) :
    ProlNonlinParams := ⟨A, B, B, A, H, P, hA, hB, hB, hA, hH, hP⟩

private lemma diag_near_one_props {A B P : ℝ} (hP : 0 < P) (hPA : P < A)
    (hBT : B < (A - P) ^ 2 / (4 * P)) :
    ∀ᶠ H in 𝓝 (1 : ℝ), 0 < H ∧ H * P < A ∧ 4 * H * B * P < (A - H * P) ^ 2 :=
  Eventually.and (Ioi_mem_nhds one_pos) ((ContinuousAt.eventually_lt (by fun_prop)
    continuousAt_const (by simpa using hPA)).and (ContinuousAt.eventually_lt (by fun_prop)
      (by fun_prop) (by rw [lt_div_iff₀ (by positivity)] at hBT; linarith)))

/-- Forward transcritical bifurcation of `E₂` at `H = 1`, witnessed by the crossing `E₄` branch. -/
theorem isBifurcationPointAlong_E2_at_one {A B P : ℝ} (hP : 0 < P) (hPA : P < A) (hB : 0 < B)
    (hBT : B < (A - P) ^ 2 / (4 * P)) :
    Bifurcation.IsBifurcationPointAlong
      (fun q : ℝ × (ℝ × ℝ) ↦ homoProlNonlinDiagField A B P q.1 q.2)
      (prolDiagE2Branch A B P) 1 := by
  have hA := hP.trans hPA; let p₁ := diagParams hA hB hP one_pos
  let YNm := prolNonlinYNMinus p₁; have hYNm_pos : 0 < YNm := (prolNonlin_yn_pos p₁ hPA).1
  let x : ℝ → ℝ × ℝ := fun H ↦ ((H - 1) * (1 + P * YNm) / (A * YNm), YNm)
  have hE2_1 : prolDiagE2Branch A B P 1 = (0, YNm) := by
    ext <;> simp [prolDiagE2Branch_def, YNm, prolNonlinYNMinus_def, p₁, diagParams]
  have hF0 : homoProlNonlinDiagField A B P 1 (prolDiagE2Branch A B P 1) = 0 := by
    have hD1 : p₁.D < nonlinDTilde p₁ := by rw [nonlinDTilde_def]; simpa [p₁, diagParams] using hBT
    have hE2 : prolNonlinE2 p₁ = prolDiagE2Branch A B P 1 := by
      ext <;> simp [prolNonlinE2_def, prolDiagE2Branch_def, p₁, diagParams]
    simpa [homoProlNonlinDiagField_apply, homoProlNonlinField_apply, p₁, diagParams, hE2] using
      ((prolNonlinE1_E2_nonneg_iff p₁).mpr ⟨hD1.le, by simpa [p₁, diagParams] using hPA⟩).2.1
  have hxc : ContinuousAt x 1 := (by fun_prop :
    ContinuousAt (fun H : ℝ ↦ (H - 1) * (1 + P * YNm) / (A * YNm)) 1).prodMk continuousAt_const
  refine Bifurcation.IsBifurcationPointAlong.of_curve hF0 continuousAt_id hxc rfl
    (by dsimp [x]; simp [hE2_1]) ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds one_pos), self_mem_nhdsWithin] with
    H hH hHne
  let pH := diagParams hA hB hP hH
  have hBT' : pH.B ≤ nonlinBTilde pH := by
    rw [nonlinBTilde_def]; simpa [pH, diagParams] using hBT.le
  obtain ⟨-, ⟨_, hsq⟩⟩ := prolNonlin_yn_quad pH hBT'
  have hYNm : prolNonlinYNMinus pH = YNm := by simp [YNm, prolNonlinYNMinus_def, pH, p₁, diagParams]
  have hE4 : prolNonlinE4 pH = x H := by
    ext
    · rw [prolNonlinE4_fst, hYNm]; rw [hYNm] at hsq; dsimp [pH, diagParams, x] at hsq ⊢
      rw [show B * P * YNm ^ 2 + (H * P - A) * YNm + H = (H - 1) * (1 + P * YNm) by
        linear_combination hsq]
    · rw [prolNonlinE4_snd, hYNm]
  have hxne : (x H).1 ≠ 0 := div_ne_zero (mul_ne_zero (sub_ne_zero.mpr hHne)
    (by nlinarith)) (mul_pos hA hYNm_pos).ne'
  have hcoex := (homoProlNonlinField_coexistence_iff pH (Y1 := (x H).1) (YN := YNm) hxne
    hYNm_pos.le).mpr ⟨hBT', hPA, .inr (Prod.ext (congrArg Prod.fst hE4.symm)
      (by rw [prolNonlinE4_snd, hYNm]))⟩
  refine ⟨by simpa [homoProlNonlinDiagField_apply, homoProlNonlinField_apply, pH, diagParams] using
      hcoex, fun hEq ↦ ?_⟩
  have h1 := congrArg Prod.fst hEq
  simp only [x, prolDiagE2Branch_fst, div_eq_zero_iff, mul_eq_zero, sub_eq_zero] at h1
  rcases h1 with (hH1 | _) | (hA0 | hYN0) <;>
    [exact hHne hH1; nlinarith; exact hA.ne' hA0; exact hYNm_pos.ne' hYN0]

/-- Crandall–Rabinowitz simple-eigenvalue condition for the shifted map
`G(H, Z) = homoProlNonlinDiagField A B P H (prolDiagE2Branch A B P H + Z)` at `H = 1`. -/
theorem isCrandallRabinowitzAt_E2_shifted_at_one {A B P : ℝ} (hP : 0 < P) (hPA : P < A)
    (hB : 0 < B) (hBT : B < (A - P) ^ 2 / (4 * P)) :
    let p₁ : ProlNonlinParams := ⟨A, B, B, A, 1, P, hP.trans hPA, hB, hB, hP.trans hPA, one_pos, hP⟩
    let s := Real.sqrt ((A - P) ^ 2 - 4 * B * P)
    let v₀ : ℝ × ℝ := (1, -A * prolNonlinYNMinus p₁ / s)
    let G : ℝ × (ℝ × ℝ) → ℝ × ℝ := fun q ↦
      homoProlNonlinDiagField A B P q.1 (prolDiagE2Branch A B P q.1 + q.2)
    Bifurcation.IsCrandallRabinowitzAt G 1 v₀ := by
  intro p₁ s v₀ G; have hA := hP.trans hPA
  have hdisc1 : 0 < (A - P) ^ 2 - 4 * B * P := by rw [lt_div_iff₀ (by positivity)] at hBT; linarith
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hdisc1
  have hYNm_pos : 0 < prolNonlinYNMinus p₁ := (prolNonlin_yn_pos p₁ hPA).1
  have hγ1 : prolDiagE2Branch A B P 1 = (0, prolNonlinYNMinus p₁) := by
    ext <;> simp [prolDiagE2Branch_def, prolNonlinYNMinus_def, p₁]
  have hden1 : 0 < 1 + P * (prolDiagE2Branch A B P 1).2 := by rw [hγ1]; nlinarith
  have hγ_c2 : ContDiffAt ℝ 2 (prolDiagE2Branch A B P) 1 := by
    rw [prolDiagE2Branch_def]
    exact contDiffAt_const.prodMk (((contDiffAt_const.sub (contDiffAt_id.mul contDiffAt_const)).sub
      ((((contDiffAt_const.sub (contDiffAt_id.mul contDiffAt_const)).pow 2).sub
        ((contDiffAt_const.mul contDiffAt_id).mul contDiffAt_const |>.mul
          contDiffAt_const)).sqrt (by simpa using hdisc1.ne'))).div_const _)
  have hG_c2 : ContDiffAt ℝ 2 G (1, 0) := by
    have hψ := (hγ_c2.comp (1, 0) contDiffAt_fst).add contDiffAt_snd
    have hψ₁ := contDiffAt_fst.comp (1, 0) hψ; have hψ₂ := contDiffAt_snd.comp (1, 0) hψ
    have hc (r : ℝ) : ContDiffAt ℝ 2 (fun _ : ℝ × ℝ × ℝ ↦ r) (1, 0) := contDiffAt_const
    have hd := (hc 1).add ((hc P).mul hψ₂)
    have hden0 : 1 + P * (prolDiagE2Branch A B P 1 + (0 : ℝ × ℝ)).2 ≠ 0 := by simpa using hden1.ne'
    exact ((((hψ₁.mul hψ₂).div hd hden0).mul (((hc (B * P)).mul hψ₂).sub (hc A))).add
      hψ₁).prodMk (((hψ₂.div hd hden0).mul ((((hc (-A)).mul hψ₁).add
        ((hc (B * P)).mul hψ₂)).sub (hc A))).add contDiffAt_fst)
  have hG_diff : ∀ᶠ H in 𝓝 (1 : ℝ), DifferentiableAt ℝ G (H, 0) :=
    (continuousAt_id.prodMk continuousAt_const).eventually
      ((hG_c2.eventually (by simp)).mono fun _ hq ↦ hq.differentiableAt (by norm_num))
  have hsp_eq : ∀ {H : ℝ} (hH : 0 < H), DifferentiableAt ℝ G (H, 0) →
      1 + P * (prolDiagE2Branch A B P H).2 ≠ 0 → spatialFDeriv (𝕜 := ℝ) G 0 H =
        ODE.prodMatrixCLM (prolNonlinJacobian (diagParams hA hB hP hH) (prolDiagE2Branch A B P H))
      := by
    intro H hH hGd hdenH; let pH := diagParams hA hB hP hH
    have hder0 : HasFDerivAt (homoProlNonlinField pH) (ODE.prodMatrixCLM (prolNonlinJacobian pH
        (prolDiagE2Branch A B P H))) (prolDiagE2Branch A B P H + id (0 : ℝ × ℝ)) := by
      rw [id, add_zero]; exact hasFDerivAt_homoProlNonlinField pH hdenH
    have hev : (fun Z ↦ homoProlNonlinField pH (prolDiagE2Branch A B P H + Z)) =ᶠ[𝓝 0]
        fun Z ↦ G (H, Z) := Eventually.of_forall fun Z ↦ by
      dsimp [G, pH, diagParams]
      simp only [homoProlNonlinDiagField_apply, homoProlNonlinField_apply]
    have hder := (hder0.comp 0 ((hasFDerivAt_id (0 : ℝ × ℝ)).const_add
      (prolDiagE2Branch A B P H))).congr_of_eventuallyEq hev.symm
    rw [← fderiv_timeSlice hGd, hder.fderiv, ContinuousLinearMap.comp_id]
  have hnear : ∀ᶠ H in 𝓝 (1 : ℝ), G (H, 0) = 0 ∧
      ((spatialFDeriv (𝕜 := ℝ) G 0 H) v₀).1 = 1 - H := by
    filter_upwards [diag_near_one_props hP hPA hBT, hG_diff] with H ⟨hH, hHP, hdiscH⟩ hGd
    let pH := diagParams hA hB hP hH
    have hDH : pH.D < nonlinDTilde pH := by
      rw [nonlinDTilde_def, lt_div_iff₀ (mul_pos (mul_pos (by norm_num) pH.H_pos) pH.P_pos)]
      simpa [pH, diagParams, mul_assoc, mul_left_comm, mul_comm] using hdiscH
    have hE2H : prolNonlinE2 pH = prolDiagE2Branch A B P H := by
      ext <;> simp [prolNonlinE2_def, prolDiagE2Branch_def, pH, diagParams]
    have hnnH := ((prolNonlinE1_E2_nonneg_iff pH).mpr ⟨hDH.le, hHP⟩).2.2.2
    have hdenH : 0 < 1 + pH.P * (prolNonlinE2 pH).2 := by nlinarith [pH.P_pos]
    have h00 : prolNonlinJacobian pH (prolDiagE2Branch A B P H) 0 0 = 1 - H := by
      rw [← hE2H]; exact prolNonlinJacobian_E2_00_of_eq pH rfl rfl hDH.le hnnH
    refine ⟨by simpa [G, homoProlNonlinDiagField_apply, homoProlNonlinField_apply, pH, diagParams,
        hE2H] using ((prolNonlinE1_E2_nonneg_iff pH).mpr ⟨hDH.le, hHP⟩).2.1, ?_⟩
    rw [hsp_eq hH hGd (hE2H ▸ hdenH.ne'), ODE.prodMatrixCLM_apply, h00,
      show prolNonlinJacobian pH (prolDiagE2Branch A B P H) 0 1 = 0 by simp, zero_mul, add_zero]
    simp [v₀]
  set M₀ := prolNonlinJacobian p₁ (prolDiagE2Branch A B P 1)
  have hsp1 := hsp_eq one_pos hG_diff.self_of_nhds hden1.ne'
  have hD1 : p₁.D ≤ nonlinDTilde p₁ := by rw [nonlinDTilde_def]; simpa [p₁] using hBT.le
  have hE2_1 : prolNonlinE2 p₁ = prolDiagE2Branch A B P 1 := by
    ext <;> simp [prolNonlinE2_def, prolDiagE2Branch_def, p₁]
  have hM00 : M₀ 0 0 = 0 := by
    have h0 := prolNonlinJacobian_E2_00_of_eq p₁ rfl rfl hD1 (by rw [hE2_1, hγ1]; exact hYNm_pos.le)
    dsimp [M₀]; rw [← hE2_1, h0]; simp [p₁]
  have hM10 : M₀ 1 0 = -A * prolNonlinYNMinus p₁ / (1 + P * prolNonlinYNMinus p₁) := by
    dsimp [M₀]; rw [hγ1]; simp [p₁]
  have hM11 : M₀ 1 1 = -s / (1 + P * prolNonlinYNMinus p₁) := by
    have h11 := prolNonlinJacobian_E2_11 p₁ hD1 (by rw [hE2_1, hγ1]; exact hYNm_pos.le)
    dsimp [M₀]; rw [← hE2_1, h11, hE2_1, hγ1]; simp [s, p₁]
  have hden1_pos : 0 < 1 + P * prolNonlinYNMinus p₁ := by nlinarith
  have hM11_ne : M₀ 1 1 ≠ 0 := by
    rw [hM11]; exact div_ne_zero (neg_ne_zero.mpr hs_pos.ne') hden1_pos.ne'
  have hL0 (v : ℝ × ℝ) : ODE.prodMatrixCLM M₀ v = (0, M₀ 1 0 * v.1 + M₀ 1 1 * v.2) := by
    rw [ODE.prodMatrixCLM_apply, hM00, show M₀ 0 1 = 0 by simp [M₀], zero_mul, zero_mul, add_zero]
  have hker : (ODE.prodMatrixCLM M₀).ker = Submodule.span ℝ {v₀} := by
    ext v; simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, hL0,
      Submodule.mem_span_singleton, Prod.mk_eq_zero, true_and]
    refine ⟨fun hv ↦ ⟨v.1, Prod.ext (by simp [v₀]) ?_⟩, fun ⟨a, ha⟩ ↦ ?_⟩
    · have hv' : (1 + P * prolNonlinYNMinus p₁)⁻¹ *
          (-A * prolNonlinYNMinus p₁ * v.1 - s * v.2) = 0 := by
        rw [hM10, hM11] at hv; linear_combination hv
      have hm := (mul_eq_zero.mp hv').resolve_left (inv_ne_zero hden1_pos.ne')
      simp only [v₀, Prod.smul_snd, smul_eq_mul]; field_simp [hs_pos.ne']; linarith
    · rw [← ha, hM10, hM11]; simp only [v₀, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_one]
      field_simp [hs_pos.ne', hden1_pos.ne']; ring
  have hrange : (ODE.prodMatrixCLM M₀).range =
      LinearMap.ker (ContinuousLinearMap.fst ℝ ℝ ℝ : (ℝ × ℝ) →ₗ[ℝ] ℝ) := Submodule.ext fun y ↦
    ⟨fun ⟨v, hv⟩ ↦ by
      have h1 := congrArg Prod.fst hv; change (ODE.prodMatrixCLM M₀ v).1 = y.1 at h1
      rw [hL0] at h1; exact h1.symm,
     fun hy1 ↦ ⟨(0, y.2 / M₀ 1 1), by
      change ODE.prodMatrixCLM M₀ (0, y.2 / M₀ 1 1) = y
      rw [hL0]; ext <;> [exact hy1.symm; simp [mul_div_cancel₀ _ hM11_ne]]⟩⟩
  have hd_sp := hasDerivAt_spatialFDeriv (𝕜 := ℝ) (by simpa using hG_c2)
  have hd_fst : HasDerivAt (fun H ↦ ((spatialFDeriv (𝕜 := ℝ) G 0 H) v₀).1)
      ((_root_.deriv (spatialFDeriv (𝕜 := ℝ) G 0) 1 v₀).1) 1 := by
    rw [hd_sp.deriv]; exact ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (ContinuousLinearMap.apply ℝ (ℝ × ℝ) v₀)).hasFDerivAt.comp_hasDerivAt 1 hd_sp
  have hd_one : HasDerivAt (fun H ↦ ((spatialFDeriv (𝕜 := ℝ) G 0 H) v₀).1) (-1) 1 :=
    (((hasDerivAt_const 1 (1 : ℝ)).fun_sub (hasDerivAt_id 1)).congr_deriv
      (by ring)).congr_of_eventuallyEq (hnear.mono fun _ h ↦ h.2)
  have hrank : Module.rank ℝ ((ℝ × ℝ) ⧸ (ODE.prodMatrixCLM M₀).range) = 1 := by
    rw [hrange]; exact (LinearMap.quotKerEquivOfSurjective _
      fun r ↦ ⟨(r, 0), rfl⟩).rank_eq.trans (by simp)
  have htrans : (_root_.deriv (spatialFDeriv (𝕜 := ℝ) G 0) 1 v₀) ∉
      (ODE.prodMatrixCLM M₀).range := by
    rw [hrange]; change ((_root_.deriv (spatialFDeriv (𝕜 := ℝ) G 0) 1 v₀).1 : ℝ) ≠ 0
    rw [hd_fst.unique hd_one]; norm_num
  exact ⟨hG_c2, hnear.mono fun _ h ↦ h.1, fun h0 ↦ by have := congrArg Prod.fst h0; norm_num [v₀]
      at this, hsp1 ▸ hker, hsp1 ▸ hrange ▸ isClosed_singleton.preimage
      (ContinuousLinearMap.fst ℝ ℝ ℝ).continuous, hsp1 ▸ hrank, hsp1 ▸ htrans⟩

private lemma prolNonlinE_fst_of_eq_aux {p : ProlNonlinParams} {y : ℝ} (hAG : p.A = p.G)
    (hBD : p.B = p.D) (hy : 0 < y) (hsq : p.B * p.P * y ^ 2 = (p.A - p.P) * y - 1) :
    p.A * ((p.D * p.P * y ^ 2 + (p.H * p.P - p.G) * y + p.H) / (p.A * y)) * y =
      (p.H - 1) * (1 + p.P * y) := by
  field_simp [p.A_pos.ne', hy.ne']; rw [← hAG, ← hBD]; linear_combination hsq

/-- Under `A = G, B = D`, `P < A`, and `B ≤ B̃`, `A * E₃.1 * Y_N^+ = (H - 1) * (1 + P * Y_N^+)`. -/
theorem prolNonlinE3_fst_of_eq (p : ProlNonlinParams) (hAG : p.A = p.G) (hBD : p.B = p.D)
    (hpA : p.P < p.A) (hpB : p.B ≤ nonlinBTilde p) :
    p.A * (prolNonlinE3 p).1 * prolNonlinYNPlus p =
      (p.H - 1) * (1 + p.P * prolNonlinYNPlus p) := by
  rw [prolNonlinE3_fst]; exact prolNonlinE_fst_of_eq_aux hAG hBD
    ((prolNonlin_yn_pos p hpA).1.trans_le (prolNonlin_yn_pos p hpA).2)
    (prolNonlin_yn_quad p hpB).1.2

/-- Under `A = G, B = D`, `P < A`, and `B ≤ B̃`, `A * E₄.1 * Y_N^- = (H - 1) * (1 + P * Y_N^-)`. -/
theorem prolNonlinE4_fst_of_eq (p : ProlNonlinParams) (hAG : p.A = p.G) (hBD : p.B = p.D)
    (hpA : p.P < p.A) (hpB : p.B ≤ nonlinBTilde p) :
    p.A * (prolNonlinE4 p).1 * prolNonlinYNMinus p =
      (p.H - 1) * (1 + p.P * prolNonlinYNMinus p) := by
  rw [prolNonlinE4_fst]
  exact prolNonlinE_fst_of_eq_aux hAG hBD (prolNonlin_yn_pos p hpA).1 (prolNonlin_yn_quad p hpB).2.2

/-- Exact trace factorization of `J(E₃)` when `A = G, B = D`, `P < A`, and `B ≤ B̃`. -/
theorem prolNonlinJacobian_E3_trace_of_eq (p : ProlNonlinParams) (hAG : p.A = p.G)
    (hBD : p.B = p.D) (hpA : p.P < p.A) (hpB : p.B ≤ nonlinBTilde p) :
    (prolNonlinJacobian p (prolNonlinE3 p)).trace =
      ((p.H + 1) * Real.sqrt ((p.A - p.P) ^ 2 - 4 * p.B * p.P) - (p.H - 1) * (p.A - p.P)) *
        (Real.sqrt ((p.A - p.P) ^ 2 - 4 * p.B * p.P) + p.A - p.P) /
        (4 * p.B * p.P * prolNonlinYNPlus p * (1 + p.P * prolNonlinYNPlus p)) := by
  have hB := p.B_pos; have hP := p.P_pos
  have hy := (prolNonlin_yn_pos p hpA).1.trans_le (prolNonlin_yn_pos p hpA).2
  have hdisc : 0 ≤ (p.A - p.P) ^ 2 - 4 * p.B * p.P := by
    rw [nonlinBTilde_def, le_div_iff₀ (by positivity)] at hpB; linarith
  have hs := Real.sq_sqrt hdisc; obtain ⟨⟨h1, h2⟩, -⟩ := prolNonlin_yn_quad p hpB
  set y := prolNonlinYNPlus p; set d := 1 + p.P * y; have hd : 0 < d := by nlinarith
  set s := Real.sqrt ((p.A - p.P) ^ 2 - 4 * p.B * p.P)
  have hnum := diag11_root_num (D := p.B) (G := p.A) (H := 1) (P := p.P) (y := y) (t := s)
    (by rw [one_mul]; exact h1) (by rw [one_mul]; exact h2)
  have hE3 := prolNonlinE3_fst_of_eq p hAG hBD hpA hpB
  have hy_tr : y * d * (prolNonlinJacobian p (prolNonlinE3 p)).trace = y * s - (p.H - 1) := by
    refine mul_left_cancel₀ hd.ne' ?_
    rw [show d * (y * d * (prolNonlinJacobian p (prolNonlinE3 p)).trace) =
        y * d ^ 2 * (prolNonlinJacobian p (prolNonlinE3 p)).trace by ring,
      Matrix.trace_fin_two, prolNonlinJacobian_E3_00 p hpA hpB, zero_add,
      prolNonlinJacobian_apply_11, prolNonlinE3_snd, ← hBD, ← hAG, mul_sub]
    have hc : y * d ^ 2 * ((p.B + p.A + p.A * (prolNonlinE3 p).1) /
        (1 + p.P * prolNonlinYNPlus p) ^ 2) = y * (p.B + p.A + p.A * (prolNonlinE3 p).1) := by
      rw [show 1 + p.P * prolNonlinYNPlus p = d from rfl, mul_assoc y,
        mul_div_cancel₀ _ (pow_ne_zero 2 hd.ne')]
    rw [hc]; linear_combination y * hnum - hE3
  have hfac : 4 * p.B * p.P * (y * s - (p.H - 1)) =
      ((p.H + 1) * s - (p.H - 1) * (p.A - p.P)) * (s + p.A - p.P) := by
    linear_combination 2 * s * h1 - (p.H - 1) * hs
  exact eq_div_of_mul_eq (by positivity) (by linear_combination 4 * p.B * p.P * hy_tr + hfac)

/-- Exact sign characterization of `tr(J(E₃))` vs `B̄` when `A = G, B = D`, `P < A`, `B ≤ B̃`,
and `1 < H`. -/
theorem prolNonlinJacobian_E3_trace_neg_iff (p : ProlNonlinParams) (hAG : p.A = p.G)
    (hBD : p.B = p.D) (hpA : p.P < p.A) (hpB : p.B ≤ nonlinBTilde p) (hH : 1 < p.H) :
    ((prolNonlinJacobian p (prolNonlinE3 p)).trace < 0 ↔ nonlinBBar p < p.B) ∧
    ((prolNonlinJacobian p (prolNonlinE3 p)).trace = 0 ↔ p.B = nonlinBBar p) ∧
    (0 < (prolNonlinJacobian p (prolNonlinE3 p)).trace ↔ p.B < nonlinBBar p) := by
  have hB := p.B_pos; have hP := p.P_pos; have hH0 := p.H_pos
  have hy := (prolNonlin_yn_pos p hpA).1.trans_le (prolNonlin_yn_pos p hpA).2
  set s := Real.sqrt ((p.A - p.P) ^ 2 - 4 * p.B * p.P)
  have hdisc : 0 ≤ (p.A - p.P) ^ 2 - 4 * p.B * p.P := by
    rw [nonlinBTilde_def, le_div_iff₀ (by positivity)] at hpB; linarith
  set L := (p.H + 1) * s; set R := (p.H - 1) * (p.A - p.P)
  have hsum : 0 < R + L := add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hH) (sub_pos.mpr hpA))
    (mul_nonneg (by linarith) (Real.sqrt_nonneg _))
  have hc : 0 < 4 * p.P * (p.H + 1) ^ 2 := by positivity
  have hdiff : (R - L) * (R + L) = 4 * p.P * (p.H + 1) ^ 2 * (p.B - nonlinBBar p) := by
    rw [show (R - L) * (R + L) = R ^ 2 - L ^ 2 by ring, nonlinBBar_apply]
    dsimp [L, R]; field_simp [(by positivity : p.H + 1 ≠ 0), hP.ne']
    linear_combination -(p.H + 1) ^ 2 * Real.sq_sqrt hdisc
  set c := (s + p.A - p.P) / (4 * p.B * p.P * prolNonlinYNPlus p * (1 + p.P * prolNonlinYNPlus p))
  have hc_pos : 0 < c := div_pos (by linarith [Real.sqrt_nonneg ((p.A - p.P) ^ 2 - 4 * p.B * p.P)])
    (by positivity)
  have htr : (prolNonlinJacobian p (prolNonlinE3 p)).trace = (L - R) * c := by
    rw [prolNonlinJacobian_E3_trace_of_eq p hAG hBD hpA hpB]; dsimp [L, R, c, s]; ring
  rw [htr, show (L - R) * c < 0 ↔ L < R from
      ⟨fun h ↦ by nlinarith, fun h ↦ mul_neg_of_neg_of_pos (sub_neg.mpr h) hc_pos⟩,
    mul_eq_zero_iff_right hc_pos.ne', mul_pos_iff_of_pos_right hc_pos, sub_eq_zero, sub_pos]
  exact ⟨by rw [← sub_pos, ← mul_pos_iff_of_pos_right hsum, hdiff, mul_pos_iff_of_pos_left hc,
      sub_pos], by rw [eq_comm, ← sub_eq_zero, ← mul_eq_zero_iff_right hsum.ne', hdiff,
      mul_eq_zero, or_iff_right hc.ne', sub_eq_zero], ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩⟩

private lemma prolNonlinE3_diag_pos_zero (p : ProlNonlinParams) (hAG : p.A = p.G)
    (hBD : p.B = p.D) (hpA : p.P < p.A) (hH : 1 < p.H) (hhi : p.B ≤ nonlinBTilde p) :
    1 + p.P * (prolNonlinE3 p).2 ≠ 0 ∧ 0 < (prolNonlinE3 p).1 ∧
      homoProlNonlinField p (prolNonlinE3 p) = 0 := by
  have hy := (prolNonlin_yn_pos p hpA).1.trans_le (prolNonlin_yn_pos p hpA).2
  have hden : 0 < 1 + p.P * (prolNonlinE3 p).2 := by rw [prolNonlinE3_snd]; nlinarith [p.P_pos]
  have hE3 : 0 < (prolNonlinE3 p).1 := by
    have hm : 0 < p.A * (prolNonlinE3 p).1 * prolNonlinYNPlus p := by
      rw [prolNonlinE3_fst_of_eq p hAG hBD hpA hhi]
      exact mul_pos (sub_pos.mpr hH) (by nlinarith [p.P_pos])
    nlinarith [mul_pos p.A_pos hy]
  have hEq : prolNonlinE3 p = ((prolNonlinE3 p).1, prolNonlinYNPlus p) :=
    Prod.ext rfl (prolNonlinE3_snd p)
  exact ⟨hden.ne', hE3, by rw [hEq]; exact
    (homoProlNonlinField_coexistence_iff p hE3.ne' hy.le).mpr ⟨hhi, hpA, .inl hEq.symm⟩⟩

/-- Local asymptotic stability of `E₃` when `A = G, B = D`, `P < A`, `1 < H`, and `B̄ < B < B̃`. -/
theorem isLocallyAsymptoticallyStable_E3 (p : ProlNonlinParams) (hAG : p.A = p.G)
    (hBD : p.B = p.D) (hpA : p.P < p.A) (hH : 1 < p.H) (hlo : nonlinBBar p < p.B)
    (hhi : p.B < nonlinBTilde p) :
    ODE.IsLocallyAsymptoticallyStable (homoProlNonlinField p) (prolNonlinE3 p) := by
  obtain ⟨hden, hE3, h0⟩ := prolNonlinE3_diag_pos_zero p hAG hBD hpA hH hhi.le
  exact ODE.isLocallyAsymptoticallyStable_of_hasFDerivAt_hurwitz h0
    (hasFDerivAt_homoProlNonlinField p hden) ((prolNonlinJacobian_E3_trace_neg_iff p hAG hBD hpA
      hhi.le hH).1.mpr hlo) (prolNonlinJacobian_E3_det_pos p hpA hhi hE3)

/-- Instability of `E₃` when `A = G, B = D`, `P < A`, `1 < H`, and `B < B̄`. -/
theorem not_isLyapunovStable_E3_of_lt_bBar (p : ProlNonlinParams) (hAG : p.A = p.G)
    (hBD : p.B = p.D) (hpA : p.P < p.A) (hH : 1 < p.H) (hlo : p.B < nonlinBBar p) :
    ¬ ODE.IsLyapunovStable (homoProlNonlinField p) (prolNonlinE3 p) := by
  have hhi := hlo.trans (nonlinBBar_lt_nonlinBTilde p hpA hH.ne')
  obtain ⟨hden, -, h0⟩ := prolNonlinE3_diag_pos_zero p hAG hBD hpA hH hhi.le
  obtain ⟨z, hz, hre⟩ := PaperLib.Matrix.exists_re_pos_of_fin_two_of_trace_pos_or_det_neg _
    (Or.inl ((prolNonlinJacobian_E3_trace_neg_iff p hAG hBD hpA hhi.le hH).2.2.mpr hlo))
  exact PaperLib.ODE.not_isLyapunovStable_of_contDiffAt_exists_re_pos h0
    ((contDiffAt_homoProlNonlinField p hden).of_le one_le_two)
    (hasFDerivAt_homoProlNonlinField p hden)
    ⟨z, by rw [charpoly_prodMatrixCLM]; exact hz, hre⟩

private lemma hasDerivAt_mul_of_eq_zero {f g : ℝ → ℝ} {f' x₀ : ℝ}
    (hf : HasDerivAt f f' x₀) (hf0 : f x₀ = 0) (hg : ContinuousAt g x₀) :
    HasDerivAt (fun x ↦ f x * g x) (f' * g x₀) x₀ := by
  rw [hasDerivAt_iff_tendsto_slope, show slope (fun x ↦ f x * g x) x₀ =
      fun x ↦ slope f x₀ x * g x from
    funext fun x ↦ by simp [slope, vsub_eq_sub, hf0, smul_eq_mul]; ring]
  exact (hasDerivAt_iff_tendsto_slope.mp hf).mul (hg.tendsto.mono_left nhdsWithin_le_nhds)

/-- **Hopf bifurcation conditions at `B = B̄`**: when `0 < P < A` and `1 < H`, at `B = bBar` the
Jacobian `J(E₃)` has zero trace, strictly positive determinant, purely imaginary eigenvalues
`± i * √det`, and strictly negative trace derivative `d/dB tr(J(E₃)) < 0`. -/
theorem hopf_at_bBar {A P H : ℝ} (hP : 0 < P) (hPA : P < A) (hH : 1 < H) :
    let hA : 0 < A := hP.trans hPA
    let hH0 : 0 < H := zero_lt_one.trans hH
    let bBar : ℝ := H / P * (A - P) ^ 2 / (H + 1) ^ 2
    let hbBar : 0 < bBar := div_pos (mul_pos (div_pos hH0 hP)
      (sq_pos_of_pos (sub_pos.mpr hPA))) (sq_pos_of_pos (by linarith))
    let pBar : ProlNonlinParams := ⟨A, bBar, bBar, A, H, P, hA, hbBar, hbBar, hA, hH0, hP⟩
    let M := prolNonlinJacobian pBar (prolNonlinE3 pBar)
    let trE3 : ℝ → ℝ := fun B ↦ if hB : 0 < B then
      (prolNonlinJacobian ⟨A, B, B, A, H, P, hA, hB, hB, hA, hH0, hP⟩
        (prolNonlinE3 ⟨A, B, B, A, H, P, hA, hB, hB, hA, hH0, hP⟩)).trace else 0
    M.trace = 0 ∧ 0 < M.det ∧
      (∀ μ : ℂ, (M.map Complex.ofReal).charpoly.eval μ = 0 ↔
        μ = Complex.I * Real.sqrt M.det ∨ μ = -(Complex.I * Real.sqrt M.det)) ∧
      ∃ τ' < (0 : ℝ), HasDerivAt trE3 τ' bBar := by
  intro hA hH0 bBar hbBar pBar M trE3
  have hhi : bBar < nonlinBTilde pBar := by
    simpa [pBar, nonlinBBar_apply, bBar] using nonlinBBar_lt_nonlinBTilde pBar hPA hH.ne'
  obtain ⟨-, hE3, -⟩ := prolNonlinE3_diag_pos_zero pBar rfl rfl hPA hH hhi.le
  have htr0 : M.trace = 0 := (prolNonlinJacobian_E3_trace_neg_iff pBar rfl rfl hPA hhi.le
    hH).2.1.mpr (by simp [pBar, nonlinBBar_apply, bBar])
  have hdet : 0 < M.det := prolNonlinJacobian_E3_det_pos pBar hPA hhi hE3
  have heig : ∀ μ : ℂ, (M.map Complex.ofReal).charpoly.eval μ = 0 ↔
      μ = Complex.I * Real.sqrt M.det ∨ μ = -(Complex.I * Real.sqrt M.det) := fun μ ↦ by
    rw [ODE.isPlanarCharRoot_iff_charpoly, ODE.isPlanarCharRoot_iff, ← Matrix.trace_fin_two,
      ← Matrix.det_fin_two, htr0, Complex.ofReal_zero, zero_mul, sub_zero]
    have hsq : (Complex.I * Real.sqrt M.det) ^ 2 = -(M.det : ℂ) := by
      rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt hdet.le]; ring
    rw [show μ ^ 2 + (M.det : ℂ) = (μ - Complex.I * Real.sqrt M.det) *
      (μ + Complex.I * Real.sqrt M.det) by linear_combination hsq,
      mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg]
  have hbBar_lt : bBar < (A - P) ^ 2 / (4 * P) := by simpa [nonlinBTilde_def, pBar] using hhi
  let s : ℝ → ℝ := fun B ↦ Real.sqrt ((A - P) ^ 2 - 4 * B * P)
  let y : ℝ → ℝ := fun B ↦ (A - P + s B) / (2 * B * P)
  let f : ℝ → ℝ := fun B ↦ (H + 1) * s B - (H - 1) * (A - P)
  let g : ℝ → ℝ := fun B ↦ (s B + A - P) / (4 * B * P * y B * (1 + P * y B))
  have hdisc : (A - P) ^ 2 - 4 * bBar * P = ((A - P) * (H - 1) / (H + 1)) ^ 2 := by
    dsimp [bBar]; field_simp [(by positivity : H + 1 ≠ 0), hP.ne']; ring
  have hs_bar : s bBar = (A - P) * (H - 1) / (H + 1) := by
    dsimp [s]; rw [hdisc, Real.sqrt_sq (by positivity)]
  have hs_pos : 0 < s bBar := by rw [hs_bar]; positivity
  have hf0 : f bBar = 0 := by dsimp [f]; rw [hs_bar]; field_simp [(by positivity : H + 1 ≠ 0)]; ring
  have hs_der : HasDerivAt s (-2 * P / s bBar) bBar :=
    (((hasDerivAt_const bBar ((A - P) ^ 2)).fun_sub
      (((hasDerivAt_id' bBar).const_mul 4).mul_const P)).sqrt
      (by rw [hdisc]; positivity)).congr_deriv (by
        change (0 - 4 * 1 * P) / (2 * s bBar) = -2 * P / s bBar; field_simp [hs_pos.ne']; ring)
  have hf_der : HasDerivAt f ((H + 1) * (-2 * P / s bBar)) bBar :=
    ((hs_der.const_mul (H + 1)).fun_sub (hasDerivAt_const bBar ((H - 1) * (A - P)))).congr_deriv
      (by ring)
  have hy_pos : 0 < y bBar := by dsimp [y]; positivity
  have hg_cont : ContinuousAt g bBar := by
    have hs_c : ContinuousAt s bBar := hs_der.continuousAt
    have hy_c : ContinuousAt y bBar := by dsimp [y]; fun_prop (disch := positivity)
    dsimp [g]; fun_prop (disch := positivity)
  have hev : trE3 =ᶠ[𝓝 bBar] fun B ↦ f B * g B := by
    filter_upwards [isOpen_Ioo.mem_nhds ⟨hbBar, hbBar_lt⟩] with B ⟨hB0, hBhi⟩
    let pB := diagParams hA hB0 hP hH0
    have htrB := prolNonlinJacobian_E3_trace_of_eq pB rfl rfl hPA
      (by rw [nonlinBTilde_def]; exact hBhi.le)
    have hyB : prolNonlinYNPlus pB = y B := by simp [prolNonlinYNPlus_def, pB, diagParams, y, s]
    dsimp [trE3]; split_ifs with hB
    · dsimp [pB, diagParams] at htrB hyB; rw [htrB, hyB]; dsimp [f, g, s]; ring
    · exact absurd hB0 hB
  have hτ : (H + 1) * (-2 * P / s bBar) * g bBar < 0 := mul_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (by linarith) (div_neg_of_neg_of_pos (by linarith) hs_pos))
    (by dsimp [g]; exact div_pos (by linarith) (by positivity))
  exact ⟨htr0, hdet, heig, _, hτ,
    (hasDerivAt_mul_of_eq_zero hf_der hf0 hg_cont).congr_of_eventuallyEq hev⟩

/-! ### 5. Numerical Parameter Witnesses from Figures 2 and 3 -/

/-- **Figure 2(B) unstable focus witness** (`A = G = 3/2, P = 1/2, B = D = 1/4, H = 9/2`):
`1 < H`, `B < B̄ < B̃`, `tr(J(E₃)) > 0`, `tr(J(E₃))^2 < 4 * det(J(E₃))`, and `E₃` is unstable. -/
theorem fig2_hopf_unstableFocus_witness :
    let p : ProlNonlinParams := ⟨3 / 2, 1 / 4, 1 / 4, 3 / 2, 9 / 2, 1 / 2,
      by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    let M := prolNonlinJacobian p (prolNonlinE3 p)
    1 < p.H ∧ p.B < nonlinBBar p ∧ nonlinBBar p < nonlinBTilde p ∧
      0 < M.trace ∧ M.trace ^ 2 < 4 * M.det ∧
      ¬ ODE.IsLyapunovStable (homoProlNonlinField p) (prolNonlinE3 p) := by
  intro p M; have hbT : nonlinBTilde p = 1 / 2 := by rw [nonlinBTilde_def]; norm_num [p]
  have hlo : p.B < nonlinBBar p := by norm_num [p]
  have hhi : nonlinBBar p < nonlinBTilde p := by rw [hbT]; norm_num [p]
  have hpB := hlo.trans hhi; set s := Real.sqrt ((p.A - p.P) ^ 2 - 4 * p.B * p.P)
  have htr : 0 < M.trace := (prolNonlinJacobian_E3_trace_neg_iff p rfl rfl (by norm_num [p]) hpB.le
    (by norm_num [p])).2.2.mpr hlo
  have hs_lo : 7 / 10 < s := Real.lt_sqrt_of_sq_lt (by norm_num [p])
  have hs_hi : s < 3 / 4 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num [p])
  have hs2 : s ^ 2 = 1 / 2 := by dsimp [s]; rw [Real.sq_sqrt (by norm_num [p])]; norm_num [p]
  have hy_eq : prolNonlinYNPlus p = 4 * (1 + s) := by rw [prolNonlinYNPlus_def]; dsimp [p, s]; ring
  have hden : 1 + p.P * prolNonlinYNPlus p = 3 + 2 * s := by rw [hy_eq]; dsimp [p]; ring
  have hE3 : p.A * (prolNonlinE3 p).1 * prolNonlinYNPlus p = (7 / 2) * (3 + 2 * s) := by
    rw [prolNonlinE3_fst_of_eq p rfl rfl (by norm_num [p]) hpB.le, hden]; dsimp [p]; ring
  have hMdet : M.det = (7 / 2) * s / (3 + 2 * s) := by
    rw [show M = prolNonlinJacobian p (prolNonlinE3 p) from rfl,
      prolNonlinJacobian_E3_det p (by norm_num [p]) hpB.le, hden]
    change p.A * (prolNonlinE3 p).1 * prolNonlinYNPlus p * s / (3 + 2 * s) ^ 2 = _
    rw [hE3]; field_simp [(by linarith : 3 + 2 * s ≠ 0)]
  have hMtr : M.trace = (4 * s - 3 / 2) / (4 * (1 + s) * (3 + 2 * s)) := by
    rw [show M = prolNonlinJacobian p (prolNonlinE3 p) from rfl,
      prolNonlinJacobian_E3_trace_of_eq p rfl rfl (by norm_num [p]) hpB.le, hden, hy_eq]
    dsimp [p]; change ((9 / 2 + 1) * s - (9 / 2 - 1) * (3 / 2 - 1 / 2)) * (s + 3 / 2 - 1 / 2) /
      (4 * (1 / 4) * (1 / 2) * (4 * (1 + s)) * (3 + 2 * s)) = _
    rw [show ((9 / 2 + 1) * s - (9 / 2 - 1) * (3 / 2 - 1 / 2)) * (s + 3 / 2 - 1 / 2) =
      2 * s - 3 / 4 by linear_combination (11 / 2 : ℝ) * hs2]
    field_simp [(by linarith : 1 + s ≠ 0), (by linarith : 3 + 2 * s ≠ 0)]; ring
  have htr_lt : M.trace < 1 / 20 := by rw [hMtr, div_lt_iff₀ (by nlinarith)]; nlinarith
  have hdet_gt : 1 / 2 < M.det := by rw [hMdet, lt_div_iff₀ (by linarith)]; linarith
  exact ⟨by norm_num [p], hlo, hhi, htr, by nlinarith [htr.le],
    not_isLyapunovStable_E3_of_lt_bBar p rfl rfl (by norm_num [p]) (by norm_num [p]) hlo⟩

private lemma prolNonlinE4_pos_of_diag (p : ProlNonlinParams) (hAG : p.A = p.G) (hBD : p.B = p.D)
    (hpA : p.P < p.A) (hH : 1 < p.H) (hpB : p.B ≤ nonlinBTilde p) : 0 < (prolNonlinE4 p).1 := by
  have hy := (prolNonlin_yn_pos p hpA).1
  have hm : 0 < p.A * (prolNonlinE4 p).1 * prolNonlinYNMinus p := by
    rw [prolNonlinE4_fst_of_eq p hAG hBD hpA hpB]
    exact mul_pos (sub_pos.mpr hH) (by nlinarith [p.P_pos])
  nlinarith [mul_pos p.A_pos hy]

/-- **Figure 3(A-B) disease-free stability witness**
(`A = G = 3/2, P = 1/2, B = D = 1/20, H = 3/2`):
`E₂` is locally asymptotically stable while `E₁, E₃, E₄` are unstable. -/
theorem fig3_diseaseFree_stable_witness :
    let p : ProlNonlinParams := ⟨3 / 2, 1 / 20, 1 / 20, 3 / 2, 3 / 2, 1 / 2,
      by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    ODE.IsLocallyAsymptoticallyStable (homoProlNonlinField p) (prolNonlinE2 p) ∧
      ¬ ODE.IsLyapunovStable (homoProlNonlinField p) (prolNonlinE1 p) ∧
      ¬ ODE.IsLyapunovStable (homoProlNonlinField p) (prolNonlinE3 p) ∧
      ¬ ODE.IsLyapunovStable (homoProlNonlinField p) (prolNonlinE4 p) := by
  intro p; have hD : p.D < nonlinDTilde p := by rw [nonlinDTilde_def]; norm_num [p]
  have hB : p.B < nonlinBTilde p := by rw [nonlinBTilde_def]; norm_num [p]
  have hE4 := prolNonlinE4_pos_of_diag p rfl rfl (by norm_num [p]) (by norm_num [p]) hB.le
  exact ⟨isLocallyAsymptoticallyStable_E2 p rfl rfl hD (by norm_num [p]) (by norm_num [p]),
    not_isLyapunovStable_E1 p hD.le (by norm_num [p]), not_isLyapunovStable_E3_of_lt_bBar p rfl rfl
      (by norm_num [p]) (by norm_num [p]) (by norm_num [p]),
    (not_isLyapunovStable_E4 p (by norm_num [p]) hB hE4).2⟩

/-- **Figure 3(C-D) coexistence stability witness**
(`A = G = 3/2, P = 1/2, B = D = 47/100, H = 9/2`):
`E₃` is locally asymptotically stable while `E₄` is unstable. -/
theorem fig3_coexistence_stable_witness :
    let p : ProlNonlinParams := ⟨3 / 2, 47 / 100, 47 / 100, 3 / 2, 9 / 2, 1 / 2,
      by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    ODE.IsLocallyAsymptoticallyStable (homoProlNonlinField p) (prolNonlinE3 p) ∧
      ¬ ODE.IsLyapunovStable (homoProlNonlinField p) (prolNonlinE4 p) := by
  intro p; have hhi : p.B < nonlinBTilde p := by rw [nonlinBTilde_def]; norm_num [p]
  have hE4 := prolNonlinE4_pos_of_diag p rfl rfl (by norm_num [p]) (by norm_num [p]) hhi.le
  exact ⟨isLocallyAsymptoticallyStable_E3 p rfl rfl (by norm_num [p]) (by norm_num [p])
    (by norm_num [p]) hhi, (not_isLyapunovStable_E4 p (by norm_num [p]) hhi hE4).2⟩

/-- **Figure 2 text and `BifDiag.png` erratum witness**: at `(A = G = 3/2, P = 1/2, H = 9/2)`
the text value `B = 0.5` equals `B̃` with `B̄ < B` (and `tr(J(E₃)) < 0`, unlike Fig. 2(B)'s
`B = 0.25`); and at `H = 1`, `D̃ = B̃ = 1/2` (whereas `BifDiag.png` hits `H = 1` at `0.25`). -/
theorem erratum_fig2_text_and_bdiag_witness :
    let p : ProlNonlinParams := ⟨3 / 2, 1 / 2, 1 / 2, 3 / 2, 9 / 2, 1 / 2,
      by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    let q : ProlNonlinParams := ⟨3 / 2, 1 / 2, 1 / 2, 3 / 2, 1, 1 / 2,
      by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    p.B = nonlinBTilde p ∧ nonlinBBar p < p.B ∧
      (prolNonlinJacobian p (prolNonlinE3 p)).trace < 0 ∧
      nonlinDTilde q = nonlinBTilde q ∧ nonlinDTilde q = 1 / 2 := by
  intro p q; have hB : p.B = nonlinBTilde p := by rw [nonlinBTilde_def]; norm_num [p]
  have hlo : nonlinBBar p < p.B := by norm_num [p]
  exact ⟨hB, hlo, (prolNonlinJacobian_E3_trace_neg_iff p rfl rfl (by norm_num [p]) hB.le
      (by norm_num [p])).1.mpr hlo, nonlinDTilde_eq_nonlinBTilde_of_G_eq_A_of_H_eq_one q rfl rfl,
    by rw [nonlinDTilde_def]; norm_num [q]⟩

end Papers.arxiv_2410_17420
