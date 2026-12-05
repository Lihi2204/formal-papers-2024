module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sriramkrishnan Muralikrishnan, Robert
   Speck, "Error Analysis and Parallel Scaling Study of a Parareal Parallel-in-Time Integration
   Algorithm for Particle-in-Fourier Schemes", arXiv:2407.00485,
   https://arxiv.org/abs/2407.00485, DOI: https://doi.org/10.1137/24m1673097. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_00485.BSplineHierarchy
public import Papers.arxiv_2407_00485.IntegratorAccuracy
public import Papers.arxiv_2407_00485.PararealPIF

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# End-to-End Intended-Domain Verification of Theorems 5.2 and 5.3

This module discharges all hypotheses of Theorems 5.2 (`parareal_pic_convergence_on`) and 5.3
(`parareal_nufft_pif_convergence_on`) jointly on concrete, non-degenerate 3D-3V plasma states,
wiring together:
1. Exact NUDFT-PIF electrostatic flows (`pifExactPropagator`) and smooth mode-filtered coarse
   matrix operators (`nudftMatrix`).
2. Second-order (`p = 2`) Boris and velocity Verlet substeps (`borisStep`, `velocityVerletStep`)
   with their `O(Δt³)` state and Fréchet-derivative local truncation bounds
   (`IntegratorAccuracy`) and bounded-ball forward invariance (`TimeIntegrators`).
3. Concrete Penning trap (`penningExtEField 25`, `penningExtBField`, `L = 25`) and Landau
   damping (`L = 4π`, order-7 vs linear CIC B-spline weights, exact discrete `totalMomentum`
   conservation across all parareal sweeps) benchmark instantiations, together with a real-space
   periodic B-spline FFT-PIC Lipschitz and aliasing witness.

## Main declarations

- `ParticleInFourier.penningSampleState`: non-degenerate 2-particle 3D-3V initial state for the
  Penning trap benchmark (`L = 25`).
- `ParticleInFourier.landauSampleState`: non-degenerate 2-particle 3D-3V initial state for the
  Landau damping benchmark (`L = 4π`).
- `ParticleInFourier.exists_parareal_nufft_pif_boris_penning_verification`: joint
  intended-domain instantiation of Theorem 5.3 with Boris substepping (`p = 2`) and Penning trap
  external fields.
- `ParticleInFourier.exists_parareal_pic_verlet_landau_verification`: joint intended-domain
  instantiation of Theorem 5.2 with velocity Verlet substepping (`p = 2`), order-7 vs linear CIC
  B-spline weights, and exact discrete momentum conservation across all parareal sweeps.
- `ParticleInFourier.exists_cic_pic_lipschitz_and_aliasing_witness`: concrete non-vacuity
  witness for the real-space periodic CIC FFT-PIC matrix (`picBSplineGridMatrix 1`).
-/

public section

namespace Papers.arxiv_2407_00485

namespace ParticleInFourier

open scoped BigOperators InnerProductSpace Matrix ComplexConjugate NNReal
open Set NumericalAnalysis VlasovPoisson

section Verification

open scoped Matrix.Norms.L2Operator

/-! ### 1. Finite-Horizon Convex Ball Invariance and Smooth NUDFT Entry Helpers -/

private lemma contDiff_one_nudftMatrix_entry {N N_p : ℕ} (L : ℝ) (S_k : Mode3D N → ℂ)
    (wavevec : Mode3D N → EuclideanSpace ℝ (Fin 3)) (l : Mode3D N) (j : Fin N_p) :
    ContDiff ℝ 1 (fun x : ParticleConfig3D N_p ↦
      nudftMatrix L S_k wavevec (fun r ↦ x r) l j) := by
  rw [show (fun x : ParticleConfig3D N_p ↦ nudftMatrix L S_k wavevec (fun r ↦ x r) l j) =
      fun x ↦ ((Real.sqrt (L ^ 3) : ℂ)⁻¹ * S_k l) *
        Complex.exp (-Complex.I * ((⟪wavevec l, x j⟫_ℝ : ℝ) : ℂ)) from
    funext fun x ↦ nudftMatrix_apply L S_k wavevec (fun r ↦ x r) l j]
  have hlin : ContDiff ℝ 1 (fun x : ParticleConfig3D N_p ↦ ⟪wavevec l, x j⟫_ℝ) :=
    ((innerSL ℝ (wavevec l)).comp
      (PiLp.proj (p := 2) (𝕜 := ℝ)
        (β := fun _ : Fin N_p ↦ EuclideanSpace ℝ (Fin 3)) j)).contDiff
  exact contDiff_const.mul
    ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hlin)).cexp)

private lemma nudftMatrix_sub_shape {N N_p : ℕ} (L : ℝ) (S₁ S₂ : Mode3D N → ℂ)
    (wavevec : Mode3D N → EuclideanSpace ℝ (Fin 3)) (x : Fin N_p → EuclideanSpace ℝ (Fin 3)) :
    nudftMatrix L S₁ wavevec x - nudftMatrix L S₂ wavevec x =
      nudftMatrix L (fun l ↦ S₁ l - S₂ l) wavevec x := by
  ext l j
  simp only [Matrix.sub_apply, nudftMatrix_apply]
  ring

private lemma norm_fderiv_nudftMatrix_entry_le {N N_p : ℕ} {L : ℝ} (hL : 0 < L)
    (S_k : Mode3D N → ℂ) (wavevec : Mode3D N → EuclideanSpace ℝ (Fin 3))
    (x : ParticleConfig3D N_p) (l : Mode3D N) (j : Fin N_p) :
    ‖fderiv ℝ (fun y : ParticleConfig3D N_p ↦
        nudftMatrix L S_k wavevec (fun r ↦ y r) l j) x‖ ≤
      (Real.sqrt (L ^ 3))⁻¹ * ‖S_k l‖ * ‖wavevec l‖ := by
  let g : ParticleConfig3D N_p →L[ℝ] ℂ :=
    Complex.ofRealCLM.comp ((innerSL ℝ (wavevec l)).comp
      (PiLp.proj (p := 2) (𝕜 := ℝ)
        (β := fun _ : Fin N_p ↦ EuclideanSpace ℝ (Fin 3)) j))
  let c : ℂ := (Real.sqrt (L ^ 3) : ℂ)⁻¹ * S_k l
  have hfun : (fun y : ParticleConfig3D N_p ↦
      nudftMatrix L S_k wavevec (fun r ↦ y r) l j) =
      fun y ↦ c * Complex.exp (-Complex.I * g y) :=
    funext fun y ↦ by simp [nudftMatrix_apply, c, g]
  have hg : HasFDerivAt (fun y : ParticleConfig3D N_p ↦ -Complex.I * g y)
      ((-Complex.I) • g) x := by
    simpa [smul_eq_mul] using g.hasFDerivAt.const_mul (-Complex.I)
  have hexp : HasFDerivAt (fun y : ParticleConfig3D N_p ↦ Complex.exp (-Complex.I * g y))
      (Complex.exp (-Complex.I * g x) • ((-Complex.I) • g)) x := hg.cexp
  have htot : HasFDerivAt (fun y : ParticleConfig3D N_p ↦ c * Complex.exp (-Complex.I * g y))
      (c • (Complex.exp (-Complex.I * g x) • ((-Complex.I) • g))) x :=
    hexp.const_mul c
  rw [hfun, htot.fderiv]
  have hexp_norm : ‖Complex.exp (-Complex.I * g x)‖ = 1 := by
    have : -Complex.I * g x = ((-⟪wavevec l, x j⟫_ℝ : ℝ) : ℂ) * Complex.I := by
      simp only [g, ContinuousLinearMap.comp_apply, PiLp.proj_apply, innerSL_apply_apply,
        Complex.ofRealCLM_apply]
      push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  have hg_norm : ‖g‖ ≤ ‖wavevec l‖ := by
    refine ContinuousLinearMap.opNorm_le_bound g (norm_nonneg _) fun v ↦ ?_
    simp only [g, ContinuousLinearMap.comp_apply, PiLp.proj_apply, innerSL_apply_apply,
      Complex.ofRealCLM_apply, Complex.norm_real]
    exact (abs_real_inner_le_norm (wavevec l) (v j)).trans
      (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le v j) (norm_nonneg _))
  have hc_norm : ‖c‖ = (Real.sqrt (L ^ 3))⁻¹ * ‖S_k l‖ := by
    simp only [c, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  calc
    ‖c • (Complex.exp (-Complex.I * g x) • ((-Complex.I) • g))‖
      = ‖c‖ * (‖Complex.exp (-Complex.I * g x)‖ * (‖-Complex.I‖ * ‖g‖)) := by
          simp only [norm_smul]
    _ = (Real.sqrt (L ^ 3))⁻¹ * ‖S_k l‖ * ‖g‖ := by
          rw [hc_norm, hexp_norm, norm_neg, Complex.norm_I, one_mul, one_mul]
    _ ≤ (Real.sqrt (L ^ 3))⁻¹ * ‖S_k l‖ * ‖wavevec l‖ :=
          mul_le_mul_of_nonneg_left hg_norm (by positivity)

private lemma exists_finite_parareal_ball {N_p : ℕ}
    (G F : ℕ → PhaseSpace3D N_p → PhaseSpace3D N_p) (u₀ : PhaseSpace3D N_p)
    (uInit : ℕ → PhaseSpace3D N_p) (N_slices k : ℕ) :
    ∃ R₀ ≥ 0,
      (∀ r < N_slices, seqTraj F u₀ r ∈ Metric.closedBall (0 : PhaseSpace3D N_p) R₀) ∧
      (∀ j ≤ k, ∀ r < N_slices,
        pararealIter G F u₀ uInit j r ∈ Metric.closedBall (0 : PhaseSpace3D N_p) R₀) := by
  let S₁ : Finset ℝ := (Finset.range N_slices).image (fun r ↦ ‖seqTraj F u₀ r‖)
  let S₂ : Finset ℝ := ((Finset.range (k + 1)) ×ˢ (Finset.range N_slices)).image
    (fun p ↦ ‖pararealIter G F u₀ uInit p.1 p.2‖)
  let S : Finset ℝ := insert (0 : ℝ) (S₁ ∪ S₂)
  have hS : S.Nonempty := Finset.insert_nonempty 0 _
  refine ⟨S.max' hS, Finset.le_max' S 0 (Finset.mem_insert_self 0 _), ?_, ?_⟩
  · intro r hr
    rw [Metric.mem_closedBall, dist_zero_right]
    refine Finset.le_max' S _ (Finset.mem_insert_of_mem (Finset.mem_union_left S₂ ?_))
    exact Finset.mem_image.mpr ⟨r, Finset.mem_range.mpr hr, rfl⟩
  · intro j hj r hr
    rw [Metric.mem_closedBall, dist_zero_right]
    refine Finset.le_max' S _ (Finset.mem_insert_of_mem (Finset.mem_union_right S₁ ?_))
    exact Finset.mem_image.mpr ⟨(j, r),
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hj),
        Finset.mem_range.mpr hr⟩, rfl⟩

/-- Master end-to-end Boris/Verlet parareal convergence bridge for any two smooth NUDFT shape
weights `S_k` (fine) and `S_c` (coarse) and any `C³` globally Lipschitz external electric field
`E_ext` with globally Lipschitz derivative and constant magnetic field `B_ext`. -/
private lemma exists_boris_parareal_of_shape_diff {N N_p : ℕ} {L : ℝ} (hL : 0 < L)
    (q_e m_e : ℝ) (S_k S_c : Mode3D N → ℂ) (wavevec : Mode3D N → EuclideanSpace ℝ (Fin 3))
    {E_ext : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {K_ext : ℝ≥0}
    (hs_ext : ContDiff ℝ 3 E_ext) (hext : LipschitzWith K_ext E_ext)
    {L_ext : ℝ} (hL_ext : 0 ≤ L_ext)
    (hlip_ext : ∀ a b : EuclideanSpace ℝ (Fin 3),
      ‖fderiv ℝ E_ext a - fderiv ℝ E_ext b‖ ≤ L_ext * ‖a - b‖)
    (B_ext : EuclideanSpace ℝ (Fin 3))
    {Δt_g ΔT : ℝ} {n_g : ℕ} (hΔt : 0 < Δt_g) (hn_g : 1 ≤ n_g) (hΔT : ΔT = (n_g : ℝ) * Δt_g)
    {N_slices : ℕ} (u₀ : PhaseSpace3D N_p) {uInit : ℕ → PhaseSpace3D N_p} (hu₀ : uInit 0 = u₀)
    {n : ℕ} (hn : n < N_slices) (k : ℕ) {δ_space : ℝ} (hδ_space : 0 ≤ δ_space)
    (hS_op : Real.sqrt ((N_p : ℝ) / L ^ 3 * ∑ l : Mode3D N, ‖S_k l - S_c l‖ ^ 2) ≤ δ_space)
    (hS_der : ∀ l : Mode3D N,
      (Real.sqrt (L ^ 3))⁻¹ * ‖S_k l - S_c l‖ * ‖wavevec l‖ ≤ δ_space) :
    let P_h : ParticleConfig3D N_p → Matrix (Mode3D N) (Fin N_p) ℂ :=
      fun x ↦ nudftMatrix L S_c wavevec (fun j ↦ x j)
    let E_h := coarseSpatialElectrostaticField wavevec q_e P_h
    let ψ := borisStep q_e m_e E_h E_ext B_ext Δt_g
    let K_h := pifFieldLipschitzConst N_p L q_e S_c wavevec
    let Λ_b := 1 + |q_e| / |m_e| * ((K_h : ℝ) + (K_ext : ℝ))
    let C_coarse := Real.exp (Λ_b * ΔT)
    let B_Ph := Real.sqrt ((N_p : ℝ) / L ^ 3 * ∑ l : Mode3D N, ‖S_c l‖ ^ 2)
    let D_Ph := (Real.sqrt (L ^ 3))⁻¹ * (⨆ l : Mode3D N, ‖S_c l‖) *
      (⨆ l : Mode3D N, ‖wavevec l‖)
    let γ_space := spatialDefectScale N_p L q_e m_e S_k wavevec K_h K_ext L_ext B_ext
      B_Ph D_Ph ΔT
    ∃ C_time ≥ 0,
      phasePararealErr (fun _ ↦ ψ^[n_g])
          (fun _ ↦ pifExactPropagator hL q_e m_e S_k wavevec hext B_ext ΔT) u₀ uInit k (n + 1) ≤
        pararealErrorBound C_coarse (γ_space * δ_space + C_time * ΔT * Δt_g ^ 2) n k
          (pararealInitMaxError
            (fun _ ↦ pifExactPropagator hL q_e m_e S_k wavevec hext B_ext ΔT)
            u₀ uInit N_slices) := by
  intro P_h E_h ψ K_h Λ_b C_coarse B_Ph D_Ph γ_space
  have hEh_eq : E_h = pifElectrostaticField L q_e S_c wavevec :=
    funext fun x ↦ by
      rw [show E_h x = coarseSpatialElectrostaticField wavevec q_e P_h x from rfl,
        coarseSpatialElectrostaticField_def, pifElectrostaticField_def]
  have hEh_lip : LipschitzWith K_h E_h := by
    rw [hEh_eq]; exact lipschitzWith_pifElectrostaticField N_p hL q_e S_c wavevec
  have hEh_c3 : ContDiff ℝ 3 E_h := by
    rw [hEh_eq]; exact (contDiff_pifElectrostaticField L q_e S_c wavevec).of_le (by norm_num)
  have hEh_c1 : ContDiff ℝ 1 E_h := hEh_c3.of_le (by norm_num)
  have hEh_diff : Differentiable ℝ E_h := hEh_c1.differentiable one_ne_zero
  have hext_c1 : ContDiff ℝ 1 E_ext := hs_ext.of_le (by norm_num)
  have hext_diff : Differentiable ℝ E_ext := hext_c1.differentiable one_ne_zero
  have hPh_c1 : ∀ l j, ContDiff ℝ 1 (fun x : ParticleConfig3D N_p ↦ P_h x l j) :=
    fun l j ↦ contDiff_one_nudftMatrix_entry L S_c wavevec l j
  have hPh_op : ∀ x : ParticleConfig3D N_p, ‖P_h x‖ ≤ B_Ph :=
    fun x ↦ l2_opNorm_nudftMatrix_le hL S_c wavevec (fun j ↦ x j)
  have hD_Ph_nn : 0 ≤ D_Ph := by
    dsimp only [D_Ph]
    have h1 : 0 ≤ ⨆ l : Mode3D N, ‖S_c l‖ := Real.iSup_nonneg fun _ ↦ norm_nonneg _
    have h2 : 0 ≤ ⨆ l : Mode3D N, ‖wavevec l‖ := Real.iSup_nonneg fun _ ↦ norm_nonneg _
    positivity
  have hDPh_le : ∀ (x : ParticleConfig3D N_p) (l : Mode3D N) (j : Fin N_p),
      ‖fderiv ℝ (fun y ↦ P_h y l j) x‖ ≤ D_Ph := fun x l j ↦ by
    refine (norm_fderiv_nudftMatrix_entry_le hL S_c wavevec x l j).trans ?_
    have hS : ‖S_c l‖ ≤ ⨆ r : Mode3D N, ‖S_c r‖ :=
      le_ciSup (f := fun r : Mode3D N ↦ ‖S_c r‖) (Set.finite_range _).bddAbove l
    have hk : ‖wavevec l‖ ≤ ⨆ r : Mode3D N, ‖wavevec r‖ :=
      le_ciSup (f := fun r : Mode3D N ↦ ‖wavevec r‖) (Set.finite_range _).bddAbove l
    exact mul_le_mul (mul_le_mul_of_nonneg_left hS (inv_nonneg.mpr (Real.sqrt_nonneg _)))
      hk (norm_nonneg _) (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))
        (Real.iSup_nonneg fun _ ↦ norm_nonneg _))
  set L_Eh : ℝ := (4 * Real.sqrt (3 * (N_p : ℝ) ^ 3) * |q_e| *
      ∑ l : Mode3D N, ∑ d : Fin 3, ‖poissonFourierEntry (wavevec l) d‖) *
    ((L ^ 3)⁻¹ * (⨆ l : Mode3D N, ‖S_c l‖) ^ 2 * (⨆ l : Mode3D N, ‖wavevec l‖) ^ 2)
  have hLEh : 0 ≤ L_Eh := by
    have h1 : 0 ≤ ∑ l : Mode3D N, ∑ d : Fin 3, ‖poissonFourierEntry (wavevec l) d‖ :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    positivity
  have hlip_DEh : ∀ x y : ParticleConfig3D N_p,
      ‖fderiv ℝ E_h x - fderiv ℝ E_h y‖ ≤ L_Eh * ‖x - y‖ := by
    rw [hEh_eq]; exact norm_fderiv_pifElectrostaticField_sub_le hL q_e S_c wavevec
  set Λ : ℝ := max Λ_b (lorentzPhaseLipschitzConst q_e m_e K_h K_ext B_ext : ℝ)
  have hΛ_ge_lip : (lorentzPhaseLipschitzConst q_e m_e K_h K_ext B_ext : ℝ) ≤ Λ := le_max_right _ _
  have hΛ_ge_b : Λ_b ≤ Λ := le_max_left _ _
  have hΔT_nn : 0 ≤ ΔT := by rw [hΔT]; positivity
  obtain ⟨R₀, hR₀, hD_seq, hD_iter⟩ := exists_finite_parareal_ball (fun _ ↦ ψ^[n_g])
    (fun _ ↦ pifExactPropagator hL q_e m_e S_k wavevec hext B_ext ΔT) u₀ uInit N_slices k
  set V_c := coarseSpatialPhaseVectorField wavevec q_e m_e P_h E_ext B_ext
  have hV_lip := lipschitzWith_coarseSpatialPhaseVectorField wavevec q_e m_e hEh_lip hext B_ext
  set M_flow := Real.exp ((lorentzPhaseLipschitzConst q_e m_e K_h K_ext B_ext : ℝ) * ΔT) *
    (R₀ + ΔT * ‖V_c 0‖)
  set M_boris := Real.exp (Λ_b * ΔT) * (R₀ + ΔT * ‖elecAccel q_e m_e E_h E_ext 0‖)
  set R₁ := max R₀ (max M_flow M_boris)
  have hR₁ : 0 ≤ R₁ := hR₀.trans (le_max_left _ _)
  let D₀ : Set (PhaseSpace3D N_p) := Metric.closedBall 0 R₀
  let D₁ : Set (PhaseSpace3D N_p) := Metric.closedBall 0 R₁
  have hφ_mem : ∀ z ∈ D₀, ∀ m < n_g,
      (coarseSpatialExactPropagator wavevec q_e m_e hEh_lip hext B_ext Δt_g)^[m] z ∈ D₁ := by
    intro z hz m hm
    rw [coarseSpatialExactPropagator_iterate, coarseSpatialExactPropagator_def,
      Metric.mem_closedBall, dist_zero_right]
    have hmΔt_nn : 0 ≤ (m : ℝ) * Δt_g := by positivity
    have hmΔt_le : (m : ℝ) * Δt_g ≤ ΔT := by
      rw [hΔT]; exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm.le) hΔt.le
    have hz_le : ‖z‖ ≤ R₀ := by simpa [D₀, Metric.mem_closedBall, dist_zero_right] using hz
    refine (norm_flowOfLipschitz_le hV_lip hmΔt_nn z).trans ?_
    have hK_nn : 0 ≤ (lorentzPhaseLipschitzConst q_e m_e K_h K_ext B_ext : ℝ) :=
      NNReal.coe_nonneg _
    refine (mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hmΔt_le hK_nn))
      (add_le_add hz_le (mul_le_mul_of_nonneg_right hmΔt_le (norm_nonneg _)))
      (by positivity) (Real.exp_nonneg _)).trans ?_
    exact (le_max_left M_flow M_boris).trans (le_max_right R₀ _)
  have hψ_mem : ∀ z ∈ D₀, ∀ m < n_g, ψ^[m] z ∈ D₁ := by
    intro z hz m hm
    rw [Metric.mem_closedBall, dist_zero_right]
    have hmΔt_le : (m : ℝ) * Δt_g ≤ ΔT := by
      rw [hΔT]; exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm.le) hΔt.le
    have hz_le : ‖z‖ ≤ R₀ := by simpa [D₀, Metric.mem_closedBall, dist_zero_right] using hz
    have hΛb_nn : 0 ≤ Λ_b := by dsimp only [Λ_b]; positivity
    refine (norm_borisStep_iterate_le q_e m_e B_ext hEh_lip hext hΔt.le m z).trans ?_
    refine (mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hmΔt_le hΛb_nn))
      (add_le_add hz_le (mul_le_mul_of_nonneg_right hmΔt_le (norm_nonneg _)))
      (by positivity) (Real.exp_nonneg _)).trans ?_
    exact (le_max_right M_flow M_boris).trans (le_max_right R₀ _)
  have hV_lip_lor := lipschitzWith_lorentzPhaseVectorField q_e m_e hEh_lip hext B_ext
  have hV_eq : coarseSpatialPhaseVectorField wavevec q_e m_e P_h E_ext B_ext =
      lorentzPhaseVectorField q_e m_e E_h E_ext B_ext :=
    funext fun u ↦ coarseSpatialPhaseVectorField_def wavevec q_e m_e P_h E_ext B_ext u
  have hflow_eq : coarseSpatialExactPropagator wavevec q_e m_e hEh_lip hext B_ext Δt_g =
      TauCeti.flowOfLipschitz (lorentzPhaseVectorField q_e m_e E_h E_ext B_ext)
        hV_lip_lor Δt_g := by
    have haux : ∀ (v₁ v₂ : PhaseSpace3D N_p → PhaseSpace3D N_p)
        (hv₁ : LipschitzWith (lorentzPhaseLipschitzConst q_e m_e K_h K_ext B_ext) v₁)
        (hv₂ : LipschitzWith (lorentzPhaseLipschitzConst q_e m_e K_h K_ext B_ext) v₂),
        v₁ = v₂ →
        TauCeti.flowOfLipschitz v₁ hv₁ Δt_g = TauCeti.flowOfLipschitz v₂ hv₂ Δt_g := by
      rintro _ v hv₁ hv₂ rfl
      rw [TauCeti.flowOfLipschitz_congr hv₁ hv₂]
    exact (funext fun w ↦ coarseSpatialExactPropagator_def ..).trans
      (haux _ _ hV_lip hV_lip_lor hV_eq)
  obtain ⟨C₀, hC₀, hLoc₀_raw⟩ := norm_flowOfLipschitz_sub_borisStep_le q_e m_e hEh_c1 hEh_lip
    hLEh hlip_DEh hext_c1 hext hL_ext hlip_ext B_ext hV_lip_lor hR₁ hΔt.le
  obtain ⟨C₁, hC₁, hLoc₁_raw⟩ := norm_fderiv_flowOfLipschitz_sub_borisStep_le q_e m_e hEh_c3
    hEh_lip hs_ext hext B_ext hV_lip_lor hR₁ hΔt.le
  have hLoc₀ : ∀ y ∈ D₁,
      ‖coarseSpatialExactPropagator wavevec q_e m_e hEh_lip hext B_ext Δt_g y - ψ y‖ ≤
        C₀ * Δt_g ^ (2 + 1) := fun y hy ↦ by
    rw [hflow_eq]
    exact hLoc₀_raw y (by simpa [D₁, Metric.mem_closedBall, dist_zero_right] using hy)
      Δt_g ⟨hΔt.le, le_rfl⟩
  have hLoc₁ : ∀ y ∈ D₁,
      ‖fderiv ℝ (coarseSpatialExactPropagator wavevec q_e m_e hEh_lip hext B_ext Δt_g) y -
        fderiv ℝ ψ y‖ ≤ C₁ * Δt_g ^ (2 + 1) := fun y hy ↦ by
    rw [hflow_eq]
    exact hLoc₁_raw y (by simpa [D₁, Metric.mem_closedBall, dist_zero_right] using hy)
      Δt_g ⟨hΔt.le, le_rfl⟩
  have hDψ : ∀ y ∈ D₁, ‖fderiv ℝ ψ y‖ ≤ Real.exp (Λ * Δt_g) := fun y _ ↦
    (norm_fderiv_borisStep_le q_e m_e B_ext hEh_diff hEh_lip hext_diff hext hΔt.le y).trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hΛ_ge_b hΔt.le))
  have hG_lip : ∀ u ∈ D₀, ∀ w ∈ D₀, ‖ψ^[n_g] u - ψ^[n_g] w‖ ≤ C_coarse * ‖u - w‖ := fun u _ w _ ↦
    (norm_borisStep_iterate_sub_le q_e m_e B_ext hEh_lip hext hΔt.le n_g u w).trans_eq
      (by rw [← hΔT])
  have hP_op_sub : ∀ x : ParticleConfig3D N_p,
      ‖nudftMatrix L S_k wavevec (fun j ↦ x j) - P_h x‖ ≤ δ_space := fun x ↦ by
    dsimp only [P_h]
    rw [nudftMatrix_sub_shape]
    exact (l2_opNorm_nudftMatrix_le hL (fun l ↦ S_k l - S_c l) wavevec (fun j ↦ x j)).trans hS_op
  have hDP_sub : ∀ (x : ParticleConfig3D N_p) (l : Mode3D N) (j : Fin N_p),
      ‖fderiv ℝ (fun y ↦ nudftMatrix L S_k wavevec (fun r ↦ y r) l j) x -
        fderiv ℝ (fun y ↦ P_h y l j) x‖ ≤ δ_space := fun x l j ↦ by
    have hd1 : DifferentiableAt ℝ (fun y : ParticleConfig3D N_p ↦
        nudftMatrix L S_k wavevec (fun r ↦ y r) l j) x :=
      (contDiff_one_nudftMatrix_entry L S_k wavevec l j).differentiable one_ne_zero x
    have hd2 : DifferentiableAt ℝ (fun y : ParticleConfig3D N_p ↦ P_h y l j) x :=
      (hPh_c1 l j).differentiable one_ne_zero x
    have hfun_sub :
        (fun y : ParticleConfig3D N_p ↦ nudftMatrix L S_k wavevec (fun r ↦ y r) l j) -
          (fun y : ParticleConfig3D N_p ↦ P_h y l j) =
        fun y ↦ nudftMatrix L (fun r ↦ S_k r - S_c r) wavevec (fun r ↦ y r) l j :=
      funext fun y ↦ by dsimp only [P_h, Pi.sub_apply]; simp only [nudftMatrix_apply]; ring
    rw [← fderiv_sub hd1 hd2, hfun_sub]
    exact (norm_fderiv_nudftMatrix_entry_le hL (fun r ↦ S_k r - S_c r) wavevec x l j).trans
      (hS_der l)
  let C_time := temporalDefectConst Λ
    (coarseSpatialFlowDerivLipConst q_e m_e K_h K_ext L_Eh L_ext B_ext ΔT) C₀ C₁ ΔT
  have hC_time : 0 ≤ C_time := by
    dsimp only [C_time]; rw [temporalDefectConst_def, coarseSpatialFlowDerivLipConst_def]
    have hΛ_nn : 0 ≤ Λ := (NNReal.coe_nonneg _).trans hΛ_ge_lip
    positivity
  have hγ_nn : 0 ≤ γ_space := by
    dsimp only [γ_space]
    rw [spatialDefectScale_def, pifPhaseDerivLipschitzConst_def]
    have : 0 ≤ ⨆ l : Mode3D N, ‖S_k l‖ := Real.iSup_nonneg fun _ ↦ norm_nonneg _
    have : 0 ≤ ⨆ l : Mode3D N, ‖wavevec l‖ := Real.iSup_nonneg fun _ ↦ norm_nonneg _
    have : 0 ≤ ∑ l : Mode3D N, ∑ d : Fin 3, ‖poissonFourierEntry (wavevec l) d‖ :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    have : 0 ≤ ∑ d : Fin 3, ‖poissonFourierMatrix wavevec d‖ :=
      Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    positivity
  refine ⟨C_time, hC_time, ?_⟩
  exact (phasePararealErr_def ..).symm ▸ norm_pararealIter_sub_seqTraj_le_on (fun _ ↦ ψ^[n_g])
    (fun _ ↦ pifExactPropagator hL q_e m_e S_k wavevec hext B_ext ΔT) u₀ hu₀ (by positivity)
    (Real.exp_nonneg _) hD_seq (fun _ _ ↦ hG_lip)
    (fun _ _ _ hu _ hw ↦ norm_pifExactPropagator_sub_coarseSubstep_lipschitz_on wavevec q_e m_e
      hEh_lip hPh_c1 hext hext_c1 hL_ext hlip_ext B_ext hL S_k hD_Ph_nn hPh_op hDPh_le hLEh
      hlip_DEh hΛ_ge_lip hC₀ hC₁ hΔt hn_g hΔT (convex_closedBall 0 R₀) (convex_closedBall 0 R₁)
      (fun y _ ↦ differentiable_borisStep q_e m_e B_ext hEh_diff hext_diff Δt_g y) hDψ hLoc₀ hLoc₁
      hφ_mem hψ_mem hδ_space hP_op_sub hDP_sub hu hw) hn k hD_iter

/-! ### 2. Concrete Non-Degenerate 3D-3V Plasma States -/

/-- Non-degenerate 2-particle 3D-3V initial state in the Penning trap box `[0, 25]^3`. -/
noncomputable def penningSampleState : PhaseSpace3D 2 :=
  mkPhaseState
    (WithLp.toLp 2 ![euclid3Vec 10 12 14, euclid3Vec 15 13 11])
    (WithLp.toLp 2 ![euclid3Vec 1 0 (-1 / 2), euclid3Vec (-1 / 2) 1 (1 / 2)])

lemma penningSampleState_def :
    penningSampleState = mkPhaseState
      (WithLp.toLp 2 ![euclid3Vec 10 12 14, euclid3Vec 15 13 11])
      (WithLp.toLp 2 ![euclid3Vec 1 0 (-1 / 2), euclid3Vec (-1 / 2) 1 (1 / 2)]) := by rfl

theorem penningSampleState_nondegenerate :
    penningSampleState ≠ 0 ∧
      phasePos penningSampleState 0 ≠ phasePos penningSampleState 1 ∧
      phaseVel penningSampleState 0 ≠ phaseVel penningSampleState 1 := by
  refine ⟨?_, ?_, ?_⟩
  · intro h0
    have h1 := congrArg (fun u ↦ phasePos u 0 0) h0
    simp [penningSampleState_def, euclid3Vec_def] at h1
  · intro hpos
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hpos
    simp [penningSampleState_def, euclid3Vec_def] at h1
  · intro hvel
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hvel
    simp [penningSampleState_def, euclid3Vec_def] at h1
    norm_num at h1

/-- Non-degenerate 2-particle 3D-3V initial state in the Landau damping box `[0, 4π]^3`. -/
noncomputable def landauSampleState : PhaseSpace3D 2 :=
  mkPhaseState
    (WithLp.toLp 2 ![euclid3Vec 1 2 3, euclid3Vec 4 3 2])
    (WithLp.toLp 2 ![euclid3Vec 1 (-1) (1 / 2), euclid3Vec (-1) 1 (-1 / 2)])

lemma landauSampleState_def :
    landauSampleState = mkPhaseState
      (WithLp.toLp 2 ![euclid3Vec 1 2 3, euclid3Vec 4 3 2])
      (WithLp.toLp 2 ![euclid3Vec 1 (-1) (1 / 2), euclid3Vec (-1) 1 (-1 / 2)]) := by rfl

theorem landauSampleState_nondegenerate :
    landauSampleState ≠ 0 ∧
      phasePos landauSampleState 0 ≠ phasePos landauSampleState 1 ∧
      phaseVel landauSampleState 0 ≠ phaseVel landauSampleState 1 := by
  refine ⟨?_, ?_, ?_⟩
  · intro h0
    have h1 := congrArg (fun u ↦ phasePos u 0 0) h0
    simp [landauSampleState_def, euclid3Vec_def] at h1
  · intro hpos
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hpos
    simp [landauSampleState_def, euclid3Vec_def] at h1
  · intro hvel
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hvel
    simp [landauSampleState_def, euclid3Vec_def] at h1
    norm_num at h1

/-! ### 3. Joint Intended-Domain Instantiation of Theorem 5.3 (Penning Trap + Boris) -/

/-- Joint intended-domain non-vacuity instantiation of **Theorem 5.3 (`\theolab{conv_pif}`)** on
the 3D-3V Penning trap (`L = 25`, `E_ext = penningExtEField 25`, `B_ext = penningExtBField`,
`N = 2` modes per axis, `N_p = 2` distinct particles, `q_e = -1`, `m_e = 1`, CIC shape function,
NUFFT coarse tolerance `ε = 1 / 100`, second-order Boris substepping `n_g = 2`, `Δt_g = 1 / 10`,
`ΔT = 1 / 5`, `N_slices = 3`). Verifies all spatial, temporal, external-field, and convex-ball
hypotheses jointly and establishes both `P ≠ P_h` and the Theorem 5.3 `O(ε + ΔT Δt_g²)` parareal
error bound for all `n < 3` and sweeps `k`. -/
theorem exists_parareal_nufft_pif_boris_penning_verification (n : ℕ) (hn : n < 3) (k : ℕ) :
    let L : ℝ := 25
    let hL : 0 < L := by norm_num
    let ε : ℝ := 1 / 100
    let S_k : Mode3D 2 → ℂ := fun l ↦ (bsplineFourierWeight 1 (L / 2) (modeWavevec L l) : ℂ)
    let S_c : Mode3D 2 → ℂ := fun l ↦ ((1 - ε : ℝ) : ℂ) * S_k l
    let P_h : ParticleConfig3D 2 → Matrix (Mode3D 2) (Fin 2) ℂ :=
      fun x ↦ nudftMatrix L S_c (modeWavevec L) (fun j ↦ x j)
    let E_h := coarseSpatialElectrostaticField (modeWavevec L) (-1) P_h
    let K_ext : ℝ≥0 := ⟨30 / L, by positivity⟩
    let hext : LipschitzWith K_ext (penningExtEField L) :=
      LipschitzWith.of_dist_le_mul fun x y ↦ by
        rw [dist_eq_norm, dist_eq_norm]
        exact norm_penningExtEField_sub_le hL x y
    let F := pifExactPropagator (N_p := 2) hL (-1) 1 S_k (modeWavevec L) hext
      penningExtBField (1 / 5)
    let G := (borisStep (-1) 1 E_h (penningExtEField L) penningExtBField (1 / 10))^[2]
    let uInit := seqTraj (fun _ ↦ G) penningSampleState
    (nudftMatrix L S_k (modeWavevec L) (fun j ↦ phasePos penningSampleState j) ≠
      P_h (phasePos penningSampleState)) ∧
    ∃ C_pif C_nufft C_time : ℝ, 0 ≤ C_pif ∧ 0 ≤ C_nufft ∧ 0 ≤ C_time ∧
      phasePararealErr (fun _ ↦ G) (fun _ ↦ F) penningSampleState uInit k (n + 1) ≤
        pararealErrorBound C_pif (C_nufft * ε + C_time * (1 / 5) * (1 / 10 : ℝ) ^ 2) n k
          (pararealInitMaxError (fun _ ↦ F) penningSampleState uInit 3) := by
  intro L hL ε S_k S_c P_h E_h K_ext hext F G uInit
  have hne : nudftMatrix L S_k (modeWavevec L) (fun j ↦ phasePos penningSampleState j) ≠
      P_h (phasePos penningSampleState) := by
    intro heq
    have h00 := congrArg (fun M : Matrix (Mode3D 2) (Fin 2) ℂ ↦ M 0 0) heq
    have hS0 : S_k 0 = 1 := by
      simp [S_k, modeWavevec_zero, bsplineFourierWeight_zero]
    have hsqrt : (Real.sqrt (L ^ 3) : ℂ)⁻¹ ≠ 0 :=
      inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne')
    simp only [P_h, nudftMatrix_apply, modeWavevec_zero, inner_zero_left, Complex.ofReal_zero,
      mul_zero, Complex.exp_zero, mul_one, S_c, hS0, ε] at h00
    have h1 : (1 : ℂ) = 1 - (100 : ℂ)⁻¹ := mul_left_cancel₀ hsqrt (by simpa [mul_one] using h00)
    have h2 : (1 : ℝ) = 1 - (100 : ℝ)⁻¹ := by
      have := congrArg Complex.re h1
      simpa using this
    norm_num at h2
  refine ⟨hne, ?_⟩
  let A_op : ℝ := Real.sqrt (((2 : ℕ) : ℝ) / L ^ 3 * ∑ l : Mode3D 2, ‖S_k l‖ ^ 2)
  let A_der : ℝ := (Real.sqrt (L ^ 3))⁻¹ * (⨆ l : Mode3D 2, ‖S_k l‖) *
    (⨆ l : Mode3D 2, ‖modeWavevec L l‖)
  let A_nufft : ℝ := max A_op A_der
  have hAn_nn : 0 ≤ A_nufft := le_trans (Real.sqrt_nonneg _) (le_max_left _ _)
  have hS_diff : ∀ l : Mode3D 2, S_k l - S_c l = (ε : ℂ) * S_k l := fun l ↦ by
    dsimp only [S_c]; push_cast; ring
  have hS_op : Real.sqrt (((2 : ℕ) : ℝ) / L ^ 3 * ∑ l : Mode3D 2, ‖S_k l - S_c l‖ ^ 2) ≤
      A_nufft * ε := by
    have hrew : ((2 : ℕ) : ℝ) / L ^ 3 * ∑ l : Mode3D 2, ‖S_k l - S_c l‖ ^ 2 =
        ε ^ 2 * (((2 : ℕ) : ℝ) / L ^ 3 * ∑ l : Mode3D 2, ‖S_k l‖ ^ 2) := by
      have hterm : ∀ l : Mode3D 2, ‖S_k l - S_c l‖ ^ 2 = ε ^ 2 * ‖S_k l‖ ^ 2 := fun l ↦ by
        rw [hS_diff l, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num [ε]), mul_pow]
      simp_rw [hterm, ← Finset.mul_sum]; ring
    rw [hrew, Real.sqrt_mul (sq_nonneg ε), Real.sqrt_sq (by norm_num [ε]), mul_comm]
    exact mul_le_mul_of_nonneg_right (le_max_left A_op A_der) (by norm_num [ε])
  have hS_der : ∀ l : Mode3D 2,
      (Real.sqrt (L ^ 3))⁻¹ * ‖S_k l - S_c l‖ * ‖modeWavevec L l‖ ≤ A_nufft * ε := fun l ↦ by
    rw [hS_diff l, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num [ε])]
    have h1 : (Real.sqrt (L ^ 3))⁻¹ * ‖S_k l‖ * ‖modeWavevec L l‖ ≤ A_der := by
      have hS : ‖S_k l‖ ≤ ⨆ r : Mode3D 2, ‖S_k r‖ :=
        le_ciSup (f := fun r : Mode3D 2 ↦ ‖S_k r‖) (Set.finite_range _).bddAbove l
      have hk : ‖modeWavevec L l‖ ≤ ⨆ r : Mode3D 2, ‖modeWavevec L r‖ :=
        le_ciSup (f := fun r : Mode3D 2 ↦ ‖modeWavevec L r‖) (Set.finite_range _).bddAbove l
      exact mul_le_mul (mul_le_mul_of_nonneg_left hS (inv_nonneg.mpr (Real.sqrt_nonneg _)))
        hk (norm_nonneg _) (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))
          (Real.iSup_nonneg fun _ ↦ norm_nonneg _))
    calc
      (Real.sqrt (L ^ 3))⁻¹ * (ε * ‖S_k l‖) * ‖modeWavevec L l‖
        = ((Real.sqrt (L ^ 3))⁻¹ * ‖S_k l‖ * ‖modeWavevec L l‖) * ε := by ring
      _ ≤ A_der * ε := mul_le_mul_of_nonneg_right h1 (by norm_num [ε])
      _ ≤ A_nufft * ε := mul_le_mul_of_nonneg_right (le_max_right A_op A_der) (by norm_num [ε])
  obtain ⟨C_time, hC_time, hbound⟩ := exists_boris_parareal_of_shape_diff hL (-1) 1 S_k S_c
    (modeWavevec L) ((contDiff_penningExtEField L).of_le (by norm_num)) hext le_rfl
    (fun a b ↦ by rw [fderiv_penningExtEField_sub_eq_zero, norm_zero, zero_mul])
    penningExtBField (Δt_g := 1 / 10) (ΔT := 1 / 5) (n_g := 2) (by norm_num) (by omega)
    (by norm_num) penningSampleState (uInit := uInit) rfl hn k (mul_nonneg hAn_nn (by norm_num [ε]))
    hS_op hS_der
  let K_h := pifFieldLipschitzConst 2 L (-1) S_c (modeWavevec L)
  let Λ_b := 1 + |(-1 : ℝ)| / |(1 : ℝ)| * ((K_h : ℝ) + (K_ext : ℝ))
  let B_Ph := Real.sqrt (((2 : ℕ) : ℝ) / L ^ 3 * ∑ l : Mode3D 2, ‖S_c l‖ ^ 2)
  let D_Ph := (Real.sqrt (L ^ 3))⁻¹ * (⨆ l : Mode3D 2, ‖S_c l‖) *
    (⨆ l : Mode3D 2, ‖modeWavevec L l‖)
  let γ_space := spatialDefectScale 2 L (-1) 1 S_k (modeWavevec L) K_h K_ext 0
    penningExtBField B_Ph D_Ph (1 / 5)
  have hγ_nn : 0 ≤ γ_space := by
    dsimp only [γ_space]
    rw [spatialDefectScale_def, pifPhaseDerivLipschitzConst_def]
    have : 0 ≤ ⨆ l : Mode3D 2, ‖S_k l‖ := Real.iSup_nonneg fun _ ↦ norm_nonneg _
    have : 0 ≤ ⨆ l : Mode3D 2, ‖S_c l‖ := Real.iSup_nonneg fun _ ↦ norm_nonneg _
    have : 0 ≤ ⨆ l : Mode3D 2, ‖modeWavevec L l‖ := Real.iSup_nonneg fun _ ↦ norm_nonneg _
    have : 0 ≤ ∑ l : Mode3D 2, ∑ d : Fin 3, ‖poissonFourierEntry (modeWavevec L l) d‖ :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    have : 0 ≤ ∑ d : Fin 3, ‖poissonFourierMatrix (modeWavevec (N := 2) L) d‖ :=
      Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    positivity
  refine ⟨Real.exp (Λ_b * (1 / 5)), γ_space * A_nufft, C_time, Real.exp_nonneg _,
    mul_nonneg hγ_nn hAn_nn, hC_time, ?_⟩
  exact hbound.trans_eq (by congr 1; dsimp only [γ_space, B_Ph, D_Ph, K_h]; ring)

/-! ### 4. Joint Instantiation of Theorem 5.2 (Landau Damping + Verlet + Momentum) -/

/-- Joint intended-domain non-vacuity instantiation of **Theorem 5.2 (`\theolab{conv_pic}`)** on
the 3D-3V Landau damping box (`L = 4π`, `E_ext = 0`, `B_ext = 0`, `N = 2` modes per axis,
`N_p = 2` distinct particles, `q_e = -1`, `m_e = 1`, fine order-7 B-spline weight vs coarse linear
CIC weight as in Section 6.3.1, second-order velocity Verlet substepping `n_g = 2`, `Δt_g = 1 / 10`,
`ΔT = 1 / 5`, `N_slices = 3`). Simultaneously proves:
1. Genuinely mode-dependent fine/coarse operator mismatch `P ≠ P_h`.
2. The Theorem 5.2 `O(h^{min(m+1, 2)} + P_c^{-1/2} + ΔT Δt_g²)` parareal convergence bound with
   `h = picMeshSize (4π) 2` and `P_c = particlesPerCell 2 2`.
3. Exact discrete total momentum conservation (`Appendix A.2`) across every parareal sweep `j`
   and time slice `r`. -/
theorem exists_parareal_pic_verlet_landau_verification (n : ℕ) (hn : n < 3) (k : ℕ) :
    let L : ℝ := 4 * Real.pi
    let hL : 0 < L := by positivity
    let S_k : Mode3D 2 → ℂ := fun l ↦ (bsplineFourierWeight 7 (L / 2) (modeWavevec L l) : ℂ)
    let S_c : Mode3D 2 → ℂ := fun l ↦ (bsplineFourierWeight 1 (L / 2) (modeWavevec L l) : ℂ)
    let P_h : ParticleConfig3D 2 → Matrix (Mode3D 2) (Fin 2) ℂ :=
      fun x ↦ nudftMatrix L S_c (modeWavevec L) (fun j ↦ x j)
    let E_h := coarseSpatialElectrostaticField (modeWavevec L) (-1) P_h
    let hext : LipschitzWith 0 (0 : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :=
      LipschitzWith.const 0
    let F := pifExactPropagator (N_p := 2) hL (-1) 1 S_k (modeWavevec L) hext 0 (1 / 5)
    let G := (velocityVerletStep (-1) 1 E_h 0 (1 / 10))^[2]
    let uInit := seqTraj (fun _ ↦ G) landauSampleState
    (nudftMatrix L S_k (modeWavevec L) (fun j ↦ phasePos landauSampleState j) ≠
      P_h (phasePos landauSampleState)) ∧
    (∀ j r : ℕ, totalMomentum 1 (pararealIter (fun _ ↦ G) (fun _ ↦ F) landauSampleState uInit j r) =
      totalMomentum 1 landauSampleState) ∧
    ∃ C_pic C_grid C_noise C_time : ℝ, 0 ≤ C_pic ∧ 0 ≤ C_grid ∧ 0 ≤ C_noise ∧ 0 ≤ C_time ∧
      phasePararealErr (fun _ ↦ G) (fun _ ↦ F) landauSampleState uInit k (n + 1) ≤
        pararealErrorBound C_pic
          (C_grid * (picMeshSize L 2) ^ min (1 + 1) 2 +
            C_noise * (particlesPerCell 2 2) ^ (-(1 / 2 : ℝ)) +
            C_time * (1 / 5) * (1 / 10 : ℝ) ^ 2) n k
          (pararealInitMaxError (fun _ ↦ F) landauSampleState uInit 3) := by
  intro L hL S_k S_c P_h E_h hext F G uInit
  have hne : nudftMatrix L S_k (modeWavevec L) (fun j ↦ phasePos landauSampleState j) ≠
      P_h (phasePos landauSampleState) := by
    intro heq
    let l₁ : Mode3D 2 := ![⟨1, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩]
    have h10 := congrArg (fun M : Matrix (Mode3D 2) (Fin 2) ℂ ↦ M l₁ 0) heq
    have hsqrt : (Real.sqrt (L ^ 3) : ℂ)⁻¹ ≠ 0 :=
      inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne')
    have hexp : Complex.exp (-Complex.I *
        ((⟪modeWavevec L l₁, phasePos landauSampleState 0⟫_ℝ : ℝ) : ℂ)) ≠ 0 :=
      Complex.exp_ne_zero _
    simp only [P_h, nudftMatrix_apply] at h10
    have hS_eq : S_k l₁ = S_c l₁ :=
      mul_left_cancel₀ hsqrt (mul_right_cancel₀ hexp (by simpa [mul_assoc] using h10))
    have hR_eq : bsplineFourierWeight 7 (L / 2) (modeWavevec L l₁) =
        bsplineFourierWeight 1 (L / 2) (modeWavevec L l₁) := by
      dsimp only [S_k, S_c] at hS_eq
      exact Complex.ofReal_injective hS_eq
    have hval : ∀ m : ℕ, bsplineFourierWeight m (L / 2) (modeWavevec L l₁) =
        (2 / Real.pi) ^ (m + 1) := fun m ↦ by
      rw [bsplineFourierWeight_def, Fin.prod_univ_three]
      have hd0 : modeWavevec L l₁ 0 * (L / 2) / 2 = Real.pi / 2 := by
        simp only [modeWavevec_apply, l₁, Matrix.cons_val_zero, L]
        field_simp [Real.pi_ne_zero]; ring
      have hd1 : modeWavevec L l₁ 1 * (L / 2) / 2 = 0 := by simp [modeWavevec_apply, l₁]
      have hd2 : modeWavevec L l₁ 2 * (L / 2) / 2 = 0 := by simp [modeWavevec_apply, l₁]
      have hsinc : Real.sinc (Real.pi / 2) = 2 / Real.pi := by
        rw [Real.sinc_of_ne_zero (by positivity), Real.sin_pi_div_two]
        field_simp [Real.pi_ne_zero]
      rw [hd0, hd1, hd2, hsinc, Real.sinc_zero, one_pow, mul_one, mul_one]
    rw [hval 7, hval 1] at hR_eq
    have hpos : 0 < 2 / Real.pi := by positivity
    have hlt1 : 2 / Real.pi < 1 := (div_lt_one Real.pi_pos).mpr (by linarith [Real.pi_gt_three])
    have hlt : (2 / Real.pi) ^ 8 < (2 / Real.pi) ^ 2 :=
      pow_lt_pow_right_of_lt_one₀ hpos hlt1 (by omega)
    linarith
  have hmom : ∀ j r : ℕ,
      totalMomentum 1 (pararealIter (fun _ ↦ G) (fun _ ↦ F) landauSampleState uInit j r) =
        totalMomentum 1 landauSampleState := by
    have hF_mom : ∀ u : PhaseSpace3D 2, totalMomentum 1 (F u) = totalMomentum 1 u := fun u ↦
      totalMomentum_pifExactPropagator hL (-1) (by norm_num : (1 : ℝ) ≠ 0) S_k (modeWavevec L)
        hext (1 / 5) u
    have hEh_fun : E_h = fun x ↦ matrixElectrostaticField (modeWavevec L) (-1) (P_h x) :=
      funext fun x ↦ coarseSpatialElectrostaticField_def (modeWavevec L) (-1) P_h x
    have hG_mom : ∀ u : PhaseSpace3D 2, totalMomentum 1 (G u) = totalMomentum 1 u := fun u ↦ by
      dsimp only [G]
      rw [hEh_fun]
      exact totalMomentum_velocityVerletStep_matrix_iterate (modeWavevec L) (-1)
        (by norm_num : (1 : ℝ) ≠ 0) P_h (1 / 10) 2 u
    intro j r
    have hinit : ∀ m : ℕ, totalMomentum 1 (uInit m) = totalMomentum 1 landauSampleState := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih => rw [show uInit (m + 1) = G (uInit m) from rfl, hG_mom, ih]
    have hmom_clm := pararealIter_preserves_addMonoidHom (totalMomentumCLM 2 1).toAddMonoidHom
      (G := fun _ ↦ G) (F := fun _ ↦ F) (u₀ := landauSampleState) (uInit := uInit)
      (fun _ u ↦ by simpa [totalMomentumCLM_apply] using hF_mom u)
      (fun _ u ↦ by simpa [totalMomentumCLM_apply] using hG_mom u)
      (fun m ↦ by simpa [totalMomentumCLM_apply] using hinit m) j r
    simpa [totalMomentumCLM_apply] using hmom_clm
  refine ⟨hne, hmom, ?_⟩
  let δ_op : ℝ := Real.sqrt (((2 : ℕ) : ℝ) / L ^ 3 * ∑ l : Mode3D 2, ‖S_k l - S_c l‖ ^ 2)
  let δ_der : ℝ := (Real.sqrt (L ^ 3))⁻¹ * (⨆ l : Mode3D 2, ‖S_k l - S_c l‖) *
    (⨆ l : Mode3D 2, ‖modeWavevec L l‖)
  let δ_space : ℝ := max δ_op δ_der
  have hδ_nn : 0 ≤ δ_space := le_trans (Real.sqrt_nonneg _) (le_max_left _ _)
  have hS_der : ∀ l : Mode3D 2,
      (Real.sqrt (L ^ 3))⁻¹ * ‖S_k l - S_c l‖ * ‖modeWavevec L l‖ ≤ δ_space := fun l ↦ by
    have hS : ‖S_k l - S_c l‖ ≤ ⨆ r : Mode3D 2, ‖S_k r - S_c r‖ :=
      le_ciSup (f := fun r : Mode3D 2 ↦ ‖S_k r - S_c r‖) (Set.finite_range _).bddAbove l
    have hk : ‖modeWavevec L l‖ ≤ ⨆ r : Mode3D 2, ‖modeWavevec L r‖ :=
      le_ciSup (f := fun r : Mode3D 2 ↦ ‖modeWavevec L r‖) (Set.finite_range _).bddAbove l
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hS (inv_nonneg.mpr (Real.sqrt_nonneg _)))
      hk (norm_nonneg _) (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))
        (Real.iSup_nonneg fun _ ↦ norm_nonneg _))).trans (le_max_right δ_op δ_der)
  have hG_eq : G = (borisStep (-1) 1 E_h 0 0 (1 / 10))^[2] := by
    have hstep : velocityVerletStep (-1) 1 E_h 0 (1 / 10) = borisStep (-1) 1 E_h 0 0 (1 / 10) :=
      funext fun u ↦ (borisStep_zero_bfield (-1) 1 E_h 0 (1 / 10) u).symm
    simp only [G, hstep]
  obtain ⟨C_time, hC_time, hbound⟩ := exists_boris_parareal_of_shape_diff hL (-1) 1 S_k S_c
    (modeWavevec L) (contDiff_const : ContDiff ℝ 3 (0 : EuclideanSpace ℝ (Fin 3) → _)) hext le_rfl
    (fun a b ↦ by simp) 0 (Δt_g := 1 / 10) (ΔT := 1 / 5) (n_g := 2) (by norm_num) (by omega)
    (by norm_num) landauSampleState (uInit := uInit) rfl hn k hδ_nn (le_max_left δ_op δ_der) hS_der
  rw [← hG_eq] at hbound
  let K_h := pifFieldLipschitzConst 2 L (-1) S_c (modeWavevec L)
  let Λ_b := 1 + |(-1 : ℝ)| / |(1 : ℝ)| * ((K_h : ℝ) + ((0 : ℝ≥0) : ℝ))
  let B_Ph := Real.sqrt (((2 : ℕ) : ℝ) / L ^ 3 * ∑ l : Mode3D 2, ‖S_c l‖ ^ 2)
  let D_Ph := (Real.sqrt (L ^ 3))⁻¹ * (⨆ l : Mode3D 2, ‖S_c l‖) *
    (⨆ l : Mode3D 2, ‖modeWavevec L l‖)
  let γ_space := spatialDefectScale 2 L (-1) 1 S_k (modeWavevec L) K_h 0 0 0 B_Ph D_Ph (1 / 5)
  have hγ_nn : 0 ≤ γ_space := by
    dsimp only [γ_space]
    rw [spatialDefectScale_def, pifPhaseDerivLipschitzConst_def]
    have : 0 ≤ ⨆ l : Mode3D 2, ‖S_k l‖ := Real.iSup_nonneg fun _ ↦ norm_nonneg _
    have : 0 ≤ ⨆ l : Mode3D 2, ‖S_c l‖ := Real.iSup_nonneg fun _ ↦ norm_nonneg _
    have : 0 ≤ ⨆ l : Mode3D 2, ‖modeWavevec L l‖ := Real.iSup_nonneg fun _ ↦ norm_nonneg _
    have : 0 ≤ ∑ l : Mode3D 2, ∑ d : Fin 3, ‖poissonFourierEntry (modeWavevec L l) d‖ :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    have : 0 ≤ ∑ d : Fin 3, ‖poissonFourierMatrix (modeWavevec (N := 2) L) d‖ :=
      Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    positivity
  have hh_pos : 0 < picMeshSize L 2 := by rw [picMeshSize_def]; positivity
  have hPc_pos : 0 < particlesPerCell 2 2 := by rw [particlesPerCell_eq_div_cube]; positivity
  set A_grid : ℝ := (δ_space / 2) / (picMeshSize L 2) ^ min (1 + 1) 2
  set A_noise : ℝ := (δ_space / 2) / (particlesPerCell 2 2) ^ (-(1 / 2 : ℝ))
  have hPc_rpow_pos : 0 < (particlesPerCell 2 2) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hPc_pos _
  have hdecomp : A_grid * (picMeshSize L 2) ^ min (1 + 1) 2 +
      A_noise * (particlesPerCell 2 2) ^ (-(1 / 2 : ℝ)) = δ_space := by
    dsimp only [A_grid, A_noise]
    rw [div_mul_cancel₀ _ (pow_ne_zero _ hh_pos.ne'), div_mul_cancel₀ _ hPc_rpow_pos.ne']
    ring
  refine ⟨Real.exp (Λ_b * (1 / 5)), γ_space * A_grid, γ_space * A_noise, C_time,
    Real.exp_nonneg _, by positivity, by positivity, hC_time, ?_⟩
  exact hbound.trans_eq (by
    congr 1
    dsimp only [γ_space, B_Ph, D_Ph, K_h]
    rw [show spatialDefectScale 2 L (-1) 1 S_k (modeWavevec L)
          (pifFieldLipschitzConst 2 L (-1) S_c (modeWavevec L)) 0 0 0
          (Real.sqrt (((2 : ℕ) : ℝ) / L ^ 3 * ∑ l : Mode3D 2, ‖S_c l‖ ^ 2))
          ((Real.sqrt (L ^ 3))⁻¹ * (⨆ l : Mode3D 2, ‖S_c l‖) *
            (⨆ l : Mode3D 2, ‖modeWavevec L l‖)) (1 / 5) * A_grid *
          (picMeshSize L 2) ^ min (1 + 1) 2 +
        spatialDefectScale 2 L (-1) 1 S_k (modeWavevec L)
          (pifFieldLipschitzConst 2 L (-1) S_c (modeWavevec L)) 0 0 0
          (Real.sqrt (((2 : ℕ) : ℝ) / L ^ 3 * ∑ l : Mode3D 2, ‖S_c l‖ ^ 2))
          ((Real.sqrt (L ^ 3))⁻¹ * (⨆ l : Mode3D 2, ‖S_c l‖) *
            (⨆ l : Mode3D 2, ‖modeWavevec L l‖)) (1 / 5) * A_noise *
          (particlesPerCell 2 2) ^ (-(1 / 2 : ℝ)) =
        spatialDefectScale 2 L (-1) 1 S_k (modeWavevec L)
          (pifFieldLipschitzConst 2 L (-1) S_c (modeWavevec L)) 0 0 0
          (Real.sqrt (((2 : ℕ) : ℝ) / L ^ 3 * ∑ l : Mode3D 2, ‖S_c l‖ ^ 2))
          ((Real.sqrt (L ^ 3))⁻¹ * (⨆ l : Mode3D 2, ‖S_c l‖) *
            (⨆ l : Mode3D 2, ‖modeWavevec L l‖)) (1 / 5) *
          (A_grid * (picMeshSize L 2) ^ min (1 + 1) 2 +
            A_noise * (particlesPerCell 2 2) ^ (-(1 / 2 : ℝ))) by ring, hdecomp])

/-! ### 5. Real-Space Periodic CIC FFT-PIC Witness -/

/-- Concrete non-vacuity witness for the real-space periodic linear (`m = 1` CIC) B-spline FFT-PIC
matrix `picMatrix (picBSplineGridMatrix 1 (4π) ·)` on `N = 2` modes per axis and `N_p = 2`
particles: verifies global Lipschitz continuity in `Matrix.Norms.L2Operator` and strict positive
Nyquist aliasing distance from exact NUDFT-PIF at `x = 0`. -/
theorem exists_cic_pic_lipschitz_and_aliasing_witness :
    let L : ℝ := 4 * Real.pi
    (∃ K : ℝ≥0, LipschitzWith K
      (fun x : ParticleConfig3D 2 ↦
        picMatrix (picBSplineGridMatrix 1 (N := 2) (N_p := 2) L (fun j ↦ x j)))) ∧
    0 < ‖nudftMatrix L
          (fun l ↦ (bsplineFourierWeight 1 (L / 2) (modeWavevec L l) : ℂ))
          (modeWavevec L) (fun _ : Fin 2 ↦ 0) -
        picMatrix (picBSplineGridMatrix 1 (N := 2) (N_p := 2) L (fun _ : Fin 2 ↦ 0))‖ := by
  intro L
  have hL : 0 < L := by positivity
  refine ⟨?_, ?_⟩
  · obtain ⟨K, hK⟩ := exists_lipschitzWith_picMatrix_picBSplineGridMatrix_succ 0
      (N := 2) (N_p := 2) hL
    refine ⟨K, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
    have h1 := hK.dist_le_mul (fun j ↦ x j) (fun j ↦ y j)
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ K.2)
    rw [dist_eq_norm, dist_eq_norm, pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    intro j
    exact PiLp.norm_apply_le (x - y) j
  · have hzero := picBSplineGridMatrix_one_zero_eq_picZeroGridMatrix (N := 2) (N_p := 2)
      (by omega) hL
    have halias := pic_zero_aliasing_lower_bound (N := 2) (N_p := 2) (by omega) ⟨1, rfl⟩
      hL (by omega) 1
    have hlt1 : 2 / Real.pi < 1 := (div_lt_one Real.pi_pos).mpr (by linarith [Real.pi_gt_three])
    have hpow : (2 / Real.pi) ^ 2 < 1 := pow_lt_one₀ (by positivity) hlt1 two_ne_zero
    have hpos_lhs : 0 < (1 - (2 / Real.pi) ^ (1 + 1)) * Real.sqrt ((2 : ℝ) / L ^ 3) :=
      mul_pos (by linarith) (Real.sqrt_pos.mpr (by positivity))
    rw [hzero]
    exact hpos_lhs.trans_le (by simpa using halias)

end Verification

end ParticleInFourier

end Papers.arxiv_2407_00485

end
