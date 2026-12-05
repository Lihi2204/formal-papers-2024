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

public import Papers.arxiv_2407_00485.TimeIntegrators

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.Dynamics.Flow.Variational

/-!
# Second-Order Local Truncation Error of Velocity Verlet and Boris Pushers

Formalization under standard Lean axioms of the second-order (`p = 2`, `O(Δt³)`) state and
Fréchet-derivative local truncation error estimates between the exact continuous Newton–Lorentz flow
`TauCeti.flowOfLipschitz` and one step of the kick-drift-kick Boris or velocity Verlet pusher on
`PhaseSpace3D N_p` for Muralikrishnan and Speck, *Error Analysis and Parallel Scaling Study of a
Parareal Parallel-in-Time Integration Algorithm for Particle-in-Fourier Schemes*
(`arXiv:2407.00485`).

## Main declarations

- `ParticleInFourier.norm_flowOfLipschitz_sub_borisStep_le`,
  `ParticleInFourier.norm_flowOfLipschitz_sub_velocityVerletStep_le`:
  second-order (`O(Δt³)`) state local truncation error on any bounded phase-space ball `‖u‖ ≤ R`.
- `ParticleInFourier.norm_fderiv_flowOfLipschitz_sub_borisStep_affine_le`:
  global uniform `O(Δt³)` Fréchet-derivative local truncation error for affine external electric
  fields with zero self-field (covering free magnetic gyration and the Penning trap).
- `ParticleInFourier.norm_fderiv_flowOfLipschitz_sub_borisStep_le`,
  `ParticleInFourier.norm_fderiv_flowOfLipschitz_sub_velocityVerletStep_le`:
  general nonlinear `O(Δt³)` Fréchet-derivative local truncation error on any bounded phase-space
  ball `‖u‖ ≤ R` for `C³` globally Lipschitz self and external electric fields.

## Source correspondence

- Section 6.2 (`parapif.tex`, lines 508--510) and Section 6.2.3 (line 593): second-order (`p = 2`)
  accuracy of the kick-drift-kick velocity Verlet and Boris pushers in Theorems 5.2 and 5.3.
- Appendix A (`parapif.tex`, line 741): second-order (`O(Δt²)`) global error scaling of velocity
  Verlet and Boris time integration.

## Formalization Notes

None.
-/

public section

open Set WithLp
open scoped InnerProductSpace Matrix NNReal

namespace Papers.arxiv_2407_00485

namespace ParticleInFourier

/-! ### 1. Mean-Value and Linearized Vector-Field Helpers -/

private lemma norm_phasePos_le {N_p : ℕ} (u : PhaseSpace3D N_p) : ‖phasePos u‖ ≤ ‖u‖ := by
  simpa using norm_phasePos_sub_le u 0

private lemma norm_phaseVel_le {N_p : ℕ} (u : PhaseSpace3D N_p) : ‖phaseVel u‖ ≤ ‖u‖ := by
  simpa using norm_phaseVel_sub_le u 0

private lemma norm_le_add_phasePos_phaseVel {N_p : ℕ} (u : PhaseSpace3D N_p) :
    ‖u‖ ≤ ‖phasePos u‖ + ‖phaseVel u‖ :=
  (sq_le_sq₀ (norm_nonneg u) (by positivity)).mp
    (by nlinarith [norm_sq_phaseState u, norm_nonneg (phasePos u), norm_nonneg (phaseVel u)])

private lemma norm_pow_smul_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : ℝ) {c : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) {x : E} (hx : ‖x‖ ≤ c) : ‖a • x‖ ≤ b * c := by
  rw [norm_smul, Real.norm_of_nonneg ha]; exact mul_le_mul hab hx (norm_nonneg _) (ha.trans hab)

private lemma norm_sub_le_add_sub {E : Type*} [SeminormedAddCommGroup E] (x y z : E) :
    ‖x - y‖ ≤ ‖x - z‖ + ‖y - z‖ := by
  rw [show x - y = (x - z) - (y - z) by abel]; exact norm_sub_le _ _

private lemma mvt_zero_bound {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g g' : ℝ → F} {t C : ℝ} (ht : 0 ≤ t) (hg0 : g 0 = 0)
    (hderiv : ∀ τ, HasDerivAt g (g' τ) τ) (hC : ∀ τ ∈ Icc (0 : ℝ) t, ‖g' τ‖ ≤ C) :
    ‖g t‖ ≤ C * t := by
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (s := Icc 0 t)
    (fun τ _ ↦ (hderiv τ).differentiableAt) (fun τ hτ ↦ by rw [(hderiv τ).deriv]; exact hC τ hτ)
    (convex_Icc 0 t) (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht)
  simpa [hg0, Real.norm_of_nonneg ht] using h

private lemma mvt_linear_bound {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g g' : ℝ → F} (v₀ : F) {t C : ℝ} (ht : 0 ≤ t) (hC0 : 0 ≤ C)
    (hderiv : ∀ τ, HasDerivAt g (g' τ) τ) (hC : ∀ τ ∈ Icc (0 : ℝ) t, ‖g' τ - v₀‖ ≤ C * τ) :
    ‖g t - g 0 - t • v₀‖ ≤ C * t ^ 2 :=
  (mvt_zero_bound (g := fun s ↦ g s - g 0 - s • v₀) (C := C * t) ht (by simp)
    (fun τ ↦ ((hderiv τ).sub_const _).sub (by simpa using (hasDerivAt_id τ).smul_const v₀))
    (fun τ hτ ↦ (hC τ hτ).trans (mul_le_mul_of_nonneg_left hτ.2 hC0))).trans_eq (by ring)

private lemma mvt_quad_bound {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g g' : ℝ → F} (v₀ w₀ : F) {t C : ℝ} (ht : 0 ≤ t) (hC0 : 0 ≤ C)
    (hderiv : ∀ τ, HasDerivAt g (g' τ) τ)
    (hC : ∀ τ ∈ Icc (0 : ℝ) t, ‖g' τ - v₀ - τ • w₀‖ ≤ C * τ ^ 2) :
    ‖g t - g 0 - t • v₀ - (t ^ 2 / 2) • w₀‖ ≤ C * t ^ 3 :=
  (mvt_zero_bound (g := fun s ↦ g s - g 0 - s • v₀ - (s ^ 2 / 2) • w₀) (C := C * t ^ 2) ht
    (by simp) (fun τ ↦ (((hderiv τ).sub_const _).sub
      (by simpa using (hasDerivAt_id τ).smul_const v₀)).sub
      ((by simpa using (hasDerivAt_pow 2 τ).div_const (2 : ℝ) :
        HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) τ τ).smul_const w₀))
    (fun τ hτ ↦ (hC τ hτ).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hτ.1 hτ.2 2) hC0))).trans_eq (by ring)

private lemma norm_sub_sub_fderiv_le_on {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {S : Set E} {L : ℝ}
    (hS : Convex ℝ S) (hf : Differentiable ℝ f) (hL : 0 ≤ L)
    (hlip : ∀ x ∈ S, ∀ y ∈ S, ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ L * ‖x - y‖)
    {x y : E} (hx : x ∈ S) (hy : y ∈ S) :
    ‖f y - f x - fderiv ℝ f x (y - x)‖ ≤ L * ‖y - x‖ ^ 2 := by
  let g : ℝ → F := fun t ↦ f (x + t • (y - x)) - f x - t • fderiv ℝ f x (y - x)
  have hderiv : ∀ t : ℝ, HasDerivAt g
      ((fderiv ℝ f (x + t • (y - x)) - fderiv ℝ f x) (y - x)) t := fun t ↦ by
    have hline : HasDerivAt (fun s : ℝ ↦ x + s • (y - x)) (y - x) t := by
      simpa using ((hasDerivAt_id t).smul_const (y - x)).const_add x
    exact ((((hf (x + t • (y - x))).hasFDerivAt.comp_hasDerivAt t hline).sub_const (f x)).sub
      (by simpa using (hasDerivAt_id t).smul_const (fderiv ℝ f x (y - x)))).congr_deriv (by simp)
  simpa [g] using mvt_zero_bound zero_le_one (by simp [g]) hderiv fun t ht ↦ by
    have hmem : x + t • (y - x) ∈ S := by
      rw [show x + t • (y - x) = (1 - t) • x + t • y by module]
      exact hS hx hy (by linarith [ht.2]) ht.1 (by ring)
    have hdist : ‖x + t • (y - x) - x‖ ≤ ‖y - x‖ := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
      exact mul_le_of_le_one_left (norm_nonneg _) ht.2
    exact ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
      ((hlip _ hmem x hx).trans (mul_le_mul_of_nonneg_left hdist hL))
      (norm_nonneg _))).trans_eq (by ring)

private noncomputable def magCrossCLM (N_p : ℕ) (q_e m_e : ℝ)
    (B_ext : EuclideanSpace ℝ (Fin 3)) : ParticleConfig3D N_p →L[ℝ] ParticleConfig3D N_p :=
  let cCLM : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    LinearMap.mkContinuous
      { toFun := fun v ↦ (q_e / m_e) • VlasovPoisson.euclidCross v B_ext
        map_add' := fun a b ↦ by rw [VlasovPoisson.euclidCross_add_left, smul_add]
        map_smul' := fun r a ↦ by
          simp [VlasovPoisson.euclidCross_smul_left, smul_comm (q_e / m_e) r] }
      ((|q_e| / |m_e|) * ‖B_ext‖) fun v ↦ by
        change ‖(q_e / m_e) • VlasovPoisson.euclidCross v B_ext‖ ≤ _
        rw [norm_smul, Real.norm_eq_abs, abs_div]
        exact (mul_le_mul_of_nonneg_left (VlasovPoisson.norm_euclidCross_le v B_ext)
          (by positivity)).trans_eq (by ring)
  (PiLp.continuousLinearEquiv 2 ℝ
      (fun _ : Fin N_p ↦ EuclideanSpace ℝ (Fin 3))).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i : Fin N_p ↦ cCLM.comp (PiLp.proj (p := 2) (𝕜 := ℝ)
      (β := fun _ : Fin N_p ↦ EuclideanSpace ℝ (Fin 3)) i))

@[simp] private lemma magCrossCLM_apply {N_p : ℕ} (q_e m_e : ℝ) (B_ext : EuclideanSpace ℝ (Fin 3))
    (v : ParticleConfig3D N_p) (i : Fin N_p) :
    magCrossCLM N_p q_e m_e B_ext v i = (q_e / m_e) • VlasovPoisson.euclidCross (v i) B_ext := by
  rfl

private lemma opNorm_magCrossCLM_le {N_p : ℕ} (q_e m_e : ℝ) (B_ext : EuclideanSpace ℝ (Fin 3)) :
    ‖magCrossCLM N_p q_e m_e B_ext‖ ≤ (|q_e| / |m_e|) * ‖B_ext‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp (by
      rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ (pow_le_pow_left₀ (norm_nonneg _) ?_ 2).trans_eq
        (mul_pow _ _ 2)
      rw [magCrossCLM_apply, norm_smul, Real.norm_eq_abs, abs_div]
      exact (mul_le_mul_of_nonneg_left (VlasovPoisson.norm_euclidCross_le (v i) B_ext)
        (by positivity)).trans_eq (by ring))

private lemma lorentzPhaseVectorField_eq_elecAccel_add_mag {N_p : ℕ} (q_e m_e : ℝ)
    (E_self : ParticleConfig3D N_p → ParticleConfig3D N_p)
    (E_ext : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (B_ext : EuclideanSpace ℝ (Fin 3)) (u : PhaseSpace3D N_p) :
    lorentzPhaseVectorField q_e m_e E_self E_ext B_ext u = mkPhaseState (phaseVel u)
      (elecAccel q_e m_e E_self E_ext (phasePos u) +
        magCrossCLM N_p q_e m_e B_ext (phaseVel u)) := by
  refine phaseState_ext (by simp) ?_; ext i d; simp [VlasovPoisson.lorentzAccel_def, smul_add]

private lemma contDiff_lorentzPhaseVectorField_of_contDiff {N_p : ℕ} {n : WithTop ℕ∞}
    (q_e m_e : ℝ) {E_self : ParticleConfig3D N_p → ParticleConfig3D N_p}
    (hself : ContDiff ℝ n E_self) {E_ext : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hext : ContDiff ℝ n E_ext) (B_ext : EuclideanSpace ℝ (Fin 3)) :
    ContDiff ℝ n (lorentzPhaseVectorField q_e m_e E_self E_ext B_ext) := by
  rw [show lorentzPhaseVectorField q_e m_e E_self E_ext B_ext = fun u ↦ mkPhaseStateCLM N_p
      (phaseVelCLM N_p u, elecAccel q_e m_e E_self E_ext (phasePosCLM N_p u) +
        magCrossCLM N_p q_e m_e B_ext (phaseVelCLM N_p u)) by
    ext u : 1; simp [lorentzPhaseVectorField_eq_elecAccel_add_mag]]
  exact (mkPhaseStateCLM N_p).contDiff.comp ((phaseVelCLM N_p).contDiff.prodMk
    (((contDiff_elecAccel q_e m_e hself hext).comp (phasePosCLM N_p).contDiff).add
      ((magCrossCLM N_p q_e m_e B_ext).contDiff.comp (phaseVelCLM N_p).contDiff)))

private noncomputable def phaseJacobianCLM {N_p : ℕ}
    (Ω A : ParticleConfig3D N_p →L[ℝ] ParticleConfig3D N_p) :
    PhaseSpace3D N_p →L[ℝ] PhaseSpace3D N_p :=
  (mkPhaseStateCLM N_p).comp ((phaseVelCLM N_p).prod
    (A.comp (phasePosCLM N_p) + Ω.comp (phaseVelCLM N_p)))

private lemma fderiv_lorentzPhaseVectorField_eq {N_p : ℕ} (q_e m_e : ℝ)
    {E_self : ParticleConfig3D N_p → ParticleConfig3D N_p} (hself : Differentiable ℝ E_self)
    {E_ext : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hext : Differentiable ℝ E_ext) (B_ext : EuclideanSpace ℝ (Fin 3)) (u : PhaseSpace3D N_p) :
    fderiv ℝ (lorentzPhaseVectorField q_e m_e E_self E_ext B_ext) u =
      phaseJacobianCLM (magCrossCLM N_p q_e m_e B_ext)
        (fderiv ℝ (elecAccel q_e m_e E_self E_ext) (phasePos u)) := by
  rw [show lorentzPhaseVectorField q_e m_e E_self E_ext B_ext = fun w ↦ mkPhaseStateCLM N_p
      (phaseVelCLM N_p w, elecAccel q_e m_e E_self E_ext (phasePosCLM N_p w) +
        magCrossCLM N_p q_e m_e B_ext (phaseVelCLM N_p w)) by
    ext w : 1; simp [lorentzPhaseVectorField_eq_elecAccel_add_mag]]
  have ha : HasFDerivAt (fun w : PhaseSpace3D N_p ↦
        elecAccel q_e m_e E_self E_ext (phasePosCLM N_p w))
      ((fderiv ℝ (elecAccel q_e m_e E_self E_ext) (phasePos u)).comp (phasePosCLM N_p)) u := by
    have h1 := (differentiable_elecAccel q_e m_e hself hext (phasePosCLM N_p u)).hasFDerivAt.comp
      u (phasePosCLM N_p).hasFDerivAt
    rwa [phasePosCLM_apply] at h1
  exact ((mkPhaseStateCLM N_p).hasFDerivAt.comp u ((phaseVelCLM N_p).hasFDerivAt.prodMk
    (ha.add ((magCrossCLM N_p q_e m_e B_ext).hasFDerivAt.comp u
      (phaseVelCLM N_p).hasFDerivAt)))).fderiv

private lemma norm_fderiv_elecAccel_sub_le {N_p : ℕ} (q_e m_e : ℝ)
    {E_self : ParticleConfig3D N_p → ParticleConfig3D N_p} (hd_self : Differentiable ℝ E_self)
    {L_self : ℝ} (hL_self : 0 ≤ L_self)
    (hlip_self : ∀ x y, ‖fderiv ℝ E_self x - fderiv ℝ E_self y‖ ≤ L_self * ‖x - y‖)
    {E_ext : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hd_ext : Differentiable ℝ E_ext)
    {L_ext : ℝ} (hL_ext : 0 ≤ L_ext)
    (hlip_ext : ∀ a b, ‖fderiv ℝ E_ext a - fderiv ℝ E_ext b‖ ≤ L_ext * ‖a - b‖)
    (x y : ParticleConfig3D N_p) :
    ‖fderiv ℝ (elecAccel q_e m_e E_self E_ext) x -
        fderiv ℝ (elecAccel q_e m_e E_self E_ext) y‖ ≤
      (|q_e| / |m_e| * (L_self + L_ext)) * ‖x - y‖ := by
  let inl : ParticleConfig3D N_p →L[ℝ] PhaseSpace3D N_p :=
    (mkPhaseStateCLM N_p).comp (ContinuousLinearMap.inl ℝ _ _)
  have hinl : ∀ z, ‖inl z‖ = ‖z‖ := fun z ↦
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by rw [norm_sq_phaseState]; simp [inl])
  have hrep : ∀ z : ParticleConfig3D N_p, fderiv ℝ (elecAccel q_e m_e E_self E_ext) z =
      (phaseVelCLM N_p).comp
        ((fderiv ℝ (lorentzPhaseVectorField q_e m_e E_self E_ext 0) (inl z)).comp inl) := fun z ↦ by
    rw [fderiv_lorentzPhaseVectorField_eq q_e m_e hd_self hd_ext 0]
    ext h i d; simp [phaseJacobianCLM, inl]
  rw [hrep x, hrep y]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h ↦ ?_
  rw [show ((phaseVelCLM N_p).comp ((fderiv ℝ (lorentzPhaseVectorField q_e m_e E_self E_ext 0)
        (inl x)).comp inl) - (phaseVelCLM N_p).comp ((fderiv ℝ (lorentzPhaseVectorField q_e m_e
        E_self E_ext 0) (inl y)).comp inl)) h =
      phaseVel ((fderiv ℝ (lorentzPhaseVectorField q_e m_e E_self E_ext 0) (inl x) -
        fderiv ℝ (lorentzPhaseVectorField q_e m_e E_self E_ext 0) (inl y)) (inl h)) by simp]
  refine (norm_phaseVel_le _).trans ((ContinuousLinearMap.le_opNorm _ _).trans ?_)
  rw [hinl h]
  have hv := norm_fderiv_lorentzPhaseVectorField_sub_le (q_e := q_e) (m_e := m_e)
    hd_self hL_self hlip_self hd_ext hL_ext hlip_ext 0 (inl x) (inl y)
  rw [← map_sub, hinl] at hv; exact mul_le_mul_of_nonneg_right hv (norm_nonneg h)

/-! ### 2. Quadratic Boris-Step Expansions and Exact-Flow Bounds -/

private lemma norm_borisRotationConfigCLM_sub_quadratic_le {N_p : ℕ} (q_e m_e : ℝ)
    (B_ext : EuclideanSpace ℝ (Fin 3)) {Δt Δt_max : ℝ} (hΔt : Δt ∈ Icc (0 : ℝ) Δt_max) :
    let Ω := magCrossCLM N_p q_e m_e B_ext
    let ω := (|q_e| / |m_e|) * ‖B_ext‖
    ‖borisRotationConfigCLM N_p ((q_e * Δt / (4 * m_e)) • B_ext) -
        (ContinuousLinearMap.id ℝ (ParticleConfig3D N_p) + (Δt / 2) • Ω +
          (Δt ^ 2 / 8) • Ω.comp Ω)‖ ≤
      2 * (1 + ω / 4 * Δt_max) * (ω / 4) ^ 3 * Δt ^ 3 := by
  intro Ω ω
  have hΔt0 : 0 ≤ Δt := hΔt.1
  have hT : 0 ≤ Δt_max := hΔt0.trans hΔt.2
  have hω : 0 ≤ ω := by positivity
  set t_h := (q_e * Δt / (4 * m_e)) • B_ext
  have ht_norm : ‖t_h‖ = ω / 4 * Δt := by
    dsimp only [t_h, ω]
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_mul, abs_mul, abs_of_nonneg hΔt0,
      abs_of_pos (by norm_num : (0 : ℝ) < 4)]; ring
  have hstep : ‖borisRotationConfigCLM N_p t_h -
        (ContinuousLinearMap.id ℝ (ParticleConfig3D N_p) + (Δt / 2) • Ω +
          (Δt ^ 2 / 8) • Ω.comp Ω)‖ ≤ 2 * (1 + ω / 4 * Δt) * (ω / 4) ^ 3 * Δt ^ 3 :=
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦
      (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp (by
        rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [show (borisRotationConfigCLM N_p t_h -
              (ContinuousLinearMap.id ℝ (ParticleConfig3D N_p) +
                (Δt / 2) • Ω + (Δt ^ 2 / 8) • Ω.comp Ω)) w i =
            borisRotation t_h (w i) - (w i + (2 : ℝ) • VlasovPoisson.euclidCross (w i) t_h +
              (2 : ℝ) • VlasovPoisson.euclidCross (VlasovPoisson.euclidCross (w i) t_h) t_h) by
          ext d
          simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.id_apply,
            ContinuousLinearMap.comp_apply, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
            borisRotationConfigCLM_apply, Ω, magCrossCLM_apply, t_h,
            VlasovPoisson.euclidCross_smul_left, VlasovPoisson.euclidCross_smul_right, smul_eq_mul]
          ring]
        exact (pow_le_pow_left₀ (norm_nonneg _)
          ((norm_borisRotation_sub_quadratic_le t_h (w i)).trans_eq
            (by rw [ht_norm]; ring)) 2).trans_eq (mul_pow _ _ 2))
  exact hstep.trans (by gcongr; exact hΔt.2)

private lemma exists_boris_half_step_bounds {N_p : ℕ} (q_e m_e : ℝ)
    (B_ext : EuclideanSpace ℝ (Fin 3)) {Δt_max M_v M_a : ℝ}
    (hT : 0 ≤ Δt_max) (hMv : 0 ≤ M_v) (hMa : 0 ≤ M_a) :
    ∃ C_h ≥ 0, ∃ C_x ≥ 0, ∃ C_d ≥ 0, ∀ {Δt : ℝ}, Δt ∈ Icc (0 : ℝ) Δt_max →
      ∀ {v₀ a₀ : ParticleConfig3D N_p}, ‖v₀‖ ≤ M_v → ‖a₀‖ ≤ M_a →
        let R := borisRotationConfigCLM N_p ((q_e * Δt / (4 * m_e)) • B_ext)
        let Ω := magCrossCLM N_p q_e m_e B_ext
        let v_half := R v₀ + (Δt / 4) • ((R + ContinuousLinearMap.id ℝ (ParticleConfig3D N_p)) a₀)
        ‖v_half‖ ≤ M_v + Δt_max / 2 * M_a ∧
        ‖v_half - (v₀ + (Δt / 2) • (a₀ + Ω v₀) + (Δt ^ 2 / 8) • (Ω a₀ + Ω (Ω v₀)))‖ ≤
          C_h * Δt ^ 3 ∧
        ‖Δt • v_half - (Δt • v₀ + (Δt ^ 2 / 2) • (a₀ + Ω v₀))‖ ≤ C_x * Δt ^ 3 ∧
        ‖Δt • v_half - Δt • v₀‖ ≤ C_d * Δt ^ 2 := by
  set ω := |q_e| / |m_e| * ‖B_ext‖
  set ρ := 2 * (1 + ω / 4 * Δt_max) * (ω / 4) ^ 3
  set C_h := ρ * (M_v + Δt_max / 4 * M_a) + ω ^ 2 / 32 * M_a
  set C_x := (ω * M_a + ω ^ 2 * M_v) / 8 + C_h * Δt_max
  set C_d := (M_a + ω * M_v) / 2 + C_x * Δt_max
  have hω : 0 ≤ ω := by positivity
  refine ⟨C_h, by positivity, C_x, by positivity, C_d, by positivity,
    fun {Δt} hΔt {v₀ a₀} hv₀ ha₀ ↦ ?_⟩
  dsimp only
  let R := borisRotationConfigCLM N_p ((q_e * Δt / (4 * m_e)) • B_ext)
  let Ω := magCrossCLM N_p q_e m_e B_ext
  let v_half := R v₀ + (Δt / 4) • ((R + ContinuousLinearMap.id ℝ (ParticleConfig3D N_p)) a₀)
  change ‖v_half‖ ≤ M_v + Δt_max / 2 * M_a ∧
    ‖v_half - (v₀ + (Δt / 2) • (a₀ + Ω v₀) + (Δt ^ 2 / 8) • (Ω a₀ + Ω (Ω v₀)))‖ ≤ C_h * Δt ^ 3 ∧
    ‖Δt • v_half - (Δt • v₀ + (Δt ^ 2 / 2) • (a₀ + Ω v₀))‖ ≤ C_x * Δt ^ 3 ∧
    ‖Δt • v_half - Δt • v₀‖ ≤ C_d * Δt ^ 2
  have hΔt0 : 0 ≤ Δt := hΔt.1
  have hΩ1 : ∀ {z M}, ‖z‖ ≤ M → ‖Ω z‖ ≤ ω * M := fun hz ↦
    (Ω.le_opNorm _).trans (mul_le_mul (opNorm_magCrossCLM_le q_e m_e B_ext) hz (norm_nonneg _) hω)
  have hΩ2 : ∀ {z M}, ‖z‖ ≤ M → ‖Ω (Ω z)‖ ≤ ω ^ 2 * M := fun hz ↦ (hΩ1 (hΩ1 hz)).trans_eq (by ring)
  let R1 := R + ContinuousLinearMap.id ℝ (ParticleConfig3D N_p)
  let Rq := ContinuousLinearMap.id ℝ (ParticleConfig3D N_p) + (Δt / 2) • Ω + (Δt ^ 2 / 8) • Ω.comp Ω
  have hRq : ‖R - Rq‖ ≤ ρ * Δt ^ 3 := norm_borisRotationConfigCLM_sub_quadratic_le q_e m_e B_ext hΔt
  have hvh : ‖v_half‖ ≤ M_v + Δt_max / 2 * M_a :=
    ((norm_add_le _ _).trans (add_le_add ((norm_borisRotationConfigCLM_apply _ v₀).le.trans hv₀)
      (norm_pow_smul_le (Δt / 4) (Δt_max / 4) (by linarith) (by linarith [hΔt.2])
        ((R1.le_opNorm a₀).trans (mul_le_mul (opNorm_borisRotationConfigCLM_add_id_le _) ha₀
          (norm_nonneg _) zero_le_two))))).trans_eq (by ring)
  set δ_h := v_half - (v₀ + (Δt / 2) • (a₀ + Ω v₀) + (Δt ^ 2 / 8) • (Ω a₀ + Ω (Ω v₀)))
  have hδh : ‖δ_h‖ ≤ C_h * Δt ^ 3 := by
    rw [show δ_h = (R - Rq) (v₀ + (Δt / 4) • a₀) + (Δt ^ 3 / 32) • Ω (Ω a₀) by
      simp only [δ_h, v_half, Rq, sub_apply, add_apply, smul_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.comp_apply, map_add, map_smul]; module]
    have h1 := ((R - Rq).le_opNorm _).trans (mul_le_mul hRq ((norm_add_le _ _).trans (add_le_add
      hv₀ (norm_pow_smul_le (Δt / 4) (Δt_max / 4) (by linarith) (by linarith [hΔt.2]) ha₀)))
      (norm_nonneg _) (by positivity))
    have h2 := norm_pow_smul_le (Δt ^ 3 / 32) (Δt ^ 3 / 32) (by positivity) le_rfl (hΩ2 ha₀)
    exact ((norm_add_le _ _).trans (add_le_add h1 h2)).trans_eq (by ring)
  have hxb : ‖Δt • v_half - (Δt • v₀ + (Δt ^ 2 / 2) • (a₀ + Ω v₀))‖ ≤ C_x * Δt ^ 3 := by
    rw [show Δt • v_half - (Δt • v₀ + (Δt ^ 2 / 2) • (a₀ + Ω v₀)) =
        (Δt ^ 3 / 8) • (Ω a₀ + Ω (Ω v₀)) + Δt • δ_h by dsimp only [δ_h]; module]
    have h1 := norm_pow_smul_le (Δt ^ 3 / 8) (Δt ^ 3 / 8) (by positivity) le_rfl
      ((norm_add_le _ _).trans (add_le_add (hΩ1 ha₀) (hΩ2 hv₀)))
    exact ((norm_add_le _ _).trans
      (add_le_add h1 (norm_pow_smul_le Δt Δt_max hΔt0 hΔt.2 hδh))).trans_eq (by ring)
  have hxd : ‖Δt • v_half - Δt • v₀‖ ≤ C_d * Δt ^ 2 := by
    rw [show Δt • v_half - Δt • v₀ = (Δt ^ 2 / 2) • (a₀ + Ω v₀) +
        (Δt • v_half - (Δt • v₀ + (Δt ^ 2 / 2) • (a₀ + Ω v₀))) by abel]
    have h1 := norm_pow_smul_le (Δt ^ 2 / 2) (Δt ^ 2 / 2) (by positivity) le_rfl
      ((norm_add_le _ _).trans (add_le_add ha₀ (hΩ1 hv₀)))
    have h2 : ‖Δt • v_half - (Δt • v₀ + (Δt ^ 2 / 2) • (a₀ + Ω v₀))‖ ≤ C_x * Δt_max * Δt ^ 2 :=
      hxb.trans ((show C_x * Δt ^ 3 = C_x * Δt * Δt ^ 2 by ring).le.trans
        (by have : 0 ≤ C_x := by positivity
            gcongr; exact hΔt.2))
    exact ((norm_add_le _ _).trans (add_le_add h1 h2)).trans_eq (by ring)
  exact ⟨hvh, hδh, hxb, hxd⟩

private lemma exists_boris_second_step_bound {N_p : ℕ} (q_e m_e : ℝ)
    (B_ext : EuclideanSpace ℝ (Fin 3)) {Δt_max M_v M_a M_d M_a1 M_vh C_h C_a : ℝ}
    (hT : 0 ≤ Δt_max) (hMv : 0 ≤ M_v) (hMa : 0 ≤ M_a) (hMd : 0 ≤ M_d) (hMa1 : 0 ≤ M_a1)
    (hMvh : 0 ≤ M_vh) (hCh : 0 ≤ C_h) (hCa : 0 ≤ C_a) :
    ∃ C_v ≥ 0, ∀ {Δt : ℝ}, Δt ∈ Icc (0 : ℝ) Δt_max →
      ∀ {v₀ a₀ a₁ d₀ v_half : ParticleConfig3D N_p},
        ‖v₀‖ ≤ M_v → ‖a₀‖ ≤ M_a → ‖d₀‖ ≤ M_d → ‖a₁‖ ≤ M_a1 → ‖v_half‖ ≤ M_vh →
        let R := borisRotationConfigCLM N_p ((q_e * Δt / (4 * m_e)) • B_ext)
        let Ω := magCrossCLM N_p q_e m_e B_ext
        ‖v_half - (v₀ + (Δt / 2) • (a₀ + Ω v₀) + (Δt ^ 2 / 8) • (Ω a₀ + Ω (Ω v₀)))‖ ≤
          C_h * Δt ^ 3 →
        ‖a₁ - a₀ - Δt • d₀‖ ≤ C_a * Δt ^ 2 →
        ‖(R v_half + (Δt / 4) • ((R + ContinuousLinearMap.id ℝ (ParticleConfig3D N_p)) a₁)) -
            (v₀ + Δt • (a₀ + Ω v₀) + (Δt ^ 2 / 2) • (d₀ + Ω (a₀ + Ω v₀)))‖ ≤ C_v * Δt ^ 3 := by
  set ω := |q_e| / |m_e| * ‖B_ext‖
  set ρ := 2 * (1 + ω / 4 * Δt_max) * (ω / 4) ^ 3
  set C_v := ρ * (M_vh + Δt_max / 4 * M_a1) + C_h + C_a / 2 + Δt_max / 2 * (ω * C_h) +
    Δt_max / 8 * (ω * C_a) + Δt_max ^ 2 / 8 * (ω ^ 2 * C_h) +
    (ω ^ 2 * M_a + ω ^ 3 * M_v + ω * M_d) / 8 +
    Δt_max / 64 * (ω ^ 3 * M_a + ω ^ 4 * M_v) + ω ^ 2 * M_a1 / 32
  have hω : 0 ≤ ω := by positivity
  refine ⟨C_v, by positivity, fun {Δt} hΔt {v₀ a₀ a₁ d₀ v_half} hv₀ ha₀ hd₀ ha₁ hvh hδh hδa ↦ ?_⟩
  let R := borisRotationConfigCLM N_p ((q_e * Δt / (4 * m_e)) • B_ext)
  let Ω := magCrossCLM N_p q_e m_e B_ext
  change ‖(R v_half + (Δt / 4) • ((R + ContinuousLinearMap.id ℝ (ParticleConfig3D N_p)) a₁)) -
      (v₀ + Δt • (a₀ + Ω v₀) + (Δt ^ 2 / 2) • (d₀ + Ω (a₀ + Ω v₀)))‖ ≤ C_v * Δt ^ 3
  have hΔt0 : 0 ≤ Δt := hΔt.1
  have hΩ1 : ∀ {z M}, ‖z‖ ≤ M → ‖Ω z‖ ≤ ω * M := fun hz ↦
    (Ω.le_opNorm _).trans (mul_le_mul (opNorm_magCrossCLM_le q_e m_e B_ext) hz (norm_nonneg _) hω)
  have hΩ2 : ∀ {z M}, ‖z‖ ≤ M → ‖Ω (Ω z)‖ ≤ ω ^ 2 * M := fun hz ↦ (hΩ1 (hΩ1 hz)).trans_eq (by ring)
  have hΩ3 : ∀ {z M}, ‖z‖ ≤ M → ‖Ω (Ω (Ω z))‖ ≤ ω ^ 3 * M := fun hz ↦
    (hΩ1 (hΩ2 hz)).trans_eq (by ring)
  have hΩ4 : ∀ {z M}, ‖z‖ ≤ M → ‖Ω (Ω (Ω (Ω z)))‖ ≤ ω ^ 4 * M := fun hz ↦
    (hΩ1 (hΩ3 hz)).trans_eq (by ring)
  let Rq := ContinuousLinearMap.id ℝ (ParticleConfig3D N_p) + (Δt / 2) • Ω + (Δt ^ 2 / 8) • Ω.comp Ω
  set δ_h := v_half - (v₀ + (Δt / 2) • (a₀ + Ω v₀) + (Δt ^ 2 / 8) • (Ω a₀ + Ω (Ω v₀)))
  set δ_a := a₁ - a₀ - Δt • d₀
  have hdecomp :
      (R v_half + (Δt / 4) • ((R + ContinuousLinearMap.id ℝ (ParticleConfig3D N_p)) a₁)) -
      (v₀ + Δt • (a₀ + Ω v₀) + (Δt ^ 2 / 2) • (d₀ + Ω (a₀ + Ω v₀))) =
      (R - Rq) (v_half + (Δt / 4) • a₁) + δ_h + (Δt / 2) • δ_a + (Δt / 2) • Ω δ_h +
        (Δt ^ 2 / 8) • Ω δ_a + (Δt ^ 2 / 8) • Ω (Ω δ_h) +
        (Δt ^ 3 / 8) • (Ω (Ω a₀) + Ω (Ω (Ω v₀)) + Ω d₀) +
        (Δt ^ 4 / 64) • (Ω (Ω (Ω a₀)) + Ω (Ω (Ω (Ω v₀)))) + (Δt ^ 3 / 32) • Ω (Ω a₁) := by
    have hvh' : v_half = v₀ + (Δt / 2) • (a₀ + Ω v₀) + (Δt ^ 2 / 8) • (Ω a₀ + Ω (Ω v₀)) + δ_h := by
      dsimp only [δ_h]; abel
    have ha1' : a₁ = a₀ + Δt • d₀ + δ_a := by dsimp only [δ_a]; abel
    rw [show R v_half +
        (Δt / 4) • ((R + ContinuousLinearMap.id ℝ (ParticleConfig3D N_p)) a₁) =
        (R - Rq) (v_half + (Δt / 4) • a₁) + Rq (v_half + (Δt / 4) • a₁) + (Δt / 4) • a₁ by
      simp only [sub_apply, add_apply, ContinuousLinearMap.id_apply, map_add, map_smul]; module]
    conv_lhs => enter [1, 1, 2]; rw [hvh', ha1']
    conv_lhs => enter [1, 2]; rw [ha1']
    simp only [Rq, add_apply, smul_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.comp_apply, map_add, map_smul]
    rw [show a₁ = a₀ + Δt • d₀ + δ_a from ha1']; simp only [map_add, map_smul]; module
  rw [hdecomp]
  have hRq : ‖R - Rq‖ ≤ ρ * Δt ^ 3 := norm_borisRotationConfigCLM_sub_quadratic_le q_e m_e B_ext hΔt
  have ht1 := ((R - Rq).le_opNorm _).trans (mul_le_mul hRq ((norm_add_le _ _).trans (add_le_add
    hvh (norm_pow_smul_le (Δt / 4) (Δt_max / 4) (by linarith) (by linarith [hΔt.2]) ha₁)))
    (norm_nonneg _) (by positivity))
  have ht3 := norm_pow_smul_le (Δt / 2) (Δt / 2) (by linarith) le_rfl hδa
  have ht4 := norm_pow_smul_le (Δt / 2) (Δt_max / 2) (by linarith) (by linarith [hΔt.2]) (hΩ1 hδh)
  have ht5 : ‖(Δt ^ 2 / 8) • Ω δ_a‖ ≤ Δt_max / 8 * (ω * C_a) * Δt ^ 3 :=
    (norm_pow_smul_le (Δt ^ 2 / 8) (Δt ^ 2 / 8) (by positivity) le_rfl (hΩ1 hδa)).trans
      ((show Δt ^ 2 / 8 * (ω * (C_a * Δt ^ 2)) = Δt * ((ω * C_a) / 8 * Δt ^ 3) by ring).le.trans
        ((mul_le_mul_of_nonneg_right hΔt.2 (by positivity)).trans_eq (by ring)))
  have ht6 := norm_pow_smul_le (Δt ^ 2 / 8) (Δt_max ^ 2 / 8) (by positivity)
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ hΔt0 hΔt.2 2) (by norm_num)) (hΩ2 hδh)
  have ht7 := norm_pow_smul_le (Δt ^ 3 / 8) (Δt ^ 3 / 8) (by positivity) le_rfl
    ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add (hΩ2 ha₀) (hΩ3 hv₀))) (hΩ1 hd₀)))
  have ht8 := norm_pow_smul_le (Δt ^ 4 / 64) (Δt_max / 64 * Δt ^ 3) (by positivity)
    ((show Δt ^ 4 / 64 = Δt / 64 * Δt ^ 3 by ring).le.trans (by gcongr; exact hΔt.2))
    ((norm_add_le _ _).trans (add_le_add (hΩ3 ha₀) (hΩ4 hv₀)))
  have ht9 := norm_pow_smul_le (Δt ^ 3 / 32) (Δt ^ 3 / 32) (by positivity) le_rfl (hΩ2 ha₁)
  exact ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add ht1 hδh)) ht3)) ht4)) ht5)) ht6)) ht7)) ht8)) ht9)).trans_eq (by ring)

private lemma flow_pos_vel_bounds {N_p : ℕ} (q_e m_e : ℝ)
    {E_self : ParticleConfig3D N_p → ParticleConfig3D N_p} {K_self : ℝ≥0}
    (hself : LipschitzWith K_self E_self)
    {E_ext : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {K_ext : ℝ≥0}
    (hext : LipschitzWith K_ext E_ext) (B_ext : EuclideanSpace ℝ (Fin 3))
    {R Δt Δt_max : ℝ} (hR : 0 ≤ R) (hΔt : Δt ∈ Icc (0 : ℝ) Δt_max)
    {u : PhaseSpace3D N_p} (hu : ‖u‖ ≤ R) :
    let V := lorentzPhaseVectorField q_e m_e E_self E_ext B_ext
    let hv' := lipschitzWith_lorentzPhaseVectorField q_e m_e hself hext B_ext
    let a := elecAccel q_e m_e E_self E_ext
    let Ω := magCrossCLM N_p q_e m_e B_ext
    let K_f : ℝ := (lorentzPhaseLipschitzConst q_e m_e K_self K_ext B_ext : ℝ)
    let R₁ := Real.exp (K_f * Δt_max) * (R + Δt_max * ‖a 0‖)
    let M_a := ‖a 0‖ + |q_e| / |m_e| * ((K_self : ℝ) + (K_ext : ℝ)) * R₁
    let M_vp := M_a + |q_e| / |m_e| * ‖B_ext‖ * R₁
    let φ : ℝ → PhaseSpace3D N_p := fun s ↦ TauCeti.flowOfLipschitz V hv' s u
    (∀ s ∈ Icc (0 : ℝ) Δt, ‖φ s‖ ≤ R₁) ∧
    (∀ s ∈ Icc (0 : ℝ) Δt, ‖phasePos (φ s) - phasePos u‖ ≤ R₁ * s) ∧
    (∀ s ∈ Icc (0 : ℝ) Δt, ‖phaseVel (φ s) - phaseVel u‖ ≤ M_vp * s) ∧
    (∀ s ∈ Icc (0 : ℝ) Δt, ‖phasePos (φ s) - phasePos u - s • phaseVel u‖ ≤ M_vp * s ^ 2) ∧
    (∀ s, HasDerivAt (fun τ ↦ phasePos (φ τ)) (phaseVel (φ s)) s) ∧
    (∀ s, HasDerivAt (fun τ ↦ phaseVel (φ τ)) (a (phasePos (φ s)) + Ω (phaseVel (φ s))) s) := by
  intro V hv' a Ω K_f R₁ M_a M_vp φ
  have hΔt_max : 0 ≤ Δt_max := hΔt.1.trans hΔt.2
  have hKa : 0 ≤ |q_e| / |m_e| * ((K_self : ℝ) + (K_ext : ℝ)) := by positivity
  have hω : 0 ≤ |q_e| / |m_e| * ‖B_ext‖ := by positivity
  have hV0 : ‖V 0‖ = ‖a 0‖ := by
    rw [show V 0 = inrPhaseCLM N_p (a 0) by
      refine phaseState_ext (by simp [V]) ?_; ext i d; simp [V, a, VlasovPoisson.lorentzAccel_def]]
    exact norm_inrPhaseCLM_apply (a 0)
  have hφ : ∀ s ∈ Icc (0 : ℝ) Δt, ‖φ s‖ ≤ R₁ := fun s hs ↦ by
    have h1 := norm_flowOfLipschitz_le hv' hs.1 u; rw [hV0] at h1
    have hs0 : 0 ≤ s := hs.1
    exact h1.trans (mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hs.2.trans hΔt.2)
      (NNReal.coe_nonneg _))) (add_le_add hu (mul_le_mul_of_nonneg_right (hs.2.trans hΔt.2)
      (norm_nonneg _))) (by positivity) (Real.exp_nonneg _))
  have hxs_d : ∀ s, HasDerivAt (fun τ ↦ phasePos (φ τ)) (phaseVel (φ s)) s := fun s ↦ by
    rw [show (fun τ ↦ phasePos (φ τ)) = (phasePosCLM N_p) ∘ φ from
      funext fun τ ↦ (phasePosCLM_apply (φ τ)).symm]
    exact ((phasePosCLM N_p).hasFDerivAt.comp_hasDerivAt s
      (TauCeti.hasDerivAt_flowOfLipschitz hv' u s)).congr_deriv (by
      rw [phasePosCLM_apply, lorentzPhaseVectorField_eq_elecAccel_add_mag, phasePos_mkPhaseState])
  have hvs_d : ∀ s, HasDerivAt (fun τ ↦ phaseVel (φ τ))
      (a (phasePos (φ s)) + Ω (phaseVel (φ s))) s := fun s ↦ by
    rw [show (fun τ ↦ phaseVel (φ τ)) = (phaseVelCLM N_p) ∘ φ from
      funext fun τ ↦ (phaseVelCLM_apply (φ τ)).symm]
    exact ((phaseVelCLM N_p).hasFDerivAt.comp_hasDerivAt s
      (TauCeti.hasDerivAt_flowOfLipschitz hv' u s)).congr_deriv (by
      rw [phaseVelCLM_apply, lorentzPhaseVectorField_eq_elecAccel_add_mag, phaseVel_mkPhaseState])
  have hpos_le : ∀ s ∈ Icc (0 : ℝ) Δt, ‖phasePos (φ s)‖ ≤ R₁ := fun s hs ↦
    (norm_phasePos_le (φ s)).trans (hφ s hs)
  have hvel_le : ∀ s ∈ Icc (0 : ℝ) Δt, ‖phaseVel (φ s)‖ ≤ R₁ := fun s hs ↦
    (norm_phaseVel_le (φ s)).trans (hφ s hs)
  have ha_le : ∀ x, ‖x‖ ≤ R₁ → ‖a x‖ ≤ M_a := fun x hx ↦ by
    rw [show a x = (a x - a 0) + a 0 by abel]
    have h1 := (by simpa using norm_elecAccel_sub_le q_e m_e hself hext x 0 :
      ‖a x - a 0‖ ≤ |q_e| / |m_e| * ((K_self : ℝ) + (K_ext : ℝ)) * ‖x‖).trans
      (mul_le_mul_of_nonneg_left hx hKa)
    exact (norm_add_le _ _).trans (by linarith)
  have hdx : ∀ s ∈ Icc (0 : ℝ) Δt, ‖phasePos (φ s) - phasePos u‖ ≤ R₁ * s := fun s hs ↦
    mvt_zero_bound (g := fun τ ↦ phasePos (φ τ) - phasePos u) hs.1 (by simp [φ])
      (fun τ ↦ (hxs_d τ).sub_const _) (fun τ hτ ↦ hvel_le τ ⟨hτ.1, hτ.2.trans hs.2⟩)
  have hdv : ∀ s ∈ Icc (0 : ℝ) Δt, ‖phaseVel (φ s) - phaseVel u‖ ≤ M_vp * s := fun s hs ↦
    mvt_zero_bound (g := fun τ ↦ phaseVel (φ τ) - phaseVel u) hs.1 (by simp [φ])
      (fun τ ↦ (hvs_d τ).sub_const _) fun τ hτ ↦
      (norm_add_le _ _).trans (add_le_add (ha_le _ (hpos_le τ ⟨hτ.1, hτ.2.trans hs.2⟩))
        ((Ω.le_opNorm _).trans (mul_le_mul (opNorm_magCrossCLM_le q_e m_e B_ext)
          (hvel_le τ ⟨hτ.1, hτ.2.trans hs.2⟩) (norm_nonneg _) hω)))
  have hdx1 : ∀ s ∈ Icc (0 : ℝ) Δt,
      ‖phasePos (φ s) - phasePos u - s • phaseVel u‖ ≤ M_vp * s ^ 2 := fun s hs ↦ by
    have h0 : phasePos (φ 0) = phasePos u := by simp [φ]
    have h := mvt_linear_bound (phaseVel u) hs.1 (by positivity : 0 ≤ M_vp) hxs_d
      (fun τ hτ ↦ hdv τ ⟨hτ.1, hτ.2.trans hs.2⟩)
    rwa [h0] at h
  exact ⟨hφ, hdx, hdv, hdx1, hxs_d, hvs_d⟩

/-! ### 3. State Local Truncation Error (`O(Δt³)`) -/

/-- Second-order (`p = 2`, `O(Δt³)`) state local truncation error between the exact continuous
Newton–Lorentz flow `TauCeti.flowOfLipschitz` and one `borisStep` on any bounded phase-space ball
`‖u‖ ≤ R` and step range `0 ≤ Δt ≤ Δt_max` (`parapif.tex`, Section 6.2.3). -/
theorem norm_flowOfLipschitz_sub_borisStep_le {N_p : ℕ} (q_e m_e : ℝ)
    {E_self : ParticleConfig3D N_p → ParticleConfig3D N_p} {K_self : ℝ≥0} {L_self : ℝ}
    (hs_self : ContDiff ℝ 1 E_self) (hself : LipschitzWith K_self E_self) (hL_self : 0 ≤ L_self)
    (hlip_self : ∀ x y, ‖fderiv ℝ E_self x - fderiv ℝ E_self y‖ ≤ L_self * ‖x - y‖)
    {E_ext : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {K_ext : ℝ≥0} {L_ext : ℝ}
    (hs_ext : ContDiff ℝ 1 E_ext) (hext : LipschitzWith K_ext E_ext) (hL_ext : 0 ≤ L_ext)
    (hlip_ext : ∀ a b, ‖fderiv ℝ E_ext a - fderiv ℝ E_ext b‖ ≤ L_ext * ‖a - b‖)
    (B_ext : EuclideanSpace ℝ (Fin 3)) {K_V : ℝ≥0}
    (hv : LipschitzWith K_V (lorentzPhaseVectorField q_e m_e E_self E_ext B_ext))
    {R Δt_max : ℝ} (hR : 0 ≤ R) (hΔt_max : 0 ≤ Δt_max) :
    ∃ C₀ ≥ 0, ∀ u : PhaseSpace3D N_p, ‖u‖ ≤ R → ∀ Δt ∈ Icc (0 : ℝ) Δt_max,
      ‖TauCeti.flowOfLipschitz (lorentzPhaseVectorField q_e m_e E_self E_ext B_ext) hv Δt u -
          borisStep q_e m_e E_self E_ext B_ext Δt u‖ ≤ C₀ * Δt ^ 3 := by
  let V := lorentzPhaseVectorField q_e m_e E_self E_ext B_ext
  let hv' := lipschitzWith_lorentzPhaseVectorField q_e m_e hself hext B_ext
  let a := elecAccel q_e m_e E_self E_ext
  let Ω := magCrossCLM N_p q_e m_e B_ext
  have hd_self : Differentiable ℝ E_self := hs_self.differentiable one_ne_zero
  have hd_ext : Differentiable ℝ E_ext := hs_ext.differentiable one_ne_zero
  have hd_a : Differentiable ℝ a := differentiable_elecAccel q_e m_e hd_self hd_ext
  set K_a := |q_e| / |m_e| * ((K_self : ℝ) + (K_ext : ℝ))
  set L_a := |q_e| / |m_e| * (L_self + L_ext)
  set ω := |q_e| / |m_e| * ‖B_ext‖
  set K_f : ℝ := (lorentzPhaseLipschitzConst q_e m_e K_self K_ext B_ext : ℝ)
  set R₁ := Real.exp (K_f * Δt_max) * (R + Δt_max * ‖a 0‖)
  set M_a := ‖a 0‖ + K_a * R₁; set M_vp := M_a + ω * R₁
  set B₁ := K_a * R₁ + ω * M_vp; set B₂ := L_a * R₁ ^ 2 + K_a * M_vp + ω * B₁
  set M_vh := R + Δt_max / 2 * M_a; set M_a1 := M_a + K_a * M_vh * Δt_max
  have hKa : 0 ≤ K_a := by positivity
  have hLa : 0 ≤ L_a := by positivity
  have hω : 0 ≤ ω := by positivity
  have hR₁ : R ≤ R₁ := by
    have h1 : 1 ≤ Real.exp (K_f * Δt_max) := Real.one_le_exp (by positivity)
    nlinarith [mul_nonneg hΔt_max (norm_nonneg (a 0))]
  have hMa : 0 ≤ M_a := by positivity
  obtain ⟨C_h, hCh, C_x, hCx, C_d, hCd, hhalf⟩ :=
    exists_boris_half_step_bounds (N_p := N_p) q_e m_e B_ext hΔt_max hR hMa
  set C_a := L_a * M_vh ^ 2 + K_a * C_d
  obtain ⟨C_v, hCv, hsec⟩ := exists_boris_second_step_bound (N_p := N_p) q_e m_e B_ext hΔt_max hR
    hMa (by positivity : 0 ≤ K_a * R) (by positivity : 0 ≤ M_a1) (by positivity : 0 ≤ M_vh) hCh
    (by positivity : 0 ≤ C_a)
  refine ⟨B₁ + C_x + B₂ + C_v, by positivity, fun u hu Δt hΔt ↦ ?_⟩
  rw [TauCeti.flowOfLipschitz_congr hv hv']
  set x₀ := phasePos u; set v₀ := phaseVel u; set a₀ := a x₀
  set v₀' := a₀ + Ω v₀; set v₀'' := fderiv ℝ a x₀ v₀ + Ω v₀'
  have hx₀ : ‖x₀‖ ≤ R := (norm_phasePos_le u).trans hu
  have hv₀ : ‖v₀‖ ≤ R := (norm_phaseVel_le u).trans hu
  have hΩ : ∀ z, ‖Ω z‖ ≤ ω * ‖z‖ := fun z ↦
    (Ω.le_opNorm z).trans (mul_le_mul_of_nonneg_right (opNorm_magCrossCLM_le q_e m_e B_ext)
      (norm_nonneg z))
  have ha_lip : ∀ x y, ‖a x - a y‖ ≤ K_a * ‖x - y‖ := norm_elecAccel_sub_le q_e m_e hself hext
  have hDa_le : ∀ x, ‖fderiv ℝ a x‖ ≤ K_a := norm_fderiv_elecAccel_le q_e m_e hself hext
  have hDa_lip : ∀ x y, ‖fderiv ℝ a x - fderiv ℝ a y‖ ≤ L_a * ‖x - y‖ :=
    norm_fderiv_elecAccel_sub_le q_e m_e hd_self hL_self hlip_self hd_ext hL_ext hlip_ext
  have ha₀ : ‖a₀‖ ≤ M_a := by
    rw [show a₀ = (a x₀ - a 0) + a 0 by dsimp only [a₀]; abel]
    exact (norm_add_le _ _).trans (by
      linarith [(by simpa using ha_lip x₀ 0 : ‖a x₀ - a 0‖ ≤ K_a * ‖x₀‖).trans
        (mul_le_mul_of_nonneg_left (hx₀.trans hR₁) hKa)])
  obtain ⟨_, hdx, hdv, hdx1, hxs_d, hvs_d⟩ :=
    flow_pos_vel_bounds q_e m_e hself hext B_ext hR hΔt hu
  let φ : ℝ → PhaseSpace3D N_p := fun s ↦ TauCeti.flowOfLipschitz V hv' s u
  have hx0 : phasePos (φ 0) = x₀ := by simp [φ, x₀]
  have hv0 : phaseVel (φ 0) = v₀ := by simp [φ, v₀]
  have hev : ∀ s ∈ Icc (0 : ℝ) Δt, ‖phaseVel (φ s) - v₀ - s • v₀'‖ ≤ B₁ * s ^ 2 := fun s hs ↦ by
    have h := mvt_linear_bound v₀' hs.1 (by positivity : 0 ≤ B₁) hvs_d fun τ hτ ↦ by
      have hτ' : τ ∈ Icc (0 : ℝ) Δt := ⟨hτ.1, hτ.2.trans hs.2⟩
      rw [show a (phasePos (φ τ)) + Ω (phaseVel (φ τ)) - v₀' =
          (a (phasePos (φ τ)) - a₀) + Ω (phaseVel (φ τ) - v₀) by
        dsimp only [v₀']; rw [map_sub]; abel]
      exact ((norm_add_le _ _).trans (add_le_add
        ((ha_lip _ _).trans (mul_le_mul_of_nonneg_left (hdx τ hτ') hKa))
        ((hΩ _).trans (mul_le_mul_of_nonneg_left (hdv τ hτ') hω)))).trans_eq (by ring)
    rwa [hv0] at h
  have hrx : ‖phasePos (φ Δt) - x₀ - Δt • v₀ - (Δt ^ 2 / 2) • v₀'‖ ≤ B₁ * Δt ^ 3 := by
    have h := mvt_quad_bound v₀ v₀' hΔt.1 (by positivity : 0 ≤ B₁) hxs_d hev; rwa [hx0] at h
  have hrv : ‖phaseVel (φ Δt) - v₀ - Δt • v₀' - (Δt ^ 2 / 2) • v₀''‖ ≤ B₂ * Δt ^ 3 := by
    have h := mvt_quad_bound v₀' v₀'' hΔt.1 (by positivity : 0 ≤ B₂) hvs_d fun τ hτ ↦ by
      rw [show a (phasePos (φ τ)) + Ω (phaseVel (φ τ)) - v₀' - τ • v₀'' =
          (a (phasePos (φ τ)) - a x₀ - fderiv ℝ a x₀ (phasePos (φ τ) - x₀)) +
            fderiv ℝ a x₀ (phasePos (φ τ) - x₀ - τ • v₀) + Ω (phaseVel (φ τ) - v₀ - τ • v₀') by
        dsimp only [v₀', v₀'', a₀]; simp only [map_sub, map_add, map_smul, smul_add]; abel]
      have h1 := (norm_sub_sub_fderiv_le_on convex_univ hd_a hLa (fun x _ y _ ↦ hDa_lip x y)
        (mem_univ x₀) (mem_univ _)).trans (mul_le_mul_of_nonneg_left
        ((pow_le_pow_left₀ (norm_nonneg _) (hdx τ hτ) 2).trans_eq (mul_pow _ _ 2)) hLa)
      have h2 := ((fderiv ℝ a x₀).le_opNorm _).trans
        (mul_le_mul (hDa_le x₀) (hdx1 τ hτ) (norm_nonneg _) hKa)
      have h3 := (hΩ _).trans (mul_le_mul_of_nonneg_left (hev τ hτ) hω)
      exact ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
        (add_le_add h1 h2)) h3)).trans_eq (by ring)
    rwa [hv0] at h
  set v_half := borisHalfVelStep q_e m_e E_self E_ext B_ext Δt x₀ v₀
  set x_next := x₀ + Δt • v_half
  set v_next := borisHalfVelStep q_e m_e E_self E_ext B_ext Δt x_next v_half
  obtain ⟨hvh_le, hδh, hxb', hxd1'⟩ := hhalf hΔt hv₀ ha₀
  rw [← borisHalfVelStep_eq_linear q_e m_e B_ext Δt x₀ v₀] at hvh_le hδh hxb' hxd1'
  have hxb : ‖x_next - (x₀ + Δt • v₀ + (Δt ^ 2 / 2) • v₀')‖ ≤ C_x * Δt ^ 3 := by
    rwa [show x_next - (x₀ + Δt • v₀ + (Δt ^ 2 / 2) • v₀') =
      Δt • v_half - (Δt • v₀ + (Δt ^ 2 / 2) • (a₀ + Ω v₀)) by dsimp only [x_next, v₀']; abel]
  have hxd0 : ‖x_next - x₀‖ ≤ M_vh * Δt := by
    rw [show x_next - x₀ = Δt • v_half by dsimp only [x_next]; abel]
    exact (norm_pow_smul_le Δt Δt hΔt.1 le_rfl hvh_le).trans_eq (mul_comm _ _)
  have hxd1 : ‖x_next - x₀ - Δt • v₀‖ ≤ C_d * Δt ^ 2 := by
    rwa [show x_next - x₀ - Δt • v₀ = Δt • v_half - Δt • v₀ by dsimp only [x_next]; abel]
  have hδa : ‖a x_next - a₀ - Δt • fderiv ℝ a x₀ v₀‖ ≤ C_a * Δt ^ 2 := by
    rw [show a x_next - a₀ - Δt • fderiv ℝ a x₀ v₀ =
        (a x_next - a x₀ - fderiv ℝ a x₀ (x_next - x₀)) + fderiv ℝ a x₀ (x_next - x₀ - Δt • v₀) by
      dsimp only [a₀]; simp only [map_sub, map_smul]; abel]
    have h1 := (norm_sub_sub_fderiv_le_on convex_univ hd_a hLa (fun x _ y _ ↦ hDa_lip x y)
      (mem_univ x₀) (mem_univ x_next)).trans (mul_le_mul_of_nonneg_left
      ((pow_le_pow_left₀ (norm_nonneg _) hxd0 2).trans_eq (mul_pow _ _ 2)) hLa)
    have h2 := ((fderiv ℝ a x₀).le_opNorm _).trans
      (mul_le_mul (hDa_le x₀) hxd1 (norm_nonneg _) hKa)
    exact ((norm_add_le _ _).trans (add_le_add h1 h2)).trans_eq (by ring)
  have ha1_le : ‖a x_next‖ ≤ M_a1 := by
    rw [show a x_next = a₀ + (a x_next - a x₀) by dsimp only [a₀]; abel]
    exact (norm_add_le _ _).trans (add_le_add ha₀ ((ha_lip x_next x₀).trans
      ((mul_le_mul_of_nonneg_left (hxd0.trans (mul_le_mul_of_nonneg_left hΔt.2
        (by positivity))) hKa).trans_eq (by ring))))
  have hvb : ‖v_next - (v₀ + Δt • v₀' + (Δt ^ 2 / 2) • v₀'')‖ ≤ C_v * Δt ^ 3 := by
    have h := hsec hΔt hv₀ ha₀ (((fderiv ℝ a x₀).le_opNorm v₀).trans
      (mul_le_mul (hDa_le x₀) hv₀ (norm_nonneg _) hKa)) ha1_le hvh_le hδh hδa
    rwa [← borisHalfVelStep_eq_linear q_e m_e B_ext Δt x_next v_half] at h
  have hpos_err : ‖phasePos (φ Δt - borisStep q_e m_e E_self E_ext B_ext Δt u)‖ ≤
      (B₁ + C_x) * Δt ^ 3 := by
    rw [phasePos_sub, show phasePos (borisStep q_e m_e E_self E_ext B_ext Δt u) = x_next by
        simp [borisStep_def, x_next, v_half, x₀, v₀],
      show phasePos (φ Δt) - x_next = (phasePos (φ Δt) - x₀ - Δt • v₀ - (Δt ^ 2 / 2) • v₀') -
        (x_next - (x₀ + Δt • v₀ + (Δt ^ 2 / 2) • v₀')) by abel]
    exact ((norm_sub_le _ _).trans (add_le_add hrx hxb)).trans_eq (by ring)
  have hvel_err : ‖phaseVel (φ Δt - borisStep q_e m_e E_self E_ext B_ext Δt u)‖ ≤
      (B₂ + C_v) * Δt ^ 3 := by
    rw [phaseVel_sub, show phaseVel (borisStep q_e m_e E_self E_ext B_ext Δt u) = v_next by
        simp [borisStep_def, v_next, x_next, v_half, x₀, v₀],
      show phaseVel (φ Δt) - v_next = (phaseVel (φ Δt) - v₀ - Δt • v₀' - (Δt ^ 2 / 2) • v₀'') -
        (v_next - (v₀ + Δt • v₀' + (Δt ^ 2 / 2) • v₀'')) by abel]
    exact ((norm_sub_le _ _).trans (add_le_add hrv hvb)).trans_eq (by ring)
  exact ((norm_le_add_phasePos_phaseVel _).trans (add_le_add hpos_err hvel_err)).trans_eq (by ring)

/-- Second-order (`p = 2`, `O(Δt³)`) state local truncation error for `velocityVerletStep` on any
bounded phase-space ball `‖u‖ ≤ R` and `0 ≤ Δt ≤ Δt_max`. -/
theorem norm_flowOfLipschitz_sub_velocityVerletStep_le {N_p : ℕ} (q_e m_e : ℝ)
    {E_self : ParticleConfig3D N_p → ParticleConfig3D N_p} {K_self : ℝ≥0} {L_self : ℝ}
    (hs_self : ContDiff ℝ 1 E_self) (hself : LipschitzWith K_self E_self) (hL_self : 0 ≤ L_self)
    (hlip_self : ∀ x y, ‖fderiv ℝ E_self x - fderiv ℝ E_self y‖ ≤ L_self * ‖x - y‖)
    {E_ext : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {K_ext : ℝ≥0} {L_ext : ℝ}
    (hs_ext : ContDiff ℝ 1 E_ext) (hext : LipschitzWith K_ext E_ext) (hL_ext : 0 ≤ L_ext)
    (hlip_ext : ∀ a b, ‖fderiv ℝ E_ext a - fderiv ℝ E_ext b‖ ≤ L_ext * ‖a - b‖)
    {K_V : ℝ≥0} (hv : LipschitzWith K_V (lorentzPhaseVectorField q_e m_e E_self E_ext 0))
    {R Δt_max : ℝ} (hR : 0 ≤ R) (hΔt_max : 0 ≤ Δt_max) :
    ∃ C₀ ≥ 0, ∀ u : PhaseSpace3D N_p, ‖u‖ ≤ R → ∀ Δt ∈ Icc (0 : ℝ) Δt_max,
      ‖TauCeti.flowOfLipschitz (lorentzPhaseVectorField q_e m_e E_self E_ext 0) hv Δt u -
          velocityVerletStep q_e m_e E_self E_ext Δt u‖ ≤ C₀ * Δt ^ 3 := by
  obtain ⟨C₀, hC₀, hbound⟩ := norm_flowOfLipschitz_sub_borisStep_le q_e m_e hs_self hself hL_self
    hlip_self hs_ext hext hL_ext hlip_ext 0 hv hR hΔt_max
  exact ⟨C₀, hC₀, fun u hu Δt hΔt ↦ by rw [← borisStep_zero_bfield]; exact hbound u hu Δt hΔt⟩

/-! ### 4. Fréchet-Derivative Local Truncation Error (`O(Δt³)`) -/

private lemma exists_borisStepCLM_sub_quadratic_le {N_p : ℕ} (q_e m_e : ℝ)
    (B_ext : EuclideanSpace ℝ (Fin 3)) {Δt_max K_a H_b C_A : ℝ}
    (hT : 0 ≤ Δt_max) (hKa : 0 ≤ K_a) (hHb : 0 ≤ H_b) (hCA : 0 ≤ C_A) :
    ∃ C_B ≥ 0, ∀ {Δt : ℝ}, Δt ∈ Icc (0 : ℝ) Δt_max →
      ∀ {A₀ A₁ H₀ : ParticleConfig3D N_p →L[ℝ] ParticleConfig3D N_p},
        ‖A₀‖ ≤ K_a → ‖A₁‖ ≤ K_a → ‖H₀‖ ≤ H_b → ‖A₁ - A₀ - Δt • H₀‖ ≤ C_A * Δt ^ 2 →
        let Ω := magCrossCLM N_p q_e m_e B_ext
        let J₀ := phaseJacobianCLM Ω A₀
        let J₀' := (inrPhaseCLM N_p).comp (H₀.comp (phasePosCLM N_p))
        ‖(borisKickCLM ((q_e * Δt / (4 * m_e)) • B_ext) Δt A₁).comp
            ((driftCLM N_p Δt).comp (borisKickCLM ((q_e * Δt / (4 * m_e)) • B_ext) Δt A₀)) -
            (ContinuousLinearMap.id ℝ (PhaseSpace3D N_p) + Δt • J₀ +
              (Δt ^ 2 / 2) • (J₀' + J₀.comp J₀))‖ ≤ C_B * Δt ^ 3 := by
  set M_vh := 1 + Δt_max / 2 * K_a
  obtain ⟨C_h, hCh, C_x, hCx, C_d, hCd, hhalf⟩ :=
    exists_boris_half_step_bounds (N_p := N_p) q_e m_e B_ext hT zero_le_one hKa
  set M_a1 := K_a * (1 + Δt_max * M_vh)
  set C_a := C_A * (1 + Δt_max * M_vh) + H_b * M_vh + K_a * C_d
  obtain ⟨C_v, hCv, hsec⟩ := exists_boris_second_step_bound (N_p := N_p) q_e m_e B_ext hT
    zero_le_one hKa (by positivity : 0 ≤ H_b + K_a) (by positivity : 0 ≤ M_a1)
    (by positivity : 0 ≤ M_vh) hCh (by positivity : 0 ≤ C_a)
  refine ⟨C_x + C_v, by positivity, fun {Δt} hΔt {A₀ A₁ H₀} hA₀ hA₁ hH₀ hA_diff ↦ ?_⟩
  let Ω := magCrossCLM N_p q_e m_e B_ext
  let J₀ := phaseJacobianCLM Ω A₀
  let J₀' := (inrPhaseCLM N_p).comp (H₀.comp (phasePosCLM N_p))
  change ‖(borisKickCLM ((q_e * Δt / (4 * m_e)) • B_ext) Δt A₁).comp
      ((driftCLM N_p Δt).comp (borisKickCLM ((q_e * Δt / (4 * m_e)) • B_ext) Δt A₀)) -
      (ContinuousLinearMap.id ℝ (PhaseSpace3D N_p) + Δt • J₀ +
        (Δt ^ 2 / 2) • (J₀' + J₀.comp J₀))‖ ≤ (C_x + C_v) * Δt ^ 3
  have hΔt0 : 0 ≤ Δt := hΔt.1
  let T := (borisKickCLM ((q_e * Δt / (4 * m_e)) • B_ext) Δt A₁).comp
    ((driftCLM N_p Δt).comp (borisKickCLM ((q_e * Δt / (4 * m_e)) • B_ext) Δt A₀)) -
    (ContinuousLinearMap.id ℝ (PhaseSpace3D N_p) + Δt • J₀ + (Δt ^ 2 / 2) • (J₀' + J₀.comp J₀))
  refine ContinuousLinearMap.opNorm_le_bound T (by positivity) fun h ↦ ?_
  by_cases hh : h = 0
  · subst hh; simp
  have hh0 : 0 < ‖h‖ := norm_pos_iff.mpr hh
  set w := ‖h‖⁻¹ • h
  have hw : ‖w‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hh0.ne']
  suffices h1 : ‖T w‖ ≤ (C_x + C_v) * Δt ^ 3 by
    rw [show T h = ‖h‖ • T w by rw [← map_smul, smul_smul, mul_inv_cancel₀ hh0.ne', one_smul],
      norm_smul, norm_norm]
    exact (mul_le_mul_of_nonneg_left h1 hh0.le).trans_eq (mul_comm _ _)
  let R_c := borisRotationConfigCLM N_p ((q_e * Δt / (4 * m_e)) • B_ext)
  let R1 := R_c + ContinuousLinearMap.id ℝ (ParticleConfig3D N_p)
  set hx := phasePos w; set hv := phaseVel w; set a₀ := A₀ hx; set d₀ := H₀ hx + A₀ hv
  set hv₁ := R_c hv + (Δt / 4) • (R1 a₀); set hx₂ := hx + Δt • hv₁; set a₁ := A₁ hx₂
  set hv₂ := R_c hv₁ + (Δt / 4) • (R1 a₁)
  have hhx : ‖hx‖ ≤ 1 := (norm_phasePos_le w).trans hw.le
  have hhv : ‖hv‖ ≤ 1 := (norm_phaseVel_le w).trans hw.le
  have ha₀ : ‖a₀‖ ≤ K_a :=
    (A₀.le_opNorm hx).trans (by simpa using mul_le_mul hA₀ hhx (norm_nonneg _) hKa)
  have hd₀ : ‖d₀‖ ≤ H_b + K_a := (norm_add_le _ _).trans (add_le_add
    ((H₀.le_opNorm hx).trans (by simpa using mul_le_mul hH₀ hhx (norm_nonneg _) hHb))
    ((A₀.le_opNorm hv).trans (by simpa using mul_le_mul hA₀ hhv (norm_nonneg _) hKa)))
  obtain ⟨hhv₁, hδh, hxb', hxd1'⟩ := hhalf hΔt hhv ha₀
  have hxb : ‖hx₂ - (hx + Δt • hv + (Δt ^ 2 / 2) • (a₀ + Ω hv))‖ ≤ C_x * Δt ^ 3 := by
    rwa [show hx₂ - (hx + Δt • hv + (Δt ^ 2 / 2) • (a₀ + Ω hv)) =
      Δt • hv₁ - (Δt • hv + (Δt ^ 2 / 2) • (a₀ + Ω hv)) by dsimp only [hx₂]; abel]
  have hxd1 : ‖hx₂ - hx - Δt • hv‖ ≤ C_d * Δt ^ 2 := by
    rwa [show hx₂ - hx - Δt • hv = Δt • hv₁ - Δt • hv by dsimp only [hx₂]; abel]
  have hhx₂ : ‖hx₂‖ ≤ 1 + Δt_max * M_vh :=
    (norm_add_le _ _).trans (add_le_add hhx (norm_pow_smul_le Δt Δt_max hΔt0 hΔt.2 hhv₁))
  have ha₁ : ‖a₁‖ ≤ M_a1 := (A₁.le_opNorm hx₂).trans (mul_le_mul hA₁ hhx₂ (norm_nonneg _) hKa)
  have hδa : ‖a₁ - a₀ - Δt • d₀‖ ≤ C_a * Δt ^ 2 := by
    rw [show a₁ - a₀ - Δt • d₀ =
        (A₁ - A₀ - Δt • H₀) hx₂ + Δt • H₀ (Δt • hv₁) + A₀ (hx₂ - hx - Δt • hv) by
      dsimp only [a₁, a₀, d₀, hx₂]
      simp only [sub_apply, smul_apply, map_add, map_sub, map_smul]; module]
    have h1 := ((A₁ - A₀ - Δt • H₀).le_opNorm hx₂).trans
      (mul_le_mul hA_diff hhx₂ (norm_nonneg _) (by positivity))
    have h2 : ‖Δt • H₀ (Δt • hv₁)‖ ≤ H_b * M_vh * Δt ^ 2 := by
      rw [map_smul, smul_smul]
      exact (norm_pow_smul_le (Δt * Δt) (Δt * Δt) (mul_nonneg hΔt0 hΔt0) le_rfl
        ((H₀.le_opNorm hv₁).trans (mul_le_mul hH₀ hhv₁ (norm_nonneg _) hHb))).trans_eq (by ring)
    have h3 := (A₀.le_opNorm _).trans (mul_le_mul hA₀ hxd1 (norm_nonneg _) hKa)
    exact ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h1 h2))
      h3)).trans_eq (by ring)
  have hvb := hsec hΔt hhv ha₀ hd₀ ha₁ hhv₁ hδh hδa
  have hpos_eval : phasePos (T w) = hx₂ - (hx + Δt • hv + (Δt ^ 2 / 2) • (a₀ + Ω hv)) := by
    simp [T, borisKickCLM_apply, driftCLM_apply, phaseJacobianCLM, J₀, J₀', hx₂, hv₁, a₀, hx, hv,
      R_c, R1]
  have hvel_eval : phaseVel (T w) =
      hv₂ - (hv + Δt • (a₀ + Ω hv) + (Δt ^ 2 / 2) • (d₀ + Ω (a₀ + Ω hv))) := by
    simp only [T, sub_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.prod_apply, phaseVel_sub, phaseVel_add,
      phaseVel_smul, borisKickCLM_apply, driftCLM_apply, phaseJacobianCLM, J₀, J₀',
      inrPhaseCLM_apply, mkPhaseStateCLM_apply, phasePosCLM_apply, phaseVelCLM_apply,
      phasePos_mkPhaseState, phaseVel_mkPhaseState, hv₂, hx₂, hv₁, a₁, a₀, d₀, hx, hv, R_c, R1]
    module
  exact (norm_le_add_phasePos_phaseVel (T w)).trans (by
    rw [hpos_eval, hvel_eval]; exact (add_le_add hxb hvb).trans_eq (add_mul _ _ _).symm)

private lemma norm_fderiv_flow_sub_quadratic_le {N_p : ℕ} (q_e m_e : ℝ)
    {E_self : ParticleConfig3D N_p → ParticleConfig3D N_p} {K_self : ℝ≥0}
    (hs_self : ContDiff ℝ 1 E_self) (hself : LipschitzWith K_self E_self)
    {E_ext : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {K_ext : ℝ≥0}
    (hs_ext : ContDiff ℝ 1 E_ext) (hext : LipschitzWith K_ext E_ext)
    (B_ext : EuclideanSpace ℝ (Fin 3)) (u : PhaseSpace3D N_p) {H_b C_D1 C_D2 Δt Δt_max : ℝ}
    (hHb : 0 ≤ H_b) (hCD1 : 0 ≤ C_D1) (hCD2 : 0 ≤ C_D2) (hΔt : Δt ∈ Icc (0 : ℝ) Δt_max)
    {H₀ : ParticleConfig3D N_p →L[ℝ] ParticleConfig3D N_p} (hH₀ : ‖H₀‖ ≤ H_b)
    (hD1 : ∀ τ ∈ Icc (0 : ℝ) Δt,
      ‖fderiv ℝ (elecAccel q_e m_e E_self E_ext) (phasePos (TauCeti.flowOfLipschitz
        (lorentzPhaseVectorField q_e m_e E_self E_ext B_ext)
        (lipschitzWith_lorentzPhaseVectorField q_e m_e hself hext B_ext) τ u)) -
        fderiv ℝ (elecAccel q_e m_e E_self E_ext) (phasePos u)‖ ≤ C_D1 * τ)
    (hD2 : ∀ τ ∈ Icc (0 : ℝ) Δt,
      ‖fderiv ℝ (elecAccel q_e m_e E_self E_ext) (phasePos (TauCeti.flowOfLipschitz
        (lorentzPhaseVectorField q_e m_e E_self E_ext B_ext)
        (lipschitzWith_lorentzPhaseVectorField q_e m_e hself hext B_ext) τ u)) -
        fderiv ℝ (elecAccel q_e m_e E_self E_ext) (phasePos u) - τ • H₀‖ ≤ C_D2 * τ ^ 2) :
    let V := lorentzPhaseVectorField q_e m_e E_self E_ext B_ext
    let hv' := lipschitzWith_lorentzPhaseVectorField q_e m_e hself hext B_ext
    let K_f : ℝ := lorentzPhaseLipschitzConst q_e m_e K_self K_ext B_ext
    let E_f := Real.exp (K_f * Δt_max)
    let J₀ := phaseJacobianCLM (magCrossCLM N_p q_e m_e B_ext)
      (fderiv ℝ (elecAccel q_e m_e E_self E_ext) (phasePos u))
    let J₀' := (inrPhaseCLM N_p).comp (H₀.comp (phasePosCLM N_p))
    ‖fderiv ℝ (TauCeti.flowOfLipschitz V hv' Δt) u -
        (ContinuousLinearMap.id ℝ (PhaseSpace3D N_p) + Δt • J₀ +
          (Δt ^ 2 / 2) • (J₀' + J₀.comp J₀))‖ ≤
      (C_D2 * E_f + K_f * (C_D1 * E_f + K_f ^ 2 * E_f) + H_b * (K_f * E_f)) * Δt ^ 3 := by
  intro V hv' K_f E_f J₀ J₀'
  have hΔt0 : 0 ≤ Δt := hΔt.1
  have hKf : 0 ≤ K_f := NNReal.coe_nonneg _
  have hVs : ContDiff ℝ 1 V :=
    contDiff_lorentzPhaseVectorField_of_contDiff q_e m_e hs_self hs_ext B_ext
  have hd_self : Differentiable ℝ E_self := hs_self.differentiable one_ne_zero
  have hd_ext : Differentiable ℝ E_ext := hs_ext.differentiable one_ne_zero
  let Y : ℝ → PhaseSpace3D N_p →L[ℝ] PhaseSpace3D N_p :=
    fun s ↦ fderiv ℝ (TauCeti.flowOfLipschitz V hv' s) u
  let J : ℝ → PhaseSpace3D N_p →L[ℝ] PhaseSpace3D N_p :=
    fun s ↦ fderiv ℝ V (TauCeti.flowOfLipschitz V hv' s u)
  have hY0 : Y 0 = ContinuousLinearMap.id ℝ (PhaseSpace3D N_p) := by
    have h0 : TauCeti.flowOfLipschitz V hv' 0 = id := funext (Flow.map_zero_apply _)
    simp [Y, h0]
  have hJ0 : J 0 = J₀ := by
    change fderiv ℝ V (TauCeti.flowOfLipschitz V hv' 0 u) = J₀
    rw [Flow.map_zero_apply]
    exact fderiv_lorentzPhaseVectorField_eq q_e m_e hd_self hd_ext B_ext u
  have hJ_le : ∀ s, ‖J s‖ ≤ K_f := fun s ↦ norm_fderiv_le_of_lipschitz ℝ hv'
  have hY_le : ∀ s ∈ Icc (0 : ℝ) Δt, ‖Y s‖ ≤ E_f := fun s hs ↦ by
    have h1 := TauCeti.norm_fderiv_flowOfLipschitz_le hv' u s
    rw [abs_of_nonneg hs.1] at h1
    exact h1.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hs.2.trans hΔt.2) hKf))
  have hYd : ∀ s, HasDerivAt Y ((J s).comp (Y s)) s :=
    TauCeti.hasDerivAt_fderiv_flowOfLipschitz hv' hVs u
  have hJ_sub : ∀ s : ℝ, ∀ T : ParticleConfig3D N_p →L[ℝ] ParticleConfig3D N_p,
      J s - J₀ - (inrPhaseCLM N_p).comp (T.comp (phasePosCLM N_p)) =
      (inrPhaseCLM N_p).comp ((fderiv ℝ (elecAccel q_e m_e E_self E_ext)
        (phasePos (TauCeti.flowOfLipschitz V hv' s u)) -
        fderiv ℝ (elecAccel q_e m_e E_self E_ext) (phasePos u) - T).comp (phasePosCLM N_p)) :=
    fun s T ↦ by
      rw [show J s = phaseJacobianCLM (magCrossCLM N_p q_e m_e B_ext) (fderiv ℝ
          (elecAccel q_e m_e E_self E_ext) (phasePos (TauCeti.flowOfLipschitz V hv' s u))) from
        fderiv_lorentzPhaseVectorField_eq q_e m_e hd_self hd_ext B_ext _]
      ext h : 1; exact phaseState_ext (by simp [phaseJacobianCLM, J₀])
        (by simp [phaseJacobianCLM, J₀])
  have hnorm_inr_pos : ∀ T : ParticleConfig3D N_p →L[ℝ] ParticleConfig3D N_p,
      ‖(inrPhaseCLM N_p).comp (T.comp (phasePosCLM N_p))‖ ≤ ‖T‖ := fun T ↦
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun h ↦ by
      simp only [ContinuousLinearMap.comp_apply, norm_inrPhaseCLM_apply, phasePosCLM_apply]
      exact (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_phasePos_le h) (norm_nonneg T))
  have hJ'_le : ‖J₀'‖ ≤ H_b := (hnorm_inr_pos H₀).trans hH₀
  have hY_diff : ∀ s ∈ Icc (0 : ℝ) Δt, ‖Y s - ContinuousLinearMap.id ℝ _‖ ≤ K_f * E_f * s :=
    fun s hs ↦ mvt_zero_bound (g := fun τ ↦ Y τ - ContinuousLinearMap.id ℝ _) hs.1 (by simp [hY0])
      (fun τ ↦ (hYd τ).sub_const _) (fun τ hτ ↦ (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul (hJ_le τ) (hY_le τ ⟨hτ.1, hτ.2.trans hs.2⟩) (norm_nonneg _) hKf))
  have hEY : ∀ s ∈ Icc (0 : ℝ) Δt, ‖Y s - ContinuousLinearMap.id ℝ _ - s • J₀‖ ≤
      (C_D1 * E_f + K_f ^ 2 * E_f) * s ^ 2 := fun s hs ↦ by
    have h := mvt_linear_bound J₀ hs.1 (by positivity : 0 ≤ C_D1 * E_f + K_f ^ 2 * E_f) hYd
      fun τ hτ ↦ by
        have hτ' : τ ∈ Icc (0 : ℝ) Δt := ⟨hτ.1, hτ.2.trans hs.2⟩
        rw [show (J τ).comp (Y τ) - J₀ = (J τ - J₀).comp (Y τ) +
            J₀.comp (Y τ - ContinuousLinearMap.id ℝ _) by
          simp only [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub,
            ContinuousLinearMap.comp_id]; abel]
        have hJ1 : ‖J τ - J₀‖ ≤ C_D1 * τ := by
          have hs0' := hJ_sub τ 0; simp only [ContinuousLinearMap.zero_comp,
            ContinuousLinearMap.comp_zero, sub_zero] at hs0'
          rw [hs0']; exact (hnorm_inr_pos _).trans (hD1 τ hτ')
        have h1 := (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul hJ1 (hY_le τ hτ') (norm_nonneg _) (mul_nonneg hCD1 hτ.1))
        have h2 := (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul (hJ0 ▸ hJ_le 0) (hY_diff τ hτ') (norm_nonneg _) hKf)
        exact ((norm_add_le _ _).trans (add_le_add h1 h2)).trans_eq (by ring)
    rwa [hY0] at h
  have h : ‖Y Δt - ContinuousLinearMap.id ℝ _ - Δt • J₀ - (Δt ^ 2 / 2) • (J₀' + J₀.comp J₀)‖ ≤
      (C_D2 * E_f + K_f * (C_D1 * E_f + K_f ^ 2 * E_f) + H_b * (K_f * E_f)) * Δt ^ 3 := by
    have hq := mvt_quad_bound J₀ (J₀' + J₀.comp J₀) hΔt0
      (by positivity : 0 ≤ C_D2 * E_f + K_f * (C_D1 * E_f + K_f ^ 2 * E_f) + H_b * (K_f * E_f))
      hYd fun τ hτ ↦ by
        rw [show (J τ).comp (Y τ) - J₀ - τ • (J₀' + J₀.comp J₀) =
            (J τ - J₀ - τ • J₀').comp (Y τ) +
              J₀.comp (Y τ - ContinuousLinearMap.id ℝ _ - τ • J₀) +
              (τ • J₀').comp (Y τ - ContinuousLinearMap.id ℝ _) by
          simp only [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub,
            ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul,
            ContinuousLinearMap.comp_id, smul_add]; abel]
        have hJ2 : ‖J τ - J₀ - τ • J₀'‖ ≤ C_D2 * τ ^ 2 := by
          have hs' := hJ_sub τ (τ • H₀)
          rw [show (inrPhaseCLM N_p).comp ((τ • H₀).comp (phasePosCLM N_p)) = τ • J₀' by
            ext x : 1; simp [J₀']] at hs'
          rw [hs']; exact (hnorm_inr_pos _).trans (hD2 τ hτ)
        have h1 := (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul hJ2 (hY_le τ hτ)
          (norm_nonneg _) (mul_nonneg hCD2 (sq_nonneg τ)))
        have h2 := (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul (hJ0 ▸ hJ_le 0)
          (hEY τ hτ) (norm_nonneg _) hKf)
        have h3 := (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul
          (norm_pow_smul_le τ τ hτ.1 le_rfl hJ'_le) (hY_diff τ hτ) (norm_nonneg _)
          (mul_nonneg hτ.1 hHb))
        exact ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h1 h2))
          h3)).trans_eq (by ring)
    rwa [hY0] at hq
  rw [show fderiv ℝ (TauCeti.flowOfLipschitz V hv' Δt) u -
      (ContinuousLinearMap.id ℝ _ + Δt • J₀ + (Δt ^ 2 / 2) • (J₀' + J₀.comp J₀)) =
      Y Δt - ContinuousLinearMap.id ℝ _ - Δt • J₀ - (Δt ^ 2 / 2) • (J₀' + J₀.comp J₀) by
    dsimp only [Y]; abel]
  exact h

/-- Global second-order (`p = 2`, `O(Δt³)`) Fréchet-derivative local truncation error for affine
external electric fields `E_ext` with `E_self = 0` (covering free magnetic gyration and the
Penning trap `VlasovPoisson.penningExtEField L`): holds uniformly for ALL `u : PhaseSpace3D N_p`
and `0 ≤ Δt ≤ Δt_max`. -/
theorem norm_fderiv_flowOfLipschitz_sub_borisStep_affine_le {N_p : ℕ} (q_e m_e : ℝ)
    {E_ext : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {K_ext : ℝ≥0}
    (hs_ext : ContDiff ℝ 1 E_ext) (hext : LipschitzWith K_ext E_ext)
    (haff : ∀ a b : EuclideanSpace ℝ (Fin 3), fderiv ℝ E_ext a = fderiv ℝ E_ext b)
    (B_ext : EuclideanSpace ℝ (Fin 3)) {K_V : ℝ≥0}
    (hv : LipschitzWith K_V (lorentzPhaseVectorField q_e m_e
      (0 : ParticleConfig3D N_p → ParticleConfig3D N_p) E_ext B_ext))
    {Δt_max : ℝ} (hΔt_max : 0 ≤ Δt_max) :
    ∃ C₁ ≥ 0, ∀ u : PhaseSpace3D N_p, ∀ Δt ∈ Icc (0 : ℝ) Δt_max,
      ‖fderiv ℝ (TauCeti.flowOfLipschitz (lorentzPhaseVectorField q_e m_e
          (0 : ParticleConfig3D N_p → ParticleConfig3D N_p) E_ext B_ext) hv Δt) u -
        fderiv ℝ (borisStep q_e m_e
          (0 : ParticleConfig3D N_p → ParticleConfig3D N_p) E_ext B_ext Δt) u‖ ≤ C₁ * Δt ^ 3 := by
  have hself : LipschitzWith (0 : ℝ≥0) (0 : ParticleConfig3D N_p → ParticleConfig3D N_p) :=
    LipschitzWith.const 0
  have hs_self : ContDiff ℝ 1 (0 : ParticleConfig3D N_p → ParticleConfig3D N_p) := contDiff_const
  have hd_self : Differentiable ℝ (0 : ParticleConfig3D N_p → ParticleConfig3D N_p) :=
    differentiable_const 0
  have hd_ext : Differentiable ℝ E_ext := hs_ext.differentiable one_ne_zero
  have hDa_const : ∀ x y : ParticleConfig3D N_p,
      fderiv ℝ (elecAccel q_e m_e (0 : ParticleConfig3D N_p → ParticleConfig3D N_p) E_ext) x =
      fderiv ℝ (elecAccel q_e m_e (0 : ParticleConfig3D N_p → ParticleConfig3D N_p) E_ext) y :=
    fun x y ↦ by
      have h0 := norm_fderiv_elecAccel_sub_le q_e m_e hd_self le_rfl (fun _ _ ↦ by simp)
        hd_ext le_rfl (fun a b ↦ by rw [haff a b]; simp) x y
      simp only [add_zero, mul_zero, zero_mul, norm_le_zero_iff, sub_eq_zero] at h0; exact h0
  set K_a := |q_e| / |m_e| * ((0 : ℝ≥0) + (K_ext : ℝ))
  set K_f : ℝ := (lorentzPhaseLipschitzConst q_e m_e 0 K_ext B_ext : ℝ)
  set E_f := Real.exp (K_f * Δt_max)
  set C_Y := 0 * E_f + K_f * (0 * E_f + K_f ^ 2 * E_f) + 0 * (K_f * E_f)
  obtain ⟨C_B, hCB, hboris_clm⟩ := exists_borisStepCLM_sub_quadratic_le (N_p := N_p) q_e m_e B_ext
    hΔt_max (by positivity : 0 ≤ K_a) le_rfl le_rfl
  refine ⟨C_Y + C_B, by positivity, fun u Δt hΔt ↦ ?_⟩
  rw [TauCeti.flowOfLipschitz_congr hv (lipschitzWith_lorentzPhaseVectorField q_e m_e hself hext
    B_ext), fderiv_borisStep_eq q_e m_e B_ext hd_self hd_ext Δt u]
  set x_next := phasePos u + Δt • borisHalfVelStep q_e m_e
    (0 : ParticleConfig3D N_p → ParticleConfig3D N_p) E_ext B_ext Δt (phasePos u) (phaseVel u)
  have hflow := norm_fderiv_flow_sub_quadratic_le q_e m_e hs_self hself hs_ext hext B_ext u
    (H_b := 0) (C_D1 := 0) (C_D2 := 0) le_rfl le_rfl le_rfl hΔt (H₀ := 0) (by simp)
    (fun τ _ ↦ by rw [hDa_const _ (phasePos u)]; simp)
    (fun τ _ ↦ by rw [hDa_const _ (phasePos u)]; simp)
  have hboris := hboris_clm hΔt (norm_fderiv_elecAccel_le q_e m_e hself hext (phasePos u))
    (norm_fderiv_elecAccel_le q_e m_e hself hext x_next) (H₀ := 0) (by simp)
    (by rw [hDa_const x_next (phasePos u)]; simp)
  exact ((norm_sub_le_add_sub _ _ _).trans (add_le_add hflow hboris)).trans_eq (add_mul _ _ _).symm

/-- General nonlinear second-order (`p = 2`, `O(Δt³)`) Fréchet-derivative local truncation error
on any bounded phase-space ball `‖u‖ ≤ R` and `0 ≤ Δt ≤ Δt_max` for `C³` globally Lipschitz fields
`E_self` and `E_ext` (instantiable directly for `pifElectrostaticField` and `penningExtEField`). -/
theorem norm_fderiv_flowOfLipschitz_sub_borisStep_le {N_p : ℕ} (q_e m_e : ℝ)
    {E_self : ParticleConfig3D N_p → ParticleConfig3D N_p} {K_self : ℝ≥0}
    (hs_self : ContDiff ℝ 3 E_self) (hself : LipschitzWith K_self E_self)
    {E_ext : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {K_ext : ℝ≥0}
    (hs_ext : ContDiff ℝ 3 E_ext) (hext : LipschitzWith K_ext E_ext)
    (B_ext : EuclideanSpace ℝ (Fin 3)) {K_V : ℝ≥0}
    (hv : LipschitzWith K_V (lorentzPhaseVectorField q_e m_e E_self E_ext B_ext))
    {R Δt_max : ℝ} (hR : 0 ≤ R) (hΔt_max : 0 ≤ Δt_max) :
    ∃ C₁ ≥ 0, ∀ u : PhaseSpace3D N_p, ‖u‖ ≤ R → ∀ Δt ∈ Icc (0 : ℝ) Δt_max,
      ‖fderiv ℝ (TauCeti.flowOfLipschitz (lorentzPhaseVectorField q_e m_e E_self E_ext B_ext)
          hv Δt) u -
        fderiv ℝ (borisStep q_e m_e E_self E_ext B_ext Δt) u‖ ≤ C₁ * Δt ^ 3 := by
  let V := lorentzPhaseVectorField q_e m_e E_self E_ext B_ext
  let hv' := lipschitzWith_lorentzPhaseVectorField q_e m_e hself hext B_ext
  let a := elecAccel q_e m_e E_self E_ext
  have ha3 : ContDiff ℝ 3 a := contDiff_elecAccel q_e m_e hs_self hs_ext
  have hDa2 : ContDiff ℝ 2 (fderiv ℝ a) := ha3.fderiv_right (by norm_num)
  have hD2a1 : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ a)) := hDa2.fderiv_right (by norm_num)
  have hs_self1 : ContDiff ℝ 1 E_self := hs_self.of_le (by norm_num)
  have hs_ext1 : ContDiff ℝ 1 E_ext := hs_ext.of_le (by norm_num)
  have hd_self : Differentiable ℝ E_self := hs_self1.differentiable one_ne_zero
  have hd_ext : Differentiable ℝ E_ext := hs_ext1.differentiable one_ne_zero
  set K_a := |q_e| / |m_e| * ((K_self : ℝ) + (K_ext : ℝ))
  set ω := |q_e| / |m_e| * ‖B_ext‖
  set K_f : ℝ := (lorentzPhaseLipschitzConst q_e m_e K_self K_ext B_ext : ℝ)
  set E_f := Real.exp (K_f * Δt_max); set R₁ := E_f * (R + Δt_max * ‖a 0‖)
  set M_a := ‖a 0‖ + K_a * R₁; set M_vp := M_a + ω * R₁
  set M_vh_s := R + Δt_max / 2 * M_a; set R_big := max R₁ (R + Δt_max * M_vh_s)
  have hR₁_ge : R ≤ R₁ := by
    have h1 : 1 ≤ E_f := Real.one_le_exp (by positivity)
    nlinarith [mul_nonneg hΔt_max (norm_nonneg (a 0))]
  have : ProperSpace (ParticleConfig3D N_p) := FiniteDimensional.proper ℝ _
  have hcomp : IsCompact (Metric.closedBall (0 : ParticleConfig3D N_p) R_big) :=
    isCompact_closedBall 0 R_big
  obtain ⟨L_raw, hL_raw⟩ := hcomp.exists_bound_of_continuousOn hD2a1.continuous.continuousOn
  obtain ⟨M_raw, hM_raw⟩ :=
    hcomp.exists_bound_of_continuousOn (hD2a1.continuous_fderiv one_ne_zero).continuousOn
  set L_a := max 0 L_raw; set M_a2 := max 0 M_raw
  have hLa : 0 ≤ L_a := le_max_left 0 L_raw
  have hMa2 : 0 ≤ M_a2 := le_max_left 0 M_raw
  have hKa : 0 ≤ K_a := by positivity
  have hω : 0 ≤ ω := by positivity
  have hKf : 0 ≤ K_f := NNReal.coe_nonneg _
  have hEf : 0 ≤ E_f := Real.exp_nonneg _
  have hR₁_nn : 0 ≤ R₁ := hR.trans hR₁_ge
  have hMa : 0 ≤ M_a := add_nonneg (norm_nonneg _) (mul_nonneg hKa hR₁_nn)
  have hMvp : 0 ≤ M_vp := add_nonneg hMa (mul_nonneg hω hR₁_nn)
  have hMvhs : 0 ≤ M_vh_s := add_nonneg hR (mul_nonneg (div_nonneg hΔt_max zero_le_two) hMa)
  have hD2_le : ∀ x ∈ Metric.closedBall (0 : ParticleConfig3D N_p) R_big,
      ‖fderiv ℝ (fderiv ℝ a) x‖ ≤ L_a := fun x hx ↦ (hL_raw x hx).trans (le_max_right 0 L_raw)
  have hDa_lip_ball : ∀ x ∈ Metric.closedBall (0 : ParticleConfig3D N_p) R_big,
      ∀ y ∈ Metric.closedBall (0 : ParticleConfig3D N_p) R_big,
      ‖fderiv ℝ a x - fderiv ℝ a y‖ ≤ L_a * ‖x - y‖ := fun x hx y hy ↦
    Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ hDa2.differentiable (by norm_num) z) hD2_le (convex_closedBall 0 R_big) hy hx
  have hD2_lip_ball : ∀ x ∈ Metric.closedBall (0 : ParticleConfig3D N_p) R_big,
      ∀ y ∈ Metric.closedBall (0 : ParticleConfig3D N_p) R_big,
      ‖fderiv ℝ (fderiv ℝ a) x - fderiv ℝ (fderiv ℝ a) y‖ ≤ M_a2 * ‖x - y‖ := fun x hx y hy ↦
    Convex.norm_image_sub_le_of_norm_fderiv_le (fun z _ ↦ hD2a1.differentiable one_ne_zero z)
      (fun z hz ↦ (hM_raw z hz).trans (le_max_right 0 M_raw)) (convex_closedBall 0 R_big) hy hx
  obtain ⟨_, _, _, _, C_d, hCd, hhalf⟩ :=
    exists_boris_half_step_bounds (N_p := N_p) q_e m_e B_ext hΔt_max hR hMa
  set H_b := L_a * R; set C_D1 := L_a * R₁; set C_D2 := M_a2 * R₁ ^ 2 + L_a * M_vp
  set C_A := M_a2 * M_vh_s ^ 2 + L_a * C_d
  set C_Y := C_D2 * E_f + K_f * (C_D1 * E_f + K_f ^ 2 * E_f) + H_b * (K_f * E_f)
  have hHb_nn : 0 ≤ H_b := mul_nonneg hLa hR
  have hCD1_nn : 0 ≤ C_D1 := mul_nonneg hLa hR₁_nn
  have hCD2_nn : 0 ≤ C_D2 := add_nonneg (mul_nonneg hMa2 (sq_nonneg R₁)) (mul_nonneg hLa hMvp)
  have hCA_nn : 0 ≤ C_A := add_nonneg (mul_nonneg hMa2 (sq_nonneg M_vh_s)) (mul_nonneg hLa hCd)
  have hCY_nn : 0 ≤ C_Y := add_nonneg (add_nonneg (mul_nonneg hCD2_nn hEf)
    (mul_nonneg hKf (add_nonneg (mul_nonneg hCD1_nn hEf) (mul_nonneg (sq_nonneg K_f) hEf))))
    (mul_nonneg hHb_nn (mul_nonneg hKf hEf))
  obtain ⟨C_B, hCB, hboris_clm⟩ := exists_borisStepCLM_sub_quadratic_le (N_p := N_p) q_e m_e B_ext
    hΔt_max hKa hHb_nn hCA_nn
  refine ⟨C_Y + C_B, add_nonneg hCY_nn hCB, fun u hu Δt hΔt ↦ ?_⟩
  rw [TauCeti.flowOfLipschitz_congr hv hv', fderiv_borisStep_eq q_e m_e B_ext hd_self hd_ext Δt u]
  set x₀ := phasePos u; set v₀ := phaseVel u; set H₀ := fderiv ℝ (fderiv ℝ a) x₀ v₀
  have hx₀ : ‖x₀‖ ≤ R := (norm_phasePos_le u).trans hu
  have hv₀ : ‖v₀‖ ≤ R := (norm_phaseVel_le u).trans hu
  have hx₀_ball : x₀ ∈ Metric.closedBall (0 : ParticleConfig3D N_p) R_big := by
    rw [Metric.mem_closedBall, dist_zero_right]; exact (hx₀.trans hR₁_ge).trans (le_max_left _ _)
  have hH₀ : ‖H₀‖ ≤ H_b := ((fderiv ℝ (fderiv ℝ a) x₀).le_opNorm v₀).trans
    (mul_le_mul (hD2_le x₀ hx₀_ball) hv₀ (norm_nonneg _) hLa)
  have ha₀ : ‖a x₀‖ ≤ M_a := by
    rw [show a x₀ = (a x₀ - a 0) + a 0 by abel]
    exact (norm_add_le _ _).trans (by
      linarith [(by simpa using norm_elecAccel_sub_le q_e m_e hself hext x₀ 0 :
        ‖a x₀ - a 0‖ ≤ K_a * ‖x₀‖).trans (mul_le_mul_of_nonneg_left (hx₀.trans hR₁_ge) hKa)])
  obtain ⟨hφ_le, hdx, _, hdx1, _, _⟩ := flow_pos_vel_bounds q_e m_e hself hext B_ext hR hΔt hu
  have hxs_ball : ∀ s ∈ Icc (0 : ℝ) Δt,
      phasePos (TauCeti.flowOfLipschitz V hv' s u) ∈
        Metric.closedBall (0 : ParticleConfig3D N_p) R_big := fun s hs ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact ((norm_phasePos_le _).trans (hφ_le s hs)).trans (le_max_left _ _)
  set v_half := borisHalfVelStep q_e m_e E_self E_ext B_ext Δt x₀ v₀
  set x_next := x₀ + Δt • v_half
  obtain ⟨hvh_le, _, _, hxn1'⟩ := hhalf hΔt hv₀ ha₀
  rw [← borisHalfVelStep_eq_linear q_e m_e B_ext Δt x₀ v₀] at hvh_le hxn1'
  have hxn_ball : x_next ∈ Metric.closedBall (0 : ParticleConfig3D N_p) R_big := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact ((norm_add_le _ _).trans (add_le_add hx₀
      (norm_pow_smul_le Δt Δt_max hΔt.1 hΔt.2 hvh_le))).trans (le_max_right _ _)
  have hxn0 : ‖x_next - x₀‖ ≤ M_vh_s * Δt := by
    rw [show x_next - x₀ = Δt • v_half by dsimp only [x_next]; abel]
    exact (norm_pow_smul_le Δt Δt hΔt.1 le_rfl hvh_le).trans_eq (mul_comm _ _)
  have hxn1 : ‖x_next - x₀ - Δt • v₀‖ ≤ C_d * Δt ^ 2 := by
    rwa [show x_next - x₀ - Δt • v₀ = Δt • v_half - Δt • v₀ by dsimp only [x_next]; abel]
  have hquad : ∀ {x : ParticleConfig3D N_p} {t B₀ B₁ : ℝ},
      x ∈ Metric.closedBall (0 : ParticleConfig3D N_p) R_big → 0 ≤ B₀ → 0 ≤ B₁ →
      ‖x - x₀‖ ≤ B₀ * t → ‖x - x₀ - t • v₀‖ ≤ B₁ * t ^ 2 →
      ‖fderiv ℝ a x - fderiv ℝ a x₀ - t • H₀‖ ≤ (M_a2 * B₀ ^ 2 + L_a * B₁) * t ^ 2 :=
    fun {x t B₀ B₁} hx _ _ h0 h1 ↦ by
      rw [show fderiv ℝ a x - fderiv ℝ a x₀ - t • H₀ =
          (fderiv ℝ a x - fderiv ℝ a x₀ - fderiv ℝ (fderiv ℝ a) x₀ (x - x₀)) +
            fderiv ℝ (fderiv ℝ a) x₀ (x - x₀ - t • v₀) by
        dsimp only [H₀]; simp only [map_sub, map_smul]; abel]
      have ha1 := (norm_sub_sub_fderiv_le_on (convex_closedBall 0 R_big)
        (hDa2.differentiable (by norm_num)) hMa2 hD2_lip_ball hx₀_ball hx).trans
        (mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (norm_nonneg _) h0 2).trans_eq
          (mul_pow _ _ 2)) hMa2)
      have ha2 := ((fderiv ℝ (fderiv ℝ a) x₀).le_opNorm _).trans
        (mul_le_mul (hD2_le x₀ hx₀_ball) h1 (norm_nonneg _) hLa)
      exact ((norm_add_le _ _).trans (add_le_add ha1 ha2)).trans_eq (by ring)
  have hflow_D1 : ∀ τ ∈ Icc (0 : ℝ) Δt,
      ‖fderiv ℝ a (phasePos (TauCeti.flowOfLipschitz V hv' τ u)) - fderiv ℝ a x₀‖ ≤ C_D1 * τ :=
    fun τ hτ ↦ (hDa_lip_ball _ (hxs_ball τ hτ) x₀ hx₀_ball).trans
      ((mul_le_mul_of_nonneg_left (hdx τ hτ) hLa).trans_eq (by ring))
  have hflow_D2 : ∀ τ ∈ Icc (0 : ℝ) Δt,
      ‖fderiv ℝ a (phasePos (TauCeti.flowOfLipschitz V hv' τ u)) - fderiv ℝ a x₀ - τ • H₀‖ ≤
        C_D2 * τ ^ 2 :=
    fun τ hτ ↦ hquad (hxs_ball τ hτ) hR₁_nn hMvp (hdx τ hτ) (hdx1 τ hτ)
  have hflow := norm_fderiv_flow_sub_quadratic_le q_e m_e hs_self1 hself hs_ext1 hext B_ext u
    (H_b := H_b) (C_D1 := C_D1) (C_D2 := C_D2) hHb_nn hCD1_nn hCD2_nn
    hΔt (H₀ := H₀) hH₀ hflow_D1 hflow_D2
  have hxn_quad : ‖fderiv ℝ a x_next - fderiv ℝ a x₀ - Δt • H₀‖ ≤ C_A * Δt ^ 2 :=
    hquad hxn_ball hMvhs hCd hxn0 hxn1
  have hboris := hboris_clm hΔt (norm_fderiv_elecAccel_le q_e m_e hself hext x₀)
    (norm_fderiv_elecAccel_le q_e m_e hself hext x_next) (H₀ := H₀) hH₀ hxn_quad
  exact ((norm_sub_le_add_sub _ _ _).trans (add_le_add hflow hboris)).trans_eq (add_mul _ _ _).symm

/-- General nonlinear second-order (`p = 2`, `O(Δt³)`) Fréchet-derivative local truncation error
for `velocityVerletStep` on any bounded phase-space ball `‖u‖ ≤ R` and `0 ≤ Δt ≤ Δt_max`. -/
theorem norm_fderiv_flowOfLipschitz_sub_velocityVerletStep_le {N_p : ℕ} (q_e m_e : ℝ)
    {E_self : ParticleConfig3D N_p → ParticleConfig3D N_p} {K_self : ℝ≥0}
    (hs_self : ContDiff ℝ 3 E_self) (hself : LipschitzWith K_self E_self)
    {E_ext : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {K_ext : ℝ≥0}
    (hs_ext : ContDiff ℝ 3 E_ext) (hext : LipschitzWith K_ext E_ext)
    {K_V : ℝ≥0} (hv : LipschitzWith K_V (lorentzPhaseVectorField q_e m_e E_self E_ext 0))
    {R Δt_max : ℝ} (hR : 0 ≤ R) (hΔt_max : 0 ≤ Δt_max) :
    ∃ C₁ ≥ 0, ∀ u : PhaseSpace3D N_p, ‖u‖ ≤ R → ∀ Δt ∈ Icc (0 : ℝ) Δt_max,
      ‖fderiv ℝ (TauCeti.flowOfLipschitz (lorentzPhaseVectorField q_e m_e E_self E_ext 0)
          hv Δt) u -
        fderiv ℝ (velocityVerletStep q_e m_e E_self E_ext Δt) u‖ ≤ C₁ * Δt ^ 3 := by
  obtain ⟨C₁, hC₁, hbound⟩ := norm_fderiv_flowOfLipschitz_sub_borisStep_le q_e m_e hs_self hself
    hs_ext hext 0 hv hR hΔt_max
  exact ⟨C₁, hC₁, fun u hu Δt hΔt ↦ by
    rw [show velocityVerletStep q_e m_e E_self E_ext Δt = borisStep q_e m_e E_self E_ext 0 Δt from
      funext fun w ↦ (borisStep_zero_bfield q_e m_e E_self E_ext Δt w).symm]
    exact hbound u hu Δt hΔt⟩

end ParticleInFourier

end Papers.arxiv_2407_00485

end
