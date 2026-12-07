module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michele Benzi, Daniele La Pegna, Paolo
   Maria Mariano, "Spectra and pseudospectra in the evaluation of material stability in phase
   field schemes", arXiv:2410.20570 (v3), https://arxiv.org/abs/2410.20570. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_20570.Defs

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Constitutive Laws, Quadratic Free Energy Positivity, and Coupled PDE Reduction

Thermodynamic constitutive restrictions, Eulerian pushforwards, objectivity obstruction, quadratic
elastic–phason free energy positivity, exact Fréchet constitutive derivatives, and Navier–phason
PDE reduction under standard Lean axioms (`arXiv:2410.20570v3`, `MB_DLP_PMM.tex`, Section 4
`\label{Se4}`, 338–463; `README.md#formalization-notes`
Note 2).
-/

public section
noncomputable section
namespace Papers.arxiv_2410_20570
open ElasticPhasonModuli Filter InnerProductSpace Laplacian Matrix MeasureTheory Metric Real Set
open scoped ContDiff InnerProductSpace Matrix Topology

private lemma mat3Inner_eq_sum (A B : Mat3) :
    mat3Inner A B = ∑ i : Fin 3, ∑ j : Fin 3, A j i * B j i := by
  simp [Matrix.trace, Matrix.mul_apply]
private lemma mat3Inner_comm (A B : Mat3) : mat3Inner A B = mat3Inner B A := by
  simp only [mat3Inner_eq_sum, mul_comm]
private lemma mat3Inner_add_l (A₁ A₂ B : Mat3) :
    mat3Inner (A₁ + A₂) B = mat3Inner A₁ B + mat3Inner A₂ B := by
  simp [transpose_add, add_mul, trace_add]
private lemma mat3Inner_add_r (A B₁ B₂ : Mat3) :
    mat3Inner A (B₁ + B₂) = mat3Inner A B₁ + mat3Inner A B₂ := by simp [mul_add, trace_add]
private lemma mat3Inner_smul_l (c : ℝ) (A B : Mat3) :
    mat3Inner (c • A) B = c * mat3Inner A B := by simp [transpose_smul, trace_smul]
private lemma mat3Inner_smul_r (c : ℝ) (A B : Mat3) :
    mat3Inner A (c • B) = c * mat3Inner A B := by simp [trace_smul]

/-! ### Section 4.1: Clausius–Duhem Localization, Coleman–Noll, and Eulerian Pushforwards -/

/-- Pointwise localization of the Clausius–Duhem inequality (`MB_DLP_PMM.tex`, lines 340–354). -/
theorem local_dissipation_of_ball_clausius_duhem {B : Set Vec3} (hB : IsOpen B) {ψDot : Vec3 →
    ℝ} {P S fDot nDot : Vec3 → Mat3} {z νDot : Vec3 → Vec3} (hψ : ContinuousOn ψDot B) (hP :
    ContinuousOn P B) (hS : ContinuousOn S B) (hf : ContinuousOn fDot B) (hn : ContinuousOn nDot
    B) (hz : ContinuousOn z B) (hν : ContinuousOn νDot B) (hcd : ∀ x₀ : Vec3, ∀ R : ℝ, 0 < R →
    ball x₀ R ⊆ B → (∫ x in ball x₀ R, ψDot x) - internalPower (ballGaussGreenBundle3 x₀ R) P S
    fDot nDot z νDot ≤ 0) : ∀ x ∈ B, ψDot x - mat3Inner (P x) (fDot x) - ⟪z x, νDot x⟫_ℝ -
    mat3Inner (S x) (nDot x) ≤ 0 := by
  have he (i j : Fin 3) : Continuous fun M : Mat3 ↦ M j i := (continuous_apply i).comp
    (continuous_apply j)
  have hr {F G : Vec3 → Mat3} (i : Fin 3) (hFc : ContinuousOn F B) (hGc : ContinuousOn G B) :
    ContinuousOn (fun x ↦ ∑ j : Fin 3, F x j i * G x j i) B := by
    simp only [Fin.sum_univ_three]
    exact ((((he i 0).comp_continuousOn hFc).mul ((he i 0).comp_continuousOn hGc)).add (((he i
      1).comp_continuousOn hFc).mul ((he i 1).comp_continuousOn hGc))).add (((he i
      2).comp_continuousOn hFc).mul ((he i 2).comp_continuousOn hGc))
  have hci {F G : Vec3 → Mat3} (hFc : ContinuousOn F B) (hGc : ContinuousOn G B) : ContinuousOn
    (fun x ↦ mat3Inner (F x) (G x)) B := by
    rw [show (fun x ↦ mat3Inner (F x) (G x)) = fun x ↦ (∑ j : Fin 3, F x j 0 * G x j 0) + (∑ j :
      Fin 3, F x j 1 * G x j 1) + (∑ j : Fin 3, F x j 2 * G x j 2) by
      ext x; rw [mat3Inner_eq_sum, Fin.sum_univ_three]]
    exact ((hr 0 hFc hGc).add (hr 1 hFc hGc)).add (hr 2 hFc hGc)
  intro x₀ hx₀; let w : Vec3 → ℝ := fun x ↦ mat3Inner (P x) (fDot x) + ⟪z x, νDot x⟫_ℝ +
    mat3Inner (S x) (nDot x)
  let g : Vec3 → ℝ := fun x ↦ ψDot x - w x
  suffices hg_le : g x₀ ≤ 0 by
    linarith [show g x₀ = ψDot x₀ - mat3Inner (P x₀) (fDot x₀) - ⟪z x₀, νDot x₀⟫_ℝ - mat3Inner
      (S x₀) (nDot x₀) by simp only [g, w]; ring]
  by_contra hpos; replace hpos : 0 < g x₀ := lt_of_not_ge hpos
  have hw_c : ContinuousOn w B := ((hci hP hf).add (hz.inner hν)).add (hci hS hn)
  obtain ⟨R, hR, hsub⟩ := nhds_basis_closedBall.mem_iff.mp (inter_mem (hB.mem_nhds hx₀)
    (((hψ.sub hw_c).continuousAt (hB.mem_nhds hx₀)).eventually (lt_mem_nhds (half_lt_self hpos))))
  have hRB : closedBall x₀ R ⊆ B := fun y hy ↦ (hsub hy).1
  have hint {f : Vec3 → ℝ} (hfB : ContinuousOn f B) : IntegrableOn f (ball x₀ R) volume :=
    (ContinuousOn.integrableOn_compact (isCompact_closedBall x₀ R) (hfB.mono hRB)).mono_set
    ball_subset_closedBall
  have hcd_R := hcd x₀ R hR (ball_subset_closedBall.trans hRB)
  rw [internalPower_def, ballGaussGreenBundle3_interiorSet, ballGaussGreenBundle3_interiorMeasure]
    at hcd_R
  change (∫ x in ball x₀ R, ψDot x) - (∫ x in ball x₀ R, w x) ≤ 0 at hcd_R
  rw [← integral_sub (hint hψ) (hint hw_c)] at hcd_R; change (∫ x in ball x₀ R, g x) ≤ 0 at hcd_R
  have hle := setIntegral_mono_on (hint continuousOn_const) ((hint hψ).sub (hint hw_c))
    measurableSet_ball fun y hy ↦ le_of_lt (hsub (ball_subset_closedBall hy)).2
  rw [setIntegral_const, smul_eq_mul] at hle
  exact not_lt_of_ge (hle.trans hcd_R) (mul_pos (ENNReal.toReal_pos (measure_ball_pos volume x₀
    hR).ne' measure_ball_lt_top.ne) (half_pos hpos))
private lemma eq_of_sub_mat3Inner_nonpos {A B : Mat3} (h : ∀ H : Mat3, mat3Inner A H - mat3Inner
    B H ≤ 0) : B = A := by
  open scoped Norms.Frobenius in
  have h0 : ⟪A - B, A - B⟫_ℝ ≤ 0 := by
    have h1 := h (A - B); rw [frobenius_inner_eq_trace_conjTranspose_mul,
      conjTranspose_eq_transpose_of_trivial]
    simp only [mat3Inner_apply, transpose_sub, sub_mul, trace_sub] at h1 ⊢; linarith
  open scoped Norms.Frobenius in
  exact (sub_eq_zero.mp (inner_self_eq_zero.mp (le_antisymm h0 real_inner_self_nonneg))).symm
/-- Coleman–Noll thermodynamic restriction theorem (`MB_DLP_PMM.tex`, lines 355–371). -/
theorem coleman_noll_constitutive_iff {dψ_F dψ_N P S : Mat3} {dψ_ν zE : Vec3} {zD : Vec3 → Vec3}
    (hzD0 : zD 0 = 0) (hzD_cont : ContinuousAt zD 0) : (∀ fDot nDot : Mat3, ∀ νDot : Vec3,
    (mat3Inner dψ_F fDot + ⟪dψ_ν, νDot⟫_ℝ + mat3Inner dψ_N nDot) - mat3Inner P fDot - ⟪zE + zD
    νDot, νDot⟫_ℝ - mat3Inner S nDot ≤ 0) ↔ P = dψ_F ∧ zE = dψ_ν ∧ S = dψ_N ∧ ∀ νDot : Vec3, 0 ≤
    ⟪zD νDot, νDot⟫_ℝ := by
  refine ⟨fun h ↦ ?_, fun ⟨rfl, rfl, rfl, hzD⟩ fDot nDot νDot ↦ ?_⟩
  · have hP : P = dψ_F := eq_of_sub_mat3Inner_nonpos fun H ↦ by simpa [hzD0] using h H 0 0
    have hS : S = dψ_N := eq_of_sub_mat3Inner_nonpos fun K ↦ by simpa [hzD0] using h 0 K 0
    let v : Vec3 := dψ_ν - zE
    have hray (t : ℝ) (ht : 0 < t) : ⟪v - zD (t • v), v⟫_ℝ ≤ 0 := by
      have ht_i := h 0 0 (t • v)
      simp only [mat3Inner_apply, mul_zero, trace_zero, inner_smul_right, inner_add_left] at ht_i
      exact nonpos_of_mul_nonpos_right (by simp only [v, inner_sub_left]; linarith) ht
    have hsmul0 : Tendsto (fun t : ℝ ↦ t • v) (𝓝 0) (𝓝 ((0 : ℝ) • v)) :=
      continuousAt_id.smul continuousAt_const
    have hzD_lim : Tendsto (fun t : ℝ ↦ zD (t • v)) (𝓝[>] 0) (𝓝 (zD 0)) := by
      rw [zero_smul] at hsmul0; exact hzD_cont.tendsto.comp (hsmul0.mono_left nhdsWithin_le_nhds)
    have hin_lim : Tendsto (fun t : ℝ ↦ ⟪v - zD (t • v), v⟫_ℝ) (𝓝[>] 0) (𝓝 ⟪v - 0, v⟫_ℝ) := by
      rw [hzD0] at hzD_lim; exact (tendsto_const_nhds.sub hzD_lim).inner tendsto_const_nhds
    rw [sub_zero] at hin_lim
    have hzE : zE = dψ_ν := (sub_eq_zero.mp (inner_self_eq_zero.mp (le_antisymm (le_of_tendsto
      hin_lim (eventually_nhdsWithin_iff.mpr (Eventually.of_forall hray)))
      real_inner_self_nonneg))).symm
    refine ⟨hP, hzE, hS, fun νDot ↦ ?_⟩; have hν := h 0 0 νDot; subst hP hzE hS
    simp only [mat3Inner_apply, mul_zero, trace_zero, inner_add_left] at hν; linarith
  · rw [inner_add_left]; linarith [hzD νDot]
/-- Coleman–Noll with $\mathbf{z}^e = \partial_\nu \psi$ (`MB_DLP_PMM.tex`, 364–371). -/
theorem coleman_noll_conservative_selfAction_iff {dψ_F dψ_N P S : Mat3} {dψ_ν : Vec3} {zD : Vec3
    → Vec3} : (∀ fDot nDot : Mat3, ∀ νDot : Vec3, (mat3Inner dψ_F fDot + ⟪dψ_ν, νDot⟫_ℝ +
    mat3Inner dψ_N nDot) - mat3Inner P fDot - ⟪dψ_ν + zD νDot, νDot⟫_ℝ - mat3Inner S nDot ≤ 0) ↔
    P = dψ_F ∧ S = dψ_N ∧ ∀ νDot : Vec3, 0 ≤ ⟪zD νDot, νDot⟫_ℝ := by
  refine ⟨fun h ↦ ?_, fun ⟨rfl, rfl, hzD⟩ fDot nDot νDot ↦ ?_⟩
  · have hP : P = dψ_F := eq_of_sub_mat3Inner_nonpos fun H ↦ by simpa using h H 0 0
    have hS : S = dψ_N := eq_of_sub_mat3Inner_nonpos fun K ↦ by simpa using h 0 K 0
    refine ⟨hP, hS, fun νDot ↦ ?_⟩; have hν := h 0 0 νDot; subst hP hS
    simp only [mat3Inner_apply, mul_zero, trace_zero, inner_add_left] at hν; linarith
  · rw [inner_add_left]; linarith [hzD νDot]
section TrajectoryColemanNoll
open scoped Norms.L2Operator
/-- Chain-rule Coleman–Noll theorem along state trajectories (`MB_DLP_PMM.tex`, lines 356–371). -/
theorem coleman_noll_trajectory_iff {ψTilde : Mat3 × Vec3 × Mat3 → ℝ} {F N dψ_F dψ_N P S : Mat3}
    {ν dψ_ν zE : Vec3} {L : (Mat3 × Vec3 × Mat3) →L[ℝ] ℝ} (hψ : HasFDerivAt ψTilde L (F, ν, N))
    (hL : ∀ fDot : Mat3, ∀ νDot : Vec3, ∀ nDot : Mat3, L (fDot, νDot, nDot) = mat3Inner dψ_F
    fDot + ⟪dψ_ν, νDot⟫_ℝ + mat3Inner dψ_N nDot) {zD : Vec3 → Vec3} (hzD0 : zD 0 = 0) (hzD_cont
    : ContinuousAt zD 0) : (∀ fDot nDot : Mat3, ∀ νDot : Vec3, deriv (fun t : ℝ ↦ ψTilde (F + t
    • fDot, ν + t • νDot, N + t • nDot)) 0 - mat3Inner P fDot - ⟪zE + zD νDot, νDot⟫_ℝ -
    mat3Inner S nDot ≤ 0) ↔ P = dψ_F ∧ zE = dψ_ν ∧ S = dψ_N ∧ ∀ νDot : Vec3, 0 ≤ ⟪zD νDot,
    νDot⟫_ℝ := by
  have hderiv (fDot nDot : Mat3) (νDot : Vec3) : deriv (fun t : ℝ ↦ ψTilde (F + t • fDot, ν + t
    • νDot, N + t • nDot)) 0 = mat3Inner dψ_F fDot + ⟪dψ_ν, νDot⟫_ℝ + mat3Inner dψ_N nDot := by
    have hcurve := (((hasFDerivAt_id (𝕜 := ℝ) (0 : ℝ)).smul_const fDot).const_add F).prodMk
      ((((hasFDerivAt_id (𝕜 := ℝ) (0 : ℝ)).smul_const νDot).const_add ν).prodMk
      (((hasFDerivAt_id (𝕜 := ℝ) (0 : ℝ)).smul_const nDot).const_add N))
    have hψ0 : HasFDerivAt ψTilde L (F + (0 : ℝ) • fDot, ν + (0 : ℝ) • νDot, N + (0 : ℝ) • nDot)
      := by simpa using hψ
    simpa [Function.comp_def, hL] using ((hψ0.comp (0 : ℝ) hcurve).hasDerivAt).deriv
  simp only [hderiv]; exact coleman_noll_constitutive_iff hzD0 hzD_cont
end TrajectoryColemanNoll
/-- Linear-friction dissipation power (`MB_DLP_PMM.tex`, lines 373–381). -/
theorem inner_linear_dissipation (ς : ℝ) (νDot : Vec3) : ⟪ς • νDot, νDot⟫_ℝ = ς * ‖νDot‖ ^ 2 := by
  rw [inner_smul_left, real_inner_self_eq_norm_sq]; simp
/-- Non-negativity $\mathbf{z}^d \cdot \dot{\nu} \ge 0$ (`MB_DLP_PMM.tex`, lines 373–381). -/
theorem linear_dissipation_nonneg {ς : ℝ} (hς : 0 ≤ ς) (νDot : Vec3) :
    0 ≤ ⟪ς • νDot, νDot⟫_ℝ := by rw [inner_linear_dissipation]; exact mul_nonneg hς (sq_nonneg _)
/-- Quadratic $O(\lambda^2)$ scaling of microstructural couples (`MB_DLP_PMM.tex`, line 381). -/
theorem microCouple_scale_sq (scale : ℝ) (ν z : Vec3) (N S : Mat3) : mat3Act (microSpinMatrix
    (scale • ν))ᵀ (scale • z) + gradMicroSpinContract (scale • N) (scale • S) = (scale ^ 2) •
    (mat3Act (microSpinMatrix ν)ᵀ z + gradMicroSpinContract N S) := by
  ext i; simp only [gradMicroSpinContract_def, mat3Act_def, microSpinMatrix_def, WithLp.ofLp_add,
    WithLp.ofLp_smul, WithLp.ofLp_sum, Pi.add_apply, Pi.smul_apply, Finset.sum_apply]
  have hspin : (-(TauCeti.crossProductMatrix ℝ (scale • ν.ofLp)))ᵀ *ᵥ (scale • z.ofLp) =
      (scale ^ 2) • ((-(TauCeti.crossProductMatrix ℝ ν.ofLp))ᵀ *ᵥ z.ofLp) := by
    rw [map_smul, transpose_neg, transpose_smul, neg_mulVec, smul_mulVec, mulVec_smul,
      transpose_neg, neg_mulVec, smul_neg, smul_smul, sq]
  have hgrad (A : Fin 3) :
      let eA := (EuclideanSpace.single A 1).ofLp
      (vec3Cross (WithLp.toLp 2 ((scale • N) *ᵥ eA)) (WithLp.toLp 2 ((scale • S) *ᵥ eA))).ofLp i =
      scale ^ 2 * (vec3Cross (WithLp.toLp 2 (N *ᵥ eA)) (WithLp.toLp 2 (S *ᵥ eA))).ofLp i := by
    intro eA; rw [ofLp_vec3Cross, ofLp_vec3Cross, smul_mulVec, smul_mulVec]
    change ((scale • (N *ᵥ eA)) ⨯₃ (scale • (S *ᵥ eA))) i = _
    rw [LinearMap.map_smul₂, LinearMap.map_smul, smul_smul, sq, Pi.smul_apply, smul_eq_mul]
  rw [congrFun hspin i, Pi.smul_apply, smul_eq_mul, Finset.sum_congr rfl fun A _ ↦ hgrad A,
    ← Finset.mul_sum]; ring
/-- Eulerian Cauchy stress $(\det F)^{-1} P F^\top$ (`MB_DLP_PMM.tex`, line 387). -/
def cauchyStressPushforward (F P : Mat3) : Mat3 := (1 / F.det) • (P * Fᵀ)
theorem cauchyStressPushforward_def (F P : Mat3) :
    cauchyStressPushforward F P = (1 / F.det) • (P * Fᵀ) := by rfl
/-- Eulerian self-action $(\det F)^{-1} \mathbf{z}$ (`MB_DLP_PMM.tex`, line 388). -/
def selfActionPushforward (F : Mat3) (z : Vec3) : Vec3 := (1 / F.det) • z
theorem selfActionPushforward_def (F : Mat3) (z : Vec3) :
    selfActionPushforward F z = (1 / F.det) • z := by rfl
/-- Eulerian microstress $(\det F)^{-1} \mathcal{S} F^\top$ (`MB_DLP_PMM.tex`, line 389). -/
def microStressPushforward (F S : Mat3) : Mat3 := (1 / F.det) • (S * Fᵀ)
theorem microStressPushforward_def (F S : Mat3) :
    microStressPushforward F S = (1 / F.det) • (S * Fᵀ) := by rfl
/-- Jacobian inverse identities for Eulerian pushforwards (`MB_DLP_PMM.tex`, lines 386–390). -/
theorem det_smul_eulerianPushforwards {F : Mat3} (hF : 0 < F.det) (P S : Mat3) (z : Vec3) :
    F.det • cauchyStressPushforward F P = P * Fᵀ ∧ F.det • selfActionPushforward F z = z ∧ F.det
    • microStressPushforward F S = S * Fᵀ := by
  simp [cauchyStressPushforward_def, selfActionPushforward_def, microStressPushforward_def,
    smul_smul, mul_inv_cancel₀ hF.ne']
/-- Reference-state identity for Eulerian pushforwards at $F = I$ (`MB_DLP_PMM.tex`, 394–398). -/
theorem eulerianPushforwards_one (P S : Mat3) (z : Vec3) : cauchyStressPushforward 1 P =
    P ∧ selfActionPushforward 1 z = z ∧ microStressPushforward 1 S = S := by
  simp [cauchyStressPushforward_def, selfActionPushforward_def, microStressPushforward_def]
/-- Small-strain limit of Eulerian pushforwards at $\nabla u \to 0$ (`MB_DLP_PMM.tex`, 397). -/
theorem tendsto_eulerianPushforwards_smallStrain (P S : Mat3) (z : Vec3) : (∀ᶠ gradU : Mat3 in 𝓝
    0, 0 < (1 + gradU).det) ∧ Tendsto (fun gradU : Mat3 ↦ (cauchyStressPushforward (1 + gradU)
    P, selfActionPushforward (1 + gradU) z, microStressPushforward (1 + gradU) S)) (𝓝 0) (𝓝 (P,
    z, S)) := by
  have hdet : Tendsto (fun gradU : Mat3 ↦ (1 + gradU).det) (𝓝 0) (𝓝 ((1 + (0 : Mat3)).det)) :=
    ((continuous_const.add continuous_id).matrix_det).continuousAt.tendsto
  simp only [add_zero, det_one] at hdet
  have hinv : Tendsto (fun gradU : Mat3 ↦ 1 / (1 + gradU).det) (𝓝 0) (𝓝 (1 / 1)) :=
    tendsto_const_nhds.div hdet one_ne_zero
  have htr : Tendsto (fun gradU : Mat3 ↦ (1 + gradU)ᵀ) (𝓝 0) (𝓝 ((1 + (0 : Mat3))ᵀ)) :=
    ((continuous_const.add continuous_id).matrix_transpose).continuousAt.tendsto
  rw [div_one] at hinv; simp only [add_zero, transpose_one] at htr
  have hP := hinv.smul (tendsto_const_nhds (x := P).mul htr)
  have hz := hinv.smul (tendsto_const_nhds (x := z))
  have hS := hinv.smul (tendsto_const_nhds (x := S).mul htr)
  simp only [one_smul, mul_one] at hP hz hS
  exact ⟨hdet.eventually (lt_mem_nhds zero_lt_one), hP.prodMk_nhds (hz.prodMk_nhds hS)⟩
/-- Objectivity obstruction for naive quadratic dependence on $F$ (`MB_DLP_PMM.tex`, 400–403). -/
theorem not_so3_invariant_naive_quadratic_deformation : ∃ Q ∈ specialOrthogonalGroup (Fin 3) ℝ,
    ∃ F : Mat3, 0 < F.det ∧ (1 / 2 : ℝ) * mat3Inner (Q * F - 1) (Q * F - 1) ≠ (1 / 2 : ℝ) *
    mat3Inner (F - 1) (F - 1) := by
  let Q : Mat3 := diagonal ![-1, -1, 1]
  have hQo : Q ∈ orthogonalGroup (Fin 3) ℝ := by
    rw [mem_orthogonalGroup_iff]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [Q, Matrix.mul_apply, Fin.sum_univ_three]
  refine ⟨Q, mem_specialOrthogonalGroup_iff.mpr ⟨hQo, by simp [Q, det_diagonal,
    Fin.prod_univ_three]⟩, 1, by simp, ?_⟩
  rw [show (1 / 2 : ℝ) * mat3Inner (Q * 1 - 1) (Q * 1 - 1) = 4 by
      simp only [Q, mul_one, mat3Inner_eq_sum, Fin.sum_univ_three]
      norm_num [Matrix.sub_apply, diagonal_apply],
    show (1 / 2 : ℝ) * mat3Inner ((1 : Mat3) - 1) ((1 : Mat3) - 1) = 0 by simp]; norm_num

/-! ### Section 4.2: Quadratic Free Energy Positivity and Errata Note 2 -/

/-- Literal parameter inequalities written at `MB_DLP_PMM.tex`, line 425. -/
def SourceEnergyInequalities (m : ElasticPhasonModuli) : Prop := 0 < m.mu ∧ 0 < m.k2 ∧ 0 < 2 *
    m.k2 + 3 * m.k1 ∧ 0 < m.k2Prime ∧ m.k3Prime < 2 * sqrt (m.mu * m.k2) ∧ 3 * m.k3 + m.k3Prime
    < sqrt ((2 * m.mu + 3 * m.lam) * (2 * m.k2 + 3 * m.k1)) ∧ 0 ≤ m.k0
@[simp] theorem sourceEnergyInequalities_iff {m : ElasticPhasonModuli} :
    SourceEnergyInequalities m ↔ 0 < m.mu ∧ 0 < m.k2 ∧ 0 < 2 * m.k2 + 3 * m.k1 ∧ 0 < m.k2Prime ∧
    m.k3Prime < 2 * sqrt (m.mu * m.k2) ∧ 3 * m.k3 + m.k3Prime < sqrt ((2 * m.mu + 3 * m.lam) *
    (2 * m.k2 + 3 * m.k1)) ∧ 0 ≤ m.k0 := by rfl
private def shearDiag : Mat3 := diagonal ![1, -1, 0]
private lemma shearDiag_props :
    shearDiag.IsSymm ∧ shearDiag.trace = 0 ∧ mat3Inner shearDiag shearDiag = 2 :=
  ⟨isSymm_diagonal _, by simp [shearDiag, Matrix.trace_diagonal, Fin.sum_univ_three],
    by simp only [shearDiag, mat3Inner_eq_sum, Fin.sum_univ_three]; norm_num [diagonal_apply]⟩
private lemma quadraticFreeEnergy_sym_smul (m : ElasticPhasonModuli) {A : Mat3} (hA : A.IsSymm)
    (x y : ℝ) : quadraticFreeEnergy m (x • A) 0 (y • A) = ((1 / 2 : ℝ) * (m.lam * A.trace ^ 2 +
    2 * m.mu * mat3Inner A A)) * x ^ 2 + (m.k3 * A.trace ^ 2 + m.k3Prime * mat3Inner A A) * x *
    y + ((1 / 2 : ℝ) * (m.k1 * A.trace ^ 2 + 2 * m.k2 * mat3Inner A A)) * y ^ 2 := by
  rw [quadraticFreeEnergy_def, infinitesimalStrain_eq_self_of_isSymm (hA.smul x),
    infinitesimalStrain_eq_self_of_isSymm (hA.smul y), infinitesimalRotation_eq_zero_of_isSymm
    (hA.smul y)]
  simp only [mat3Inner_smul_l, mat3Inner_smul_r, show mat3Inner A 1 = A.trace by simp]
  simp only [mat3Inner_apply, transpose_zero, zero_mul, trace_zero, norm_zero]; ring
private lemma sourceInequalities_unit {k3 k3p : ℝ} (h1 : k3p < 2) (h2 : 3 * k3 + k3p < 5) :
    SourceEnergyInequalities ⟨1, 1, 1, 1, 1, 1, k3, k3p⟩ := by
  rw [sourceEnergyInequalities_iff, show sqrt (1 * 1) = 1 by norm_num, show sqrt ((2 * 1 + 3 *
    1) * (2 * 1 + 3 * 1)) = 5 by
      rw [show ((2 * 1 + 3 * 1) * (2 * 1 + 3 * 1) : ℝ) = 5 ^ 2 by norm_num, sqrt_sq (by
        norm_num)]]
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by linarith, h2, by norm_num⟩
/-- Shear-mode smooth-field counterexample to `SourceEnergyInequalities` (Errata Note 2). -/
theorem quadraticFreeEnergy_sourceInequalities_counterexample_shear : ∃ (m :
    ElasticPhasonModuli) (u ν : Vec3 → Vec3), 0 < m.lam ∧ 0 < m.k0 ∧ SourceEnergyInequalities m
    ∧ ContDiff ℝ ∞ u ∧ ContDiff ℝ ∞ ν ∧ quadraticFreeEnergy m (deformationMatrix u 0) (ν 0)
    (deformationMatrix ν 0) = -2 ∧ quadraticFreeEnergy m (deformationMatrix u 0) (ν 0)
    (deformationMatrix ν 0) < 0 := by
  let m : ElasticPhasonModuli := ⟨1, 1, 1, 1, 1, 1, 1, -3⟩
  let u : Vec3 → Vec3 := fun x ↦ (toEuclideanCLM (𝕜 := ℝ) shearDiag) x
  have hgrad : deformationMatrix u 0 = (1 : ℝ) • shearDiag := by
    simpa [u, coe_toEuclideanCLM_eq_toEuclideanLin] using deformationMatrix_affine shearDiag 0 0
  have hval : quadraticFreeEnergy m (deformationMatrix u 0) (u 0) (deformationMatrix u 0) = -2
    := by
    rw [hgrad, show u 0 = 0 from map_zero _, quadraticFreeEnergy_sym_smul m shearDiag_props.1,
      shearDiag_props.2.1, shearDiag_props.2.2]; norm_num [m]
  exact ⟨m, u, u, by norm_num [m], by norm_num [m], sourceInequalities_unit (by norm_num) (by
    norm_num), (toEuclideanCLM (𝕜 := ℝ) shearDiag).contDiff, (toEuclideanCLM (𝕜 := ℝ)
    shearDiag).contDiff, hval, by linarith⟩
/-- Volumetric smooth-field counterexample to `SourceEnergyInequalities` (Errata Note 2). -/
theorem quadraticFreeEnergy_sourceInequalities_counterexample_bulk : ∃ (m : ElasticPhasonModuli)
    (u ν : Vec3 → Vec3), 0 < m.lam ∧ 0 < m.k0 ∧ SourceEnergyInequalities m ∧ ContDiff ℝ ∞ u ∧
    ContDiff ℝ ∞ ν ∧ quadraticFreeEnergy m (deformationMatrix u 0) (ν 0) (deformationMatrix ν 0)
    = -3 ∧ quadraticFreeEnergy m (deformationMatrix u 0) (ν 0) (deformationMatrix ν 0) < 0 := by
  let m : ElasticPhasonModuli := ⟨1, 1, 1, 1, 1, 1, -2, 0⟩
  have hval : quadraticFreeEnergy m (deformationMatrix id 0) (id (0 : Vec3)) (deformationMatrix
    id 0) = -3 := by
    rw [deformationMatrix_id 0, id_eq, ← one_smul ℝ (1 : Mat3), quadraticFreeEnergy_sym_smul m
      isSymm_one]
    simp only [m, Matrix.trace_one, mat3Inner_apply, transpose_one, one_mul, Fintype.card_fin]
    norm_num
  exact ⟨m, id, id, by norm_num [m], by norm_num [m], sourceInequalities_unit (by norm_num) (by
    norm_num), contDiff_id, contDiff_id, hval, by linarith⟩
/-- Repaired exact modulus conditions for $\psi(\nabla u, \nu, N) \ge 0$
(`README.md#formalization-notes` Note 2). -/
def IsPositiveSemidefiniteModuli (m : ElasticPhasonModuli) : Prop := 0 ≤ m.mu ∧ 0 ≤ m.k2 ∧ 0 ≤ 2
    * m.mu + 3 * m.lam ∧ 0 ≤ 2 * m.k2 + 3 * m.k1 ∧ 0 ≤ m.k2Prime ∧ 0 ≤ m.k0 ∧ |m.k3Prime| ≤ 2 *
    sqrt (m.mu * m.k2) ∧ |3 * m.k3 + m.k3Prime| ≤ sqrt ((2 * m.mu + 3 * m.lam) * (2 * m.k2 + 3 *
    m.k1))
@[simp] theorem isPositiveSemidefiniteModuli_iff {m : ElasticPhasonModuli} :
    IsPositiveSemidefiniteModuli m ↔ 0 ≤ m.mu ∧ 0 ≤ m.k2 ∧ 0 ≤ 2 * m.mu + 3 * m.lam ∧ 0 ≤ 2 *
    m.k2 + 3 * m.k1 ∧ 0 ≤ m.k2Prime ∧ 0 ≤ m.k0 ∧ |m.k3Prime| ≤ 2 * sqrt (m.mu * m.k2) ∧ |3 *
    m.k3 + m.k3Prime| ≤ sqrt ((2 * m.mu + 3 * m.lam) * (2 * m.k2 + 3 * m.k1)) := by rfl
/-- Repaired strict positivity conditions on `quadraticFreeEnergy` (`README.md#formalization-notes`
Note 2). -/
def IsStrictlyPositiveModuli (m : ElasticPhasonModuli) : Prop := 0 < m.mu ∧ 0 < m.k2 ∧ 0 < 2 *
    m.mu + 3 * m.lam ∧ 0 < 2 * m.k2 + 3 * m.k1 ∧ 0 < m.k2Prime ∧ 0 ≤ m.k0 ∧ |m.k3Prime| < 2 *
    sqrt (m.mu * m.k2) ∧ |3 * m.k3 + m.k3Prime| < sqrt ((2 * m.mu + 3 * m.lam) * (2 * m.k2 + 3 *
    m.k1))
@[simp] theorem isStrictlyPositiveModuli_iff {m : ElasticPhasonModuli} :
    IsStrictlyPositiveModuli m ↔ 0 < m.mu ∧ 0 < m.k2 ∧ 0 < 2 * m.mu + 3 * m.lam ∧ 0 < 2 * m.k2 +
    3 * m.k1 ∧ 0 < m.k2Prime ∧ 0 ≤ m.k0 ∧ |m.k3Prime| < 2 * sqrt (m.mu * m.k2) ∧ |3 * m.k3 +
    m.k3Prime| < sqrt ((2 * m.mu + 3 * m.lam) * (2 * m.k2 + 3 * m.k1)) := by rfl
/-- Strict modulus positivity implies positive semidefiniteness. -/
theorem IsStrictlyPositiveModuli.isPositiveSemidefiniteModuli {m : ElasticPhasonModuli} (hm :
    IsStrictlyPositiveModuli m) : IsPositiveSemidefiniteModuli m := by
  rcases isStrictlyPositiveModuli_iff.mp hm with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  exact ⟨h1.le, h2.le, h3.le, h4.le, h5.le, h6, h7.le, h8.le⟩
private lemma mat3Inner_dev (A B : Mat3) : mat3Inner (A - (A.trace / 3) • (1 : Mat3)) (B -
    (B.trace / 3) • (1 : Mat3)) = mat3Inner A B - (1 / 3 : ℝ) * A.trace * B.trace := by
  simp only [mat3Inner_apply, transpose_sub, transpose_smul, transpose_one, sub_mul, mul_sub,
    smul_mul_assoc, mul_smul_comm, one_mul, mul_one, trace_sub, trace_smul, trace_transpose,
    Matrix.trace_one, Fintype.card_fin, smul_eq_mul]; ring
private lemma binary_quad_nonneg_iff {a b c : ℝ} : (∀ x y : ℝ, 0 ≤ a * x ^ 2 + 2 * c * x * y + b
    * y ^ 2) ↔ 0 ≤ a ∧ 0 ≤ b ∧ |c| ≤ sqrt (a * b) := by
  refine ⟨fun h ↦ ⟨by simpa using h 1 0, by simpa using h 0 1, ?_⟩, fun ⟨ha, hb, hc⟩ x y ↦ ?_⟩
  · refine sqrt_sq_eq_abs c ▸ sqrt_le_sqrt ?_
    rcases eq_or_ne a 0 with rfl | ha0
    · by_contra hne; replace hne : c ≠ 0 := fun hc0 ↦ hne (by simp [hc0])
      linarith [h ((-b - 1) / (2 * c)) 1, show 0 * ((-b - 1) / (2 * c)) ^ 2 + 2 * c * ((-b - 1)
        / (2 * c)) * 1 + b * 1 ^ 2 = -1 by field_simp [hne]; ring]
    · exact le_of_sub_nonneg (nonneg_of_mul_nonneg_right (by linarith [h (-c) a])
        (lt_of_le_of_ne (by simpa using h 1 0) ha0.symm))
  · have hc2 : c ^ 2 ≤ a * b := by
      simpa [sq_abs, sq_sqrt (mul_nonneg ha hb)] using pow_le_pow_left₀ (abs_nonneg c) hc 2
    rcases eq_or_ne a 0 with rfl | ha0
    · obtain rfl : c = 0 := sq_eq_zero_iff.mp (le_antisymm (by simpa using hc2) (sq_nonneg c))
      nlinarith [sq_nonneg y]
    · exact nonneg_of_mul_nonneg_right (by nlinarith [sq_nonneg (a * x + c * y), sq_nonneg y])
        (lt_of_le_of_ne ha ha0.symm)
private lemma binary_quad_pos_of_strict {a b c x y : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : |c| <
    sqrt (a * b)) (hxy : x ≠ 0 ∨ y ≠ 0) : 0 < a * x ^ 2 + 2 * c * x * y + b * y ^ 2 := by
  have hc2 : c ^ 2 < a * b := by
    simpa [sq_abs, sq_sqrt (mul_pos ha hb).le] using pow_lt_pow_left₀ hc (abs_nonneg c)
      two_ne_zero
  rcases eq_or_ne y 0 with rfl | hy
  · simpa using mul_pos ha (sq_pos_of_ne_zero (hxy.resolve_right (by simp)))
  · exact pos_of_mul_pos_right
      (by nlinarith [sq_nonneg (a * x + c * y), sq_pos_of_ne_zero hy]) ha.le
/-- Spherical–deviatoric decomposition of `quadraticFreeEnergy` (`MB_DLP_PMM.tex`, 408–425). -/
theorem quadraticFreeEnergy_spherical_deviatoric_decomp (m : ElasticPhasonModuli) (gradU : Mat3)
    (ν : Vec3) (N : Mat3) :
    let E := infinitesimalStrain gradU; let S := infinitesimalStrain N
    let W := infinitesimalRotation N; let Edev := E - (E.trace / 3) • (1 : Mat3)
    let Sdev := S - (S.trace / 3) • (1 : Mat3)
    quadraticFreeEnergy m gradU ν N = (1 / 6 : ℝ) * ((2 * m.mu + 3 * m.lam) * E.trace ^ 2 +
      2 * (3 * m.k3 + m.k3Prime) * E.trace * S.trace + (2 * m.k2 + 3 * m.k1) * S.trace ^ 2) +
      (m.mu * mat3Inner Edev Edev + m.k3Prime * mat3Inner Sdev Edev +
        m.k2 * mat3Inner Sdev Sdev) +
      m.k2Prime * mat3Inner W W + (1 / 2 : ℝ) * m.k0 * ‖ν‖ ^ 2 := by
  dsimp only; rw [quadraticFreeEnergy_def, mat3Inner_dev (infinitesimalStrain gradU)
    (infinitesimalStrain gradU), mat3Inner_dev (infinitesimalStrain N) (infinitesimalStrain N),
    mat3Inner_dev (infinitesimalStrain N) (infinitesimalStrain gradU),
    show mat3Inner (infinitesimalStrain gradU) 1 = (infinitesimalStrain gradU).trace by simp,
    show mat3Inner N 1 = (infinitesimalStrain N).trace by simp [trace_infinitesimalStrain]]; ring
section FrobeniusEnergy
open scoped Norms.Frobenius
private lemma mat3Inner_eq_frob_inner (X Y : Mat3) : mat3Inner X Y = ⟪X, Y⟫_ℝ := by
  rw [mat3Inner_apply, frobenius_inner_eq_trace_conjTranspose_mul,
    conjTranspose_eq_transpose_of_trivial]
private lemma deviatoric_frob_lower_bound (m : ElasticPhasonModuli) (A B : Mat3) : m.mu * ‖A‖ ^
    2 + 2 * (-(|m.k3Prime| / 2)) * ‖A‖ * ‖B‖ + m.k2 * ‖B‖ ^ 2 ≤ m.mu * mat3Inner A A + m.k3Prime
    * mat3Inner B A + m.k2 * mat3Inner B B := by
  have habs : |m.k3Prime * ⟪A, B⟫_ℝ| ≤ |m.k3Prime| * (‖A‖ * ‖B‖) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm A B) (abs_nonneg _)
  rw [mat3Inner_eq_frob_inner A A, mat3Inner_eq_frob_inner B B, mat3Inner_eq_frob_inner B A,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm A B]
  linarith [(abs_le.mp habs).1]
/-- Exact IFF characterization of non-negativity of `quadraticFreeEnergy`
(`README.md#formalization-notes` Note 2). -/
theorem quadraticFreeEnergy_nonneg_iff (m : ElasticPhasonModuli) : (∀ gradU : Mat3, ∀ ν : Vec3,
    ∀ N : Mat3, 0 ≤ quadraticFreeEnergy m gradU ν N) ↔ IsPositiveSemidefiniteModuli m := by
  refine ⟨fun h ↦ ?_, fun hm gradU ν N ↦ ?_⟩
  · have hvol (x y : ℝ) : 0 ≤ (2 * m.mu + 3 * m.lam) * x ^ 2 +
        2 * (3 * m.k3 + m.k3Prime) * x * y + (2 * m.k2 + 3 * m.k1) * y ^ 2 := by
      have hxy := h ((x / 3) • (1 : Mat3)) 0 ((y / 3) • (1 : Mat3))
      rw [quadraticFreeEnergy_sym_smul m isSymm_one,
        show (1 : Mat3).trace = 3 by simp [Fintype.card_fin],
        show mat3Inner 1 1 = 3 by simp [Fintype.card_fin]] at hxy; linarith
    obtain ⟨hbu, hbn, hbc⟩ := binary_quad_nonneg_iff.mp hvol
    have hdev (x y : ℝ) : 0 ≤ m.mu * x ^ 2 + 2 * (m.k3Prime / 2) * x * y + m.k2 * y ^ 2 := by
      have hxy := h (x • shearDiag) 0 (y • shearDiag)
      rw [quadraticFreeEnergy_sym_smul m shearDiag_props.1, shearDiag_props.2.1,
        shearDiag_props.2.2] at hxy; linarith
    obtain ⟨hmu, hk2, hsc_half⟩ := binary_quad_nonneg_iff.mp hdev
    have hsc : |m.k3Prime| ≤ 2 * sqrt (m.mu * m.k2) := by
      rw [abs_div, Nat.abs_ofNat] at hsc_half; linarith
    let W₀ : Mat3 := !![0, 1, 0; -1, 0, 0; 0, 0, 0]
    have hW_skw : W₀ᵀ = -W₀ := by ext i j; fin_cases i <;> fin_cases j <;> simp [W₀]
    have hk2p : 0 ≤ m.k2Prime := by
      have hw := h 0 0 W₀; rw [quadraticFreeEnergy_def, infinitesimalStrain_zero,
        infinitesimalStrain_eq_zero_of_transpose_eq_neg hW_skw,
        infinitesimalRotation_eq_self_of_transpose_eq_neg hW_skw,
        show mat3Inner W₀ W₀ = 2 by
          simp only [W₀, mat3Inner_eq_sum, Fin.sum_univ_three, Matrix.of_apply, cons_val_zero,
            cons_val_one]; norm_num,
        show mat3Inner W₀ 1 = 0 by simp [W₀, Matrix.trace, Fin.sum_univ_three]] at hw
      simp only [mat3Inner_apply, transpose_zero, zero_mul, trace_zero, norm_zero] at hw; linarith
    have hk0 : 0 ≤ m.k0 := by
      let e₀ : Vec3 := EuclideanSpace.single 0 1; have hv := h 0 e₀ 0
      rw [quadraticFreeEnergy_def, infinitesimalStrain_zero, infinitesimalRotation_zero,
        show ‖e₀‖ = 1 by simp [e₀, PiLp.norm_single]] at hv
      simp only [mat3Inner_apply, transpose_zero, zero_mul, trace_zero] at hv; linarith
    exact ⟨hmu, hk2, hbu, hbn, hk2p, hk0, hsc, hbc⟩
  · rcases isPositiveSemidefiniteModuli_iff.mp hm with ⟨hmu, hk2, hbu, hbn, hk2p, hk0, hsc, hbc⟩
    rw [quadraticFreeEnergy_spherical_deviatoric_decomp,
      mat3Inner_eq_frob_inner (infinitesimalRotation N), real_inner_self_eq_norm_sq]
    have hsc_half : |-(|m.k3Prime| / 2)| ≤ sqrt (m.mu * m.k2) := by
      rw [abs_neg, abs_div, abs_abs, Nat.abs_ofNat]; linarith
    let Edev := infinitesimalStrain gradU - ((infinitesimalStrain gradU).trace / 3) • (1 : Mat3)
    let Sdev := infinitesimalStrain N - ((infinitesimalStrain N).trace / 3) • (1 : Mat3)
    linarith [(binary_quad_nonneg_iff.mpr ⟨hbu, hbn, hbc⟩) (infinitesimalStrain gradU).trace
        (infinitesimalStrain N).trace,
      le_trans ((binary_quad_nonneg_iff.mpr ⟨hmu, hk2, hsc_half⟩) ‖Edev‖ ‖Sdev‖)
        (deviatoric_frob_lower_bound m Edev Sdev),
      show 0 ≤ m.k2Prime * ‖infinitesimalRotation N‖ ^ 2 by positivity,
      show 0 ≤ (1 / 2 : ℝ) * m.k0 * ‖ν‖ ^ 2 by positivity]
/-- Strict positivity $\psi(\nabla u, \nu, N) > 0$ under `IsStrictlyPositiveModuli m`. -/
theorem quadraticFreeEnergy_pos_of_strict {m : ElasticPhasonModuli} (hm :
    IsStrictlyPositiveModuli m) {gradU : Mat3} (ν : Vec3) {N : Mat3} (hne : infinitesimalStrain
    gradU ≠ 0 ∨ N ≠ 0) : 0 < quadraticFreeEnergy m gradU ν N := by
  rcases isStrictlyPositiveModuli_iff.mp hm with ⟨hmu, hk2, hbu, hbn, hk2p, hk0, hsc, hbc⟩
  rw [quadraticFreeEnergy_spherical_deviatoric_decomp]
  let E := infinitesimalStrain gradU; let S := infinitesimalStrain N
  let W := infinitesimalRotation N; let Edev := E - (E.trace / 3) • (1 : Mat3)
  let Sdev := S - (S.trace / 3) • (1 : Mat3)
  rw [mat3Inner_eq_frob_inner W W, real_inner_self_eq_norm_sq]
  have hsc_half : |-(|m.k3Prime| / 2)| < sqrt (m.mu * m.k2) := by
    rw [abs_neg, abs_div, abs_abs, Nat.abs_ofNat]; linarith
  have h1_nn := (binary_quad_nonneg_iff.mpr ⟨hbu.le, hbn.le, hbc.le⟩) E.trace S.trace
  have h2_lb := deviatoric_frob_lower_bound m Edev Sdev
  have h2_nn := le_trans ((binary_quad_nonneg_iff.mpr ⟨hmu.le, hk2.le, hsc_half.le⟩) _ _) h2_lb
  have h3_nn : 0 ≤ m.k2Prime * ‖W‖ ^ 2 := by positivity
  have h4_nn : 0 ≤ (1 / 2 : ℝ) * m.k0 * ‖ν‖ ^ 2 := by positivity
  by_cases htr : E.trace ≠ 0 ∨ S.trace ≠ 0
  · linarith [binary_quad_pos_of_strict hbu hbn hbc htr]
  · push Not at htr; by_cases hdev : Edev ≠ 0 ∨ Sdev ≠ 0
    · linarith [binary_quad_pos_of_strict hmu hk2 hsc_half
        (hdev.imp norm_ne_zero_iff.mpr norm_ne_zero_iff.mpr)]
    · push Not at hdev; have hE0 : E = 0 := by simpa [Edev, htr.1] using hdev.1
      have hS0 : S = 0 := by simpa [Sdev, htr.2] using hdev.2
      have hW_ne : W ≠ 0 := fun hW0 ↦ hne.elim (fun hEne ↦ hEne hE0) fun hNne ↦ hNne (by
        have hdecomp := infinitesimalStrain_add_infinitesimalRotation N
        change S + W = N at hdecomp; rw [← hdecomp, hS0, hW0, add_zero])
      linarith [mul_pos hk2p (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hW_ne))]
end FrobeniusEnergy
/-- Strict energy positivity implies $\zeta = k_2 + k_2' > 0$. -/
theorem IsStrictlyPositiveModuli.zeta_pos {m : ElasticPhasonModuli}
    (hm : IsStrictlyPositiveModuli m) : 0 < m.zeta := by
  rcases isStrictlyPositiveModuli_iff.mp hm with ⟨_, hk2, _, _, hk2p, _, _, _⟩
  rw [zeta_def]; linarith
/-- Strict energy positivity implies $\zeta + \gamma = 2 k_2 + k_1 > 0$. -/
theorem IsStrictlyPositiveModuli.zeta_add_gamma_pos {m : ElasticPhasonModuli}
    (hm : IsStrictlyPositiveModuli m) : 0 < m.zeta + m.gamma := by
  rcases isStrictlyPositiveModuli_iff.mp hm with ⟨_, hk2, _, hbn, _, _, _, _⟩
  rw [zeta_def, gamma_def]; linarith
/-- Strict energy positivity implies $\lambda + 2\mu > 0$. -/
theorem IsStrictlyPositiveModuli.lam_add_two_mu_pos {m : ElasticPhasonModuli}
    (hm : IsStrictlyPositiveModuli m) : 0 < m.lam + 2 * m.mu := by
  rcases isStrictlyPositiveModuli_iff.mp hm with ⟨hmu, _, hbu, _, _, _, _, _⟩; linarith
/-- Strict energy positivity implies $\chi^2 < \mu \zeta$. -/
theorem IsStrictlyPositiveModuli.chi_sq_lt_mu_mul_zeta {m : ElasticPhasonModuli}
    (hm : IsStrictlyPositiveModuli m) : m.chi ^ 2 < m.mu * m.zeta := by
  rcases isStrictlyPositiveModuli_iff.mp hm with ⟨hmu, hk2, _, _, hk2p, _, hsc, _⟩
  have hsq := pow_lt_pow_left₀ hsc (abs_nonneg _) two_ne_zero
  rw [chi_def, zeta_def]; rw [sq_abs, mul_pow, sq_sqrt (mul_pos hmu hk2).le] at hsq; nlinarith
/-- Strict energy positivity implies $(\alpha + \chi)^2 < (\lambda + 2\mu)(\zeta + \gamma)$. -/
theorem IsStrictlyPositiveModuli.alpha_add_chi_sq_lt {m : ElasticPhasonModuli}
    (hm : IsStrictlyPositiveModuli m) :
    (m.alpha + m.chi) ^ 2 < (m.lam + 2 * m.mu) * (m.zeta + m.gamma) := by
  rcases isStrictlyPositiveModuli_iff.mp hm with ⟨hmu, hk2, hbu, hbn, _, _, hsc, hbc⟩
  rw [alpha_def, chi_def, zeta_def, gamma_def]
  let u₁ := sqrt (2 * m.mu + 3 * m.lam); let v₁ := sqrt (2 * m.k2 + 3 * m.k1)
  let u₂ := 2 * sqrt m.mu; let v₂ := 2 * sqrt m.k2
  have hsum : |3 * (m.k3 + m.k3Prime)| < u₁ * v₁ + u₂ * v₂ := by
    have htri : |3 * (m.k3 + m.k3Prime)| ≤ |3 * m.k3 + m.k3Prime| + 2 * |m.k3Prime| := by
      rw [show 3 * (m.k3 + m.k3Prime) = (3 * m.k3 + m.k3Prime) + 2 * m.k3Prime by ring]
      exact (abs_add_le _ _).trans (by rw [abs_mul, Nat.abs_ofNat])
    rw [sqrt_mul hbu.le] at hbc; rw [sqrt_mul hmu.le] at hsc; dsimp [u₁, v₁, u₂, v₂]; linarith
  have h1 := pow_lt_pow_left₀ hsum (abs_nonneg _) two_ne_zero; rw [sq_abs] at h1
  nlinarith [sq_nonneg (u₁ * v₂ - u₂ * v₁), sq_sqrt hbu.le, sq_sqrt hbn.le, sq_sqrt hmu.le,
    sq_sqrt hk2.le]
/-- Strict positivity of `icosahedralAlPdMnModuli chi 0 k0` (`MB_DLP_PMM.tex`, Section 7). -/
theorem isStrictlyPositiveModuli_icosahedralAlPdMnModuli_alpha_zero {chi k0 : ℝ} (hk0 : 0 ≤ k0)
    (hchi : |chi| < sqrt (65 * (319 / 10000))) :
    IsStrictlyPositiveModuli (icosahedralAlPdMnModuli chi 0 k0) := by
  rw [isStrictlyPositiveModuli_iff]
  simp only [icosahedralAlPdMnModuli_mu, icosahedralAlPdMnModuli_k2, icosahedralAlPdMnModuli_lam,
    icosahedralAlPdMnModuli_k1, icosahedralAlPdMnModuli_k2Prime, icosahedralAlPdMnModuli_k0,
    icosahedralAlPdMnModuli_k3, icosahedralAlPdMnModuli_k3Prime]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, hk0,
    by rw [abs_mul, Nat.abs_ofNat]; linarith, ?_⟩
  rw [show 3 * (0 - chi) + 2 * chi = -chi by ring, abs_neg]
  exact lt_of_lt_of_le hchi (sqrt_le_sqrt (by norm_num))
/-- Benchmark instantiation on Al-Pd-Mn moduli at $\chi = 0.1$, $\alpha = 0$, $k_0 = 0$. -/
theorem isStrictlyPositiveModuli_icosahedralAlPdMnModuli_benchmark :
    IsStrictlyPositiveModuli (icosahedralAlPdMnModuli (1 / 10) 0 0) := by
  refine isStrictlyPositiveModuli_icosahedralAlPdMnModuli_alpha_zero le_rfl ?_
  rw [abs_of_pos (by norm_num), ← sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 10)]
  exact sqrt_lt_sqrt (by norm_num) (by norm_num)

/-! ### Section 4.3: Constitutive Fréchet Derivatives and Coupled PDE Reduction -/

open scoped Norms.L2Operator
/-- Continuous linear functional $H \mapsto \langle A, H \rangle_{\mathrm{F}}$ on `Mat3`. -/
def mat3InnerCLM (A : Mat3) : Mat3 →L[ℝ] ℝ := LinearMap.toContinuousLinearMap ⟨⟨fun B ↦
    mat3Inner A B, fun _ _ ↦ by simp [mul_add, trace_add]⟩, fun _ _ ↦ by simp⟩
@[simp] theorem mat3InnerCLM_apply (A B : Mat3) : mat3InnerCLM A B = mat3Inner A B := by rfl
private lemma mat3Inner_isSymm_strain {A : Mat3} (hA : A.IsSymm) (H : Mat3) : mat3Inner A
    (infinitesimalStrain H) = mat3Inner A H := by
  rw [infinitesimalStrain_def]
  simp only [mat3Inner_apply, mul_smul_comm, mul_add, trace_smul, trace_add, smul_eq_mul]
  linarith [show (Aᵀ * Hᵀ).trace = (Aᵀ * H).trace by
    rw [← trace_transpose (Aᵀ * Hᵀ), transpose_mul, transpose_transpose, transpose_transpose,
      hA.eq, trace_mul_comm H A]]
private lemma mat3Inner_skew_rotation {A : Mat3} (hA : Aᵀ = -A) (H : Mat3) : mat3Inner A
    (infinitesimalRotation H) = mat3Inner A H := by
  rw [infinitesimalRotation_def]
  simp only [mat3Inner_apply, mul_smul_comm, mul_sub, trace_smul, trace_sub, smul_eq_mul]
  linarith [show (Aᵀ * Hᵀ).trace = -(Aᵀ * H).trace by
    rw [← trace_transpose (Aᵀ * Hᵀ), transpose_mul, transpose_transpose, transpose_transpose,
      trace_mul_comm H A, show A * H = (-Aᵀ) * H by rw [hA, neg_neg], neg_mul, trace_neg]]
private lemma hasFDerivAt_of_quad_bound {f : Mat3 → ℝ} {L : Mat3 →L[ℝ] ℝ} {X : Mat3} {C : ℝ} (hC
    : 0 ≤ C) (hrem : ∀ H : Mat3, |f (X + H) - f X - L H| ≤ C * ‖H‖ ^ 2) : HasFDerivAt f L X :=
    by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]; intro ε hε
  by_cases hC0 : C = 0
  · refine Eventually.of_forall fun H ↦ ?_; have h0 := hrem H; rw [hC0, zero_mul] at h0
    simpa [norm_eq_abs] using h0.trans (mul_nonneg hε.le (norm_nonneg H))
  · have hCp : 0 < C := lt_of_le_of_ne hC (Ne.symm hC0)
    filter_upwards [ball_mem_nhds (0 : Mat3) (div_pos hε hCp)] with H hH
    have hCH : C * ‖H‖ ≤ ε := by
      rw [mul_comm]; exact (le_div_iff₀ hCp).mp (by simpa using hH : ‖H‖ < ε / C).le
    calc ‖f (X + H) - f X - L H‖ = |f (X + H) - f X - L H| := norm_eq_abs _
      _ ≤ (C * ‖H‖) * ‖H‖ := by simpa [sq, mul_assoc] using hrem H
      _ ≤ ε * ‖H‖ := mul_le_mul_of_nonneg_right hCH (norm_nonneg H)
private lemma abs_quad_strain_rot_le (a b c : ℝ) (H : Mat3) : |a * (mat3Inner H 1) ^ 2 + b *
    mat3Inner (infinitesimalStrain H) (infinitesimalStrain H) + c * mat3Inner
    (infinitesimalRotation H) (infinitesimalRotation H)| ≤ (9 * |a| + 9 * |b| + 9 * |c|) * ‖H‖ ^
    2 := by
  have hent (i j : Fin 3) : |H i j| ≤ ‖H‖ := by
    simpa [norm_eq_abs] using norm_apply_le_l2_opNorm H i j
  have hH9 : mat3Inner H H ≤ 9 * ‖H‖ ^ 2 := by
    rw [mat3Inner_eq_sum]; refine (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ show
      H j i * H j i ≤ ‖H‖ ^ 2 by
        nlinarith [hent j i, sq_abs (H j i), abs_nonneg (H j i)]).trans_eq ?_
    simp [Finset.sum_const]; ring
  have hnn (M : Mat3) : 0 ≤ mat3Inner M M := by
    rw [mat3Inner_eq_sum]; exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      mul_self_nonneg _
  have horth : mat3Inner (infinitesimalStrain H) (infinitesimalStrain H) + mat3Inner
    (infinitesimalRotation H) (infinitesimalRotation H) = mat3Inner H H := by
    simp only [mat3Inner_eq_sum, infinitesimalStrain_apply, infinitesimalRotation_apply,
      Fin.sum_univ_three]; ring
  have hT : (mat3Inner H 1) ^ 2 ≤ 9 * ‖H‖ ^ 2 := by
    have htr : |mat3Inner H 1| ≤ 3 * ‖H‖ := by
      rw [show mat3Inner H 1 = H 0 0 + H 1 1 + H 2 2 by simp [Matrix.trace, Fin.sum_univ_three]]
      linarith [abs_add_le (H 0 0 + H 1 1) (H 2 2), abs_add_le (H 0 0) (H 1 1), hent 0 0, hent 1
        1, hent 2 2]
    have h := pow_le_pow_left₀ (abs_nonneg _) htr 2; rw [sq_abs] at h; linarith
  have hmul {d x : ℝ} (hx0 : 0 ≤ x) (hx9 : x ≤ 9 * ‖H‖ ^ 2) : |d * x| ≤ 9 * |d| * ‖H‖ ^ 2 := by
    rw [abs_mul, abs_of_nonneg hx0]; nlinarith [abs_nonneg d]
  let E := infinitesimalStrain H; let W := infinitesimalRotation H
  linarith [abs_add_le (a * (mat3Inner H 1) ^ 2 + b * mat3Inner E E) (c * mat3Inner W W),
    abs_add_le (a * (mat3Inner H 1) ^ 2) (b * mat3Inner E E), hmul (d := a) (sq_nonneg _) hT,
    hmul (d := b) (hnn E) (by linarith [horth, hnn W, hH9]),
    hmul (d := c) (hnn W) (by linarith [horth, hnn E, hH9])]
private lemma trace_eq_mat3Inner_one (A : Mat3) : A.trace = mat3Inner A 1 := by simp
/-- Partial Fréchet derivative $\partial_{\nabla u} \psi = P$ (`MB_DLP_PMM.tex`, 427–433). -/
theorem hasFDerivAt_quadraticFreeEnergy_gradU (m : ElasticPhasonModuli) (gradU : Mat3)
    (ν : Vec3) (N : Mat3) : HasFDerivAt (fun G : Mat3 ↦ quadraticFreeEnergy m G ν N)
      (mat3InnerCLM (piolaStressLinear m gradU N)) gradU := by
  refine hasFDerivAt_of_quad_bound (C := 9 * |(1 / 2 : ℝ) * m.lam| + 9 * |m.mu| + 9 * |(0 : ℝ)|)
    (by positivity) fun H ↦ (le_of_eq (congrArg abs ?_)).trans
      (abs_quad_strain_rot_le ((1 / 2 : ℝ) * m.lam) m.mu 0 H)
  rw [mat3InnerCLM_apply, piolaStressLinear_def, quadraticFreeEnergy_def,
    quadraticFreeEnergy_def, infinitesimalStrain_add]
  simp only [trace_eq_mat3Inner_one, mat3Inner_add_l, mat3Inner_add_r, mat3Inner_smul_l,
    mat3Inner_comm (1 : Mat3) H,
    show mat3Inner (infinitesimalStrain H) 1 = mat3Inner H 1 by simp [trace_infinitesimalStrain],
    mat3Inner_isSymm_strain (isSymm_infinitesimalStrain gradU) H,
    mat3Inner_isSymm_strain (isSymm_infinitesimalStrain N) H,
    mat3Inner_comm (infinitesimalStrain H) (infinitesimalStrain gradU),
    mat3Inner_comm (infinitesimalStrain N) (infinitesimalStrain gradU)]; ring
/-- Directional derivative of `quadraticFreeEnergy` in $\nabla u$ (`MB_DLP_PMM.tex`, 431). -/
theorem fderiv_quadraticFreeEnergy_gradU_apply (m : ElasticPhasonModuli) (gradU : Mat3)
    (ν : Vec3) (N H : Mat3) : fderiv ℝ (fun G : Mat3 ↦ quadraticFreeEnergy m G ν N) gradU H =
      mat3Inner (piolaStressLinear m gradU N) H := by
  rw [(hasFDerivAt_quadraticFreeEnergy_gradU m gradU ν N).fderiv, mat3InnerCLM_apply]
/-- Partial Fréchet derivative $\partial_\nu \psi = k_0 \nu$ (`MB_DLP_PMM.tex`, line 434). -/
theorem hasFDerivAt_quadraticFreeEnergy_phase (m : ElasticPhasonModuli) (gradU : Mat3)
    (ν : Vec3) (N : Mat3) :
    HasFDerivAt (fun v : Vec3 ↦ quadraticFreeEnergy m gradU v N) (innerSL ℝ (m.k0 • ν)) ν := by
  rw [show (fun v : Vec3 ↦ quadraticFreeEnergy m gradU v N) =
    fun v : Vec3 ↦ quadraticFreeEnergy m gradU 0 N + ((1 / 2 : ℝ) * m.k0) * ‖v‖ ^ 2 by
      ext v; rw [quadraticFreeEnergy_def, quadraticFreeEnergy_def]; simp [mul_assoc]]
  have hnsq := (hasStrictFDerivAt_norm_sq ν).hasFDerivAt.const_mul ((1 / 2 : ℝ) * m.k0)
  rw [show ((1 / 2 : ℝ) * m.k0) • (2 • innerSL ℝ ν) = innerSL ℝ (m.k0 • ν) by
    ext w; simp; ring] at hnsq
  exact hnsq.const_add (quadraticFreeEnergy m gradU 0 N)
/-- Gradient $\nabla_\nu \psi = k_0 \nu$ and `selfActionLinear` (`MB_DLP_PMM.tex`, line 434). -/
theorem gradient_quadraticFreeEnergy_phase (m : ElasticPhasonModuli) (gradU : Mat3) (ν : Vec3)
    (N : Mat3) : gradient (fun v : Vec3 ↦ quadraticFreeEnergy m gradU v N) ν = m.k0 • ν ∧
      ∀ (ς : ℝ) (νDot : Vec3), selfActionLinear m.k0 ς ν νDot =
        gradient (fun v : Vec3 ↦ quadraticFreeEnergy m gradU v N) ν + ς • νDot := by
  have hgrad := (hasGradientAt_iff_hasFDerivAt.mpr
    (hasFDerivAt_quadraticFreeEnergy_phase m gradU ν N)).gradient
  exact ⟨hgrad, fun ς νDot ↦ by rw [hgrad, selfActionLinear_def]⟩
/-- Partial Fréchet derivative $\partial_N \psi = \mathcal{S}$ (`MB_DLP_PMM.tex`, 435–441). -/
theorem hasFDerivAt_quadraticFreeEnergy_phaseGrad (m : ElasticPhasonModuli) (gradU : Mat3)
    (ν : Vec3) (N : Mat3) : HasFDerivAt (fun M : Mat3 ↦ quadraticFreeEnergy m gradU ν M)
      (mat3InnerCLM (microStressLinear m gradU N)) N := by
  refine hasFDerivAt_of_quad_bound
    (C := 9 * |(1 / 2 : ℝ) * m.k1| + 9 * |m.k2| + 9 * |m.k2Prime|) (by positivity) fun K ↦
      (le_of_eq (congrArg abs ?_)).trans
        (abs_quad_strain_rot_le ((1 / 2 : ℝ) * m.k1) m.k2 m.k2Prime K)
  rw [mat3InnerCLM_apply, microStressLinear_def, quadraticFreeEnergy_def,
    quadraticFreeEnergy_def, infinitesimalStrain_add, infinitesimalRotation_add]
  simp only [trace_eq_mat3Inner_one, mat3Inner_add_l, mat3Inner_add_r, mat3Inner_smul_l,
    mat3Inner_comm (1 : Mat3) K, mat3Inner_isSymm_strain (isSymm_infinitesimalStrain N) K,
    mat3Inner_isSymm_strain (isSymm_infinitesimalStrain gradU) K,
    mat3Inner_skew_rotation (transpose_infinitesimalRotation N) K,
    mat3Inner_comm (infinitesimalStrain K) (infinitesimalStrain N),
    mat3Inner_comm (infinitesimalRotation K) (infinitesimalRotation N),
    mat3Inner_comm (infinitesimalStrain K) (infinitesimalStrain gradU)]; ring
/-- Directional derivative of `quadraticFreeEnergy` in $N$ (`MB_DLP_PMM.tex`, lines 435–441). -/
theorem fderiv_quadraticFreeEnergy_phaseGrad_apply (m : ElasticPhasonModuli) (gradU : Mat3)
    (ν : Vec3) (N K : Mat3) : fderiv ℝ (fun M : Mat3 ↦ quadraticFreeEnergy m gradU ν M) N K =
      mat3Inner (microStressLinear m gradU N) K := by
  rw [(hasFDerivAt_quadraticFreeEnergy_phaseGrad m gradU ν N).fderiv, mat3InnerCLM_apply]
private abbrev e3 (i : Fin 3) : Vec3 := EuclideanSpace.single i 1
private lemma deformationMatrix_entry (w : Vec3 → Vec3) (x : Vec3) (i j : Fin 3) :
    deformationMatrix w x i j = fderiv ℝ w x (e3 j) i := by
  simpa [toEuclideanLin, toLpLin_apply, mulVec_single] using
    congrArg (fun v : Vec3 ↦ v.ofLp i) (deformationMatrix_mulVec w x (e3 j))
private lemma hasFDerivAt_deformationMatrix_entry {w : Vec3 → Vec3} (hw : ContDiff ℝ 2 w)
    (x : Vec3) (i j : Fin 3) : DifferentiableAt ℝ (fun z ↦ deformationMatrix w z i j) x ∧
      ∀ k : Fin 3, fderiv ℝ (fun z ↦ deformationMatrix w z i j) x (e3 k) =
        fderiv ℝ (fderiv ℝ w) x (e3 k) (e3 j) i := by
  let L := (EuclideanSpace.proj i).comp (ContinuousLinearMap.apply ℝ Vec3 (e3 j))
  have hcomp : HasFDerivAt (fun z ↦ L (fderiv ℝ w z)) (L.comp (fderiv ℝ (fderiv ℝ w) x)) x :=
    L.hasFDerivAt.comp x
      ((hw.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero x).hasFDerivAt
  rw [show (fun z ↦ deformationMatrix w z i j) = fun z ↦ L (fderiv ℝ w z) by
    ext z; exact deformationMatrix_entry w z i j]
  exact ⟨hcomp.differentiableAt, fun k ↦ by rw [hcomp.fderiv]; rfl⟩
private lemma laplacian_vec3_apply {w : Vec3 → Vec3} (hw : ContDiff ℝ 2 w) (x : Vec3)
    (i : Fin 3) : Δ w x i = ∑ A : Fin 3, fderiv ℝ (fderiv ℝ w) x (e3 A) (e3 A) i := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  have hfw := (hw.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero x
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hfw,
    show (∑ A : Fin 3, fderiv ℝ (fun y ↦ fderiv ℝ w y (b A)) x (b A)) i =
      ∑ A : Fin 3, (fderiv ℝ (fun y ↦ fderiv ℝ w y (b A)) x (b A)) i by simp]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  rw [show b A = e3 A by simp [b, EuclideanSpace.basisFun_apply]]
  let evA : (Vec3 →L[ℝ] Vec3) →L[ℝ] Vec3 := ContinuousLinearMap.apply ℝ Vec3 (e3 A)
  have hcomp : HasFDerivAt (fun y ↦ evA (fderiv ℝ w y)) (evA.comp (fderiv ℝ (fderiv ℝ w) x)) x :=
    evA.hasFDerivAt.comp x hfw.hasFDerivAt
  change (fderiv ℝ (fun y ↦ evA (fderiv ℝ w y)) x (e3 A)) i = _; rw [hcomp.fderiv]; rfl
private lemma gradDivVec3_eq_sum_sndFDeriv {w : Vec3 → Vec3} (hw : ContDiff ℝ 2 w) (x : Vec3)
    (i : Fin 3) : gradDivVec3 w x i = ∑ B : Fin 3, fderiv ℝ (fderiv ℝ w) x (e3 i) (e3 B) B := by
  rw [gradDivVec3_apply,
    show fderivDivergence w = fun z ↦ ∑ B : Fin 3, deformationMatrix w z B B by
      ext z; rw [fderivDivergence_apply]; refine Finset.sum_congr rfl fun B _ ↦ ?_
      let pB : Vec3 →L[ℝ] ℝ := EuclideanSpace.proj B
      have hpB := pB.hasFDerivAt.comp z (hw.differentiable two_ne_zero z).hasFDerivAt
      change (fderiv ℝ (pB ∘ w) z) (e3 B) = _; rw [hpB.fderiv, deformationMatrix_entry]; rfl,
    fderiv_fun_sum fun B _ ↦ (hasFDerivAt_deformationMatrix_entry hw x B B).1]
  simp only [FunLike.coe_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun B _ ↦ (hasFDerivAt_deformationMatrix_entry hw x B B).2 i
private def linTensor (a b c : ℝ) (G : Mat3) : Mat3 :=
  (a * G.trace) • (1 : Mat3) + b • ((2 : ℝ) • infinitesimalStrain G) +
    c • ((2 : ℝ) • infinitesimalRotation G)
private lemma hasFDerivAt_linTensor {w : Vec3 → Vec3} (hw : ContDiff ℝ 2 w) (a b c : ℝ)
    (x : Vec3) (i A : Fin 3) :
    DifferentiableAt ℝ (fun z ↦ linTensor a b c (deformationMatrix w z) i A) x ∧
      fderiv ℝ (fun z ↦ linTensor a b c (deformationMatrix w z) i A) x (e3 A) =
        (if i = A then a else 0) * (∑ B : Fin 3, fderiv ℝ (fderiv ℝ w) x (e3 A) (e3 B) B) +
        (b + c) * fderiv ℝ (fderiv ℝ w) x (e3 A) (e3 A) i +
        (b - c) * fderiv ℝ (fderiv ℝ w) x (e3 i) (e3 A) A := by
  have hdE (p q : Fin 3) := (hasFDerivAt_deformationMatrix_entry hw x p q).1.hasFDerivAt
  have hd : HasFDerivAt (fun z ↦ (if i = A then a else 0) * (deformationMatrix w z 0 0 +
      deformationMatrix w z 1 1 + deformationMatrix w z 2 2) +
      (b + c) * deformationMatrix w z i A + (b - c) * deformationMatrix w z A i) _ x :=
    (((((hdE 0 0).add (hdE 1 1)).add (hdE 2 2)).const_mul (if i = A then a else 0)).add
      ((hdE i A).const_mul (b + c))).add ((hdE A i).const_mul (b - c))
  rw [show (fun z ↦ linTensor a b c (deformationMatrix w z) i A) = fun z ↦
      (if i = A then a else 0) * (deformationMatrix w z 0 0 + deformationMatrix w z 1 1 +
        deformationMatrix w z 2 2) + (b + c) * deformationMatrix w z i A +
        (b - c) * deformationMatrix w z A i by
      ext z; simp only [linTensor, Matrix.trace, Fin.sum_univ_three, Matrix.diag_apply,
        Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, infinitesimalStrain_apply,
        infinitesimalRotation_apply, smul_eq_mul]
      by_cases hA : i = A <;> simp [hA] <;> ring]
  refine ⟨hd.differentiableAt, ?_⟩
  rw [hd.fderiv]; simp only [add_apply, smul_apply, smul_eq_mul, Fin.sum_univ_three,
    (hasFDerivAt_deformationMatrix_entry hw x _ _).2 A,
    (hw.contDiffAt.isSymmSndFDerivAt (by simp)).eq (e3 A) (e3 i)]
private lemma matrixDivergence_linTensor (a b c : ℝ) {w : Vec3 → Vec3} (hw : ContDiff ℝ 2 w)
    (x : Vec3) : matrixDivergence (fun z ↦ linTensor a b c (deformationMatrix w z)) x =
      (b + c) • Δ w x + (a + b - c) • gradDivVec3 w x := by
  ext i; simp only [matrixDivergence_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    laplacian_vec3_apply hw x i, gradDivVec3_eq_sum_sndFDeriv hw x i,
    (hasFDerivAt_linTensor hw a b c x i _).2, ite_mul, zero_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]; ring
/-- Tensor divergence of $(\mathrm{tr}\,\nabla w) I$ (`MB_DLP_PMM.tex`, lines 451–460). -/
theorem matrixDivergence_trace_smul_one {w : Vec3 → Vec3} (hw : ContDiff ℝ 2 w) (x : Vec3) :
    matrixDivergence (fun z ↦ (deformationMatrix w z).trace • (1 : Mat3)) x =
      gradDivVec3 w x := by simpa [linTensor] using matrixDivergence_linTensor 1 0 0 hw x
/-- Tensor divergence of $2\,\mathrm{sym}\,\nabla w$ (`MB_DLP_PMM.tex`, lines 451–460). -/
theorem matrixDivergence_two_smul_infinitesimalStrain {w : Vec3 → Vec3} (hw : ContDiff ℝ 2 w)
    (x : Vec3) : matrixDivergence (fun z ↦ (2 : ℝ) • infinitesimalStrain (deformationMatrix w z))
      x = Δ w x + gradDivVec3 w x := by
  simpa [linTensor] using matrixDivergence_linTensor 0 1 0 hw x
/-- Tensor divergence of $2\,\mathrm{skw}\,\nabla w$ (`MB_DLP_PMM.tex`, lines 451–460). -/
theorem matrixDivergence_two_smul_infinitesimalRotation {w : Vec3 → Vec3} (hw : ContDiff ℝ 2 w)
    (x : Vec3) : matrixDivergence (fun z ↦ (2 : ℝ) • infinitesimalRotation (deformationMatrix w
      z)) x = Δ w x - gradDivVec3 w x := by
  simpa [linTensor, sub_eq_add_neg] using matrixDivergence_linTensor 0 0 1 hw x
private lemma matrixDivergence_linTensor_add (a₁ b₁ c₁ a₂ b₂ c₂ : ℝ) {u ν : Vec3 → Vec3}
    (hu : ContDiff ℝ 2 u) (hν : ContDiff ℝ 2 ν) (x : Vec3) :
    matrixDivergence (fun z ↦ linTensor a₁ b₁ c₁ (deformationMatrix u z) +
      linTensor a₂ b₂ c₂ (deformationMatrix ν z)) x =
      (b₁ + c₁) • Δ u x + (a₁ + b₁ - c₁) • gradDivVec3 u x +
        ((b₂ + c₂) • Δ ν x + (a₂ + b₂ - c₂) • gradDivVec3 ν x) := by
  rw [← matrixDivergence_linTensor a₁ b₁ c₁ hu x, ← matrixDivergence_linTensor a₂ b₂ c₂ hν x]
  ext i; simp only [matrixDivergence_apply, PiLp.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  change fderiv ℝ (fun z ↦ linTensor a₁ b₁ c₁ (deformationMatrix u z) i A +
    linTensor a₂ b₂ c₂ (deformationMatrix ν z) i A) x (e3 A) = _
  rw [fderiv_fun_add (hasFDerivAt_linTensor hu a₁ b₁ c₁ x i A).1
    (hasFDerivAt_linTensor hν a₂ b₂ c₂ x i A).1, add_apply]
/-- Divergence of `piolaStressLinear` equals `momentumRHS`. -/
theorem matrixDivergence_piolaStressLinear (m : ElasticPhasonModuli) {u ν : Vec3 → Vec3}
    (hu : ContDiff ℝ 2 u) (hν : ContDiff ℝ 2 ν) (x : Vec3) :
    matrixDivergence (fun z ↦ piolaStressLinear m (deformationMatrix u z) (deformationMatrix ν z))
      x = momentumRHS m.mu m.xi m.chi m.alpha u ν x := by
  rw [show (fun z ↦ piolaStressLinear m (deformationMatrix u z) (deformationMatrix ν z)) =
      fun z ↦ linTensor m.lam m.mu 0 (deformationMatrix u z) +
        linTensor m.k3 ((1 / 2 : ℝ) * m.k3Prime) 0 (deformationMatrix ν z) by
      ext z i A; rw [piolaStressLinear_def, trace_infinitesimalStrain]
      simp only [linTensor, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring,
    matrixDivergence_linTensor_add _ _ _ _ _ _ hu hν x, momentumRHS_def, xi_def, chi_def,
    alpha_def]
  ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
/-- Divergence of `microStressLinear` equals `diffusionRHS`. -/
theorem matrixDivergence_microStressLinear (m : ElasticPhasonModuli) {u ν : Vec3 → Vec3}
    (hu : ContDiff ℝ 2 u) (hν : ContDiff ℝ 2 ν) (x : Vec3) :
    matrixDivergence (fun z ↦ microStressLinear m (deformationMatrix u z) (deformationMatrix ν z))
      x = diffusionRHS m.chi m.alpha m.zeta m.gamma u ν x := by
  rw [show (fun z ↦ microStressLinear m (deformationMatrix u z) (deformationMatrix ν z)) =
      fun z ↦ linTensor m.k3 ((1 / 2 : ℝ) * m.k3Prime) 0 (deformationMatrix u z) +
        linTensor m.k1 m.k2 m.k2Prime (deformationMatrix ν z) by
      ext z i A; rw [microStressLinear_def, trace_infinitesimalStrain]
      simp only [linTensor, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring,
    matrixDivergence_linTensor_add _ _ _ _ _ _ hu hν x, diffusionRHS_def, chi_def, alpha_def,
    zeta_def, gamma_def]
  ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
/-- Pointwise balance equivalence with Eqs. `\label{Momentum}` and `\label{Diffusion}`. -/
theorem coupled_pde_reduction (m : ElasticPhasonModuli) (rho ς : ℝ) {u ν : Vec3 → Vec3} (hu :
    ContDiff ℝ 2 u) (hν : ContDiff ℝ 2 ν) (uDDot νDot : Vec3 → Vec3) (x : Vec3) :
    (matrixDivergence (fun z ↦ piolaStressLinear m (deformationMatrix u z) (deformationMatrix ν
    z)) x + (-(rho • uDDot x)) = 0 ∧ matrixDivergence (fun z ↦ microStressLinear m
    (deformationMatrix u z) (deformationMatrix ν z)) x - selfActionLinear m.k0 ς (ν x) (νDot x)
    = 0) ↔ (rho • uDDot x = momentumRHS m.mu m.xi m.chi m.alpha u ν x ∧ ς • νDot x + m.k0 • ν x
    = diffusionRHS m.chi m.alpha m.zeta m.gamma u ν x) := by
  rw [matrixDivergence_piolaStressLinear m hu hν x, matrixDivergence_microStressLinear m hu hν
    x, selfActionLinear_def, add_neg_eq_zero, sub_eq_zero, add_comm (m.k0 • ν x) (ς • νDot x)]
  exact and_congr eq_comm eq_comm

end Papers.arxiv_2410_20570
end
