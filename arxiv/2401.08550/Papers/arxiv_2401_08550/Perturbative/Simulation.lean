module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaqi Leng, Joseph Li, Yuxiang Peng, Xiaodi
   Wu, "Expanding Hardware-Efficiently Manipulable Hilbert Space via Hamiltonian Embedding",
   arXiv:2401.08550 (v2), https://arxiv.org/abs/2401.08550, DOI:
   https://doi.org/10.22331/q-2025-09-11-1857. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_08550.EvolutionBound
public import Papers.arxiv_2401_08550.Perturbative.SchriefferWolff
public import Papers.arxiv_2401_08550.Perturbative.SpectralGap

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Perturbative Simulation Bounds, Interaction Picture, `qDRIFT`, and Trotter Error

Formalizes the improved cross-subspace and simulation error bounds (`lem:cross` and `thm:perturb`,
`appendix.tex:168-226`), the interaction-picture ODE and `qDRIFT` unitary conjugation identity
(`algo:qDRIFT`, `appendix.tex:262-312`), and the first-order Trotter error bound
(`appendix.tex:233-240`).

## Main declarations

- `Papers.«arxiv-2401.08550».cross_subspace_evolution_bound` (`lem:cross`),
  `perturbative_simulation_error_bound`, `perturbative_simulation_compressed_error_bound`
  (`thm:perturb`).
- `Papers.«arxiv-2401.08550».interactionHamiltonian`, `interaction_picture_unitary_recovery`,
  `interaction_picture_unitary_deriv`, `interaction_picture_perturbative_deriv`,
  `qdrift_step_identity`, `firstOrder_trotter_step_error`, `firstOrder_trotter_error`,
  `firstOrder_trotter_perturbative_error`.

## Source correspondence

Corresponds to `arXiv:2401.08550v2`:
- `appendix.tex:168-226` (`\label{thm:perturb}`, `\label{lem:cross}`):
  `cross_subspace_evolution_bound`, `perturbative_simulation_error_bound`.
- `appendix.tex:233-312` (`\label{algo:qDRIFT}`): `interactionHamiltonian`,
  `interaction_picture_unitary_deriv`, `qdrift_step_identity`, `firstOrder_trotter_error`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2401_08550

open scoped Matrix Kronecker Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

/-! ### 1. Improved Simulation Error Analysis (`lem:cross`, `thm:perturb`) -/

/-- Cross-subspace leakage bound (`lem:cross`, `appendix.tex:198-226`): for Hermitian `H`,
spectral gap `Δ > 0`, and `κ = ‖(1 - P) * H * P‖ / Δ < 1 / 2`,
`‖(1 - P) * exp (-i τ H) * P‖ ≤ 4 * √2 * κ` for every real time `τ`. -/
theorem cross_subspace_evolution_bound {q : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : Matrix (QubitBasis q) ι ℂ} (hV : IsIsometry V) {H : QubitOp q} (hH : H.IsHermitian)
    {lamMaxA Δ : ℝ} (hΔ : 0 < Δ)
    (hS_le : ∀ x ∈ LinearMap.range (Matrix.toEuclideanLin (𝕜 := ℂ) V),
      RCLike.re ⟪Matrix.toEuclideanCLM (𝕜 := ℂ) H x, x⟫_ℂ ≤ lamMaxA * ‖x‖ ^ 2)
    (hSperp_ge : ∀ y ∈ (LinearMap.range (Matrix.toEuclideanLin (𝕜 := ℂ) V))ᗮ,
      (lamMaxA + Δ) * ‖y‖ ^ 2 ≤ RCLike.re ⟪Matrix.toEuclideanCLM (𝕜 := ℂ) H y, y⟫_ℂ)
    (hκ : ‖(1 - V * Vᴴ) * H * (V * Vᴴ)‖ / Δ < 1 / 2) (τ : ℝ) :
    let P := V * Vᴴ
    let R := (1 - P) * H * P
    let κ := ‖R‖ / Δ
    ‖(1 - P) * NormedSpace.exp ((-Complex.I * (τ : ℂ)) • H) * P‖ ≤ 4 * Real.sqrt 2 * κ := by
  intro P R κ
  obtain ⟨U, hU, hbd, hη⟩ := schriefferWolff_rotation hV hH hΔ hS_le hSperp_ge hκ
  set E_H := NormedSpace.exp ((-Complex.I * (τ : ℂ)) • H)
  have hcomm_exp : Commute P (Uᴴ * E_H * U) := by
    rw [unitary_conjTranspose_mul_exp_mul hU]
    simp only [Matrix.mul_smul, Matrix.smul_mul]
    exact commute_exp_of_commute (hbd.commute_proj.smul_right (-Complex.I * (τ : ℂ)))
  have hzero : (1 - P) * (Uᴴ * E_H * U) * P = 0 := by
    have hP2 : P * P = P := isometry_proj_mul_self hV
    have h1P : (1 - P) * P = 0 := by simp [Matrix.sub_mul, hP2]
    calc (1 - P) * (Uᴴ * E_H * U) * P
        = (1 - P) * ((Uᴴ * E_H * U) * P) := Matrix.mul_assoc _ _ _
      _ = (1 - P) * (P * (Uᴴ * E_H * U)) := by rw [← hcomm_exp.eq]
      _ = ((1 - P) * P) * (Uᴴ * E_H * U) := (Matrix.mul_assoc _ _ _).symm
      _ = 0 := by rw [h1P, Matrix.zero_mul]
  have heq : (1 - P) * E_H * P = (1 - P) * (E_H - Uᴴ * E_H * U) * P := by
    calc (1 - P) * E_H * P
        = (1 - P) * E_H * P - (1 - P) * (Uᴴ * E_H * U) * P := by rw [hzero, sub_zero]
      _ = (1 - P) * (E_H - Uᴴ * E_H * U) * P := by rw [← Matrix.sub_mul, ← Matrix.mul_sub]
  have hU1 : U * Uᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU
  have hdiff : ‖E_H - Uᴴ * E_H * U‖ ≤ 4 * Real.sqrt 2 * κ := by
    rw [← l2_opNorm_unitary_mul hU (E_H - Uᴴ * E_H * U)]
    have hmul : U * (E_H - Uᴴ * E_H * U) = E_H * (1 - U) - (1 - U) * E_H := by
      calc U * (E_H - Uᴴ * E_H * U) = U * E_H - (U * Uᴴ) * E_H * U := by noncomm_ring
        _ = U * E_H - E_H * U := by rw [hU1, Matrix.one_mul]
        _ = E_H * (1 - U) - (1 - U) * E_H := by noncomm_ring
    have hE_norm : ‖E_H‖ ≤ 1 := l2_opNorm_exp_neg_I_smul_le_one hH τ
    calc ‖U * (E_H - Uᴴ * E_H * U)‖ = ‖E_H * (1 - U) - (1 - U) * E_H‖ := by rw [hmul]
      _ ≤ ‖E_H * (1 - U)‖ + ‖(1 - U) * E_H‖ := norm_sub_le _ _
      _ ≤ ‖E_H‖ * ‖(1 : QubitOp q) - U‖ + ‖(1 : QubitOp q) - U‖ * ‖E_H‖ :=
          add_le_add (Matrix.l2_opNorm_mul _ _) (Matrix.l2_opNorm_mul _ _)
      _ ≤ 1 * (2 * Real.sqrt 2 * κ) + (2 * Real.sqrt 2 * κ) * 1 := by gcongr
      _ = 4 * Real.sqrt 2 * κ := by ring
  rw [heq]
  calc ‖(1 - P) * (E_H - Uᴴ * E_H * U) * P‖
      ≤ ‖(1 - P) * (E_H - Uᴴ * E_H * U)‖ * ‖P‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (‖1 - P‖ * ‖E_H - Uᴴ * E_H * U‖) * ‖P‖ :=
        mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg P)
    _ ≤ (1 * (4 * Real.sqrt 2 * κ)) * 1 := by
        gcongr
        · exact l2_opNorm_one_sub_isometry_proj_le_one hV
        · exact l2_opNorm_isometry_proj_le_one hV
    _ = 4 * Real.sqrt 2 * κ := by ring

private lemma duhamel_subspace_evolution_eq_integral {B : Type*} [NormedRing B]
    [NormedAlgebra ℝ B] [CompleteSpace B] (P X₀ X Δ : B) (hP : P * P = P)
    (hΔ : P * X - X₀ * P = Δ) (t : ℝ) :
    P * NormedSpace.exp (t • X) * P - NormedSpace.exp (t • X₀) * P =
      ∫ s in (0 : ℝ)..t,
        NormedSpace.exp ((t - s) • X₀) * Δ * NormedSpace.exp (s • X) * P := by
  let F : ℝ → B := fun s ↦
    NormedSpace.exp ((t - s) • X₀) * P * NormedSpace.exp (s • X) * P
  let G : ℝ → B := fun s ↦
    NormedSpace.exp ((t - s) • X₀) * Δ * NormedSpace.exp (s • X) * P
  have hF : ∀ s : ℝ, HasDerivAt F (G s) s := fun s ↦ by
    have hd1 : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp ((t - u) • X₀))
        (-(NormedSpace.exp ((t - s) • X₀) * X₀)) s :=
      (hasDerivAt_exp_smul_const X₀ (t - s)).comp_const_sub t s
    have hd2 : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp ((t - u) • X₀) * P)
        ((-(NormedSpace.exp ((t - s) • X₀) * X₀)) * P) s :=
      hd1.mul_const P
    have hd3 : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • X))
        (X * NormedSpace.exp (s • X)) s :=
      hasDerivAt_exp_smul_const' X s
    have hd4 : HasDerivAt
        (fun u : ℝ ↦ (NormedSpace.exp ((t - u) • X₀) * P) * NormedSpace.exp (u • X))
        (((-(NormedSpace.exp ((t - s) • X₀) * X₀)) * P) * NormedSpace.exp (s • X) +
          (NormedSpace.exp ((t - s) • X₀) * P) * (X * NormedSpace.exp (s • X))) s :=
      hd2.mul hd3
    have hd5 := hd4.mul_const P
    have heq : (((-(NormedSpace.exp ((t - s) • X₀) * X₀)) * P) * NormedSpace.exp (s • X) +
          (NormedSpace.exp ((t - s) • X₀) * P) * (X * NormedSpace.exp (s • X))) * P = G s := by
      dsimp [G]
      rw [← hΔ]
      noncomm_ring
    have hd5' : HasDerivAt F _ s := hd5
    rwa [heq] at hd5'
  have hG_cont : Continuous G := by
    have hL : Continuous (fun s : ℝ ↦ NormedSpace.exp ((t - s) • X₀)) :=
      continuous_iff_continuousAt.mpr fun s ↦
        ((hasDerivAt_exp_smul_const X₀ (t - s)).comp_const_sub t s).continuousAt
    have hR : Continuous (fun s : ℝ ↦ NormedSpace.exp (s • X)) :=
      continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_exp_smul_const' X s).continuousAt
    exact (((hL.mul continuous_const).mul hR).mul continuous_const)
  have hint : IntervalIntegrable G MeasureTheory.volume 0 t := hG_cont.intervalIntegrable 0 t
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hF s) hint
  have hFt : F t = P * NormedSpace.exp (t • X) * P := by
    simp [F, sub_self, zero_smul, NormedSpace.exp_zero, one_mul]
  have hF0 : F 0 = NormedSpace.exp (t • X₀) * P := by
    simp [F, sub_zero, zero_smul, NormedSpace.exp_zero, mul_assoc, hP]
  rw [hftc, hFt, hF0]

private def toEuclideanCLE (q : ℕ) :
    (EuclideanSpace ℂ (QubitBasis q) →L[ℂ] EuclideanSpace ℂ (QubitBasis q)) ≃L[ℂ] QubitOp q :=
  let clm := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := QubitBasis q)
  LinearEquiv.toContinuousLinearEquiv
    { toFun := clm.symm, invFun := clm, left_inv := clm.apply_symm_apply,
      right_inv := clm.symm_apply_apply, map_add' := map_add clm.symm,
      map_smul' := map_smul clm.symm }

private lemma toEuclideanCLM_exp {q : ℕ} (M : QubitOp q) :
    Matrix.toEuclideanCLM (𝕜 := ℂ) (NormedSpace.exp M) =
      NormedSpace.exp (Matrix.toEuclideanCLM (𝕜 := ℂ) M) := by
  let E := EuclideanSpace ℂ (QubitBasis q)
  let clm := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := QubitBasis q)
  let f : (E →L[ℂ] E) →+ QubitOp q := ⟨⟨clm.symm, map_zero clm.symm⟩, map_add clm.symm⟩
  have hsum : HasSum (fun n : ℕ ↦ (n.factorial⁻¹ : ℂ) • M ^ n)
      (clm.symm (NormedSpace.exp (clm M))) := by
    have hs := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (clm M)).map f
      (toEuclideanCLE q).continuous
    refine hs.congr_fun fun n ↦ ?_
    change (n.factorial⁻¹ : ℂ) • M ^ n = clm.symm ((n.factorial⁻¹ : ℂ) • (clm M) ^ n)
    rw [map_smul, map_pow, clm.symm_apply_apply]
  have heq : NormedSpace.exp M = clm.symm (NormedSpace.exp (clm M)) := by
    rw [NormedSpace.exp_eq_tsum ℂ]; exact hsum.tsum_eq
  calc clm (NormedSpace.exp M) = clm (clm.symm (NormedSpace.exp (clm M))) := congrArg clm heq
    _ = NormedSpace.exp (clm M) := clm.apply_symm_apply _

/-- Improved perturbative simulation error bound (`thm:perturb`, `appendix.tex:168-195`):
for Hermitian `H`, `Vᴴ * H * V = A`, spectral gap `Δ > 0`, `κ = ‖(1 - P) * H * P‖ / Δ < 1 / 2`,
and `0 ≤ t`, `‖P * exp (-i t H) * P - V * exp (-i t A) * Vᴴ‖ ≤ 4 * √2 * κ * ‖R‖ * t`. -/
theorem perturbative_simulation_error_bound {q : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : Matrix (QubitBasis q) ι ℂ} (hV : IsIsometry V) {H : QubitOp q} (hH : H.IsHermitian)
    {A : TargetOp ι} (hVA : Vᴴ * H * V = A) {lamMaxA Δ : ℝ} (hΔ : 0 < Δ)
    (hS_le : ∀ x ∈ LinearMap.range (Matrix.toEuclideanLin (𝕜 := ℂ) V),
      RCLike.re ⟪Matrix.toEuclideanCLM (𝕜 := ℂ) H x, x⟫_ℂ ≤ lamMaxA * ‖x‖ ^ 2)
    (hSperp_ge : ∀ y ∈ (LinearMap.range (Matrix.toEuclideanLin (𝕜 := ℂ) V))ᗮ,
      (lamMaxA + Δ) * ‖y‖ ^ 2 ≤ RCLike.re ⟪Matrix.toEuclideanCLM (𝕜 := ℂ) H y, y⟫_ℂ)
    (hκ : ‖(1 - V * Vᴴ) * H * (V * Vᴴ)‖ / Δ < 1 / 2) {t : ℝ} (ht : 0 ≤ t) :
    let P := V * Vᴴ
    let R := (1 - P) * H * P
    let κ := ‖R‖ / Δ
    ‖P * NormedSpace.exp ((-Complex.I * (t : ℂ)) • H) * P -
        V * NormedSpace.exp ((-Complex.I * (t : ℂ)) • A) * Vᴴ‖ ≤
      4 * Real.sqrt 2 * κ * ‖R‖ * t := by
  intro P R κ
  have hP : P * P = P := isometry_proj_mul_self hV
  have hPh : P.IsHermitian := isHermitian_isometry_proj V
  set H₀ : QubitOp q := P * H * P
  have hH₀_herm : H₀.IsHermitian := by
    calc H₀ᴴ = (P * H * P)ᴴ := rfl
      _ = Pᴴ * (P * H)ᴴ := Matrix.conjTranspose_mul (P * H) P
      _ = Pᴴ * (Hᴴ * Pᴴ) := congrArg (Pᴴ * ·) (Matrix.conjTranspose_mul P H)
      _ = P * (H * P) := by rw [hPh.eq, hH.eq]
      _ = H₀ := (Matrix.mul_assoc _ _ _).symm
  have hbd_H₀ : IsBlockDiag P H₀ := by
    rw [isBlockDiag_def]
    have hP1 : P * (1 - P) = 0 := by simp [Matrix.mul_sub, hP]
    have h1P : (1 - P) * P = 0 := by simp [Matrix.sub_mul, hP]
    exact ⟨by simp only [H₀, Matrix.mul_assoc, hP1, Matrix.mul_zero],
      by simp only [H₀, ← Matrix.mul_assoc, h1P, Matrix.zero_mul]⟩
  have hVH₀V : Vᴴ * H₀ * V = A := by
    calc Vᴴ * (P * H * P) * V = (Vᴴ * V) * (Vᴴ * H * V) * (Vᴴ * V) := by
          dsimp [P]; simp only [Matrix.mul_assoc]
      _ = A := by rw [hV.eq, Matrix.one_mul, Matrix.mul_one, hVA]
  have hcomm_exp : Commute P (NormedSpace.exp ((-Complex.I * (t : ℂ)) • H₀)) :=
    commute_exp_of_commute (hbd_H₀.commute_proj.smul_right (-Complex.I * (t : ℂ)))
  have hblockExp : NormedSpace.exp ((-Complex.I * (t : ℂ)) • H₀) * P =
      V * NormedSpace.exp ((-Complex.I * (t : ℂ)) • A) * Vᴴ := by
    have hVsmul : Vᴴ * ((-Complex.I * (t : ℂ)) • H₀) * V = (-Complex.I * (t : ℂ)) • A := by
      simp only [Matrix.mul_smul, Matrix.smul_mul, hVH₀V]
    have hbd' : IsBlockDiag P ((-Complex.I * (t : ℂ)) • H₀) := by
      rw [isBlockDiag_def] at hbd_H₀ ⊢
      exact ⟨by simp only [Matrix.mul_smul, Matrix.smul_mul, hbd_H₀.1, smul_zero],
        by simp only [Matrix.mul_smul, Matrix.smul_mul, hbd_H₀.2, smul_zero]⟩
    calc NormedSpace.exp ((-Complex.I * (t : ℂ)) • H₀) * P
        = NormedSpace.exp ((-Complex.I * (t : ℂ)) • H₀) * (P * P) := by rw [hP]
      _ = (NormedSpace.exp ((-Complex.I * (t : ℂ)) • H₀) * P) * P := (Matrix.mul_assoc _ _ _).symm
      _ = P * NormedSpace.exp ((-Complex.I * (t : ℂ)) • H₀) * P := by rw [hcomm_exp.eq]
      _ = V * NormedSpace.exp ((-Complex.I * (t : ℂ)) • A) * Vᴴ := by
          rw [← hVsmul]; exact proj_mul_exp_mul_proj hV hbd'
  let E := EuclideanSpace ℂ (QubitBasis q)
  let clm := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := QubitBasis q)
  have hclm_mul : ∀ M N : QubitOp q, clm (M * N) = clm M * clm N := map_mul clm
  have hclm_sub : ∀ M N : QubitOp q, clm (M - N) = clm M - clm N := map_sub clm
  have hclm_smul : ∀ (c : ℂ) (M : QubitOp q), clm (c • M) = c • clm M := map_smul clm
  set P_c := clm P
  set X₀_c := clm ((-Complex.I : ℂ) • H₀)
  set X_c := clm ((-Complex.I : ℂ) • H)
  set Δop_c := clm ((-Complex.I : ℂ) • (P * H * (1 - P)))
  have hP_c : P_c * P_c = P_c := by rw [← hclm_mul, hP]
  have hΔop_c : P_c * X_c - X₀_c * P_c = Δop_c := by
    have heq : P * H - H₀ * P = P * H * (1 - P) := by
      dsimp [H₀]; rw [Matrix.mul_assoc (P * H) P P, hP, Matrix.mul_sub, Matrix.mul_one]
    have hΔop : P * ((-Complex.I : ℂ) • H) - ((-Complex.I : ℂ) • H₀) * P =
        (-Complex.I : ℂ) • (P * H * (1 - P)) := by
      rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, heq]
    rw [← hclm_mul, ← hclm_mul, ← hclm_sub, hΔop]
  have hr_c : ∀ (r : ℝ) (M : QubitOp q),
      NormedSpace.exp (r • clm ((-Complex.I : ℂ) • M)) =
        clm (NormedSpace.exp ((-Complex.I * (r : ℂ)) • M)) := fun r M ↦ by
    have hcoe : r • clm ((-Complex.I : ℂ) • M) = (r : ℂ) • clm ((-Complex.I : ℂ) • M) := by
      ext v; simp only [smul_apply, Complex.coe_smul]
    rw [hcoe, hclm_smul, smul_smul, mul_comm, toEuclideanCLM_exp, hclm_smul]
  have hint_eq := duhamel_subspace_evolution_eq_integral P_c X₀_c X_c Δop_c hP_c hΔop_c t
  rw [hr_c t H, hr_c t H₀] at hint_eq
  have hgoal_c : clm (P * NormedSpace.exp ((-Complex.I * (t : ℂ)) • H) * P -
      V * NormedSpace.exp ((-Complex.I * (t : ℂ)) • A) * Vᴴ) =
      ∫ s in (0 : ℝ)..t, NormedSpace.exp ((t - s) • X₀_c) * Δop_c *
        NormedSpace.exp (s • X_c) * P_c := by
    rw [← hblockExp, hclm_sub, hclm_mul, hclm_mul, hclm_mul]
    exact hint_eq
  rw [← Matrix.l2_opNorm_toEuclideanCLM, hgoal_c]
  have hRh : Rᴴ = P * H * (1 - P) := by
    have h1P : (1 - P)ᴴ = 1 - P := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hPh.eq]
    simp [R, Matrix.conjTranspose_mul, h1P, hH.eq, hPh.eq, Matrix.mul_assoc]
  have h1P_idem : (1 - P) * (1 - P) = 1 - P := by simp [Matrix.sub_mul, Matrix.mul_sub, hP]
  have hbound : ∀ s ∈ Set.uIoc (0 : ℝ) t,
      ‖NormedSpace.exp ((t - s) • X₀_c) * Δop_c * NormedSpace.exp (s • X_c) * P_c‖ ≤
        4 * Real.sqrt 2 * κ * ‖R‖ := fun s _ ↦ by
    have hΔ_rew : (-Complex.I : ℂ) • (P * H * (1 - P)) = ((-Complex.I : ℂ) • Rᴴ) * (1 - P) := by
      rw [hRh, Matrix.smul_mul]
      congr 1
      rw [Matrix.mul_assoc (P * H), h1P_idem]
    have hnorm_R : ‖clm ((-Complex.I : ℂ) • Rᴴ)‖ = ‖R‖ := by
      rw [Matrix.l2_opNorm_toEuclideanCLM, norm_smul, norm_neg, Complex.norm_I, one_mul,
        Matrix.l2_opNorm_conjTranspose]
    have hnorm_L : ‖NormedSpace.exp ((t - s) • X₀_c)‖ ≤ 1 := by
      dsimp [X₀_c]
      rw [hr_c (t - s) H₀, Matrix.l2_opNorm_toEuclideanCLM]
      exact l2_opNorm_exp_neg_I_smul_le_one hH₀_herm (t - s)
    have hnorm_cross : ‖clm (1 - P) * NormedSpace.exp (s • X_c) * P_c‖ ≤ 4 * Real.sqrt 2 * κ := by
      dsimp [X_c, P_c]
      rw [hr_c s H, ← hclm_mul, ← hclm_mul, Matrix.l2_opNorm_toEuclideanCLM]
      exact cross_subspace_evolution_bound hV hH hΔ hS_le hSperp_ge hκ s
    have hrew : NormedSpace.exp ((t - s) • X₀_c) * Δop_c * NormedSpace.exp (s • X_c) * P_c =
        (NormedSpace.exp ((t - s) • X₀_c) * clm ((-Complex.I : ℂ) • Rᴴ)) *
          (clm (1 - P) * NormedSpace.exp (s • X_c) * P_c) := by
      have hΔc : Δop_c = clm ((-Complex.I : ℂ) • Rᴴ) * clm (1 - P) := by
        dsimp [Δop_c]; rw [hΔ_rew, hclm_mul]
      rw [hΔc]; simp only [mul_assoc]
    rw [hrew]
    calc ‖(NormedSpace.exp ((t - s) • X₀_c) * clm ((-Complex.I : ℂ) • Rᴴ)) *
            (clm (1 - P) * NormedSpace.exp (s • X_c) * P_c)‖
        ≤ ‖NormedSpace.exp ((t - s) • X₀_c) * clm ((-Complex.I : ℂ) • Rᴴ)‖ *
            ‖clm (1 - P) * NormedSpace.exp (s • X_c) * P_c‖ := norm_mul_le _ _
      _ ≤ (‖NormedSpace.exp ((t - s) • X₀_c)‖ * ‖clm ((-Complex.I : ℂ) • Rᴴ)‖) *
            ‖clm (1 - P) * NormedSpace.exp (s • X_c) * P_c‖ :=
          mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ ≤ (1 * ‖R‖) * (4 * Real.sqrt 2 * κ) := by
          rw [hnorm_R]
          have hκ_nn : 0 ≤ κ := div_nonneg (norm_nonneg R) hΔ.le
          gcongr
      _ = 4 * Real.sqrt 2 * κ * ‖R‖ := by ring
  calc ‖∫ s in (0 : ℝ)..t,
          NormedSpace.exp ((t - s) • X₀_c) * Δop_c * NormedSpace.exp (s • X_c) * P_c‖
      ≤ (4 * Real.sqrt 2 * κ * ‖R‖) * |t - 0| :=
        intervalIntegral.norm_integral_le_of_norm_le_const hbound
    _ = 4 * Real.sqrt 2 * κ * ‖R‖ * t := by
        rw [sub_zero, abs_of_nonneg ht]

/-- Compressed target-space version of `thm:perturb`:
`‖Vᴴ * exp (-i t H) * V - exp (-i t A)‖ ≤ 4 * √2 * κ * ‖R‖ * t`. -/
theorem perturbative_simulation_compressed_error_bound {q : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] {V : Matrix (QubitBasis q) ι ℂ} (hV : IsIsometry V) {H : QubitOp q}
    (hH : H.IsHermitian) {A : TargetOp ι} (hVA : Vᴴ * H * V = A) {lamMaxA Δ : ℝ} (hΔ : 0 < Δ)
    (hS_le : ∀ x ∈ LinearMap.range (Matrix.toEuclideanLin (𝕜 := ℂ) V),
      RCLike.re ⟪Matrix.toEuclideanCLM (𝕜 := ℂ) H x, x⟫_ℂ ≤ lamMaxA * ‖x‖ ^ 2)
    (hSperp_ge : ∀ y ∈ (LinearMap.range (Matrix.toEuclideanLin (𝕜 := ℂ) V))ᗮ,
      (lamMaxA + Δ) * ‖y‖ ^ 2 ≤ RCLike.re ⟪Matrix.toEuclideanCLM (𝕜 := ℂ) H y, y⟫_ℂ)
    (hκ : ‖(1 - V * Vᴴ) * H * (V * Vᴴ)‖ / Δ < 1 / 2) {t : ℝ} (ht : 0 ≤ t) :
    let P := V * Vᴴ
    let R := (1 - P) * H * P
    let κ := ‖R‖ / Δ
    ‖Vᴴ * NormedSpace.exp ((-Complex.I * (t : ℂ)) • H) * V -
        NormedSpace.exp ((-Complex.I * (t : ℂ)) • A)‖ ≤ 4 * Real.sqrt 2 * κ * ‖R‖ * t := by
  have heq : V * (Vᴴ * NormedSpace.exp ((-Complex.I * (t : ℂ)) • H) * V -
      NormedSpace.exp ((-Complex.I * (t : ℂ)) • A)) * Vᴴ =
      (V * Vᴴ) * NormedSpace.exp ((-Complex.I * (t : ℂ)) • H) * (V * Vᴴ) -
        V * NormedSpace.exp ((-Complex.I * (t : ℂ)) • A) * Vᴴ := by
    simp [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  rw [← l2_opNorm_isometry_conj hV, heq]
  exact perturbative_simulation_error_bound hV hH hVA hΔ hS_le hSperp_ge hκ ht

/-! ### 2. Interaction Picture, `qDRIFT`, and First-Order Trotter Error (`appendix.tex:233-312`) -/

/-- Interaction-picture Hamiltonian `H_I(t) = exp (i t A) * B * exp (-i t A)`
(`appendix.tex:265, 279`). -/
def interactionHamiltonian {q : ℕ} (A B : QubitOp q) (t : ℝ) : QubitOp q :=
  NormedSpace.exp ((Complex.I * (t : ℂ)) • A) * B *
    NormedSpace.exp ((-Complex.I * (t : ℂ)) • A)

theorem interactionHamiltonian_def {q : ℕ} (A B : QubitOp q) (t : ℝ) :
    interactionHamiltonian A B t =
      NormedSpace.exp ((Complex.I * (t : ℂ)) • A) * B *
        NormedSpace.exp ((-Complex.I * (t : ℂ)) • A) := by
  unfold interactionHamiltonian; rfl

theorem isHermitian_interactionHamiltonian {q : ℕ} {A B : QubitOp q} (hA : A.IsHermitian)
    (hB : B.IsHermitian) (t : ℝ) : (interactionHamiltonian A B t).IsHermitian := by
  rw [interactionHamiltonian_def, Matrix.IsHermitian, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, ← Matrix.exp_conjTranspose, ← Matrix.exp_conjTranspose,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_smul, star_mul', star_mul',
    Complex.star_def, Complex.conj_ofReal, map_neg, Complex.conj_I, neg_neg, hA.eq, hB.eq,
    Matrix.mul_assoc]

theorem l2_opNorm_interactionHamiltonian {q : ℕ} {A : QubitOp q} (hA : A.IsHermitian)
    (B : QubitOp q) (t : ℝ) : ‖interactionHamiltonian A B t‖ = ‖B‖ := by
  have hU := exp_neg_I_smul_mem_unitaryGroup hA t
  have hU_conj : (NormedSpace.exp ((-Complex.I * (t : ℂ)) • A))ᴴ =
      NormedSpace.exp ((Complex.I * (t : ℂ)) • A) := by
    rw [← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, star_mul', Complex.star_def,
      Complex.conj_ofReal, map_neg, Complex.conj_I, neg_neg, hA.eq]
  rw [interactionHamiltonian_def, ← hU_conj, l2_opNorm_unitary_conj hU]

/-- Schrödinger state recovery from the interaction picture (`appendix.tex:273`):
`exp (-i t A) * (exp (i t A) * exp (-i t (A + B))) = exp (-i t (A + B))`. -/
theorem interaction_picture_unitary_recovery {q : ℕ} (A B : QubitOp q) (t : ℝ) :
    NormedSpace.exp ((-Complex.I * (t : ℂ)) • A) *
      (NormedSpace.exp ((Complex.I * (t : ℂ)) • A) *
        NormedSpace.exp ((-Complex.I * (t : ℂ)) • (A + B))) =
      NormedSpace.exp ((-Complex.I * (t : ℂ)) • (A + B)) := by
  have hneg : (-Complex.I * (t : ℂ)) • A = -((Complex.I * (t : ℂ)) • A) := by
    simp [neg_smul]
  rw [← Matrix.mul_assoc, hneg, Matrix.exp_neg_mul_exp, Matrix.one_mul]

/-- Interaction-picture Schrödinger ODE (`appendix.tex:269`):
`d/dt (exp (i t A) * exp (-i t (A + B))) = -i * H_I(t) * (exp (i t A) * exp (-i t (A + B)))`. -/
theorem interaction_picture_unitary_deriv {q : ℕ} (A B : QubitOp q) (t : ℝ) :
    HasDerivAt
      (fun u : ℝ ↦
        NormedSpace.exp ((Complex.I * (u : ℂ)) • A) *
          NormedSpace.exp ((-Complex.I * (u : ℂ)) • (A + B)))
      ((-Complex.I • interactionHamiltonian A B t) *
        (NormedSpace.exp ((Complex.I * (t : ℂ)) • A) *
          NormedSpace.exp ((-Complex.I * (t : ℂ)) • (A + B))))
      t := by
  let E := EuclideanSpace ℂ (QubitBasis q)
  let clm := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := QubitBasis q)
  let e := toEuclideanCLE q
  have hclm_mul : ∀ M N : QubitOp q, clm (M * N) = clm M * clm N := map_mul clm
  have hclm_add : ∀ M N : QubitOp q, clm (M + N) = clm M + clm N := map_add clm
  have hclm_smul : ∀ (c : ℂ) (M : QubitOp q), clm (c • M) = c • clm M := map_smul clm
  have hclm_one : clm 1 = 1 := map_one clm
  have hc_clm : HasDerivAt
      (fun z : ℂ ↦
        NormedSpace.exp (z • (Complex.I • clm A)) *
          NormedSpace.exp (z • (-Complex.I • (clm A + clm B))))
      ((-Complex.I • clm (interactionHamiltonian A B t)) *
        (NormedSpace.exp ((t : ℂ) • (Complex.I • clm A)) *
          NormedSpace.exp ((t : ℂ) • (-Complex.I • (clm A + clm B)))))
      (t : ℂ) := by
    have hd1 := hasDerivAt_exp_smul_const (Complex.I • clm A) (t : ℂ)
    have hd2 := hasDerivAt_exp_smul_const' (-Complex.I • (clm A + clm B)) (t : ℂ)
    have hmul := hd1.mul hd2
    have hid : NormedSpace.exp ((-Complex.I * (t : ℂ)) • clm A) *
        NormedSpace.exp ((Complex.I * (t : ℂ)) • clm A) = 1 := by
      rw [← hclm_smul, ← hclm_smul, ← toEuclideanCLM_exp, ← toEuclideanCLM_exp, ← hclm_mul,
        show (-Complex.I * (t : ℂ)) • A = -((Complex.I * (t : ℂ)) • A) by simp [neg_smul],
        Matrix.exp_neg_mul_exp, hclm_one]
    have hrew : (NormedSpace.exp ((t : ℂ) • (Complex.I • clm A)) * (Complex.I • clm A)) *
          NormedSpace.exp ((t : ℂ) • (-Complex.I • (clm A + clm B))) +
        NormedSpace.exp ((t : ℂ) • (Complex.I • clm A)) *
          ((-Complex.I • (clm A + clm B)) *
            NormedSpace.exp ((t : ℂ) • (-Complex.I • (clm A + clm B)))) =
        (-Complex.I • clm (interactionHamiltonian A B t)) *
          (NormedSpace.exp ((t : ℂ) • (Complex.I • clm A)) *
            NormedSpace.exp ((t : ℂ) • (-Complex.I • (clm A + clm B)))) := by
      have hs1 : (t : ℂ) • (Complex.I • clm A) = (Complex.I * (t : ℂ)) • clm A := by
        rw [smul_smul, mul_comm]
      have hs2 : (t : ℂ) • (-Complex.I • (clm A + clm B)) =
          (-Complex.I * (t : ℂ)) • (clm A + clm B) := by
        rw [smul_smul, mul_comm]
      rw [hs1, hs2, interactionHamiltonian_def, hclm_mul, hclm_mul, toEuclideanCLM_exp,
        toEuclideanCLM_exp, hclm_smul, hclm_smul]
      have hcancel : Complex.I • clm A + -Complex.I • (clm A + clm B) = -Complex.I • clm B := by
        rw [neg_smul, neg_smul, smul_add]; abel
      calc (NormedSpace.exp ((Complex.I * (t : ℂ)) • clm A) * (Complex.I • clm A)) *
              NormedSpace.exp ((-Complex.I * (t : ℂ)) • (clm A + clm B)) +
            NormedSpace.exp ((Complex.I * (t : ℂ)) • clm A) *
              ((-Complex.I • (clm A + clm B)) *
                NormedSpace.exp ((-Complex.I * (t : ℂ)) • (clm A + clm B)))
          = NormedSpace.exp ((Complex.I * (t : ℂ)) • clm A) * (-Complex.I • clm B) *
              NormedSpace.exp ((-Complex.I * (t : ℂ)) • (clm A + clm B)) := by
            rw [mul_assoc, ← mul_add, ← add_mul, hcancel, ← mul_assoc]
        _ = (-Complex.I • (NormedSpace.exp ((Complex.I * (t : ℂ)) • clm A) * clm B *
                NormedSpace.exp ((-Complex.I * (t : ℂ)) • clm A))) *
              (NormedSpace.exp ((Complex.I * (t : ℂ)) • clm A) *
                NormedSpace.exp ((-Complex.I * (t : ℂ)) • (clm A + clm B))) := by
            rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, Algebra.smul_mul_assoc]
            congr 1
            simp only [mul_assoc]
            congr 2
            rw [← mul_assoc, hid, one_mul]
    have hmul' : HasDerivAt (fun z : ℂ ↦ NormedSpace.exp (z • (Complex.I • clm A)) *
        NormedSpace.exp (z • (-Complex.I • (clm A + clm B)))) _ (t : ℂ) := hmul
    rwa [hrew] at hmul'
  have hc := e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt (t : ℂ) hc_clm
  have hfun : (e.toContinuousLinearMap ∘ fun z : ℂ ↦
      NormedSpace.exp (z • (Complex.I • clm A)) *
        NormedSpace.exp (z • (-Complex.I • (clm A + clm B)))) =
      fun z : ℂ ↦ NormedSpace.exp (z • (Complex.I • A)) *
        NormedSpace.exp (z • (-Complex.I • (A + B))) := by
    funext z
    change clm.symm (NormedSpace.exp (z • (Complex.I • clm A)) *
        NormedSpace.exp (z • (-Complex.I • (clm A + clm B)))) =
      NormedSpace.exp (z • (Complex.I • A)) * NormedSpace.exp (z • (-Complex.I • (A + B)))
    rw [← hclm_add, ← hclm_smul, ← hclm_smul, ← hclm_smul, ← hclm_smul,
      ← toEuclideanCLM_exp, ← toEuclideanCLM_exp, ← hclm_mul, clm.symm_apply_apply]
  have hderiv : e.toContinuousLinearMap ((-Complex.I • clm (interactionHamiltonian A B t)) *
      (NormedSpace.exp ((t : ℂ) • (Complex.I • clm A)) *
        NormedSpace.exp ((t : ℂ) • (-Complex.I • (clm A + clm B))))) =
      (-Complex.I • interactionHamiltonian A B t) *
        (NormedSpace.exp ((Complex.I * (t : ℂ)) • A) *
          NormedSpace.exp ((-Complex.I * (t : ℂ)) • (A + B))) := by
    change clm.symm _ = _
    rw [← hclm_add, ← hclm_smul, ← hclm_smul, ← hclm_smul, ← hclm_smul, ← hclm_smul,
      ← toEuclideanCLM_exp, ← toEuclideanCLM_exp, ← hclm_mul, ← hclm_mul, clm.symm_apply_apply,
      smul_smul, mul_comm (t : ℂ) Complex.I, smul_smul, mul_comm (t : ℂ) (-Complex.I)]
  rw [hfun, hderiv] at hc
  have hr := hc.scomp t (Complex.ofRealCLM.hasDerivAt (x := t))
  rw [Complex.ofRealCLM_apply, Complex.ofReal_one, one_smul] at hr
  have hfun' : ((fun z : ℂ ↦ NormedSpace.exp (z • (Complex.I • A)) *
      NormedSpace.exp (z • (-Complex.I • (A + B)))) ∘ Complex.ofReal) =
      fun u : ℝ ↦ NormedSpace.exp ((Complex.I * (u : ℂ)) • A) *
        NormedSpace.exp ((-Complex.I * (u : ℂ)) • (A + B)) := by
    funext u
    dsimp only [Function.comp_apply]
    rw [smul_smul, mul_comm (u : ℂ) Complex.I, smul_smul, mul_comm (u : ℂ) (-Complex.I)]
  rwa [hfun'] at hr

/-- Interaction-picture ODE specialized to perturbative Hamiltonian `(g : ℂ) • Hpen + Q`
(`appendix.tex:279`). -/
theorem interaction_picture_perturbative_deriv {q : ℕ} (Hpen Q : QubitOp q) (g t : ℝ) :
    HasDerivAt
      (fun u : ℝ ↦
        NormedSpace.exp ((Complex.I * (u : ℂ)) • ((g : ℂ) • Hpen)) *
          NormedSpace.exp ((-Complex.I * (u : ℂ)) • ((g : ℂ) • Hpen + Q)))
      ((-Complex.I • interactionHamiltonian ((g : ℂ) • Hpen) Q t) *
        (NormedSpace.exp ((Complex.I * (t : ℂ)) • ((g : ℂ) • Hpen)) *
          NormedSpace.exp ((-Complex.I * (t : ℂ)) • ((g : ℂ) • Hpen + Q))))
      t :=
  interaction_picture_unitary_deriv ((g : ℂ) • Hpen) Q t

/-- Exact `qDRIFT` interaction-picture step identity (`algo:qDRIFT`, `appendix.tex:297`):
`exp (i ξ g Hpen) * exp (-i Δt Q) * exp (-i ξ g Hpen) = exp (-i Δt H_I(ξ))`. -/
theorem qdrift_step_identity {q : ℕ} (Hpen Q : QubitOp q) (g ξ Δt : ℝ) :
    NormedSpace.exp ((Complex.I * (ξ : ℂ)) • ((g : ℂ) • Hpen)) *
      NormedSpace.exp ((-Complex.I * (Δt : ℂ)) • Q) *
      NormedSpace.exp ((-Complex.I * (ξ : ℂ)) • ((g : ℂ) • Hpen)) =
      NormedSpace.exp ((-Complex.I * (Δt : ℂ)) •
        interactionHamiltonian ((g : ℂ) • Hpen) Q ξ) := by
  set X : QubitOp q := (Complex.I * (ξ : ℂ)) • ((g : ℂ) • Hpen)
  have hneg : (-Complex.I * (ξ : ℂ)) • ((g : ℂ) • Hpen) = -X := by
    simp [X, neg_smul]
  let u : (QubitOp q)ˣ :=
    ⟨NormedSpace.exp X, NormedSpace.exp (-X), Matrix.exp_mul_exp_neg X, Matrix.exp_neg_mul_exp X⟩
  have hconj := (Matrix.exp_units_conj u ((-Complex.I * (Δt : ℂ)) • Q)).symm
  have harg : (u : QubitOp q) * ((-Complex.I * (Δt : ℂ)) • Q) * (u⁻¹ : (QubitOp q)ˣ) =
      (-Complex.I * (Δt : ℂ)) • interactionHamiltonian ((g : ℂ) • Hpen) Q ξ := by
    rw [interactionHamiltonian_def]
    simp [u, X]
  rw [harg] at hconj
  simpa [u, X, hneg] using hconj

private lemma duhamel_commutator_exp_bound {B : Type*} [NormedRing B]
    [NormedAlgebra ℝ B] [CompleteSpace B] (X Y : B)
    (hY : ∀ r : ℝ, ‖NormedSpace.exp (r • Y)‖ ≤ 1) {u : ℝ} (hu : 0 ≤ u) :
    ‖NormedSpace.exp (u • Y) * X - X * NormedSpace.exp (u • Y)‖ ≤ ‖Y * X - X * Y‖ * u := by
  let g : ℝ → B := fun v ↦ NormedSpace.exp (v • Y) * X * NormedSpace.exp ((u - v) • Y)
  let g' : ℝ → B := fun v ↦
    NormedSpace.exp (v • Y) * (Y * X - X * Y) * NormedSpace.exp ((u - v) • Y)
  have hg : ∀ v : ℝ, HasDerivAt g (g' v) v := fun v ↦ by
    have hdL := (hasDerivAt_exp_smul_const Y v).mul_const X
    have hdR := (hasDerivAt_exp_smul_const' Y (u - v)).comp_const_sub u v
    have hmul := hdL.mul hdR
    have heq : (NormedSpace.exp (v • Y) * Y * X) * NormedSpace.exp ((u - v) • Y) +
          (NormedSpace.exp (v • Y) * X) * (-(Y * NormedSpace.exp ((u - v) • Y))) = g' v := by
      dsimp [g']; noncomm_ring
    have hmul' : HasDerivAt g _ v := hmul
    rwa [heq] at hmul'
  have hg_cont : Continuous g' := by
    have hL : Continuous (fun v : ℝ ↦ NormedSpace.exp (v • Y)) :=
      continuous_iff_continuousAt.mpr fun v ↦ (hasDerivAt_exp_smul_const Y v).continuousAt
    have hR : Continuous (fun v : ℝ ↦ NormedSpace.exp ((u - v) • Y)) :=
      continuous_iff_continuousAt.mpr fun v ↦
        ((hasDerivAt_exp_smul_const' Y (u - v)).comp_const_sub u v).continuousAt
    exact (hL.mul continuous_const).mul hR
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ ↦ hg v)
    (hg_cont.intervalIntegrable 0 u)
  have hgu : g u = NormedSpace.exp (u • Y) * X := by
    simp [g, sub_self, zero_smul, NormedSpace.exp_zero, mul_one]
  have hg0 : g 0 = X * NormedSpace.exp (u • Y) := by
    simp [g, sub_zero, zero_smul, NormedSpace.exp_zero, one_mul]
  rw [← hgu, ← hg0, ← hftc]
  have hbound : ∀ v ∈ Set.uIoc (0 : ℝ) u, ‖g' v‖ ≤ ‖Y * X - X * Y‖ := fun v _ ↦ by
    dsimp [g']
    calc ‖NormedSpace.exp (v • Y) * (Y * X - X * Y) * NormedSpace.exp ((u - v) • Y)‖
        ≤ ‖NormedSpace.exp (v • Y) * (Y * X - X * Y)‖ * ‖NormedSpace.exp ((u - v) • Y)‖ :=
          norm_mul_le _ _
      _ ≤ (‖NormedSpace.exp (v • Y)‖ * ‖Y * X - X * Y‖) * ‖NormedSpace.exp ((u - v) • Y)‖ :=
          mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ ≤ (1 * ‖Y * X - X * Y‖) * 1 := by gcongr <;> [exact hY v; exact hY (u - v)]
      _ = ‖Y * X - X * Y‖ := by ring
  calc ‖∫ v in (0 : ℝ)..u, g' v‖
      ≤ ‖Y * X - X * Y‖ * |u - 0| := intervalIntegral.norm_integral_le_of_norm_le_const hbound
    _ = ‖Y * X - X * Y‖ * u := by rw [sub_zero, abs_of_nonneg hu]

private lemma duhamel_trotter_step_bound {B : Type*} [NormedRing B]
    [NormedAlgebra ℝ B] [CompleteSpace B] (X Y : B)
    (hXY : ∀ r : ℝ, ‖NormedSpace.exp (r • (X + Y))‖ ≤ 1)
    (hX : ∀ r : ℝ, ‖NormedSpace.exp (r • X)‖ ≤ 1)
    (hY : ∀ r : ℝ, ‖NormedSpace.exp (r • Y)‖ ≤ 1) {s : ℝ} (hs : 0 ≤ s) :
    ‖NormedSpace.exp (s • (X + Y)) - NormedSpace.exp (s • Y) * NormedSpace.exp (s • X)‖ ≤
      ‖Y * X - X * Y‖ * s ^ 2 / 2 := by
  let f : ℝ → B := fun u ↦
    NormedSpace.exp ((s - u) • (X + Y)) * (NormedSpace.exp (u • Y) * NormedSpace.exp (u • X))
  let f' : ℝ → B := fun u ↦
    NormedSpace.exp ((s - u) • (X + Y)) *
      (NormedSpace.exp (u • Y) * X - X * NormedSpace.exp (u • Y)) *
      NormedSpace.exp (u • X)
  have hf : ∀ u : ℝ, HasDerivAt f (f' u) u := fun u ↦ by
    have hdL := (hasDerivAt_exp_smul_const (X + Y) (s - u)).comp_const_sub s u
    have hdR := (hasDerivAt_exp_smul_const' Y u).mul (hasDerivAt_exp_smul_const' X u)
    have hmul := hdL.mul hdR
    have heq : -(NormedSpace.exp ((s - u) • (X + Y)) * (X + Y)) *
          (NormedSpace.exp (u • Y) * NormedSpace.exp (u • X)) +
        NormedSpace.exp ((s - u) • (X + Y)) *
          (Y * NormedSpace.exp (u • Y) * NormedSpace.exp (u • X) +
            NormedSpace.exp (u • Y) * (X * NormedSpace.exp (u • X))) = f' u := by
      dsimp [f']
      noncomm_ring
    have hmul' : HasDerivAt f _ u := hmul
    dsimp only [Pi.mul_apply] at hmul'
    rwa [heq] at hmul'
  have hf_cont : Continuous f' := by
    have h1 : Continuous (fun u : ℝ ↦ NormedSpace.exp ((s - u) • (X + Y))) :=
      continuous_iff_continuousAt.mpr fun u ↦
        ((hasDerivAt_exp_smul_const (X + Y) (s - u)).comp_const_sub s u).continuousAt
    have h2 : Continuous (fun u : ℝ ↦ NormedSpace.exp (u • Y)) :=
      continuous_iff_continuousAt.mpr fun u ↦ (hasDerivAt_exp_smul_const' Y u).continuousAt
    have h3 : Continuous (fun u : ℝ ↦ NormedSpace.exp (u • X)) :=
      continuous_iff_continuousAt.mpr fun u ↦ (hasDerivAt_exp_smul_const' X u).continuousAt
    exact (h1.mul ((h2.mul continuous_const).sub (continuous_const.mul h2))).mul h3
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hf u)
    (hf_cont.intervalIntegrable 0 s)
  have hfs : f s = NormedSpace.exp (s • Y) * NormedSpace.exp (s • X) := by
    simp [f, sub_self, zero_smul, NormedSpace.exp_zero, one_mul]
  have hf0 : f 0 = NormedSpace.exp (s • (X + Y)) := by
    simp [f, sub_zero, zero_smul, NormedSpace.exp_zero, mul_one]
  rw [norm_sub_rev, ← hfs, ← hf0, ← hftc]
  have hbound : ∀ u ∈ Set.Ioc (0 : ℝ) s, ‖f' u‖ ≤ ‖Y * X - X * Y‖ * u := fun u hu ↦ by
    dsimp [f']
    have hcomm := duhamel_commutator_exp_bound X Y hY hu.1.le
    calc ‖NormedSpace.exp ((s - u) • (X + Y)) *
            (NormedSpace.exp (u • Y) * X - X * NormedSpace.exp (u • Y)) *
            NormedSpace.exp (u • X)‖
        ≤ ‖NormedSpace.exp ((s - u) • (X + Y)) *
            (NormedSpace.exp (u • Y) * X - X * NormedSpace.exp (u • Y))‖ *
            ‖NormedSpace.exp (u • X)‖ := norm_mul_le _ _
      _ ≤ (‖NormedSpace.exp ((s - u) • (X + Y))‖ *
            ‖NormedSpace.exp (u • Y) * X - X * NormedSpace.exp (u • Y)‖) *
            ‖NormedSpace.exp (u • X)‖ :=
          mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ ≤ (1 * (‖Y * X - X * Y‖ * u)) * 1 :=
          mul_le_mul (mul_le_mul (hXY (s - u)) hcomm (norm_nonneg _) zero_le_one) (hX u)
            (norm_nonneg _) (mul_nonneg zero_le_one (mul_nonneg (norm_nonneg _) hu.1.le))
      _ = ‖Y * X - X * Y‖ * u := by ring
  have hint_g : IntervalIntegrable (fun u : ℝ ↦ ‖Y * X - X * Y‖ * u) MeasureTheory.volume 0 s :=
    (continuous_const.mul continuous_id).intervalIntegrable 0 s
  have hle := intervalIntegral.norm_integral_le_of_norm_le hs (Filter.Eventually.of_forall hbound)
    hint_g
  have hint_eval : (∫ u in (0 : ℝ)..s, ‖Y * X - X * Y‖ * u) = ‖Y * X - X * Y‖ * s ^ 2 / 2 := by
    rw [intervalIntegral.integral_const_mul, integral_id]
    ring
  exact hle.trans_eq hint_eval

/-- Single-step first-order Trotter error bound (`appendix.tex:235-239`):
for Hermitian `A, B` and `0 ≤ s`,
`‖exp (-i s (A + B)) - exp (-i s B) * exp (-i s A)‖ ≤ ‖A * B - B * A‖ * s ^ 2 / 2`. -/
theorem firstOrder_trotter_step_error {q : ℕ} {A B : QubitOp q} (hA : A.IsHermitian)
    (hB : B.IsHermitian) {s : ℝ} (hs : 0 ≤ s) :
    ‖NormedSpace.exp ((-Complex.I * (s : ℂ)) • (A + B)) -
        NormedSpace.exp ((-Complex.I * (s : ℂ)) • B) *
          NormedSpace.exp ((-Complex.I * (s : ℂ)) • A)‖ ≤ ‖A * B - B * A‖ * s ^ 2 / 2 := by
  let E := EuclideanSpace ℂ (QubitBasis q)
  let clm := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := QubitBasis q)
  have hclm_mul : ∀ M N : QubitOp q, clm (M * N) = clm M * clm N := map_mul clm
  have hclm_sub : ∀ M N : QubitOp q, clm (M - N) = clm M - clm N := map_sub clm
  have hclm_add : ∀ M N : QubitOp q, clm (M + N) = clm M + clm N := map_add clm
  have hclm_smul : ∀ (c : ℂ) (M : QubitOp q), clm (c • M) = c • clm M := map_smul clm
  have hAB : (A + B).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_add, hA.eq, hB.eq]
  set X_c := clm ((-Complex.I : ℂ) • A)
  set Y_c := clm ((-Complex.I : ℂ) • B)
  have hsum : X_c + Y_c = clm ((-Complex.I : ℂ) • (A + B)) := by
    dsimp [X_c, Y_c]
    rw [← hclm_add, smul_add]
  have hr_c : ∀ (r : ℝ) (M : QubitOp q),
      NormedSpace.exp (r • clm ((-Complex.I : ℂ) • M)) =
        clm (NormedSpace.exp ((-Complex.I * (r : ℂ)) • M)) := fun r M ↦ by
    have hcoe : r • clm ((-Complex.I : ℂ) • M) = (r : ℂ) • clm ((-Complex.I : ℂ) • M) := by
      ext v; simp only [smul_apply, Complex.coe_smul]
    rw [hcoe, hclm_smul, smul_smul, mul_comm, toEuclideanCLM_exp, hclm_smul]
  have hcomm : ‖Y_c * X_c - X_c * Y_c‖ = ‖A * B - B * A‖ := by
    have heq : Y_c * X_c - X_c * Y_c = clm (A * B - B * A) := by
      dsimp [X_c, Y_c]
      rw [← hclm_mul, ← hclm_mul, ← hclm_sub]
      congr 1
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      have hI : (-Complex.I : ℂ) * (-Complex.I : ℂ) = -1 := by
        calc (-Complex.I : ℂ) * (-Complex.I : ℂ) = Complex.I * Complex.I := by ring
          _ = -1 := Complex.I_mul_I
      rw [hI, neg_one_smul, neg_one_smul]
      abel
    rw [heq, Matrix.l2_opNorm_toEuclideanCLM]
  have hbound := duhamel_trotter_step_bound X_c Y_c
    (fun r ↦ by
      rw [hsum, hr_c r (A + B), Matrix.l2_opNorm_toEuclideanCLM]
      exact l2_opNorm_exp_neg_I_smul_le_one hAB r)
    (fun r ↦ by
      rw [hr_c r A, Matrix.l2_opNorm_toEuclideanCLM]
      exact l2_opNorm_exp_neg_I_smul_le_one hA r)
    (fun r ↦ by
      rw [hr_c r B, Matrix.l2_opNorm_toEuclideanCLM]
      exact l2_opNorm_exp_neg_I_smul_le_one hB r)
    hs
  rw [← Matrix.l2_opNorm_toEuclideanCLM, hclm_sub, hclm_mul,
    ← hr_c s B, ← hr_c s A, ← hr_c s (A + B), ← hsum]
  exact hbound.trans_eq (by rw [hcomm])

private lemma norm_pow_sub_pow_le {B : Type*} [NormedRing B] {U W : B}
    (hU : ‖U‖ ≤ 1) (hW : ‖W‖ ≤ 1) :
    ∀ k : ℕ, ‖U ^ k - W ^ k‖ ≤ k * ‖U - W‖
  | 0 => by simp
  | 1 => by simp
  | k + 2 => by
    have heq : U ^ (k + 2) - W ^ (k + 2) =
        (U - W) * U ^ (k + 1) + W * (U ^ (k + 1) - W ^ (k + 1)) := by
      rw [pow_succ' U (k + 1), pow_succ' W (k + 1)]
      noncomm_ring
    have hUk : ‖U ^ (k + 1)‖ ≤ 1 :=
      (norm_pow_le' U (Nat.succ_pos k)).trans (pow_le_one₀ (norm_nonneg U) hU)
    rw [heq]
    calc ‖(U - W) * U ^ (k + 1) + W * (U ^ (k + 1) - W ^ (k + 1))‖
        ≤ ‖(U - W) * U ^ (k + 1)‖ + ‖W * (U ^ (k + 1) - W ^ (k + 1))‖ := norm_add_le _ _
      _ ≤ ‖U - W‖ * ‖U ^ (k + 1)‖ + ‖W‖ * ‖U ^ (k + 1) - W ^ (k + 1)‖ :=
          add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ ≤ ‖U - W‖ * 1 + 1 * (((k + 1 : ℕ) : ℝ) * ‖U - W‖) := by
          gcongr
          exact norm_pow_sub_pow_le hU hW (k + 1)
      _ = ((k + 2 : ℕ) : ℝ) * ‖U - W‖ := by push_cast; ring

/-- Multi-step first-order Trotter error bound (`appendix.tex:235-239`):
for Hermitian `A, B`, `0 ≤ t`, and `0 < r`,
`‖exp (-i t (A + B)) - (exp (-i (t/r) B) * exp (-i (t/r) A)) ^ r‖ ≤
  ‖A * B - B * A‖ * t ^ 2 / (2 * r)`.
-/
theorem firstOrder_trotter_error {q : ℕ} {A B : QubitOp q} (hA : A.IsHermitian)
    (hB : B.IsHermitian) {t : ℝ} (ht : 0 ≤ t) {r : ℕ} (hr : 0 < r) :
    let s := t / (r : ℝ)
    ‖NormedSpace.exp ((-Complex.I * (t : ℂ)) • (A + B)) -
        (NormedSpace.exp ((-Complex.I * (s : ℂ)) • B) *
          NormedSpace.exp ((-Complex.I * (s : ℂ)) • A)) ^ r‖ ≤
      ‖A * B - B * A‖ * t ^ 2 / (2 * (r : ℝ)) := by
  intro s
  have hAB : (A + B).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_add, hA.eq, hB.eq]
  have hs : 0 ≤ s := div_nonneg ht (Nat.cast_nonneg r)
  set U := NormedSpace.exp ((-Complex.I * (s : ℂ)) • (A + B))
  set W := NormedSpace.exp ((-Complex.I * (s : ℂ)) • B) *
    NormedSpace.exp ((-Complex.I * (s : ℂ)) • A)
  have hUr : U ^ r = NormedSpace.exp ((-Complex.I * (t : ℂ)) • (A + B)) := by
    rw [← Matrix.exp_nsmul r]
    congr 1
    have hr0 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
    ext i j
    dsimp [s]
    simp only [nsmul_eq_mul, Complex.ofReal_div, Complex.ofReal_natCast]
    field_simp [hr0]
  have hU_norm : ‖U‖ ≤ 1 := l2_opNorm_exp_neg_I_smul_le_one hAB s
  have hW_norm : ‖W‖ ≤ 1 :=
    (Matrix.l2_opNorm_mul _ _).trans ((mul_le_mul (l2_opNorm_exp_neg_I_smul_le_one hB s)
      (l2_opNorm_exp_neg_I_smul_le_one hA s) (norm_nonneg _) zero_le_one).trans_eq (mul_one 1))
  have hstep := firstOrder_trotter_step_error hA hB hs
  rw [← hUr]
  calc ‖U ^ r - W ^ r‖ ≤ (r : ℝ) * ‖U - W‖ := norm_pow_sub_pow_le hU_norm hW_norm r
    _ ≤ (r : ℝ) * (‖A * B - B * A‖ * s ^ 2 / 2) :=
        mul_le_mul_of_nonneg_left hstep (Nat.cast_nonneg r)
    _ = ‖A * B - B * A‖ * t ^ 2 / (2 * (r : ℝ)) := by
        have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
        dsimp [s]
        field_simp [hr0]

/-- First-order Trotter error bound specialized to perturbative Hamiltonian `g • Hpen + Q`
(`appendix.tex:239`): `O(|g| ‖[Hpen, Q]‖ t ^ 2 / r)`. -/
theorem firstOrder_trotter_perturbative_error {q : ℕ} {Hpen Q : QubitOp q}
    (hHpen : Hpen.IsHermitian) (hQ : Q.IsHermitian) (g : ℝ) {t : ℝ} (ht : 0 ≤ t)
    {r : ℕ} (hr : 0 < r) :
    let s := t / (r : ℝ)
    ‖NormedSpace.exp ((-Complex.I * (t : ℂ)) • ((g : ℂ) • Hpen + Q)) -
        (NormedSpace.exp ((-Complex.I * (s : ℂ)) • Q) *
          NormedSpace.exp ((-Complex.I * (s : ℂ)) • ((g : ℂ) • Hpen))) ^ r‖ ≤
      |g| * ‖Hpen * Q - Q * Hpen‖ * t ^ 2 / (2 * (r : ℝ)) := by
  have hgH : ((g : ℂ) • Hpen).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def,
      Complex.conj_ofReal, hHpen.eq]
  have hcomm : ‖((g : ℂ) • Hpen) * Q - Q * ((g : ℂ) • Hpen)‖ = |g| * ‖Hpen * Q - Q * Hpen‖ := by
    have heq : ((g : ℂ) • Hpen) * Q - Q * ((g : ℂ) • Hpen) =
        (g : ℂ) • (Hpen * Q - Q * Hpen) := by simp [smul_sub]
    rw [heq, norm_smul, Complex.norm_real, Real.norm_eq_abs]
  simpa only [hcomm] using firstOrder_trotter_error hgH hQ ht hr

end

end Papers.arxiv_2401_08550
