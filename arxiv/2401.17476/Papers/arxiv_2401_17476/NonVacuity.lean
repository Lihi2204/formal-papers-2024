module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrey Losev, Tim Sulimov, "Maurer-Cartan
   methods in perturbative quantum mechanics", arXiv:2401.17476 (v1),
   https://arxiv.org/abs/2401.17476. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_17476.PerturbationRecurrence
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Quantum-Mechanical Non-Vacuity Benchmarks for Maurer--Cartan Perturbation Theory

Instantiates the differential graded Lie, gauge, twisted-cohomology, contracting-homotopy, and
Rayleigh--Schrödinger recurrence machinery of Losev--Sulimov (`arXiv:2401.17476v1`) under
standard Lean axioms on two concrete non-commuting Hermitian quantum benchmarks:

1. **Two-level Hermitian system on `EuclideanSpace ℂ (Fin 2)`**: unperturbed Hamiltonian
   `twoLevelH0` (`\mathrm{diag}(0, 1)`) and non-commuting Hermitian perturbation `twoLevelV`
   (`(x₀, x₁) ↦ (x₀ + x₁, x₀ + 3 x₁)`) around the non-degenerate unit ground state `twoLevelPsi0`
   at `E₀ = 0`, computing the Moore--Penrose Green operator `eigensystemGreen = twoLevelH0` and
   exact nonzero perturbative eigenvalues and eigenfunctions through third order (`E^{(1)} = 1`,
   `ψ^{(1)} = -e₁`, `E^{(2)} = -1`, `ψ^{(2)} = 2 e₁`, `E^{(3)} = 2`, `ψ^{(3)} = -3 e₁`), with
   every individual operator summand in `pertWavefn_two`, `pertEnergy_three`, and
   `pertWavefn_three` strictly nonzero.
2. **Infinite-dimensional Hilbert-space system on `lp (fun _ : ℕ ↦ ℂ) 2` (`ℓ²(ℕ, ℂ)`)**:
   unperturbed spectral-gap projection `infDimH0` (`0 ↦ 0`, `n + 1 ↦ x (n + 1)`) and bounded
   self-adjoint coupled-mode perturbation `infDimV`, proving `¬ FiniteDimensional ℂ ℓ²(ℕ, ℂ)`
   together with joint satisfiability of `MaurerCartanGauge`, `CohomologyHomotopy`
   (`twistedCohomologyEquiv`, `eigensystemHomotopy_anticomm`), and `PerturbationRecurrence`
   (`IsFormalPerturbedMC`, `rayleigh_schrodinger_order_eq`, `E^{(1)} = 1`, `E^{(2)} = -1`,
   `E^{(3)} = 2`, `ψ^{(3)} = -3 e₁ ≠ 0`).

## Main declarations

* `twoLevelPsi0`, `twoLevelPsi1`, `twoLevelH0`, `twoLevelV`, `isSelfAdjoint_twoLevelH0`,
  `isSelfAdjoint_twoLevelV`, `twoLevelH0_mul_twoLevelV_ne`, `ker_twoLevelH0_eq_span`,
  `isClosed_range_twoLevelH0`, `eigensystemGreen_twoLevelH0`
* `pertEnergy_twoLevel_one`, `pertWavefn_twoLevel_one`, `pertEnergy_twoLevel_two`,
  `pertWavefn_twoLevel_two`, `pertEnergy_twoLevel_three`, `pertWavefn_twoLevel_three`,
  `twoLevel_perturbation_subterms_ne_zero`, `twoLevel_joint_perturbation_benchmark`
* `not_finiteDimensional_l2`, `infDimPsi0`, `infDimPsi1`, `infDimH0`, `infDimV`,
  `isSelfAdjoint_infDimH0`, `isSelfAdjoint_infDimV`, `infDimH0_mul_infDimV_ne`,
  `ker_infDimH0_eq_span`, `isClosed_range_infDimH0`, `eigensystemGreen_infDimH0`
* `pertEnergy_infDim_one`, `pertWavefn_infDim_one`, `pertEnergy_infDim_two`,
  `pertWavefn_infDim_two`, `pertEnergy_infDim_three`, `pertWavefn_infDim_three`,
  `pertWavefn_infDim_three_ne_zero`, `exists_infiniteDimensional_perturbation_witness`

## Source correspondence & errata

* Benchmarks simultaneously witnessing Sections 2.1--2.4 and 3.1--3.3 of
  `main.tex` (`arXiv:2401.17476v1`).
* Source discrepancies: None.
-/

public section

namespace Papers.arxiv_2401_17476

open scoped ENNReal InnerProduct InnerProductSpace TensorProduct lp

/-! ### 1. Coupled-Mode Algebraic Evaluation Helpers -/

section CoupledModeHelpers

section NormedHelpers

variable {ℋ : Type*} [NormedAddCommGroup ℋ] [NormedSpace ℂ ℋ]

private lemma isClosed_range_of_idempotent {H₀ : ℋ →L[ℂ] ℋ} (hidem : H₀ ∘L H₀ = H₀) :
    IsClosed ((H₀ - (0 : ℂ) • (1 : ℋ →L[ℂ] ℋ)).range : Set ℋ) := by
  have hsub : H₀ - (0 : ℂ) • (1 : ℋ →L[ℂ] ℋ) = H₀ := by ext x; simp
  have hEq : ((H₀ - (0 : ℂ) • (1 : ℋ →L[ℂ] ℋ)).range : Set ℋ) =
      ((ContinuousLinearMap.id ℂ ℋ - H₀).ker : Set ℋ) := by
    rw [hsub]; ext y
    simp only [SetLike.mem_coe, LinearMap.mem_range, LinearMap.mem_ker,
      ContinuousLinearMap.coe_coe, sub_apply, ContinuousLinearMap.id_apply]
    refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun hy ↦ ⟨y, (sub_eq_zero.mp hy).symm⟩⟩
    have hxx : H₀ (H₀ x) = H₀ x := by
      simpa [ContinuousLinearMap.comp_apply] using DFunLike.congr_fun hidem x
    rw [← hx, hxx, sub_self]
  rw [hEq]
  exact isClosed_singleton.preimage (ContinuousLinearMap.id ℂ ℋ - H₀).continuous

private lemma mul_ne_comm_of_coupled {H₀ V : ℋ →L[ℂ] ℋ} {e₀ e₁ : ℋ} (he₁ne : e₁ ≠ 0)
    (hH₀₀ : H₀ e₀ = 0) (hH₀₁ : H₀ e₁ = e₁) (hV₀ : V e₀ = e₀ + e₁) :
    H₀ * V ≠ V * H₀ := by
  intro hcomm
  have h := DFunLike.congr_fun hcomm e₀
  simp only [mul_apply_eq_comp, hV₀, map_add, hH₀₀, hH₀₁, zero_add, map_zero] at h
  exact he₁ne h

private lemma gaugeAction_ne_unperturbedMC_of_coupled {H₀ : ℋ →L[ℂ] ℋ} (e₀ : ℋ) {e₁ : ℋ}
    (he₁ne : e₁ ≠ 0) (hH₀₁ : H₀ e₁ = e₁) :
    gaugeAction (H₀ : ℋ →ₗ[ℂ] ℋ) (realToGaugeHom ⟨e₁, 0⟩) (unperturbedMC e₀ 0) ≠
      unperturbedMC e₀ 0 := by
  intro hEq
  have hc := congrArg compGhost hEq
  simp only [compGhost_gaugeAction, realToGaugeHom_apply, realToGauge_unit, neg_zero,
    compGhost_unperturbedMC, smul_zero, compScalarGhost_unperturbedMC, zero_smul, add_zero,
    realToGauge_shift, realPhi1_zero, Complex.ofReal_one, one_smul, zero_sub,
    ContinuousLinearMap.coe_coe, hH₀₁, neg_eq_zero] at hc
  exact he₁ne hc

end NormedHelpers

variable {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]

private lemma eigensystemGreen_eq_self_of_idempotent {H₀ : ℋ →L[ℂ] ℋ} (hH₀ : IsSelfAdjoint H₀)
    (hidem : H₀ ∘L H₀ = H₀)
    (hclosed : IsClosed ((H₀ - (0 : ℂ) • (1 : ℋ →L[ℂ] ℋ)).range : Set ℋ)) :
    eigensystemGreen H₀ 0 hclosed = H₀ := by
  have hsub0 : H₀ - (0 : ℂ) • (1 : ℋ →L[ℂ] ℋ) = H₀ := by ext x; simp
  have hsub : ((H₀ - (0 : ℂ) • (1 : ℋ →L[ℂ] ℋ)) : ℋ →ₗ[ℂ] ℋ) = (H₀ : ℋ →ₗ[ℂ] ℋ) :=
    congrArg ContinuousLinearMap.toLinearMap hsub0
  have hlin : (H₀ : ℋ →ₗ[ℂ] ℋ) ∘ₗ (H₀ : ℋ →ₗ[ℂ] ℋ) = (H₀ : ℋ →ₗ[ℂ] ℋ) :=
    congrArg ContinuousLinearMap.toLinearMap hidem
  have hsym : (H₀ : ℋ →ₗ[ℂ] ℋ).IsSymmetric :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hH₀
  have hmp : LinearMap.IsMoorePenroseInverse
      ((H₀ - (0 : ℂ) • (1 : ℋ →L[ℂ] ℋ)) : ℋ →ₗ[ℂ] ℋ) (H₀ : ℋ →ₗ[ℂ] ℋ) := by
    rw [hsub]
    exact ⟨by rw [hlin, hlin], by rw [hlin, hlin], by rw [hlin]; exact hsym,
      by rw [hlin]; exact hsym⟩
  rw [eigensystemGreen_def]
  exact (((H₀ - (0 : ℂ) • (1 : ℋ →L[ℂ] ℋ)).eq_moorePenrose_iff_isMoorePenroseInverse
    hclosed H₀).mp hmp).symm

private lemma coupled_operator_words {H₀ V : ℋ →L[ℂ] ℋ} (hH₀ : IsSelfAdjoint H₀)
    (hidem : H₀ ∘L H₀ = H₀)
    (hclosed : IsClosed ((H₀ - (0 : ℂ) • (1 : ℋ →L[ℂ] ℋ)).range : Set ℋ))
    {e₀ e₁ : ℋ} (he₀norm : ‖e₀‖ = 1) (he₀₁ : ⟪e₀, e₁⟫_ℂ = 0)
    (hH₀₀ : H₀ e₀ = 0) (hH₀₁ : H₀ e₁ = e₁)
    (hV₀ : V e₀ = e₀ + e₁) (hV₁ : V e₁ = e₀ + (3 : ℂ) • e₁) :
    let G₀ := eigensystemGreen H₀ 0 hclosed
    ⟪e₀, V e₀⟫_ℂ = 1 ∧ G₀ (V e₀) = e₁ ∧ (G₀ ^ 2) (V e₀) = e₁ ∧ (G₀ ^ 3) (V e₀) = e₁ ∧
      ⟪e₀, V (G₀ (V e₀))⟫_ℂ = 1 ∧ G₀ (V (G₀ (V e₀))) = (3 : ℂ) • e₁ ∧
      (G₀ ^ 2) (V (G₀ (V e₀))) = (3 : ℂ) • e₁ ∧ ⟪e₀, V ((G₀ ^ 2) (V e₀))⟫_ℂ = 1 ∧
      G₀ (V ((G₀ ^ 2) (V e₀))) = (3 : ℂ) • e₁ ∧
      ⟪e₀, V (G₀ (V (G₀ (V e₀))))⟫_ℂ = 3 ∧ G₀ (V (G₀ (V (G₀ (V e₀))))) = (9 : ℂ) • e₁ := by
  dsimp only
  have hG : eigensystemGreen H₀ 0 hclosed = H₀ :=
    eigensystemGreen_eq_self_of_idempotent hH₀ hidem hclosed
  have he₀₀ : ⟪e₀, e₀⟫_ℂ = 1 := by simp [inner_self_eq_norm_sq_to_K, he₀norm]
  have hGV₀ : H₀ (V e₀) = e₁ := by rw [hV₀, map_add, hH₀₀, hH₀₁, zero_add]
  have hG2V₀ : (H₀ ^ 2) (V e₀) = e₁ := by rw [sq, mul_apply_eq_comp, hGV₀, hH₀₁]
  have hG3V₀ : (H₀ ^ 3) (V e₀) = e₁ := by rw [pow_succ', mul_apply_eq_comp, hG2V₀, hH₀₁]
  have hGV₁ : H₀ (V e₁) = (3 : ℂ) • e₁ := by rw [hV₁, map_add, map_smul, hH₀₀, hH₀₁, zero_add]
  have hGVGV₀ : H₀ (V (H₀ (V e₀))) = (3 : ℂ) • e₁ := by rw [hGV₀, hGV₁]
  have hG2VGV₀ : (H₀ ^ 2) (V (H₀ (V e₀))) = (3 : ℂ) • e₁ := by
    rw [sq, mul_apply_eq_comp, hGVGV₀, map_smul, hH₀₁]
  have hGVG2V₀ : H₀ (V ((H₀ ^ 2) (V e₀))) = (3 : ℂ) • e₁ := by rw [hG2V₀, hGV₁]
  have hGVGVGV₀ : H₀ (V (H₀ (V (H₀ (V e₀))))) = (9 : ℂ) • e₁ := by
    rw [hGVGV₀, map_smul, map_smul, hGV₁, smul_smul]; norm_num
  rw [hG]
  refine ⟨?_, hGV₀, hG2V₀, hG3V₀, ?_, hGVGV₀, hG2VGV₀, ?_, hGVG2V₀, ?_, hGVGVGV₀⟩
  · rw [hV₀, inner_add_right, he₀₀, he₀₁, add_zero]
  · rw [hGV₀, hV₁, inner_add_right, inner_smul_right, he₀₀, he₀₁, mul_zero, add_zero]
  · rw [hG2V₀, hV₁, inner_add_right, inner_smul_right, he₀₀, he₀₁, mul_zero, add_zero]
  · rw [hGVGV₀, map_smul, hV₁, inner_smul_right, inner_add_right, inner_smul_right, he₀₀, he₀₁]
    norm_num

private lemma coupled_orders_one_two_three {H₀ V : ℋ →L[ℂ] ℋ} (hH₀ : IsSelfAdjoint H₀)
    (hidem : H₀ ∘L H₀ = H₀)
    (hclosed : IsClosed ((H₀ - (0 : ℂ) • (1 : ℋ →L[ℂ] ℋ)).range : Set ℋ))
    {e₀ e₁ : ℋ} (he₀norm : ‖e₀‖ = 1) (he₀₁ : ⟪e₀, e₁⟫_ℂ = 0)
    (hH₀₀ : H₀ e₀ = 0) (hH₀₁ : H₀ e₁ = e₁)
    (hV₀ : V e₀ = e₀ + e₁) (hV₁ : V e₁ = e₀ + (3 : ℂ) • e₁) :
    pertEnergy H₀ V e₀ 0 hclosed 1 = 1 ∧ pertWavefn H₀ V e₀ 0 hclosed 1 = -e₁ ∧
      pertEnergy H₀ V e₀ 0 hclosed 2 = -1 ∧ pertWavefn H₀ V e₀ 0 hclosed 2 = (2 : ℂ) • e₁ ∧
      pertEnergy H₀ V e₀ 0 hclosed 3 = 2 ∧ pertWavefn H₀ V e₀ 0 hclosed 3 = -(3 : ℂ) • e₁ := by
  have heig : H₀ e₀ = (0 : ℂ) • e₀ := by rw [hH₀₀, zero_smul]
  obtain ⟨hE1, hW1, hG2, hG3, hVGW1, hGVGW1, hG2VGW1, hVG2, hGVG2, hVGVGW1, hGVGVGW1⟩ :=
    coupled_operator_words hH₀ hidem hclosed he₀norm he₀₁ hH₀₀ hH₀₁ hV₀ hV₁
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [pertEnergy_one, hE1]
  · rw [pertWavefn_one, hW1]
  · rw [pertEnergy_two H₀ V heig hclosed, hVGW1]
  · rw [pertWavefn_two]; dsimp only; rw [hGVGW1, hE1, hG2]; module
  · rw [pertEnergy_three H₀ V heig hclosed]; dsimp only; rw [hVGVGW1, hE1, hVG2]; norm_num
  · rw [pertWavefn_three H₀ V heig hclosed]; dsimp only
    rw [hGVGVGW1, hE1, hGVG2, hVGW1, hG2, hG2VGW1, hG3]; module

end CoupledModeHelpers

/-! ### 2. Concrete Two-Level Hermitian System on `EuclideanSpace ℂ (Fin 2)` -/

section TwoLevelBenchmark

/-- Ground-state basis vector `e₀ = (1, 0)` in `EuclideanSpace ℂ (Fin 2)`. -/
noncomputable def twoLevelPsi0 : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 (1 : ℂ)
theorem twoLevelPsi0_def : twoLevelPsi0 = EuclideanSpace.single 0 (1 : ℂ) := by rfl
theorem twoLevelPsi0_apply_zero : twoLevelPsi0 0 = 1 := by simp [twoLevelPsi0_def]
theorem twoLevelPsi0_apply_one : twoLevelPsi0 1 = 0 := by simp [twoLevelPsi0_def]

theorem twoLevelPsi0_ne_zero : twoLevelPsi0 ≠ 0 := fun h ↦ by
  simpa [twoLevelPsi0_apply_zero] using congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) h

@[simp] theorem norm_twoLevelPsi0 : ‖twoLevelPsi0‖ = 1 := by
  rw [twoLevelPsi0_def]; exact (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)).1 0

/-- Excited-state basis vector `e₁ = (0, 1)` in `EuclideanSpace ℂ (Fin 2)`. -/
noncomputable def twoLevelPsi1 : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 (1 : ℂ)
theorem twoLevelPsi1_def : twoLevelPsi1 = EuclideanSpace.single 1 (1 : ℂ) := by rfl
theorem twoLevelPsi1_apply_zero : twoLevelPsi1 0 = 0 := by simp [twoLevelPsi1_def]
theorem twoLevelPsi1_apply_one : twoLevelPsi1 1 = 1 := by simp [twoLevelPsi1_def]

theorem twoLevelPsi1_ne_zero : twoLevelPsi1 ≠ 0 := fun h ↦ by
  simpa [twoLevelPsi1_apply_one] using congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 1) h

@[simp] theorem norm_twoLevelPsi1 : ‖twoLevelPsi1‖ = 1 := by
  rw [twoLevelPsi1_def]; exact (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)).1 1

@[simp] theorem inner_twoLevelPsi0_twoLevelPsi1 : ⟪twoLevelPsi0, twoLevelPsi1⟫_ℂ = 0 := by
  rw [twoLevelPsi0_def, twoLevelPsi1_def]
  exact (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)).2 (by decide)

/-- Unperturbed two-level Hamiltonian `\mathrm{diag}(0, 1)` on `EuclideanSpace ℂ (Fin 2)`. -/
noncomputable def twoLevelH0 :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then 0 else x 1)
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp }

theorem twoLevelH0_apply (x : EuclideanSpace ℂ (Fin 2)) (i : Fin 2) :
    twoLevelH0 x i = if i = 0 then 0 else x 1 := by rfl
theorem twoLevelH0_apply_zero (x : EuclideanSpace ℂ (Fin 2)) : twoLevelH0 x 0 = 0 := by rfl
theorem twoLevelH0_apply_one (x : EuclideanSpace ℂ (Fin 2)) : twoLevelH0 x 1 = x 1 := by rfl

/-- Hermitian two-level perturbation `(x₀, x₁) ↦ (x₀ + x₁, x₀ + 3 x₁)` coupling `e₀` and `e₁`. -/
noncomputable def twoLevelV :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦
        WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then x 0 + x 1 else x 0 + 3 * x 1)
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp <;> ring }

theorem twoLevelV_apply (x : EuclideanSpace ℂ (Fin 2)) (i : Fin 2) :
    twoLevelV x i = if i = 0 then x 0 + x 1 else x 0 + 3 * x 1 := by rfl
theorem twoLevelV_apply_zero (x : EuclideanSpace ℂ (Fin 2)) : twoLevelV x 0 = x 0 + x 1 := by rfl
theorem twoLevelV_apply_one (x : EuclideanSpace ℂ (Fin 2)) :
    twoLevelV x 1 = x 0 + 3 * x 1 := by rfl

/-- `twoLevelH0` is self-adjoint on `EuclideanSpace ℂ (Fin 2)`. -/
theorem isSelfAdjoint_twoLevelH0 : IsSelfAdjoint twoLevelH0 := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]; intro x y
  simp only [ContinuousLinearMap.coe_coe, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    Fin.sum_univ_two]
  change y 0 * star (twoLevelH0 x 0) + y 1 * star (twoLevelH0 x 1) =
    twoLevelH0 y 0 * star (x 0) + twoLevelH0 y 1 * star (x 1)
  simp only [twoLevelH0_apply_zero, twoLevelH0_apply_one, star_zero, mul_zero, zero_mul, zero_add]

/-- `twoLevelV` is self-adjoint on `EuclideanSpace ℂ (Fin 2)`. -/
theorem isSelfAdjoint_twoLevelV : IsSelfAdjoint twoLevelV := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]; intro x y
  simp only [ContinuousLinearMap.coe_coe, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    Fin.sum_univ_two]
  change y 0 * star (twoLevelV x 0) + y 1 * star (twoLevelV x 1) =
    twoLevelV y 0 * star (x 0) + twoLevelV y 1 * star (x 1)
  simp only [twoLevelV_apply_zero, twoLevelV_apply_one, star_add, star_mul, star_ofNat]
  ring

private lemma twoLevelH0_idempotent : twoLevelH0 ∘L twoLevelH0 = twoLevelH0 := by
  ext x i; fin_cases i <;> rfl

theorem twoLevelH0_twoLevelPsi0_eq_zero : twoLevelH0 twoLevelPsi0 = 0 := by
  ext i; fin_cases i <;> simp [twoLevelH0_apply, twoLevelPsi0_def]

/-- `twoLevelPsi0` is an eigenvector of `twoLevelH0` at eigenvalue `0`. -/
theorem twoLevelH0_twoLevelPsi0 : twoLevelH0 twoLevelPsi0 = (0 : ℂ) • twoLevelPsi0 := by
  rw [twoLevelH0_twoLevelPsi0_eq_zero, zero_smul]

/-- `twoLevelPsi1` is an eigenvector of `twoLevelH0` at eigenvalue `1`. -/
@[simp] theorem twoLevelH0_twoLevelPsi1 : twoLevelH0 twoLevelPsi1 = twoLevelPsi1 := by
  ext i; fin_cases i <;> simp [twoLevelH0_apply, twoLevelPsi1_def]

@[simp] theorem twoLevelV_twoLevelPsi0 :
    twoLevelV twoLevelPsi0 = twoLevelPsi0 + twoLevelPsi1 := by
  ext i; fin_cases i <;> simp [twoLevelV_apply, twoLevelPsi0_def, twoLevelPsi1_def]

@[simp] theorem twoLevelV_twoLevelPsi1 :
    twoLevelV twoLevelPsi1 = twoLevelPsi0 + (3 : ℂ) • twoLevelPsi1 := by
  ext i; fin_cases i <;> simp [twoLevelV_apply, twoLevelPsi0_def, twoLevelPsi1_def]

/-- `twoLevelH0` and `twoLevelV` do not commute. -/
theorem twoLevelH0_mul_twoLevelV_ne : twoLevelH0 * twoLevelV ≠ twoLevelV * twoLevelH0 :=
  mul_ne_comm_of_coupled twoLevelPsi1_ne_zero twoLevelH0_twoLevelPsi0_eq_zero
    twoLevelH0_twoLevelPsi1 twoLevelV_twoLevelPsi0

/-- The ground-state eigenspace `ker (twoLevelH0 - 0 • 1)` is spanned by `twoLevelPsi0`. -/
theorem ker_twoLevelH0_eq_span :
    (twoLevelH0 - (0 : ℂ) •
      (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))).ker =
      Submodule.span ℂ {twoLevelPsi0} := by
  ext x
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, sub_apply, smul_apply, zero_smul, sub_zero,
    Submodule.mem_span_singleton]
  refine ⟨fun hx ↦ ⟨x 0, ?_⟩, fun ⟨c, hc⟩ ↦ ?_⟩
  · ext i; fin_cases i
    · simp [twoLevelPsi0_def]
    · have h1 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 1) hx
      simpa [twoLevelPsi0_def, twoLevelH0_apply_one] using h1.symm
  · rw [← hc, map_smul, twoLevelH0_twoLevelPsi0_eq_zero, smul_zero]

/-- `twoLevelH0 - 0 • 1` has closed range in `EuclideanSpace ℂ (Fin 2)`. -/
theorem isClosed_range_twoLevelH0 :
    IsClosed ((twoLevelH0 - (0 : ℂ) •
      (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))).range :
        Set (EuclideanSpace ℂ (Fin 2))) :=
  isClosed_range_of_idempotent twoLevelH0_idempotent

/-- Explicit Moore--Penrose Green operator `eigensystemGreen twoLevelH0 0 = twoLevelH0`. -/
@[simp] theorem eigensystemGreen_twoLevelH0 :
    eigensystemGreen twoLevelH0 0 isClosed_range_twoLevelH0 = twoLevelH0 :=
  eigensystemGreen_eq_self_of_idempotent isSelfAdjoint_twoLevelH0 twoLevelH0_idempotent
    isClosed_range_twoLevelH0

private lemma twoLevel_orders :
    pertEnergy twoLevelH0 twoLevelV twoLevelPsi0 0 isClosed_range_twoLevelH0 1 = 1 ∧
      pertWavefn twoLevelH0 twoLevelV twoLevelPsi0 0 isClosed_range_twoLevelH0 1 = -twoLevelPsi1 ∧
      pertEnergy twoLevelH0 twoLevelV twoLevelPsi0 0 isClosed_range_twoLevelH0 2 = -1 ∧
      pertWavefn twoLevelH0 twoLevelV twoLevelPsi0 0 isClosed_range_twoLevelH0 2 =
        (2 : ℂ) • twoLevelPsi1 ∧
      pertEnergy twoLevelH0 twoLevelV twoLevelPsi0 0 isClosed_range_twoLevelH0 3 = 2 ∧
      pertWavefn twoLevelH0 twoLevelV twoLevelPsi0 0 isClosed_range_twoLevelH0 3 =
        -(3 : ℂ) • twoLevelPsi1 :=
  coupled_orders_one_two_three isSelfAdjoint_twoLevelH0 twoLevelH0_idempotent
    isClosed_range_twoLevelH0 norm_twoLevelPsi0 inner_twoLevelPsi0_twoLevelPsi1
    twoLevelH0_twoLevelPsi0_eq_zero twoLevelH0_twoLevelPsi1
    twoLevelV_twoLevelPsi0 twoLevelV_twoLevelPsi1

/-- First-order perturbative energy `E^{(1)} = 1` for the two-level system. -/
@[simp] theorem pertEnergy_twoLevel_one :
    pertEnergy twoLevelH0 twoLevelV twoLevelPsi0 0 isClosed_range_twoLevelH0 1 = 1 :=
  twoLevel_orders.1

/-- First-order perturbative wavefunction `ψ^{(1)} = -e₁` for the two-level system. -/
@[simp] theorem pertWavefn_twoLevel_one :
    pertWavefn twoLevelH0 twoLevelV twoLevelPsi0 0 isClosed_range_twoLevelH0 1 = -twoLevelPsi1 :=
  twoLevel_orders.2.1

/-- Second-order perturbative energy `E^{(2)} = -1` for the two-level system. -/
@[simp] theorem pertEnergy_twoLevel_two :
    pertEnergy twoLevelH0 twoLevelV twoLevelPsi0 0 isClosed_range_twoLevelH0 2 = -1 :=
  twoLevel_orders.2.2.1

/-- Second-order perturbative wavefunction `ψ^{(2)} = 2 • e₁` for the two-level system. -/
@[simp] theorem pertWavefn_twoLevel_two :
    pertWavefn twoLevelH0 twoLevelV twoLevelPsi0 0 isClosed_range_twoLevelH0 2 =
      (2 : ℂ) • twoLevelPsi1 :=
  twoLevel_orders.2.2.2.1

/-- Third-order perturbative energy `E^{(3)} = 2` for the two-level system. -/
@[simp] theorem pertEnergy_twoLevel_three :
    pertEnergy twoLevelH0 twoLevelV twoLevelPsi0 0 isClosed_range_twoLevelH0 3 = 2 :=
  twoLevel_orders.2.2.2.2.1

/-- Third-order perturbative wavefunction `ψ^{(3)} = -3 • e₁` for the two-level system. -/
@[simp] theorem pertWavefn_twoLevel_three :
    pertWavefn twoLevelH0 twoLevelV twoLevelPsi0 0 isClosed_range_twoLevelH0 3 =
      -(3 : ℂ) • twoLevelPsi1 :=
  twoLevel_orders.2.2.2.2.2

/-- Every individual `G₀`--`V` summand in `pertWavefn_two`, `pertEnergy_three`, and
`pertWavefn_three`, as well as each net correction at orders `1, 2, 3`, is strictly nonzero on
the two-level benchmark. -/
theorem twoLevel_perturbation_subterms_ne_zero :
    let G₀ := eigensystemGreen twoLevelH0 0 isClosed_range_twoLevelH0
    let V := twoLevelV
    let ψ₀ := twoLevelPsi0
    G₀ (V (G₀ (V ψ₀))) ≠ 0 ∧ ⟪ψ₀, V ψ₀⟫_ℂ • (G₀ ^ 2) (V ψ₀) ≠ 0 ∧
      ⟪ψ₀, V (G₀ (V (G₀ (V ψ₀))))⟫_ℂ ≠ 0 ∧ ⟪ψ₀, V ψ₀⟫_ℂ * ⟪ψ₀, V ((G₀ ^ 2) (V ψ₀))⟫_ℂ ≠ 0 ∧
      -G₀ (V (G₀ (V (G₀ (V ψ₀))))) ≠ 0 ∧ ⟪ψ₀, V ψ₀⟫_ℂ • G₀ (V ((G₀ ^ 2) (V ψ₀))) ≠ 0 ∧
      ⟪ψ₀, V (G₀ (V ψ₀))⟫_ℂ • (G₀ ^ 2) (V ψ₀) ≠ 0 ∧
      ⟪ψ₀, V ψ₀⟫_ℂ • (G₀ ^ 2) (V (G₀ (V ψ₀))) ≠ 0 ∧
      (⟪ψ₀, V ψ₀⟫_ℂ ^ 2) • (G₀ ^ 3) (V ψ₀) ≠ 0 ∧
      pertWavefn twoLevelH0 V ψ₀ 0 isClosed_range_twoLevelH0 1 ≠ 0 ∧
      pertWavefn twoLevelH0 V ψ₀ 0 isClosed_range_twoLevelH0 2 ≠ 0 ∧
      pertWavefn twoLevelH0 V ψ₀ 0 isClosed_range_twoLevelH0 3 ≠ 0 := by
  dsimp only
  obtain ⟨hE1, _, hG2, hG3, hVGW1, hGVGW1, hG2VGW1, hVG2, hGVG2, hVGVGW1, hGVGVGW1⟩ :=
    coupled_operator_words isSelfAdjoint_twoLevelH0 twoLevelH0_idempotent
      isClosed_range_twoLevelH0 norm_twoLevelPsi0 inner_twoLevelPsi0_twoLevelPsi1
      twoLevelH0_twoLevelPsi0_eq_zero twoLevelH0_twoLevelPsi1
      twoLevelV_twoLevelPsi0 twoLevelV_twoLevelPsi1
  have he1 : twoLevelPsi1 ≠ 0 := twoLevelPsi1_ne_zero
  rw [hVGVGW1, hGVGVGW1, hG2VGW1, hGVG2, hVG2, hGVGW1, hVGW1, hG3, hG2, hE1,
    pertWavefn_twoLevel_one, pertWavefn_twoLevel_two, pertWavefn_twoLevel_three]
  refine ⟨smul_ne_zero (by norm_num : (3 : ℂ) ≠ 0) he1, by simpa using he1, by norm_num,
    by norm_num, neg_ne_zero.mpr (smul_ne_zero (by norm_num : (9 : ℂ) ≠ 0) he1),
    by simpa using smul_ne_zero (by norm_num : (3 : ℂ) ≠ 0) he1, by simpa using he1,
    by simpa using smul_ne_zero (by norm_num : (3 : ℂ) ≠ 0) he1, by simpa using he1,
    neg_ne_zero.mpr he1, smul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) he1,
    smul_ne_zero (by norm_num : -(3 : ℂ) ≠ 0) he1⟩

/-- Joint non-vacuity benchmark on `EuclideanSpace ℂ (Fin 2)` simultaneously verifying gauge
action, twisted cohomology, homotopy anticommutation, formal Maurer--Cartan perturbation theory,
and nonzero orders `k = 1, 2, 3`. -/
theorem twoLevel_joint_perturbation_benchmark :
    let ℋ₂ := EuclideanSpace ℂ (Fin 2)
    IsSelfAdjoint twoLevelH0 ∧ IsSelfAdjoint twoLevelV ∧
      twoLevelH0 * twoLevelV ≠ twoLevelV * twoLevelH0 ∧
      ‖twoLevelPsi0‖ = 1 ∧ twoLevelH0 twoLevelPsi0 = (0 : ℂ) • twoLevelPsi0 ∧
      (twoLevelH0 - (0 : ℂ) • (1 : ℋ₂ →L[ℂ] ℋ₂)).ker = Submodule.span ℂ {twoLevelPsi0} ∧
      unperturbedMC twoLevelPsi0 0 ∈ eigensystemMCSet (twoLevelH0 : ℋ₂ →ₗ[ℂ] ℋ₂) ∧
      gaugeAction (twoLevelH0 : ℋ₂ →ₗ[ℂ] ℋ₂) (realToGaugeHom ⟨twoLevelPsi1, 0⟩)
        (unperturbedMC twoLevelPsi0 0) ≠ unperturbedMC twoLevelPsi0 0 ∧
      Nonempty ((isDGLieAlgebra_twistedDiff twoLevelH0 twoLevelPsi0 0
          twoLevelH0_twoLevelPsi0).Cohomology ≃ₗ[ℂ]
        (GhostAlg ⊗[ℂ] ↥(twoLevelH0 - (0 : ℂ) • (1 : ℋ₂ →L[ℂ] ℋ₂)).ker)) ∧
      (twistedDiff twoLevelH0 twoLevelPsi0 0).comp
          (eigensystemHomotopy
            (eigensystemGreen twoLevelH0 0 isClosed_range_twoLevelH0 : ℋ₂ →ₗ[ℂ] ℋ₂)
            (innerSL ℂ twoLevelPsi0 : ℋ₂ →ₗ[ℂ] ℂ)) +
        (eigensystemHomotopy
          (eigensystemGreen twoLevelH0 0 isClosed_range_twoLevelH0 : ℋ₂ →ₗ[ℂ] ℋ₂)
          (innerSL ℂ twoLevelPsi0 : ℋ₂ →ₗ[ℂ] ℂ)).comp
          (twistedDiff twoLevelH0 twoLevelPsi0 0) =
        LinearMap.id - eigensystemCohomologyProj twoLevelH0 0 ∧
      IsFormalPerturbedMC twoLevelH0 twoLevelV
        (pertCorrection twoLevelH0 twoLevelV twoLevelPsi0 0 isClosed_range_twoLevelH0) ∧
      (∀ k : ℕ, 1 ≤ k →
        twoLevelH0 (pertWavefn twoLevelH0 twoLevelV twoLevelPsi0 0 isClosed_range_twoLevelH0 k) +
          twoLevelV (pertWavefn twoLevelH0 twoLevelV twoLevelPsi0 0
            isClosed_range_twoLevelH0 (k - 1)) =
        ∑ m ∈ Finset.range (k + 1),
          pertEnergy twoLevelH0 twoLevelV twoLevelPsi0 0 isClosed_range_twoLevelH0 m •
            pertWavefn twoLevelH0 twoLevelV twoLevelPsi0 0 isClosed_range_twoLevelH0 (k - m)) ∧
      pertEnergy twoLevelH0 twoLevelV twoLevelPsi0 0 isClosed_range_twoLevelH0 1 = 1 ∧
      pertWavefn twoLevelH0 twoLevelV twoLevelPsi0 0 isClosed_range_twoLevelH0 1 =
        -twoLevelPsi1 ∧
      pertEnergy twoLevelH0 twoLevelV twoLevelPsi0 0 isClosed_range_twoLevelH0 2 = -1 ∧
      pertWavefn twoLevelH0 twoLevelV twoLevelPsi0 0 isClosed_range_twoLevelH0 2 =
        (2 : ℂ) • twoLevelPsi1 ∧
      pertEnergy twoLevelH0 twoLevelV twoLevelPsi0 0 isClosed_range_twoLevelH0 3 = 2 ∧
      pertWavefn twoLevelH0 twoLevelV twoLevelPsi0 0 isClosed_range_twoLevelH0 3 =
        -(3 : ℂ) • twoLevelPsi1 :=
  ⟨isSelfAdjoint_twoLevelH0, isSelfAdjoint_twoLevelV, twoLevelH0_mul_twoLevelV_ne,
    norm_twoLevelPsi0, twoLevelH0_twoLevelPsi0, ker_twoLevelH0_eq_span,
    unperturbedMC_mem_eigensystemMCSet twoLevelH0 twoLevelH0_twoLevelPsi0,
    gaugeAction_ne_unperturbedMC_of_coupled twoLevelPsi0 twoLevelPsi1_ne_zero
      twoLevelH0_twoLevelPsi1,
    ⟨twistedCohomologyEquiv isSelfAdjoint_twoLevelH0 twoLevelPsi0_ne_zero
      twoLevelH0_twoLevelPsi0 ker_twoLevelH0_eq_span isClosed_range_twoLevelH0⟩,
    eigensystemHomotopy_anticomm isSelfAdjoint_twoLevelH0 norm_twoLevelPsi0
      twoLevelH0_twoLevelPsi0 ker_twoLevelH0_eq_span isClosed_range_twoLevelH0,
    isFormalPerturbedMC_pertCorrection isSelfAdjoint_twoLevelH0 twoLevelV norm_twoLevelPsi0
      twoLevelH0_twoLevelPsi0 ker_twoLevelH0_eq_span isClosed_range_twoLevelH0,
    fun _ hk ↦ rayleigh_schrodinger_order_eq isSelfAdjoint_twoLevelH0 twoLevelV norm_twoLevelPsi0
      twoLevelH0_twoLevelPsi0 ker_twoLevelH0_eq_span isClosed_range_twoLevelH0 hk,
    pertEnergy_twoLevel_one, pertWavefn_twoLevel_one, pertEnergy_twoLevel_two,
    pertWavefn_twoLevel_two, pertEnergy_twoLevel_three, pertWavefn_twoLevel_three⟩

end TwoLevelBenchmark

/-! ### 3. Concrete Infinite-Dimensional Quantum System on `lp (fun _ : ℕ ↦ ℂ) 2` -/

section InfiniteDimensionalBenchmark

/-- The Hilbert space `lp (fun _ : ℕ ↦ ℂ) 2` (`ℓ²(ℕ, ℂ)`) is genuinely infinite-dimensional
over `ℂ`. -/
theorem not_finiteDimensional_l2 : ¬ FiniteDimensional ℂ (lp (fun _ : ℕ ↦ ℂ) 2) := fun _ ↦
  TauCeti.not_isClosed_finiteSupportL2 ℂ
    (Submodule.isClosed_of_finiteDimensional (TauCeti.finiteSupportL2 ℂ))

/-- Ground-state unit vector `e₀ = lp.single 2 0 1` in `lp (fun _ : ℕ ↦ ℂ) 2`. -/
noncomputable def infDimPsi0 : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single 2 0 (1 : ℂ)
theorem infDimPsi0_def : infDimPsi0 = lp.single 2 0 (1 : ℂ) := by rfl

theorem infDimPsi0_ne_zero : infDimPsi0 ≠ 0 := fun h ↦ by
  simpa [infDimPsi0_def] using congrArg (fun x : lp (fun _ : ℕ ↦ ℂ) 2 ↦ x 0) h

@[simp] theorem norm_infDimPsi0 : ‖infDimPsi0‖ = 1 := by simp [infDimPsi0_def, lp.norm_single]

/-- First excited unit vector `e₁ = lp.single 2 1 1` in `lp (fun _ : ℕ ↦ ℂ) 2`. -/
noncomputable def infDimPsi1 : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single 2 1 (1 : ℂ)
theorem infDimPsi1_def : infDimPsi1 = lp.single 2 1 (1 : ℂ) := by rfl

theorem infDimPsi1_ne_zero : infDimPsi1 ≠ 0 := fun h ↦ by
  simpa [infDimPsi1_def] using congrArg (fun x : lp (fun _ : ℕ ↦ ℂ) 2 ↦ x 1) h

@[simp] theorem norm_infDimPsi1 : ‖infDimPsi1‖ = 1 := by simp [infDimPsi1_def, lp.norm_single]

@[simp] theorem inner_infDimPsi0_infDimPsi1 : ⟪infDimPsi0, infDimPsi1⟫_ℂ = 0 := by
  rw [infDimPsi0_def, infDimPsi1_def, lp.inner_single_left]; simp

private def infDimDiagScalar : ℕ → ℂ | 0 => 0 | _ + 1 => 1

private noncomputable def infDimDiag : ℓ^∞(ℕ, ℂ) :=
  ⟨infDimDiagScalar, memℓp_infty ⟨1, by rintro _ ⟨_ | _, rfl⟩ <;> simp [infDimDiagScalar]⟩⟩

/-- Unperturbed self-adjoint Hamiltonian on `lp (fun _ : ℕ ↦ ℂ) 2` projecting onto the
orthogonal complement of `span {infDimPsi0}` (`0 ↦ 0`, `n + 1 ↦ x (n + 1)`). -/
noncomputable def infDimH0 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  lp.diagonalCLM (p := 2) infDimDiag

@[simp] theorem infDimH0_apply_zero (x : lp (fun _ : ℕ ↦ ℂ) 2) : infDimH0 x 0 = 0 := by
  simp [infDimH0, infDimDiag, infDimDiagScalar]

@[simp] theorem infDimH0_apply_succ (x : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) :
    infDimH0 x (n + 1) = x (n + 1) := by
  simp [infDimH0, infDimDiag, infDimDiagScalar]

/-- Bounded self-adjoint perturbation on `lp (fun _ : ℕ ↦ ℂ) 2` coupling modes `0` and `1` via
`x ↦ (x 0 + x 1) • e₀ + (x 0 + 3 * x 1) • e₁`. -/
noncomputable def infDimV : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  (innerSL ℂ infDimPsi0 + innerSL ℂ infDimPsi1).smulRight infDimPsi0 +
    (innerSL ℂ infDimPsi0 + (3 : ℂ) • innerSL ℂ infDimPsi1).smulRight infDimPsi1

theorem infDimV_def :
    infDimV = (innerSL ℂ infDimPsi0 + innerSL ℂ infDimPsi1).smulRight infDimPsi0 +
      (innerSL ℂ infDimPsi0 + (3 : ℂ) • innerSL ℂ infDimPsi1).smulRight infDimPsi1 := by rfl

private lemma inner_infDimPsi0_apply (x : lp (fun _ : ℕ ↦ ℂ) 2) : ⟪infDimPsi0, x⟫_ℂ = x 0 := by
  rw [infDimPsi0_def, lp.inner_single_left]; simp

private lemma inner_infDimPsi1_apply (x : lp (fun _ : ℕ ↦ ℂ) 2) : ⟪infDimPsi1, x⟫_ℂ = x 1 := by
  rw [infDimPsi1_def, lp.inner_single_left]; simp

/-- Explicit expansion of `infDimV x` into finitely supported `lp.single` basis vectors. -/
theorem infDimV_apply_eq_single (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    infDimV x = lp.single 2 0 (x 0 + x 1) + lp.single 2 1 (x 0 + 3 * x 1) := by
  rw [infDimV_def]
  simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply, innerSL_apply_apply,
    inner_infDimPsi0_apply, inner_infDimPsi1_apply, smul_eq_mul]
  rw [infDimPsi0_def, infDimPsi1_def, ← lp.single_smul, ← lp.single_smul]; simp

@[simp] theorem infDimV_apply_zero (x : lp (fun _ : ℕ ↦ ℂ) 2) : infDimV x 0 = x 0 + x 1 := by
  rw [infDimV_apply_eq_single]; simp

@[simp] theorem infDimV_apply_one (x : lp (fun _ : ℕ ↦ ℂ) 2) : infDimV x 1 = x 0 + 3 * x 1 := by
  rw [infDimV_apply_eq_single]; simp

@[simp] theorem infDimV_apply_add_two (x : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) :
    infDimV x (n + 2) = 0 := by
  rw [infDimV_apply_eq_single]; simp [show n + 2 ≠ 1 by omega]

/-- `infDimH0` is bounded and self-adjoint on `lp (fun _ : ℕ ↦ ℂ) 2`. -/
theorem isSelfAdjoint_infDimH0 : IsSelfAdjoint infDimH0 := by
  rw [infDimH0, lp.isSelfAdjoint_diagonalCLM_iff]
  rintro (_ | _) <;> simp [infDimDiag, infDimDiagScalar]

/-- `infDimV` is bounded and self-adjoint on `lp (fun _ : ℕ ↦ ℂ) 2`. -/
theorem isSelfAdjoint_infDimV : IsSelfAdjoint infDimV := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]; intro x y
  simp only [ContinuousLinearMap.coe_coe]
  rw [infDimV_apply_eq_single x, infDimV_apply_eq_single y, inner_add_left, inner_add_right,
    lp.inner_single_left, lp.inner_single_left, lp.inner_single_right, lp.inner_single_right]
  simp only [RCLike.inner_apply, map_add, map_mul, map_ofNat]; ring

private lemma infDimH0_idempotent : infDimH0 ∘L infDimH0 = infDimH0 := by
  ext x (_ | n) <;> simp

theorem infDimH0_infDimPsi0_eq_zero : infDimH0 infDimPsi0 = 0 := by
  ext (_ | n) <;> simp [infDimPsi0_def]

/-- `infDimPsi0` is an eigenvector of `infDimH0` at eigenvalue `0`. -/
theorem infDimH0_infDimPsi0 : infDimH0 infDimPsi0 = (0 : ℂ) • infDimPsi0 := by
  rw [infDimH0_infDimPsi0_eq_zero, zero_smul]

/-- `infDimPsi1` is an eigenvector of `infDimH0` at eigenvalue `1`. -/
@[simp] theorem infDimH0_infDimPsi1 : infDimH0 infDimPsi1 = infDimPsi1 := by
  ext (_ | n) <;> simp [infDimPsi1_def]

@[simp] theorem infDimV_infDimPsi0 : infDimV infDimPsi0 = infDimPsi0 + infDimPsi1 := by
  rw [infDimV_apply_eq_single]; simp [infDimPsi0_def, infDimPsi1_def]

@[simp] theorem infDimV_infDimPsi1 : infDimV infDimPsi1 = infDimPsi0 + (3 : ℂ) • infDimPsi1 := by
  rw [infDimV_apply_eq_single, infDimPsi0_def, infDimPsi1_def, ← lp.single_smul]; simp

/-- `infDimH0` and `infDimV` do not commute on `lp (fun _ : ℕ ↦ ℂ) 2`. -/
theorem infDimH0_mul_infDimV_ne : infDimH0 * infDimV ≠ infDimV * infDimH0 :=
  mul_ne_comm_of_coupled infDimPsi1_ne_zero infDimH0_infDimPsi0_eq_zero
    infDimH0_infDimPsi1 infDimV_infDimPsi0

/-- The ground-state eigenspace `ker (infDimH0 - 0 • 1)` is spanned by `infDimPsi0`. -/
theorem ker_infDimH0_eq_span :
    (infDimH0 - (0 : ℂ) •
      (1 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)).ker =
      Submodule.span ℂ {infDimPsi0} := by
  ext x
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, sub_apply, smul_apply, zero_smul, sub_zero,
    Submodule.mem_span_singleton]
  refine ⟨fun hx ↦ ⟨x 0, ?_⟩, fun ⟨c, hc⟩ ↦ ?_⟩
  · ext (_ | n)
    · simp [infDimPsi0_def]
    · have hn := congrArg (fun y : lp (fun _ : ℕ ↦ ℂ) 2 ↦ y (n + 1)) hx
      simpa [infDimPsi0_def] using hn.symm
  · rw [← hc, map_smul, infDimH0_infDimPsi0_eq_zero, smul_zero]

/-- `infDimH0 - 0 • 1` has closed range in `lp (fun _ : ℕ ↦ ℂ) 2` via its spectral gap `1`. -/
theorem isClosed_range_infDimH0 :
    IsClosed ((infDimH0 - (0 : ℂ) •
      (1 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)).range :
        Set (lp (fun _ : ℕ ↦ ℂ) 2)) :=
  isClosed_range_of_idempotent infDimH0_idempotent

/-- Explicit Moore--Penrose Green operator `eigensystemGreen infDimH0 0 = infDimH0`. -/
@[simp] theorem eigensystemGreen_infDimH0 :
    eigensystemGreen infDimH0 0 isClosed_range_infDimH0 = infDimH0 :=
  eigensystemGreen_eq_self_of_idempotent isSelfAdjoint_infDimH0 infDimH0_idempotent
    isClosed_range_infDimH0

private lemma infDim_orders :
    pertEnergy infDimH0 infDimV infDimPsi0 0 isClosed_range_infDimH0 1 = 1 ∧
      pertWavefn infDimH0 infDimV infDimPsi0 0 isClosed_range_infDimH0 1 = -infDimPsi1 ∧
      pertEnergy infDimH0 infDimV infDimPsi0 0 isClosed_range_infDimH0 2 = -1 ∧
      pertWavefn infDimH0 infDimV infDimPsi0 0 isClosed_range_infDimH0 2 =
        (2 : ℂ) • infDimPsi1 ∧
      pertEnergy infDimH0 infDimV infDimPsi0 0 isClosed_range_infDimH0 3 = 2 ∧
      pertWavefn infDimH0 infDimV infDimPsi0 0 isClosed_range_infDimH0 3 =
        -(3 : ℂ) • infDimPsi1 :=
  coupled_orders_one_two_three isSelfAdjoint_infDimH0 infDimH0_idempotent
    isClosed_range_infDimH0 norm_infDimPsi0 inner_infDimPsi0_infDimPsi1
    infDimH0_infDimPsi0_eq_zero infDimH0_infDimPsi1
    infDimV_infDimPsi0 infDimV_infDimPsi1

/-- First-order perturbative energy `E^{(1)} = 1` on `lp (fun _ : ℕ ↦ ℂ) 2`. -/
@[simp] theorem pertEnergy_infDim_one :
    pertEnergy infDimH0 infDimV infDimPsi0 0 isClosed_range_infDimH0 1 = 1 := infDim_orders.1

/-- First-order perturbative wavefunction `ψ^{(1)} = -e₁` on `lp (fun _ : ℕ ↦ ℂ) 2`. -/
@[simp] theorem pertWavefn_infDim_one :
    pertWavefn infDimH0 infDimV infDimPsi0 0 isClosed_range_infDimH0 1 = -infDimPsi1 :=
  infDim_orders.2.1

/-- Second-order perturbative energy `E^{(2)} = -1` on `lp (fun _ : ℕ ↦ ℂ) 2`. -/
@[simp] theorem pertEnergy_infDim_two :
    pertEnergy infDimH0 infDimV infDimPsi0 0 isClosed_range_infDimH0 2 = -1 :=
  infDim_orders.2.2.1

/-- Second-order perturbative wavefunction `ψ^{(2)} = 2 • e₁` on `lp (fun _ : ℕ ↦ ℂ) 2`. -/
@[simp] theorem pertWavefn_infDim_two :
    pertWavefn infDimH0 infDimV infDimPsi0 0 isClosed_range_infDimH0 2 = (2 : ℂ) • infDimPsi1 :=
  infDim_orders.2.2.2.1

/-- Third-order perturbative energy `E^{(3)} = 2` on `lp (fun _ : ℕ ↦ ℂ) 2`. -/
@[simp] theorem pertEnergy_infDim_three :
    pertEnergy infDimH0 infDimV infDimPsi0 0 isClosed_range_infDimH0 3 = 2 :=
  infDim_orders.2.2.2.2.1

/-- Third-order perturbative wavefunction `ψ^{(3)} = -3 • e₁` on `lp (fun _ : ℕ ↦ ℂ) 2`. -/
@[simp] theorem pertWavefn_infDim_three :
    pertWavefn infDimH0 infDimV infDimPsi0 0 isClosed_range_infDimH0 3 = -(3 : ℂ) • infDimPsi1 :=
  infDim_orders.2.2.2.2.2

/-- The third-order wavefunction correction `ψ^{(3)}` is nonzero on `lp (fun _ : ℕ ↦ ℂ) 2`. -/
theorem pertWavefn_infDim_three_ne_zero :
    pertWavefn infDimH0 infDimV infDimPsi0 0 isClosed_range_infDimH0 3 ≠ 0 := by
  rw [pertWavefn_infDim_three]
  exact smul_ne_zero (by norm_num : -(3 : ℂ) ≠ 0) infDimPsi1_ne_zero

/-- Joint infinite-dimensional non-vacuity witness on `lp (fun _ : ℕ ↦ ℂ) 2` (`ℓ²(ℕ, ℂ)`),
establishing that all hypotheses and conclusions of the Maurer--Cartan gauge, twisted
cohomology, contracting homotopy, and Rayleigh--Schrödinger recurrence theorems hold
simultaneously on a genuine infinite-dimensional Hilbert space with non-commuting operators. -/
theorem exists_infiniteDimensional_perturbation_witness :
    ¬ FiniteDimensional ℂ (lp (fun _ : ℕ ↦ ℂ) 2) ∧
      ∃ (H₀ V : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)
        (ψ₀ : lp (fun _ : ℕ ↦ ℂ) 2) (hψ₀eig : H₀ ψ₀ = (0 : ℂ) • ψ₀)
        (hclosed : IsClosed ((H₀ - (0 : ℂ) •
          (1 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)).range :
            Set (lp (fun _ : ℕ ↦ ℂ) 2))),
        IsSelfAdjoint H₀ ∧
        IsSelfAdjoint V ∧
        H₀ * V ≠ V * H₀ ∧
        ‖ψ₀‖ = 1 ∧
        (H₀ - (0 : ℂ) • (1 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)).ker =
          Submodule.span ℂ {ψ₀} ∧
        unperturbedMC ψ₀ 0 ∈
          eigensystemMCSet (H₀ : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) ∧
        (∃ g : GaugeGroup (lp (fun _ : ℕ ↦ ℂ) 2),
          gaugeAction (H₀ : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) g
            (unperturbedMC ψ₀ 0) ∈
            eigensystemMCSet (H₀ : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) ∧
          gaugeAction (H₀ : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) g
            (unperturbedMC ψ₀ 0) ≠ unperturbedMC ψ₀ 0) ∧
        Nonempty ((isDGLieAlgebra_twistedDiff H₀ ψ₀ 0 hψ₀eig).Cohomology ≃ₗ[ℂ]
          (GhostAlg ⊗[ℂ] ↥(H₀ - (0 : ℂ) •
            (1 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)).ker)) ∧
        (twistedDiff H₀ ψ₀ 0).comp
            (eigensystemHomotopy
              (eigensystemGreen H₀ 0 hclosed :
                lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)
              (innerSL ℂ ψ₀ : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℂ] ℂ)) +
          (eigensystemHomotopy
            (eigensystemGreen H₀ 0 hclosed :
              lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)
            (innerSL ℂ ψ₀ : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℂ] ℂ)).comp
            (twistedDiff H₀ ψ₀ 0) =
          LinearMap.id - eigensystemCohomologyProj H₀ 0 ∧
        IsFormalPerturbedMC H₀ V (pertCorrection H₀ V ψ₀ 0 hclosed) ∧
        (∀ k : ℕ, 1 ≤ k →
          H₀ (pertWavefn H₀ V ψ₀ 0 hclosed k) + V (pertWavefn H₀ V ψ₀ 0 hclosed (k - 1)) =
          ∑ m ∈ Finset.range (k + 1),
            pertEnergy H₀ V ψ₀ 0 hclosed m • pertWavefn H₀ V ψ₀ 0 hclosed (k - m)) ∧
        pertEnergy H₀ V ψ₀ 0 hclosed 1 = 1 ∧
        pertEnergy H₀ V ψ₀ 0 hclosed 2 = -1 ∧
        pertEnergy H₀ V ψ₀ 0 hclosed 3 = 2 ∧
        pertWavefn H₀ V ψ₀ 0 hclosed 3 ≠ 0 := by
  have hMC := unperturbedMC_mem_eigensystemMCSet infDimH0 infDimH0_infDimPsi0
  refine ⟨not_finiteDimensional_l2, infDimH0, infDimV, infDimPsi0, infDimH0_infDimPsi0,
    isClosed_range_infDimH0, isSelfAdjoint_infDimH0, isSelfAdjoint_infDimV,
    infDimH0_mul_infDimV_ne, norm_infDimPsi0, ker_infDimH0_eq_span, hMC,
    ⟨realToGaugeHom ⟨infDimPsi1, 0⟩,
      gaugeAction_mem_eigensystemMCSet
        (infDimH0 : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)
        (realToGaugeHom ⟨infDimPsi1, 0⟩) hMC,
      gaugeAction_ne_unperturbedMC_of_coupled infDimPsi0 infDimPsi1_ne_zero
        infDimH0_infDimPsi1⟩,
    ⟨twistedCohomologyEquiv isSelfAdjoint_infDimH0 infDimPsi0_ne_zero
      infDimH0_infDimPsi0 ker_infDimH0_eq_span isClosed_range_infDimH0⟩,
    eigensystemHomotopy_anticomm isSelfAdjoint_infDimH0 norm_infDimPsi0
      infDimH0_infDimPsi0 ker_infDimH0_eq_span isClosed_range_infDimH0,
    isFormalPerturbedMC_pertCorrection isSelfAdjoint_infDimH0 infDimV norm_infDimPsi0
      infDimH0_infDimPsi0 ker_infDimH0_eq_span isClosed_range_infDimH0,
    fun _ hk ↦ rayleigh_schrodinger_order_eq isSelfAdjoint_infDimH0 infDimV norm_infDimPsi0
      infDimH0_infDimPsi0 ker_infDimH0_eq_span isClosed_range_infDimH0 hk,
    pertEnergy_infDim_one, pertEnergy_infDim_two, pertEnergy_infDim_three,
    pertWavefn_infDim_three_ne_zero⟩

end InfiniteDimensionalBenchmark

end Papers.arxiv_2401_17476
