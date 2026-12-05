module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luigi C Berselli, Stefanos Georgiadis,
   Athanasios E Tzavaras, "Absence of anomalous dissipation for weak solutions of the
   Maxwell–Stefan system", arXiv:2407.10134, https://arxiv.org/abs/2407.10134, DOI:
   https://doi.org/10.1088/1361-6544/ada7b8. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Algebraic System for Maxwell--Stefan Molar Fluxes

Formalizes the pointwise algebraic Maxwell--Stefan system relating molar fluxes, regularized fluxes
`mᵢ = √(cᵢ) uᵢ`, and driving forces `gᵢ` (`main.tex`,
`arXiv:2407.10134`). Avoids `D i i`, handles `n = 0, 1, ≥ 2` uniformly, and guards vanishing
`c i = 0`.

## Main declarations

* `Papers.«arxiv-2407.10134».IsBinaryDiffusionMatrix`,
  `Papers.«arxiv-2407.10134».maxwellStefanMatrix`,
  `Papers.«arxiv-2407.10134».IsMaxwellStefanFlux`,
  `Papers.«arxiv-2407.10134».IsClassicalMaxwellStefanFlux`,
  `Papers.«arxiv-2407.10134».isMaxwellStefanFlux_iff_classical`
* `Papers.«arxiv-2407.10134».maxwellStefanMatrix_quad_form`,
  `Papers.«arxiv-2407.10134».isMaxwellStefanFlux_dissipation_eq`,
  `Papers.«arxiv-2407.10134».sum_norm_sub_sq_eq_of_constraint`,
  `Papers.«arxiv-2407.10134».maxBinaryDiffusion`
* `Papers.«arxiv-2407.10134».sum_norm_sq_le_of_isMaxwellStefanFlux`,
  `Papers.«arxiv-2407.10134».norm_sq_le_of_isMaxwellStefanFlux`,
  `Papers.«arxiv-2407.10134».eq_of_isMaxwellStefanFlux`,
  `Papers.«arxiv-2407.10134».flux_eq_zero_of_conc_eq_zero`,
  `Papers.«arxiv-2407.10134».isMaxwellStefanFlux_ae_eq_velocity_dissipation`
* `Papers.«arxiv-2407.10134».binaryDiffusion_nonzero_flux_witness`

## Source correspondence (`main.tex`)

* `\label{sys}`, `\label{constr1}` — `IsClassicalMaxwellStefanFlux`,
  `isClassicalMaxwellStefanFlux_iff`, `IsClassicalMaxwellStefanFlux.eq`,
  `IsClassicalMaxwellStefanFlux.constraint`.
* `\label{alg-system}`, `\label{constr2}` — `maxwellStefanMatrix`,
  `IsMaxwellStefanFlux`, `isMaxwellStefanFlux_iff`,
  `IsMaxwellStefanFlux.eq`, `IsMaxwellStefanFlux.constraint`,
  `isMaxwellStefanFlux_iff_classical`.
* `\label{final}` — `maxwellStefanMatrix_quad_form`,
  `isMaxwellStefanFlux_dissipation_eq`, `sum_norm_sub_sq_eq_of_constraint`,
  `sum_norm_sq_le_of_isMaxwellStefanFlux`,
  `norm_sq_le_of_isMaxwellStefanFlux`, `eq_of_isMaxwellStefanFlux`,
  `flux_eq_zero_of_conc_eq_zero`,
  `isMaxwellStefanFlux_ae_eq_velocity_dissipation`.
-/

public section

noncomputable section

namespace Papers.arxiv_2407_10134

open scoped InnerProductSpace NNReal

/-! ### Binary diffusion matrix and Maxwell--Stefan matrix -/

section Matrix

variable {n : ℕ}

/-- Matrix `D : Fin n → Fin n → ℝ` with strictly positive, symmetric off-diagonal entries. -/
def IsBinaryDiffusionMatrix (D : Fin n → Fin n → ℝ) : Prop :=
  (∀ {i j : Fin n}, i ≠ j → 0 < D i j) ∧ (∀ {i j : Fin n}, i ≠ j → D i j = D j i)

/-- Unfolding equality for `IsBinaryDiffusionMatrix`. -/
theorem isBinaryDiffusionMatrix_def (D : Fin n → Fin n → ℝ) : IsBinaryDiffusionMatrix D =
    ((∀ {i j : Fin n}, i ≠ j → 0 < D i j) ∧ (∀ {i j : Fin n}, i ≠ j → D i j = D j i)) :=
  by rw [IsBinaryDiffusionMatrix]

/-- Characterization of `IsBinaryDiffusionMatrix`. -/
@[simp, grind =]
theorem isBinaryDiffusionMatrix_iff (D : Fin n → Fin n → ℝ) : IsBinaryDiffusionMatrix D ↔
    (∀ {i j : Fin n}, i ≠ j → 0 < D i j) ∧ (∀ {i j : Fin n}, i ≠ j → D i j = D j i) :=
  by rw [isBinaryDiffusionMatrix_def]

/-- Off-diagonal positivity of a binary diffusion matrix. -/
theorem IsBinaryDiffusionMatrix.pos {D : Fin n → Fin n → ℝ}
    (h : IsBinaryDiffusionMatrix D) {i j : Fin n} (hij : i ≠ j) : 0 < D i j :=
  ((isBinaryDiffusionMatrix_iff D).mp h).1 hij

/-- Off-diagonal symmetry of a binary diffusion matrix. -/
theorem IsBinaryDiffusionMatrix.symm {D : Fin n → Fin n → ℝ}
    (h : IsBinaryDiffusionMatrix D) {i j : Fin n} (hij : i ≠ j) : D i j = D j i :=
  ((isBinaryDiffusionMatrix_iff D).mp h).2 hij

/-- Symmetric `n × n` Maxwell--Stefan matrix `A(c)`; never evaluates diagonal `D i i`. -/
def maxwellStefanMatrix (D : Fin n → Fin n → ℝ) (c : Fin n → ℝ) (i j : Fin n) : ℝ :=
  if i = j then ∑ k ∈ Finset.univ.erase i, c k / D i k else -Real.sqrt (c i * c j) / D i j

/-- Unfolding equality for `maxwellStefanMatrix`. -/
theorem maxwellStefanMatrix_def (D : Fin n → Fin n → ℝ) (c : Fin n → ℝ) (i j : Fin n) :
    maxwellStefanMatrix D c i j = if i = j then ∑ k ∈ Finset.univ.erase i, c k / D i k
      else -Real.sqrt (c i * c j) / D i j := by rw [maxwellStefanMatrix]

/-- Diagonal evaluation of `maxwellStefanMatrix`. -/
@[simp]
theorem maxwellStefanMatrix_diag (D : Fin n → Fin n → ℝ) (c : Fin n → ℝ) (i : Fin n) :
    maxwellStefanMatrix D c i i = ∑ k ∈ Finset.univ.erase i, c k / D i k :=
  by simp [maxwellStefanMatrix_def]

/-- Off-diagonal evaluation of `maxwellStefanMatrix`. -/
theorem maxwellStefanMatrix_of_ne (D : Fin n → Fin n → ℝ) (c : Fin n → ℝ) {i j : Fin n}
    (hij : i ≠ j) : maxwellStefanMatrix D c i j = -Real.sqrt (c i * c j) / D i j :=
  by simp [maxwellStefanMatrix_def, hij]

/-- Off-diagonal evaluation of `maxwellStefanMatrix` for nonnegative concentrations. -/
theorem maxwellStefanMatrix_of_ne_nonneg (D : Fin n → Fin n → ℝ) {c : Fin n → ℝ}
    {i j : Fin n} (hij : i ≠ j) (hci : 0 ≤ c i) (hcj : 0 ≤ c j) :
    maxwellStefanMatrix D c i j = -(Real.sqrt (c i) * Real.sqrt (c j)) / D i j := by
  have hsqrt : Real.sqrt (c i * c j) = Real.sqrt (c i) * Real.sqrt (c j) :=
    (Real.sqrt_eq_iff_eq_sq (mul_nonneg hci hcj)
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mpr
      (by rw [mul_pow, Real.sq_sqrt hci, Real.sq_sqrt hcj])
  rw [maxwellStefanMatrix_of_ne D c hij, hsqrt]

/-- Symmetry of `maxwellStefanMatrix` for a binary diffusion matrix. -/
theorem maxwellStefanMatrix_symm {D : Fin n → Fin n → ℝ} (hD : IsBinaryDiffusionMatrix D)
    (c : Fin n → ℝ) (i j : Fin n) :
    maxwellStefanMatrix D c i j = maxwellStefanMatrix D c j i := by
  by_cases hij : i = j
  · subst hij; rfl
  · rw [maxwellStefanMatrix_of_ne D c hij, maxwellStefanMatrix_of_ne D c (Ne.symm hij),
      mul_comm (c i) (c j), hD.symm hij]

end Matrix

/-! ### Algebraic and classical Maxwell--Stefan flux systems -/

section FluxSystems

variable {n : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Algebraic Maxwell--Stefan system `-∑ j, A_{ij} m_j = 2 g_i` with `∑ i, √(c_i) • m_i = 0`. -/
def IsMaxwellStefanFlux (D : Fin n → Fin n → ℝ) (c : Fin n → ℝ) (g m : Fin n → E) : Prop :=
  (∀ i, -(∑ j, maxwellStefanMatrix D c i j • m j) = (2 : ℝ) • g i) ∧
    ∑ i, Real.sqrt (c i) • m i = 0

/-- Unfolding equality for `IsMaxwellStefanFlux`. -/
theorem isMaxwellStefanFlux_def (D : Fin n → Fin n → ℝ) (c : Fin n → ℝ) (g m : Fin n → E) :
    IsMaxwellStefanFlux D c g m = ((∀ i, -(∑ j, maxwellStefanMatrix D c i j • m j) = (2 : ℝ) • g i)
      ∧ ∑ i, Real.sqrt (c i) • m i = 0) := by rw [IsMaxwellStefanFlux]

/-- Logical equivalence characterization of `IsMaxwellStefanFlux`. -/
@[simp, grind =]
theorem isMaxwellStefanFlux_iff (D : Fin n → Fin n → ℝ) (c : Fin n → ℝ) (g m : Fin n → E) :
    IsMaxwellStefanFlux D c g m ↔ (∀ i, -(∑ j, maxwellStefanMatrix D c i j • m j) = (2 : ℝ) • g i)
      ∧ ∑ i, Real.sqrt (c i) • m i = 0 := by rw [isMaxwellStefanFlux_def]

/-- Componentwise algebraic equation satisfied by a Maxwell--Stefan flux. -/
theorem IsMaxwellStefanFlux.eq {D : Fin n → Fin n → ℝ} {c : Fin n → ℝ} {g m : Fin n → E}
    (h : IsMaxwellStefanFlux D c g m) (i : Fin n) :
    -(∑ j, maxwellStefanMatrix D c i j • m j) = (2 : ℝ) • g i :=
  ((isMaxwellStefanFlux_iff D c g m).mp h).1 i

/-- Mass-conservation constraint satisfied by a Maxwell--Stefan flux. -/
theorem IsMaxwellStefanFlux.constraint {D : Fin n → Fin n → ℝ} {c : Fin n → ℝ} {g m : Fin n → E}
    (h : IsMaxwellStefanFlux D c g m) : ∑ i, Real.sqrt (c i) • m i = 0 :=
  ((isMaxwellStefanFlux_iff D c g m).mp h).2

/-- Difference of two Maxwell--Stefan fluxes solves the system for the difference of forces. -/
theorem IsMaxwellStefanFlux.sub {D : Fin n → Fin n → ℝ} {c : Fin n → ℝ}
    {g₁ g₂ m₁ m₂ : Fin n → E} (h₁ : IsMaxwellStefanFlux D c g₁ m₁)
    (h₂ : IsMaxwellStefanFlux D c g₂ m₂) : IsMaxwellStefanFlux D c (g₁ - g₂) (m₁ - m₂) := by
  rw [isMaxwellStefanFlux_iff]
  refine ⟨fun i ↦ ?_, by simp [Pi.sub_apply, smul_sub, Finset.sum_sub_distrib,
    h₁.constraint, h₂.constraint]⟩
  rw [show -(∑ j, maxwellStefanMatrix D c i j • (m₁ - m₂) j) = -(∑ j,
      maxwellStefanMatrix D c i j • m₁ j) - -(∑ j, maxwellStefanMatrix D c i j • m₂ j) by
      simp only [Pi.sub_apply, smul_sub, Finset.sum_sub_distrib]; abel,
    h₁.eq i, h₂.eq i, Pi.sub_apply, smul_sub]

/-- Scalar multiple of a Maxwell--Stefan flux solves the system for the scaled driving force. -/
theorem IsMaxwellStefanFlux.smul {D : Fin n → Fin n → ℝ} {c : Fin n → ℝ} {g m : Fin n → E}
    (r : ℝ) (h : IsMaxwellStefanFlux D c g m) : IsMaxwellStefanFlux D c (r • g) (r • m) := by
  rw [isMaxwellStefanFlux_iff]; refine ⟨fun i ↦ ?_, ?_⟩
  · rw [show ∑ j, maxwellStefanMatrix D c i j • (r • m) j = r • ∑ j,
      maxwellStefanMatrix D c i j • m j by simp_rw [Pi.smul_apply, Finset.smul_sum,
        smul_comm _ r], ← smul_neg, h.eq i, Pi.smul_apply, smul_comm]
  · rw [show ∑ i, Real.sqrt (c i) • (r • m) i = r • ∑ i, Real.sqrt (c i) • m i by
      simp_rw [Pi.smul_apply, Finset.smul_sum, smul_comm _ r], h.constraint, smul_zero]

/-- The zero flux solves the homogeneous algebraic Maxwell--Stefan system. -/
theorem IsMaxwellStefanFlux.zero (D : Fin n → Fin n → ℝ) (c : Fin n → ℝ) :
    IsMaxwellStefanFlux D c (0 : Fin n → E) (0 : Fin n → E) := by simp

/-- Pushforward of a Maxwell--Stefan flux along an `ℝ`-linear map `f : E →ₗ[ℝ] F`. -/
theorem IsMaxwellStefanFlux.map {F : Type*} [AddCommGroup F] [Module ℝ F]
    {D : Fin n → Fin n → ℝ} {c : Fin n → ℝ} {g m : Fin n → E}
    (f : E →ₗ[ℝ] F) (h : IsMaxwellStefanFlux D c g m) :
    IsMaxwellStefanFlux D c (fun i ↦ f (g i)) (fun i ↦ f (m i)) := by
  rw [isMaxwellStefanFlux_iff]
  exact ⟨fun i ↦ by simpa only [map_neg, map_sum, map_smul] using congrArg f (h.eq i),
    by simpa only [map_sum, map_smul, map_zero] using congrArg f h.constraint⟩

/-- Classical molar-flux system `-∑ j ≠ i, (D i j)⁻¹ • (c j • J i - c i • J j) = g i` with
`∑ i, J i = 0`. -/
def IsClassicalMaxwellStefanFlux
    (D : Fin n → Fin n → ℝ) (c : Fin n → ℝ) (g J : Fin n → E) : Prop :=
  (∀ i, -(∑ j ∈ Finset.univ.erase i, (D i j)⁻¹ • (c j • J i - c i • J j)) = g i) ∧ ∑ i, J i = 0

/-- Unfolding equality for `IsClassicalMaxwellStefanFlux`. -/
theorem isClassicalMaxwellStefanFlux_def (D : Fin n → Fin n → ℝ) (c : Fin n → ℝ) (g J : Fin n → E) :
    IsClassicalMaxwellStefanFlux D c g J = ((∀ i, -(∑ j ∈ Finset.univ.erase i,
      (D i j)⁻¹ • (c j • J i - c i • J j)) = g i) ∧ ∑ i, J i = 0) :=
  by rw [IsClassicalMaxwellStefanFlux]

/-- Logical equivalence characterization of `IsClassicalMaxwellStefanFlux`. -/
@[simp, grind =]
theorem isClassicalMaxwellStefanFlux_iff (D : Fin n → Fin n → ℝ) (c : Fin n → ℝ) (g J : Fin n → E) :
    IsClassicalMaxwellStefanFlux D c g J ↔ (∀ i, -(∑ j ∈ Finset.univ.erase i,
      (D i j)⁻¹ • (c j • J i - c i • J j)) = g i) ∧ ∑ i, J i = 0 :=
  by rw [isClassicalMaxwellStefanFlux_def]

/-- Componentwise classical molar-flux equation. -/
theorem IsClassicalMaxwellStefanFlux.eq {D : Fin n → Fin n → ℝ} {c : Fin n → ℝ} {g J : Fin n → E}
    (h : IsClassicalMaxwellStefanFlux D c g J) (i : Fin n) :
    -(∑ j ∈ Finset.univ.erase i, (D i j)⁻¹ • (c j • J i - c i • J j)) = g i :=
  ((isClassicalMaxwellStefanFlux_iff D c g J).mp h).1 i

/-- Zero-sum constraint on classical molar fluxes. -/
theorem IsClassicalMaxwellStefanFlux.constraint {D : Fin n → Fin n → ℝ} {c : Fin n → ℝ}
    {g J : Fin n → E} (h : IsClassicalMaxwellStefanFlux D c g J) : ∑ i, J i = 0 :=
  ((isClassicalMaxwellStefanFlux_iff D c g J).mp h).2

/-- Equivalence between `IsMaxwellStefanFlux` and `IsClassicalMaxwellStefanFlux` when `0 < c i`. -/
theorem isMaxwellStefanFlux_iff_classical {D : Fin n → Fin n → ℝ} {c : Fin n → ℝ}
    (hc : ∀ i, 0 < c i) (g m : Fin n → E) :
    IsMaxwellStefanFlux D c g m ↔ IsClassicalMaxwellStefanFlux D c
      (fun i ↦ (2 * Real.sqrt (c i)) • g i) (fun i ↦ Real.sqrt (c i) • m i) := by
  have hsq : ∀ i, Real.sqrt (c i) * Real.sqrt (c i) = c i := fun i ↦ Real.mul_self_sqrt (hc i).le
  rw [isMaxwellStefanFlux_iff, isClassicalMaxwellStefanFlux_iff]
  refine and_congr (forall_congr' fun i ↦ ?_) Iff.rfl
  rw [← smul_right_inj (Real.sqrt_pos.mpr (hc i)).ne', smul_smul, mul_comm (Real.sqrt (c i)) 2,
    smul_neg, Finset.smul_sum, ← Finset.add_sum_erase Finset.univ
      (fun j ↦ Real.sqrt (c i) • (maxwellStefanMatrix D c i j • m j)) (Finset.mem_univ i)]
  have hdiag : Real.sqrt (c i) • (maxwellStefanMatrix D c i i • m i) =
      ∑ j ∈ Finset.univ.erase i, (D i j)⁻¹ • (c j • (Real.sqrt (c i) • m i)) := by
    rw [maxwellStefanMatrix_diag, smul_smul, Finset.mul_sum, Finset.sum_smul]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul, smul_smul, div_eq_inv_mul]; congr 1; ring
  have hoff : ∑ j ∈ Finset.univ.erase i, Real.sqrt (c i) • (maxwellStefanMatrix D c i j • m j) =
      -∑ j ∈ Finset.univ.erase i, (D i j)⁻¹ • (c i • (Real.sqrt (c j) • m j)) := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [maxwellStefanMatrix_of_ne_nonneg D (Finset.mem_erase.mp hj).1.symm (hc i).le (hc j).le,
      smul_smul, smul_smul, smul_smul, ← neg_smul]; congr 1
    calc Real.sqrt (c i) * (-(Real.sqrt (c i) * Real.sqrt (c j)) / D i j)
        = -((Real.sqrt (c i) * Real.sqrt (c i)) * Real.sqrt (c j) * (D i j)⁻¹) := by ring
      _ = -((D i j)⁻¹ * c i * Real.sqrt (c j)) := by rw [hsq i]; ring
  rw [hdiag, hoff, ← sub_eq_add_neg, ← Finset.sum_sub_distrib,
    Finset.sum_congr rfl fun j _ ↦ (smul_sub _ _ _).symm]

end FluxSystems

/-! ### Quadratic form and entropy dissipation identities -/

section Dissipation

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma norm_sqrt_smul_sub_sq {c : Fin n → ℝ} (hc : ∀ i, 0 ≤ c i) (m : Fin n → E)
    (i j : Fin n) : ‖Real.sqrt (c j) • m i - Real.sqrt (c i) • m j‖ ^ 2 = c j * ‖m i‖ ^ 2 +
      c i * ‖m j‖ ^ 2 - 2 * (Real.sqrt (c i) * Real.sqrt (c j) * ⟪m i, m j⟫_ℝ) := by
  rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow,
    sq_abs, sq_abs, Real.sq_sqrt (hc j), Real.sq_sqrt (hc i), real_inner_smul_left,
    real_inner_smul_right]; ring

/-- Quadratic-form identity for `maxwellStefanMatrix`. -/
theorem maxwellStefanMatrix_quad_form {D : Fin n → Fin n → ℝ} (hD : IsBinaryDiffusionMatrix D)
    {c : Fin n → ℝ} (hc : ∀ i, 0 ≤ c i) (m : Fin n → E) :
    ∑ i, ∑ j, maxwellStefanMatrix D c i j * ⟪m i, m j⟫_ℝ =
      (1 / 2 : ℝ) * ∑ i, ∑ j ∈ Finset.univ.erase i,
        (1 / D i j) * ‖Real.sqrt (c j) • m i - Real.sqrt (c i) • m j‖ ^ 2 := by
  have hswap : ∑ i, ∑ j ∈ Finset.univ.erase i, (1 / D i j) * c i * ‖m j‖ ^ 2 =
      ∑ i, ∑ j ∈ Finset.univ.erase i, (1 / D i j) * c j * ‖m i‖ ^ 2 := by
    have hr : ∀ f : Fin n → Fin n → ℝ,
        (∑ i, ∑ j ∈ Finset.univ.erase i, f i j) = ∑ i, ∑ j, if i = j then 0 else f i j :=
      fun f ↦ Finset.sum_congr rfl fun i _ ↦ by
        rw [← Finset.add_sum_erase Finset.univ (fun j ↦ if i = j then 0 else f i j)
          (Finset.mem_univ i)]
        simp only [ite_true, zero_add]
        exact Finset.sum_congr rfl fun j hj ↦ by simp [Ne.symm (Finset.mem_erase.mp hj).1]
    rw [hr, hr, Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hij : i = j
    · subst hij; simp
    · simp only [hij, Ne.symm hij, ↓reduceIte, hD.symm hij]
  have hLHS : ∑ i, ∑ j, maxwellStefanMatrix D c i j * ⟪m i, m j⟫_ℝ =
      ∑ i, ∑ j ∈ Finset.univ.erase i, (1 / D i j) * c j * ‖m i‖ ^ 2 -
        ∑ i, ∑ j ∈ Finset.univ.erase i,
          (1 / D i j) * Real.sqrt (c i) * Real.sqrt (c j) * ⟪m i, m j⟫_ℝ := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.add_sum_erase Finset.univ (fun j ↦ maxwellStefanMatrix D c i j * ⟪m i, m j⟫_ℝ)
      (Finset.mem_univ i), maxwellStefanMatrix_diag, real_inner_self_eq_norm_sq, Finset.sum_mul,
      show ∑ j ∈ Finset.univ.erase i, maxwellStefanMatrix D c i j * ⟪m i, m j⟫_ℝ = -∑ j ∈
        Finset.univ.erase i, (1 / D i j) * Real.sqrt (c i) * Real.sqrt (c j) * ⟪m i, m j⟫_ℝ by
        rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [maxwellStefanMatrix_of_ne_nonneg D (Finset.mem_erase.mp hj).1.symm (hc i) (hc j)]
        ring, ← sub_eq_add_neg]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [fun i j : Fin n ↦ show (1 / D i j) * ‖Real.sqrt (c j) • m i - Real.sqrt (c i) • m j‖ ^ 2
      = (1 / D i j) * c j * ‖m i‖ ^ 2 + (1 / D i j) * c i * ‖m j‖ ^ 2 -
        2 * ((1 / D i j) * Real.sqrt (c i) * Real.sqrt (c j) * ⟪m i, m j⟫_ℝ) by
      rw [norm_sqrt_smul_sub_sq hc m i j]; ring,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hswap, hLHS]; ring

/-- Energy-dissipation identity for an algebraic Maxwell--Stefan flux. -/
theorem isMaxwellStefanFlux_dissipation_eq
    {D : Fin n → Fin n → ℝ} (hD : IsBinaryDiffusionMatrix D)
    {c : Fin n → ℝ} (hc : ∀ i, 0 ≤ c i) {g m : Fin n → E} (hm : IsMaxwellStefanFlux D c g m) :
    -(2 : ℝ) * ∑ i, ⟪m i, g i⟫_ℝ = (1 / 2 : ℝ) * ∑ i, ∑ j ∈ Finset.univ.erase i,
      (1 / D i j) * ‖Real.sqrt (c j) • m i - Real.sqrt (c i) • m j‖ ^ 2 := by
  rw [← maxwellStefanMatrix_quad_form hD hc m, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi := congrArg (inner ℝ (m i)) (hm.eq i)
  rw [inner_neg_right, inner_sum, inner_smul_right] at hi; simp_rw [inner_smul_right] at hi
  linarith

/-- Orthogonal `L²` expansion on the simplex `0 ≤ c i`, `∑ i, c i = 1`. -/
theorem sum_norm_sub_sq_eq_of_constraint {c : Fin n → ℝ} (hc : ∀ i, 0 ≤ c i)
    (hsum : ∑ i, c i = 1) {m : Fin n → E} (hm : ∑ i, Real.sqrt (c i) • m i = 0) :
    ∑ i, ∑ j ∈ Finset.univ.erase i, ‖Real.sqrt (c j) • m i - Real.sqrt (c i) • m j‖ ^ 2 =
      2 * ∑ i, ‖m i‖ ^ 2 := by
  simp_rw [fun i : Fin n ↦ show ∑ j ∈ Finset.univ.erase i,
      ‖Real.sqrt (c j) • m i - Real.sqrt (c i) • m j‖ ^ 2 =
      ∑ j, ‖Real.sqrt (c j) • m i - Real.sqrt (c i) • m j‖ ^ 2 by
    rw [← Finset.add_sum_erase Finset.univ (fun j ↦ ‖Real.sqrt (c j) • m i -
      Real.sqrt (c i) • m j‖ ^ 2) (Finset.mem_univ i), sub_self, norm_zero, sq, mul_zero,
      zero_add],
    fun i j : Fin n ↦ show ‖Real.sqrt (c j) • m i - Real.sqrt (c i) • m j‖ ^ 2 =
      c j * ‖m i‖ ^ 2 + c i * ‖m j‖ ^ 2 - 2 * ⟪Real.sqrt (c i) • m i, Real.sqrt (c j) • m j⟫_ℝ by
      rw [norm_sqrt_smul_sub_sq hc m i j, real_inner_smul_left, real_inner_smul_right]; ring,
    Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [show (∑ i, ∑ j, c j * ‖m i‖ ^ 2) = ∑ i, ‖m i‖ ^ 2 by simp_rw [← Finset.sum_mul, hsum,
      one_mul],
    show (∑ i, ∑ j, c i * ‖m j‖ ^ 2) = ∑ i, ‖m i‖ ^ 2 by simp_rw [← Finset.mul_sum,
      ← Finset.sum_mul, hsum, one_mul],
    show (∑ i, ∑ j, 2 * ⟪Real.sqrt (c i) • m i, Real.sqrt (c j) • m j⟫_ℝ) = 0 by
      simp_rw [← Finset.mul_sum, ← inner_sum, hm, inner_zero_right, Finset.sum_const_zero,
        mul_zero],
    sub_zero, two_mul]

end Dissipation

/-! ### Maximum binary diffusion coefficient, `L²` coercivity, and uniqueness -/

section Bounds

/-- Maximum off-diagonal binary diffusion coefficient of `D` (`0` when `n ≤ 1`). -/
def maxBinaryDiffusion {n : ℕ} (D : Fin n → Fin n → ℝ) : ℝ :=
  (Finset.univ.sup (fun p : Fin n × Fin n ↦
    if p.1 ≠ p.2 then Real.toNNReal (D p.1 p.2) else 0) : ℝ≥0)

/-- Unfolding equality for `maxBinaryDiffusion`. -/
theorem maxBinaryDiffusion_def {n : ℕ} (D : Fin n → Fin n → ℝ) : maxBinaryDiffusion D =
    (Finset.univ.sup (fun p : Fin n × Fin n ↦
      if p.1 ≠ p.2 then Real.toNNReal (D p.1 p.2) else 0) : ℝ≥0) := by rw [maxBinaryDiffusion]

/-- Every off-diagonal entry `D i j` (`i ≠ j`) is bounded above by `maxBinaryDiffusion D`. -/
theorem le_maxBinaryDiffusion {n : ℕ} (D : Fin n → Fin n → ℝ) {i j : Fin n} (hij : i ≠ j) :
    D i j ≤ maxBinaryDiffusion D := by
  rw [maxBinaryDiffusion_def]; exact (Real.le_coe_toNNReal (D i j)).trans (NNReal.coe_le_coe.mpr
    (by simpa [hij] using Finset.le_sup (f := fun p : Fin n × Fin n ↦
      if p.1 ≠ p.2 then Real.toNNReal (D p.1 p.2) else 0) (Finset.mem_univ (i, j))))

/-- `maxBinaryDiffusion` is always nonnegative. -/
theorem maxBinaryDiffusion_nonneg {n : ℕ} (D : Fin n → Fin n → ℝ) :
    0 ≤ maxBinaryDiffusion D := by rw [maxBinaryDiffusion_def]; exact NNReal.coe_nonneg _

/-- For `2 ≤ n` and a binary diffusion matrix `D`, `maxBinaryDiffusion D` is strictly positive. -/
theorem maxBinaryDiffusion_pos {n : ℕ} (hn : 2 ≤ n) {D : Fin n → Fin n → ℝ}
    (hD : IsBinaryDiffusionMatrix D) : 0 < maxBinaryDiffusion D := by
  have hij : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ :=
    fun h ↦ by have hv := congrArg Fin.val h; simp at hv
  exact (hD.pos hij).trans_le (le_maxBinaryDiffusion D hij)

/-- Global `L²` coercivity bound on the simplex, uniform in `n : ℕ`. -/
theorem sum_norm_sq_le_of_isMaxwellStefanFlux
    {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {D : Fin n → Fin n → ℝ} (hD : IsBinaryDiffusionMatrix D)
    {c : Fin n → ℝ} (hc : ∀ i, 0 ≤ c i) (hsum : ∑ i, c i = 1)
    {g m : Fin n → E} (hm : IsMaxwellStefanFlux D c g m) :
    ∑ i, ‖m i‖ ^ 2 ≤ 4 * (maxBinaryDiffusion D) ^ 2 * ∑ i, ‖g i‖ ^ 2 := by
  set Dmax : ℝ := maxBinaryDiffusion D
  have hcoer : ∑ i, ‖m i‖ ^ 2 ≤ Dmax * (-(2 : ℝ) * ∑ i, ⟪m i, g i⟫_ℝ) := by
    rw [isMaxwellStefanFlux_dissipation_eq hD hc hm]
    have hnorm := sum_norm_sub_sq_eq_of_constraint hc hsum hm.constraint
    have hsum_le : ∑ i, ∑ j ∈ Finset.univ.erase i,
        ‖Real.sqrt (c j) • m i - Real.sqrt (c i) • m j‖ ^ 2 ≤ Dmax * ∑ i, ∑ j ∈ Finset.univ.erase i,
        (1 / D i j) * ‖Real.sqrt (c j) • m i - Real.sqrt (c i) • m j‖ ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j hj ↦ ?_
      have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
      have hle : D i j ≤ Dmax := le_maxBinaryDiffusion D hij
      calc ‖Real.sqrt (c j) • m i - Real.sqrt (c i) • m j‖ ^ 2
          = (D i j * (1 / D i j)) * ‖Real.sqrt (c j) • m i - Real.sqrt (c i) • m j‖ ^ 2 :=
            by rw [mul_one_div, div_self (hD.pos hij).ne', one_mul]
        _ ≤ (Dmax * (1 / D i j)) * ‖Real.sqrt (c j) • m i - Real.sqrt (c i) • m j‖ ^ 2 :=
            by gcongr; exact (div_pos one_pos (hD.pos hij)).le
        _ = Dmax * ((1 / D i j) * ‖Real.sqrt (c j) • m i - Real.sqrt (c i) • m j‖ ^ 2) := by ring
    linarith
  have hpair_le : -(2 : ℝ) * ∑ i, ⟪m i, g i⟫_ℝ ≤ 2 * ∑ i, ‖m i‖ * ‖g i‖ := by
    rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
    have hcs : -⟪m i, g i⟫_ℝ ≤ ‖m i‖ * ‖g i‖ := by
      rw [← inner_neg_right]; exact (real_inner_le_norm (m i) (-g i)).trans_eq (by rw [norm_neg])
    linarith
  have hquad : ∑ i, ‖m i‖ ^ 2 ≤ ∑ i, ((1 / 2 : ℝ) * ‖m i‖ ^ 2 + 2 * Dmax ^ 2 * ‖g i‖ ^ 2) :=
    calc ∑ i, ‖m i‖ ^ 2 ≤ Dmax * (-(2 : ℝ) * ∑ i, ⟪m i, g i⟫_ℝ) := hcoer
      _ ≤ Dmax * (2 * ∑ i, ‖m i‖ * ‖g i‖) :=
          mul_le_mul_of_nonneg_left hpair_le (maxBinaryDiffusion_nonneg D)
      _ = ∑ i, 2 * Dmax * ‖m i‖ * ‖g i‖ :=
          by rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ ∑ i, ((1 / 2 : ℝ) * ‖m i‖ ^ 2 + 2 * Dmax ^ 2 * ‖g i‖ ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ by nlinarith [sq_nonneg (‖m i‖ - 2 * Dmax * ‖g i‖)]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hquad; linarith

/-- Pointwise `L²` bound for a single component `m i` of a Maxwell--Stefan flux on the simplex. -/
theorem norm_sq_le_of_isMaxwellStefanFlux
    {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {D : Fin n → Fin n → ℝ} (hD : IsBinaryDiffusionMatrix D)
    {c : Fin n → ℝ} (hc : ∀ k, 0 ≤ c k) (hsum : ∑ k, c k = 1)
    {g m : Fin n → E} (hm : IsMaxwellStefanFlux D c g m) (i : Fin n) :
    ‖m i‖ ^ 2 ≤ 4 * (maxBinaryDiffusion D) ^ 2 * ∑ j, ‖g j‖ ^ 2 :=
  (Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖m j‖) (Finset.mem_univ i)).trans
    (sum_norm_sq_le_of_isMaxwellStefanFlux hD hc hsum hm)

/-- Uniqueness of solutions to the algebraic Maxwell--Stefan system on the simplex. -/
theorem eq_of_isMaxwellStefanFlux {n : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    {D : Fin n → Fin n → ℝ} (hD : IsBinaryDiffusionMatrix D)
    {c : Fin n → ℝ} (hc : ∀ i, 0 ≤ c i) (hsum : ∑ i, c i = 1) {g m₁ m₂ : Fin n → E}
    (h₁ : IsMaxwellStefanFlux D c g m₁) (h₂ : IsMaxwellStefanFlux D c g m₂) : m₁ = m₂ := by
  have hsub : IsMaxwellStefanFlux D c (0 : Fin n → E) (m₁ - m₂) :=
    by simpa only [sub_self] using h₁.sub h₂
  let b := Module.Basis.ofVectorSpace ℝ E; ext i; rw [← sub_eq_zero]
  refine b.ext_elem fun α ↦ ?_; rw [map_zero]
  have hscalar : IsMaxwellStefanFlux D c (0 : Fin n → ℝ) (fun k ↦ b.coord α ((m₁ - m₂) k)) := by
    have hm := hsub.map (b.coord α)
    rwa [show (fun i ↦ b.coord α ((0 : Fin n → E) i)) = 0 from funext fun _ ↦ map_zero _] at hm
  have hzero : ∑ k, ‖b.coord α ((m₁ - m₂) k)‖ ^ 2 ≤ 0 := by
    simpa only [Pi.zero_apply, norm_zero, sq, mul_zero, Finset.sum_const_zero] using
      sum_norm_sq_le_of_isMaxwellStefanFlux hD hc hsum hscalar
  have hi_le : ‖b.coord α ((m₁ - m₂) i)‖ ^ 2 ≤ 0 := (Finset.single_le_sum (fun k _ ↦
    sq_nonneg ‖b.coord α ((m₁ - m₂) k)‖) (Finset.mem_univ i)).trans hzero
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hi_le (sq_nonneg _)))

/-- On the simplex, if `c i = 0` and `g i = 0`, then `m i = 0`. -/
theorem flux_eq_zero_of_conc_eq_zero {n : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    {D : Fin n → Fin n → ℝ} (hD : IsBinaryDiffusionMatrix D)
    {c : Fin n → ℝ} (hc : ∀ k, 0 ≤ c k) (hsum : ∑ k, c k = 1) {g m : Fin n → E}
    (hm : IsMaxwellStefanFlux D c g m) {i : Fin n} (hci : c i = 0) (hgi : g i = 0) : m i = 0 := by
  have heq : ∑ j, maxwellStefanMatrix D c i j • m j = 0 :=
    by have h0 := hm.eq i; rw [hgi, smul_zero, neg_eq_zero] at h0; exact h0
  rw [← Finset.add_sum_erase Finset.univ (fun j ↦ maxwellStefanMatrix D c i j • m j)
    (Finset.mem_univ i), Finset.sum_eq_zero fun j hj ↦ by
      rw [maxwellStefanMatrix_of_ne D c (Finset.mem_erase.mp hj).1.symm, hci, zero_mul,
        Real.sqrt_zero, neg_zero, zero_div, zero_smul], add_zero] at heq
  have hdiag_pos : 0 < maxwellStefanMatrix D c i i := by
    rw [maxwellStefanMatrix_diag]
    have hsum_erase : ∑ k ∈ Finset.univ.erase i, c k = 1 :=
      by have hs := Finset.add_sum_erase Finset.univ c (Finset.mem_univ i)
         rw [hci, zero_add] at hs; exact hs.trans hsum
    obtain ⟨k₀, hk₀, hck₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hsum_erase.symm ▸ one_ne_zero)
    exact (div_pos (lt_of_le_of_ne (hc k₀) (Ne.symm hck₀))
      (hD.pos (Finset.mem_erase.mp hk₀).1.symm)).trans_le (Finset.single_le_sum (fun k hk ↦
        div_nonneg (hc k) (hD.pos (Finset.mem_erase.mp hk).1.symm).le) hk₀)
  exact (smul_eq_zero.mp heq).resolve_left hdiag_pos.ne'

/-- Rewrites the dissipation integrand in terms of diffusional velocities `u`. -/
theorem isMaxwellStefanFlux_ae_eq_velocity_dissipation
    {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Fin n → Fin n → ℝ} (hD : IsBinaryDiffusionMatrix D)
    {c : Fin n → ℝ} (hc : ∀ k, 0 ≤ c k) (hsum : ∑ k, c k = 1)
    {g m : Fin n → E} (hm : IsMaxwellStefanFlux D c g m)
    (hg : ∀ k, c k = 0 → g k = 0) {i j : Fin n} :
    let u : Fin n → E := fun k ↦ if c k = 0 then 0 else (Real.sqrt (c k))⁻¹ • m k
    (1 / D i j) * ‖Real.sqrt (c j) • m i - Real.sqrt (c i) • m j‖ ^ 2 =
      (c i * c j / D i j) * ‖u i - u j‖ ^ 2 := by
  intro u; by_cases hci : c i = 0
  · simp [hci, flux_eq_zero_of_conc_eq_zero hD hc hsum hm hci (hg i hci)]
  · by_cases hcj : c j = 0
    · simp [hcj, flux_eq_zero_of_conc_eq_zero hD hc hsum hm hcj (hg j hcj)]
    · have hsi : Real.sqrt (c i) ≠ 0 :=
        (Real.sqrt_pos.mpr (lt_of_le_of_ne (hc i) (Ne.symm hci))).ne'
      have hsj : Real.sqrt (c j) ≠ 0 :=
        (Real.sqrt_pos.mpr (lt_of_le_of_ne (hc j) (Ne.symm hcj))).ne'
      rw [show Real.sqrt (c j) • m i - Real.sqrt (c i) • m j =
          (Real.sqrt (c i) * Real.sqrt (c j)) • (u i - u j) by
          rw [← show Real.sqrt (c i) • u i = m i by simp [u, hci, smul_inv_smul₀ hsi],
            ← show Real.sqrt (c j) • u j = m j by simp [u, hcj, smul_inv_smul₀ hsj],
            smul_smul, smul_smul, smul_sub, mul_comm (Real.sqrt (c j))],
        norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_pow, Real.sq_sqrt (hc i),
        Real.sq_sqrt (hc j)]; ring

end Bounds

/-! ### Non-degenerate nonzero witness -/

section Witness

/-- Non-degenerate witness on `Fin 2` and `EuclideanSpace ℝ (Fin 3)` with nonzero `m` and
strictly positive dissipation. -/
theorem binaryDiffusion_nonzero_flux_witness :
    let D : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i = j then 0 else 1
    let c : Fin 2 → ℝ := ![1 / 4, 3 / 4]
    let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
    let g : Fin 2 → EuclideanSpace ℝ (Fin 3) := ![(-(Real.sqrt 3 / 2)) • e₀, (1 / 2 : ℝ) • e₀]
    let m : Fin 2 → EuclideanSpace ℝ (Fin 3) := ![Real.sqrt 3 • e₀, -e₀]
    IsBinaryDiffusionMatrix D ∧ (∀ i, 0 ≤ c i) ∧ ∑ i, c i = 1 ∧
      IsMaxwellStefanFlux D c g m ∧ m ≠ 0 ∧
      0 < ∑ i, ∑ j ∈ Finset.univ.erase i,
        (1 / D i j) * ‖Real.sqrt (c j) • m i - Real.sqrt (c i) • m j‖ ^ 2 := by
  intro D c e₀ g m
  have hsc0 : Real.sqrt (c 0) = 1 / 2 :=
    by rw [show c 0 = (1 / 2 : ℝ) ^ 2 by norm_num [c], Real.sqrt_sq (by norm_num)]
  have hsc1 : Real.sqrt (c 1) = Real.sqrt 3 / 2 := by
    rw [show c 1 = 3 * (1 / 2 : ℝ) ^ 2 by norm_num [c], Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]; ring
  have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have her0 : Finset.univ.erase (0 : Fin 2) = {1} := by decide
  have her1 : Finset.univ.erase (1 : Fin 2) = {0} := by decide
  refine ⟨⟨fun {i j} hij ↦ by simp [D, hij], fun {i j} hij ↦ by simp [D, hij, hij.symm]⟩,
    fun i ↦ by fin_cases i <;> norm_num [c], by rw [Fin.sum_univ_two]; norm_num [c], ?_, ?_, ?_⟩
  · rw [isMaxwellStefanFlux_iff]; refine ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i <;> dsimp
      · rw [Fin.sum_univ_two, maxwellStefanMatrix_diag, maxwellStefanMatrix_of_ne_nonneg D
          (by decide) (by norm_num [c]) (by norm_num [c]), her0, Finset.sum_singleton, hsc0, hsc1,
          show c 1 = 3 / 4 from rfl]
        simp only [D, g, m, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
        rw [smul_smul, ← neg_add, ← add_smul]; congr 1; rw [smul_smul]; congr 1; ring
      · rw [Fin.sum_univ_two, maxwellStefanMatrix_of_ne_nonneg D (by decide) (by norm_num [c])
          (by norm_num [c]), maxwellStefanMatrix_diag, her1, Finset.sum_singleton, hsc0, hsc1,
          show c 0 = 1 / 4 from rfl]
        simp only [D, g, m, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
        rw [smul_smul, ← add_smul, smul_smul]; congr 1; nlinarith [hsq3]
    · rw [Fin.sum_univ_two, hsc0, hsc1]
      simp only [m, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [smul_smul, smul_neg, ← sub_eq_add_neg, ← sub_smul,
        show (1 / 2 : ℝ) * Real.sqrt 3 - Real.sqrt 3 / 2 = 0 by ring, zero_smul]
  · intro h; have h1 : e₀ = 0 := by simpa [m] using congrFun h 1
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h1; simp [e₀] at h0
  · rw [Fin.sum_univ_two, her0, her1, Finset.sum_singleton, Finset.sum_singleton, hsc0, hsc1]
    simp only [D, m, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show (Real.sqrt 3 / 2) • (Real.sqrt 3 • e₀) - (1 / 2 : ℝ) • (-e₀) = (2 : ℝ) • e₀ by
        rw [smul_smul, smul_neg, sub_neg_eq_add, ← add_smul,
          show Real.sqrt 3 / 2 * Real.sqrt 3 + 1 / 2 = 2 by nlinarith [hsq3]],
      show (1 / 2 : ℝ) • (-e₀) - (Real.sqrt 3 / 2) • (Real.sqrt 3 • e₀) = (-2 : ℝ) • e₀ by
        rw [smul_neg, smul_smul, ← neg_smul, ← sub_smul]; congr 1; nlinarith [hsq3],
      norm_smul, norm_smul, EuclideanSpace.orthonormal_single.norm_eq_one 0]; norm_num

end Witness

end Papers.arxiv_2407_10134
