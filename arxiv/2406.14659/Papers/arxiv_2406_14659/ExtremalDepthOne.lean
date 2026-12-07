module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seewoo Lee, "Algebraic proof of modular
   form inequalities for optimal sphere packings", arXiv:2406.14659,
   https://arxiv.org/abs/2406.14659v4. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_14659.QuasiModularPosDefs

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula
import TauCeti.NumberTheory.ArithmeticFunction.Sigma.Series

/-!
# Extremal Quasimodular Forms and Kaneko–Koike Positivity in Depth `1`

Formalizes extremal and normalized extremal level-one quasimodular forms, proves dimension formulas
for `\QM_w^1` and `\QM_w^2` and unitriangular `q`-basis uniqueness on `\QM_w^s`, verifies `X_{4,2}`,
`X_{6,1}`, `X_{8,1}` and Lemma B.1, constructs the recursive depth-`1` family `X_w = X_{w,1}`, and
proves its ODEs, derivative recurrences, Remark 4.5 repair and `w = 12` counterexample, complete
positivity, uniqueness, and Table 1 Eisenstein formulas (`w = 6, 8, 10, 12, 14`).

## Main declarations

- `notMemLowerDepth`, `IsExtremalQuasiModular`, `IsNormalizedExtremalQuasiModular`,
  `qCoeffsLinearMap`, `qCoeffsLinearMap_injective_of_unitriangular`,
  `eq_zero_of_qExpansion_coeffs_eq_zero_of_unitriangular`,
  `eq_of_qExpansion_coeffs_eq_of_unitriangular`,
  `IsNormalizedExtremalQuasiModular.unique_of_unitriangular`, `finrank_modularForm_levelOne`,
  `finrank_quasiModularSubmodule_depth_one`, `finrank_quasiModularSubmodule_depth_two`,
  `eisensteinMonomialConstOne`.
- `X4_2`, `X6_1`, `X8_1`, `lem_lowpos`, `lem_auxidentity`, `serreDerivative_E2_mul`,
  `serreDerivative_E4_mul`, `serreDerivative_E6_mul`.
- `X_depth1`, `d1rec1`, `d1rec2`, `d1rec3`, `oded1serre`, `oded1`, `lem_kkd1`, `thm_kkd1`,
  `rem_kkd1eq2_corrected`, `rem_kkd1eq2_literal_false_at_twelve`, `rem_kkd1eq3`, `cor_kkd1`,
  `cor_kkd1_normalized`, `X_depth1_ten_eq`, `X_depth1_twelve_eq`, `X_depth1_fourteen_eq`.

## Source correspondence

- Sections 4.1–4.2, Appendix B.1, B.3, and Appendix C Table 1 (depth `1`) of `arXiv:2406.14659v4`.
- Remark 4.5, Eq. (40) (`main.tex` line 624) prints `7w / 12` instead of `7w / 72`
  (tacitly `w ≥ 12`): disproved at `w = 12` (`rem_kkd1eq2_literal_false_at_twelve`) and proved with
  `7w / 72` (`rem_kkd1eq2_corrected`).
-/

public section

open UpperHalfPlane hiding I σ
open Real Complex Filter Topology Asymptotics ArithmeticFunction Derivative
open scoped MatrixGroups ModularForm Manifold

namespace Papers.arxiv_2406_14659

private abbrev QM (w : ℤ) (s : ℕ) := ModularForm.quasiModularSubmodule ⊤ w s
private noncomputable abbrev E₂f : ℍ → ℂ := EisensteinSeries.E2
private noncomputable abbrev E₄f : ℍ → ℂ := ModularForm.E₄
private noncomputable abbrev E₆f : ℍ → ℂ := ModularForm.E₆

/-! ### 1. Extremal Quasimodular Definitions, Dimensions, and Unitriangular Uniqueness -/

/-- Strict depth condition `F ∉ \QM_w^{s - 1}` (vacuously `True` when `s = 0`). -/
@[nolint defsWithUnderscore]
def notMemLowerDepth (w : ℤ) (s : ℕ) (F : ℍ → ℂ) : Prop :=
  match s with | 0 => True | s' + 1 => F ∉ ModularForm.quasiModularSubmodule ⊤ w s'
theorem notMemLowerDepth_def (w : ℤ) (s : ℕ) (F : ℍ → ℂ) : notMemLowerDepth w s F =
    match s with | 0 => True | s' + 1 => F ∉ ModularForm.quasiModularSubmodule ⊤ w s' := (rfl)
@[simp] theorem notMemLowerDepth_zero (w : ℤ) (F : ℍ → ℂ) : notMemLowerDepth w 0 F := trivial
@[simp] theorem notMemLowerDepth_succ (w : ℤ) (s : ℕ) (F : ℍ → ℂ) :
    notMemLowerDepth w (s + 1) F ↔ F ∉ ModularForm.quasiModularSubmodule ⊤ w s := Iff.rfl

/-- Extremal quasimodular form `F ∈ \QM_w^s \setminus \QM_w^{s - 1}` vanishing to order `m - 1`. -/
@[nolint defsWithUnderscore]
def IsExtremalQuasiModular (w : ℤ) (s : ℕ) (F : ℍ → ℂ) : Prop :=
  F ∈ ModularForm.quasiModularSubmodule ⊤ w s ∧ notMemLowerDepth w s F ∧
    let m := Module.finrank ℂ (ModularForm.quasiModularSubmodule ⊤ w s)
    (∀ j < m - 1, (qExpansion 1 F).coeff j = 0) ∧ (qExpansion 1 F).coeff (m - 1) ≠ 0
theorem isExtremalQuasiModular_def (w : ℤ) (s : ℕ) (F : ℍ → ℂ) : IsExtremalQuasiModular w s F =
    (F ∈ ModularForm.quasiModularSubmodule ⊤ w s ∧ notMemLowerDepth w s F ∧
      let m := Module.finrank ℂ (ModularForm.quasiModularSubmodule ⊤ w s)
      (∀ j < m - 1, (qExpansion 1 F).coeff j = 0) ∧ (qExpansion 1 F).coeff (m - 1) ≠ 0) := (rfl)
@[simp, grind =] theorem isExtremalQuasiModular_iff {w : ℤ} {s : ℕ} {F : ℍ → ℂ} :
    IsExtremalQuasiModular w s F ↔ F ∈ ModularForm.quasiModularSubmodule ⊤ w s ∧
      notMemLowerDepth w s F ∧
      (∀ j < Module.finrank ℂ (ModularForm.quasiModularSubmodule ⊤ w s) - 1,
        (qExpansion 1 F).coeff j = 0) ∧
      (qExpansion 1 F).coeff
        (Module.finrank ℂ (ModularForm.quasiModularSubmodule ⊤ w s) - 1) ≠ 0 := Iff.rfl

/-- Normalized extremal quasimodular form (`(m - 1)`-st Fourier coefficient equal to `1`). -/
@[nolint defsWithUnderscore]
def IsNormalizedExtremalQuasiModular (w : ℤ) (s : ℕ) (F : ℍ → ℂ) : Prop :=
  IsExtremalQuasiModular w s F ∧
    (qExpansion 1 F).coeff (Module.finrank ℂ (ModularForm.quasiModularSubmodule ⊤ w s) - 1) = 1
theorem isNormalizedExtremalQuasiModular_def (w : ℤ) (s : ℕ) (F : ℍ → ℂ) :
    IsNormalizedExtremalQuasiModular w s F = (IsExtremalQuasiModular w s F ∧
      (qExpansion 1 F).coeff
        (Module.finrank ℂ (ModularForm.quasiModularSubmodule ⊤ w s) - 1) = 1) := (rfl)
@[simp, grind =] theorem isNormalizedExtremalQuasiModular_iff {w : ℤ} {s : ℕ} {F : ℍ → ℂ} :
    IsNormalizedExtremalQuasiModular w s F ↔ IsExtremalQuasiModular w s F ∧
      (qExpansion 1 F).coeff
        (Module.finrank ℂ (ModularForm.quasiModularSubmodule ⊤ w s) - 1) = 1 := Iff.rfl

private lemma qAnalytic {w : ℤ} {s : ℕ} {F : ℍ → ℂ} (hF : F ∈ QM w s) :
    AnalyticAt ℂ (cuspFunction 1 F) 0 :=
  analyticAt_cuspFunction_of_mem_quasiModularSubmodule (by trivial) hF
private lemma qCoeff_smul {w : ℤ} {s : ℕ} {F : ℍ → ℂ} (hF : F ∈ QM w s) (c : ℂ) (n : ℕ) :
    (qExpansion 1 (c • F)).coeff n = c * (qExpansion 1 F).coeff n := by
  rw [UpperHalfPlane.qExpansion_smul (qAnalytic hF), PowerSeries.coeff_smul, smul_eq_mul]
private lemma qCoeff_smul_sub {w₁ w₂ : ℤ} {s₁ s₂ : ℕ} {F G : ℍ → ℂ} (hF : F ∈ QM w₁ s₁)
    (hG : G ∈ QM w₂ s₂) (c : ℂ) (n : ℕ) : (qExpansion 1 (c • (F - G))).coeff n =
      c * ((qExpansion 1 F).coeff n - (qExpansion 1 G).coeff n) := by
  rw [smul_sub, UpperHalfPlane.qExpansion_sub (qAnalytic (Submodule.smul_mem _ c hF))
    (qAnalytic (Submodule.smul_mem _ c hG)), map_sub, qCoeff_smul hF, qCoeff_smul hG, mul_sub]
private lemma qCoeff_D {w : ℤ} {s : ℕ} {F : ℍ → ℂ} (hF : F ∈ QM w s) (n : ℕ) :
    (qExpansion 1 (D F)).coeff n = (n : ℂ) * (qExpansion 1 F).coeff n :=
  qExpansion_one_normalizedDerivOfComplex_coeff
    (periodic_one_of_mem_quasiModularSubmodule (by trivial) hF)
    (mdifferentiable_of_mem_quasiModularSubmodule hF)
    (isBoundedAtImInfty_of_mem_quasiModularSubmodule (by trivial) hF) n
private lemma qCoeff_serre {w : ℤ} {s : ℕ} {F : ℍ → ℂ} (hF : F ∈ QM w s) (k : ℂ) (n : ℕ) :
    (qExpansion 1 (serreDerivative k F)).coeff n = ((n : ℂ) - k / 12) * (qExpansion 1 F).coeff n +
      2 * k * ∑ m ∈ Finset.Icc 1 n, (sigma 1 m : ℂ) * (qExpansion 1 F).coeff (n - m) :=
  qExpansion_one_serreDerivative_coeff (periodic_one_of_mem_quasiModularSubmodule (by trivial) hF)
    (mdifferentiable_of_mem_quasiModularSubmodule hF)
    (isBoundedAtImInfty_of_mem_quasiModularSubmodule (by trivial) hF) k n

/-- `ℂ`-linear evaluation map extracting the first `n` `q`-expansion coefficients on `\QM_w^s`. -/
@[nolint defsWithUnderscore]
noncomputable def qCoeffsLinearMap (w : ℤ) (s n : ℕ) :
    ModularForm.quasiModularSubmodule ⊤ w s →ₗ[ℂ] (Fin n → ℂ) where
  toFun f i := (qExpansion 1 (f : ℍ → ℂ)).coeff i
  map_add' f g := by
    ext i; change (qExpansion 1 ((f : ℍ → ℂ) + (g : ℍ → ℂ))).coeff i = _
    rw [UpperHalfPlane.qExpansion_add (qAnalytic f.2) (qAnalytic g.2), map_add, Pi.add_apply]
  map_smul' c f := by ext i; exact qCoeff_smul f.2 c i
theorem qCoeffsLinearMap_def (w : ℤ) (s n : ℕ) (f : ModularForm.quasiModularSubmodule ⊤ w s) :
    qCoeffsLinearMap w s n f = fun i : Fin n ↦ (qExpansion 1 (f : ℍ → ℂ)).coeff i := (rfl)
@[simp] theorem qCoeffsLinearMap_apply (w : ℤ) (s n : ℕ)
    (f : ModularForm.quasiModularSubmodule ⊤ w s) (i : Fin n) :
    qCoeffsLinearMap w s n f i = (qExpansion 1 (f : ℍ → ℂ)).coeff i := (rfl)

private lemma linearIndependent_of_upperTriangular {m : ℕ} {v : Fin m → Fin m → ℂ}
    (hlt : ∀ i j : Fin m, j < i → v i j = 0) (hdiag : ∀ i : Fin m, v i i ≠ 0) :
    LinearIndependent ℂ v := by
  rw [Fintype.linearIndependent_iff]; intro c hc i
  suffices ∀ n : ℕ, ∀ j : Fin m, (j : ℕ) = n → c j = 0 from this i i rfl
  intro n; induction n using Nat.strong_induction_on with | ind n ih =>
    rintro j rfl; have hj : (∑ k : Fin m, c k • v k) j = 0 := by rw [hc, Pi.zero_apply]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hj
    rw [Finset.sum_eq_single j] at hj
    · exact (mul_eq_zero.mp hj).resolve_right (hdiag j)
    · intro k _ hkj; rcases lt_or_gt_of_ne hkj with h | h
      · rw [ih k h k rfl, zero_mul]
      · rw [hlt k j h, mul_zero]
    · simp

/-- Injectivity of `qCoeffsLinearMap w s m` given an upper-triangular `q`-basis of `\QM_w^s`. -/
theorem qCoeffsLinearMap_injective_of_unitriangular {w : ℤ} {s m : ℕ}
    (hm : Module.finrank ℂ (ModularForm.quasiModularSubmodule ⊤ w s) = m) {B : Fin m → (ℍ → ℂ)}
    (hB_mem : ∀ i : Fin m, B i ∈ ModularForm.quasiModularSubmodule ⊤ w s)
    (hB_lt : ∀ i j : Fin m, j < i → (qExpansion 1 (B i)).coeff j = 0)
    (hB_diag : ∀ i : Fin m, (qExpansion 1 (B i)).coeff i ≠ 0) :
    Function.Injective (qCoeffsLinearMap w s m) := by
  let b : Fin m → QM w s := fun i ↦ ⟨B i, hB_mem i⟩
  let v : Fin m → Fin m → ℂ := fun i ↦ qCoeffsLinearMap w s m (b i)
  have hv_li : LinearIndependent ℂ v := linearIndependent_of_upperTriangular hB_lt hB_diag
  let bas := basisOfLinearIndependentOfCardEqFinrank' b
    (LinearIndependent.of_comp (qCoeffsLinearMap w s m) hv_li) (by simp [hm])
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro x hx
  rw [LinearMap.mem_ker, ← bas.sum_repr x, map_sum] at hx
  have hsum : ∑ i : Fin m, bas.repr x i • v i = 0 := by
    simpa [v, bas, coe_basisOfLinearIndependentOfCardEqFinrank'] using hx
  have hrepr := Fintype.linearIndependent_iff.mp hv_li _ hsum
  rw [← bas.sum_repr x]; exact Finset.sum_eq_zero fun i _ ↦ by rw [hrepr i, zero_smul]
/-- Vanishing of `F ∈ \QM_w^s` from vanishing of its first `m` `q`-coefficients. -/
theorem eq_zero_of_qExpansion_coeffs_eq_zero_of_unitriangular {w : ℤ} {s m : ℕ}
    (hm : Module.finrank ℂ (ModularForm.quasiModularSubmodule ⊤ w s) = m) {B : Fin m → (ℍ → ℂ)}
    (hB_mem : ∀ i : Fin m, B i ∈ ModularForm.quasiModularSubmodule ⊤ w s)
    (hB_lt : ∀ i j : Fin m, j < i → (qExpansion 1 (B i)).coeff j = 0)
    (hB_diag : ∀ i : Fin m, (qExpansion 1 (B i)).coeff i ≠ 0) {F : ℍ → ℂ}
    (hF : F ∈ ModularForm.quasiModularSubmodule ⊤ w s)
    (hvan : ∀ j < m, (qExpansion 1 F).coeff j = 0) : F = 0 := by
  have hinj := qCoeffsLinearMap_injective_of_unitriangular hm hB_mem hB_lt hB_diag
  exact congrArg Subtype.val (@hinj ⟨F, hF⟩ 0 (by ext ⟨j, hj⟩; simp [hvan j hj, qExpansion_zero]))
/-- Equality in `\QM_w^s` from matching first `m` `q`-coefficients. -/
theorem eq_of_qExpansion_coeffs_eq_of_unitriangular {w : ℤ} {s m : ℕ}
    (hm : Module.finrank ℂ (ModularForm.quasiModularSubmodule ⊤ w s) = m) {B : Fin m → (ℍ → ℂ)}
    (hB_mem : ∀ i : Fin m, B i ∈ ModularForm.quasiModularSubmodule ⊤ w s)
    (hB_lt : ∀ i j : Fin m, j < i → (qExpansion 1 (B i)).coeff j = 0)
    (hB_diag : ∀ i : Fin m, (qExpansion 1 (B i)).coeff i ≠ 0) {F₁ F₂ : ℍ → ℂ}
    (hF₁ : F₁ ∈ ModularForm.quasiModularSubmodule ⊤ w s)
    (hF₂ : F₂ ∈ ModularForm.quasiModularSubmodule ⊤ w s)
    (heq : ∀ j < m, (qExpansion 1 F₁).coeff j = (qExpansion 1 F₂).coeff j) : F₁ = F₂ := by
  rw [← sub_eq_zero]; refine eq_zero_of_qExpansion_coeffs_eq_zero_of_unitriangular hm hB_mem hB_lt
    hB_diag (Submodule.sub_mem _ hF₁ hF₂) fun j hj ↦ ?_
  rw [UpperHalfPlane.qExpansion_sub (qAnalytic hF₁) (qAnalytic hF₂), map_sub, heq j hj, sub_self]
/-- Uniqueness of normalized extremal quasimodular forms in `\QM_w^s`. -/
theorem IsNormalizedExtremalQuasiModular.unique_of_unitriangular {w : ℤ} {s m : ℕ}
    (hm : Module.finrank ℂ (ModularForm.quasiModularSubmodule ⊤ w s) = m) {B : Fin m → (ℍ → ℂ)}
    (hB_mem : ∀ i : Fin m, B i ∈ ModularForm.quasiModularSubmodule ⊤ w s)
    (hB_lt : ∀ i j : Fin m, j < i → (qExpansion 1 (B i)).coeff j = 0)
    (hB_diag : ∀ i : Fin m, (qExpansion 1 (B i)).coeff i ≠ 0) {F₁ F₂ : ℍ → ℂ}
    (h₁ : IsNormalizedExtremalQuasiModular w s F₁)
    (h₂ : IsNormalizedExtremalQuasiModular w s F₂) : F₁ = F₂ := by
  rcases m with _ | m'
  · have hF₁0 : F₁ = 0 := (Submodule.mem_bot ℂ).mp (Submodule.finrank_eq_zero.mp hm ▸ h₁.1.1)
    have hc := h₁.2; rw [hm, hF₁0, UpperHalfPlane.qExpansion_zero] at hc; simp at hc
  · refine eq_of_qExpansion_coeffs_eq_of_unitriangular hm hB_mem hB_lt hB_diag h₁.1.1 h₂.1.1
      fun j hj ↦ ?_
    have h₁v := h₁.1.2.2.1; have h₂v := h₂.1.2.2.1; have h₁n := h₁.2; have h₂n := h₂.2
    rw [hm] at h₁v h₂v h₁n h₂n; rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | rfl
    · rw [h₁v j hlt, h₂v j hlt]
    · simpa using h₁n.trans h₂n.symm

/-- Finite-dimensional `ℂ`-dimension of level-one modular forms of even weight `k : ℕ`. -/
theorem finrank_modularForm_levelOne (k : ℕ) (hk : Even k) :
    Module.finrank ℂ (ModularForm 𝒮ℒ k) = if k % 12 = 2 then k / 12 else k / 12 + 1 :=
  Module.finrank_eq_of_rank_eq (ModularForm.dimension_level_one k hk)
private lemma finrank_modularForm_map_top_eq {k : ℤ} {n : ℕ} (hk : k = n) (hn : Even n) :
    Module.finrank ℂ (ModularForm ((⊤ : Subgroup SL(2, ℤ)).map
      (Matrix.SpecialLinearGroup.mapGL ℝ)) k) = if n % 12 = 2 then n / 12 else n / 12 + 1 :=
  ({ toFun := fun f ↦ f.mcast hk (MonoidHom.range_eq_map _)
     invFun := fun f ↦ f.mcast hk.symm (MonoidHom.range_eq_map _).symm
     left_inv := fun _ ↦ by ext; rfl, right_inv := fun _ ↦ by ext; rfl
     map_add' := fun _ _ ↦ by ext; rfl, map_smul' := fun _ _ ↦ by ext; rfl } :
    ModularForm ((⊤ : Subgroup SL(2, ℤ)).map (Matrix.SpecialLinearGroup.mapGL ℝ)) k ≃ₗ[ℂ]
      ModularForm 𝒮ℒ n).finrank_eq.trans (finrank_modularForm_levelOne n hn)
/-- Dimension formula `\dim_ℂ \QM_w^1 = w / 6 + 1` for even weights `w ≥ 6`. -/
theorem finrank_quasiModularSubmodule_depth_one {w : ℕ} (hw_even : Even w) (hw : 6 ≤ w) :
    Module.finrank ℂ (ModularForm.quasiModularSubmodule ⊤ w 1) = w / 6 + 1 := by
  obtain ⟨r, rfl⟩ := hw_even; rw [ModularForm.finrank_quasiModularSubmodule, Fin.sum_univ_two,
    finrank_modularForm_map_top_eq (n := r + r) (by simp) ⟨r, rfl⟩,
    finrank_modularForm_map_top_eq (n := r + r - 2)
      (by simp only [Fin.val_one, Int.natCast_one, mul_one]; omega) ⟨r - 1, by omega⟩]
  split_ifs <;> omega
/-- Dimension formula `\dim_ℂ \QM_w^2 = w / 4 + 1` for even weights `w ≥ 4`. -/
theorem finrank_quasiModularSubmodule_depth_two {w : ℕ} (hw_even : Even w) (hw : 4 ≤ w) :
    Module.finrank ℂ (ModularForm.quasiModularSubmodule ⊤ w 2) = w / 4 + 1 := by
  obtain ⟨r, rfl⟩ := hw_even; rw [ModularForm.finrank_quasiModularSubmodule, Fin.sum_univ_three,
    finrank_modularForm_map_top_eq (n := r + r) (by simp) ⟨r, rfl⟩,
    finrank_modularForm_map_top_eq (n := r + r - 2)
      (by simp only [Fin.val_one, Int.natCast_one, mul_one]; omega) ⟨r - 1, by omega⟩,
    finrank_modularForm_map_top_eq (n := r + r - 4)
      (by simp only [Fin.val_two]; push_cast; omega) ⟨r - 2, by omega⟩]
  split_ifs <;> omega

private lemma E4_mdiff : MDiff E₄f := ModularForm.E₄.holo'
private lemma E6_mdiff : MDiff E₆f := ModularForm.E₆.holo'
private lemma E4_mem : E₄f ∈ QM 4 0 := ModularForm.mem_quasiModularSubmodule_zero_iff.mpr
  ⟨ModularForm.E₄.mcast rfl (MonoidHom.range_eq_map _).symm, rfl⟩
private lemma E6_mem : E₆f ∈ QM 6 0 := ModularForm.mem_quasiModularSubmodule_zero_iff.mpr
  ⟨ModularForm.E₆.mcast rfl (MonoidHom.range_eq_map _).symm, rfl⟩
private lemma one_mem : (1 : ℍ → ℂ) ∈ QM 0 0 := ModularForm.mem_quasiModularSubmodule_zero_iff.mpr
  ⟨(1 : ModularForm 𝒮ℒ 0).mcast rfl (MonoidHom.range_eq_map _).symm, ModularForm.one_coe_eq_one⟩
private lemma qExpansion_E4_coeff_zero : (qExpansion 1 E₄f).coeff 0 = 1 := by
  rw [TauCeti.ModularForm.qExpansion_E₄_eq]; simp only [map_add, map_mul, map_one, map_ofNat,
    PowerSeries.coeff_one, PowerSeries.coeff_ofNat_mul, PowerSeries.coeff_map,
    TauCeti.coeff_divisorSumSeries]; simp
private lemma qExpansion_E6_coeff_zero : (qExpansion 1 E₆f).coeff 0 = 1 := by
  rw [TauCeti.ModularForm.qExpansion_E₆_eq]; simp only [map_sub, map_mul, map_one, map_ofNat,
    PowerSeries.coeff_one, PowerSeries.coeff_ofNat_mul, PowerSeries.coeff_map,
    TauCeti.coeff_divisorSumSeries]; simp
private lemma pow_mem_and_coeff_zero {k : ℤ} {F : ℍ → ℂ} (hF : F ∈ QM k 0)
    (hc : (qExpansion 1 F).coeff 0 = 1) (n : ℕ) :
    F ^ n ∈ QM (n * k) 0 ∧ (qExpansion 1 (F ^ n)).coeff 0 = 1 := by
  induction n with
  | zero =>
    have hmul := congrArg (PowerSeries.coeff 0)
      (UpperHalfPlane.qExpansion_mul (qAnalytic one_mem) (qAnalytic E4_mem))
    exact ⟨by simpa using one_mem, by simpa [pow_zero, PowerSeries.coeff_mul,
      Finset.Nat.antidiagonal_zero, qExpansion_E4_coeff_zero] using hmul.symm⟩
  | succ n ih =>
    refine ⟨by rw [pow_succ, show ((n + 1 : ℕ) : ℤ) * k = (n : ℤ) * k + k by push_cast; ring]
               simpa using ModularForm.mul_mem_quasiModularSubmodule ih.1 hF, ?_⟩
    rw [pow_succ, UpperHalfPlane.qExpansion_mul (qAnalytic ih.1) (qAnalytic hF),
      PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton, ih.2, hc, mul_one]

/-- Level-one Eisenstein monomial of even weight `k ≠ 2` with constant Fourier coefficient `1`. -/
@[nolint defsWithUnderscore]
noncomputable def eisensteinMonomialConstOne (k : ℕ) : ℍ → ℂ :=
  if k % 4 = 0 then (ModularForm.E₄ : ℍ → ℂ) ^ (k / 4)
  else if 6 ≤ k ∧ k % 4 = 2 then
    (ModularForm.E₆ : ℍ → ℂ) * (ModularForm.E₄ : ℍ → ℂ) ^ ((k - 6) / 4) else 0
theorem eisensteinMonomialConstOne_def (k : ℕ) : eisensteinMonomialConstOne k =
    if k % 4 = 0 then (ModularForm.E₄ : ℍ → ℂ) ^ (k / 4)
    else if 6 ≤ k ∧ k % 4 = 2 then
      (ModularForm.E₆ : ℍ → ℂ) * (ModularForm.E₄ : ℍ → ℂ) ^ ((k - 6) / 4) else 0 := (rfl)
/-- Membership in `\QM_k^0` and unit constant term for `eisensteinMonomialConstOne k`. -/
theorem eisensteinMonomialConstOne_mem_and_coeff_zero {k : ℕ} (hk : Even k) (hk2 : k ≠ 2) :
    eisensteinMonomialConstOne k ∈ ModularForm.quasiModularSubmodule ⊤ k 0 ∧
      (qExpansion 1 (eisensteinMonomialConstOne k)).coeff 0 = 1 := by
  obtain ⟨r, rfl⟩ := hk; rw [eisensteinMonomialConstOne_def]
  have hp := pow_mem_and_coeff_zero E4_mem qExpansion_E4_coeff_zero
  by_cases h4 : (r + r) % 4 = 0
  · simp only [h4, ↓reduceIte]
    exact ⟨(show (((r + r) / 4 : ℕ) : ℤ) * 4 = ((r + r : ℕ) : ℤ) by omega) ▸ (hp _).1, (hp _).2⟩
  · simp only [show 6 ≤ r + r by omega, show (r + r) % 4 = 2 by omega, and_self, ↓reduceIte,
      show ¬ (2 = 0) by decide]
    obtain ⟨hpow, hc_pow⟩ := hp ((r + r - 6) / 4)
    refine ⟨(show (6 : ℤ) + (((r + r - 6) / 4 : ℕ) : ℤ) * 4 = ((r + r : ℕ) : ℤ) by omega) ▸
      ModularForm.mul_mem_quasiModularSubmodule E6_mem hpow, ?_⟩
    rw [UpperHalfPlane.qExpansion_mul (qAnalytic E6_mem) (qAnalytic hpow), PowerSeries.coeff_mul,
      Finset.Nat.antidiagonal_zero, Finset.sum_singleton, qExpansion_E6_coeff_zero, hc_pow, one_mul]
private lemma notMem_QM_zero_of_vanish {k : ℕ} {F : ℍ → ℂ}
    (hvan : ∀ j ≤ k / 12, (qExpansion 1 F).coeff j = 0) {m : ℕ}
    (hm : (qExpansion 1 F).coeff m ≠ 0) : F ∉ QM k 0 := by
  intro hmem; obtain ⟨g, rfl⟩ := ModularForm.mem_quasiModularSubmodule_zero_iff.mp hmem
  let f : ModularForm 𝒮ℒ k := g.mcast rfl (MonoidHom.range_eq_map _)
  have hf0 : f = 0 := ModularForm.sturm_bound_levelOne_nat (lt_of_lt_of_le
    (ENat.natCast_lt_natCast.mpr (Nat.lt_succ_self (k / 12)))
    (PowerSeries.nat_le_order _ (k / 12 + 1) fun j hj ↦ hvan j (Nat.le_of_lt_succ hj)))
  exact hm (by change (qExpansion 1 (f : ℍ → ℂ)).coeff m = 0; simp [hf0, qExpansion_zero])

/-! ### 2. Low-Weight Extremal Forms (Lemma 4.1) and Quadratic Discriminant Identity -/

/-- Normalized weight-`4`, depth-`2` extremal quasimodular form `X_{4, 2} = (E₄ - E₂²) / 288`. -/
noncomputable def X4_2 : ℍ → ℂ :=
  (1 / 288 : ℂ) • ((ModularForm.E₄ : ℍ → ℂ) - EisensteinSeries.E2 ^ 2)
theorem X4_2_def : X4_2 = (1 / 288 : ℂ) • ((ModularForm.E₄ : ℍ → ℂ) - EisensteinSeries.E2 ^ 2) :=
  (rfl)
@[simp] theorem X4_2_apply (τ : ℍ) :
    X4_2 τ = (1 / 288 : ℂ) * (ModularForm.E₄ τ - EisensteinSeries.E2 τ ^ 2) := (rfl)
/-- Normalized weight-`6`, depth-`1` extremal quasimodular form `X_{6, 1} = (E₂ E₄ - E₆) / 720`. -/
noncomputable def X6_1 : ℍ → ℂ :=
  (1 / 720 : ℂ) • (EisensteinSeries.E2 * (ModularForm.E₄ : ℍ → ℂ) - (ModularForm.E₆ : ℍ → ℂ))
theorem X6_1_def : X6_1 = (1 / 720 : ℂ) •
    (EisensteinSeries.E2 * (ModularForm.E₄ : ℍ → ℂ) - (ModularForm.E₆ : ℍ → ℂ)) := (rfl)
@[simp] theorem X6_1_apply (τ : ℍ) :
    X6_1 τ = (1 / 720 : ℂ) * (EisensteinSeries.E2 τ * ModularForm.E₄ τ - ModularForm.E₆ τ) := (rfl)
/-- Normalized weight-`8`, depth-`1` extremal form `X_{8, 1} = (E₄² - E₂ E₆) / 1008`. -/
noncomputable def X8_1 : ℍ → ℂ :=
  (1 / 1008 : ℂ) • ((ModularForm.E₄ : ℍ → ℂ) ^ 2 - EisensteinSeries.E2 * (ModularForm.E₆ : ℍ → ℂ))
theorem X8_1_def : X8_1 = (1 / 1008 : ℂ) •
    ((ModularForm.E₄ : ℍ → ℂ) ^ 2 - EisensteinSeries.E2 * (ModularForm.E₆ : ℍ → ℂ)) := (rfl)
@[simp] theorem X8_1_apply (τ : ℍ) :
    X8_1 τ = (1 / 1008 : ℂ) * (ModularForm.E₄ τ ^ 2 - EisensteinSeries.E2 τ * ModularForm.E₆ τ) :=
  (rfl)

private lemma qExpansion_smul_deriv_coeff {w : ℤ} {s : ℕ} {G F : ℍ → ℂ} {c : ℂ}
    (hG : G ∈ QM w s) (hF : F = c • D G) (m : ℕ) :
    (qExpansion 1 F).coeff m = c * ((m : ℂ) * (qExpansion 1 G).coeff m) := by
  rw [hF, qCoeff_smul (ModularForm.normalizedDerivOfComplex_mem_quasiModularSubmodule hG),
    qCoeff_D hG]
/-- Ramanujan derivative formula `X_{4, 2} = -(1 / 24) D E₂` and `q`-coefficients `n σ₁(n)`. -/
theorem X4_2_eq_neg_deriv_E2 :
    X4_2 = (-1 / 24 : ℂ) • D EisensteinSeries.E2 ∧ (qExpansion 1 X4_2).coeff 0 = 0 ∧
      ∀ n : ℕ, (qExpansion 1 X4_2).coeff (n + 1) = ((n + 1 : ℕ) * sigma 1 (n + 1) : ℂ) := by
  have heq : X4_2 = (-1 / 24 : ℂ) • D E₂f := by
    ext τ; rw [X4_2_apply, Pi.smul_apply, normalizedDerivOfComplex_E₂]; simp; ring
  have hc := qExpansion_smul_deriv_coeff (ModularForm.E2_mem_quasiModularSubmodule ⊤) heq
  refine ⟨heq, by simp [hc 0], fun n ↦ ?_⟩; rw [hc (n + 1), qExpansion_one_E2_coeff (n + 1)]
  simp only [Nat.succ_ne_zero, ↓reduceIte]; push_cast; ring
/-- Ramanujan derivative formula `X_{6, 1} = (1 / 240) D E₄` and `q`-coefficients `n σ₃(n)`. -/
theorem X6_1_eq_deriv_E4 :
    X6_1 = (1 / 240 : ℂ) • D (ModularForm.E₄ : ℍ → ℂ) ∧ (qExpansion 1 X6_1).coeff 0 = 0 ∧
      ∀ n : ℕ, (qExpansion 1 X6_1).coeff (n + 1) = ((n + 1 : ℕ) * sigma 3 (n + 1) : ℂ) := by
  have heq : X6_1 = (1 / 240 : ℂ) • D E₄f := by
    ext τ; rw [X6_1_apply, Pi.smul_apply, normalizedDerivOfComplex_E₄]; simp; ring
  have hc := qExpansion_smul_deriv_coeff E4_mem heq
  refine ⟨heq, by simp [hc 0], fun n ↦ ?_⟩
  rw [hc (n + 1), TauCeti.ModularForm.E₄_qExpansion_coeff_of_ne_zero (Nat.succ_ne_zero n)]
  push_cast; ring
/-- Ramanujan derivative formula `X_{8, 1} = -(1 / 504) D E₆` and `q`-coefficients `n σ₅(n)`. -/
theorem X8_1_eq_neg_deriv_E6 :
    X8_1 = (-1 / 504 : ℂ) • D (ModularForm.E₆ : ℍ → ℂ) ∧ (qExpansion 1 X8_1).coeff 0 = 0 ∧
      ∀ n : ℕ, (qExpansion 1 X8_1).coeff (n + 1) = ((n + 1 : ℕ) * sigma 5 (n + 1) : ℂ) := by
  have heq : X8_1 = (-1 / 504 : ℂ) • D E₆f := by
    ext τ; rw [X8_1_apply, Pi.smul_apply, normalizedDerivOfComplex_E₆]; simp; ring
  have hc := qExpansion_smul_deriv_coeff E6_mem heq
  refine ⟨heq, by simp [hc 0], fun n ↦ ?_⟩
  have hE6n : (qExpansion 1 E₆f).coeff (n + 1) = -504 * (sigma 5 (n + 1) : ℂ) := by
    rw [TauCeti.ModularForm.qExpansion_E₆_eq]; simp only [map_sub, map_mul, map_one, map_ofNat,
      PowerSeries.coeff_one, PowerSeries.coeff_ofNat_mul, PowerSeries.coeff_map,
      TauCeti.coeff_divisorSumSeries]; simp
  rw [hc (n + 1), hE6n]; push_cast; ring

private lemma normExtremal_and_cp_of_sigma {w : ℤ} {s k : ℕ} {F : ℍ → ℂ} (hmem : F ∈ QM w s)
    (hnot : notMemLowerDepth w s F) (hdim : Module.finrank ℂ (QM w s) = 2)
    (h0 : (qExpansion 1 F).coeff 0 = 0)
    (hs : ∀ n : ℕ, (qExpansion 1 F).coeff (n + 1) = ((n + 1 : ℕ) * sigma k (n + 1) : ℂ)) :
    IsNormalizedExtremalQuasiModular w s F ∧ IsCompletelyPosQuasiModular ⊤ w s F := by
  have h1 : (qExpansion 1 F).coeff 1 = 1 := by simpa using hs 0
  refine ⟨?_, isCompletelyPosQuasiModular_iff.mpr ⟨hmem, (hasNonnegFourierCoeffs_iff _).mpr ?_⟩⟩
  · rw [isNormalizedExtremalQuasiModular_iff, isExtremalQuasiModular_iff, hdim]
    exact ⟨⟨hmem, hnot, fun j hj ↦ Nat.lt_one_iff.mp hj ▸ h0, h1 ▸ one_ne_zero⟩, h1⟩
  · rintro (_ | n); · simp [h0]
    rw [hs n, show (((n + 1 : ℕ) : ℂ) * (sigma k (n + 1) : ℂ)) =
      (((n + 1) * sigma k (n + 1) : ℕ) : ℂ) by push_cast; rfl]
    exact ⟨Complex.natCast_im _, Nat.cast_nonneg _⟩
/-- Normalized extremality and complete positivity of `X_{4, 2}`, `X_{6, 1}`, and `X_{8, 1}`. -/
theorem lem_lowpos :
    (IsNormalizedExtremalQuasiModular 4 2 X4_2 ∧ IsCompletelyPosQuasiModular ⊤ 4 2 X4_2) ∧
      (IsNormalizedExtremalQuasiModular 6 1 X6_1 ∧ IsCompletelyPosQuasiModular ⊤ 6 1 X6_1) ∧
      (IsNormalizedExtremalQuasiModular 8 1 X8_1 ∧ IsCompletelyPosQuasiModular ⊤ 8 1 X8_1) := by
  obtain ⟨hX4D, hX4_0, hX4_s⟩ := X4_2_eq_neg_deriv_E2
  obtain ⟨hX6D, hX6_0, hX6_s⟩ := X6_1_eq_deriv_E4
  obtain ⟨hX8D, hX8_0, hX8_s⟩ := X8_1_eq_neg_deriv_E6
  have hX4_1 : (qExpansion 1 X4_2).coeff 1 = 1 := by simpa using hX4_s 0
  have hX6_1 : (qExpansion 1 X6_1).coeff 1 = 1 := by simpa using hX6_s 0
  have hX8_1 : (qExpansion 1 X8_1).coeff 1 = 1 := by simpa using hX8_s 0
  have hX4_not1 : X4_2 ∉ QM 4 1 := by
    intro hmem1; obtain ⟨g, hg⟩ := (ModularForm.kanekoZagierEquiv ⊤ 4 1).surjective ⟨X4_2, hmem1⟩
    have hg_eq : (g 0 : ℍ → ℂ) + (g 1 : ℍ → ℂ) * E₂f = X4_2 := by
      simpa [Fin.sum_univ_two] using congrArg Subtype.val hg
    let f2 : ModularForm 𝒮ℒ 2 := (g 1).mcast (by norm_num) (MonoidHom.range_eq_map _)
    have hg1_0 : (g 1 : ℍ → ℂ) = 0 := congrArg DFunLike.coe (@Subsingleton.elim _
      (Module.subsingleton_of_rank_zero ModularForm.levelOne_weight_two_rank_zero) f2 0)
    rw [hg1_0, zero_mul, add_zero] at hg_eq
    exact notMem_QM_zero_of_vanish (k := 4) (fun j hj ↦ Nat.eq_zero_of_le_zero hj ▸ hX4_0)
      (hX4_1 ▸ one_ne_zero)
      (ModularForm.mem_quasiModularSubmodule_zero_iff.mpr ⟨(g 0).mcast (by norm_num) rfl, hg_eq⟩)
  exact ⟨normExtremal_and_cp_of_sigma
      (hX4D ▸ Submodule.smul_mem _ _ (ModularForm.normalizedDerivOfComplex_mem_quasiModularSubmodule
        (ModularForm.E2_mem_quasiModularSubmodule ⊤))) hX4_not1
      (by simpa using finrank_quasiModularSubmodule_depth_two (w := 4) (by decide) (by omega))
      hX4_0 hX4_s,
    normExtremal_and_cp_of_sigma (hX6D ▸ Submodule.smul_mem _ _
        (ModularForm.normalizedDerivOfComplex_mem_quasiModularSubmodule E4_mem))
      (notMem_QM_zero_of_vanish (k := 6) (fun j hj ↦ Nat.eq_zero_of_le_zero hj ▸ hX6_0)
        (hX6_1 ▸ one_ne_zero))
      (by simpa using finrank_quasiModularSubmodule_depth_one (w := 6) (by decide) (by omega))
      hX6_0 hX6_s,
    normExtremal_and_cp_of_sigma (hX8D ▸ Submodule.smul_mem _ _
        (ModularForm.normalizedDerivOfComplex_mem_quasiModularSubmodule E6_mem))
      (notMem_QM_zero_of_vanish (k := 8) (fun j hj ↦ Nat.eq_zero_of_le_zero hj ▸ hX8_0)
        (hX8_1 ▸ one_ne_zero))
      (by simpa using finrank_quasiModularSubmodule_depth_one (w := 8) (by decide) (by omega))
      hX8_0 hX8_s⟩
private lemma X6_1_mem : X6_1 ∈ QM 6 1 := (isCompletelyPosQuasiModular_iff.mp lem_lowpos.2.1.2).1
private lemma X8_1_mem : X8_1 ∈ QM 8 1 := (isCompletelyPosQuasiModular_iff.mp lem_lowpos.2.2.2).1
/-- Quadratic algebraic relation `(49 / 24) X_{8, 1}² - (25 / 24) E₄ X_{6, 1}² = Δ X_{4, 2}`. -/
theorem lem_auxidentity :
    (49 / 24 : ℂ) • X8_1 ^ 2 - (25 / 24 : ℂ) • ((ModularForm.E₄ : ℍ → ℂ) * X6_1 ^ 2) =
      ModularForm.discriminant * X4_2 := by
  ext τ; simp [ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq]; ring

/-! ### 3. Serre-Derivative Product Rules with `E₂`, `E₄`, `E₆` -/

/-- Serre-derivative product rule `\partial_w (E₂ F) = E₂ \partial_{w - 1} F - (1 / 12) E₄ F`. -/
theorem serreDerivative_E2_mul (w : ℂ) {F : ℍ → ℂ} (hF : MDiff F) :
    serreDerivative w (EisensteinSeries.E2 * F) = EisensteinSeries.E2 * serreDerivative (w - 1) F -
      (1 / 12 : ℂ) • ((ModularForm.E₄ : ℍ → ℂ) * F) := by
  rw [show w = 1 + (w - 1) by ring, serreDerivative_mul 1 (w - 1) E2_mdifferentiable hF,
    serreDerivative_E₂]; ext τ; simp; ring
/-- Serre-derivative product rule `\partial_w (E₄ F) = E₄ \partial_{w - 4} F - (1 / 3) E₆ F`. -/
theorem serreDerivative_E4_mul (w : ℂ) {F : ℍ → ℂ} (hF : MDiff F) :
    serreDerivative w ((ModularForm.E₄ : ℍ → ℂ) * F) =
      (ModularForm.E₄ : ℍ → ℂ) * serreDerivative (w - 4) F -
        (1 / 3 : ℂ) • ((ModularForm.E₆ : ℍ → ℂ) * F) := by
  rw [show w = 4 + (w - 4) by ring, serreDerivative_mul 4 (w - 4) E4_mdiff hF, serreDerivative_E₄]
  ext τ; simp; ring
/-- Serre-derivative product rule `\partial_w (E₆ F) = E₆ \partial_{w - 6} F - (1 / 2) E₄² F`. -/
theorem serreDerivative_E6_mul (w : ℂ) {F : ℍ → ℂ} (hF : MDiff F) :
    serreDerivative w ((ModularForm.E₆ : ℍ → ℂ) * F) =
      (ModularForm.E₆ : ℍ → ℂ) * serreDerivative (w - 6) F -
        (1 / 2 : ℂ) • ((ModularForm.E₄ : ℍ → ℂ) ^ 2 * F) := by
  rw [show w = 6 + (w - 6) by ring, serreDerivative_mul 6 (w - 6) E6_mdiff hF, serreDerivative_E₆]
  ext τ; simp; ring

/-! ### 4. Depth-`1` Extremal Family `X_w = X_{w, 1}`, ODE, and Derivative Recurrences -/

/-- Recursive family `X_w = X_{w, 1}` of normalized depth-`1` extremal quasimodular forms. -/
@[nolint defsWithUnderscore]
noncomputable def X_depth1 : ℕ → (ℍ → ℂ)
  | w =>
    if w < 6 then 0 else if w = 6 then X6_1
    else if w % 6 = 0 then ((w : ℂ) / (864 * ((w : ℂ) - 1))) •
      ((ModularForm.E₄ : ℍ → ℂ) * X_depth1 (w - 6 + 2) -
        (ModularForm.E₆ : ℍ → ℂ) * X_depth1 (w - 6))
    else if w % 6 = 2 then (12 / ((6 * (w / 6) : ℕ) + 1 : ℂ)) •
      serreDerivative ((6 * (w / 6) : ℕ) - 1 : ℂ) (X_depth1 (6 * (w / 6)))
    else if w % 6 = 4 then (ModularForm.E₄ : ℍ → ℂ) * X_depth1 (6 * (w / 6)) else 0
termination_by w => w
decreasing_by all_goals omega
theorem X_depth1_def (w : ℕ) : X_depth1 w =
    if w < 6 then 0 else if w = 6 then X6_1
    else if w % 6 = 0 then ((w : ℂ) / (864 * ((w : ℂ) - 1))) •
      ((ModularForm.E₄ : ℍ → ℂ) * X_depth1 (w - 6 + 2) -
        (ModularForm.E₆ : ℍ → ℂ) * X_depth1 (w - 6))
    else if w % 6 = 2 then (12 / ((6 * (w / 6) : ℕ) + 1 : ℂ)) •
      serreDerivative ((6 * (w / 6) : ℕ) - 1 : ℂ) (X_depth1 (6 * (w / 6)))
    else if w % 6 = 4 then (ModularForm.E₄ : ℍ → ℂ) * X_depth1 (6 * (w / 6)) else 0 := by
  rw [X_depth1]
theorem X_depth1_apply (w : ℕ) (τ : ℍ) : X_depth1 w τ =
    (if w < 6 then (0 : ℍ → ℂ) else if w = 6 then X6_1
    else if w % 6 = 0 then ((w : ℂ) / (864 * ((w : ℂ) - 1))) •
      ((ModularForm.E₄ : ℍ → ℂ) * X_depth1 (w - 6 + 2) -
        (ModularForm.E₆ : ℍ → ℂ) * X_depth1 (w - 6))
    else if w % 6 = 2 then (12 / ((6 * (w / 6) : ℕ) + 1 : ℂ)) •
      serreDerivative ((6 * (w / 6) : ℕ) - 1 : ℂ) (X_depth1 (6 * (w / 6)))
    else if w % 6 = 4 then (ModularForm.E₄ : ℍ → ℂ) * X_depth1 (6 * (w / 6)) else 0) τ :=
  congrFun (X_depth1_def w) τ
/-- At weight `6`, `X_depth1 6` coincides with `X_{6, 1}`. -/
theorem X_depth1_six_eq : X_depth1 6 = X6_1 := by rw [X_depth1_def]; norm_num
/-- Recurrence `X_{w + 2} = (12 / (w + 1)) \partial_{w - 1} X_w` for `6 ≤ w` with `6 ∣ w`. -/
theorem d1rec1 {w : ℕ} (hw : 6 ≤ w) (h6 : 6 ∣ w) :
    X_depth1 (w + 2) = (12 / ((w : ℂ) + 1)) • serreDerivative ((w : ℂ) - 1) (X_depth1 w) := by
  rw [X_depth1_def]; simp [show ¬ w + 2 < 6 by omega, show w + 2 ≠ 6 by omega,
    show (w + 2) % 6 = 2 by omega, show 6 * ((w + 2) / 6) = w by omega]
/-- Recurrence `X_{w + 4} = E₄ X_w` for `6 ≤ w` with `6 ∣ w`. -/
theorem d1rec2 {w : ℕ} (hw : 6 ≤ w) (h6 : 6 ∣ w) :
    X_depth1 (w + 4) = (ModularForm.E₄ : ℍ → ℂ) * X_depth1 w := by
  rw [X_depth1_def]; simp [show ¬ w + 4 < 6 by omega, show w + 4 ≠ 6 by omega,
    show (w + 4) % 6 = 4 by omega, show 6 * ((w + 4) / 6) = w by omega]
/-- Recurrence formulas for `X_{w + 6}` in terms of `X_w` and `X_{w + 2}` (`6 ≤ w`, `6 ∣ w`). -/
theorem d1rec3 {w : ℕ} (hw : 6 ≤ w) (h6 : 6 ∣ w) :
    X_depth1 (w + 6) = (((w : ℂ) + 6) / (864 * ((w : ℂ) + 5))) •
      ((ModularForm.E₄ : ℍ → ℂ) * X_depth1 (w + 2) - (ModularForm.E₆ : ℍ → ℂ) * X_depth1 w) ∧
    X_depth1 (w + 6) = (((w : ℂ) + 6) / (72 * ((w : ℂ) + 1) * ((w : ℂ) + 5))) •
      ((ModularForm.E₄ : ℍ → ℂ) * serreDerivative ((w : ℂ) - 1) (X_depth1 w) -
        (((w : ℂ) + 1) / 12) • ((ModularForm.E₆ : ℍ → ℂ) * X_depth1 w)) := by
  have h1 : X_depth1 (w + 6) = (((w : ℂ) + 6) / (864 * ((w : ℂ) + 5))) •
      (E₄f * X_depth1 (w + 2) - E₆f * X_depth1 w) := by
    rw [X_depth1_def]; simp only [show ¬ w + 6 < 6 by omega, show w + 6 ≠ 6 by omega,
      show (w + 6) % 6 = 0 by omega, ↓reduceIte, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_ofNat]
    congr 2; ring
  refine ⟨h1, ?_⟩; rw [h1, d1rec1 hw h6]
  have hw1 : (w : ℂ) + 1 ≠ 0 := by exact_mod_cast (by omega : w + 1 ≠ 0)
  have hw5 : (w : ℂ) + 5 ≠ 0 := by exact_mod_cast (by omega : w + 5 ≠ 0)
  ext τ; simp only [Pi.smul_apply, Pi.sub_apply, Pi.mul_apply, smul_eq_mul]; field_simp; ring

private lemma serreDerivative_five_X6_1 : serreDerivative 5 X6_1 = (7 / 12 : ℂ) • X8_1 := by
  have h : serreDerivative 5 X6_1 = D X6_1 - (5 * 12⁻¹ : ℂ) • (E₂f * X6_1) := by
    ext τ; simp [serreDerivative_apply, smul_eq_mul, mul_assoc]
  rw [h, X6_1_def, normalizedDerivOfComplex_smul _ _ ((E2_mdifferentiable.mul E4_mdiff).sub
    E6_mdiff), normalizedDerivOfComplex_sub _ _ (E2_mdifferentiable.mul E4_mdiff) E6_mdiff,
    normalizedDerivOfComplex_mul _ _ E2_mdifferentiable E4_mdiff,
    normalizedDerivOfComplex_E₂, normalizedDerivOfComplex_E₄, normalizedDerivOfComplex_E₆]
  ext τ; simp [X8_1_apply]; ring
/-- At weight `8`, `X_depth1 8` coincides with `X_{8, 1}`. -/
theorem X_depth1_eight_eq : X_depth1 8 = X8_1 := by
  have h := d1rec1 (w := 6) (le_refl 6) (dvd_refl 6)
  rw [show 6 + 2 = 8 from rfl, show ((6 : ℕ) : ℂ) + 1 = 7 by norm_num,
    show ((6 : ℕ) : ℂ) - 1 = 5 by norm_num, X_depth1_six_eq, serreDerivative_five_X6_1,
    smul_smul] at h; simpa using h

private lemma depth1_induction {P : ℕ → Prop} (h6 : P 6) (h8 : P 8)
    (hmul6 : ∀ w : ℕ, 12 ≤ w → 6 ∣ w → P (w - 4) → P (w - 6) → P w)
    (hadd2 : ∀ w : ℕ, 12 ≤ w → 6 ∣ w → P w → P (w + 2))
    (hadd4 : ∀ w : ℕ, 6 ≤ w → 6 ∣ w → P w → P (w + 4))
    {w : ℕ} (hw_even : Even w) (hw : 6 ≤ w) : P w := by
  induction w using Nat.strong_induction_on with | ind w ih =>
    obtain ⟨r, hr⟩ := hw_even
    if hw6 : w = 6 then exact hw6 ▸ h6 else if hw8 : w = 8 then exact hw8 ▸ h8
    else if hm0 : w % 6 = 0 then
      exact hmul6 w (by omega) (Nat.dvd_of_mod_eq_zero hm0)
        (ih (w - 4) (by omega) ⟨r - 2, by omega⟩ (by omega))
        (ih (w - 6) (by omega) ⟨r - 3, by omega⟩ (by omega))
    else if hm2 : w % 6 = 2 then
      exact (show w - 2 + 2 = w by omega) ▸ hadd2 (w - 2) (by omega) (by omega)
        (ih (w - 2) (by omega) ⟨r - 1, by omega⟩ (by omega))
    else
      exact (show w - 4 + 4 = w by omega) ▸ hadd4 (w - 4) (by omega) (by omega)
        (ih (w - 4) (by omega) ⟨r - 2, by omega⟩ (by omega))
/-- Membership `X_w ∈ \QM_w^1` for all even weights `w ≥ 6`. -/
theorem X_depth1_mem_quasiModularSubmodule {w : ℕ} (hw_even : Even w) (hw : 6 ≤ w) :
    X_depth1 w ∈ ModularForm.quasiModularSubmodule ⊤ w 1 := by
  refine depth1_induction (P := fun k ↦ X_depth1 k ∈ QM k 1) (X_depth1_six_eq ▸ X6_1_mem)
    (X_depth1_eight_eq ▸ X8_1_mem) (fun k hk12 hk6 hm4 hm6 ↦ ?_) (fun k hk12 hk6 hm ↦ ?_)
    (fun k hk6_ge hk6 hm ↦ ?_) hw_even hw
  · rw [show k = (k - 6) + 6 by omega, (d1rec3 (by omega) (by omega)).1,
      show k - 6 + 2 = k - 4 by omega]
    have ht1 := ModularForm.mul_mem_quasiModularSubmodule E4_mem hm4
    have ht2 := ModularForm.mul_mem_quasiModularSubmodule E6_mem hm6
    rw [show (4 : ℤ) + ((k - 4 : ℕ) : ℤ) = ((k - 6 + 6 : ℕ) : ℤ) by omega, zero_add] at ht1
    rw [show (6 : ℤ) + ((k - 6 : ℕ) : ℤ) = ((k - 6 + 6 : ℕ) : ℤ) by omega, zero_add] at ht2
    exact Submodule.smul_mem _ _ (Submodule.sub_mem _ ht1 ht2)
  · rw [d1rec1 (by omega) hk6]; simpa using Submodule.smul_mem _ (12 / ((k : ℂ) + 1))
      (ModularForm.serreDerivative_mem_quasiModularSubmodule hm)
  · rw [d1rec2 hk6_ge hk6]; have ht := ModularForm.mul_mem_quasiModularSubmodule E4_mem hm
    rwa [show (4 : ℤ) + (k : ℤ) = ((k + 4 : ℕ) : ℤ) by push_cast; ring, zero_add] at ht
private lemma mdiff_X (w : ℕ) : MDiff (X_depth1 w) := by
  if hw : 6 ≤ w ∧ Even w then
    exact mdifferentiable_of_mem_quasiModularSubmodule
      (X_depth1_mem_quasiModularSubmodule hw.2 hw.1)
  else
    have h0 : X_depth1 w = 0 := by
      rw [X_depth1_def]; by_cases hlt : w < 6; · simp [hlt]
      have hodd : ¬ Even w := fun he ↦ hw ⟨Nat.not_lt.mp hlt, he⟩
      simp [hlt, show w ≠ 6 from fun h6 ↦ hodd (h6 ▸ ⟨3, rfl⟩),
        show w % 6 ≠ 0 from fun hm ↦ hodd ⟨w / 2, by omega⟩,
        show w % 6 ≠ 2 from fun hm ↦ hodd ⟨w / 2, by omega⟩,
        show w % 6 ≠ 4 from fun hm ↦ hodd ⟨w / 2, by omega⟩]
    rw [h0]; exact fun _ ↦ mdifferentiableAt_const

private lemma serreDerivative_eight_E4_sq :
    serreDerivative 8 (E₄f ^ 2) = (-2 / 3 : ℂ) • (E₄f * E₆f) := by
  rw [show (8 : ℂ) = 4 + 4 by norm_num, pow_two, serreDerivative_mul 4 4 E4_mdiff E4_mdiff,
    serreDerivative_E₄]; ext τ; simp; ring
private lemma serreDerivative_seven_X8_1 :
    serreDerivative 7 X8_1 = (5 / 12 : ℂ) • (E₄f * X6_1) := by
  have h : serreDerivative 7 X8_1 = D X8_1 - (7 * 12⁻¹ : ℂ) • (E₂f * X8_1) := by
    ext τ; simp [serreDerivative_apply, smul_eq_mul, mul_assoc]
  rw [h, X8_1_def, pow_two, normalizedDerivOfComplex_smul _ _ ((E4_mdiff.mul E4_mdiff).sub
    (E2_mdifferentiable.mul E6_mdiff)), normalizedDerivOfComplex_sub _ _ (E4_mdiff.mul E4_mdiff)
    (E2_mdifferentiable.mul E6_mdiff), normalizedDerivOfComplex_mul _ _ E4_mdiff E4_mdiff,
    normalizedDerivOfComplex_mul _ _ E2_mdifferentiable E6_mdiff,
    normalizedDerivOfComplex_E₂, normalizedDerivOfComplex_E₄, normalizedDerivOfComplex_E₆]
  ext τ; simp [X6_1_apply]; ring
private lemma serreDerivative_X_depth1_mul6 {w : ℕ} (hw : 6 ≤ w) (h6 : 6 ∣ w) :
    serreDerivative ((w : ℂ) - 1) (X_depth1 w) = (((w : ℂ) + 1) / 12) • X_depth1 (w + 2) := by
  have hw1 : (w : ℂ) + 1 ≠ 0 := by exact_mod_cast (by omega : w + 1 ≠ 0)
  rw [d1rec1 hw h6, smul_smul]; ext τ; simp; field_simp [hw1]
private lemma serreDerivative_X_depth1_add_two_of_ih {w : ℕ} (hw : 6 ≤ w) (h6 : 6 ∣ w)
    (ih : iteratedSerreDerivative ((w : ℂ) - 1) 2 (X_depth1 w) =
      (((w : ℂ) ^ 2 - 1) / 144) • (E₄f * X_depth1 w)) :
    serreDerivative ((w : ℂ) + 1) (X_depth1 (w + 2)) =
      (((w : ℂ) - 1) / 12) • (E₄f * X_depth1 w) := by
  have hw1 : (w : ℂ) + 1 ≠ 0 := by exact_mod_cast (by omega : w + 1 ≠ 0)
  rw [iteratedSerreDerivative_two, show (w : ℂ) - 1 + 2 = (w : ℂ) + 1 by ring] at ih
  rw [d1rec1 hw h6, serreDerivative_smul _ _ (serreDerivative_mdifferentiable _ (mdiff_X w)), ih,
    smul_smul]; congr 1; field_simp; ring
private lemma serreDerivative_X_depth1_add_six_of_ih {w : ℕ} (hw : 6 ≤ w) (h6 : 6 ∣ w)
    (ih : iteratedSerreDerivative ((w : ℂ) - 1) 2 (X_depth1 w) =
      (((w : ℂ) ^ 2 - 1) / 144) • (E₄f * X_depth1 w)) :
    serreDerivative ((w : ℂ) + 5) (X_depth1 (w + 6)) = (((w : ℂ) + 6) / (864 * 12)) •
      (E₄f ^ 2 * X_depth1 w - E₆f * X_depth1 (w + 2)) := by
  have hw5 : (w : ℂ) + 5 ≠ 0 := by exact_mod_cast (by omega : w + 5 ≠ 0)
  have ht1 := serreDerivative_E4_mul ((w : ℂ) + 5) (mdiff_X (w + 2))
  rw [show (w : ℂ) + 5 - 4 = (w : ℂ) + 1 by ring,
    serreDerivative_X_depth1_add_two_of_ih hw h6 ih] at ht1
  have ht2 := serreDerivative_E6_mul ((w : ℂ) + 5) (mdiff_X w)
  rw [show (w : ℂ) + 5 - 6 = (w : ℂ) - 1 by ring, serreDerivative_X_depth1_mul6 hw h6] at ht2
  rw [(d1rec3 hw h6).1, serreDerivative_smul _ _ ((E4_mdiff.mul (mdiff_X (w + 2))).sub
      (E6_mdiff.mul (mdiff_X w))), serreDerivative_sub _ (E4_mdiff.mul (mdiff_X (w + 2)))
      (E6_mdiff.mul (mdiff_X w)), ht1, ht2]
  ext τ; simp only [Pi.smul_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, smul_eq_mul]
  field_simp; ring

/-- Second-order Serre ODE `\partial_{w - 1}^2 X_w - ((w² - 1) / 144) E₄ X_w = 0` for
`6 ≤ w` with `6 ∣ w`. -/
theorem oded1serre {w : ℕ} (hw : 6 ≤ w) (h6 : 6 ∣ w) :
    iteratedSerreDerivative ((w : ℂ) - 1) 2 (X_depth1 w) -
      (((w : ℂ) ^ 2 - 1) / 144) • ((ModularForm.E₄ : ℍ → ℂ) * X_depth1 w) = 0 := by
  obtain ⟨k, rfl⟩ := h6; obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 1 := ⟨k - 1, by omega⟩
  clear hw; rw [sub_eq_zero]; induction m with
  | zero =>
    rw [show 6 * (0 + 1) = 6 from rfl, X_depth1_six_eq, iteratedSerreDerivative_two,
      show ((6 : ℕ) : ℂ) - 1 + 2 = 7 by norm_num, show ((6 : ℕ) : ℂ) - 1 = 5 by norm_num,
      serreDerivative_five_X6_1,
      serreDerivative_smul 7 _ (mdifferentiable_of_mem_quasiModularSubmodule X8_1_mem),
      serreDerivative_seven_X8_1, smul_smul]; norm_num
  | succ m ih =>
    set w := 6 * (m + 1)
    have hw_ge : 6 ≤ w := by omega
    have hw_6 : 6 ∣ w := ⟨m + 1, rfl⟩
    have hw5 : (w : ℂ) + 5 ≠ 0 := by exact_mod_cast (by omega : w + 5 ≠ 0)
    have hw6 : (w : ℂ) + 6 ≠ 0 := by exact_mod_cast (by omega : w + 6 ≠ 0)
    rw [show 6 * (m + 1 + 1) = w + 6 by ring]
    have hu1 : serreDerivative ((w : ℂ) + 7) (E₄f ^ 2 * X_depth1 w) = (-2 / 3 : ℂ) • (E₄f * E₆f) *
        X_depth1 w + E₄f ^ 2 * ((((w : ℂ) + 1) / 12) • X_depth1 (w + 2)) := by
      rw [show (w : ℂ) + 7 = 8 + ((w : ℂ) - 1) by ring,
        serreDerivative_mul 8 ((w : ℂ) - 1) (E4_mdiff.pow 2) (mdiff_X w),
        serreDerivative_eight_E4_sq, serreDerivative_X_depth1_mul6 hw_ge hw_6]
    have hu2 := serreDerivative_E6_mul ((w : ℂ) + 7) (mdiff_X (w + 2))
    rw [show (w : ℂ) + 7 - 6 = (w : ℂ) + 1 by ring,
      serreDerivative_X_depth1_add_two_of_ih hw_ge hw_6 ih] at hu2
    rw [iteratedSerreDerivative_two,
      show ((w + 6 : ℕ) : ℂ) - 1 + 2 = (w : ℂ) + 7 by push_cast; ring,
      show ((w + 6 : ℕ) : ℂ) - 1 = (w : ℂ) + 5 by push_cast; ring,
      serreDerivative_X_depth1_add_six_of_ih hw_ge hw_6 ih,
      serreDerivative_smul _ _ (((E4_mdiff.pow 2).mul (mdiff_X w)).sub
        (E6_mdiff.mul (mdiff_X (w + 2)))),
      serreDerivative_sub _ ((E4_mdiff.pow 2).mul (mdiff_X w))
        (E6_mdiff.mul (mdiff_X (w + 2))), hu1, hu2, (d1rec3 hw_ge hw_6).1]
    ext τ; simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, Pi.mul_apply, Pi.pow_apply,
      smul_eq_mul, Nat.cast_add, Nat.cast_ofNat]; field_simp; ring
/-- Second-order Ramanujan ODE
`D² X_w - (w / 6) E₂ D X_w + (w (w - 1) / 144) (E₂² - E₄) X_w = 0` for `6 ≤ w` with `6 ∣ w`. -/
theorem oded1 {w : ℕ} (hw : 6 ≤ w) (h6 : 6 ∣ w) :
    D (D (X_depth1 w)) - ((w : ℂ) / 6) • (EisensteinSeries.E2 * D (X_depth1 w)) +
      ((w : ℂ) * ((w : ℂ) - 1) / 144) •
        ((EisensteinSeries.E2 ^ 2 - (ModularForm.E₄ : ℍ → ℂ)) * X_depth1 w) = 0 := by
  have hF := mdiff_X w
  have hg : serreDerivative ((w : ℂ) - 1) (X_depth1 w) =
      D (X_depth1 w) - (((w : ℂ) - 1) * 12⁻¹) • (E₂f * X_depth1 w) := by
    ext τ; simp [serreDerivative_apply, smul_eq_mul, mul_assoc]
  have hDg : D (serreDerivative ((w : ℂ) - 1) (X_depth1 w)) =
      D (D (X_depth1 w)) - (((w : ℂ) - 1) * 12⁻¹) •
        ((12⁻¹ : ℂ) • (E₂f ^ 2 - E₄f) * X_depth1 w + E₂f * D (X_depth1 w)) := by
    rw [hg, normalizedDerivOfComplex_sub _ _ (normalizedDerivOfComplex_mdifferentiable hF)
        ((E2_mdifferentiable.mul hF).const_smul _),
      normalizedDerivOfComplex_smul _ _ (E2_mdifferentiable.mul hF),
      normalizedDerivOfComplex_mul _ _ E2_mdifferentiable hF, normalizedDerivOfComplex_E₂]
  ext τ; have hτ := congrFun (oded1serre hw h6) τ
  rw [iteratedSerreDerivative_two, Pi.sub_apply, serreDerivative_apply, hDg, hg] at hτ
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.mul_apply, Pi.pow_apply, Pi.zero_apply,
    smul_eq_mul] at hτ ⊢; linear_combination hτ
/-- Serre-derivative expression for `X_{w + 4}` in terms of `X_{w + 2}` (`6 ≤ w`, `6 ∣ w`). -/
theorem lem_kkd1 {w : ℕ} (hw : 6 ≤ w) (h6 : 6 ∣ w) :
    X_depth1 (w + 4) =
      (12 / ((w : ℂ) - 1)) • serreDerivative ((w : ℂ) + 1) (X_depth1 (w + 2)) ∧
    X_depth1 (w + 4) = (12 / ((w : ℂ) - 1)) •
      (D (X_depth1 (w + 2)) - (((w : ℂ) + 1) / 12) • (EisensteinSeries.E2 * X_depth1 (w + 2))) := by
  have hw1_sub : (w : ℂ) - 1 ≠ 0 := fun h ↦ absurd
    (Nat.cast_injective (R := ℂ) (by simpa using sub_eq_zero.mp h : (w : ℂ) = (1 : ℕ))) (by omega)
  have hfirst : X_depth1 (w + 4) =
      (12 / ((w : ℂ) - 1)) • serreDerivative ((w : ℂ) + 1) (X_depth1 (w + 2)) := by
    rw [serreDerivative_X_depth1_add_two_of_ih hw h6 (sub_eq_zero.mp (oded1serre hw h6)),
      d1rec2 hw h6, smul_smul]; ext τ; simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
  refine ⟨hfirst, ?_⟩; rw [hfirst]
  ext τ; simp only [Pi.smul_apply, Pi.sub_apply, Pi.mul_apply, serreDerivative_apply, smul_eq_mul]
  ring

private lemma deriv_X_depth1_mul6 {w₀ : ℕ} (hw₀ : 6 ≤ w₀) (h6 : 6 ∣ w₀) :
    D (X_depth1 w₀) = (((w₀ : ℂ) - 1) / 12) • (E₂f * X_depth1 w₀) +
      (((w₀ : ℂ) + 1) / 12) • X_depth1 (w₀ + 2) := by
  have hw1 : (w₀ : ℂ) + 1 ≠ 0 := by exact_mod_cast (by omega : w₀ + 1 ≠ 0)
  ext τ; have hτ := congrFun (d1rec1 hw₀ h6) τ
  rw [Pi.smul_apply, serreDerivative_apply, smul_eq_mul] at hτ
  simp only [Pi.add_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
  field_simp at hτ ⊢; linear_combination -hτ
private lemma deriv_X_depth1_mul6_add_two {w₀ : ℕ} (hw₀ : 6 ≤ w₀) (h6 : 6 ∣ w₀) :
    D (X_depth1 (w₀ + 2)) = (((w₀ : ℂ) + 1) / 12) • (E₂f * X_depth1 (w₀ + 2)) +
      (((w₀ : ℂ) - 1) / 12) • (E₄f * X_depth1 w₀) := by
  have hw1_sub : (w₀ : ℂ) - 1 ≠ 0 := fun h ↦ absurd
    (Nat.cast_injective (R := ℂ) (by simpa using sub_eq_zero.mp h : (w₀ : ℂ) = (1 : ℕ))) (by omega)
  have h1 := (lem_kkd1 hw₀ h6).2; rw [d1rec2 hw₀ h6] at h1; ext τ; have hτ := congrFun h1 τ
  simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, Pi.mul_apply, smul_eq_mul] at hτ ⊢
  field_simp at hτ ⊢; linear_combination -hτ
private lemma normalizedDerivOfComplex_smul_mul_sub (c : ℂ) {A B C E : ℍ → ℂ}
    (hA : MDiff A) (hB : MDiff B) (hC : MDiff C) (hE : MDiff E) :
    D (c • (A * B - C * E)) = c • ((D A * B + A * D B) - (D C * E + C * D E)) := by
  rw [normalizedDerivOfComplex_smul _ _ ((hA.mul hB).sub (hC.mul hE)),
    normalizedDerivOfComplex_sub _ _ (hA.mul hB) (hC.mul hE),
    normalizedDerivOfComplex_mul _ _ hA hB, normalizedDerivOfComplex_mul _ _ hC hE]
/-- Derivative recurrence `D X_w = (5w / 72) X_6 X_{w - 4} + (7w / 72) X_8 X_{w - 6}` for `12 ≤ w`
with `6 ∣ w`. -/
theorem thm_kkd1 {w : ℕ} (hw : 12 ≤ w) (h6 : 6 ∣ w) :
    D (X_depth1 w) = (5 * (w : ℂ) / 72) • (X6_1 * X_depth1 (w - 4)) +
      (7 * (w : ℂ) / 72) • (X8_1 * X_depth1 (w - 6)) := by
  set w₀ := w - 6
  have hw₀_ge : 6 ≤ w₀ := by omega
  have hw₀_6 : 6 ∣ w₀ := by omega
  have hw5 : (w₀ : ℂ) + 5 ≠ 0 := by exact_mod_cast (by omega : w₀ + 5 ≠ 0)
  rw [show w - 4 = w₀ + 2 by omega, show w = w₀ + 6 by omega, (d1rec3 hw₀_ge hw₀_6).1,
    normalizedDerivOfComplex_smul_mul_sub _ E4_mdiff (mdiff_X (w₀ + 2)) E6_mdiff (mdiff_X w₀),
    normalizedDerivOfComplex_E₄, normalizedDerivOfComplex_E₆,
    deriv_X_depth1_mul6_add_two hw₀_ge hw₀_6, deriv_X_depth1_mul6 hw₀_ge hw₀_6]
  ext τ; simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, Pi.mul_apply, Pi.pow_apply,
    smul_eq_mul, X6_1_apply, X8_1_apply, Nat.cast_add, Nat.cast_ofNat]; field_simp; ring
/-- Derivative identity `D X_{w + 2} = (5w / 72) X_6 X_{w - 2} + (7w / 72) X_8 X_{w - 4}` for
`12 ≤ w` with `6 ∣ w`. -/
theorem rem_kkd1eq2_corrected {w : ℕ} (hw : 12 ≤ w) (h6 : 6 ∣ w) :
    D (X_depth1 (w + 2)) = (5 * (w : ℂ) / 72) • (X6_1 * X_depth1 (w - 2)) +
      (7 * (w : ℂ) / 72) • (X8_1 * X_depth1 (w - 4)) := by
  set w₀ := w - 6
  have hw₀_ge : 6 ≤ w₀ := by omega
  have hw₀_6 : 6 ∣ w₀ := by omega
  have hw7 : (w₀ : ℂ) + 7 ≠ 0 := by exact_mod_cast (by omega : w₀ + 7 ≠ 0)
  have hstep := serreDerivative_X_depth1_add_six_of_ih hw₀_ge hw₀_6
    (sub_eq_zero.mp (oded1serre hw₀_ge hw₀_6))
  have hx8 : X_depth1 (w₀ + 6 + 2) = (((w₀ : ℂ) + 6) / (864 * ((w₀ : ℂ) + 7))) •
      (E₄f ^ 2 * X_depth1 w₀ - E₆f * X_depth1 (w₀ + 2)) := by
    rw [d1rec1 (by omega : 6 ≤ w₀ + 6) (by omega : 6 ∣ w₀ + 6),
      show ((w₀ + 6 : ℕ) : ℂ) - 1 = (w₀ : ℂ) + 5 by push_cast; ring,
      show ((w₀ + 6 : ℕ) : ℂ) + 1 = (w₀ : ℂ) + 7 by push_cast; ring, hstep, smul_smul]
    congr 1; field_simp
  have hDE4sq : D (E₄f ^ 2) = (2 / 3 : ℂ) • (E₄f * (E₂f * E₄f - E₆f)) := by
    rw [pow_two, normalizedDerivOfComplex_mul _ _ E4_mdiff E4_mdiff, normalizedDerivOfComplex_E₄]
    ext τ; simp; ring
  rw [show w - 2 = w₀ + 4 by omega, show w - 4 = w₀ + 2 by omega, show w = w₀ + 6 by omega,
    hx8, d1rec2 hw₀_ge hw₀_6, normalizedDerivOfComplex_smul_mul_sub _ (E4_mdiff.pow 2)
      (mdiff_X w₀) E6_mdiff (mdiff_X (w₀ + 2)), hDE4sq, normalizedDerivOfComplex_E₆,
    deriv_X_depth1_mul6 hw₀_ge hw₀_6, deriv_X_depth1_mul6_add_two hw₀_ge hw₀_6]
  ext τ; simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, Pi.mul_apply, Pi.pow_apply,
    smul_eq_mul, X6_1_apply, X8_1_apply, Nat.cast_add, Nat.cast_ofNat]; field_simp; ring
/-- Disproof at `w = 12` of the identity
`D X_{14} = (5 * 12 / 72) X_6 X_{10} + (7 * 12 / 12) X_8 X_8` with denominator `12`. -/
theorem rem_kkd1eq2_literal_false_at_twelve :
    D (X_depth1 14) ≠ (5 * (12 : ℂ) / 72) • (X6_1 * X_depth1 10) +
      (7 * (12 : ℂ) / 12) • (X8_1 * X_depth1 8) := by
  intro hlit; have hcorr := rem_kkd1eq2_corrected (w := 12) (le_refl 12) ⟨2, by ring⟩
  norm_num at hcorr
  have hdiff : (35 / 6 : ℂ) • (X8_1 * X8_1) = 0 := by
    rw [X_depth1_eight_eq] at hlit hcorr; ext τ
    have h1 := congrFun hlit τ; have h2 := congrFun hcorr τ
    simp only [Pi.add_apply, Pi.smul_apply, Pi.mul_apply, Pi.zero_apply, smul_eq_mul] at h1 h2 ⊢
    linear_combination h2 - h1
  have hsq0 : X8_1 * X8_1 = 0 := by simpa [smul_smul] using congrArg ((6 / 35 : ℂ) • ·) hdiff
  obtain ⟨_, h0, hs⟩ := X8_1_eq_neg_deriv_E6
  have h1 : (qExpansion 1 X8_1).coeff 1 = 1 := by simpa using hs 0
  have hc2 : (qExpansion 1 (X8_1 * X8_1)).coeff 2 = 1 := by
    rw [UpperHalfPlane.qExpansion_mul (qAnalytic X8_1_mem) (qAnalytic X8_1_mem),
      PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp [Finset.sum_range_succ, h0, h1]
  rw [hsq0, UpperHalfPlane.qExpansion_zero] at hc2; simp at hc2
/-- Derivative identity for `D X_{w + 4}` when `12 ≤ w` and `6 ∣ w`. -/
theorem rem_kkd1eq3 {w : ℕ} (hw : 12 ≤ w) (h6 : 6 ∣ w) :
    D (X_depth1 (w + 4)) = (240 : ℂ) • (X6_1 * X_depth1 w) +
      (7 * (w : ℂ) / 72) • (X8_1 * X_depth1 (w - 2)) +
      (5 * (w : ℂ) / 72) • (X_depth1 10 * X_depth1 (w - 4)) := by
  have hDE4 : D E₄f = (240 : ℂ) • X6_1 := by rw [X6_1_eq_deriv_E4.1, smul_smul]; norm_num
  have hx10 : X_depth1 10 = E₄f * X6_1 := by
    simpa [X_depth1_six_eq] using d1rec2 (w := 6) (le_refl 6) (dvd_refl 6)
  have hwm2 : X_depth1 (w - 2) = E₄f * X_depth1 (w - 6) := by
    simpa [show w - 6 + 4 = w - 2 by omega] using d1rec2 (w := w - 6) (by omega) (by omega)
  rw [d1rec2 (by omega) h6, normalizedDerivOfComplex_mul _ _ E4_mdiff (mdiff_X w), hDE4,
    thm_kkd1 hw h6, hx10, hwm2]
  ext τ; simp only [Pi.add_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]; ring

/-! ### 5. Vanishing Order, Positivity (Corollary 4.4), Uniqueness, and Table 1 -/

private lemma mul_van {w₁ w₂ : ℤ} {s₁ s₂ a b : ℕ} {F G : ℍ → ℂ} (hF : F ∈ QM w₁ s₁)
    (hG : G ∈ QM w₂ s₂) (hF_van : ∀ i < a, (qExpansion 1 F).coeff i = 0)
    (hG_van : ∀ j < b, (qExpansion 1 G).coeff j = 0) :
    (∀ k < a + b, (qExpansion 1 (F * G)).coeff k = 0) ∧
      (qExpansion 1 (F * G)).coeff (a + b) =
        (qExpansion 1 F).coeff a * (qExpansion 1 G).coeff b := by
  rw [UpperHalfPlane.qExpansion_mul (qAnalytic hF) (qAnalytic hG)]; refine ⟨fun k hk ↦ ?_, ?_⟩
  · rw [PowerSeries.coeff_mul]; refine Finset.sum_eq_zero fun p hp ↦ ?_
    rw [Finset.mem_antidiagonal] at hp
    if ha : p.1 < a then rw [hF_van p.1 ha, zero_mul] else rw [hG_van p.2 (by omega), mul_zero]
  · rw [PowerSeries.coeff_mul, Finset.sum_eq_single (a, b)]
    · intro p hp hne; rw [Finset.mem_antidiagonal] at hp
      if ha : p.1 < a then rw [hF_van p.1 ha, zero_mul] else
        have hb : p.2 < b := by
          rcases Nat.eq_or_lt_of_le (Nat.not_lt.mp ha) with heq | _
          · exact Nat.lt_of_le_of_ne (by omega) fun h2 ↦ hne (Prod.ext heq.symm h2)
          · omega
        rw [hG_van p.2 hb, mul_zero]
    · intro hab; simp at hab
/-- Cusp vanishing order `w / 6` and leading coefficient `1` of `X_w` for even weights `w ≥ 6`. -/
theorem X_depth1_qExpansion_vanish_and_lead {w : ℕ} (hw_even : Even w) (hw : 6 ≤ w) :
    (∀ j < w / 6, (qExpansion 1 (X_depth1 w)).coeff j = 0) ∧
      (qExpansion 1 (X_depth1 w)).coeff (w / 6) = 1 := by
  refine depth1_induction
    (P := fun k ↦ (∀ j < k / 6, (qExpansion 1 (X_depth1 k)).coeff j = 0) ∧
      (qExpansion 1 (X_depth1 k)).coeff (k / 6) = 1)
    (by rw [X_depth1_six_eq]; exact ⟨fun j hj ↦ Nat.lt_one_iff.mp hj ▸ X6_1_eq_deriv_E4.2.1,
      by simpa using X6_1_eq_deriv_E4.2.2 0⟩)
    (by rw [X_depth1_eight_eq]; exact ⟨fun j hj ↦ Nat.lt_one_iff.mp hj ▸ X8_1_eq_neg_deriv_E6.2.1,
      by simpa using X8_1_eq_neg_deriv_E6.2.2 0⟩)
    (fun k hk12 hk6 ⟨hv4, hl4⟩ ⟨hv6, hl6⟩ ↦ ?_)
    (fun k hk12 hk6 ⟨hvk, hlk⟩ ↦ ?_) (fun k hk6_ge hk6 ⟨hvk, hlk⟩ ↦ ?_) hw_even hw
  · obtain ⟨m, rfl⟩ := hk6
    have hmem_k := X_depth1_mem_quasiModularSubmodule (w := 6 * m) ⟨3 * m, by omega⟩ (by omega)
    have hmem_4 := X_depth1_mem_quasiModularSubmodule (w := 6 * m - 4) ⟨3 * m - 2, by omega⟩
      (by omega)
    have hmem_6 := X_depth1_mem_quasiModularSubmodule (w := 6 * m - 6) ⟨3 * m - 3, by omega⟩
      (by omega)
    rw [show (6 * m - 4) / 6 = m - 1 by omega] at hv4 hl4
    rw [show (6 * m - 6) / 6 = m - 1 by omega] at hv6 hl6; rw [show 6 * m / 6 = m by omega]
    have hc0 : (qExpansion 1 (X_depth1 (6 * m))).coeff 0 = 0 := by
      rw [show 6 * m = (6 * m - 6) + 6 by omega, (d1rec3 (by omega) (by omega)).1,
        show 6 * m - 6 + 2 = 6 * m - 4 by omega,
        qCoeff_smul_sub (ModularForm.mul_mem_quasiModularSubmodule E4_mem hmem_4)
          (ModularForm.mul_mem_quasiModularSubmodule E6_mem hmem_6),
        (mul_van E4_mem hmem_4 (fun _ h ↦ absurd h (Nat.not_lt_zero _)) hv4).1 0 (by omega),
        (mul_van E6_mem hmem_6 (fun _ h ↦ absurd h (Nat.not_lt_zero _)) hv6).1 0 (by omega),
        sub_self, mul_zero]
    have hp1 := mul_van X6_1_mem hmem_4 (fun i hi ↦ Nat.lt_one_iff.mp hi ▸ X6_1_eq_deriv_E4.2.1) hv4
    have hp2 := mul_van X8_1_mem hmem_6
      (fun i hi ↦ Nat.lt_one_iff.mp hi ▸ X8_1_eq_neg_deriv_E6.2.1) hv6
    rw [show 1 + (m - 1) = m by omega] at hp1 hp2
    have hmX1 := ModularForm.mul_mem_quasiModularSubmodule X6_1_mem hmem_4
    have hmX2 := ModularForm.mul_mem_quasiModularSubmodule X8_1_mem hmem_6
    have hD : ∀ n : ℕ, (n : ℂ) * (qExpansion 1 (X_depth1 (6 * m))).coeff n =
        (5 * ((6 * m : ℕ) : ℂ) / 72) * (qExpansion 1 (X6_1 * X_depth1 (6 * m - 4))).coeff n +
          (7 * ((6 * m : ℕ) : ℂ) / 72) * (qExpansion 1 (X8_1 * X_depth1 (6 * m - 6))).coeff n :=
      fun n ↦ by
        rw [← qCoeff_D hmem_k, thm_kkd1 hk12 ⟨m, rfl⟩, UpperHalfPlane.qExpansion_add
          (qAnalytic (Submodule.smul_mem _ _ hmX1)) (qAnalytic (Submodule.smul_mem _ _ hmX2)),
          map_add, qCoeff_smul hmX1, qCoeff_smul hmX2]
    refine ⟨fun j hj ↦ ?_, ?_⟩
    · rcases j with _ | j'; · exact hc0
      have hDj := hD (j' + 1); rw [hp1.1 (j' + 1) hj, hp2.1 (j' + 1) hj] at hDj
      simp only [mul_zero, add_zero] at hDj
      exact (mul_eq_zero.mp hDj).resolve_left (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j'))
    · have hDm := hD m
      have hc6_1 : (qExpansion 1 X6_1).coeff 1 = 1 := by simpa using X6_1_eq_deriv_E4.2.2 0
      have hc8_1 : (qExpansion 1 X8_1).coeff 1 = 1 := by simpa using X8_1_eq_neg_deriv_E6.2.2 0
      rw [hp1.2, hp2.2, hc6_1, hc8_1, hl4, hl6, one_mul, mul_one] at hDm
      apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (by omega : m ≠ 0))
      rw [hDm, mul_one]; push_cast; ring
  · obtain ⟨m, rfl⟩ := hk6
    have hmem_k := X_depth1_mem_quasiModularSubmodule (w := 6 * m) ⟨3 * m, by omega⟩ (by omega)
    rw [show 6 * m / 6 = m by omega] at hvk hlk; rw [show (6 * m + 2) / 6 = m by omega]
    have hsmem : serreDerivative (((6 * m : ℕ) : ℂ) - 1) (X_depth1 (6 * m)) ∈
        QM ((6 * m : ℕ) + 2) 1 := by
      simpa using ModularForm.serreDerivative_mem_quasiModularSubmodule hmem_k
    have hsc : ∀ j ≤ m, (qExpansion 1 (X_depth1 (6 * m + 2))).coeff j =
        (12 / (((6 * m : ℕ) : ℂ) + 1)) * (((j : ℂ) - (((6 * m : ℕ) : ℂ) - 1) / 12) *
          (qExpansion 1 (X_depth1 (6 * m))).coeff j) := fun j hj ↦ by
      rw [d1rec1 (by omega) ⟨m, rfl⟩, qCoeff_smul hsmem, qCoeff_serre hmem_k,
        Finset.sum_eq_zero fun i hi ↦ by
          rw [Finset.mem_Icc] at hi; rw [hvk (j - i) (by omega), mul_zero], mul_zero, add_zero]
    refine ⟨fun j hj ↦ by rw [hsc j hj.le, hvk j hj, mul_zero, mul_zero], ?_⟩
    rw [hsc m (le_refl m), hlk, mul_one]
    have hm1 : ((6 * m : ℕ) : ℂ) + 1 ≠ 0 := by exact_mod_cast (by omega : 6 * m + 1 ≠ 0)
    field_simp [hm1]; push_cast; ring
  · obtain ⟨m, rfl⟩ := hk6
    have hp := mul_van E4_mem (X_depth1_mem_quasiModularSubmodule (w := 6 * m) ⟨3 * m, by omega⟩
      hk6_ge) (fun i hi ↦ absurd hi (Nat.not_lt_zero _)) hvk
    rw [zero_add] at hp; rw [d1rec2 hk6_ge ⟨m, rfl⟩, show (6 * m + 4) / 6 = 6 * m / 6 by omega]
    exact ⟨hp.1, by rw [hp.2, qExpansion_E4_coeff_zero, hlk, one_mul]⟩
/-- Normalized extremality `IsNormalizedExtremalQuasiModular w 1 (X_depth1 w)` for even `w ≥ 6`. -/
theorem X_depth1_normalizedExtremal {w : ℕ} (hw_even : Even w) (hw : 6 ≤ w) :
    IsNormalizedExtremalQuasiModular w 1 (X_depth1 w) := by
  obtain ⟨hvan, hlead⟩ := X_depth1_qExpansion_vanish_and_lead hw_even hw
  rw [isNormalizedExtremalQuasiModular_iff, isExtremalQuasiModular_iff,
    finrank_quasiModularSubmodule_depth_one hw_even hw]
  simp only [Nat.add_sub_cancel, notMemLowerDepth_succ]
  exact ⟨⟨X_depth1_mem_quasiModularSubmodule hw_even hw,
    notMem_QM_zero_of_vanish (k := w) (fun j hj ↦ hvan j (by omega)) (hlead ▸ one_ne_zero),
    hvan, hlead ▸ one_ne_zero⟩, hlead⟩
private lemma exists_unitriangular_basis_depth_one {w : ℕ} (hw_even : Even w) (hw : 6 ≤ w) :
    ∃ B : Fin (w / 6 + 1) → (ℍ → ℂ), (∀ i, B i ∈ QM w 1) ∧
      (∀ i j : Fin (w / 6 + 1), j < i → (qExpansion 1 (B i)).coeff j = 0) ∧
      (∀ i : Fin (w / 6 + 1), (qExpansion 1 (B i)).coeff i ≠ 0) := by
  let B : Fin (w / 6 + 1) → (ℍ → ℂ) := fun i ↦
    if (i : ℕ) = 0 then eisensteinMonomialConstOne w else if (i : ℕ) = w / 6 then X_depth1 w
    else eisensteinMonomialConstOne (w - 6 * (i : ℕ)) * X_depth1 (6 * (i : ℕ))
  have hB : ∀ i : Fin (w / 6 + 1), B i ∈ QM w 1 ∧
      (∀ j < (i : ℕ), (qExpansion 1 (B i)).coeff j = 0) ∧ (qExpansion 1 (B i)).coeff i = 1 := by
    intro i; by_cases hi0 : (i : ℕ) = 0
    · obtain ⟨hm, hc⟩ := eisensteinMonomialConstOne_mem_and_coeff_zero hw_even (by omega)
      have hBi : B i = eisensteinMonomialConstOne w := by dsimp [B]; simp only [hi0, ↓reduceIte]
      rw [hBi, hi0]; exact ⟨ModularForm.mono_depth_quasiModularSubmodule (Nat.zero_le 1) hm,
        fun _ hj ↦ absurd hj (Nat.not_lt_zero _), hc⟩
    · by_cases hit : (i : ℕ) = w / 6
      · have hBi : B i = X_depth1 w := by
          dsimp [B]; simp only [hi0, ↓reduceIte]; simp only [hit, ↓reduceIte]
        rw [hBi, hit]; exact ⟨X_depth1_mem_quasiModularSubmodule hw_even hw,
          X_depth1_qExpansion_vanish_and_lead hw_even hw⟩
      · obtain ⟨r, hr⟩ := hw_even
        obtain ⟨hm1, hc1⟩ := eisensteinMonomialConstOne_mem_and_coeff_zero
          (k := w - 6 * (i : ℕ)) ⟨r - 3 * (i : ℕ), by omega⟩ (by omega)
        have he_6i : Even (6 * (i : ℕ)) := ⟨3 * (i : ℕ), by omega⟩
        have hm2 := X_depth1_mem_quasiModularSubmodule (w := 6 * (i : ℕ)) he_6i (by omega)
        obtain ⟨hv2, hl2⟩ := X_depth1_qExpansion_vanish_and_lead (w := 6 * (i : ℕ)) he_6i (by omega)
        rw [show 6 * (i : ℕ) / 6 = (i : ℕ) by omega] at hv2 hl2
        have hp := mul_van hm1 hm2 (fun m hm ↦ absurd hm (Nat.not_lt_zero _)) hv2
        rw [zero_add] at hp; have hmul := ModularForm.mul_mem_quasiModularSubmodule hm1 hm2
        rw [show ((w - 6 * (i : ℕ) : ℕ) : ℤ) + ((6 * (i : ℕ) : ℕ) : ℤ) = (w : ℤ) by omega,
          zero_add] at hmul
        have hBi : B i = eisensteinMonomialConstOne (w - 6 * (i : ℕ)) * X_depth1 (6 * (i : ℕ)) := by
          dsimp [B]; simp only [hi0, hit, ↓reduceIte]
        rw [hBi]; exact ⟨hmul, hp.1, by rw [hp.2, hc1, hl2, one_mul]⟩
  exact ⟨B, fun i ↦ (hB i).1, fun i j hji ↦ (hB i).2.1 j hji, fun i ↦ (hB i).2.2 ▸ one_ne_zero⟩
/-- Complete positivity `X_w ∈ \QM_w^{1, ++}` of all depth-`1` extremal quasimodular forms
(`6 ≤ w` even). -/
theorem cor_kkd1 {w : ℕ} (hw_even : Even w) (hw : 6 ≤ w) :
    IsCompletelyPosQuasiModular ⊤ w 1 (X_depth1 w) := by
  have hE4_cp : IsCompletelyPosQuasiModular ⊤ 4 0 E₄f := by
    refine isCompletelyPosQuasiModular_iff.mpr
      ⟨E4_mem, (hasNonnegFourierCoeffs_iff _).mpr fun n ↦ ?_⟩
    rcases n with _ | m; · simp [qExpansion_E4_coeff_zero]
    rw [TauCeti.ModularForm.E₄_qExpansion_coeff_of_ne_zero (Nat.succ_ne_zero m),
      show (240 : ℂ) * (sigma 3 (m + 1) : ℂ) = ((240 * sigma 3 (m + 1) : ℕ) : ℂ) by push_cast; rfl]
    exact ⟨Complex.natCast_im _, Nat.cast_nonneg _⟩
  refine depth1_induction (P := fun k ↦ IsCompletelyPosQuasiModular ⊤ k 1 (X_depth1 k))
    (X_depth1_six_eq ▸ lem_lowpos.2.1.2) (X_depth1_eight_eq ▸ lem_lowpos.2.2.2)
    (fun k hk12 hk6 hcp4 hcp6 ↦ ?_) (fun k hk12 hk6 hcp ↦ ?_) (fun k hk6_ge hk6 hcp ↦ ?_)
    hw_even hw
  · have hev : Even k := by obtain ⟨m, rfl⟩ := hk6; exact ⟨3 * m, by omega⟩
    have hmem := X_depth1_mem_quasiModularSubmodule (w := k) hev (by omega)
    have hcusp := (isZeroAtImInfty_iff_qExpansion_coeff_zero (by trivial) hmem).mpr
      ((X_depth1_qExpansion_vanish_and_lead (w := k) hev (by omega)).1 0 (by omega))
    rw [prop_dercompletepos hmem hcusp, thm_kkd1 hk12 hk6]
    have hp1 := lem_lowpos.2.1.2.mul (by trivial) hcp4
    have hp2 := lem_lowpos.2.2.2.mul (by trivial) hcp6
    rw [show (6 : ℤ) + ((k - 4 : ℕ) : ℤ) = (k : ℤ) + 2 by omega] at hp1
    rw [show (8 : ℤ) + ((k - 6 : ℕ) : ℤ) = (k : ℤ) + 2 by omega] at hp2
    simpa using (hp1.const_smul (by trivial) (c := 5 * (k : ℝ) / 72) (by positivity)).add
      (by trivial) (hp2.const_smul (by trivial) (c := 7 * (k : ℝ) / 72) (by positivity))
  · have hev : Even k := by obtain ⟨m, rfl⟩ := hk6; exact ⟨3 * m, by omega⟩
    obtain ⟨hvan, _⟩ := X_depth1_qExpansion_vanish_and_lead (w := k) hev (by omega)
    have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
    have hserre_cp := prop_serredercompos hcp hvan (k := (k : ℝ) - 1) (by linarith) (by
      have hdiv : (k : ℝ) = 6 * ((k / 6 : ℕ) : ℝ) := by
        exact_mod_cast (show k = 6 * (k / 6) by omega)
      linarith)
    have hscaled := hserre_cp.const_smul (by trivial) (c := 12 / ((k : ℝ) + 1)) (by positivity)
    refine isCompletelyPosQuasiModular_iff.mpr
      ⟨X_depth1_mem_quasiModularSubmodule (w := k + 2) ⟨k / 2 + 1, by omega⟩ (by omega), ?_⟩
    rw [d1rec1 (by omega) hk6]; simpa using (isCompletelyPosQuasiModular_iff.mp hscaled).2
  · have hmul := hE4_cp.mul (by trivial) hcp; rw [d1rec2 hk6_ge hk6]
    rwa [show (4 : ℤ) + (k : ℤ) = ((k + 4 : ℕ) : ℤ) by push_cast; ring, zero_add] at hmul
/-- Uniqueness and complete positivity of normalized depth-`1` extremal quasimodular forms
(`6 ≤ w` even). -/
theorem cor_kkd1_normalized {w : ℕ} (hw_even : Even w) (hw : 6 ≤ w) {F : ℍ → ℂ}
    (hF : IsNormalizedExtremalQuasiModular w 1 F) :
    F = X_depth1 w ∧ IsCompletelyPosQuasiModular ⊤ w 1 F := by
  obtain ⟨B, hB_mem, hB_lt, hB_diag⟩ := exists_unitriangular_basis_depth_one hw_even hw
  have heq := IsNormalizedExtremalQuasiModular.unique_of_unitriangular
    (finrank_quasiModularSubmodule_depth_one hw_even hw) hB_mem hB_lt hB_diag
    hF (X_depth1_normalizedExtremal hw_even hw)
  exact ⟨heq, heq ▸ cor_kkd1 hw_even hw⟩
/-- Explicit Eisenstein formula `X_{10, 1} = (E₂ E₄² - E₄ E₆) / 720`. -/
theorem X_depth1_ten_eq :
    X_depth1 10 = (1 / 720 : ℂ) • (EisensteinSeries.E2 * (ModularForm.E₄ : ℍ → ℂ) ^ 2 -
      (ModularForm.E₄ : ℍ → ℂ) * (ModularForm.E₆ : ℍ → ℂ)) := by
  have h := d1rec2 (w := 6) (le_refl 6) (dvd_refl 6)
  rw [show 6 + 4 = 10 from rfl, X_depth1_six_eq] at h; rw [h]; ext τ; simp [X6_1_apply]; ring
/-- Explicit Eisenstein formula `X_{12, 1} = (-12 E₂ E₄ E₆ + 5 E₄³ + 7 E₆²) / 3991680`. -/
theorem X_depth1_twelve_eq :
    X_depth1 12 = (1 / 3991680 : ℂ) •
      ((-12 : ℂ) • (EisensteinSeries.E2 * (ModularForm.E₄ : ℍ → ℂ) * (ModularForm.E₆ : ℍ → ℂ)) +
        (5 : ℂ) • (ModularForm.E₄ : ℍ → ℂ) ^ 3 + (7 : ℂ) • (ModularForm.E₆ : ℍ → ℂ) ^ 2) := by
  have h := (d1rec3 (w := 6) (le_refl 6) (dvd_refl 6)).1
  rw [show 6 + 6 = 12 from rfl, show 6 + 2 = 8 from rfl, X_depth1_eight_eq, X_depth1_six_eq] at h
  rw [h]; ext τ; simp [X6_1_apply, X8_1_apply]; ring
/-- Explicit Eisenstein formula `X_{14, 1} = (7 E₂ E₄³ + 5 E₂ E₆² - 12 E₄² E₆) / 4717440`. -/
theorem X_depth1_fourteen_eq :
    X_depth1 14 = (1 / 4717440 : ℂ) •
      ((7 : ℂ) • (EisensteinSeries.E2 * (ModularForm.E₄ : ℍ → ℂ) ^ 3) +
        (5 : ℂ) • (EisensteinSeries.E2 * (ModularForm.E₆ : ℍ → ℂ) ^ 2) -
        (12 : ℂ) • ((ModularForm.E₄ : ℍ → ℂ) ^ 2 * (ModularForm.E₆ : ℍ → ℂ))) := by
  have hstep := serreDerivative_X_depth1_add_six_of_ih (w := 6) (le_refl 6) (dvd_refl 6)
    (sub_eq_zero.mp (oded1serre (w := 6) (le_refl 6) (dvd_refl 6)))
  have h14 := d1rec1 (w := 12) (by omega) ⟨2, by ring⟩
  rw [show 12 + 2 = 14 from rfl, show ((12 : ℕ) : ℂ) - 1 = ((6 : ℕ) : ℂ) + 5 by norm_num,
    hstep, show 6 + 2 = 8 from rfl, X_depth1_six_eq, X_depth1_eight_eq] at h14
  rw [h14]; ext τ; simp [X6_1_apply, X8_1_apply]; ring

end Papers.arxiv_2406_14659
