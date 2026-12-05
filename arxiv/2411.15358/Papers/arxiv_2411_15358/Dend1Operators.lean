module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Imed Basdouri, Bouzid Mosbahi, "Rota-type
   operators on 2-dimensional dendriform algebras", arXiv:2411.15358,
   https://arxiv.org/abs/2411.15358. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_15358.Algebras

/-!
# Rota-Type Operators on `Dend_2^1`

Complete classification of Rota–Baxter operators of weights `0` and `1`, Reynolds operators,
Nijenhuis operators, and averaging operators on the two-dimensional dendriform algebra
`Dend_2^1` (`e₁ ≺ e₁ = e₁`, `e₁ ≻ e₂ = e₂`) over any commutative integral domain `K` and over
the complex numbers `ℂ`.

## Main declarations

- `theorem_2_1_rotaBaxter_weight_zero`, `theorem_2_1_rotaBaxter_weight_zero_complex`:
  classification of Rota–Baxter operators of weight `0` on `Dend_2^1`.
- `theorem_2_2_rotaBaxter_weight_one`, `theorem_2_2_rotaBaxter_weight_one_complex`:
  classification of Rota–Baxter operators of weight `1` on `Dend_2^1`.
- `theorem_2_3_reynolds`, `theorem_2_3_reynolds_complex`:
  classification of Reynolds operators on `Dend_2^1`.
- `theorem_2_4_nijenhuis`, `theorem_2_4_nijenhuis_complex`:
  classification of Nijenhuis operators on `Dend_2^1`.
- `theorem_2_5_averaging`, `theorem_2_5_averaging_complex`:
  classification of averaging operators on `Dend_2^1`.
-/

namespace Papers.arxiv_2411_15358

open DendriformAlgebra hiding Equiv

public section

section BasisRepresentation

private theorem exists_linOpOfMat {K : Type*} [CommRing K] (P : Vec2 K →ₗ[K] Vec2 K) :
    ∃ a₁₁ a₁₂ a₂₁ a₂₂ : K, P = linOpOfMat a₁₁ a₁₂ a₂₁ a₂₂ :=
  ⟨P (e₁ K) 0, P (e₁ K) 1, P (e₂ K) 0, P (e₂ K) 1, eq_linOpOfMat P⟩

end BasisRepresentation

section RotaBaxterWeightZero

private theorem linOpOfMat_isDendriformRotaBaxter_zero {K : Type*} [CommRing K] (a₁₂ : K) :
    IsRotaBaxter (dend2_1 K) 0 (linOpOfMat 0 a₁₂ 0 0) := by
  rw [isRotaBaxter_iff_basis (dend2_1 K) (stdBasis2 K)]
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> ext k <;> fin_cases k <;> simp
  · fin_cases i <;> fin_cases j <;> ext k <;> fin_cases k <;> simp

/-- Classification of Rota–Baxter operators of weight `0` on `Dend_2^1` over an integral
domain `K`. -/
theorem theorem_2_1_rotaBaxter_weight_zero {K : Type*} [CommRing K] [NoZeroDivisors K]
    (P : Vec2 K →ₗ[K] Vec2 K) :
    IsRotaBaxter (dend2_1 K) 0 P ↔ ∃ a₁₂ : K, P = linOpOfMat 0 a₁₂ 0 0 := by
  refine ⟨fun hP ↦ ?_, fun ⟨a₁₂, hP⟩ ↦ hP ▸ linOpOfMat_isDendriformRotaBaxter_zero a₁₂⟩
  obtain ⟨a₁₁, a₁₂, a₂₁, a₂₂, rfl⟩ := exists_linOpOfMat P
  rw [isRotaBaxter_iff_basis (dend2_1 K) (stdBasis2 K)] at hP
  rcases hP with ⟨hprec, hsucc⟩
  have hp00 : a₁₁ * a₁₁ = (a₁₁ + a₁₁) * a₁₁ := by
    simpa using congr_fun (hprec 0 0) 0
  have hp11 : a₂₁ * a₂₁ = 0 := by
    simpa using congr_fun (hprec 1 1) 0
  have hs01 : a₁₁ * a₂₂ = (a₁₁ + a₂₂) * a₂₂ := by
    simpa using congr_fun (hsucc 0 1) 1
  have ha₁₁ : a₁₁ = 0 := by
    have hsq : a₁₁ * a₁₁ = 0 := by linear_combination -hp00
    exact mul_self_eq_zero.mp hsq
  have ha₂₁ : a₂₁ = 0 := mul_self_eq_zero.mp hp11
  have ha₂₂ : a₂₂ = 0 := by
    have hsq : a₂₂ * a₂₂ = 0 := by linear_combination -hs01
    exact mul_self_eq_zero.mp hsq
  exact ⟨a₁₂, by rw [ha₁₁, ha₂₁, ha₂₂]⟩

/-- Classification of Rota–Baxter operators of weight `0` on `Dend_2^1` over `ℂ`. -/
theorem theorem_2_1_rotaBaxter_weight_zero_complex (P : Vec2 ℂ →ₗ[ℂ] Vec2 ℂ) :
    IsRotaBaxter (dend2_1 ℂ) 0 P ↔ ∃ a₁₂ : ℂ, P = linOpOfMat 0 a₁₂ 0 0 :=
  theorem_2_1_rotaBaxter_weight_zero P

end RotaBaxterWeightZero

section RotaBaxterWeightOne

private theorem linOpOfMat_isDendriformRotaBaxter_one {K : Type*} [CommRing K]
    {a₁₁ a₂₂ : K} (ha₁₁ : a₁₁ = 0 ∨ a₁₁ = -1) (ha₂₂ : a₂₂ = 0 ∨ a₂₂ = -1) :
    IsRotaBaxter (dend2_1 K) 1 (linOpOfMat a₁₁ 0 0 a₂₂) := by
  rw [isRotaBaxter_iff_basis (dend2_1 K) (stdBasis2 K)]
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> ext k <;> fin_cases k <;>
      rcases ha₁₁ with rfl | rfl <;> rcases ha₂₂ with rfl | rfl <;> simp
  · fin_cases i <;> fin_cases j <;> ext k <;> fin_cases k <;>
      rcases ha₁₁ with rfl | rfl <;> rcases ha₂₂ with rfl | rfl <;> simp

/-- Classification of Rota–Baxter operators of weight `1` on `Dend_2^1` over an integral
domain `K`. -/
theorem theorem_2_2_rotaBaxter_weight_one {K : Type*} [CommRing K] [NoZeroDivisors K]
    (P : Vec2 K →ₗ[K] Vec2 K) :
    IsRotaBaxter (dend2_1 K) 1 P ↔
      ∃ a₁₁ a₂₂ : K, (a₁₁ = 0 ∨ a₁₁ = -1) ∧ (a₂₂ = 0 ∨ a₂₂ = -1) ∧
        P = linOpOfMat a₁₁ 0 0 a₂₂ := by
  refine ⟨fun hP ↦ ?_, fun ⟨a₁₁, a₂₂, ha₁₁, ha₂₂, hP⟩ ↦
    hP ▸ linOpOfMat_isDendriformRotaBaxter_one ha₁₁ ha₂₂⟩
  obtain ⟨a₁₁, a₁₂, a₂₁, a₂₂, rfl⟩ := exists_linOpOfMat P
  rw [isRotaBaxter_iff_basis (dend2_1 K) (stdBasis2 K)] at hP
  rcases hP with ⟨hprec, hsucc⟩
  have hp00_0 : a₁₁ * a₁₁ = (a₁₁ + a₁₁ + 1) * a₁₁ := by
    simpa using congr_fun (hprec 0 0) 0
  have hp00_1 : (0 : K) = (a₁₁ + a₁₁ + 1) * a₁₂ := by
    simpa using congr_fun (hprec 0 0) 1
  have hp11_0 : a₂₁ * a₂₁ = 0 := by
    simpa using congr_fun (hprec 1 1) 0
  have hs01_1 : a₁₁ * a₂₂ = (a₁₁ + a₂₂ + 1) * a₂₂ := by
    simpa using congr_fun (hsucc 0 1) 1
  have ha₁₁ : a₁₁ = 0 ∨ a₁₁ = -1 := by
    have hfac : a₁₁ * (a₁₁ + 1) = 0 := by linear_combination -hp00_0
    rcases mul_eq_zero.mp hfac with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (eq_neg_of_add_eq_zero_left h1)
  have ha₁₂ : a₁₂ = 0 := by
    rcases ha₁₁ with h0 | h1
    · rw [h0] at hp00_1
      linear_combination -hp00_1
    · rw [h1] at hp00_1
      linear_combination hp00_1
  have ha₂₁ : a₂₁ = 0 := mul_self_eq_zero.mp hp11_0
  have ha₂₂ : a₂₂ = 0 ∨ a₂₂ = -1 := by
    have hfac : a₂₂ * (a₂₂ + 1) = 0 := by linear_combination -hs01_1
    rcases mul_eq_zero.mp hfac with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (eq_neg_of_add_eq_zero_left h1)
  exact ⟨a₁₁, a₂₂, ha₁₁, ha₂₂, by rw [ha₁₂, ha₂₁]⟩

/-- Classification of Rota–Baxter operators of weight `1` on `Dend_2^1` over `ℂ`. -/
theorem theorem_2_2_rotaBaxter_weight_one_complex (P : Vec2 ℂ →ₗ[ℂ] Vec2 ℂ) :
    IsRotaBaxter (dend2_1 ℂ) 1 P ↔
      ∃ a₁₁ a₂₂ : ℂ, (a₁₁ = 0 ∨ a₁₁ = -1) ∧ (a₂₂ = 0 ∨ a₂₂ = -1) ∧
        P = linOpOfMat a₁₁ 0 0 a₂₂ :=
  theorem_2_2_rotaBaxter_weight_one P

end RotaBaxterWeightOne

section Reynolds

private theorem linOpOfMat_isDendriformReynolds_nil {K : Type*} [CommRing K] (a₁₂ : K) :
    IsReynolds (dend2_1 K) (linOpOfMat 0 a₁₂ 0 0) := by
  rw [isReynolds_iff_basis (dend2_1 K) (stdBasis2 K)]
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> ext k <;> fin_cases k <;> simp
  · fin_cases i <;> fin_cases j <;> ext k <;> fin_cases k <;> simp

private theorem linOpOfMat_isDendriformReynolds_proj {K : Type*} [CommRing K] (a₂₂ : K) :
    IsReynolds (dend2_1 K) (linOpOfMat 1 0 0 a₂₂) := by
  rw [isReynolds_iff_basis (dend2_1 K) (stdBasis2 K)]
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> ext k <;> fin_cases k <;> simp
  · fin_cases i <;> fin_cases j <;> ext k <;> fin_cases k <;> simp

/-- Classification of Reynolds operators on `Dend_2^1` over an integral domain `K`. -/
theorem theorem_2_3_reynolds {K : Type*} [CommRing K] [NoZeroDivisors K]
    (P : Vec2 K →ₗ[K] Vec2 K) :
    IsReynolds (dend2_1 K) P ↔
      (∃ a₁₂ : K, P = linOpOfMat 0 a₁₂ 0 0) ∨ (∃ a₂₂ : K, P = linOpOfMat 1 0 0 a₂₂) := by
  refine ⟨fun hP ↦ ?_, ?_⟩
  · obtain ⟨a₁₁, a₁₂, a₂₁, a₂₂, rfl⟩ := exists_linOpOfMat P
    rw [isReynolds_iff_basis (dend2_1 K) (stdBasis2 K)] at hP
    rcases hP with ⟨hprec, hsucc⟩
    have hp00_0 : a₁₁ * a₁₁ = (a₁₁ + a₁₁ - a₁₁ * a₁₁) * a₁₁ := by
      simpa using congr_fun (hprec 0 0) 0
    have hp00_1 : (0 : K) = (a₁₁ + a₁₁ - a₁₁ * a₁₁) * a₁₂ := by
      simpa using congr_fun (hprec 0 0) 1
    have hp10_0 : a₂₁ * a₁₁ = (a₂₁ - a₂₁ * a₁₁) * a₁₁ := by
      simpa using congr_fun (hprec 1 0) 0
    have hs01_1 : a₁₁ * a₂₂ = (a₂₂ + a₁₁ - a₁₁ * a₂₂) * a₂₂ := by
      simpa using congr_fun (hsucc 0 1) 1
    have hs11_0 : (0 : K) = (a₂₁ - a₂₁ * a₂₂) * a₂₁ := by
      simpa using congr_fun (hsucc 1 1) 0
    have ha₁₁ : a₁₁ = 0 ∨ a₁₁ = 1 := by
      have hfac : a₁₁ * a₁₁ * (a₁₁ - 1) = 0 := by linear_combination hp00_0
      rcases mul_eq_zero.mp hfac with hsq | h1
      · exact Or.inl (mul_self_eq_zero.mp hsq)
      · exact Or.inr (sub_eq_zero.mp h1)
    rcases ha₁₁ with h0 | h1
    · have ha₂₂ : a₂₂ = 0 := by
        rw [h0] at hs01_1
        have hsq : a₂₂ * a₂₂ = 0 := by linear_combination -hs01_1
        exact mul_self_eq_zero.mp hsq
      have ha₂₁ : a₂₁ = 0 := by
        rw [ha₂₂] at hs11_0
        have hsq : a₂₁ * a₂₁ = 0 := by linear_combination -hs11_0
        exact mul_self_eq_zero.mp hsq
      exact Or.inl ⟨a₁₂, by rw [h0, ha₂₁, ha₂₂]⟩
    · have ha₂₁ : a₂₁ = 0 := by
        rw [h1] at hp10_0
        linear_combination hp10_0
      have ha₁₂ : a₁₂ = 0 := by
        rw [h1] at hp00_1
        linear_combination -hp00_1
      exact Or.inr ⟨a₂₂, by rw [h1, ha₁₂, ha₂₁]⟩
  · rintro (⟨a₁₂, hP⟩ | ⟨a₂₂, hP⟩)
    · exact hP ▸ linOpOfMat_isDendriformReynolds_nil a₁₂
    · exact hP ▸ linOpOfMat_isDendriformReynolds_proj a₂₂

/-- Classification of Reynolds operators on `Dend_2^1` over `ℂ`. -/
theorem theorem_2_3_reynolds_complex (P : Vec2 ℂ →ₗ[ℂ] Vec2 ℂ) :
    IsReynolds (dend2_1 ℂ) P ↔
      (∃ a₁₂ : ℂ, P = linOpOfMat 0 a₁₂ 0 0) ∨ (∃ a₂₂ : ℂ, P = linOpOfMat 1 0 0 a₂₂) :=
  theorem_2_3_reynolds P

end Reynolds

section Nijenhuis

private theorem linOpOfMat_isDendriformNijenhuis_diag {K : Type*} [CommRing K] (a₁₁ a₂₂ : K) :
    IsNijenhuis (dend2_1 K) (linOpOfMat a₁₁ 0 0 a₂₂) := by
  rw [isNijenhuis_iff_basis (dend2_1 K) (stdBasis2 K)]
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> ext k <;> fin_cases k <;> simp
  · fin_cases i <;> fin_cases j <;> ext k <;> fin_cases k <;> simp

private theorem linOpOfMat_isDendriformNijenhuis_upper {K : Type*} [CommRing K]
    (a₁₂ a₂₂ : K) :
    IsNijenhuis (dend2_1 K) (linOpOfMat a₂₂ a₁₂ 0 a₂₂) := by
  rw [isNijenhuis_iff_basis (dend2_1 K) (stdBasis2 K)]
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> ext k <;> fin_cases k <;> simp; ring
  · fin_cases i <;> fin_cases j <;> ext k <;> fin_cases k <;> simp; ring

/-- Classification of Nijenhuis operators on `Dend_2^1` over an integral domain `K`. -/
theorem theorem_2_4_nijenhuis {K : Type*} [CommRing K] [NoZeroDivisors K]
    (P : Vec2 K →ₗ[K] Vec2 K) :
    IsNijenhuis (dend2_1 K) P ↔
      (∃ a₁₁ a₂₂ : K, P = linOpOfMat a₁₁ 0 0 a₂₂) ∨
        (∃ a₁₂ a₂₂ : K, P = linOpOfMat a₂₂ a₁₂ 0 a₂₂) := by
  refine ⟨fun hP ↦ ?_, ?_⟩
  · obtain ⟨a₁₁, a₁₂, a₂₁, a₂₂, rfl⟩ := exists_linOpOfMat P
    rw [isNijenhuis_iff_basis (dend2_1 K) (stdBasis2 K)] at hP
    rcases hP with ⟨hprec, _⟩
    have hp00_1 : (0 : K) = a₁₁ * a₁₂ + -(a₁₂ * a₂₂) := by
      simpa using congr_fun (hprec 0 0) 1
    have hp11_0 : a₂₁ * a₂₁ = 0 := by
      simpa using congr_fun (hprec 1 1) 0
    have ha₂₁ : a₂₁ = 0 := mul_self_eq_zero.mp hp11_0
    have hfac : a₁₂ * (a₁₁ - a₂₂) = 0 := by linear_combination -hp00_1
    rcases mul_eq_zero.mp hfac with ha₁₂ | hdiff
    · exact Or.inl ⟨a₁₁, a₂₂, by rw [ha₁₂, ha₂₁]⟩
    · have ha₁₁ : a₁₁ = a₂₂ := sub_eq_zero.mp hdiff
      exact Or.inr ⟨a₁₂, a₂₂, by rw [ha₁₁, ha₂₁]⟩
  · rintro (⟨a₁₁, a₂₂, hP⟩ | ⟨a₁₂, a₂₂, hP⟩)
    · exact hP ▸ linOpOfMat_isDendriformNijenhuis_diag a₁₁ a₂₂
    · exact hP ▸ linOpOfMat_isDendriformNijenhuis_upper a₁₂ a₂₂

/-- Classification of Nijenhuis operators on `Dend_2^1` over `ℂ`. -/
theorem theorem_2_4_nijenhuis_complex (P : Vec2 ℂ →ₗ[ℂ] Vec2 ℂ) :
    IsNijenhuis (dend2_1 ℂ) P ↔
      (∃ a₁₁ a₂₂ : ℂ, P = linOpOfMat a₁₁ 0 0 a₂₂) ∨
        (∃ a₁₂ a₂₂ : ℂ, P = linOpOfMat a₂₂ a₁₂ 0 a₂₂) :=
  theorem_2_4_nijenhuis P

end Nijenhuis

section Averaging

private theorem linOpOfMat_isDendriformAveraging_nil {K : Type*} [CommRing K] (a₁₂ : K) :
    IsAveraging (dend2_1 K) (linOpOfMat 0 a₁₂ 0 0) := by
  rw [isAveraging_iff_basis (dend2_1 K) (stdBasis2 K)]
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> ext k <;> fin_cases k <;> simp
  · fin_cases i <;> fin_cases j <;> ext k <;> fin_cases k <;> simp
  · fin_cases i <;> fin_cases j <;> ext k <;> fin_cases k <;> simp
  · fin_cases i <;> fin_cases j <;> ext k <;> fin_cases k <;> simp

private theorem linOpOfMat_isDendriformAveraging_proj {K : Type*} [CommRing K] (a₁₁ : K) :
    IsAveraging (dend2_1 K) (linOpOfMat a₁₁ 0 0 0) := by
  rw [isAveraging_iff_basis (dend2_1 K) (stdBasis2 K)]
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> ext k <;> fin_cases k <;> simp
  · fin_cases i <;> fin_cases j <;> ext k <;> fin_cases k <;> simp
  · fin_cases i <;> fin_cases j <;> ext k <;> fin_cases k <;> simp
  · fin_cases i <;> fin_cases j <;> ext k <;> fin_cases k <;> simp

private theorem linOpOfMat_isDendriformAveraging_scalar {K : Type*} [CommRing K] (a₂₂ : K) :
    IsAveraging (dend2_1 K) (linOpOfMat a₂₂ 0 0 a₂₂) := by
  rw [isAveraging_iff_basis (dend2_1 K) (stdBasis2 K)]
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> ext k <;> fin_cases k <;> simp
  · fin_cases i <;> fin_cases j <;> ext k <;> fin_cases k <;> simp
  · fin_cases i <;> fin_cases j <;> ext k <;> fin_cases k <;> simp
  · fin_cases i <;> fin_cases j <;> ext k <;> fin_cases k <;> simp

/-- Classification of averaging operators on `Dend_2^1` over an integral domain `K`. -/
theorem theorem_2_5_averaging {K : Type*} [CommRing K] [NoZeroDivisors K]
    (P : Vec2 K →ₗ[K] Vec2 K) :
    IsAveraging (dend2_1 K) P ↔
      (∃ a₁₂ : K, P = linOpOfMat 0 a₁₂ 0 0) ∨
        (∃ a₁₁ : K, P = linOpOfMat a₁₁ 0 0 0) ∨
        (∃ a₂₂ : K, P = linOpOfMat a₂₂ 0 0 a₂₂) := by
  refine ⟨fun hP ↦ ?_, ?_⟩
  · obtain ⟨a₁₁, a₁₂, a₂₁, a₂₂, rfl⟩ := exists_linOpOfMat P
    rw [isAveraging_iff_basis (dend2_1 K) (stdBasis2 K)] at hP
    rcases hP with ⟨hpr, _, hsr, _⟩
    have hpr00_1 : (0 : K) = a₁₁ * a₁₂ := by
      simpa using congr_fun (hpr 0 0) 1
    have hpr11_0 : a₂₁ * a₂₁ = 0 := by
      simpa using congr_fun (hpr 1 1) 0
    have hsr01_1 : a₁₁ * a₂₂ = a₂₂ * a₂₂ := by
      simpa using congr_fun (hsr 0 1) 1
    have ha₂₁ : a₂₁ = 0 := mul_self_eq_zero.mp hpr11_0
    have hprod₁ : a₁₁ * a₁₂ = 0 := hpr00_1.symm
    have hprod₂ : a₂₂ * (a₁₁ - a₂₂) = 0 := by linear_combination hsr01_1
    rcases mul_eq_zero.mp hprod₁ with ha₁₁ | ha₁₂
    · have ha₂₂ : a₂₂ = 0 := by
        rw [ha₁₁] at hprod₂
        have hsq : a₂₂ * a₂₂ = 0 := by linear_combination -hprod₂
        exact mul_self_eq_zero.mp hsq
      exact Or.inl ⟨a₁₂, by rw [ha₁₁, ha₂₁, ha₂₂]⟩
    · rcases mul_eq_zero.mp hprod₂ with ha₂₂ | hdiff
      · exact Or.inr (Or.inl ⟨a₁₁, by rw [ha₁₂, ha₂₁, ha₂₂]⟩)
      · have ha₁₁ : a₁₁ = a₂₂ := sub_eq_zero.mp hdiff
        exact Or.inr (Or.inr ⟨a₂₂, by rw [ha₁₁, ha₁₂, ha₂₁]⟩)
  · rintro (⟨a₁₂, hP⟩ | ⟨a₁₁, hP⟩ | ⟨a₂₂, hP⟩)
    · exact hP ▸ linOpOfMat_isDendriformAveraging_nil a₁₂
    · exact hP ▸ linOpOfMat_isDendriformAveraging_proj a₁₁
    · exact hP ▸ linOpOfMat_isDendriformAveraging_scalar a₂₂

/-- Classification of averaging operators on `Dend_2^1` over `ℂ`. -/
theorem theorem_2_5_averaging_complex (P : Vec2 ℂ →ₗ[ℂ] Vec2 ℂ) :
    IsAveraging (dend2_1 ℂ) P ↔
      (∃ a₁₂ : ℂ, P = linOpOfMat 0 a₁₂ 0 0) ∨
        (∃ a₁₁ : ℂ, P = linOpOfMat a₁₁ 0 0 0) ∨
        (∃ a₂₂ : ℂ, P = linOpOfMat a₂₂ 0 0 a₂₂) :=
  theorem_2_5_averaging P

end Averaging

end

end Papers.arxiv_2411_15358
