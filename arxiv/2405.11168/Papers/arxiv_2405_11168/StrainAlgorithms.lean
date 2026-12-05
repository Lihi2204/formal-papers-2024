module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alphonse Finel, "A fast and robust discrete
   FFT-based solver for computational homogenization", arXiv:2405.11168,
   https://arxiv.org/abs/2405.11168v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_11168.Algorithms

import Mathlib.Tactic.Ring

/-!
# Strain-Based Green Operators, Lippmann–Schwinger Equations, and Algorithm 2

Section 2.6 of Finel (`arXiv:2405.11168`, lines 1029–1133): strain Green operators
`tetStrainGreenD` ($G^d$), `tetStrainGreenND` ($G^{nd}$), and `tetGamma` ($\Gamma$); projection
identities (`tetStrainGreen_proj_T1`, `tetStrainGreen_proj_T2`); Lippmann–Schwinger updates
(`strainLippmannSchwinger1_of_eq`, repaired `strainStressStepT2_repaired`, $\Gamma$ updates); and
Algorithm 2 (`strainSchemeStep_fixedEps`, `strainSchemeStep_appliedStress`) with $n$-step
`Nat.iterate` equivalence to `alg:dep`, reality preservation, and fixed-point theorems.

## Formalization Notes
* In `\eqref{eq:Lippmann_Schwinger_strain_2}` (`main.tex` line 1074), the second line prints
  $\delta\epsilon^{(T1)}_{(n)}(\underline{q})$ instead of
  $\delta\epsilon^{(T2)}_{(n)}(\underline{q})$; formalized as `strainStressStepT2_repaired` and
  refuted as written in `strainStressStepT2_literal_counterexample`.
-/

public section
namespace Papers.arxiv_2405_11168
open Matrix
open scoped BigOperators ComplexConjugate

/-! ### 1. Strain Green Tensors `G^d`, `G^{nd}`, Symmetries, and `Γ` -/

section ComplexTensorActions
variable (G G₁ G₂ : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℂ)
  (Γ Γ₁ Γ₂ : Fin 3 → Fin 3 → Fin 3 → ℂ) (A B : Matrix (Fin 3) (Fin 3) ℂ) (u v : Fin 3 → ℂ) (c : ℂ)

/-- Double contraction $G : A$ of a complex 4th-order tensor with a $3 \times 3$ matrix. -/
noncomputable def applyComplexTensor : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j ↦ ∑ k : Fin 3, ∑ l : Fin 3, G i j k l * A k l
theorem applyComplexTensor_def : applyComplexTensor G A =
    Matrix.of fun i j ↦ ∑ k : Fin 3, ∑ l : Fin 3, G i j k l * A k l := by rfl
@[simp, grind =] theorem applyComplexTensor_apply (i j : Fin 3) :
    applyComplexTensor G A i j = ∑ k : Fin 3, ∑ l : Fin 3, G i j k l * A k l := by rfl
@[simp] theorem applyComplexTensor_zero_left :
    applyComplexTensor (0 : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℂ) A = 0 := by ext i j; simp
@[simp] theorem applyComplexTensor_zero_right : applyComplexTensor G 0 = 0 := by ext i j; simp
theorem applyComplexTensor_add_left : applyComplexTensor (G₁ + G₂) A =
    applyComplexTensor G₁ A + applyComplexTensor G₂ A := by
  ext i j; simp [add_mul, Finset.sum_add_distrib]
theorem applyComplexTensor_add_right : applyComplexTensor G (A + B) =
    applyComplexTensor G A + applyComplexTensor G B := by
  ext i j; simp [mul_add, Finset.sum_add_distrib]
theorem applyComplexTensor_sub_left : applyComplexTensor (G₁ - G₂) A =
    applyComplexTensor G₁ A - applyComplexTensor G₂ A := by
  ext i j; simp [sub_mul, Finset.sum_sub_distrib]
theorem applyComplexTensor_sub_right : applyComplexTensor G (A - B) =
    applyComplexTensor G A - applyComplexTensor G B := by
  ext i j; simp [mul_sub, Finset.sum_sub_distrib]
theorem applyComplexTensor_smul_left : applyComplexTensor (c • G) A =
    c • applyComplexTensor G A := by ext i j; simp [mul_assoc, Finset.mul_sum]
theorem applyComplexTensor_smul_right : applyComplexTensor G (c • A) =
    c • applyComplexTensor G A := by ext i j; simp [mul_left_comm _ c, Finset.mul_sum]
theorem applyComplexTensor_ofReal (W : Elasticity.FourthOrderTensor (Fin 3)) :
    applyComplexTensor (fun i j k l ↦ (W i j k l : ℂ)) A = Elasticity.applyMatrixComplex W A := by
  ext i j; simp [Elasticity.applyMatrixComplex_apply]

/-- Entrywise complex conjugate $\overline{G}$ of a complex 4th-order tensor. -/
noncomputable def conjComplexTensor : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℂ :=
  fun i j k l ↦ star (G i j k l)
theorem conjComplexTensor_def : conjComplexTensor G = fun i j k l ↦ star (G i j k l) := by rfl
@[simp, grind =] theorem conjComplexTensor_apply (i j k l : Fin 3) :
    conjComplexTensor G i j k l = star (G i j k l) := by rfl
@[simp] theorem conjComplexTensor_conjComplexTensor :
    conjComplexTensor (conjComplexTensor G) = G := by funext i j k l; simp
@[simp] theorem conjComplexTensor_zero :
    conjComplexTensor (0 : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℂ) = 0 := by funext i j k l; simp
theorem conjComplexTensor_add : conjComplexTensor (G₁ + G₂) =
    conjComplexTensor G₁ + conjComplexTensor G₂ := by funext i j k l; simp
theorem conjComplexTensor_sub : conjComplexTensor (G₁ - G₂) =
    conjComplexTensor G₁ - conjComplexTensor G₂ := by funext i j k l; simp
theorem conjComplexTensor_smul :
    conjComplexTensor (c • G) = star c • conjComplexTensor G := by funext i j k l; simp

/-- Single contraction $\Gamma \cdot v$ of a 3rd-order tensor with $v \in \mathbb{C}^3$. -/
noncomputable def applyTetGamma : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j ↦ ∑ k : Fin 3, Γ i j k * v k
theorem applyTetGamma_def : applyTetGamma Γ v = Matrix.of fun i j ↦ ∑ k, Γ i j k * v k := by rfl
@[simp, grind =] theorem applyTetGamma_apply (i j : Fin 3) :
    applyTetGamma Γ v i j = ∑ k : Fin 3, Γ i j k * v k := by rfl
@[simp] theorem applyTetGamma_zero_left :
    applyTetGamma (0 : Fin 3 → Fin 3 → Fin 3 → ℂ) v = 0 := by ext i j; simp
@[simp] theorem applyTetGamma_zero_right : applyTetGamma Γ 0 = 0 := by ext i j; simp
theorem applyTetGamma_add_left : applyTetGamma (Γ₁ + Γ₂) v =
    applyTetGamma Γ₁ v + applyTetGamma Γ₂ v := by ext i j; simp [add_mul, Finset.sum_add_distrib]
theorem applyTetGamma_add_right : applyTetGamma Γ (u + v) =
    applyTetGamma Γ u + applyTetGamma Γ v := by ext i j; simp [mul_add, Finset.sum_add_distrib]
theorem applyTetGamma_sub_left : applyTetGamma (Γ₁ - Γ₂) v =
    applyTetGamma Γ₁ v - applyTetGamma Γ₂ v := by ext i j; simp [sub_mul, Finset.sum_sub_distrib]
theorem applyTetGamma_sub_right : applyTetGamma Γ (u - v) =
    applyTetGamma Γ u - applyTetGamma Γ v := by ext i j; simp [mul_sub, Finset.sum_sub_distrib]
theorem applyTetGamma_smul_left : applyTetGamma (c • Γ) v =
    c • applyTetGamma Γ v := by ext i j; simp [mul_assoc, Finset.mul_sum]
theorem applyTetGamma_smul_right : applyTetGamma Γ (c • v) =
    c • applyTetGamma Γ v := by ext i j; simp [mul_left_comm _ c, Finset.mul_sum]

/-- Entrywise complex conjugate $\overline{\Gamma}$ of a complex 3rd-order tensor. -/
noncomputable def conjTetGamma : Fin 3 → Fin 3 → Fin 3 → ℂ := fun i j k ↦ star (Γ i j k)
theorem conjTetGamma_def : conjTetGamma Γ = fun i j k ↦ star (Γ i j k) := by rfl
@[simp, grind =] theorem conjTetGamma_apply (i j k : Fin 3) :
    conjTetGamma Γ i j k = star (Γ i j k) := by rfl
@[simp] theorem conjTetGamma_conjTetGamma :
    conjTetGamma (conjTetGamma Γ) = Γ := by funext i j k; simp
@[simp] theorem conjTetGamma_zero :
    conjTetGamma (0 : Fin 3 → Fin 3 → Fin 3 → ℂ) = 0 := by funext i j k; simp
theorem conjTetGamma_add :
    conjTetGamma (Γ₁ + Γ₂) = conjTetGamma Γ₁ + conjTetGamma Γ₂ := by funext i j k; simp
theorem conjTetGamma_sub :
    conjTetGamma (Γ₁ - Γ₂) = conjTetGamma Γ₁ - conjTetGamma Γ₂ := by funext i j k; simp
theorem conjTetGamma_smul :
    conjTetGamma (c • Γ) = star c • conjTetGamma Γ := by funext i j k; simp
end ComplexTensorActions

section StrainGreenAndGamma
variable (lam0 : Elasticity.FourthOrderTensor (Fin 3))
private lemma star_ofReal_eq (x : ℝ) : star (x : ℂ) = (x : ℂ) := by
  rw [Complex.star_def, Complex.conj_ofReal]
private lemma star_inv_four : star (1 / 4 : ℂ) = 1 / 4 := by simp
private lemma star_inv_two : star (1 / 2 : ℂ) = 1 / 2 := by simp

/-- Diagonal tetrahedral strain Green tensor $G^d_{ijkl}(\underline{q})$
(`eq:strain_based_Green_functions_tetrahedral_stencil`). -/
noncomputable def tetStrainGreenD (q : Fin 3 → ℝ) (i j k l : Fin 3) : ℂ := (1 / 4 : ℂ) *
  (tetSymbol q i * (tetGreen lam0 q j k : ℂ) * star (tetSymbol q l) +
   tetSymbol q j * (tetGreen lam0 q i k : ℂ) * star (tetSymbol q l) +
   tetSymbol q i * (tetGreen lam0 q j l : ℂ) * star (tetSymbol q k) +
   tetSymbol q j * (tetGreen lam0 q i l : ℂ) * star (tetSymbol q k))
theorem tetStrainGreenD_def (q : Fin 3 → ℝ) : tetStrainGreenD lam0 q = fun i j k l ↦
    (1 / 4 : ℂ) * (tetSymbol q i * (tetGreen lam0 q j k : ℂ) * star (tetSymbol q l) +
      tetSymbol q j * (tetGreen lam0 q i k : ℂ) * star (tetSymbol q l) +
      tetSymbol q i * (tetGreen lam0 q j l : ℂ) * star (tetSymbol q k) +
      tetSymbol q j * (tetGreen lam0 q i l : ℂ) * star (tetSymbol q k)) := by rfl
@[simp, grind =] theorem tetStrainGreenD_apply (q : Fin 3 → ℝ) (i j k l : Fin 3) :
    tetStrainGreenD lam0 q i j k l = (1 / 4 : ℂ) *
      (tetSymbol q i * (tetGreen lam0 q j k : ℂ) * star (tetSymbol q l) +
       tetSymbol q j * (tetGreen lam0 q i k : ℂ) * star (tetSymbol q l) +
       tetSymbol q i * (tetGreen lam0 q j l : ℂ) * star (tetSymbol q k) +
       tetSymbol q j * (tetGreen lam0 q i l : ℂ) * star (tetSymbol q k)) := by rfl
@[simp] theorem tetStrainGreenD_zero : tetStrainGreenD lam0 0 = 0 := by funext i j k l; simp
theorem tetStrainGreenD_piMode {N : Fin 3 → ℕ} [∀ i, NeZero (N i)] (hN : ∀ i, Even (N i)) :
    tetStrainGreenD lam0 (qVec N (piMode N)) = 0 := by
  funext i j k l; simp [tetSymbol_piMode N hN]
theorem tetStrainGreenD_symm_12 (q : Fin 3 → ℝ) (i j k l : Fin 3) :
    tetStrainGreenD lam0 q i j k l = tetStrainGreenD lam0 q j i k l := by simp; ring
theorem tetStrainGreenD_symm_34 (q : Fin 3 → ℝ) (i j k l : Fin 3) :
    tetStrainGreenD lam0 q i j k l = tetStrainGreenD lam0 q i j l k := by simp; ring
theorem tetStrainGreenD_herm {lam0 : Elasticity.FourthOrderTensor (Fin 3)}
    (hlam0 : Elasticity.HasMajorSymm lam0) (q : Fin 3 → ℝ) (i j k l : Fin 3) :
    tetStrainGreenD lam0 q i j k l = star (tetStrainGreenD lam0 q k l i j) := by
  have hΩ := isSymm_tetGreen hlam0 q
  simp only [tetStrainGreenD_apply, star_mul', star_add, star_star, star_ofReal_eq, star_inv_four,
    hΩ.apply l i, hΩ.apply k i, hΩ.apply l j, hΩ.apply k j]; ring

/-- Non-diagonal tetrahedral strain Green tensor $G^{nd}_{ijkl}(\underline{q})$
(`eq:strain_based_Green_functions_tetrahedral_stencil`). -/
noncomputable def tetStrainGreenND (q : Fin 3 → ℝ) (i j k l : Fin 3) : ℂ := -(1 / 4 : ℂ) *
  (tetSymbol q i * (tetGreen lam0 q j k : ℂ) * tetSymbol q l +
   tetSymbol q j * (tetGreen lam0 q i k : ℂ) * tetSymbol q l +
   tetSymbol q i * (tetGreen lam0 q j l : ℂ) * tetSymbol q k +
   tetSymbol q j * (tetGreen lam0 q i l : ℂ) * tetSymbol q k)
theorem tetStrainGreenND_def (q : Fin 3 → ℝ) : tetStrainGreenND lam0 q = fun i j k l ↦
    -(1 / 4 : ℂ) * (tetSymbol q i * (tetGreen lam0 q j k : ℂ) * tetSymbol q l +
      tetSymbol q j * (tetGreen lam0 q i k : ℂ) * tetSymbol q l +
      tetSymbol q i * (tetGreen lam0 q j l : ℂ) * tetSymbol q k +
      tetSymbol q j * (tetGreen lam0 q i l : ℂ) * tetSymbol q k) := by rfl
@[simp, grind =] theorem tetStrainGreenND_apply (q : Fin 3 → ℝ) (i j k l : Fin 3) :
    tetStrainGreenND lam0 q i j k l = -(1 / 4 : ℂ) *
      (tetSymbol q i * (tetGreen lam0 q j k : ℂ) * tetSymbol q l +
       tetSymbol q j * (tetGreen lam0 q i k : ℂ) * tetSymbol q l +
       tetSymbol q i * (tetGreen lam0 q j l : ℂ) * tetSymbol q k +
       tetSymbol q j * (tetGreen lam0 q i l : ℂ) * tetSymbol q k) := by rfl
@[simp] theorem tetStrainGreenND_zero : tetStrainGreenND lam0 0 = 0 := by funext i j k l; simp
theorem tetStrainGreenND_piMode {N : Fin 3 → ℕ} [∀ i, NeZero (N i)] (hN : ∀ i, Even (N i)) :
    tetStrainGreenND lam0 (qVec N (piMode N)) = 0 := by
  funext i j k l; simp [tetSymbol_piMode N hN]
theorem tetStrainGreenND_symm_12 (q : Fin 3 → ℝ) (i j k l : Fin 3) :
    tetStrainGreenND lam0 q i j k l = tetStrainGreenND lam0 q j i k l := by simp; ring
theorem tetStrainGreenND_symm_34 (q : Fin 3 → ℝ) (i j k l : Fin 3) :
    tetStrainGreenND lam0 q i j k l = tetStrainGreenND lam0 q i j l k := by simp; ring
theorem tetStrainGreenND_symm_major {lam0 : Elasticity.FourthOrderTensor (Fin 3)}
    (hlam0 : Elasticity.HasMajorSymm lam0) (q : Fin 3 → ℝ) (i j k l : Fin 3) :
    tetStrainGreenND lam0 q i j k l = tetStrainGreenND lam0 q k l i j := by
  have hΩ := isSymm_tetGreen hlam0 q
  simp only [tetStrainGreenND_apply, hΩ.apply l i, hΩ.apply k i, hΩ.apply l j, hΩ.apply k j]; ring

private lemma conjSign_mul_pair {N : Fin 3 → ℕ} (h : Cell N) (a b : ℂ) :
    (conjSign N h * a) * (conjSign N h * b) = a * b := by
  rw [mul_mul_mul_comm, conjSign_sq, one_mul]
private lemma conjSign_mul_triple {N : Fin 3 → ℕ} (h : Cell N) (a b c : ℂ) :
    (conjSign N h * a) * b * (conjSign N h * c) = a * b * c := by
  rw [mul_assoc, mul_left_comm b, conjSign_mul_pair, ← mul_assoc]
theorem tetStrainGreenD_qVec_neg {N : Fin 3 → ℕ} [∀ i, NeZero (N i)] (h : Cell N) :
    tetStrainGreenD lam0 (qVec N (-h)) = conjComplexTensor (tetStrainGreenD lam0 (qVec N h)) := by
  funext i j k l; simp only [tetStrainGreenD_apply, conjComplexTensor_apply, tetGreen_qVec_neg,
    tetSymbol_qVec_neg, star_mul', star_add, star_conjSign, star_star, star_ofReal_eq,
    star_inv_four, conjSign_mul_triple]
theorem tetStrainGreenND_qVec_neg {N : Fin 3 → ℕ} [∀ i, NeZero (N i)] (h : Cell N) :
    tetStrainGreenND lam0 (qVec N (-h)) =
      conjComplexTensor (tetStrainGreenND lam0 (qVec N h)) := by
  funext i j k l; simp only [tetStrainGreenND_apply, conjComplexTensor_apply, tetGreen_qVec_neg,
    tetSymbol_qVec_neg, star_mul', star_add, star_neg, star_ofReal_eq, star_inv_four,
    conjSign_mul_triple]

/-- Third-order strain-divergence Green operator $\Gamma_{ijk}(\underline{q})$ (`main.tex` L1091).
-/
noncomputable def tetGamma (q : Fin 3 → ℝ) (i j k : Fin 3) : ℂ := (1 / 2 : ℂ) *
  (tetSymbol q i * (tetGreen lam0 q j k : ℂ) + tetSymbol q j * (tetGreen lam0 q i k : ℂ))
theorem tetGamma_def (q : Fin 3 → ℝ) : tetGamma lam0 q = fun i j k ↦ (1 / 2 : ℂ) *
    (tetSymbol q i * (tetGreen lam0 q j k : ℂ) +
      tetSymbol q j * (tetGreen lam0 q i k : ℂ)) := by rfl
@[simp, grind =] theorem tetGamma_apply (q : Fin 3 → ℝ) (i j k : Fin 3) : tetGamma lam0 q i j k =
    (1 / 2 : ℂ) * (tetSymbol q i * (tetGreen lam0 q j k : ℂ) +
      tetSymbol q j * (tetGreen lam0 q i k : ℂ)) := by rfl
theorem tetGamma_symm_12 (q : Fin 3 → ℝ) (i j k : Fin 3) :
    tetGamma lam0 q i j k = tetGamma lam0 q j i k := by simp; ring
@[simp] theorem tetGamma_zero : tetGamma lam0 0 = 0 := by funext i j k; simp
theorem tetGamma_piMode {N : Fin 3 → ℕ} [∀ i, NeZero (N i)] (hN : ∀ i, Even (N i)) :
    tetGamma lam0 (qVec N (piMode N)) = 0 := by funext i j k; simp [tetSymbol_piMode N hN]
theorem tetGamma_qVec_neg {N : Fin 3 → ℕ} [∀ i, NeZero (N i)] (h : Cell N) :
    tetGamma lam0 (qVec N (-h)) = conjSign N h • conjTetGamma (tetGamma lam0 (qVec N h)) := by
  funext i j k; simp only [tetGamma_apply, Pi.smul_apply, smul_eq_mul, conjTetGamma_apply,
    tetGreen_qVec_neg, tetSymbol_qVec_neg, star_mul', star_add, star_ofReal_eq, star_inv_two]
  ring
end StrainGreenAndGamma

/-! ### 2. Contraction and Projection Identities -/

section ContractionAndProjection
theorem applyTetGamma_eq_symmProd (lam0 : Elasticity.FourthOrderTensor (Fin 3)) (q : Fin 3 → ℝ)
    (v : Fin 3 → ℂ) : applyTetGamma (tetGamma lam0 q) v =
      symmProd (tetSymbol q) ((tetGreen lam0 q).map Complex.ofReal *ᵥ v) := by
  ext i j; simp only [applyTetGamma_apply, tetGamma_apply, symmProd_apply, Matrix.mulVec,
    dotProduct, Matrix.map_apply, add_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)
    (Finset.sum_congr rfl fun _ _ ↦ by ring)

theorem applyTetGamma_conj_eq_symmProd (lam0 : Elasticity.FourthOrderTensor (Fin 3))
    (q : Fin 3 → ℝ) (v : Fin 3 → ℂ) : applyTetGamma (conjTetGamma (tetGamma lam0 q)) v =
      -(symmProd (fun i ↦ -star (tetSymbol q i))
        ((tetGreen lam0 q).map Complex.ofReal *ᵥ v)) := by
  ext i j; simp only [applyTetGamma_apply, conjTetGamma_apply, tetGamma_apply, Matrix.neg_apply,
    symmProd_apply, Matrix.mulVec, dotProduct, Matrix.map_apply, star_mul', star_add,
    star_ofReal_eq, star_inv_two, mul_add, add_mul, Finset.sum_add_distrib, Finset.mul_sum,
    neg_add, ← Finset.sum_neg_distrib]
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)
    (Finset.sum_congr rfl fun _ _ ↦ by ring)

private noncomputable def quadTensor (s : ℂ) (a b : Fin 3 → ℂ) (Ω : Matrix (Fin 3) (Fin 3) ℝ)
    (i j k l : Fin 3) : ℂ := s * (1 / 4 : ℂ) * (a i * (Ω j k : ℂ) * b l +
  a j * (Ω i k : ℂ) * b l + a i * (Ω j l : ℂ) * b k + a j * (Ω i l : ℂ) * b k)

private lemma applyComplexTensor_quadTensor_of_isSymm (s : ℂ) (a b : Fin 3 → ℂ)
    (Ω : Matrix (Fin 3) (Fin 3) ℝ) {S : Matrix (Fin 3) (Fin 3) ℂ} (hS : S.IsSymm) :
    applyComplexTensor (quadTensor s a b Ω) S = s • applyTetGamma
      (fun i j k ↦ (1 / 2 : ℂ) * (a i * (Ω j k : ℂ) + a j * (Ω i k : ℂ))) (S *ᵥ b) := by
  ext i j
  have hp (u : Fin 3 → ℂ) : (∑ k, ∑ l, s * (1 / 4 : ℂ) * (u k * b l) * S k l) +
      (∑ k, ∑ l, s * (1 / 4 : ℂ) * (u l * b k) * S k l) =
      ∑ k, ∑ l, s * ((1 / 2 : ℂ) * (u k * (S k l * b l))) := by
    rw [Finset.sum_comm (f := fun k l ↦ s * (1 / 4 : ℂ) * (u l * b k) * S k l),
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ (Finset.sum_add_distrib).symm.trans
      (Finset.sum_congr rfl fun l _ ↦ by rw [hS.apply l k]; ring)
  simp only [applyComplexTensor_apply, quadTensor, Matrix.smul_apply, smul_eq_mul,
    applyTetGamma_apply, Matrix.mulVec, dotProduct, mul_add, add_mul, Finset.sum_add_distrib,
    Finset.mul_sum]
  have h1 := hp (fun k ↦ a i * (Ω j k : ℂ)); have h2 := hp (fun k ↦ a j * (Ω i k : ℂ))
  simp only [mul_assoc] at h1 h2 ⊢; linear_combination h1 + h2

/-- Contraction of $(G^d, G^{nd})$ with symmetric tensors reduces to $\Gamma$
(`eq:Lippmann_Schwinger_strain_3`). -/
theorem applyComplexTensor_tetStrainGreen_add (lam0 : Elasticity.FourthOrderTensor (Fin 3))
    (q : Fin 3 → ℝ) {S₁ S₂ : Matrix (Fin 3) (Fin 3) ℂ} (hS₁ : S₁.IsSymm) (hS₂ : S₂.IsSymm) :
    applyComplexTensor (tetStrainGreenD lam0 q) S₁ +
        applyComplexTensor (tetStrainGreenND lam0 q) S₂ =
      applyTetGamma (tetGamma lam0 q) (S₁ *ᵥ star (tetSymbol q) - S₂ *ᵥ tetSymbol q) := by
  rw [show tetStrainGreenD lam0 q = quadTensor 1 (tetSymbol q) (star (tetSymbol q))
        (tetGreen lam0 q) by funext i j k l; simp [quadTensor],
    show tetStrainGreenND lam0 q = quadTensor (-1) (tetSymbol q) (tetSymbol q) (tetGreen lam0 q)
      by funext i j k l; simp [quadTensor],
    applyComplexTensor_quadTensor_of_isSymm _ _ _ _ hS₁,
    applyComplexTensor_quadTensor_of_isSymm _ _ _ _ hS₂, ← tetGamma_def, one_smul, neg_one_smul,
    ← sub_eq_add_neg, applyTetGamma_sub_right]

/-- Conjugate contraction of $(\overline{G^{nd}}, \overline{G^d})$ with symmetric tensors
reduces to $-\overline{\Gamma}$ (`eq:Lippmann_Schwinger_strain_3`). -/
theorem applyComplexTensor_conj_tetStrainGreen_add (lam0 : Elasticity.FourthOrderTensor (Fin 3))
    (q : Fin 3 → ℝ) {S₁ S₂ : Matrix (Fin 3) (Fin 3) ℂ} (hS₁ : S₁.IsSymm) (hS₂ : S₂.IsSymm) :
    applyComplexTensor (conjComplexTensor (tetStrainGreenND lam0 q)) S₁ +
        applyComplexTensor (conjComplexTensor (tetStrainGreenD lam0 q)) S₂ =
      -(applyTetGamma (conjTetGamma (tetGamma lam0 q))
        (S₁ *ᵥ star (tetSymbol q) - S₂ *ᵥ tetSymbol q)) := by
  have hcgam : conjTetGamma (tetGamma lam0 q) = fun i j k ↦ (1 / 2 : ℂ) * (star (tetSymbol q) i *
      (tetGreen lam0 q j k : ℂ) + star (tetSymbol q) j * (tetGreen lam0 q i k : ℂ)) := by
    funext i j k; simp [star_ofReal_eq]
  rw [show conjComplexTensor (tetStrainGreenND lam0 q) = quadTensor (-1) (star (tetSymbol q))
        (star (tetSymbol q)) (tetGreen lam0 q) by
      funext i j k l; simp [quadTensor, star_ofReal_eq],
    show conjComplexTensor (tetStrainGreenD lam0 q) = quadTensor 1 (star (tetSymbol q))
        (tetSymbol q) (tetGreen lam0 q) by funext i j k l; simp [quadTensor, star_ofReal_eq],
    applyComplexTensor_quadTensor_of_isSymm _ _ _ _ hS₁,
    applyComplexTensor_quadTensor_of_isSymm _ _ _ _ hS₂, ← hcgam, neg_one_smul, one_smul,
    applyTetGamma_sub_right, neg_sub, sub_eq_add_neg, add_comm]

private lemma isSymm_applyMatrixComplex {lam0 : Elasticity.FourthOrderTensor (Fin 3)}
    (hlam0 : Elasticity.HasMinorSymm lam0) (A : Matrix (Fin 3) (Fin 3) ℂ) :
    (Elasticity.applyMatrixComplex lam0 A).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, Elasticity.applyMatrixComplex_apply]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by
    rw [(Elasticity.hasMinorSymm_iff.mp hlam0 j i k l).1]
private lemma symmProd_neg_left (a b : Fin 3 → ℂ) :
    symmProd (fun i ↦ -a i) b = -symmProd a b := by ext i j; simp [symmProd_apply]; ring
private lemma symmProd_neg_right (a b : Fin 3 → ℂ) :
    symmProd a (-b) = -symmProd a b := by ext i j; simp [symmProd_apply]; ring
private lemma applyMatrixComplex_zero (lam0 : Elasticity.FourthOrderTensor (Fin 3)) :
    Elasticity.applyMatrixComplex lam0 0 = 0 := by
  ext i j; simp [Elasticity.applyMatrixComplex_apply]
private lemma applyMatrixComplex_neg (lam0 : Elasticity.FourthOrderTensor (Fin 3))
    (A : Matrix (Fin 3) (Fin 3) ℂ) : Elasticity.applyMatrixComplex lam0 (-A) =
      -Elasticity.applyMatrixComplex lam0 A := by
  ext i j; simp [Elasticity.applyMatrixComplex_apply, Finset.sum_neg_distrib]
private lemma applyMatrixComplex_add' (lam0 : Elasticity.FourthOrderTensor (Fin 3))
    (A B : Matrix (Fin 3) (Fin 3) ℂ) : Elasticity.applyMatrixComplex lam0 (A + B) =
      Elasticity.applyMatrixComplex lam0 A + Elasticity.applyMatrixComplex lam0 B := by
  ext i j; simp [Elasticity.applyMatrixComplex_apply, mul_add, Finset.sum_add_distrib]

section Proj
variable {lam0 : Elasticity.FourthOrderTensor (Fin 3)} (hlam0 : Elasticity.HasMinorSymm lam0)
  (hellip : ∀ n : Fin 3 → ℝ, n ≠ 0 → (Elasticity.acousticTensor lam0 n).PosDef)
include hlam0 hellip

/-- Projection/cancellation identity for the $T1$ strain Green operators (`main.tex` L1063). -/
theorem tetStrainGreen_proj_T1 (q : Fin 3 → ℝ) (uHat : Fin 3 → ℂ) :
    applyComplexTensor (tetStrainGreenD lam0 q)
          (Elasticity.applyMatrixComplex lam0 (symmProd (tetSymbol q) uHat)) +
        applyComplexTensor (tetStrainGreenND lam0 q)
          (Elasticity.applyMatrixComplex lam0 (symmProd (fun i ↦ -star (tetSymbol q i)) uHat)) =
      symmProd (tetSymbol q) uHat := by
  by_cases hq : tetSymbol q = 0
  · rw [show (fun i ↦ -star (tetSymbol q i)) = 0 by ext i; simp [hq], hq,
      symmProd_zero_left, applyMatrixComplex_zero]; simp
  · rw [applyComplexTensor_tetStrainGreen_add lam0 q (isSymm_applyMatrixComplex hlam0 _)
        (isSymm_applyMatrixComplex hlam0 _), symmProd_neg_left, applyMatrixComplex_neg,
      Matrix.neg_mulVec, sub_neg_eq_add, applyTetGamma_eq_symmProd,
      tetGreen_apply_inv_cancel hlam0 hellip q uHat fun hz ↦ absurd hz hq]

/-- Projection/cancellation identity for the $T2$ strain Green operators (`main.tex` L1064). -/
theorem tetStrainGreen_proj_T2 (q : Fin 3 → ℝ) (uHat : Fin 3 → ℂ) :
    applyComplexTensor (conjComplexTensor (tetStrainGreenND lam0 q))
          (Elasticity.applyMatrixComplex lam0 (symmProd (tetSymbol q) uHat)) +
        applyComplexTensor (conjComplexTensor (tetStrainGreenD lam0 q))
          (Elasticity.applyMatrixComplex lam0 (symmProd (fun i ↦ -star (tetSymbol q i)) uHat)) =
      symmProd (fun i ↦ -star (tetSymbol q i)) uHat := by
  by_cases hq : tetSymbol q = 0
  · rw [show (fun i ↦ -star (tetSymbol q i)) = 0 by ext i; simp [hq], hq,
      symmProd_zero_left, applyMatrixComplex_zero]; simp
  · have hneg : symmProd (fun i ↦ -star (tetSymbol q i)) uHat =
        -symmProd (fun i ↦ star (tetSymbol q i)) uHat := symmProd_neg_left _ _
    rw [applyComplexTensor_conj_tetStrainGreen_add lam0 q (isSymm_applyMatrixComplex hlam0 _)
        (isSymm_applyMatrixComplex hlam0 _), hneg, applyMatrixComplex_neg, Matrix.neg_mulVec,
      sub_neg_eq_add, applyTetGamma_conj_eq_symmProd, neg_neg,
      tetGreen_apply_inv_cancel hlam0 hellip q uHat fun hz ↦ absurd hz hq, ← hneg]
end Proj
end ContractionAndProjection

/-! ### 3. Strain Lippmann–Schwinger Equations and Repaired Update Equivalences -/

section StrainLippmannSchwinger
variable {N : Fin 3 → ℕ} [∀ i, NeZero (N i)]

private lemma isSymm_scDFT_sub_applyMatrix {lam0 : Elasticity.FourthOrderTensor (Fin 3)}
    (hlam0 : Elasticity.HasMinorSymm lam0) {lam : Cell N → Elasticity.FourthOrderTensor (Fin 3)}
    (hlam : ∀ r, Elasticity.HasMinorSymm (lam r)) (eps0 eps : Cell N → Matrix (Fin 3) (Fin 3) ℝ)
    (h : Cell N) : (scDFT (fun r ↦ (stressField lam eps0 eps r -
      Elasticity.applyMatrix lam0 (eps r)).map Complex.ofReal) h).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, scDFT_matrix_apply, Matrix.map_apply]
  congr 1; funext r
  rw [((isSymm_stressField hlam eps0 eps r).sub
    (Elasticity.applyMatrix_isSymm hlam0 (eps r))).apply j i]

private lemma isSymm_polHat {lam0 : Elasticity.FourthOrderTensor (Fin 3)}
    (hlam0 : Elasticity.HasMinorSymm lam0) (epsBar : Matrix (Fin 3) (Fin 3) ℝ)
    {lam : Cell N → Elasticity.FourthOrderTensor (Fin 3)} (hlam : ∀ r, Elasticity.HasMinorSymm
    (lam r)) (eps0 : Cell N → Matrix (Fin 3) (Fin 3) ℝ) (u : Cell N → Fin 3 → ℝ) (h : Cell N) :
    (polT1Hat epsBar lam lam0 eps0 u h).IsSymm ∧ (polT2Hat epsBar lam lam0 eps0 u h).IsSymm :=
  ⟨by rw [polT1Hat_apply, show (fun r ↦ (polT1 epsBar lam lam0 eps0 u r).map Complex.ofReal) =
        fun r ↦ (stressField lam eps0 (totalStrainT1 epsBar u) r -
          Elasticity.applyMatrix lam0 (totalStrainT1 epsBar u r)).map Complex.ofReal from
        funext fun r ↦ by rw [polT1_apply, stressT1_apply]]
      exact isSymm_scDFT_sub_applyMatrix hlam0 hlam eps0 _ h,
   by rw [polT2Hat_apply, show (fun r ↦ (polT2 epsBar lam lam0 eps0 u r).map Complex.ofReal) =
        fun r ↦ (stressField lam eps0 (totalStrainT2 epsBar u) r -
          Elasticity.applyMatrix lam0 (totalStrainT2 epsBar u r)).map Complex.ofReal from
        funext fun r ↦ by rw [polT2_apply, stressT2_apply]]
      exact isSymm_scDFT_sub_applyMatrix hlam0 hlam eps0 _ h⟩

private lemma symmProd_tetGreen_neg (lam0 : Elasticity.FourthOrderTensor (Fin 3)) (q : Fin 3 → ℝ)
    {p1 p2 : Matrix (Fin 3) (Fin 3) ℂ} (hp1 : p1.IsSymm) (hp2 : p2.IsSymm) :
    symmProd (tetSymbol q) (-(tetGreen lam0 q).map Complex.ofReal *ᵥ
        (p1 *ᵥ star (tetSymbol q) - p2 *ᵥ tetSymbol q)) =
      -applyComplexTensor (tetStrainGreenD lam0 q) p1 -
        applyComplexTensor (tetStrainGreenND lam0 q) p2 ∧
    symmProd (fun i ↦ -star (tetSymbol q i)) (-(tetGreen lam0 q).map Complex.ofReal *ᵥ
        (p1 *ᵥ star (tetSymbol q) - p2 *ᵥ tetSymbol q)) =
      -applyComplexTensor (conjComplexTensor (tetStrainGreenND lam0 q)) p1 -
        applyComplexTensor (conjComplexTensor (tetStrainGreenD lam0 q)) p2 :=
  ⟨by rw [Matrix.neg_mulVec, symmProd_neg_right, ← applyTetGamma_eq_symmProd,
      ← applyComplexTensor_tetStrainGreen_add lam0 q hp1 hp2]; abel,
   by rw [Matrix.neg_mulVec, symmProd_neg_right, (applyTetGamma_conj_eq_symmProd lam0 q _).symm,
      ← neg_neg (applyTetGamma (conjTetGamma (tetGamma lam0 q)) _),
      ← applyComplexTensor_conj_tetStrainGreen_add lam0 q hp1 hp2]; abel⟩

/-- Strain-based Lippmann–Schwinger equations (`eq:Lippmann_Schwinger_strain_1`, L1034–1035). -/
theorem strainLippmannSchwinger1_of_eq (hN : ∀ i, Even (N i))
    {lam0 : Elasticity.FourthOrderTensor (Fin 3)} (hlam0 : Elasticity.HasMinorSymm lam0)
    (hellip : ∀ n : Fin 3 → ℝ, n ≠ 0 → (Elasticity.acousticTensor lam0 n).PosDef)
    (epsBar : Matrix (Fin 3) (Fin 3) ℝ) {lam : Cell N → Elasticity.FourthOrderTensor (Fin 3)}
    (hlam : ∀ r, Elasticity.HasMinorSymm (lam r)) (eps0 : Cell N → Matrix (Fin 3) (Fin 3) ℝ)
    {u : Cell N → Fin 3 → ℝ} (hu0 : dispDFT (fun r i ↦ (u r i : ℂ)) 0 = 0)
    (hupi : dispDFT (fun r i ↦ (u r i : ℂ)) (piMode N) = 0)
    (heq : ∀ r, totalForce hN epsBar lam eps0 u r = 0) (h : Cell N) :
    scDFT (fun r ↦ (fluctStrainT1 u r).map Complex.ofReal) h = -applyComplexTensor
        (tetStrainGreenD lam0 (qVec N h)) (polT1Hat epsBar lam lam0 eps0 u h) -
      applyComplexTensor (tetStrainGreenND lam0 (qVec N h))
        (polT2Hat epsBar lam lam0 eps0 u h) ∧
    scDFT (fun r ↦ (fluctStrainT2 u r).map Complex.ofReal) h = -applyComplexTensor
        (conjComplexTensor (tetStrainGreenND lam0 (qVec N h)))
        (polT1Hat epsBar lam lam0 eps0 u h) - applyComplexTensor
        (conjComplexTensor (tetStrainGreenD lam0 (qVec N h)))
        (polT2Hat epsBar lam lam0 eps0 u h) := by
  have hp := isSymm_polHat hlam0 epsBar hlam eps0 u h
  have ⟨h1, h2⟩ := symmProd_tetGreen_neg lam0 (qVec N h) hp.1 hp.2
  have hls := (collapsed_lippmannSchwinger_direct_iff hN epsBar lam eps0 hlam0 hellip hu0
    hupi).mp heq h
  exact ⟨by rw [scDFT_fluctStrainT1, hls, h1], by rw [scDFT_fluctStrainT2, hls, h2]⟩

section StepDefs
variable (lam0 : Elasticity.FourthOrderTensor (Fin 3)) (q : Fin 3 → ℝ)
  (deps1Hat deps2Hat pol1Hat pol2Hat sig1Hat sig2Hat : Matrix (Fin 3) (Fin 3) ℂ)

/-- Polarization-based $T1$ strain update (`eq:Lippmann_Schwinger_strain_1`, line 1034). -/
noncomputable def strainPolStepT1 : Matrix (Fin 3) (Fin 3) ℂ :=
  -applyComplexTensor (tetStrainGreenD lam0 q) pol1Hat -
    applyComplexTensor (tetStrainGreenND lam0 q) pol2Hat
theorem strainPolStepT1_def : strainPolStepT1 lam0 q pol1Hat pol2Hat =
    -applyComplexTensor (tetStrainGreenD lam0 q) pol1Hat -
      applyComplexTensor (tetStrainGreenND lam0 q) pol2Hat := by rfl
@[simp, grind =] theorem strainPolStepT1_apply (i j : Fin 3) : strainPolStepT1 lam0 q pol1Hat
    pol2Hat i j = -applyComplexTensor (tetStrainGreenD lam0 q) pol1Hat i j -
      applyComplexTensor (tetStrainGreenND lam0 q) pol2Hat i j := by rfl
/-- Polarization-based $T2$ strain update (`eq:Lippmann_Schwinger_strain_1`, line 1035). -/
noncomputable def strainPolStepT2 : Matrix (Fin 3) (Fin 3) ℂ :=
  -applyComplexTensor (conjComplexTensor (tetStrainGreenND lam0 q)) pol1Hat -
    applyComplexTensor (conjComplexTensor (tetStrainGreenD lam0 q)) pol2Hat
theorem strainPolStepT2_def : strainPolStepT2 lam0 q pol1Hat pol2Hat =
    -applyComplexTensor (conjComplexTensor (tetStrainGreenND lam0 q)) pol1Hat -
      applyComplexTensor (conjComplexTensor (tetStrainGreenD lam0 q)) pol2Hat := by rfl
@[simp, grind =] theorem strainPolStepT2_apply (i j : Fin 3) : strainPolStepT2 lam0 q pol1Hat
    pol2Hat i j = -applyComplexTensor (conjComplexTensor (tetStrainGreenND lam0 q)) pol1Hat i j -
      applyComplexTensor (conjComplexTensor (tetStrainGreenD lam0 q)) pol2Hat i j := by rfl
/-- Stress-based $T1$ strain update (`eq:Lippmann_Schwinger_strain_2`, line 1073). -/
noncomputable def strainStressStepT1 : Matrix (Fin 3) (Fin 3) ℂ := deps1Hat -
  applyComplexTensor (tetStrainGreenD lam0 q) sig1Hat -
    applyComplexTensor (tetStrainGreenND lam0 q) sig2Hat
theorem strainStressStepT1_def : strainStressStepT1 lam0 q deps1Hat sig1Hat sig2Hat = deps1Hat -
    applyComplexTensor (tetStrainGreenD lam0 q) sig1Hat -
      applyComplexTensor (tetStrainGreenND lam0 q) sig2Hat := by rfl
@[simp, grind =] theorem strainStressStepT1_apply (i j : Fin 3) : strainStressStepT1 lam0 q
    deps1Hat sig1Hat sig2Hat i j = deps1Hat i j -
      applyComplexTensor (tetStrainGreenD lam0 q) sig1Hat i j -
        applyComplexTensor (tetStrainGreenND lam0 q) sig2Hat i j := by rfl
/-- Repaired stress-based $T2$ strain update (`eq:Lippmann_Schwinger_strain_2`, line 1074). -/
noncomputable def strainStressStepT2_repaired : Matrix (Fin 3) (Fin 3) ℂ := deps2Hat -
  applyComplexTensor (conjComplexTensor (tetStrainGreenND lam0 q)) sig1Hat -
    applyComplexTensor (conjComplexTensor (tetStrainGreenD lam0 q)) sig2Hat
theorem strainStressStepT2_repaired_def :
    strainStressStepT2_repaired lam0 q deps2Hat sig1Hat sig2Hat = deps2Hat -
      applyComplexTensor (conjComplexTensor (tetStrainGreenND lam0 q)) sig1Hat -
        applyComplexTensor (conjComplexTensor (tetStrainGreenD lam0 q)) sig2Hat := by rfl
@[simp, grind =] theorem strainStressStepT2_repaired_apply (i j : Fin 3) :
    strainStressStepT2_repaired lam0 q deps2Hat sig1Hat sig2Hat i j = deps2Hat i j -
      applyComplexTensor (conjComplexTensor (tetStrainGreenND lam0 q)) sig1Hat i j -
        applyComplexTensor (conjComplexTensor (tetStrainGreenD lam0 q)) sig2Hat i j := by rfl
/-- $\Gamma$-based $T1$ strain update (`eq:Lippmann_Schwinger_strain_3`, line 1083). -/
noncomputable def strainGammaStepT1 : Matrix (Fin 3) (Fin 3) ℂ := deps1Hat -
  applyTetGamma (tetGamma lam0 q) (sig1Hat *ᵥ star (tetSymbol q) - sig2Hat *ᵥ tetSymbol q)
theorem strainGammaStepT1_def : strainGammaStepT1 lam0 q deps1Hat sig1Hat sig2Hat = deps1Hat -
    applyTetGamma (tetGamma lam0 q)
      (sig1Hat *ᵥ star (tetSymbol q) - sig2Hat *ᵥ tetSymbol q) := by rfl
@[simp, grind =] theorem strainGammaStepT1_apply (i j : Fin 3) : strainGammaStepT1 lam0 q
    deps1Hat sig1Hat sig2Hat i j = deps1Hat i j - applyTetGamma (tetGamma lam0 q)
      (sig1Hat *ᵥ star (tetSymbol q) - sig2Hat *ᵥ tetSymbol q) i j := by rfl
/-- $\Gamma$-based $T2$ strain update (`eq:Lippmann_Schwinger_strain_3`, line 1084). -/
noncomputable def strainGammaStepT2 : Matrix (Fin 3) (Fin 3) ℂ := deps2Hat +
  applyTetGamma (conjTetGamma (tetGamma lam0 q))
    (sig1Hat *ᵥ star (tetSymbol q) - sig2Hat *ᵥ tetSymbol q)
theorem strainGammaStepT2_def : strainGammaStepT2 lam0 q deps2Hat sig1Hat sig2Hat = deps2Hat +
    applyTetGamma (conjTetGamma (tetGamma lam0 q))
      (sig1Hat *ᵥ star (tetSymbol q) - sig2Hat *ᵥ tetSymbol q) := by rfl
@[simp, grind =] theorem strainGammaStepT2_apply (i j : Fin 3) : strainGammaStepT2 lam0 q
    deps2Hat sig1Hat sig2Hat i j = deps2Hat i j + applyTetGamma (conjTetGamma (tetGamma lam0 q))
      (sig1Hat *ᵥ star (tetSymbol q) - sig2Hat *ᵥ tetSymbol q) i j := by rfl
end StepDefs

theorem strainStressStepT1_eq_strainGammaStepT1 (lam0 : Elasticity.FourthOrderTensor (Fin 3))
    (q : Fin 3 → ℝ) (deps1Hat : Matrix (Fin 3) (Fin 3) ℂ)
    {sig1Hat sig2Hat : Matrix (Fin 3) (Fin 3) ℂ} (hsig1 : sig1Hat.IsSymm)
    (hsig2 : sig2Hat.IsSymm) : strainStressStepT1 lam0 q deps1Hat sig1Hat sig2Hat =
      strainGammaStepT1 lam0 q deps1Hat sig1Hat sig2Hat := by
  rw [strainStressStepT1_def, strainGammaStepT1_def, sub_sub,
    applyComplexTensor_tetStrainGreen_add lam0 q hsig1 hsig2]

theorem strainStressStepT2_repaired_eq_strainGammaStepT2
    (lam0 : Elasticity.FourthOrderTensor (Fin 3)) (q : Fin 3 → ℝ)
    (deps2Hat : Matrix (Fin 3) (Fin 3) ℂ) {sig1Hat sig2Hat : Matrix (Fin 3) (Fin 3) ℂ}
    (hsig1 : sig1Hat.IsSymm) (hsig2 : sig2Hat.IsSymm) :
    strainStressStepT2_repaired lam0 q deps2Hat sig1Hat sig2Hat =
      strainGammaStepT2 lam0 q deps2Hat sig1Hat sig2Hat := by
  rw [strainStressStepT2_repaired_def, strainGammaStepT2_def, sub_sub,
    applyComplexTensor_conj_tetStrainGreen_add lam0 q hsig1 hsig2, sub_neg_eq_add]

/-- Literal `\eqref{eq:Lippmann_Schwinger_strain_2}` (`main.tex` line 1074) prints
`deps1Hat` instead of `deps2Hat`, disagreeing with `strainGammaStepT2` (`main.tex` line 1084). -/
theorem strainStressStepT2_literal_counterexample {lam0 : Elasticity.FourthOrderTensor (Fin 3)}
    (hlam0 : Elasticity.HasMinorSymm lam0)
    (hellip : ∀ n : Fin 3 → ℝ, n ≠ 0 → (Elasticity.acousticTensor lam0 n).PosDef) :
    let q : Fin 3 → ℝ := ![Real.pi, Real.pi, 0]
    let uHat : Fin 3 → ℂ := ![0, 0, 1]
    let deps1Hat := symmProd (tetSymbol q) uHat
    let deps2Hat := symmProd (fun i ↦ -star (tetSymbol q i)) uHat
    let sig1Hat := Elasticity.applyMatrixComplex lam0 deps1Hat
    let sig2Hat := Elasticity.applyMatrixComplex lam0 deps2Hat
    deps1Hat - applyComplexTensor (conjComplexTensor (tetStrainGreenND lam0 q)) sig1Hat -
        applyComplexTensor (conjComplexTensor (tetStrainGreenD lam0 q)) sig2Hat ≠
      strainGammaStepT2 lam0 q deps2Hat sig1Hat sig2Hat := by
  intro q uHat deps1Hat deps2Hat sig1Hat sig2Hat heq
  rw [← strainStressStepT2_repaired_eq_strainGammaStepT2 lam0 q deps2Hat
    (isSymm_applyMatrixComplex hlam0 _) (isSymm_applyMatrixComplex hlam0 _),
    strainStressStepT2_repaired_def, sub_sub, sub_sub,
    tetStrainGreen_proj_T2 hlam0 hellip q uHat, sub_self] at heq
  have hsym : tetSymbol q 2 = -2 := by
    rw [tetSymbol_eq_trig_two]; simp [q, Real.sin_pi_div_two, Real.cos_pi_div_two]
  have h22 := congrFun (congrFun (sub_eq_zero.mp heq) 2) 2
  simp [deps1Hat, uHat, symmProd_apply, hsym] at h22; norm_num [Complex.ext_iff] at h22

private lemma applyMatrixComplex_scDFT_const (lam0 : Elasticity.FourthOrderTensor (Fin 3))
    (epsBar : Matrix (Fin 3) (Fin 3) ℝ) (h : Cell N) :
    Elasticity.applyMatrixComplex lam0 (scDFT (fun _ : Cell N ↦ epsBar.map Complex.ofReal) h) =
      scDFT (fun _ : Cell N ↦ (Elasticity.applyMatrix lam0 epsBar).map Complex.ofReal) h := by
  by_cases h0 : h = 0
  · subst h0; simp only [scDFT_const, ↓reduceIte]; ext i j
    simp [Elasticity.applyMatrixComplex_apply, Elasticity.applyMatrix_apply]
  · simp only [scDFT_const, h0, ↓reduceIte, applyMatrixComplex_zero]

private lemma strainConst_zero (lam0 : Elasticity.FourthOrderTensor (Fin 3))
    (hlam0 : Elasticity.HasMinorSymm lam0) (epsBar : Matrix (Fin 3) (Fin 3) ℝ) (h : Cell N) :
    let E := Elasticity.applyMatrixComplex lam0
      (scDFT (fun _ : Cell N ↦ epsBar.map Complex.ofReal) h)
    applyComplexTensor (tetStrainGreenD lam0 (qVec N h)) E +
      applyComplexTensor (tetStrainGreenND lam0 (qVec N h)) E = 0 ∧
    applyComplexTensor (conjComplexTensor (tetStrainGreenND lam0 (qVec N h))) E +
      applyComplexTensor (conjComplexTensor (tetStrainGreenD lam0 (qVec N h))) E = 0 := by
  have heps := isSymm_applyMatrixComplex hlam0
    (scDFT (fun _ : Cell N ↦ epsBar.map Complex.ofReal) h)
  exact ⟨by rw [applyComplexTensor_tetStrainGreen_add lam0 (qVec N h) heps heps,
      applyMatrixComplex_scDFT_const, scDFT_const_mulVec_star_tetSymbol,
      scDFT_const_mulVec_tetSymbol, sub_self, applyTetGamma_zero_right],
    by rw [applyComplexTensor_conj_tetStrainGreen_add lam0 (qVec N h) heps heps,
      applyMatrixComplex_scDFT_const, scDFT_const_mulVec_star_tetSymbol,
      scDFT_const_mulVec_tetSymbol, sub_self, applyTetGamma_zero_right, neg_zero]⟩

private lemma neg_sub_eq_sub_sub_of_proj {d x1 x2 y1 y2 z1 z2 : Matrix (Fin 3) (Fin 3) ℂ}
    (hy : y1 + y2 = 0) (hz : z1 + z2 = d) :
    -x1 - x2 = d - (x1 + (y1 + z1)) - (x2 + (y2 + z2)) := by
  rw [show d - (x1 + (y1 + z1)) - (x2 + (y2 + z2)) =
    -x1 - x2 + (d - (z1 + z2)) - (y1 + y2) by abel, hy, hz, sub_self, add_zero, sub_zero]

section StepEquiv
variable {lam0 : Elasticity.FourthOrderTensor (Fin 3)} (hlam0 : Elasticity.HasMinorSymm lam0)
  (hellip : ∀ n : Fin 3 → ℝ, n ≠ 0 → (Elasticity.acousticTensor lam0 n).PosDef)
  (epsBar : Matrix (Fin 3) (Fin 3) ℝ) (h : Cell N) (uHat : Fin 3 → ℂ)
  {deps1Hat deps2Hat pol1Hat pol2Hat sig1Hat sig2Hat epsBarHat : Matrix (Fin 3) (Fin 3) ℂ}
  (hepsBar : epsBarHat = scDFT (fun _ : Cell N ↦ epsBar.map Complex.ofReal) h)
  (hdeps1 : deps1Hat = symmProd (tetSymbol (qVec N h)) uHat)
  (hdeps2 : deps2Hat = symmProd (fun i ↦ -star (tetSymbol (qVec N h) i)) uHat)
  (hsig1 : sig1Hat = pol1Hat + Elasticity.applyMatrixComplex lam0 (epsBarHat + deps1Hat))
  (hsig2 : sig2Hat = pol2Hat + Elasticity.applyMatrixComplex lam0 (epsBarHat + deps2Hat))
include hlam0 hellip hepsBar hdeps1 hdeps2 hsig1 hsig2

theorem strainPolStepT1_eq_strainStressStepT1 : strainPolStepT1 lam0 (qVec N h) pol1Hat pol2Hat =
    strainStressStepT1 lam0 (qVec N h) deps1Hat sig1Hat sig2Hat := by
  simp only [strainPolStepT1_def, strainStressStepT1_def, hsig1, hsig2, applyMatrixComplex_add',
    applyComplexTensor_add_right, hepsBar, hdeps1, hdeps2]
  exact neg_sub_eq_sub_sub_of_proj (strainConst_zero lam0 hlam0 epsBar h).1
    (tetStrainGreen_proj_T1 hlam0 hellip (qVec N h) uHat)

theorem strainPolStepT2_eq_strainStressStepT2_repaired :
    strainPolStepT2 lam0 (qVec N h) pol1Hat pol2Hat =
      strainStressStepT2_repaired lam0 (qVec N h) deps2Hat sig1Hat sig2Hat := by
  simp only [strainPolStepT2_def, strainStressStepT2_repaired_def, hsig1, hsig2,
    applyMatrixComplex_add', applyComplexTensor_add_right, hepsBar, hdeps1, hdeps2]
  exact neg_sub_eq_sub_sub_of_proj (strainConst_zero lam0 hlam0 epsBar h).2
    (tetStrainGreen_proj_T2 hlam0 hellip (qVec N h) uHat)

theorem strainPolStepT1_eq_strainGammaStepT1 (hsig1_symm : sig1Hat.IsSymm)
    (hsig2_symm : sig2Hat.IsSymm) : strainPolStepT1 lam0 (qVec N h) pol1Hat pol2Hat =
      strainGammaStepT1 lam0 (qVec N h) deps1Hat sig1Hat sig2Hat :=
  (strainPolStepT1_eq_strainStressStepT1 hlam0 hellip epsBar h uHat hepsBar hdeps1 hdeps2 hsig1
    hsig2).trans (strainStressStepT1_eq_strainGammaStepT1 lam0 (qVec N h) deps1Hat hsig1_symm
    hsig2_symm)

theorem strainPolStepT2_eq_strainGammaStepT2 (hsig1_symm : sig1Hat.IsSymm)
    (hsig2_symm : sig2Hat.IsSymm) : strainPolStepT2 lam0 (qVec N h) pol1Hat pol2Hat =
      strainGammaStepT2 lam0 (qVec N h) deps2Hat sig1Hat sig2Hat :=
  (strainPolStepT2_eq_strainStressStepT2_repaired hlam0 hellip epsBar h uHat hepsBar hdeps1 hdeps2
    hsig1 hsig2).trans (strainStressStepT2_repaired_eq_strainGammaStepT2 lam0 (qVec N h) deps2Hat
    hsig1_symm hsig2_symm)
end StepEquiv
end StrainLippmannSchwinger

/-! ### 4. Strain-Based Algorithm (`alg:strain`) and $n$-Step Equivalence with `alg:dep` -/

section StrainAlgorithm

/-- State `(d1Hat, d2Hat, epsBar)` of Algorithm 2 (`alg:strain`). -/
abbrev StrainState (N : Fin 3 → ℕ) := (Cell N → Matrix (Fin 3) (Fin 3) ℂ) ×
  (Cell N → Matrix (Fin 3) (Fin 3) ℂ) × Matrix (Fin 3) (Fin 3) ℝ

/-- Embed a displacement-algorithm state `(uHat, epsBar)` into `StrainState N`. -/
noncomputable def depToStrainState {N : Fin 3 → ℕ} (s : DepState N) : StrainState N :=
  (depFluctStrainT1Hat s.1, depFluctStrainT2Hat s.1, s.2)
theorem depToStrainState_def {N : Fin 3 → ℕ} (s : DepState N) :
    depToStrainState s = (depFluctStrainT1Hat s.1, depFluctStrainT2Hat s.1, s.2) := by rfl
@[simp, grind =] theorem depToStrainState_apply {N : Fin 3 → ℕ} (s : DepState N) :
    depToStrainState s = (depFluctStrainT1Hat s.1, depFluctStrainT2Hat s.1, s.2) := by rfl

/-- Reality conjugation symmetry characterizing Fourier transforms of real strain fields. -/
def IsRealStrainFourier (N : Fin 3 → ℕ) (dHat : Cell N → Matrix (Fin 3) (Fin 3) ℂ) : Prop :=
  ∀ (h : Cell N) (i j : Fin 3), star (dHat h i j) = dHat (-h) i j
theorem isRealStrainFourier_def (N : Fin 3 → ℕ) (dHat : Cell N → Matrix (Fin 3) (Fin 3) ℂ) :
    IsRealStrainFourier N dHat =
      ∀ (h : Cell N) (i j : Fin 3), star (dHat h i j) = dHat (-h) i j := by rfl
@[simp, grind =] theorem isRealStrainFourier_iff (N : Fin 3 → ℕ)
    (dHat : Cell N → Matrix (Fin 3) (Fin 3) ℂ) : IsRealStrainFourier N dHat ↔
      ∀ (h : Cell N) (i j : Fin 3), star (dHat h i j) = dHat (-h) i j := Iff.rfl

section WithNeZero
variable {N : Fin 3 → ℕ} [∀ i, NeZero (N i)]

private lemma tetSymbol_qVec_eq (h : Cell N) (i : Fin 3) :
    tetSymbol (qVec N h) i = conjSign N h * star (tetSymbol (qVec N (-h)) i) := by
  simpa only [neg_neg, conjSign_neg] using tetSymbol_qVec_neg N (-h) i
private lemma star_tetSymbol_qVec (h : Cell N) (i : Fin 3) :
    star (tetSymbol (qVec N h) i) = conjSign N h * tetSymbol (qVec N (-h)) i := by
  rw [tetSymbol_qVec_eq h i, star_mul', star_conjSign, star_star, mul_comm]

theorem isRealStrainFourier_scDFT_ofReal (A : Cell N → Matrix (Fin 3) (Fin 3) ℝ) :
    IsRealStrainFourier N (scDFT fun r ↦ (A r).map Complex.ofReal) := by
  rw [isRealStrainFourier_iff]; intro h i j; rw [scDFT_matrix_apply, scDFT_matrix_apply]
  simpa only [Matrix.map_apply] using star_scDFT_ofReal (fun r ↦ A r i j) h

omit [∀ i, NeZero (N i)] in
private lemma isRealStrainFourier_symmProd {d uHat : Cell N → Fin 3 → ℂ}
    (hd : ∀ h i, star (d h i) = conjSign N h * d (-h) i) (hu : IsRealDispFourier N uHat) :
    IsRealStrainFourier N fun h ↦ symmProd (d h) (uHat h) := by
  rw [isRealStrainFourier_iff]; intro h i j
  simp only [symmProd_apply, star_mul', star_add, star_inv_two, hd,
    (isRealDispFourier_iff N uHat).mp hu h]
  rw [show (1 / 2 : ℂ) * (conjSign N h * d (-h) i * (conjSign N h * uHat (-h) j) +
      conjSign N h * d (-h) j * (conjSign N h * uHat (-h) i)) =
    (conjSign N h * (d (-h) i * uHat (-h) j + d (-h) j * uHat (-h) i)) *
      (conjSign N h * (1 / 2 : ℂ)) by ring, conjSign_mul_pair]; ring

theorem isRealStrainFourier_depFluctStrainT1Hat {uHat : Cell N → Fin 3 → ℂ}
    (hu : IsRealDispFourier N uHat) : IsRealStrainFourier N (depFluctStrainT1Hat uHat) := by
  simpa only [depFluctStrainT1Hat_def] using isRealStrainFourier_symmProd star_tetSymbol_qVec hu

theorem isRealStrainFourier_depFluctStrainT2Hat {uHat : Cell N → Fin 3 → ℂ}
    (hu : IsRealDispFourier N uHat) : IsRealStrainFourier N (depFluctStrainT2Hat uHat) := by
  simpa only [depFluctStrainT2Hat_def] using isRealStrainFourier_symmProd
    (fun h m ↦ by rw [star_neg, star_star, tetSymbol_qVec_eq h m, mul_neg]) hu

theorem isRealStrainFourier_iff_scIFT_real (dHat : Cell N → Matrix (Fin 3) (Fin 3) ℂ) :
    IsRealStrainFourier N dHat ↔ ∀ (r : Cell N) (i j : Fin 3), (scIFT dHat r i j).im = 0 := by
  refine ⟨fun hd r i j ↦ Complex.conj_eq_iff_im.mp (by
      simpa only [← Complex.star_def, scIFT_apply, Matrix.sum_apply, Matrix.smul_apply,
        smul_eq_mul, star_sum, star_mul', star_cellAddChar,
        (isRealStrainFourier_iff N dHat).mp hd] using
        Fintype.sum_equiv (Equiv.neg (Cell N)) _ _ fun h ↦ by
          simp [Equiv.neg_apply, cellAddChar_neg_left]),
    fun him ↦ ?_⟩
  rw [← scDFT_scIFT dHat, show scIFT dHat = fun r ↦ ((scIFT dHat r).map Complex.re).map
    Complex.ofReal from funext fun r ↦ Matrix.ext fun i j ↦ Complex.ext rfl (by
      simp only [Matrix.map_apply, Complex.ofReal_im, him])]
  exact isRealStrainFourier_scDFT_ofReal _

private lemma star_stressDiv_conj (s1 s2 : Cell N → Matrix (Fin 3) (Fin 3) ℝ) (h : Cell N)
    (k : Fin 3) :
    star ((scDFT (fun r ↦ (s1 r).map Complex.ofReal) h *ᵥ star (tetSymbol (qVec N h)) -
        scDFT (fun r ↦ (s2 r).map Complex.ofReal) h *ᵥ tetSymbol (qVec N h)) k) =
      conjSign N h * (scDFT (fun r ↦ (s1 r).map Complex.ofReal) (-h) *ᵥ
        star (tetSymbol (qVec N (-h))) - scDFT (fun r ↦ (s2 r).map Complex.ofReal) (-h) *ᵥ
        tetSymbol (qVec N (-h))) k := by
  have hs1 (a b) := (isRealStrainFourier_iff N _).mp (isRealStrainFourier_scDFT_ofReal s1) h a b
  have hs2 (a b) := (isRealStrainFourier_iff N _).mp (isRealStrainFourier_scDFT_ofReal s2) h a b
  simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, star_sub, star_sum, star_mul',
    Pi.star_apply, star_star, mul_sub, Finset.mul_sum]
  exact congrArg₂ (· - ·)
    (Finset.sum_congr rfl fun j _ ↦ by rw [hs1, tetSymbol_qVec_eq h j]; ring)
    (Finset.sum_congr rfl fun j _ ↦ by rw [hs2, star_tetSymbol_qVec h j]; ring)

private lemma symmProd_sub_right (a b₁ b₂ : Fin 3 → ℂ) :
    symmProd a (b₁ - b₂) = symmProd a b₁ - symmProd a b₂ := by
  ext i j; simp [symmProd_apply]; ring

section StrainUpdate
variable (lam0 : Elasticity.FourthOrderTensor (Fin 3)) (epsBar : Matrix (Fin 3) (Fin 3) ℝ)
  (lam : Cell N → Elasticity.FourthOrderTensor (Fin 3)) (eps0 : Cell N → Matrix (Fin 3) (Fin 3) ℝ)

/-- Fourier-space strain update (`alg:strain` steps 1–4, `main.tex` lines 1106–1119). -/
noncomputable def strainUpdateFourier (d1Hat d2Hat : Cell N → Matrix (Fin 3) (Fin 3) ℂ) :
    (Cell N → Matrix (Fin 3) (Fin 3) ℂ) × (Cell N → Matrix (Fin 3) (Fin 3) ℂ) :=
  let s1 r := stressField lam eps0 (fun s ↦ epsBar + (scIFT d1Hat s).map Complex.re) r
  let s2 r := stressField lam eps0 (fun s ↦ epsBar + (scIFT d2Hat s).map Complex.re) r
  let g h := scDFT (fun r ↦ (s1 r).map Complex.ofReal) h *ᵥ star (tetSymbol (qVec N h)) -
    scDFT (fun r ↦ (s2 r).map Complex.ofReal) h *ᵥ tetSymbol (qVec N h)
  (fun h ↦ d1Hat h - applyTetGamma (tetGamma lam0 (qVec N h)) (g h),
   fun h ↦ d2Hat h + applyTetGamma (conjTetGamma (tetGamma lam0 (qVec N h))) (g h))
theorem strainUpdateFourier_def (d1Hat d2Hat : Cell N → Matrix (Fin 3) (Fin 3) ℂ) :
    strainUpdateFourier lam0 epsBar lam eps0 d1Hat d2Hat =
      let s1 r := stressField lam eps0 (fun s ↦ epsBar + (scIFT d1Hat s).map Complex.re) r
      let s2 r := stressField lam eps0 (fun s ↦ epsBar + (scIFT d2Hat s).map Complex.re) r
      let g h := scDFT (fun r ↦ (s1 r).map Complex.ofReal) h *ᵥ star (tetSymbol (qVec N h)) -
        scDFT (fun r ↦ (s2 r).map Complex.ofReal) h *ᵥ tetSymbol (qVec N h)
      (fun h ↦ d1Hat h - applyTetGamma (tetGamma lam0 (qVec N h)) (g h),
       fun h ↦ d2Hat h + applyTetGamma (conjTetGamma (tetGamma lam0 (qVec N h))) (g h)) := by rfl
theorem strainUpdateFourier_apply (d1Hat d2Hat : Cell N → Matrix (Fin 3) (Fin 3) ℂ) :
    strainUpdateFourier lam0 epsBar lam eps0 d1Hat d2Hat =
      let s1 r := stressField lam eps0 (fun s ↦ epsBar + (scIFT d1Hat s).map Complex.re) r
      let s2 r := stressField lam eps0 (fun s ↦ epsBar + (scIFT d2Hat s).map Complex.re) r
      let g h := scDFT (fun r ↦ (s1 r).map Complex.ofReal) h *ᵥ star (tetSymbol (qVec N h)) -
        scDFT (fun r ↦ (s2 r).map Complex.ofReal) h *ᵥ tetSymbol (qVec N h)
      (fun h ↦ d1Hat h - applyTetGamma (tetGamma lam0 (qVec N h)) (g h),
       fun h ↦ d2Hat h + applyTetGamma (conjTetGamma (tetGamma lam0 (qVec N h))) (g h)) := by rfl

theorem strainUpdateFourier_zero (d1Hat d2Hat : Cell N → Matrix (Fin 3) (Fin 3) ℂ) :
    (strainUpdateFourier lam0 epsBar lam eps0 d1Hat d2Hat).1 0 = d1Hat 0 ∧
      (strainUpdateFourier lam0 epsBar lam eps0 d1Hat d2Hat).2 0 = d2Hat 0 := by
  rw [strainUpdateFourier_apply]; dsimp only; simp [qVec_zero, tetGamma_zero]

theorem strainUpdateFourier_preserves_isRealStrainFourier
    {d1Hat d2Hat : Cell N → Matrix (Fin 3) (Fin 3) ℂ}
    (hd1 : IsRealStrainFourier N d1Hat) (hd2 : IsRealStrainFourier N d2Hat) :
    let next := strainUpdateFourier lam0 epsBar lam eps0 d1Hat d2Hat
    IsRealStrainFourier N next.1 ∧ IsRealStrainFourier N next.2 := by
  have hG (h : Cell N) (i j k : Fin 3) : star (tetGamma lam0 (qVec N h) i j k) =
      conjSign N h * tetGamma lam0 (qVec N (-h)) i j k := by
    have hn := congrFun (congrFun (congrFun (tetGamma_qVec_neg lam0 h) i) j) k
    simp only [Pi.smul_apply, smul_eq_mul, conjTetGamma_apply] at hn
    rw [← one_mul (star (tetGamma _ _ i j k)), ← conjSign_sq N h, mul_assoc, hn]
  have hcG (h : Cell N) (i j k : Fin 3) : star (conjTetGamma (tetGamma lam0 (qVec N h)) i j k) =
      conjSign N h * conjTetGamma (tetGamma lam0 (qVec N (-h))) i j k := by
    simpa only [neg_neg, conjSign_neg, Pi.smul_apply, smul_eq_mul, conjTetGamma_apply,
      star_star] using congrFun (congrFun (congrFun (tetGamma_qVec_neg lam0 (-h)) i) j) k
  rw [strainUpdateFourier_apply]; dsimp only
  exact ⟨(isRealStrainFourier_iff N _).mpr fun h i j ↦ by simp only [Matrix.sub_apply,
      applyTetGamma_apply, star_sub, star_sum, star_mul',
      (isRealStrainFourier_iff N d1Hat).mp hd1 h i j, hG, star_stressDiv_conj, conjSign_mul_pair],
    (isRealStrainFourier_iff N _).mpr fun h i j ↦ by simp only [Matrix.add_apply,
      applyTetGamma_apply, star_add, star_sum, star_mul', (isRealStrainFourier_iff N d2Hat).mp hd2
      h i j, hcG, star_stressDiv_conj, conjSign_mul_pair]⟩

/-- Algebraic compatibility between `strainUpdateFourier` and `depUpdateFourier`. -/
theorem strainUpdateFourier_depFluctStrain (uHat : Cell N → Fin 3 → ℂ) :
    strainUpdateFourier lam0 epsBar lam eps0 (depFluctStrainT1Hat uHat)
        (depFluctStrainT2Hat uHat) =
      (depFluctStrainT1Hat (depUpdateFourier lam0 epsBar lam eps0 uHat),
       depFluctStrainT2Hat (depUpdateFourier lam0 epsBar lam eps0 uHat)) := by
  rw [strainUpdateFourier_apply]; dsimp only
  refine Prod.ext (funext fun h ↦ ?_) (funext fun h ↦ ?_)
  · simp only [depFluctStrainT1Hat_apply, depUpdateFourier_apply, applyTetGamma_eq_symmProd,
      sub_eq_add_neg, symmProd_add_right, symmProd_neg_right]
  · simp only [depFluctStrainT2Hat_apply, depUpdateFourier_apply, applyTetGamma_conj_eq_symmProd,
      sub_eq_add_neg, symmProd_add_right, symmProd_neg_right]

/-- Evaluates `strainUpdateFourier` on compatible strains of `dispDFT` of a real displacement `u`,
connecting directly to `stressT1Hat` and `stressT2Hat` (`eq:Lippmann_Schwinger_strain_3`). -/
theorem strainUpdateFourier_dispDFT_eq (u : Cell N → Fin 3 → ℝ) (h : Cell N) :
    let uHat := dispDFT fun r i ↦ (u r i : ℂ)
    let divHat := stressT1Hat epsBar lam eps0 u h *ᵥ star (tetSymbol (qVec N h)) -
      stressT2Hat epsBar lam eps0 u h *ᵥ tetSymbol (qVec N h)
    (strainUpdateFourier lam0 epsBar lam eps0 (depFluctStrainT1Hat uHat)
        (depFluctStrainT2Hat uHat)).1 h =
        depFluctStrainT1Hat uHat h - applyTetGamma (tetGamma lam0 (qVec N h)) divHat ∧
      (strainUpdateFourier lam0 epsBar lam eps0 (depFluctStrainT1Hat uHat)
          (depFluctStrainT2Hat uHat)).2 h = depFluctStrainT2Hat uHat h +
        applyTetGamma (conjTetGamma (tetGamma lam0 (qVec N h))) divHat := by
  dsimp only; rw [strainUpdateFourier_depFluctStrain]; exact
    ⟨by dsimp only; simp only [depFluctStrainT1Hat_apply, depUpdateFourier_dispDFT_eq,
      sub_eq_add_neg, symmProd_add_right, symmProd_neg_right, applyTetGamma_eq_symmProd],
     by dsimp only; simp only [depFluctStrainT2Hat_apply, depUpdateFourier_dispDFT_eq,
      sub_eq_add_neg, symmProd_add_right, symmProd_neg_right, applyTetGamma_conj_eq_symmProd]⟩
end StrainUpdate

theorem strainUpdateFourier_piMode (hN : ∀ i, Even (N i))
    (lam0 : Elasticity.FourthOrderTensor (Fin 3)) (epsBar : Matrix (Fin 3) (Fin 3) ℝ)
    (lam : Cell N → Elasticity.FourthOrderTensor (Fin 3))
    (eps0 : Cell N → Matrix (Fin 3) (Fin 3) ℝ)
    (d1Hat d2Hat : Cell N → Matrix (Fin 3) (Fin 3) ℂ) :
    (strainUpdateFourier lam0 epsBar lam eps0 d1Hat d2Hat).1 (piMode N) = d1Hat (piMode N) ∧
      (strainUpdateFourier lam0 epsBar lam eps0 d1Hat d2Hat).2 (piMode N) = d2Hat (piMode N) := by
  rw [strainUpdateFourier_apply]; dsimp only; simp [tetGamma_piMode lam0 hN]

/-- Connects `strainUpdateFourier` on `dispDFT` of `u` to the polarization update
(`eq:Lippmann_Schwinger_strain_1`). -/
theorem strainUpdateFourier_dispDFT_eq_pol (hN : ∀ i, Even (N i))
    {lam0 : Elasticity.FourthOrderTensor (Fin 3)} (hlam0 : Elasticity.HasMinorSymm lam0)
    (hellip : ∀ n : Fin 3 → ℝ, n ≠ 0 → (Elasticity.acousticTensor lam0 n).PosDef)
    (epsBar : Matrix (Fin 3) (Fin 3) ℝ) {lam : Cell N → Elasticity.FourthOrderTensor (Fin 3)}
    (hlam : ∀ r, Elasticity.HasMinorSymm (lam r)) (eps0 : Cell N → Matrix (Fin 3) (Fin 3) ℝ)
    {u : Cell N → Fin 3 → ℝ} (hu0 : dispDFT (fun r i ↦ (u r i : ℂ)) 0 = 0)
    (hupi : dispDFT (fun r i ↦ (u r i : ℂ)) (piMode N) = 0) (h : Cell N) :
    let uHat := dispDFT fun r i ↦ (u r i : ℂ)
    (strainUpdateFourier lam0 epsBar lam eps0 (depFluctStrainT1Hat uHat)
        (depFluctStrainT2Hat uHat)).1 h = strainPolStepT1 lam0 (qVec N h)
          (polT1Hat epsBar lam lam0 eps0 u h) (polT2Hat epsBar lam lam0 eps0 u h) ∧
      (strainUpdateFourier lam0 epsBar lam eps0 (depFluctStrainT1Hat uHat)
          (depFluctStrainT2Hat uHat)).2 h = strainPolStepT2 lam0 (qVec N h)
          (polT1Hat epsBar lam lam0 eps0 u h) (polT2Hat epsBar lam lam0 eps0 u h) := by
  have hp := isSymm_polHat hlam0 epsBar hlam eps0 u h
  have ⟨h1, h2⟩ := symmProd_tetGreen_neg lam0 (qVec N h) hp.1 hp.2
  have hdp := depUpdateFourier_dispDFT_eq_pol hN hlam0 hellip epsBar lam eps0 hu0 hupi h
  dsimp only; rw [strainUpdateFourier_depFluctStrain]
  exact ⟨by dsimp only; rw [depFluctStrainT1Hat_apply, hdp, h1, strainPolStepT1_def],
    by dsimp only; rw [depFluctStrainT2Hat_apply, hdp, h2, strainPolStepT2_def]⟩

section StrainSchemes
variable (lam0 : Elasticity.FourthOrderTensor (Fin 3))
  (lam : Cell N → Elasticity.FourthOrderTensor (Fin 3)) (eps0 : Cell N → Matrix (Fin 3) (Fin 3) ℝ)

/-- One step of Algorithm 2 (`alg:strain`) under fixed macroscopic strain `state.2.2`. -/
noncomputable def strainSchemeStep_fixedEps (state : StrainState N) : StrainState N :=
  let u := strainUpdateFourier lam0 state.2.2 lam eps0 state.1 state.2.1; (u.1, u.2, state.2.2)
theorem strainSchemeStep_fixedEps_def (state : StrainState N) :
    strainSchemeStep_fixedEps lam0 lam eps0 state =
      ((strainUpdateFourier lam0 state.2.2 lam eps0 state.1 state.2.1).1,
       (strainUpdateFourier lam0 state.2.2 lam eps0 state.1 state.2.1).2, state.2.2) := by rfl
@[simp, grind =] theorem strainSchemeStep_fixedEps_apply (state : StrainState N) :
    strainSchemeStep_fixedEps lam0 lam eps0 state =
      ((strainUpdateFourier lam0 state.2.2 lam eps0 state.1 state.2.1).1,
       (strainUpdateFourier lam0 state.2.2 lam eps0 state.1 state.2.1).2, state.2.2) := by rfl

/-- 1-step equivalence between Algorithm 2 and Algorithm 1 under fixed macroscopic strain. -/
theorem strainSchemeStep_fixedEps_depToStrainState (s : DepState N) :
    strainSchemeStep_fixedEps lam0 lam eps0 (depToStrainState s) =
      depToStrainState (depSchemeStep_fixedEps lam0 lam eps0 s) := by
  simp only [strainSchemeStep_fixedEps_apply, depSchemeStep_fixedEps_apply,
    depToStrainState_apply, strainUpdateFourier_depFluctStrain]

/-- $n$-step equivalence between Algorithm 2 and Algorithm 1 under fixed macroscopic strain. -/
theorem strainSchemeStep_fixedEps_iterate_depToStrainState (n : ℕ) (s : DepState N) :
    (strainSchemeStep_fixedEps lam0 lam eps0)^[n] (depToStrainState s) =
      depToStrainState ((depSchemeStep_fixedEps lam0 lam eps0)^[n] s) := by
  induction n with | zero => rfl | succ n ih =>
    simp only [Function.iterate_succ_apply', ih, strainSchemeStep_fixedEps_depToStrainState]

/-- One step of Algorithm 2 (`alg:strain`, L1106–1125) under applied stress `sigmaA`. -/
noncomputable def strainSchemeStep_appliedStress (sigmaA : Matrix (Fin 3) (Fin 3) ℝ)
    (lam : Cell N → Elasticity.FourthOrderTensor (Fin 3))
    (eps0 : Cell N → Matrix (Fin 3) (Fin 3) ℝ) (state : StrainState N) : StrainState N :=
  let u := strainUpdateFourier lam0 state.2.2 lam eps0 state.1 state.2.1
  (u.1, u.2, appliedStressEpsStep_of_fluct lam0 sigmaA state.2.2 lam (fun r ↦ (1 / 2 : ℝ) •
    ((scIFT state.1 r).map Complex.re + (scIFT state.2.1 r).map Complex.re)) eps0)
theorem strainSchemeStep_appliedStress_def (sigmaA : Matrix (Fin 3) (Fin 3) ℝ)
    (lam : Cell N → Elasticity.FourthOrderTensor (Fin 3))
    (eps0 : Cell N → Matrix (Fin 3) (Fin 3) ℝ) (state : StrainState N) :
    strainSchemeStep_appliedStress lam0 sigmaA lam eps0 state =
      let u := strainUpdateFourier lam0 state.2.2 lam eps0 state.1 state.2.1
      (u.1, u.2, appliedStressEpsStep_of_fluct lam0 sigmaA state.2.2 lam (fun r ↦ (1 / 2 : ℝ) •
        ((scIFT state.1 r).map Complex.re + (scIFT state.2.1 r).map Complex.re)) eps0) := by rfl
theorem strainSchemeStep_appliedStress_apply (sigmaA : Matrix (Fin 3) (Fin 3) ℝ)
    (lam : Cell N → Elasticity.FourthOrderTensor (Fin 3))
    (eps0 : Cell N → Matrix (Fin 3) (Fin 3) ℝ) (state : StrainState N) :
    strainSchemeStep_appliedStress lam0 sigmaA lam eps0 state =
      let u := strainUpdateFourier lam0 state.2.2 lam eps0 state.1 state.2.1
      (u.1, u.2, appliedStressEpsStep_of_fluct lam0 sigmaA state.2.2 lam (fun r ↦ (1 / 2 : ℝ) •
        ((scIFT state.1 r).map Complex.re + (scIFT state.2.1 r).map Complex.re)) eps0) := by rfl

/-- 1-step equivalence between Algorithm 2 and Algorithm 1 under applied macroscopic stress. -/
theorem strainSchemeStep_appliedStress_depToStrainState (sigmaA : Matrix (Fin 3) (Fin 3) ℝ)
    (lam : Cell N → Elasticity.FourthOrderTensor (Fin 3))
    (eps0 : Cell N → Matrix (Fin 3) (Fin 3) ℝ) (s : DepState N) :
    strainSchemeStep_appliedStress lam0 sigmaA lam eps0 (depToStrainState s) =
      depToStrainState (depSchemeStep_appliedStress lam0 sigmaA lam eps0 s) := by
  rw [strainSchemeStep_appliedStress_apply, depSchemeStep_appliedStress_apply,
    depToStrainState_apply, depToStrainState_apply]; dsimp only
  rw [strainUpdateFourier_depFluctStrain]

/-- $n$-step equivalence between Algorithm 2 and Algorithm 1 under applied macroscopic stress. -/
theorem strainSchemeStep_appliedStress_iterate_depToStrainState
    (sigmaA : Matrix (Fin 3) (Fin 3) ℝ) (lam : Cell N → Elasticity.FourthOrderTensor (Fin 3))
    (eps0 : Cell N → Matrix (Fin 3) (Fin 3) ℝ) (n : ℕ) (s : DepState N) :
    (strainSchemeStep_appliedStress lam0 sigmaA lam eps0)^[n] (depToStrainState s) =
      depToStrainState ((depSchemeStep_appliedStress lam0 sigmaA lam eps0)^[n] s) := by
  induction n with | zero => rfl | succ n ih =>
    simp only [Function.iterate_succ_apply', ih, strainSchemeStep_appliedStress_depToStrainState]
end StrainSchemes

section EvenGrid
theorem strainSchemeStep_fixedEps_preserves (hN : ∀ i, Even (N i))
    (lam0 : Elasticity.FourthOrderTensor (Fin 3))
    (lam : Cell N → Elasticity.FourthOrderTensor (Fin 3))
    (eps0 : Cell N → Matrix (Fin 3) (Fin 3) ℝ) {state : StrainState N}
    (hd1 : IsRealStrainFourier N state.1) (hd2 : IsRealStrainFourier N state.2.1)
    (hd10 : state.1 0 = 0) (hd20 : state.2.1 0 = 0)
    (hd1pi : state.1 (piMode N) = 0) (hd2pi : state.2.1 (piMode N) = 0) :
    let next := strainSchemeStep_fixedEps lam0 lam eps0 state
    IsRealStrainFourier N next.1 ∧ IsRealStrainFourier N next.2.1 ∧
      next.1 0 = 0 ∧ next.2.1 0 = 0 ∧ next.1 (piMode N) = 0 ∧ next.2.1 (piMode N) = 0 := by
  have hr := strainUpdateFourier_preserves_isRealStrainFourier lam0 state.2.2 lam eps0 hd1 hd2
  have hz := strainUpdateFourier_zero lam0 state.2.2 lam eps0 state.1 state.2.1
  have hp := strainUpdateFourier_piMode hN lam0 state.2.2 lam eps0 state.1 state.2.1
  refine ⟨hr.1, hr.2, ?_, ?_, ?_, ?_⟩ <;>
    simp [strainSchemeStep_fixedEps_apply, hz.1, hz.2, hp.1, hp.2, hd10, hd20, hd1pi, hd2pi]

theorem strainSchemeStep_appliedStress_preserves (hN : ∀ i, Even (N i))
    (lam0 : Elasticity.FourthOrderTensor (Fin 3)) (sigmaA : Matrix (Fin 3) (Fin 3) ℝ)
    (lam : Cell N → Elasticity.FourthOrderTensor (Fin 3))
    (eps0 : Cell N → Matrix (Fin 3) (Fin 3) ℝ) {state : StrainState N}
    (hd1 : IsRealStrainFourier N state.1) (hd2 : IsRealStrainFourier N state.2.1)
    (hd10 : state.1 0 = 0) (hd20 : state.2.1 0 = 0)
    (hd1pi : state.1 (piMode N) = 0) (hd2pi : state.2.1 (piMode N) = 0) :
    let next := strainSchemeStep_appliedStress lam0 sigmaA lam eps0 state
    IsRealStrainFourier N next.1 ∧ IsRealStrainFourier N next.2.1 ∧ next.1 0 = 0 ∧
      next.2.1 0 = 0 ∧ next.1 (piMode N) = 0 ∧ next.2.1 (piMode N) = 0 ∧ next.2.2.IsSymm := by
  have hf := strainSchemeStep_fixedEps_preserves hN lam0 lam eps0 hd1 hd2 hd10 hd20 hd1pi hd2pi
  rw [strainSchemeStep_fixedEps_apply] at hf; rw [strainSchemeStep_appliedStress_apply]
  exact ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2,
    by dsimp only; rw [appliedStressEpsStep_of_fluct_apply]; exact isSymm_applySymmInv _ _⟩

private lemma eq_zero_of_symmProd_eq_zero {d w : Fin 3 → ℂ} (hd : d ≠ 0)
    (h : symmProd d w = 0) : w = 0 := by
  rcases Function.ne_iff.mp hd with ⟨i₀, hi₀⟩
  have hdiag := congrFun (congrFun h i₀) i₀
  simp only [symmProd_apply, Matrix.zero_apply] at hdiag
  have hwi₀ : w i₀ = 0 := (mul_eq_zero.mp (by
    simpa [mul_assoc, ← two_mul] using hdiag)).resolve_left hi₀
  ext j; have hij := congrFun (congrFun h i₀) j
  simp only [symmProd_apply, Matrix.zero_apply, hwi₀, mul_zero, add_zero, mul_eq_zero] at hij
  exact (hij.resolve_left (by norm_num)).resolve_left hi₀

private lemma depUpdateFourier_fixed_iff_depFluctStrainT1Hat (hN : ∀ i, Even (N i))
    (lam0 : Elasticity.FourthOrderTensor (Fin 3)) (epsBar : Matrix (Fin 3) (Fin 3) ℝ)
    (lam : Cell N → Elasticity.FourthOrderTensor (Fin 3))
    (eps0 : Cell N → Matrix (Fin 3) (Fin 3) ℝ) (uHat : Cell N → Fin 3 → ℂ) :
    depFluctStrainT1Hat (depUpdateFourier lam0 epsBar lam eps0 uHat) =
        depFluctStrainT1Hat uHat ↔
      depUpdateFourier lam0 epsBar lam eps0 uHat = uHat := by
  refine ⟨fun hstrain ↦ funext fun h ↦ ?_, fun hfix ↦ by rw [hfix]⟩
  by_cases h0 : h = 0; · subst h0; exact depUpdateFourier_zero lam0 epsBar lam eps0 uHat
  by_cases hpi : h = piMode N
  · subst hpi; exact depUpdateFourier_piMode hN lam0 epsBar lam eps0 uHat
  have hq : tetSymbol (qVec N h) ≠ 0 :=
    fun hz ↦ ((tetSymbol_qVec_eq_zero_iff N hN h).mp hz).elim h0 hpi
  have hdiff := congrFun hstrain h
  rw [depFluctStrainT1Hat_apply, depFluctStrainT1Hat_apply, ← sub_eq_zero,
    ← symmProd_sub_right] at hdiff
  exact sub_eq_zero.mp (eq_zero_of_symmProd_eq_zero hq hdiff)

/-- Fixed-point equivalence between `strainSchemeStep_fixedEps` on `depToStrainState s` and
`depSchemeStep_fixedEps` on `s`. -/
theorem strainSchemeStep_fixedEps_fixed_depToStrainState_iff (hN : ∀ i, Even (N i))
    (lam0 : Elasticity.FourthOrderTensor (Fin 3))
    (lam : Cell N → Elasticity.FourthOrderTensor (Fin 3))
    (eps0 : Cell N → Matrix (Fin 3) (Fin 3) ℝ) (s : DepState N) :
    strainSchemeStep_fixedEps lam0 lam eps0 (depToStrainState s) = depToStrainState s ↔
      depSchemeStep_fixedEps lam0 lam eps0 s = s := by
  rw [strainSchemeStep_fixedEps_depToStrainState, depToStrainState_apply, depToStrainState_apply]
  refine ⟨fun h ↦ ?_, fun heq ↦ by rw [heq]⟩
  simp only [Prod.mk.injEq, depSchemeStep_fixedEps_apply] at h; rw [depSchemeStep_fixedEps_apply]
  exact Prod.ext
    ((depUpdateFourier_fixed_iff_depFluctStrainT1Hat hN lam0 s.2 lam eps0 s.1).mp h.1) rfl

/-- Fixed-point equivalence between `strainSchemeStep_appliedStress` on `depToStrainState s`
and `depSchemeStep_appliedStress` on `s`. -/
theorem strainSchemeStep_appliedStress_fixed_depToStrainState_iff (hN : ∀ i, Even (N i))
    (lam0 : Elasticity.FourthOrderTensor (Fin 3)) (sigmaA : Matrix (Fin 3) (Fin 3) ℝ)
    (lam : Cell N → Elasticity.FourthOrderTensor (Fin 3))
    (eps0 : Cell N → Matrix (Fin 3) (Fin 3) ℝ) (s : DepState N) :
    strainSchemeStep_appliedStress lam0 sigmaA lam eps0 (depToStrainState s) =
        depToStrainState s ↔
      depSchemeStep_appliedStress lam0 sigmaA lam eps0 s = s := by
  rw [strainSchemeStep_appliedStress_depToStrainState, depToStrainState_apply,
    depToStrainState_apply]
  refine ⟨fun h ↦ ?_, fun heq ↦ by rw [heq]⟩
  simp only [Prod.mk.injEq, depSchemeStep_appliedStress_apply] at h
  rw [depSchemeStep_appliedStress_apply]
  exact Prod.ext
    ((depUpdateFourier_fixed_iff_depFluctStrainT1Hat hN lam0 s.2 lam eps0 s.1).mp h.1) h.2.2

/-- Fixed points of `strainSchemeStep_fixedEps` on compatible real states `depToStrainState s`
coincide with real-space mechanical equilibrium `∀ r, totalForce ... = 0`. -/
theorem strainSchemeStep_fixedEps_fixed_iff_totalForce (hN : ∀ i, Even (N i))
    {lam0 : Elasticity.FourthOrderTensor (Fin 3)}
    (hellip : ∀ n : Fin 3 → ℝ, n ≠ 0 → (Elasticity.acousticTensor lam0 n).PosDef)
    (lam : Cell N → Elasticity.FourthOrderTensor (Fin 3))
    (eps0 : Cell N → Matrix (Fin 3) (Fin 3) ℝ) {s : DepState N}
    (hu : IsRealDispFourier N s.1) :
    strainSchemeStep_fixedEps lam0 lam eps0 (depToStrainState s) = depToStrainState s ↔
      ∀ r, totalForce hN s.2 lam eps0 (fun r i ↦ (dispIFT s.1 r i).re) r = 0 := by
  rw [strainSchemeStep_fixedEps_fixed_depToStrainState_iff hN, depSchemeStep_fixedEps_apply,
    Prod.ext_iff, and_iff_left rfl, depUpdateFourier_fixed_iff hN hellip s.2 lam eps0 hu]

/-- Fixed points of `strainSchemeStep_appliedStress` on compatible real states
`depToStrainState s` coincide with simultaneous mechanical and applied-stress equilibrium. -/
theorem strainSchemeStep_appliedStress_fixed_iff_eq (hN : ∀ i, Even (N i))
    {lam0 : Elasticity.FourthOrderTensor (Fin 3)} (hlam0 : Elasticity.HasMinorSymm lam0)
    (hdet : (Elasticity.voigtMatrixOfTensor lam0).det ≠ 0)
    (hellip : ∀ n : Fin 3 → ℝ, n ≠ 0 → (Elasticity.acousticTensor lam0 n).PosDef)
    (sigmaA : Matrix (Fin 3) (Fin 3) ℝ) (hsigmaA : sigmaA.IsSymm)
    (lam : Cell N → Elasticity.FourthOrderTensor (Fin 3))
    (hlam : ∀ r, Elasticity.HasMinorSymm (lam r))
    (eps0 : Cell N → Matrix (Fin 3) (Fin 3) ℝ) {s : DepState N}
    (hu : IsRealDispFourier N s.1) (hepsBar : s.2.IsSymm) :
    strainSchemeStep_appliedStress lam0 sigmaA lam eps0 (depToStrainState s) =
        depToStrainState s ↔
      (∀ r, totalForce hN s.2 lam eps0 (fun r i ↦ (dispIFT s.1 r i).re) r = 0) ∧
        avgField (finalStress s.2 lam eps0 (fun r i ↦ (dispIFT s.1 r i).re)) = sigmaA := by
  rw [strainSchemeStep_appliedStress_fixed_depToStrainState_iff hN,
    depSchemeStep_appliedStress_fixed_iff hN hlam0 hdet hellip sigmaA hsigmaA lam hlam eps0 hu
      hepsBar]
end EvenGrid
end WithNeZero
end StrainAlgorithm

end Papers.arxiv_2405_11168
