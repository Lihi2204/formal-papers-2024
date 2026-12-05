module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maciej Blaszak, Krzysztof Marciniak,
   "Algebraic curves as a source of separable multi-Hamiltonian systems", arXiv:2401.04673 (v1),
   https://arxiv.org/abs/2401.04673, DOI: https://doi.org/10.46298/ocnmp.12861. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_04673.StackelTransform

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Hénon–Heiles Stäckel Conjugate Pair

Under standard Lean axioms, formalization of Example 2 of Blaszak and Marciniak, *Algebraic curves
as a source of separable multi-Hamiltonian systems* (`arXiv:2401.04673v1`), covering:

- **Algebraic curve & canonical transformations**: `henonHeilesCurve`,
  `henonHeilesCurve_eq_hyperellipticBiparamCurve`, `sepToViete`, `sepToViete_canonical`,
  `vieteToFlat`, `vieteToFlat_canonical`.
- **Viète and flat Stäckel conjugate Hamiltonians**: `henonHeilesVieteHam1`,
  `henonHeilesVieteHam2`, `henonHeilesVieteHam`, `henonHeilesVieteHam_solves_curve`,
  `henonHeilesHam1`, `henonHeilesHam2`, `henonHeilesHam`, `henonHeilesDualHam1`,
  `henonHeilesDualHam2`, `henonHeilesDualHam`, `henonHeilesVieteHam_comp_vieteToFlat`,
  `henonHeiles_mem_invariantLeaf_iff`, `henonHeiles_flat_solves_curve`.
- **Stäckel transform & reciprocal time link**: `henonHeilesStackelMatrix`,
  `henonHeilesStackelMatrixInv`, `henonHeilesStackelMatrix_mul_inv`,
  `stackelMatrix_henonHeilesHam`, `henonHeiles_grad_transform`,
  `henonHeiles_hamiltonianVec_transform`, `henonHeiles_hamiltonianVec_inv_transform`,
  `henonHeiles_reciprocal_timeChange`, and `witness_henonHeiles_example2`.

## Source correspondence

From `main.tex` (Section 4, Example 2, lines 1086–1175):
- `\label{E1}`, `\label{ziuta}`: 4-parameter hyperelliptic separation curve `henonHeilesCurve`.
- `\label{flat}`: Viète coordinates `(q₁, q₂, p₁, p₂)` via `sepToViete` and flat coordinates
  `(x₁, x₂, y₁, y₂)` via `vieteToFlat`.
- `\label{hh}`: integrable Hénon–Heiles Hamiltonians `henonHeilesHam`, Stäckel-conjugate
  Hamiltonians `henonHeilesDualHam`, Stäckel matrix `henonHeilesStackelMatrix`,
  vector-field transformation $X = A \bar{X}$, $\bar{X} = A^{-1} X$, and multi-time reciprocal
  link `henonHeiles_reciprocal_timeChange`.
-/

public section

namespace Papers.arxiv_2401_04673

open Dynamics
open scoped Matrix Topology

/-! ### Private derivative and matrix-vector helpers -/

section HenonHeilesHelpers

private lemma partialDeriv_coord {m : ℕ} (q r : Fin m) (x : Fin m → ℝ) :
    partialDeriv q (fun y : Fin m → ℝ ↦ y r) x = if q = r then 1 else 0 := by
  by_cases hqr : q = r
  · subst hqr; simp only [↓reduceIte, partialDeriv_coord_self]
  · simp only [hqr, ↓reduceIte, partialDeriv_coord_of_ne hqr]

private lemma partialDeriv_coord_sq {m : ℕ} (q r : Fin m) (x : Fin m → ℝ) :
    partialDeriv q (fun y : Fin m → ℝ ↦ y r ^ 2) x =
      2 * x r * (if q = r then 1 else 0) := by
  have hc : DifferentiableAt ℝ (fun y : Fin m → ℝ ↦ y r) x :=
    differentiableAt_pi.mp (differentiableAt_id (𝕜 := ℝ)) r
  have hsq : (fun y : Fin m → ℝ ↦ y r ^ 2) = fun y ↦ y r * y r := funext fun _ ↦ sq _
  rw [hsq, partialDeriv_mul q hc hc, partialDeriv_coord q r x]
  ring

private lemma partialDeriv_coord_pow4 {m : ℕ} (q r : Fin m) (x : Fin m → ℝ) :
    partialDeriv q (fun y : Fin m → ℝ ↦ y r ^ 4) x =
      4 * x r ^ 3 * (if q = r then 1 else 0) := by
  have hc : DifferentiableAt ℝ (fun y : Fin m → ℝ ↦ y r) x :=
    differentiableAt_pi.mp (differentiableAt_id (𝕜 := ℝ)) r
  have hq : (fun y : Fin m → ℝ ↦ y r ^ 4) = fun y ↦ (y r * y r) * (y r * y r) :=
    funext fun _ ↦ by ring
  rw [hq, partialDeriv_mul q (by fun_prop) (by fun_prop),
    partialDeriv_mul q hc hc, partialDeriv_coord q r x]
  ring

private lemma differentiableAt_div_fn (f g : (Fin 4 → ℝ) → ℝ) {ξ : Fin 4 → ℝ}
    (hf : DifferentiableAt ℝ f ξ) (hg : DifferentiableAt ℝ g ξ) (hgx : g ξ ≠ 0) :
    DifferentiableAt ℝ (fun ζ ↦ f ζ / g ζ) ξ := by
  have hdiv : (fun ζ ↦ f ζ / g ζ) = fun ζ ↦ f ζ * (g ζ)⁻¹ := funext fun _ ↦ div_eq_mul_inv _ _
  rw [hdiv]; fun_prop

private lemma hh_sum_smul_inv_eq {m d : ℕ} {AInv A : Matrix (Fin m) (Fin m) ℝ}
    (hmul : AInv * A = 1) (v : Fin m → Fin d → ℝ) (i : Fin m) :
    (∑ j : Fin m, AInv i j • ∑ k : Fin m, A j k • v k) = v i := by
  ext q
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hentry : ∀ k : Fin m,
      (∑ j : Fin m, AInv i j * (A j k * v k q)) = (if i = k then 1 else 0) * v k q := by
    intro k
    have hik := congrFun (congrFun hmul i) k
    rw [Matrix.mul_apply, Matrix.one_apply] at hik
    calc ∑ j : Fin m, AInv i j * (A j k * v k q)
        = (∑ j : Fin m, AInv i j * A j k) * v k q := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = (if i = k then 1 else 0) * v k q := by rw [hik]
  simp_rw [hentry, ite_mul, one_mul, zero_mul]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

end HenonHeilesHelpers

/-! ### Separation curve and canonical coordinate charts -/

section HenonHeilesCurvesAndCharts

/-- The $4$-parameter algebraic curve generating the integrable Hénon–Heiles
Stäckel conjugate pair: $b_1 \lambda^2 + a_1 \lambda + b_2 + a_2 - \frac{1}{2}\lambda\mu^2
- \lambda^4 = 0$. -/
noncomputable def henonHeilesCurve (lam mu : ℝ) (a b : Fin 2 → ℝ) : ℝ :=
  b 0 * lam ^ 2 + a 0 * lam + b 1 + a 1 - (1 / 2 : ℝ) * lam * mu ^ 2 - lam ^ 4

theorem henonHeilesCurve_def (lam mu : ℝ) (a b : Fin 2 → ℝ) :
    henonHeilesCurve lam mu a b =
      b 0 * lam ^ 2 + a 0 * lam + b 1 + a 1 - (1 / 2 : ℝ) * lam * mu ^ 2 - lam ^ 4 := by
  unfold henonHeilesCurve; rfl

@[simp, grind =] theorem henonHeilesCurve_apply (lam mu : ℝ) (a b : Fin 2 → ℝ) :
    henonHeilesCurve lam mu a b =
      b 0 * lam ^ 2 + a 0 * lam + b 1 + a 1 - (1 / 2 : ℝ) * lam * mu ^ 2 - lam ^ 4 := by
  unfold henonHeilesCurve; rfl

/-- Identification of `henonHeilesCurve` with `hyperellipticBiparamCurve` for
$\sigma(\lambda) = -\lambda^4$, $f(\lambda) = \lambda$, and $\gamma = (2, 0)$. -/
theorem henonHeilesCurve_eq_hyperellipticBiparamCurve (lam mu : ℝ) (a b : Fin 2 → ℝ) :
    henonHeilesCurve lam mu a b =
      hyperellipticBiparamCurve (fun l ↦ -l ^ 4) (fun l ↦ l) ![2, 0] lam mu a b := by
  simp only [henonHeilesCurve_apply, hyperellipticBiparamCurve_apply, Fin.sum_univ_two,
    Fin.val_zero, Fin.val_one, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- Canonical point transformation from separation coordinates
$(\lambda_1, \lambda_2, \mu_1, \mu_2)$ to Viète coordinates $(q_1, q_2, p_1, p_2)$:
$q_1 = -\lambda_1 - \lambda_2$, $q_2 = \lambda_1 \lambda_2$,
$p_1 = (\lambda_1 \mu_1 - \lambda_2 \mu_2) / (\lambda_2 - \lambda_1)$,
$p_2 = (\mu_1 - \mu_2) / (\lambda_2 - \lambda_1)$. -/
noncomputable def sepToViete (ζ : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![-(ζ 0) - ζ 1, ζ 0 * ζ 1, (ζ 0 * ζ 2 - ζ 1 * ζ 3) / (ζ 1 - ζ 0),
    (ζ 2 - ζ 3) / (ζ 1 - ζ 0)]

theorem sepToViete_def (ζ : Fin 4 → ℝ) :
    sepToViete ζ =
      ![-(ζ 0) - ζ 1, ζ 0 * ζ 1, (ζ 0 * ζ 2 - ζ 1 * ζ 3) / (ζ 1 - ζ 0),
        (ζ 2 - ζ 3) / (ζ 1 - ζ 0)] := by
  unfold sepToViete; rfl

@[grind =] theorem sepToViete_apply (ζ : Fin 4 → ℝ) (i : Fin 4) :
    sepToViete ζ i =
      (![-(ζ 0) - ζ 1, ζ 0 * ζ 1, (ζ 0 * ζ 2 - ζ 1 * ζ 3) / (ζ 1 - ζ 0),
        (ζ 2 - ζ 3) / (ζ 1 - ζ 0)] : Fin 4 → ℝ) i := by
  unfold sepToViete; rfl

@[simp] theorem sepToViete_zero (ζ : Fin 4 → ℝ) : sepToViete ζ 0 = -(ζ 0) - ζ 1 := by
  unfold sepToViete; rfl

@[simp] theorem sepToViete_one (ζ : Fin 4 → ℝ) : sepToViete ζ 1 = ζ 0 * ζ 1 := by
  unfold sepToViete; rfl

@[simp] theorem sepToViete_two (ζ : Fin 4 → ℝ) :
    sepToViete ζ 2 = (ζ 0 * ζ 2 - ζ 1 * ζ 3) / (ζ 1 - ζ 0) := by
  unfold sepToViete; rfl

@[simp] theorem sepToViete_three (ζ : Fin 4 → ℝ) :
    sepToViete ζ 3 = (ζ 2 - ζ 3) / (ζ 1 - ζ 0) := by
  unfold sepToViete; rfl

private lemma fin4_zero : (0 : Fin 4) = finSumFinEquiv (m := 2) (n := 2) (Sum.inl 0) :=
  Fin.ext (by simp [finSumFinEquiv])

private lemma fin4_one : (1 : Fin 4) = finSumFinEquiv (m := 2) (n := 2) (Sum.inl 1) :=
  Fin.ext (by simp [finSumFinEquiv])

private lemma fin4_two : (2 : Fin 4) = finSumFinEquiv (m := 2) (n := 2) (Sum.inr 0) :=
  Fin.ext (by simp [finSumFinEquiv])

private lemma fin4_three : (3 : Fin 4) = finSumFinEquiv (m := 2) (n := 2) (Sum.inr 1) :=
  Fin.ext (by simp [finSumFinEquiv])

private lemma fin4_symm_zero : finSumFinEquiv.symm (0 : Fin (2 + 2)) = Sum.inl 0 := by
  rw [fin4_zero, Equiv.symm_apply_apply]

private lemma fin4_symm_one : finSumFinEquiv.symm (1 : Fin (2 + 2)) = Sum.inl 1 := by
  rw [fin4_one, Equiv.symm_apply_apply]

private lemma fin4_symm_two : finSumFinEquiv.symm (2 : Fin (2 + 2)) = Sum.inr 0 := by
  rw [fin4_two, Equiv.symm_apply_apply]

private lemma fin4_symm_three : finSumFinEquiv.symm (3 : Fin (2 + 2)) = Sum.inr 1 := by
  rw [fin4_three, Equiv.symm_apply_apply]

private lemma canonicalPoissonMatrix_two_eq (x : Fin (2 + 2) → ℝ) :
    canonicalPoissonMatrix x =
      Matrix.of ![![0, 0, 1, 0], ![0, 0, 0, 1], ![-1, 0, 0, 0], ![0, -1, 0, 0]] := by
  ext i j
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> simp
  have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by fin_cases j <;> simp
  rcases hi with rfl | rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl <;>
    simp [canonicalPoissonMatrix_apply, productPoissonMatrix_apply, fin4_symm_zero,
      fin4_symm_one, fin4_symm_two, fin4_symm_three]

private lemma matrix_mul_four (A B : Matrix (Fin 4) (Fin 4) ℝ) (i j : Fin 4) :
    (A * B) i j = A i 0 * B 0 j + A i 1 * B 1 j + A i 2 * B 2 j + A i 3 * B 3 j := by
  rw [Matrix.mul_apply, Fin.sum_univ_four]

private lemma partialDeriv_sepToViete {ζ : Fin 4 → ℝ} (hne : ζ 0 ≠ ζ 1) (i j : Fin 4) :
    partialDeriv j (fun y ↦ sepToViete y i) ζ =
      ![![-1, -1, 0, 0],
        ![ζ 1, ζ 0, 0, 0],
        ![(ζ 1 * (ζ 2 - ζ 3)) / (ζ 1 - ζ 0) ^ 2,
          -(ζ 0 * (ζ 2 - ζ 3)) / (ζ 1 - ζ 0) ^ 2,
          ζ 0 / (ζ 1 - ζ 0),
          -(ζ 1 / (ζ 1 - ζ 0))],
        ![(ζ 2 - ζ 3) / (ζ 1 - ζ 0) ^ 2,
          -(ζ 2 - ζ 3) / (ζ 1 - ζ 0) ^ 2,
          1 / (ζ 1 - ζ 0),
          -(1 / (ζ 1 - ζ 0))]] i j := by
  have hden : ζ 1 - ζ 0 ≠ 0 := sub_ne_zero.mpr hne.symm
  have hd : DifferentiableAt ℝ (fun y : Fin 4 → ℝ ↦ y 1 - y 0) ζ := by fun_prop
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> simp
  rcases hi with rfl | rfl | rfl | rfl
  · have hfn : (fun y ↦ sepToViete y 0) = fun y : Fin 4 → ℝ ↦ -(y 0) - y 1 :=
      funext fun y ↦ sepToViete_zero y
    rw [hfn, partialDeriv_sub j (by fun_prop) (by fun_prop), partialDeriv_neg,
      partialDeriv_coord j 0 ζ, partialDeriv_coord j 1 ζ]
    fin_cases j <;> simp
  · have hfn : (fun y ↦ sepToViete y 1) = fun y : Fin 4 → ℝ ↦ y 0 * y 1 :=
      funext fun y ↦ sepToViete_one y
    rw [hfn, partialDeriv_mul j (by fun_prop) (by fun_prop),
      partialDeriv_coord j 0 ζ, partialDeriv_coord j 1 ζ]
    fin_cases j <;> simp
  · have hfn : (fun y ↦ sepToViete y 2) =
        fun y : Fin 4 → ℝ ↦ (y 0 * y 2 - y 1 * y 3) / (y 1 - y 0) :=
      funext fun y ↦ sepToViete_two y
    rw [hfn, partialDeriv_div j (by fun_prop) hd hden,
      partialDeriv_sub j (by fun_prop) (by fun_prop),
      partialDeriv_sub j (by fun_prop) (by fun_prop),
      partialDeriv_mul j (by fun_prop) (by fun_prop),
      partialDeriv_mul j (by fun_prop) (by fun_prop),
      partialDeriv_coord j 0 ζ, partialDeriv_coord j 1 ζ,
      partialDeriv_coord j 2 ζ, partialDeriv_coord j 3 ζ]
    fin_cases j <;> simp <;> field_simp [hden] <;> ring
  · have hfn : (fun y ↦ sepToViete y 3) =
        fun y : Fin 4 → ℝ ↦ (y 2 - y 3) / (y 1 - y 0) :=
      funext fun y ↦ sepToViete_three y
    rw [hfn, partialDeriv_div j (by fun_prop) hd hden,
      partialDeriv_sub j (by fun_prop) (by fun_prop),
      partialDeriv_sub j (by fun_prop) (by fun_prop),
      partialDeriv_coord j 0 ζ, partialDeriv_coord j 1 ζ,
      partialDeriv_coord j 2 ζ, partialDeriv_coord j 3 ζ]
    fin_cases j <;> simp <;> field_simp [hden]; ring

/-- The transformation `sepToViete` from separation coordinates to Viète coordinates is
canonical on the distinct locus $\lambda_1 \neq \lambda_2$:
$J \pi_{\mathrm{can}} J^\top = \pi_{\mathrm{can}}$. -/
theorem sepToViete_canonical {ζ : Fin 4 → ℝ} (hne : ζ 0 ≠ ζ 1) :
    coordJacobianMatrix sepToViete ζ * canonicalPoissonMatrix (n := 2) ζ *
        (coordJacobianMatrix sepToViete ζ).transpose =
      canonicalPoissonMatrix (n := 2) (sepToViete ζ) := by
  have hden : ζ 1 - ζ 0 ≠ 0 := sub_ne_zero.mpr hne.symm
  let J : Matrix (Fin 4) (Fin 4) ℝ := coordJacobianMatrix sepToViete ζ
  let C : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.of ![![0, 0, 1, 0], ![0, 0, 0, 1], ![-1, 0, 0, 0], ![0, -1, 0, 0]]
  ext i j
  rw [canonicalPoissonMatrix_two_eq ζ, canonicalPoissonMatrix_two_eq (sepToViete ζ)]
  change ((J * C) * J.transpose) i j = C i j
  simp_rw [matrix_mul_four, J, C, Matrix.transpose_apply, Matrix.of_apply,
    coordJacobianMatrix_apply, partialDeriv_sepToViete hne]
  fin_cases i <;> fin_cases j <;> simp <;> field_simp [hden] <;> ring

/-- Point transformation from flat coordinates $(x_1, x_2, y_1, y_2)$ to Viète
coordinates $(q_1, q_2, p_1, p_2)$:
$q_1 = -x_1$, $q_2 = -\frac{1}{4} x_2^2$, $p_1 = -y_1$, $p_2 = -\frac{2}{x_2} y_2$. -/
noncomputable def vieteToFlat (ξ : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![-ξ 0, -(1 / 4 : ℝ) * ξ 1 ^ 2, -ξ 2, -(2 / ξ 1) * ξ 3]

theorem vieteToFlat_def (ξ : Fin 4 → ℝ) :
    vieteToFlat ξ = ![-ξ 0, -(1 / 4 : ℝ) * ξ 1 ^ 2, -ξ 2, -(2 / ξ 1) * ξ 3] := by
  unfold vieteToFlat; rfl

@[grind =] theorem vieteToFlat_apply (ξ : Fin 4 → ℝ) (i : Fin 4) :
    vieteToFlat ξ i = ![-ξ 0, -(1 / 4 : ℝ) * ξ 1 ^ 2, -ξ 2, -(2 / ξ 1) * ξ 3] i := by
  unfold vieteToFlat; rfl

@[simp] theorem vieteToFlat_zero (ξ : Fin 4 → ℝ) : vieteToFlat ξ 0 = -ξ 0 := by
  unfold vieteToFlat; rfl

@[simp] theorem vieteToFlat_one (ξ : Fin 4 → ℝ) : vieteToFlat ξ 1 = -(1 / 4 : ℝ) * ξ 1 ^ 2 := by
  unfold vieteToFlat; rfl

@[simp] theorem vieteToFlat_two (ξ : Fin 4 → ℝ) : vieteToFlat ξ 2 = -ξ 2 := by
  unfold vieteToFlat; rfl

@[simp] theorem vieteToFlat_three (ξ : Fin 4 → ℝ) : vieteToFlat ξ 3 = -(2 / ξ 1) * ξ 3 := by
  unfold vieteToFlat; rfl

private lemma partialDeriv_vieteToFlat {ξ : Fin 4 → ℝ} (hx2 : ξ 1 ≠ 0) (i j : Fin 4) :
    partialDeriv j (fun y ↦ vieteToFlat y i) ξ =
      ![![-1, 0, 0, 0],
        ![0, -(1 / 2 : ℝ) * ξ 1, 0, 0],
        ![0, 0, -1, 0],
        ![0, 2 * ξ 3 / ξ 1 ^ 2, 0, -(2 / ξ 1)]] i j := by
  have hd1 : DifferentiableAt ℝ (fun y : Fin 4 → ℝ ↦ y 1) ξ := by fun_prop
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> simp
  rcases hi with rfl | rfl | rfl | rfl
  · have hfn : (fun y ↦ vieteToFlat y 0) = fun y : Fin 4 → ℝ ↦ -y 0 :=
      funext fun y ↦ vieteToFlat_zero y
    rw [hfn, partialDeriv_neg, partialDeriv_coord j 0 ξ]
    fin_cases j <;> simp
  · have hfn : (fun y ↦ vieteToFlat y 1) = fun y : Fin 4 → ℝ ↦ -(1 / 4 : ℝ) * y 1 ^ 2 :=
      funext fun y ↦ vieteToFlat_one y
    rw [hfn, partialDeriv_const_mul, partialDeriv_coord_sq j 1 ξ]
    fin_cases j <;> simp; ring
  · have hfn : (fun y ↦ vieteToFlat y 2) = fun y : Fin 4 → ℝ ↦ -y 2 :=
      funext fun y ↦ vieteToFlat_two y
    rw [hfn, partialDeriv_neg, partialDeriv_coord j 2 ξ]
    fin_cases j <;> simp
  · have hfn : (fun y ↦ vieteToFlat y 3) = fun y : Fin 4 → ℝ ↦ -(2 * y 3 / y 1) :=
      funext fun y ↦ by rw [vieteToFlat_three]; ring
    rw [hfn, partialDeriv_neg, partialDeriv_div j (by fun_prop) hd1 hx2,
      partialDeriv_const_mul, partialDeriv_coord j 1 ξ, partialDeriv_coord j 3 ξ]
    fin_cases j <;> simp <;> field_simp [hx2]

/-- The transformation `vieteToFlat` from flat coordinates to Viète coordinates
is canonical on the locus $x_2 \neq 0$: $J \pi_{\mathrm{can}} J^\top = \pi_{\mathrm{can}}$. -/
theorem vieteToFlat_canonical {ξ : Fin 4 → ℝ} (hx2 : ξ 1 ≠ 0) :
    coordJacobianMatrix vieteToFlat ξ * canonicalPoissonMatrix (n := 2) ξ *
        (coordJacobianMatrix vieteToFlat ξ).transpose =
      canonicalPoissonMatrix (n := 2) (vieteToFlat ξ) := by
  let J : Matrix (Fin 4) (Fin 4) ℝ := coordJacobianMatrix vieteToFlat ξ
  let C : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.of ![![0, 0, 1, 0], ![0, 0, 0, 1], ![-1, 0, 0, 0], ![0, -1, 0, 0]]
  ext i j
  rw [canonicalPoissonMatrix_two_eq ξ, canonicalPoissonMatrix_two_eq (vieteToFlat ξ)]
  change ((J * C) * J.transpose) i j = C i j
  simp_rw [matrix_mul_four, J, C, Matrix.transpose_apply, Matrix.of_apply,
    coordJacobianMatrix_apply, partialDeriv_vieteToFlat hx2]
  fin_cases i <;> fin_cases j <;> simp <;> field_simp [hx2]; ring

end HenonHeilesCurvesAndCharts

/-! ### Viète and flat Hamiltonians, dual pair, and Stäckel transform -/

section HenonHeilesHamiltonians

/-- First Hénon–Heiles Hamiltonian in Viète coordinates $(q_1, q_2, p_1, p_2)$:
$h_1 = \frac{1}{2}p_1^2 - \frac{1}{2}q_2 p_2^2 - q_1^3 + 2 q_1 q_2 + b_1 q_1$. -/
noncomputable def henonHeilesVieteHam1 (ζ : Fin 4 → ℝ) (b : Fin 2 → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ζ 2 ^ 2 - (1 / 2 : ℝ) * ζ 1 * ζ 3 ^ 2 - ζ 0 ^ 3 +
    2 * ζ 0 * ζ 1 + b 0 * ζ 0

theorem henonHeilesVieteHam1_def (ζ : Fin 4 → ℝ) (b : Fin 2 → ℝ) :
    henonHeilesVieteHam1 ζ b =
      (1 / 2 : ℝ) * ζ 2 ^ 2 - (1 / 2 : ℝ) * ζ 1 * ζ 3 ^ 2 - ζ 0 ^ 3 +
        2 * ζ 0 * ζ 1 + b 0 * ζ 0 := by
  unfold henonHeilesVieteHam1; rfl

@[simp, grind =] theorem henonHeilesVieteHam1_apply (ζ : Fin 4 → ℝ) (b : Fin 2 → ℝ) :
    henonHeilesVieteHam1 ζ b =
      (1 / 2 : ℝ) * ζ 2 ^ 2 - (1 / 2 : ℝ) * ζ 1 * ζ 3 ^ 2 - ζ 0 ^ 3 +
        2 * ζ 0 * ζ 1 + b 0 * ζ 0 := by
  unfold henonHeilesVieteHam1; rfl

/-- Second Hénon–Heiles Hamiltonian in Viète coordinates $(q_1, q_2, p_1, p_2)$:
$h_2 = -q_2 p_1 p_2 - \frac{1}{2} q_1 q_2 p_2^2 - q_1^2 q_2 + q_2^2 + b_1 q_2 - b_2$. -/
noncomputable def henonHeilesVieteHam2 (ζ : Fin 4 → ℝ) (b : Fin 2 → ℝ) : ℝ :=
  -ζ 1 * ζ 2 * ζ 3 - (1 / 2 : ℝ) * ζ 0 * ζ 1 * ζ 3 ^ 2 - ζ 0 ^ 2 * ζ 1 +
    ζ 1 ^ 2 + b 0 * ζ 1 - b 1

theorem henonHeilesVieteHam2_def (ζ : Fin 4 → ℝ) (b : Fin 2 → ℝ) :
    henonHeilesVieteHam2 ζ b =
      -ζ 1 * ζ 2 * ζ 3 - (1 / 2 : ℝ) * ζ 0 * ζ 1 * ζ 3 ^ 2 - ζ 0 ^ 2 * ζ 1 +
        ζ 1 ^ 2 + b 0 * ζ 1 - b 1 := by
  unfold henonHeilesVieteHam2; rfl

@[simp, grind =] theorem henonHeilesVieteHam2_apply (ζ : Fin 4 → ℝ) (b : Fin 2 → ℝ) :
    henonHeilesVieteHam2 ζ b =
      -ζ 1 * ζ 2 * ζ 3 - (1 / 2 : ℝ) * ζ 0 * ζ 1 * ζ 3 ^ 2 - ζ 0 ^ 2 * ζ 1 +
        ζ 1 ^ 2 + b 0 * ζ 1 - b 1 := by
  unfold henonHeilesVieteHam2; rfl

/-- Bundled pair $(h_1, h_2)$ of Hénon–Heiles Hamiltonians in Viète coordinates. -/
noncomputable def henonHeilesVieteHam (ζ : Fin 4 → ℝ) (b : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![henonHeilesVieteHam1 ζ b, henonHeilesVieteHam2 ζ b]

theorem henonHeilesVieteHam_def (ζ : Fin 4 → ℝ) (b : Fin 2 → ℝ) :
    henonHeilesVieteHam ζ b = ![henonHeilesVieteHam1 ζ b, henonHeilesVieteHam2 ζ b] := by
  unfold henonHeilesVieteHam; rfl

@[grind =] theorem henonHeilesVieteHam_apply (ζ : Fin 4 → ℝ) (b : Fin 2 → ℝ) (i : Fin 2) :
    henonHeilesVieteHam ζ b i = ![henonHeilesVieteHam1 ζ b, henonHeilesVieteHam2 ζ b] i := by
  unfold henonHeilesVieteHam; rfl

@[simp] theorem henonHeilesVieteHam_zero (ζ : Fin 4 → ℝ) (b : Fin 2 → ℝ) :
    henonHeilesVieteHam ζ b 0 = henonHeilesVieteHam1 ζ b := by
  unfold henonHeilesVieteHam; rfl

@[simp] theorem henonHeilesVieteHam_one (ζ : Fin 4 → ℝ) (b : Fin 2 → ℝ) :
    henonHeilesVieteHam ζ b 1 = henonHeilesVieteHam2 ζ b := by
  unfold henonHeilesVieteHam; rfl

/-- The Viète-coordinate Hénon–Heiles Hamiltonians satisfy the separation curve
`\label{ziuta}` in separation coordinates $(\lambda_1, \lambda_2, \mu_1, \mu_2)$ whenever
$\lambda_1 \neq \lambda_2$. -/
theorem henonHeilesVieteHam_solves_curve {ζ : Fin 4 → ℝ} (hne : ζ 0 ≠ ζ 1) (b : Fin 2 → ℝ)
    (k : Fin 2) :
    henonHeilesCurve (lamCoord k ζ) (muCoord k ζ)
      (henonHeilesVieteHam (sepToViete ζ) b) b = 0 := by
  have hden : ζ 1 - ζ 0 ≠ 0 := sub_ne_zero.mpr hne.symm
  fin_cases k
  · simp only [Fin.zero_eta, lamCoord_apply, muCoord_apply, ← fin4_zero, ← fin4_two,
      henonHeilesCurve_apply, henonHeilesVieteHam_zero, henonHeilesVieteHam_one,
      henonHeilesVieteHam1_apply, henonHeilesVieteHam2_apply, sepToViete_zero, sepToViete_one,
      sepToViete_two, sepToViete_three]
    field_simp [hden]; ring
  · simp only [Fin.mk_one, lamCoord_apply, muCoord_apply, ← fin4_one, ← fin4_three,
      henonHeilesCurve_apply, henonHeilesVieteHam_zero, henonHeilesVieteHam_one,
      henonHeilesVieteHam1_apply, henonHeilesVieteHam2_apply, sepToViete_zero, sepToViete_one,
      sepToViete_two, sepToViete_three]
    field_simp [hden]; ring

/-- First integrable Hénon–Heiles Hamiltonian in flat coordinates $(x_1, x_2, y_1, y_2)$:
$h_1 = \frac{1}{2}y_1^2 + \frac{1}{2}y_2^2 + x_1^3 + \frac{1}{2}x_1 x_2^2 - b_1 x_1$. -/
noncomputable def henonHeilesHam1 (ξ : Fin 4 → ℝ) (b : Fin 2 → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ξ 2 ^ 2 + (1 / 2 : ℝ) * ξ 3 ^ 2 + ξ 0 ^ 3 +
    (1 / 2 : ℝ) * ξ 0 * ξ 1 ^ 2 - b 0 * ξ 0

theorem henonHeilesHam1_def (ξ : Fin 4 → ℝ) (b : Fin 2 → ℝ) :
    henonHeilesHam1 ξ b =
      (1 / 2 : ℝ) * ξ 2 ^ 2 + (1 / 2 : ℝ) * ξ 3 ^ 2 + ξ 0 ^ 3 +
        (1 / 2 : ℝ) * ξ 0 * ξ 1 ^ 2 - b 0 * ξ 0 := by
  unfold henonHeilesHam1; rfl

@[simp, grind =] theorem henonHeilesHam1_apply (ξ : Fin 4 → ℝ) (b : Fin 2 → ℝ) :
    henonHeilesHam1 ξ b =
      (1 / 2 : ℝ) * ξ 2 ^ 2 + (1 / 2 : ℝ) * ξ 3 ^ 2 + ξ 0 ^ 3 +
        (1 / 2 : ℝ) * ξ 0 * ξ 1 ^ 2 - b 0 * ξ 0 := by
  unfold henonHeilesHam1; rfl

/-- Second integrable Hénon–Heiles Hamiltonian in flat coordinates $(x_1, x_2, y_1, y_2)$:
$h_2 = \frac{1}{2}x_2 y_1 y_2 - \frac{1}{2}x_1 y_2^2 + \frac{1}{4}x_1^2 x_2^2
+ \frac{1}{16}x_2^4 - \frac{1}{4}b_1 x_2^2 - b_2$. -/
noncomputable def henonHeilesHam2 (ξ : Fin 4 → ℝ) (b : Fin 2 → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ξ 1 * ξ 2 * ξ 3 - (1 / 2 : ℝ) * ξ 0 * ξ 3 ^ 2 +
    (1 / 4 : ℝ) * ξ 0 ^ 2 * ξ 1 ^ 2 + (1 / 16 : ℝ) * ξ 1 ^ 4 -
    (1 / 4 : ℝ) * b 0 * ξ 1 ^ 2 - b 1

theorem henonHeilesHam2_def (ξ : Fin 4 → ℝ) (b : Fin 2 → ℝ) :
    henonHeilesHam2 ξ b =
      (1 / 2 : ℝ) * ξ 1 * ξ 2 * ξ 3 - (1 / 2 : ℝ) * ξ 0 * ξ 3 ^ 2 +
        (1 / 4 : ℝ) * ξ 0 ^ 2 * ξ 1 ^ 2 + (1 / 16 : ℝ) * ξ 1 ^ 4 -
        (1 / 4 : ℝ) * b 0 * ξ 1 ^ 2 - b 1 := by
  unfold henonHeilesHam2; rfl

@[simp, grind =] theorem henonHeilesHam2_apply (ξ : Fin 4 → ℝ) (b : Fin 2 → ℝ) :
    henonHeilesHam2 ξ b =
      (1 / 2 : ℝ) * ξ 1 * ξ 2 * ξ 3 - (1 / 2 : ℝ) * ξ 0 * ξ 3 ^ 2 +
        (1 / 4 : ℝ) * ξ 0 ^ 2 * ξ 1 ^ 2 + (1 / 16 : ℝ) * ξ 1 ^ 4 -
        (1 / 4 : ℝ) * b 0 * ξ 1 ^ 2 - b 1 := by
  unfold henonHeilesHam2; rfl

/-- Exact algebraic transformation from Viète to flat coordinates (`\label{flat}` $\mapsto$
`\label{hh}`) for $h_1$ whenever $x_2 \neq 0$. -/
theorem henonHeilesVieteHam1_comp_vieteToFlat {ξ : Fin 4 → ℝ} (hx2 : ξ 1 ≠ 0) (b : Fin 2 → ℝ) :
    henonHeilesVieteHam1 (vieteToFlat ξ) b = henonHeilesHam1 ξ b := by
  simp only [henonHeilesVieteHam1_apply, henonHeilesHam1_apply, vieteToFlat_zero,
    vieteToFlat_one, vieteToFlat_two, vieteToFlat_three]
  field_simp [hx2]; ring

/-- Exact algebraic transformation from Viète to flat coordinates (`\label{flat}` $\mapsto$
`\label{hh}`) for $h_2$ whenever $x_2 \neq 0$. -/
theorem henonHeilesVieteHam2_comp_vieteToFlat {ξ : Fin 4 → ℝ} (hx2 : ξ 1 ≠ 0) (b : Fin 2 → ℝ) :
    henonHeilesVieteHam2 (vieteToFlat ξ) b = henonHeilesHam2 ξ b := by
  simp only [henonHeilesVieteHam2_apply, henonHeilesHam2_apply, vieteToFlat_zero,
    vieteToFlat_one, vieteToFlat_two, vieteToFlat_three]
  field_simp [hx2]; ring

/-- First Stäckel-conjugate Hénon–Heiles Hamiltonian $\bar{h}_1$ in flat coordinates:
$\bar{h}_1 = \frac{1}{2x_1}y_1^2 + \frac{1}{2x_1}y_2^2 + x_1^2 + \frac{1}{2}x_2^2
- \frac{a_1}{x_1}$. -/
noncomputable def henonHeilesDualHam1 (ξ : Fin 4 → ℝ) (a : Fin 2 → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ξ 2 ^ 2 / ξ 0 + (1 / 2 : ℝ) * ξ 3 ^ 2 / ξ 0 +
    ξ 0 ^ 2 + (1 / 2 : ℝ) * ξ 1 ^ 2 - a 0 / ξ 0

theorem henonHeilesDualHam1_def (ξ : Fin 4 → ℝ) (a : Fin 2 → ℝ) :
    henonHeilesDualHam1 ξ a =
      (1 / 2 : ℝ) * ξ 2 ^ 2 / ξ 0 + (1 / 2 : ℝ) * ξ 3 ^ 2 / ξ 0 +
        ξ 0 ^ 2 + (1 / 2 : ℝ) * ξ 1 ^ 2 - a 0 / ξ 0 := by
  unfold henonHeilesDualHam1; rfl

@[simp, grind =] theorem henonHeilesDualHam1_apply (ξ : Fin 4 → ℝ) (a : Fin 2 → ℝ) :
    henonHeilesDualHam1 ξ a =
      (1 / 2 : ℝ) * ξ 2 ^ 2 / ξ 0 + (1 / 2 : ℝ) * ξ 3 ^ 2 / ξ 0 +
        ξ 0 ^ 2 + (1 / 2 : ℝ) * ξ 1 ^ 2 - a 0 / ξ 0 := by
  unfold henonHeilesDualHam1; rfl

/-- Second Stäckel-conjugate Hénon–Heiles Hamiltonian $\bar{h}_2$ in flat coordinates:
$\bar{h}_2 = -\frac{x_2^2}{8x_1}y_1^2 + \left(-\frac{1}{2}x_1 - \frac{x_2^2}{8x_1}\right)y_2^2
+ \frac{1}{2}x_2 y_1 y_2 - \frac{1}{16}x_2^4 + \frac{1}{4}a_1\frac{x_2^2}{x_1} - a_2$. -/
noncomputable def henonHeilesDualHam2 (ξ : Fin 4 → ℝ) (a : Fin 2 → ℝ) : ℝ :=
  -(ξ 1 ^ 2 / (8 * ξ 0)) * ξ 2 ^ 2 +
    (-(1 / 2 : ℝ) * ξ 0 - ξ 1 ^ 2 / (8 * ξ 0)) * ξ 3 ^ 2 +
    (1 / 2 : ℝ) * ξ 1 * ξ 2 * ξ 3 - (1 / 16 : ℝ) * ξ 1 ^ 4 +
    (1 / 4 : ℝ) * a 0 * (ξ 1 ^ 2 / ξ 0) - a 1

theorem henonHeilesDualHam2_def (ξ : Fin 4 → ℝ) (a : Fin 2 → ℝ) :
    henonHeilesDualHam2 ξ a =
      -(ξ 1 ^ 2 / (8 * ξ 0)) * ξ 2 ^ 2 +
        (-(1 / 2 : ℝ) * ξ 0 - ξ 1 ^ 2 / (8 * ξ 0)) * ξ 3 ^ 2 +
        (1 / 2 : ℝ) * ξ 1 * ξ 2 * ξ 3 - (1 / 16 : ℝ) * ξ 1 ^ 4 +
        (1 / 4 : ℝ) * a 0 * (ξ 1 ^ 2 / ξ 0) - a 1 := by
  unfold henonHeilesDualHam2; rfl

@[simp, grind =] theorem henonHeilesDualHam2_apply (ξ : Fin 4 → ℝ) (a : Fin 2 → ℝ) :
    henonHeilesDualHam2 ξ a =
      -(ξ 1 ^ 2 / (8 * ξ 0)) * ξ 2 ^ 2 +
        (-(1 / 2 : ℝ) * ξ 0 - ξ 1 ^ 2 / (8 * ξ 0)) * ξ 3 ^ 2 +
        (1 / 2 : ℝ) * ξ 1 * ξ 2 * ξ 3 - (1 / 16 : ℝ) * ξ 1 ^ 4 +
        (1 / 4 : ℝ) * a 0 * (ξ 1 ^ 2 / ξ 0) - a 1 := by
  unfold henonHeilesDualHam2; rfl

/-- Bundled pair $(h_1, h_2)$ of Hénon–Heiles Hamiltonians in flat coordinates. -/
noncomputable def henonHeilesHam (ξ : Fin 4 → ℝ) (b : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![henonHeilesHam1 ξ b, henonHeilesHam2 ξ b]

theorem henonHeilesHam_def (ξ : Fin 4 → ℝ) (b : Fin 2 → ℝ) :
    henonHeilesHam ξ b = ![henonHeilesHam1 ξ b, henonHeilesHam2 ξ b] := by
  unfold henonHeilesHam; rfl

@[grind =] theorem henonHeilesHam_apply (ξ : Fin 4 → ℝ) (b : Fin 2 → ℝ) (i : Fin 2) :
    henonHeilesHam ξ b i = ![henonHeilesHam1 ξ b, henonHeilesHam2 ξ b] i := by
  unfold henonHeilesHam; rfl

@[simp] theorem henonHeilesHam_zero (ξ : Fin 4 → ℝ) (b : Fin 2 → ℝ) :
    henonHeilesHam ξ b 0 = henonHeilesHam1 ξ b := by
  unfold henonHeilesHam; rfl

@[simp] theorem henonHeilesHam_one (ξ : Fin 4 → ℝ) (b : Fin 2 → ℝ) :
    henonHeilesHam ξ b 1 = henonHeilesHam2 ξ b := by
  unfold henonHeilesHam; rfl

/-- Bundled Viète-to-flat transformation of `henonHeilesVieteHam` whenever $x_2 \neq 0$. -/
theorem henonHeilesVieteHam_comp_vieteToFlat {ξ : Fin 4 → ℝ} (hx2 : ξ 1 ≠ 0) (b : Fin 2 → ℝ) :
    henonHeilesVieteHam (vieteToFlat ξ) b = henonHeilesHam ξ b := by
  ext i; fin_cases i
  · exact henonHeilesVieteHam1_comp_vieteToFlat hx2 b
  · exact henonHeilesVieteHam2_comp_vieteToFlat hx2 b

/-- Bundled pair $(\bar{h}_1, \bar{h}_2)$ of Stäckel-conjugate Hénon–Heiles Hamiltonians. -/
noncomputable def henonHeilesDualHam (ξ : Fin 4 → ℝ) (a : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![henonHeilesDualHam1 ξ a, henonHeilesDualHam2 ξ a]

theorem henonHeilesDualHam_def (ξ : Fin 4 → ℝ) (a : Fin 2 → ℝ) :
    henonHeilesDualHam ξ a = ![henonHeilesDualHam1 ξ a, henonHeilesDualHam2 ξ a] := by
  unfold henonHeilesDualHam; rfl

@[grind =] theorem henonHeilesDualHam_apply (ξ : Fin 4 → ℝ) (a : Fin 2 → ℝ) (i : Fin 2) :
    henonHeilesDualHam ξ a i = ![henonHeilesDualHam1 ξ a, henonHeilesDualHam2 ξ a] i := by
  unfold henonHeilesDualHam; rfl

@[simp] theorem henonHeilesDualHam_zero (ξ : Fin 4 → ℝ) (a : Fin 2 → ℝ) :
    henonHeilesDualHam ξ a 0 = henonHeilesDualHam1 ξ a := by
  unfold henonHeilesDualHam; rfl

@[simp] theorem henonHeilesDualHam_one (ξ : Fin 4 → ℝ) (a : Fin 2 → ℝ) :
    henonHeilesDualHam ξ a 1 = henonHeilesDualHam2 ξ a := by
  unfold henonHeilesDualHam; rfl

/-- The $2 \times 2$ Hénon–Heiles Stäckel matrix
$A_{\mathrm{HH}}(x) = \begin{pmatrix} x_1 & 0 \\ \frac{1}{4} x_2^2 & 1 \end{pmatrix}$. -/
noncomputable def henonHeilesStackelMatrix (ξ : Fin 4 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![ξ 0, 0], ![(1 / 4 : ℝ) * ξ 1 ^ 2, 1]]

theorem henonHeilesStackelMatrix_def (ξ : Fin 4 → ℝ) :
    henonHeilesStackelMatrix ξ = ![![ξ 0, 0], ![(1 / 4 : ℝ) * ξ 1 ^ 2, 1]] := by
  unfold henonHeilesStackelMatrix; rfl

@[simp, grind =] theorem henonHeilesStackelMatrix_apply (ξ : Fin 4 → ℝ) (i j : Fin 2) :
    henonHeilesStackelMatrix ξ i j = ![![ξ 0, 0], ![(1 / 4 : ℝ) * ξ 1 ^ 2, 1]] i j := by
  unfold henonHeilesStackelMatrix; rfl

/-- The explicit inverse $2 \times 2$ Hénon–Heiles Stäckel matrix
$A_{\mathrm{HH}}^{-1}(x) = \begin{pmatrix} \frac{1}{x_1} & 0 \\ -\frac{x_2^2}{4x_1} & 1
\end{pmatrix}$. -/
noncomputable def henonHeilesStackelMatrixInv (ξ : Fin 4 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![1 / ξ 0, 0], ![-ξ 1 ^ 2 / (4 * ξ 0), 1]]

theorem henonHeilesStackelMatrixInv_def (ξ : Fin 4 → ℝ) :
    henonHeilesStackelMatrixInv ξ = ![![1 / ξ 0, 0], ![-ξ 1 ^ 2 / (4 * ξ 0), 1]] := by
  unfold henonHeilesStackelMatrixInv; rfl

@[simp, grind =] theorem henonHeilesStackelMatrixInv_apply (ξ : Fin 4 → ℝ) (i j : Fin 2) :
    henonHeilesStackelMatrixInv ξ i j = ![![1 / ξ 0, 0], ![-ξ 1 ^ 2 / (4 * ξ 0), 1]] i j := by
  unfold henonHeilesStackelMatrixInv; rfl

/-- For $x_1 \neq 0$, $A_{\mathrm{HH}}(x) A_{\mathrm{HH}}^{-1}(x) = I_2$ and
$A_{\mathrm{HH}}^{-1}(x) A_{\mathrm{HH}}(x) = I_2$. -/
theorem henonHeilesStackelMatrix_mul_inv {ξ : Fin 4 → ℝ} (hx1 : ξ 0 ≠ 0) :
    henonHeilesStackelMatrix ξ * henonHeilesStackelMatrixInv ξ = 1 ∧
    henonHeilesStackelMatrixInv ξ * henonHeilesStackelMatrix ξ = 1 := by
  constructor <;>
  · ext i j
    fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, henonHeilesStackelMatrix_apply,
      henonHeilesStackelMatrixInv_apply, Matrix.one_apply] <;>
    norm_num <;> field_simp [hx1]; ring

/-- The Stäckel matrix of `henonHeilesHam` equals `henonHeilesStackelMatrix ξ`. -/
theorem stackelMatrix_henonHeilesHam (ξ : Fin 4 → ℝ) (b : Fin 2 → ℝ) :
    stackelMatrix henonHeilesHam ξ b = henonHeilesStackelMatrix ξ := by
  ext i j
  fin_cases i <;> fin_cases j
  · simp only [Fin.zero_eta, stackelMatrix_apply, henonHeilesHam_zero, henonHeilesHam1_apply,
      henonHeilesStackelMatrix_apply, Matrix.cons_val_zero]
    rw [partialDeriv_sub 0 (by fun_prop) (by fun_prop), partialDeriv_const,
      partialDeriv_mul 0 (by fun_prop) (by fun_prop), partialDeriv_coord, partialDeriv_const]
    simp only [↓reduceIte]; ring
  · simp only [Fin.zero_eta, Fin.mk_one, stackelMatrix_apply, henonHeilesHam_zero,
      henonHeilesHam1_apply, henonHeilesStackelMatrix_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    rw [partialDeriv_sub 1 (by fun_prop) (by fun_prop), partialDeriv_const,
      partialDeriv_mul 1 (by fun_prop) (by fun_prop), partialDeriv_coord, partialDeriv_const]
    simp only [one_ne_zero, ↓reduceIte]; ring
  · simp only [Fin.mk_one, Fin.zero_eta, stackelMatrix_apply, henonHeilesHam_one,
      henonHeilesHam2_apply, henonHeilesStackelMatrix_apply, Matrix.cons_val_one,
      Matrix.cons_val_zero]
    rw [partialDeriv_sub 0 (by fun_prop) (by fun_prop),
      partialDeriv_sub 0 (by fun_prop) (by fun_prop), partialDeriv_const,
      partialDeriv_mul 0 (by fun_prop) (by fun_prop), partialDeriv_const_mul,
      partialDeriv_coord, partialDeriv_const, partialDeriv_coord]
    simp only [zero_ne_one, ↓reduceIte]; ring
  · simp only [Fin.mk_one, stackelMatrix_apply, henonHeilesHam_one, henonHeilesHam2_apply,
      henonHeilesStackelMatrix_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [partialDeriv_sub 1 (by fun_prop) (by fun_prop),
      partialDeriv_sub 1 (by fun_prop) (by fun_prop), partialDeriv_const,
      partialDeriv_mul 1 (by fun_prop) (by fun_prop), partialDeriv_const_mul,
      partialDeriv_coord, partialDeriv_const, partialDeriv_coord]
    simp only [one_ne_zero, ↓reduceIte]; ring

/-- Mutual inversion of the Hénon–Heiles Stäckel-conjugate Hamiltonians:
for $x_1 \neq 0$, $h(x, y, b) = a \iff \bar{h}(x, y, a) = b$, so both characterize the same
invariant leaf $M_{a,b}$. -/
theorem henonHeiles_mem_invariantLeaf_iff {ξ : Fin 4 → ℝ} (hx1 : ξ 0 ≠ 0) (a b : Fin 2 → ℝ) :
    henonHeilesHam ξ b = a ↔ henonHeilesDualHam ξ a = b := by
  constructor
  · intro h
    have h0 : henonHeilesHam1 ξ b = a 0 := congrFun h 0
    have h1 : henonHeilesHam2 ξ b = a 1 := congrFun h 1
    ext i; fin_cases i
    · change henonHeilesDualHam1 ξ a = b 0
      rw [henonHeilesDualHam1_apply, ← h0, henonHeilesHam1_apply]; field_simp [hx1]; ring
    · change henonHeilesDualHam2 ξ a = b 1
      rw [henonHeilesDualHam2_apply, ← h0, ← h1, henonHeilesHam1_apply, henonHeilesHam2_apply]
      field_simp [hx1]; ring
  · intro h
    have h0 : henonHeilesDualHam1 ξ a = b 0 := congrFun h 0
    have h1 : henonHeilesDualHam2 ξ a = b 1 := congrFun h 1
    ext i; fin_cases i
    · change henonHeilesHam1 ξ b = a 0
      rw [henonHeilesHam1_apply, ← h0, henonHeilesDualHam1_apply]; field_simp [hx1]; ring
    · change henonHeilesHam2 ξ b = a 1
      rw [henonHeilesHam2_apply, ← h0, ← h1, henonHeilesDualHam1_apply, henonHeilesDualHam2_apply]
      field_simp [hx1]; ring

/-- Whenever separation coordinates $\zeta$ and flat coordinates $\xi$ satisfy
`sepToViete ζ = vieteToFlat ξ` with $\lambda_1 \neq \lambda_2$ and $x_1, x_2 \neq 0$, both
`henonHeilesHam ξ b` and `henonHeilesDualHam ξ a` solve the curve `\label{ziuta}`
(confirming Stäckel conjugacy in flat coordinates). -/
theorem henonHeiles_flat_solves_curve {ζ ξ : Fin 4 → ℝ} (hchart : sepToViete ζ = vieteToFlat ξ)
    (hne : ζ 0 ≠ ζ 1) (hx1 : ξ 0 ≠ 0) (hx2 : ξ 1 ≠ 0) (a b : Fin 2 → ℝ) (k : Fin 2) :
    henonHeilesCurve (lamCoord k ζ) (muCoord k ζ)
        (henonHeilesHam ξ b) b = 0 ∧
      henonHeilesCurve (lamCoord k ζ) (muCoord k ζ)
        a (henonHeilesDualHam ξ a) = 0 := by
  refine ⟨?_, ?_⟩
  · rw [← henonHeilesVieteHam_comp_vieteToFlat hx2 b, ← hchart]
    exact henonHeilesVieteHam_solves_curve hne b k
  · have hh : henonHeilesHam ξ (henonHeilesDualHam ξ a) = a :=
      (henonHeiles_mem_invariantLeaf_iff hx1 a (henonHeilesDualHam ξ a)).mpr rfl
    have hc := henonHeilesVieteHam_solves_curve hne (henonHeilesDualHam ξ a) k
    rwa [hchart, henonHeilesVieteHam_comp_vieteToFlat hx2, hh] at hc

private lemma partialDeriv_henonHeilesHam1 (ξ : Fin 4 → ℝ) (b : Fin 2 → ℝ) (p : Fin 4) :
    partialDeriv p (fun ζ ↦ henonHeilesHam1 ζ b) ξ =
      ![3 * ξ 0 ^ 2 + (1 / 2 : ℝ) * ξ 1 ^ 2 - b 0, ξ 0 * ξ 1, ξ 2, ξ 3] p := by
  simp only [henonHeilesHam1_apply]
  rw [partialDeriv_sub p (by fun_prop) (by fun_prop),
    partialDeriv_add p (by fun_prop) (by fun_prop),
    partialDeriv_add p (by fun_prop) (by fun_prop),
    partialDeriv_add p (by fun_prop) (by fun_prop),
    partialDeriv_const_mul, partialDeriv_const_mul, partialDeriv_const_mul,
    partialDeriv_mul p (by fun_prop) (by fun_prop), partialDeriv_const_mul]
  have hp3 : partialDeriv p (fun ζ : Fin 4 → ℝ ↦ ζ 0 ^ 3) ξ =
      3 * ξ 0 ^ 2 * (if p = 0 then 1 else 0) := by
    have hcb : (fun ζ : Fin 4 → ℝ ↦ ζ 0 ^ 3) = fun ζ ↦ ζ 0 * (ζ 0 * ζ 0) := funext fun _ ↦ by ring
    rw [hcb, partialDeriv_mul p (by fun_prop) (by fun_prop),
      partialDeriv_mul p (by fun_prop) (by fun_prop), partialDeriv_coord p 0 ξ]; ring
  rw [partialDeriv_coord_sq p 2 ξ, partialDeriv_coord_sq p 3 ξ, hp3,
    partialDeriv_coord_sq p 1 ξ, partialDeriv_coord p 0 ξ]
  fin_cases p <;> simp; ring

private lemma partialDeriv_henonHeilesHam2 (ξ : Fin 4 → ℝ) (b : Fin 2 → ℝ) (p : Fin 4) :
    partialDeriv p (fun ζ ↦ henonHeilesHam2 ζ b) ξ =
      ![-(1 / 2 : ℝ) * ξ 3 ^ 2 + (1 / 2 : ℝ) * ξ 0 * ξ 1 ^ 2,
        (1 / 2 : ℝ) * ξ 2 * ξ 3 + (1 / 2 : ℝ) * ξ 0 ^ 2 * ξ 1 +
          (1 / 4 : ℝ) * ξ 1 ^ 3 - (1 / 2 : ℝ) * b 0 * ξ 1,
        (1 / 2 : ℝ) * ξ 1 * ξ 3,
        (1 / 2 : ℝ) * ξ 1 * ξ 2 - ξ 0 * ξ 3] p := by
  simp only [henonHeilesHam2_apply]
  rw [partialDeriv_sub p (by fun_prop) (by fun_prop), partialDeriv_const, sub_zero,
    partialDeriv_sub p (by fun_prop) (by fun_prop),
    partialDeriv_add p (by fun_prop) (by fun_prop),
    partialDeriv_add p (by fun_prop) (by fun_prop),
    partialDeriv_sub p (by fun_prop) (by fun_prop),
    partialDeriv_mul p (by fun_prop) (by fun_prop),
    partialDeriv_mul p (by fun_prop) (by fun_prop), partialDeriv_const_mul,
    partialDeriv_mul p (by fun_prop) (by fun_prop), partialDeriv_const_mul,
    partialDeriv_mul p (by fun_prop) (by fun_prop), partialDeriv_const_mul,
    partialDeriv_const_mul, partialDeriv_const_mul,
    partialDeriv_coord_sq p 0 ξ, partialDeriv_coord_sq p 1 ξ, partialDeriv_coord_sq p 3 ξ,
    partialDeriv_coord_pow4 p 1 ξ,
    partialDeriv_coord p 0 ξ, partialDeriv_coord p 1 ξ,
    partialDeriv_coord p 2 ξ, partialDeriv_coord p 3 ξ]
  fin_cases p <;> simp [-sub_left_inj, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] <;> ring

private lemma partialDeriv_henonHeilesDualHam1 {ξ : Fin 4 → ℝ} (hx1 : ξ 0 ≠ 0)
    (a : Fin 2 → ℝ) (p : Fin 4) :
    partialDeriv p (fun ζ ↦ henonHeilesDualHam1 ζ a) ξ =
      ![-((1 / 2 : ℝ) * ξ 2 ^ 2 + (1 / 2 : ℝ) * ξ 3 ^ 2 - a 0) / ξ 0 ^ 2 + 2 * ξ 0,
        ξ 1, ξ 2 / ξ 0, ξ 3 / ξ 0] p := by
  have hc0 : DifferentiableAt ℝ (fun ζ : Fin 4 → ℝ ↦ ζ 0) ξ := by fun_prop
  have h1 := differentiableAt_div_fn (fun ζ ↦ (1 / 2 : ℝ) * ζ 2 ^ 2) _ (by fun_prop) hc0 hx1
  have h2 := differentiableAt_div_fn (fun ζ ↦ (1 / 2 : ℝ) * ζ 3 ^ 2) _ (by fun_prop) hc0 hx1
  have h5 := differentiableAt_div_fn (fun _ : Fin 4 → ℝ ↦ a 0) _ (by fun_prop) hc0 hx1
  simp only [henonHeilesDualHam1_apply]
  have hs1 := partialDeriv_sub p
    (f := fun ζ : Fin 4 → ℝ ↦ (1 / 2 : ℝ) * ζ 2 ^ 2 / ζ 0 +
      (1 / 2 : ℝ) * ζ 3 ^ 2 / ζ 0 + ζ 0 ^ 2 + (1 / 2 : ℝ) * ζ 1 ^ 2)
    (g := fun ζ : Fin 4 → ℝ ↦ a 0 / ζ 0)
    (DifferentiableAt.add (DifferentiableAt.add (DifferentiableAt.add h1 h2) (by fun_prop))
      (by fun_prop)) h5
  have hs2 := partialDeriv_add p
    (f := fun ζ : Fin 4 → ℝ ↦ (1 / 2 : ℝ) * ζ 2 ^ 2 / ζ 0 +
      (1 / 2 : ℝ) * ζ 3 ^ 2 / ζ 0 + ζ 0 ^ 2)
    (g := fun ζ : Fin 4 → ℝ ↦ (1 / 2 : ℝ) * ζ 1 ^ 2)
    (DifferentiableAt.add (DifferentiableAt.add h1 h2) (by fun_prop)) (by fun_prop)
  have hs3 := partialDeriv_add p
    (f := fun ζ : Fin 4 → ℝ ↦ (1 / 2 : ℝ) * ζ 2 ^ 2 / ζ 0 + (1 / 2 : ℝ) * ζ 3 ^ 2 / ζ 0)
    (g := fun ζ : Fin 4 → ℝ ↦ ζ 0 ^ 2) (DifferentiableAt.add h1 h2) (by fun_prop)
  have hs4 := partialDeriv_add p
    (f := fun ζ : Fin 4 → ℝ ↦ (1 / 2 : ℝ) * ζ 2 ^ 2 / ζ 0)
    (g := fun ζ : Fin 4 → ℝ ↦ (1 / 2 : ℝ) * ζ 3 ^ 2 / ζ 0) h1 h2
  rw [hs1, hs2, hs3, hs4,
    partialDeriv_div p (by fun_prop) hc0 hx1, partialDeriv_div p (by fun_prop) hc0 hx1,
    partialDeriv_div p (by fun_prop) hc0 hx1, partialDeriv_const,
    partialDeriv_const_mul, partialDeriv_const_mul, partialDeriv_const_mul,
    partialDeriv_coord_sq p 0 ξ, partialDeriv_coord_sq p 1 ξ,
    partialDeriv_coord_sq p 2 ξ, partialDeriv_coord_sq p 3 ξ, partialDeriv_coord p 0 ξ]
  fin_cases p <;> simp <;> field_simp [hx1]; ring

private lemma partialDeriv_henonHeilesDualHam2 {ξ : Fin 4 → ℝ} (hx1 : ξ 0 ≠ 0)
    (a : Fin 2 → ℝ) (p : Fin 4) :
    partialDeriv p (fun ζ ↦ henonHeilesDualHam2 ζ a) ξ =
      ![ξ 1 ^ 2 / (8 * ξ 0 ^ 2) * ξ 2 ^ 2 +
          (-(1 / 2 : ℝ) + ξ 1 ^ 2 / (8 * ξ 0 ^ 2)) * ξ 3 ^ 2 -
          (1 / 4 : ℝ) * a 0 * (ξ 1 ^ 2 / ξ 0 ^ 2),
        -(ξ 1 / (4 * ξ 0)) * ξ 2 ^ 2 - (ξ 1 / (4 * ξ 0)) * ξ 3 ^ 2 +
          (1 / 2 : ℝ) * ξ 2 * ξ 3 - (1 / 4 : ℝ) * ξ 1 ^ 3 +
          (1 / 2 : ℝ) * a 0 * (ξ 1 / ξ 0),
        -(ξ 1 ^ 2 / (4 * ξ 0)) * ξ 2 + (1 / 2 : ℝ) * ξ 1 * ξ 3,
        2 * (-(1 / 2 : ℝ) * ξ 0 - ξ 1 ^ 2 / (8 * ξ 0)) * ξ 3 +
          (1 / 2 : ℝ) * ξ 1 * ξ 2] p := by
  have h8x : 8 * ξ 0 ≠ 0 := mul_ne_zero (by norm_num) hx1
  have hc0 : DifferentiableAt ℝ (fun ζ : Fin 4 → ℝ ↦ ζ 0) ξ := by fun_prop
  have hq := differentiableAt_div_fn (fun ζ : Fin 4 → ℝ ↦ ζ 1 ^ 2)
    (fun ζ : Fin 4 → ℝ ↦ 8 * ζ 0) (by fun_prop) (by fun_prop) h8x
  have hq0 := differentiableAt_div_fn (fun ζ : Fin 4 → ℝ ↦ ζ 1 ^ 2) _ (by fun_prop) hc0 hx1
  have hq_neg : DifferentiableAt ℝ (fun ζ : Fin 4 → ℝ ↦ -(ζ 1 ^ 2 / (8 * ζ 0))) ξ := by fun_prop
  have hsub : DifferentiableAt ℝ
      (fun ζ : Fin 4 → ℝ ↦ -(1 / 2 : ℝ) * ζ 0 - ζ 1 ^ 2 / (8 * ζ 0)) ξ := by fun_prop
  have h1 : DifferentiableAt ℝ (fun ζ : Fin 4 → ℝ ↦ -(ζ 1 ^ 2 / (8 * ζ 0)) * ζ 2 ^ 2) ξ := by
    fun_prop
  have h2 : DifferentiableAt ℝ
      (fun ζ : Fin 4 → ℝ ↦ (-(1 / 2 : ℝ) * ζ 0 - ζ 1 ^ 2 / (8 * ζ 0)) * ζ 3 ^ 2) ξ := by
    fun_prop
  have h5 : DifferentiableAt ℝ (fun ζ : Fin 4 → ℝ ↦ (1 / 4 : ℝ) * a 0 * (ζ 1 ^ 2 / ζ 0)) ξ := by
    fun_prop
  simp only [henonHeilesDualHam2_apply]
  have hs1 := partialDeriv_sub p
    (f := fun ζ : Fin 4 → ℝ ↦ -(ζ 1 ^ 2 / (8 * ζ 0)) * ζ 2 ^ 2 +
      (-(1 / 2 : ℝ) * ζ 0 - ζ 1 ^ 2 / (8 * ζ 0)) * ζ 3 ^ 2 +
      (1 / 2 : ℝ) * ζ 1 * ζ 2 * ζ 3 - (1 / 16 : ℝ) * ζ 1 ^ 4 +
      (1 / 4 : ℝ) * a 0 * (ζ 1 ^ 2 / ζ 0))
    (g := fun _ : Fin 4 → ℝ ↦ a 1)
    (DifferentiableAt.add (DifferentiableAt.sub
      (DifferentiableAt.add (DifferentiableAt.add h1 h2) (by fun_prop)) (by fun_prop)) h5)
    (by fun_prop)
  have hs2 := partialDeriv_add p
    (f := fun ζ : Fin 4 → ℝ ↦ -(ζ 1 ^ 2 / (8 * ζ 0)) * ζ 2 ^ 2 +
      (-(1 / 2 : ℝ) * ζ 0 - ζ 1 ^ 2 / (8 * ζ 0)) * ζ 3 ^ 2 +
      (1 / 2 : ℝ) * ζ 1 * ζ 2 * ζ 3 - (1 / 16 : ℝ) * ζ 1 ^ 4)
    (g := fun ζ : Fin 4 → ℝ ↦ (1 / 4 : ℝ) * a 0 * (ζ 1 ^ 2 / ζ 0))
    (DifferentiableAt.sub
      (DifferentiableAt.add (DifferentiableAt.add h1 h2) (by fun_prop)) (by fun_prop)) h5
  have hs3 := partialDeriv_sub p
    (f := fun ζ : Fin 4 → ℝ ↦ -(ζ 1 ^ 2 / (8 * ζ 0)) * ζ 2 ^ 2 +
      (-(1 / 2 : ℝ) * ζ 0 - ζ 1 ^ 2 / (8 * ζ 0)) * ζ 3 ^ 2 + (1 / 2 : ℝ) * ζ 1 * ζ 2 * ζ 3)
    (g := fun ζ : Fin 4 → ℝ ↦ (1 / 16 : ℝ) * ζ 1 ^ 4)
    (DifferentiableAt.add (DifferentiableAt.add h1 h2) (by fun_prop)) (by fun_prop)
  have hs4 := partialDeriv_add p
    (f := fun ζ : Fin 4 → ℝ ↦ -(ζ 1 ^ 2 / (8 * ζ 0)) * ζ 2 ^ 2 +
      (-(1 / 2 : ℝ) * ζ 0 - ζ 1 ^ 2 / (8 * ζ 0)) * ζ 3 ^ 2)
    (g := fun ζ : Fin 4 → ℝ ↦ (1 / 2 : ℝ) * ζ 1 * ζ 2 * ζ 3)
    (DifferentiableAt.add h1 h2) (by fun_prop)
  have hs5 := partialDeriv_add p
    (f := fun ζ : Fin 4 → ℝ ↦ -(ζ 1 ^ 2 / (8 * ζ 0)) * ζ 2 ^ 2)
    (g := fun ζ : Fin 4 → ℝ ↦ (-(1 / 2 : ℝ) * ζ 0 - ζ 1 ^ 2 / (8 * ζ 0)) * ζ 3 ^ 2) h1 h2
  rw [hs1, partialDeriv_const, sub_zero, hs2, hs3, hs4, hs5,
    partialDeriv_mul p hq_neg (by fun_prop), partialDeriv_neg,
    partialDeriv_div p (by fun_prop) (by fun_prop) h8x,
    partialDeriv_mul p hsub (by fun_prop), partialDeriv_sub p (by fun_prop) hq,
    partialDeriv_div p (by fun_prop) (by fun_prop) h8x,
    partialDeriv_mul p (by fun_prop) (by fun_prop),
    partialDeriv_mul p (by fun_prop) (by fun_prop),
    partialDeriv_mul p (by fun_prop) (by fun_prop),
    partialDeriv_mul p (by fun_prop) (by fun_prop),
    partialDeriv_const_mul, partialDeriv_const_mul, partialDeriv_const_mul,
    partialDeriv_div p (by fun_prop) hc0 hx1,
    partialDeriv_coord_sq p 1 ξ, partialDeriv_coord_sq p 2 ξ, partialDeriv_coord_sq p 3 ξ,
    partialDeriv_coord_pow4 p 1 ξ,
    partialDeriv_coord p 0 ξ, partialDeriv_coord p 1 ξ,
    partialDeriv_coord p 2 ξ, partialDeriv_coord p 3 ξ]
  fin_cases p <;> simp <;> field_simp [hx1] <;> ring

/-- Differential relation $dh = A_{\mathrm{HH}}(x) \, d\bar{h}$ on $M_{a,b}$ (where
$h(x, y, b) = a$ and $x_1 \neq 0$) for the Hénon–Heiles Stäckel conjugate pair. -/
theorem henonHeiles_grad_transform {ξ : Fin 4 → ℝ} (hx1 : ξ 0 ≠ 0) {a b : Fin 2 → ℝ}
    (hleaf : henonHeilesHam ξ b = a) (i : Fin 2) (p : Fin 4) :
    partialDeriv p (fun ζ ↦ henonHeilesHam ζ b i) ξ =
      ∑ j : Fin 2, henonHeilesStackelMatrix ξ i j *
        partialDeriv p (fun ζ ↦ henonHeilesDualHam ζ a j) ξ := by
  have ha0 : a 0 = henonHeilesHam1 ξ b := (congrFun hleaf 0).symm
  rw [Fin.sum_univ_two]
  fin_cases i
  · simp only [Fin.zero_eta, henonHeilesHam_zero, henonHeilesDualHam_zero, henonHeilesDualHam_one,
      henonHeilesStackelMatrix_apply, Matrix.cons_val_zero, partialDeriv_henonHeilesHam1,
      partialDeriv_henonHeilesDualHam1 hx1, partialDeriv_henonHeilesDualHam2 hx1, ha0]
    rw [henonHeilesHam1_apply]
    fin_cases p <;> simp <;> field_simp [hx1]; ring
  · simp only [Fin.mk_one, henonHeilesHam_one, henonHeilesDualHam_zero, henonHeilesDualHam_one,
      henonHeilesStackelMatrix_apply, Matrix.cons_val_one,
      partialDeriv_henonHeilesHam2, partialDeriv_henonHeilesDualHam1 hx1,
      partialDeriv_henonHeilesDualHam2 hx1, ha0]
    rw [henonHeilesHam1_apply]
    fin_cases p <;> simp <;> field_simp [hx1] <;> ring

/-- Canonical Hamiltonian vector-field relation $X = A_{\mathrm{HH}}(x) \, \bar{X}$ on $M_{a,b}$:
for $h(x, y, b) = a$ and $x_1 \neq 0$,
$X_i(\xi) = \sum_{j=1}^2 A_{\mathrm{HH}}(x)_{ij}\, \bar{X}_j(\xi)$. -/
theorem henonHeiles_hamiltonianVec_transform {ξ : Fin 4 → ℝ} (hx1 : ξ 0 ≠ 0) {a b : Fin 2 → ℝ}
    (hleaf : henonHeilesHam ξ b = a) (i : Fin 2) :
    canonicalHamiltonianVec 2 (fun ζ ↦ henonHeilesHam ζ b i) ξ =
      ∑ j : Fin 2, henonHeilesStackelMatrix ξ i j •
        canonicalHamiltonianVec 2 (fun ζ ↦ henonHeilesDualHam ζ a j) ξ := by
  ext q
  rw [Finset.sum_apply, canonicalHamiltonianVec_apply, noncanonicalHamiltonianVec_apply,
    Matrix.mulVec, dotProduct]
  have hgrad : ∀ p : Fin 4,
      grad (fun ζ ↦ henonHeilesHam ζ b i) ξ p =
        ∑ j : Fin 2, henonHeilesStackelMatrix ξ i j *
          grad (fun ζ ↦ henonHeilesDualHam ζ a j) ξ p := fun p ↦
    henonHeiles_grad_transform hx1 hleaf i p
  simp_rw [hgrad, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Pi.smul_apply, smul_eq_mul, canonicalHamiltonianVec_apply, noncanonicalHamiltonianVec_apply,
    Matrix.mulVec, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Inverse Hamiltonian vector-field relation $\bar{X} = A_{\mathrm{HH}}^{-1}(x) \, X$ on
$M_{a,b}$ whenever $x_1 \neq 0$. -/
theorem henonHeiles_hamiltonianVec_inv_transform {ξ : Fin 4 → ℝ} (hx1 : ξ 0 ≠ 0) {a b : Fin 2 → ℝ}
    (hleaf : henonHeilesHam ξ b = a) (i : Fin 2) :
    canonicalHamiltonianVec 2 (fun ζ ↦ henonHeilesDualHam ζ a i) ξ =
      ∑ j : Fin 2, henonHeilesStackelMatrixInv ξ i j •
        canonicalHamiltonianVec 2 (fun ζ ↦ henonHeilesHam ζ b j) ξ := by
  simp_rw [henonHeiles_hamiltonianVec_transform hx1 hleaf]
  exact (hh_sum_smul_inv_eq (henonHeilesStackelMatrix_mul_inv hx1).2
    (fun k ↦ canonicalHamiltonianVec 2 (fun ζ ↦ henonHeilesDualHam ζ a k) ξ) i).symm

/-- Explicit multi-time reciprocal transformation: for $A = A_{\mathrm{HH}}(x)$,
`IsReciprocalTimeChange henonHeilesStackelMatrix ξ tBar t` unfolds to
$d\bar{t}_1 = x_1 \, dt_1 + \frac{1}{4} x_2^2 \, dt_2$ and $d\bar{t}_2 = dt_2$. -/
theorem henonHeiles_reciprocal_timeChange (ξ : (Fin 2 → ℝ) → Fin 4 → ℝ)
    (tBar : (Fin 2 → ℝ) → Fin 2 → ℝ) (t : Fin 2 → ℝ) :
    IsReciprocalTimeChange henonHeilesStackelMatrix ξ tBar t ↔
      partialDeriv 0 (fun s ↦ tBar s 0) t = ξ t 0 ∧
      partialDeriv 1 (fun s ↦ tBar s 0) t = (1 / 4 : ℝ) * (ξ t 1) ^ 2 ∧
      partialDeriv 0 (fun s ↦ tBar s 1) t = 0 ∧
      partialDeriv 1 (fun s ↦ tBar s 1) t = 1 := by
  rw [isReciprocalTimeChange_iff]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [henonHeilesStackelMatrix_apply] using h 0 0
    · simpa [henonHeilesStackelMatrix_apply] using h 1 0
    · simpa [henonHeilesStackelMatrix_apply] using h 0 1
    · simpa [henonHeilesStackelMatrix_apply] using h 1 1
  · rintro ⟨h00, h10, h01, h11⟩ i j
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, henonHeilesStackelMatrix_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, h00, h10, h01, h11]

private lemma hh_partialDeriv_affine2 (c a0 a1 : ℝ) (i : Fin 2) (t : Fin 2 → ℝ) :
    partialDeriv i (fun s : Fin 2 → ℝ ↦ c + s 0 * a0 + s 1 * a1) t =
      if i = 0 then a0 else a1 := by
  have h0 : DifferentiableAt ℝ (fun s : Fin 2 → ℝ ↦ s 0) t := differentiableAt_apply 0 t
  have h1 : DifferentiableAt ℝ (fun s : Fin 2 → ℝ ↦ s 1) t := differentiableAt_apply 1 t
  rw [show (fun s : Fin 2 → ℝ ↦ c + s 0 * a0 + s 1 * a1) =
    fun s ↦ (c + a0 * s 0) + a1 * s 1 from funext fun s ↦ by ring]
  rw [partialDeriv_add (f := fun s : Fin 2 → ℝ ↦ c + a0 * s 0)
    (g := fun s : Fin 2 → ℝ ↦ a1 * s 1) i
    ((differentiableAt_const c).add (h0.const_mul a0)) (h1.const_mul a1),
    partialDeriv_add (f := fun _ : Fin 2 → ℝ ↦ c) (g := fun s : Fin 2 → ℝ ↦ a0 * s 0) i
    (differentiableAt_const c) (h0.const_mul a0),
    partialDeriv_const, partialDeriv_const_mul, partialDeriv_const_mul,
    partialDeriv_coord i 0 t, partialDeriv_coord i 1 t]
  fin_cases i <;> simp

/-- Unconditional non-degenerate 2-DOF (`n = 2`) joint-hypothesis witness for Example 2 at
separation point $\zeta_0 = (1, -4, 5, 0)$ and flat point $\xi_0 = (-3, 4, 1, 2)$, simultaneously
inhabiting `sepToViete_canonical`, `vieteToFlat_canonical`, `henonHeiles_flat_solves_curve`,
`henonHeiles_grad_transform`, `henonHeiles_hamiltonianVec_transform`,
`henonHeiles_hamiltonianVec_inv_transform`, `henonHeiles_reciprocal_timeChange`,
`IsReciprocalTimeChange`, and `reciprocal_transform_solutions` with non-trivial Stäckel matrix
$A_{\mathrm{HH}}(\xi_0) = \begin{pmatrix} -3 & 0 \\ 4 & 1 \end{pmatrix}$. -/
theorem witness_henonHeiles_example2 :
    let ζ₀ : Fin 4 → ℝ := pairCoord ![1, -4] ![5, 0]
    let ξ₀ : Fin 4 → ℝ := ![-3, 4, 1, 2]
    let b₀ : Fin 2 → ℝ := ![0, 0]
    let a₀ := henonHeilesHam ξ₀ b₀
    let A := stackelMatrix henonHeilesHam ξ₀ b₀
    let X : Fin 2 → (Fin 4 → ℝ) → Fin 4 → ℝ :=
      fun i ξ' ↦ canonicalHamiltonianVec 2 (fun ζ ↦ henonHeilesHam ζ b₀ i) ξ'
    let XBar : Fin 2 → (Fin 4 → ℝ) → Fin 4 → ℝ :=
      fun j ξ' ↦ canonicalHamiltonianVec 2 (fun ζ ↦ henonHeilesDualHam ζ a₀ j) ξ'
    let ξTraj : (Fin 2 → ℝ) → Fin 4 → ℝ :=
      fun s p ↦ ξ₀ p + s 0 * X 0 ξ₀ p + s 1 * X 1 ξ₀ p
    let tBar : (Fin 2 → ℝ) → Fin 2 → ℝ :=
      fun s j ↦ ∑ i : Fin 2, henonHeilesStackelMatrix ξ₀ i j * s i
    let ξBar : (Fin 2 → ℝ) → Fin 4 → ℝ :=
      fun sBar p ↦ ξ₀ p + sBar 0 * XBar 0 ξ₀ p + sBar 1 * XBar 1 ξ₀ p
    let t₀ : Fin 2 → ℝ := ![0, 0]
    sepToViete ζ₀ = vieteToFlat ξ₀ ∧
    (coordJacobianMatrix sepToViete ζ₀ * canonicalPoissonMatrix (n := 2) ζ₀ *
      (coordJacobianMatrix sepToViete ζ₀).transpose =
        canonicalPoissonMatrix (n := 2) (sepToViete ζ₀)) ∧
    (coordJacobianMatrix vieteToFlat ξ₀ * canonicalPoissonMatrix (n := 2) ξ₀ *
      (coordJacobianMatrix vieteToFlat ξ₀).transpose =
        canonicalPoissonMatrix (n := 2) (vieteToFlat ξ₀)) ∧
    (∀ k : Fin 2,
      henonHeilesCurve (lamCoord k ζ₀) (muCoord k ζ₀) (henonHeilesHam ξ₀ b₀) b₀ = 0 ∧
      henonHeilesCurve (lamCoord k ζ₀) (muCoord k ζ₀) a₀ (henonHeilesDualHam ξ₀ a₀) = 0) ∧
    (A = ![![-3, 0], ![4, 1]] ∧ A ≠ 0 ∧ A ≠ 1 ∧ IsUnit A.det) ∧
    (∀ i : Fin 2, X i ξ₀ = ∑ j : Fin 2, henonHeilesStackelMatrix ξ₀ i j • XBar j ξ₀) ∧
    (∀ i : Fin 2, XBar i ξ₀ = ∑ j : Fin 2, henonHeilesStackelMatrixInv ξ₀ i j • X j ξ₀) ∧
    IsReciprocalTimeChange henonHeilesStackelMatrix ξTraj tBar t₀ ∧
    (∀ j : Fin 2, ∀ p : Fin 4,
      partialDeriv j (fun sBar ↦ ξBar sBar p) (tBar t₀) = XBar j (ξBar (tBar t₀)) p) := by
  intro ζ₀ ξ₀ b₀ a₀ A X XBar ξTraj tBar ξBar t₀
  have hchart : sepToViete ζ₀ = vieteToFlat ξ₀ := by
    ext i; fin_cases i <;>
      simp [ζ₀, ξ₀, pairCoord_apply, fin4_symm_zero, fin4_symm_one,
        fin4_symm_two, fin4_symm_three] <;> norm_num
  have hne : ζ₀ 0 ≠ ζ₀ 1 := by
    simp [ζ₀, pairCoord_apply, fin4_symm_zero, fin4_symm_one]; norm_num
  have hx1 : ξ₀ 0 ≠ 0 := by norm_num [ξ₀]
  have hx2 : ξ₀ 1 ≠ 0 := by norm_num [ξ₀]
  have hA_val : A = ![![-3, 0], ![4, 1]] := by
    rw [show A = henonHeilesStackelMatrix ξ₀ from stackelMatrix_henonHeilesHam ξ₀ b₀]
    ext i j; fin_cases i <;> fin_cases j <;> simp [ξ₀]; norm_num
  have hA_ne0 : A ≠ 0 := fun h0 ↦ by
    have := congrFun (congrFun h0 0) 0; rw [hA_val] at this; norm_num at this
  have hA_ne1 : A ≠ 1 := fun h1 ↦ by
    have := congrFun (congrFun h1 0) 0; rw [hA_val] at this; norm_num at this
  have hdetA : IsUnit A.det := by
    rw [Matrix.det_fin_two, hA_val]; norm_num
  have hdetHH : IsUnit (henonHeilesStackelMatrix (ξTraj t₀)).det := by
    have hξ₀ : ξTraj t₀ = ξ₀ := by
      ext p; simp only [ξTraj, t₀, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, add_zero]
    rw [hξ₀, ← stackelMatrix_henonHeilesHam ξ₀ b₀]
    exact hdetA
  have hξ₀ : ξTraj t₀ = ξ₀ := by
    ext p; simp only [ξTraj, t₀, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, add_zero]
  have hsol : ∀ i : Fin 2, ∀ p : Fin 4,
      partialDeriv i (fun s ↦ ξTraj s p) t₀ = X i (ξTraj t₀) p := by
    intro i p; rw [hξ₀, hh_partialDeriv_affine2]; fin_cases i <;> rfl
  have hrec : IsReciprocalTimeChange henonHeilesStackelMatrix ξTraj tBar t₀ := by
    rw [henonHeiles_reciprocal_timeChange]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [tBar, Fin.sum_univ_two]
    · rw [hξ₀, show (fun s : Fin 2 → ℝ ↦
        henonHeilesStackelMatrix ξ₀ 0 0 * s 0 + henonHeilesStackelMatrix ξ₀ 1 0 * s 1) =
        fun s ↦ 0 + s 0 * henonHeilesStackelMatrix ξ₀ 0 0 +
          s 1 * henonHeilesStackelMatrix ξ₀ 1 0 from funext fun s ↦ by ring,
        hh_partialDeriv_affine2]
      rfl
    · rw [hξ₀, show (fun s : Fin 2 → ℝ ↦
        henonHeilesStackelMatrix ξ₀ 0 0 * s 0 + henonHeilesStackelMatrix ξ₀ 1 0 * s 1) =
        fun s ↦ 0 + s 0 * henonHeilesStackelMatrix ξ₀ 0 0 +
          s 1 * henonHeilesStackelMatrix ξ₀ 1 0 from funext fun s ↦ by ring,
        hh_partialDeriv_affine2]
      simp [henonHeilesStackelMatrix_apply]
    · rw [show (fun s : Fin 2 → ℝ ↦
        henonHeilesStackelMatrix ξ₀ 0 1 * s 0 + henonHeilesStackelMatrix ξ₀ 1 1 * s 1) =
        fun s ↦ 0 + s 0 * henonHeilesStackelMatrix ξ₀ 0 1 +
          s 1 * henonHeilesStackelMatrix ξ₀ 1 1 from funext fun s ↦ by ring,
        hh_partialDeriv_affine2]
      simp [henonHeilesStackelMatrix_apply]
    · rw [show (fun s : Fin 2 → ℝ ↦
        henonHeilesStackelMatrix ξ₀ 0 1 * s 0 + henonHeilesStackelMatrix ξ₀ 1 1 * s 1) =
        fun s ↦ 0 + s 0 * henonHeilesStackelMatrix ξ₀ 0 1 +
          s 1 * henonHeilesStackelMatrix ξ₀ 1 1 from funext fun s ↦ by ring,
        hh_partialDeriv_affine2]
      simp [henonHeilesStackelMatrix_apply]
  have hlink0 : ∀ i : Fin 2, X i ξ₀ = ∑ j : Fin 2, henonHeilesStackelMatrix ξ₀ i j • XBar j ξ₀ :=
    fun i ↦ henonHeiles_hamiltonianVec_transform hx1 rfl i
  have hlink : ∀ i : Fin 2,
      X i (ξTraj t₀) =
        ∑ j : Fin 2, henonHeilesStackelMatrix (ξTraj t₀) i j • XBar j (ξTraj t₀) := by
    rw [hξ₀]; exact hlink0
  have hconj : (fun s ↦ ξBar (tBar s)) =ᶠ[𝓝 t₀] ξTraj := by
    refine Filter.Eventually.of_forall fun s ↦ ?_; ext p
    have hX0 := congrFun (hlink0 0) p
    have hX1 := congrFun (hlink0 1) p
    simp only [Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hX0 hX1
    simp only [ξBar, tBar, ξTraj, Fin.sum_univ_two, hX0, hX1]; ring
  have htBar : DifferentiableAt ℝ tBar t₀ := by
    rw [differentiableAt_pi]; intro j
    exact DifferentiableAt.fun_sum fun i _ ↦ (differentiableAt_apply i t₀).const_mul _
  have hξBar : DifferentiableAt ℝ ξBar (tBar t₀) := by
    rw [differentiableAt_pi]; intro p
    exact ((differentiableAt_const _).add
      ((differentiableAt_apply 0 _).mul_const _)).add ((differentiableAt_apply 1 _).mul_const _)
  refine ⟨hchart, sepToViete_canonical hne, vieteToFlat_canonical hx2,
    henonHeiles_flat_solves_curve hchart hne hx1 hx2 a₀ b₀,
    ⟨hA_val, hA_ne0, hA_ne1, hdetA⟩, hlink0,
    fun i ↦ henonHeiles_hamiltonianVec_inv_transform hx1 rfl i, hrec, ?_⟩
  exact fun j p ↦ reciprocal_transform_solutions hsol hrec hlink hconj htBar hξBar hdetHH j p

end HenonHeilesHamiltonians

end Papers.arxiv_2401_04673

end

