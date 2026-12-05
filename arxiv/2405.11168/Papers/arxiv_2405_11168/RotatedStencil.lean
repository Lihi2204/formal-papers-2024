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

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Topology.NhdsWithin
public import Papers.arxiv_2405_11168.Defs

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Constructions

/-!
# Rotated-Scheme Fourier Stencil, Zero Locus, and $L_{100}$ Asymptotics

Formalization of the rotated-scheme Fourier difference operator $\underline{D}(\underline{q})$
from Appendix B (`sec:appendixB`, `eq:Dq_rotated`–`eq:Dq_limit`) of Finel (`arXiv:2405.11168`):

1. **Matrix and filter utilities**: finite-index disjunctions (`fin3_eq`, `fin6_eq`), $3 \times 3$
   matrix-inverse algebra (`matrix_inv_zero_fin_three`, `smul_inv_fin_three`), entrywise matrix
   convergence (`tendsto_matrix_iff`), and continuity of $3 \times 3$ matrix inversion
   (`tendsto_matrix_inv_fin_three`).
2. **Rotated-scheme Fourier stencil (`eq:Dq_rotated`, Footnote 5)**: `rotSymbol`, real direction
   vector `rotRealDir`, phase factorization `rotSymbol_eq_phase_mul_rotRealDir`, Hermitian product
   invariance `rotSymbol_mul_star` and `rotSymbol_shifted_mul_star`, exact zero locus on
   $[0, 2\pi)^3$ (`rotSymbol_eq_zero_iff_of_mem_Ico`), and even-grid vanishing on `qVec N h`
   (`rotSymbol_qVec_eq_zero_of_even_half`).
3. **Leading asymptotics near $L_{100}$ (`eq:Dq_limit`)**: ray parameterization `l100Ray`, exact
   trigonometric identities `rotRealDir_l100Ray_*`, and exact `Filter.Tendsto` limits as
   $\varepsilon \to 0$ for `D_1 / ε^2`, `D_2 / ε`, and `D_3 / ε`.

## Source correspondence

* `main.tex` (`arXiv:2405.11168`), Section `\ref{sec:appendixB}`:
  Footnote 5, Eq. `\eqref{eq:Dq_rotated}`, Willot's even-grid vanishing property, and
  Eq. `\eqref{eq:Dq_limit}`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2405_11168

open Matrix
open scoped BigOperators ComplexConjugate Matrix.Norms.Frobenius

/-! ### Matrix and Filter Helpers -/

section Helpers

/-- Exhaustive case split for `Fin 3`. -/
theorem fin3_eq (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 :=
  match i with
  | ⟨0, _⟩ => Or.inl rfl
  | ⟨1, _⟩ => Or.inr (Or.inl rfl)
  | ⟨2, _⟩ => Or.inr (Or.inr rfl)

/-- Exhaustive case split for `Fin 6`. -/
theorem fin6_eq (k : Fin 6) : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 :=
  match k with
  | ⟨0, _⟩ => Or.inl rfl
  | ⟨1, _⟩ => Or.inr (Or.inl rfl)
  | ⟨2, _⟩ => Or.inr (Or.inr (Or.inl rfl))
  | ⟨3, _⟩ => Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  | ⟨4, _⟩ => Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  | ⟨5, _⟩ => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))

/-- The matrix inverse of the $3 \times 3$ zero matrix is zero. -/
theorem matrix_inv_zero_fin_three : (0 : Matrix (Fin 3) (Fin 3) ℝ)⁻¹ = 0 := by
  rw [Matrix.inv_def, Matrix.det_zero, Ring.inverse_zero, zero_smul]

/-- Scalar multiplication commutes with inversion on $3 \times 3$ real matrices for nonzero
scalars (including singular matrices via the zero convention). -/
theorem smul_inv_fin_three {c : ℝ} (hc : c ≠ 0) (A : Matrix (Fin 3) (Fin 3) ℝ) :
    (c • A)⁻¹ = c⁻¹ • A⁻¹ := by
  by_cases hA : A.det = 0
  · have h1 : (c • A).det = 0 := by rw [Matrix.det_smul, Fintype.card_fin, hA, mul_zero]
    rw [Matrix.inv_def, Matrix.inv_def, hA, h1, Ring.inverse_zero, zero_smul, zero_smul, smul_zero]
  · refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hA)]

/-- Entrywise characterization of `Filter.Tendsto` for $3 \times 3$ real matrices. -/
theorem tendsto_matrix_iff {L : Filter ℝ} {f : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {M : Matrix (Fin 3) (Fin 3) ℝ} :
    Filter.Tendsto f L (nhds M) ↔
      ∀ i j : Fin 3, Filter.Tendsto (fun x ↦ f x i j) L (nhds (M i j)) := by
  refine ⟨fun h i j ↦ tendsto_iff_norm_sub_tendsto_zero.mpr ?_, fun h ↦ ?_⟩
  · refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun x ↦ ?_)
      (tendsto_iff_norm_sub_tendsto_zero.mp h)
    simpa [Matrix.sub_apply] using Matrix.norm_apply_le_frobenius_norm (f x - M) i j
  · refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
    have hn : ∀ i j : Fin 3, Filter.Tendsto (fun x ↦ ‖f x i j - M i j‖) L (nhds 0) :=
      fun i j ↦ tendsto_iff_norm_sub_tendsto_zero.mp (h i j)
    have hsum : Filter.Tendsto
        (fun x ↦ (∑ i : Fin 3, ∑ j : Fin 3, ‖f x i j - M i j‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) L
        (nhds ((∑ _ : Fin 3, ∑ _ : Fin 3, (0 : ℝ) ^ (2 : ℝ)) ^ (1 / 2 : ℝ))) :=
      (tendsto_finsetSum _ fun i _ ↦ tendsto_finsetSum _ fun j _ ↦
        (hn i j).rpow_const (Or.inr (by norm_num))).rpow_const (Or.inr (by norm_num))
    simp only [Real.zero_rpow (by norm_num : (2 : ℝ) ≠ 0), Finset.sum_const_zero,
      Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0)] at hsum
    exact hsum.congr fun x ↦ (Matrix.frobenius_norm_def (f x - M)).symm

/-- Continuity of matrix inversion at invertible $3 \times 3$ real matrices along a filter. -/
theorem tendsto_matrix_inv_fin_three {L : Filter ℝ} {f : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {M : Matrix (Fin 3) (Fin 3) ℝ} (hf : Filter.Tendsto f L (nhds M)) (hM : M.det ≠ 0) :
    Filter.Tendsto (fun x ↦ (f x)⁻¹) L (nhds M⁻¹) := by
  have hentry := tendsto_matrix_iff.mp hf
  have hdet : Filter.Tendsto (fun x ↦ (f x).det) L (nhds M.det) := by
    simp_rw [Matrix.det_fin_three]
    exact ((((((hentry 0 0).mul (hentry 1 1)).mul (hentry 2 2)).sub
      (((hentry 0 0).mul (hentry 1 2)).mul (hentry 2 1))).sub
      (((hentry 0 1).mul (hentry 1 0)).mul (hentry 2 2))).add
      (((hentry 0 1).mul (hentry 1 2)).mul (hentry 2 0))).add
      (((hentry 0 2).mul (hentry 1 0)).mul (hentry 2 1)) |>.sub
      (((hentry 0 2).mul (hentry 1 1)).mul (hentry 2 0))
  have hadj : Filter.Tendsto (fun x ↦ (f x).adjugate) L (nhds M.adjugate) := by
    rw [tendsto_matrix_iff]; intro i j; simp_rw [Matrix.adjugate_fin_three]
    rcases fin3_eq i with rfl | rfl | rfl <;> rcases fin3_eq j with rfl | rfl | rfl <;>
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons] <;>
      first
      | exact ((hentry _ _).mul (hentry _ _)).sub ((hentry _ _).mul (hentry _ _))
      | exact ((hentry _ _).mul (hentry _ _)).neg.add ((hentry _ _).mul (hentry _ _))
  have hinv := (hdet.inv₀ hM).smul hadj
  rw [show M.det⁻¹ • M.adjugate = M⁻¹ by rw [Matrix.inv_def, Ring.inverse_eq_inv']] at hinv
  refine hinv.congr' ?_
  filter_upwards [hdet.eventually_ne hM] with x _
  rw [Matrix.inv_def, Ring.inverse_eq_inv']

/-- Elementary small-angle limit $\frac{\sin(\varepsilon a / 2)}{\varepsilon} \to \frac{a}{2}$
as $\varepsilon \to 0$, $\varepsilon \ne 0$. -/
theorem tendsto_sin_mul_half_div (a : ℝ) :
    Filter.Tendsto (fun ε : ℝ ↦ Real.sin (ε * a / 2) / ε)
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (a / 2)) := by
  have hd : HasDerivAt (fun ε : ℝ ↦ Real.sin (ε * (a / 2))) (a / 2) 0 := by
    simpa [Real.cos_zero] using ((hasDerivAt_id (0 : ℝ)).mul_const (a / 2)).sin
  refine hd.tendsto_slope_zero.congr fun ε ↦ ?_
  simp only [sub_zero, zero_mul, Real.sin_zero, smul_eq_mul, zero_add, div_eq_mul_inv]
  rw [show ε * (a * 2⁻¹) = ε * a * 2⁻¹ by ring]; ring

/-- Elementary small-angle limit $\cos(\varepsilon a / 2) \to 1$ as $\varepsilon \to 0$. -/
theorem tendsto_cos_mul_half (a : ℝ) :
    Filter.Tendsto (fun ε : ℝ ↦ Real.cos (ε * a / 2)) (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 1) := by
  have hc : Continuous (fun ε : ℝ ↦ Real.cos (ε * a / 2)) := by fun_prop
  simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds

end Helpers

/-! ### 1. Rotated Scheme Fourier Stencil and Exact Zero Locus -/

section RotatedStencil

/-- Fourier-space differential operator $\underline{D}(\underline{q})$ of Willot's rotated
scheme from Eq. `eq:Dq_rotated`. -/
noncomputable def rotSymbol (q : Fin 3 → ℝ) (i : Fin 3) : ℂ :=
  if i = 0 then
    (1 / 4 : ℂ) * (Complex.exp (Complex.I * (q 0 : ℂ)) - 1) *
      (Complex.exp (Complex.I * (q 1 : ℂ)) + 1) * (Complex.exp (Complex.I * (q 2 : ℂ)) + 1)
  else if i = 1 then
    (1 / 4 : ℂ) * (Complex.exp (Complex.I * (q 0 : ℂ)) + 1) *
      (Complex.exp (Complex.I * (q 1 : ℂ)) - 1) * (Complex.exp (Complex.I * (q 2 : ℂ)) + 1)
  else
    (1 / 4 : ℂ) * (Complex.exp (Complex.I * (q 0 : ℂ)) + 1) *
      (Complex.exp (Complex.I * (q 1 : ℂ)) + 1) * (Complex.exp (Complex.I * (q 2 : ℂ)) - 1)

theorem rotSymbol_def (q : Fin 3 → ℝ) :
    rotSymbol q = fun i ↦
      if i = 0 then
        (1 / 4 : ℂ) * (Complex.exp (Complex.I * (q 0 : ℂ)) - 1) *
          (Complex.exp (Complex.I * (q 1 : ℂ)) + 1) * (Complex.exp (Complex.I * (q 2 : ℂ)) + 1)
      else if i = 1 then
        (1 / 4 : ℂ) * (Complex.exp (Complex.I * (q 0 : ℂ)) + 1) *
          (Complex.exp (Complex.I * (q 1 : ℂ)) - 1) * (Complex.exp (Complex.I * (q 2 : ℂ)) + 1)
      else
        (1 / 4 : ℂ) * (Complex.exp (Complex.I * (q 0 : ℂ)) + 1) *
          (Complex.exp (Complex.I * (q 1 : ℂ)) + 1) *
          (Complex.exp (Complex.I * (q 2 : ℂ)) - 1) := by
  rfl

@[simp, grind =]
theorem rotSymbol_apply (q : Fin 3 → ℝ) (i : Fin 3) :
    rotSymbol q i =
      if i = 0 then
        (1 / 4 : ℂ) * (Complex.exp (Complex.I * (q 0 : ℂ)) - 1) *
          (Complex.exp (Complex.I * (q 1 : ℂ)) + 1) * (Complex.exp (Complex.I * (q 2 : ℂ)) + 1)
      else if i = 1 then
        (1 / 4 : ℂ) * (Complex.exp (Complex.I * (q 0 : ℂ)) + 1) *
          (Complex.exp (Complex.I * (q 1 : ℂ)) - 1) * (Complex.exp (Complex.I * (q 2 : ℂ)) + 1)
      else
        (1 / 4 : ℂ) * (Complex.exp (Complex.I * (q 0 : ℂ)) + 1) *
          (Complex.exp (Complex.I * (q 1 : ℂ)) + 1) *
          (Complex.exp (Complex.I * (q 2 : ℂ)) - 1) := by
  rfl

/-- Real direction vector $(\sin\frac{q_1}{2}\cos\frac{q_2}{2}\cos\frac{q_3}{2},
\cos\frac{q_1}{2}\sin\frac{q_2}{2}\cos\frac{q_3}{2},
\cos\frac{q_1}{2}\cos\frac{q_2}{2}\sin\frac{q_3}{2})$ extracted from `rotSymbol`. -/
noncomputable def rotRealDir (q : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  if i = 0 then Real.sin (q 0 / 2) * Real.cos (q 1 / 2) * Real.cos (q 2 / 2)
  else if i = 1 then Real.cos (q 0 / 2) * Real.sin (q 1 / 2) * Real.cos (q 2 / 2)
  else Real.cos (q 0 / 2) * Real.cos (q 1 / 2) * Real.sin (q 2 / 2)

theorem rotRealDir_def (q : Fin 3 → ℝ) :
    rotRealDir q = fun i ↦
      if i = 0 then Real.sin (q 0 / 2) * Real.cos (q 1 / 2) * Real.cos (q 2 / 2)
      else if i = 1 then Real.cos (q 0 / 2) * Real.sin (q 1 / 2) * Real.cos (q 2 / 2)
      else Real.cos (q 0 / 2) * Real.cos (q 1 / 2) * Real.sin (q 2 / 2) := by
  rfl

@[simp, grind =]
theorem rotRealDir_apply (q : Fin 3 → ℝ) (i : Fin 3) :
    rotRealDir q i =
      if i = 0 then Real.sin (q 0 / 2) * Real.cos (q 1 / 2) * Real.cos (q 2 / 2)
      else if i = 1 then Real.cos (q 0 / 2) * Real.sin (q 1 / 2) * Real.cos (q 2 / 2)
      else Real.cos (q 0 / 2) * Real.cos (q 1 / 2) * Real.sin (q 2 / 2) := by
  rfl

theorem rotRealDir_zero (q : Fin 3 → ℝ) :
    rotRealDir q 0 = Real.sin (q 0 / 2) * Real.cos (q 1 / 2) * Real.cos (q 2 / 2) := by
  simp

theorem rotRealDir_one (q : Fin 3 → ℝ) :
    rotRealDir q 1 = Real.cos (q 0 / 2) * Real.sin (q 1 / 2) * Real.cos (q 2 / 2) := by
  simp

theorem rotRealDir_two (q : Fin 3 → ℝ) :
    rotRealDir q 2 = Real.cos (q 0 / 2) * Real.cos (q 1 / 2) * Real.sin (q 2 / 2) := by
  simp

private lemma exp_I_sub_one (x : ℝ) :
    Complex.exp (Complex.I * (x : ℂ)) - 1 =
      2 * Complex.I * Complex.exp (Complex.I * (x : ℂ) / 2) * (Real.sin (x / 2) : ℂ) := by
  set w : ℂ := Complex.I * (x : ℂ) / 2
  have h1 : Complex.exp w * Complex.exp w = Complex.exp (Complex.I * (x : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; dsimp [w]; ring
  have h2 : Complex.exp w * Complex.exp (-w) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  rw [Complex.ofReal_sin, Complex.sin, show ((x / 2 : ℝ) : ℂ) * Complex.I = w by
    dsimp [w]; push_cast; ring, show -((x / 2 : ℝ) : ℂ) * Complex.I = -w by
    dsimp [w]; push_cast; ring, ← h1, ← h2]
  linear_combination
    -Complex.exp w * (Complex.exp (-w) - Complex.exp w) * Complex.I_sq

private lemma exp_I_add_one (x : ℝ) :
    Complex.exp (Complex.I * (x : ℂ)) + 1 =
      2 * Complex.exp (Complex.I * (x : ℂ) / 2) * (Real.cos (x / 2) : ℂ) := by
  set w : ℂ := Complex.I * (x : ℂ) / 2
  have h1 : Complex.exp w * Complex.exp w = Complex.exp (Complex.I * (x : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; dsimp [w]; ring
  have h2 : Complex.exp w * Complex.exp (-w) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  rw [Complex.ofReal_cos, Complex.cos, show ((x / 2 : ℝ) : ℂ) * Complex.I = w by
    dsimp [w]; push_cast; ring, show -((x / 2 : ℝ) : ℂ) * Complex.I = -w by
    dsimp [w]; push_cast; ring, ← h1, ← h2]; ring

/-- Exact common-phase factorization of the rotated-scheme Fourier stencil:
$D_i(\underline{q}) = 2 i \exp(i (q_1 + q_2 + q_3)/2)\, r_i(\underline{q})$. -/
theorem rotSymbol_eq_phase_mul_rotRealDir (q : Fin 3 → ℝ) (i : Fin 3) :
    rotSymbol q i =
      2 * Complex.I * Complex.exp (Complex.I * ((q 0 : ℂ) + (q 1 : ℂ) + (q 2 : ℂ)) / 2) *
        (rotRealDir q i : ℂ) := by
  have hexp :
      Complex.exp (Complex.I * (q 0 : ℂ) / 2) * Complex.exp (Complex.I * (q 1 : ℂ) / 2) *
          Complex.exp (Complex.I * (q 2 : ℂ) / 2) =
        Complex.exp (Complex.I * ((q 0 : ℂ) + (q 1 : ℂ) + (q 2 : ℂ)) / 2) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
  rcases fin3_eq i with rfl | rfl | rfl
  · simp only [rotSymbol_apply, rotRealDir_apply, ↓reduceIte,
      exp_I_sub_one, exp_I_add_one, Complex.ofReal_mul]
    linear_combination 2 * Complex.I * (Real.sin (q 0 / 2) : ℂ) * (Real.cos (q 1 / 2) : ℂ) *
      (Real.cos (q 2 / 2) : ℂ) * hexp
  · simp only [rotSymbol_apply, rotRealDir_apply, Fin.reduceEq, ↓reduceIte,
      exp_I_sub_one, exp_I_add_one, Complex.ofReal_mul]
    linear_combination 2 * Complex.I * (Real.cos (q 0 / 2) : ℂ) * (Real.sin (q 1 / 2) : ℂ) *
      (Real.cos (q 2 / 2) : ℂ) * hexp
  · simp only [rotSymbol_apply, rotRealDir_apply, Fin.reduceEq, ↓reduceIte,
      exp_I_sub_one, exp_I_add_one, Complex.ofReal_mul]
    linear_combination 2 * Complex.I * (Real.cos (q 0 / 2) : ℂ) * (Real.cos (q 1 / 2) : ℂ) *
      (Real.sin (q 2 / 2) : ℂ) * hexp

/-- Every Hermitian product $D_i(\underline{q})\overline{D_j(\underline{q})}$ in the rotated
scheme is purely real and equals $4\, r_i(\underline{q}) r_j(\underline{q})$. -/
theorem rotSymbol_mul_star (q : Fin 3 → ℝ) (i j : Fin 3) :
    rotSymbol q i * star (rotSymbol q j) = ((4 * rotRealDir q i * rotRealDir q j : ℝ) : ℂ) := by
  rw [rotSymbol_eq_phase_mul_rotRealDir q i, rotSymbol_eq_phase_mul_rotRealDir q j]
  set φ : ℂ := Complex.I * ((q 0 : ℂ) + (q 1 : ℂ) + (q 2 : ℂ)) / 2
  have hstar : star (Complex.exp φ) = Complex.exp (-φ) := by
    rw [Complex.star_def, ← Complex.exp_conj]; congr 1
    simp only [φ, map_div₀, map_mul, map_add, Complex.conj_I, Complex.conj_ofReal, map_ofNat]
    ring
  have hunit : Complex.exp φ * Complex.exp (-φ) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  simp only [star_mul', Complex.star_def, map_ofNat, Complex.conj_I, Complex.conj_ofReal]
  rw [show (starRingEnd ℂ) (Complex.exp φ) = Complex.exp (-φ) from hstar]; push_cast
  linear_combination
    -4 * Complex.I ^ 2 * (rotRealDir q i : ℂ) * (rotRealDir q j : ℂ) * hunit -
      4 * (rotRealDir q i : ℂ) * (rotRealDir q j : ℂ) * Complex.I_sq

/-- Footnote 5 of `sec:appendixB`: multiplying `rotSymbol q` by
$\exp(-i(q_1 + q_2 + q_3)/2)$ leaves every product
$D_i(\underline{q})\overline{D_j(\underline{q})}$ unchanged. -/
theorem rotSymbol_shifted_mul_star (q : Fin 3 → ℝ) (i j : Fin 3) :
    let p : ℂ := Complex.exp (-Complex.I * ((q 0 : ℂ) + (q 1 : ℂ) + (q 2 : ℂ)) / 2)
    (p * rotSymbol q i) * star (p * rotSymbol q j) = rotSymbol q i * star (rotSymbol q j) := by
  intro p
  have hs : star p = Complex.exp (Complex.I * ((q 0 : ℂ) + (q 1 : ℂ) + (q 2 : ℂ)) / 2) := by
    rw [Complex.star_def, ← Complex.exp_conj]; congr 1
    simp only [map_div₀, map_mul, map_neg, map_add, Complex.conj_I, Complex.conj_ofReal, map_ofNat]
    ring
  have hp : p * star p = 1 := by
    rw [hs, ← Complex.exp_add,
      show -Complex.I * ((q 0 : ℂ) + (q 1 : ℂ) + (q 2 : ℂ)) / 2 +
        Complex.I * ((q 0 : ℂ) + (q 1 : ℂ) + (q 2 : ℂ)) / 2 = 0 by ring, Complex.exp_zero]
  rw [star_mul']; linear_combination (rotSymbol q i * star (rotSymbol q j)) * hp

/-- `rotSymbol q = 0` iff its real direction vector `rotRealDir q = 0`. -/
theorem rotSymbol_eq_zero_iff_rotRealDir_eq_zero (q : Fin 3 → ℝ) :
    rotSymbol q = 0 ↔ rotRealDir q = 0 := by
  have hpre : 2 * Complex.I *
      Complex.exp (Complex.I * ((q 0 : ℂ) + (q 1 : ℂ) + (q 2 : ℂ)) / 2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) (Complex.exp_ne_zero _)
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ funext fun i ↦ ?_⟩
  · have hi := congrFun h i
    rw [Pi.zero_apply, rotSymbol_eq_phase_mul_rotRealDir] at hi
    exact Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp hi).resolve_left hpre)
  · rw [Pi.zero_apply, rotSymbol_eq_phase_mul_rotRealDir, congrFun h i, Pi.zero_apply,
      Complex.ofReal_zero, mul_zero]

private lemma sin_half_eq_zero_iff {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 2 * Real.pi) :
    Real.sin (x / 2) = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ ?_, by rintro rfl; simp⟩
  by_contra hne
  exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [lt_of_le_of_ne hx0 (Ne.symm hne)])
    (by linarith)).ne' h

private lemma cos_half_eq_zero_iff {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 2 * Real.pi) :
    Real.cos (x / 2) = 0 ↔ x = Real.pi := by
  refine ⟨fun h ↦ ?_, by rintro rfl; exact Real.cos_pi_div_two⟩
  rw [← Real.sin_pi_div_two_sub] at h
  rcases lt_trichotomy x Real.pi with hlt | rfl | hgt
  · exact absurd h (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])).ne'
  · rfl
  · rw [show Real.pi / 2 - x / 2 = -(x / 2 - Real.pi / 2) by ring, Real.sin_neg, neg_eq_zero] at h
    exact absurd h (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])).ne'

/-- Exact zero locus of `rotSymbol` on $[0, 2\pi)^3$: $\underline{D}(\underline{q}) = 0$ iff
$\underline{q} = 0$ or at least two components equal $\pi$ (lines $L_{100}, L_{010}, L_{001}$). -/
theorem rotSymbol_eq_zero_iff_of_mem_Ico {q : Fin 3 → ℝ}
    (hq : ∀ i : Fin 3, 0 ≤ q i ∧ q i < 2 * Real.pi) :
    rotSymbol q = 0 ↔
      q = 0 ∨ ∃ i j : Fin 3, i ≠ j ∧ q i = Real.pi ∧ q j = Real.pi := by
  rw [rotSymbol_eq_zero_iff_rotRealDir_eq_zero]
  have hsin := fun i ↦ sin_half_eq_zero_iff (hq i).1 (hq i).2
  have hcos := fun i ↦ cos_half_eq_zero_iff (hq i).1 (hq i).2
  constructor
  · intro h
    have h0 := congrFun h 0; have h1 := congrFun h 1; have h2 := congrFun h 2
    simp only [rotRealDir_zero, rotRealDir_one, rotRealDir_two, Pi.zero_apply] at h0 h1 h2
    by_cases hp0 : q 0 = Real.pi <;> by_cases hp1 : q 1 = Real.pi <;> by_cases hp2 : q 2 = Real.pi
    · exact Or.inr ⟨0, 1, by decide, hp0, hp1⟩
    · exact Or.inr ⟨0, 1, by decide, hp0, hp1⟩
    · exact Or.inr ⟨0, 2, by decide, hp0, hp2⟩
    · exfalso; rw [hp0, Real.sin_pi_div_two, one_mul] at h0
      exact mul_ne_zero (mt (hcos 1).mp hp1) (mt (hcos 2).mp hp2) h0
    · exact Or.inr ⟨1, 2, by decide, hp1, hp2⟩
    · exfalso; rw [hp1, Real.sin_pi_div_two] at h1
      exact mul_ne_zero (mt (hcos 0).mp hp0) (mt (hcos 2).mp hp2) (by simpa using h1)
    · exfalso; rw [hp2, Real.sin_pi_div_two, mul_one] at h2
      exact mul_ne_zero (mt (hcos 0).mp hp0) (mt (hcos 1).mp hp1) h2
    · left; ext k; rcases fin3_eq k with rfl | rfl | rfl
      · exact (hsin 0).mp ((mul_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right
          (mt (hcos 2).mp hp2))).resolve_right (mt (hcos 1).mp hp1))
      · exact (hsin 1).mp ((mul_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right
          (mt (hcos 2).mp hp2))).resolve_left (mt (hcos 0).mp hp0))
      · exact (hsin 2).mp ((mul_eq_zero.mp h2).resolve_left
          (mul_ne_zero (mt (hcos 0).mp hp0) (mt (hcos 1).mp hp1)))
  · rintro (rfl | ⟨i, j, hij, hi, hj⟩)
    · ext k; rcases fin3_eq k with rfl | rfl | rfl <;> simp
    · ext k; rcases fin3_eq i with rfl | rfl | rfl <;> rcases fin3_eq j with rfl | rfl | rfl <;>
        rcases fin3_eq k with rfl | rfl | rfl <;>
        first | exact absurd rfl hij | simp [hi, hj, Real.cos_pi_div_two]

/-- Discrete even-grid vanishing (Willot 2015): whenever two dimensions $N_i, N_j$ are even,
`rotSymbol (qVec N h) = 0` at every reciprocal grid point with $h_i = N_i/2$ and $h_j = N_j/2$. -/
theorem rotSymbol_qVec_eq_zero_of_even_half {N : Fin 3 → ℕ} [∀ k, NeZero (N k)]
    {i j : Fin 3} (hij : i ≠ j) (hiN : Even (N i)) (hjN : Even (N j))
    {h : Cell N} (hi : (h i).val = N i / 2) (hj : (h j).val = N j / 2) :
    rotSymbol (qVec N h) = 0 := by
  have hpi : ∀ k, Even (N k) → (h k).val = N k / 2 → qVec N h k = Real.pi := by
    intro k hkN hk
    have hpos : (0 : ℝ) < N k := Nat.cast_pos.mpr (NeZero.pos (N k))
    have hcast : (2 : ℝ) * ((N k / 2 : ℕ) : ℝ) = (N k : ℝ) := by
      exact_mod_cast (by rcases hkN with ⟨m, hm⟩; omega : 2 * (N k / 2) = N k)
    rw [congrFun (qVec_def N h) k, hk]; field_simp [hpos.ne']; nlinarith
  rw [rotSymbol_eq_zero_iff_of_mem_Ico (fun k ↦ ⟨qVec_nonneg N h k, qVec_lt_two_pi N h k⟩)]
  exact Or.inr ⟨i, j, hij, hpi i hiN hi, hpi j hjN hj⟩

end RotatedStencil

/-! ### 2. Leading Asymptotics near the Singular Line $L_{100}$ -/

section L100Asymptotics

/-- Ray in reciprocal space approaching $L_{100}$ at axial coordinate `q₁`, polar angle `θ`, and
radial distance `ε`. -/
noncomputable def l100Ray (q₁ ε θ : ℝ) : Fin 3 → ℝ :=
  ![q₁, Real.pi + ε * Real.sin θ, Real.pi + ε * Real.cos θ]

theorem l100Ray_def (q₁ ε θ : ℝ) :
    l100Ray q₁ ε θ = ![q₁, Real.pi + ε * Real.sin θ, Real.pi + ε * Real.cos θ] := by rfl

@[simp, grind =]
theorem l100Ray_apply (q₁ ε θ : ℝ) (i : Fin 3) :
    l100Ray q₁ ε θ i = ![q₁, Real.pi + ε * Real.sin θ, Real.pi + ε * Real.cos θ] i := by rfl

theorem l100Ray_zero (q₁ ε θ : ℝ) : l100Ray q₁ ε θ 0 = q₁ := by simp

theorem l100Ray_one (q₁ ε θ : ℝ) : l100Ray q₁ ε θ 1 = Real.pi + ε * Real.sin θ := by simp

theorem l100Ray_two (q₁ ε θ : ℝ) : l100Ray q₁ ε θ 2 = Real.pi + ε * Real.cos θ := by simp

private lemma sin_half_sub_pi (q₁ : ℝ) : Real.sin (q₁ / 2) = Real.cos ((q₁ - Real.pi) / 2) := by
  rw [show (q₁ - Real.pi) / 2 = q₁ / 2 - Real.pi / 2 by ring, Real.cos_sub, Real.cos_pi_div_two,
    Real.sin_pi_div_two]; ring

private lemma cos_half_sub_pi (q₁ : ℝ) : Real.cos (q₁ / 2) = -Real.sin ((q₁ - Real.pi) / 2) := by
  rw [show (q₁ - Real.pi) / 2 = q₁ / 2 - Real.pi / 2 by ring, Real.sin_sub, Real.cos_pi_div_two,
    Real.sin_pi_div_two]; ring

theorem rotRealDir_l100Ray_zero (q₁ ε θ : ℝ) :
    rotRealDir (l100Ray q₁ ε θ) 0 =
      Real.cos ((q₁ - Real.pi) / 2) * Real.sin (ε * Real.sin θ / 2) *
        Real.sin (ε * Real.cos θ / 2) := by
  rw [rotRealDir_zero, l100Ray_zero, l100Ray_one, l100Ray_two, sin_half_sub_pi,
    show (Real.pi + ε * Real.sin θ) / 2 = ε * Real.sin θ / 2 + Real.pi / 2 by ring,
    show (Real.pi + ε * Real.cos θ) / 2 = ε * Real.cos θ / 2 + Real.pi / 2 by ring,
    Real.cos_add_pi_div_two, Real.cos_add_pi_div_two]; ring

theorem rotRealDir_l100Ray_one (q₁ ε θ : ℝ) :
    rotRealDir (l100Ray q₁ ε θ) 1 =
      Real.sin ((q₁ - Real.pi) / 2) * Real.cos (ε * Real.sin θ / 2) *
        Real.sin (ε * Real.cos θ / 2) := by
  rw [rotRealDir_one, l100Ray_zero, l100Ray_one, l100Ray_two, cos_half_sub_pi,
    show (Real.pi + ε * Real.sin θ) / 2 = ε * Real.sin θ / 2 + Real.pi / 2 by ring,
    show (Real.pi + ε * Real.cos θ) / 2 = ε * Real.cos θ / 2 + Real.pi / 2 by ring,
    Real.sin_add_pi_div_two, Real.cos_add_pi_div_two]; ring

theorem rotRealDir_l100Ray_two (q₁ ε θ : ℝ) :
    rotRealDir (l100Ray q₁ ε θ) 2 =
      Real.sin ((q₁ - Real.pi) / 2) * Real.sin (ε * Real.sin θ / 2) *
        Real.cos (ε * Real.cos θ / 2) := by
  rw [rotRealDir_two, l100Ray_zero, l100Ray_one, l100Ray_two, cos_half_sub_pi,
    show (Real.pi + ε * Real.sin θ) / 2 = ε * Real.sin θ / 2 + Real.pi / 2 by ring,
    show (Real.pi + ε * Real.cos θ) / 2 = ε * Real.cos θ / 2 + Real.pi / 2 by ring,
    Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]; ring

private lemma rotSymbol_l100Ray_eq (q₁ ε θ : ℝ) (i : Fin 3) :
    rotSymbol (l100Ray q₁ ε θ) i =
      2 * Complex.exp (Complex.I * (((q₁ - Real.pi) / 2 : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((ε * (Real.sin θ + Real.cos θ) / 2 : ℝ) : ℂ)) *
        (rotRealDir (l100Ray q₁ ε θ) i : ℂ) := by
  rw [rotSymbol_eq_phase_mul_rotRealDir, l100Ray_zero, l100Ray_one, l100Ray_two]
  have harg :
      Complex.I * ((q₁ : ℂ) + ((Real.pi + ε * Real.sin θ : ℝ) : ℂ) +
          ((Real.pi + ε * Real.cos θ : ℝ) : ℂ)) / 2 =
        Complex.I * (((q₁ - Real.pi) / 2 : ℝ) : ℂ) + (Real.pi : ℂ) * Complex.I +
          ((Real.pi / 2 : ℝ) : ℂ) * Complex.I +
          Complex.I * ((ε * (Real.sin θ + Real.cos θ) / 2 : ℝ) : ℂ) := by push_cast; ring
  have hpi2 : Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) = Complex.I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_two, Real.sin_pi_div_two]; simp
  rw [harg, Complex.exp_add, Complex.exp_add, Complex.exp_add, Complex.exp_pi_mul_I, hpi2]
  linear_combination
    -2 * Complex.exp (Complex.I * (((q₁ - Real.pi) / 2 : ℝ) : ℂ)) *
      Complex.exp (Complex.I * ((ε * (Real.sin θ + Real.cos θ) / 2 : ℝ) : ℂ)) *
      (rotRealDir (l100Ray q₁ ε θ) i : ℂ) * Complex.I_sq

private lemma tendsto_exp_phase_l100 (θ : ℝ) :
    Filter.Tendsto
      (fun ε : ℝ ↦ Complex.exp (Complex.I * ((ε * (Real.sin θ + Real.cos θ) / 2 : ℝ) : ℂ)))
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 1) := by
  have hc : Continuous (fun ε : ℝ ↦
      Complex.exp (Complex.I * ((ε * (Real.sin θ + Real.cos θ) / 2 : ℝ) : ℂ))) := by fun_prop
  simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds

/-- Leading $\varepsilon^2$ asymptotic of `2 * rotRealDir (l100Ray q₁ ε θ) 0`. -/
theorem tendsto_scaled_rotRealDir_zero (q₁ θ : ℝ) :
    Filter.Tendsto (fun ε : ℝ ↦ (2 * rotRealDir (l100Ray q₁ ε θ) 0) / ε ^ 2)
      (nhdsWithin 0 {(0 : ℝ)}ᶜ)
      (nhds ((1 / 2 : ℝ) * Real.cos ((q₁ - Real.pi) / 2) * Real.sin θ * Real.cos θ)) := by
  have hlim := (((tendsto_sin_mul_half_div (Real.sin θ)).const_mul
    (2 * Real.cos ((q₁ - Real.pi) / 2))).mul (tendsto_sin_mul_half_div (Real.cos θ)))
  rw [show 2 * Real.cos ((q₁ - Real.pi) / 2) * (Real.sin θ / 2) * (Real.cos θ / 2) =
    (1 / 2 : ℝ) * Real.cos ((q₁ - Real.pi) / 2) * Real.sin θ * Real.cos θ by ring] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [rotRealDir_l100Ray_zero]
  field_simp [Set.mem_compl_singleton_iff.mp hε]

/-- Vanishing of `2 * rotRealDir (l100Ray q₁ ε θ) 0 / ε` as $\varepsilon \to 0$. -/
theorem tendsto_scaled_rotRealDir_zero_div_eps (q₁ θ : ℝ) :
    Filter.Tendsto (fun ε : ℝ ↦ (2 * rotRealDir (l100Ray q₁ ε θ) 0) / ε)
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 0) := by
  have hid : Filter.Tendsto (fun ε : ℝ ↦ ε) (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 0) :=
    continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hlim := hid.mul (tendsto_scaled_rotRealDir_zero q₁ θ); rw [zero_mul] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  field_simp [Set.mem_compl_singleton_iff.mp hε]

/-- Leading $\varepsilon$ asymptotic of `2 * rotRealDir (l100Ray q₁ ε θ) 1`. -/
theorem tendsto_scaled_rotRealDir_one (q₁ θ : ℝ) :
    Filter.Tendsto (fun ε : ℝ ↦ (2 * rotRealDir (l100Ray q₁ ε θ) 1) / ε)
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (Real.sin ((q₁ - Real.pi) / 2) * Real.cos θ)) := by
  have hlim := ((tendsto_cos_mul_half (Real.sin θ)).const_mul
    (2 * Real.sin ((q₁ - Real.pi) / 2))).mul (tendsto_sin_mul_half_div (Real.cos θ))
  rw [show 2 * Real.sin ((q₁ - Real.pi) / 2) * 1 * (Real.cos θ / 2) =
    Real.sin ((q₁ - Real.pi) / 2) * Real.cos θ by ring] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [rotRealDir_l100Ray_one]
  field_simp [Set.mem_compl_singleton_iff.mp hε]

/-- Leading $\varepsilon$ asymptotic of `2 * rotRealDir (l100Ray q₁ ε θ) 2`. -/
theorem tendsto_scaled_rotRealDir_two (q₁ θ : ℝ) :
    Filter.Tendsto (fun ε : ℝ ↦ (2 * rotRealDir (l100Ray q₁ ε θ) 2) / ε)
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (Real.sin ((q₁ - Real.pi) / 2) * Real.sin θ)) := by
  have hlim := ((tendsto_sin_mul_half_div (Real.sin θ)).const_mul
    (2 * Real.sin ((q₁ - Real.pi) / 2))).mul (tendsto_cos_mul_half (Real.cos θ))
  rw [show 2 * Real.sin ((q₁ - Real.pi) / 2) * (Real.sin θ / 2) * 1 =
    Real.sin ((q₁ - Real.pi) / 2) * Real.sin θ by ring] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [rotRealDir_l100Ray_two]
  field_simp [Set.mem_compl_singleton_iff.mp hε]

private lemma tendsto_rotSymbol_l100Ray_aux {q₁ θ : ℝ} {i : Fin 3} {p : ℕ} {L : ℝ}
    (hdir : Filter.Tendsto (fun ε : ℝ ↦ (2 * rotRealDir (l100Ray q₁ ε θ) i) / ε ^ p)
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds L)) :
    Filter.Tendsto (fun ε : ℝ ↦ rotSymbol (l100Ray q₁ ε θ) i / (ε : ℂ) ^ p)
      (nhdsWithin 0 {(0 : ℝ)}ᶜ)
      (nhds (Complex.exp (Complex.I * (((q₁ - Real.pi) / 2 : ℝ) : ℂ)) * (L : ℂ))) := by
  have hlim := ((tendsto_exp_phase_l100 θ).const_mul
    (Complex.exp (Complex.I * (((q₁ - Real.pi) / 2 : ℝ) : ℂ)))).mul
    (Complex.continuous_ofReal.continuousAt.tendsto.comp hdir)
  rw [mul_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hp : (ε : ℂ) ^ p ≠ 0 :=
    pow_ne_zero p (Complex.ofReal_ne_zero.mpr (Set.mem_compl_singleton_iff.mp hε))
  rw [rotSymbol_l100Ray_eq]; simp only [Function.comp_apply]; push_cast; field_simp [hp]

/-- Leading $O(\varepsilon^2)$ asymptotic of $D_1$ near $L_{100}$ (Eq. `eq:Dq_limit`, line 1). -/
theorem tendsto_rotSymbol_l100Ray_zero (q₁ θ : ℝ) :
    Filter.Tendsto (fun ε : ℝ ↦ rotSymbol (l100Ray q₁ ε θ) 0 / (ε : ℂ) ^ 2)
      (nhdsWithin 0 {(0 : ℝ)}ᶜ)
      (nhds ((1 / 2 : ℂ) * (Real.cos ((q₁ - Real.pi) / 2) : ℂ) *
        Complex.exp (Complex.I * (((q₁ - Real.pi) / 2 : ℝ) : ℂ)) *
        (Real.cos θ : ℂ) * (Real.sin θ : ℂ))) := by
  have h := tendsto_rotSymbol_l100Ray_aux (tendsto_scaled_rotRealDir_zero q₁ θ)
  rwa [show Complex.exp (Complex.I * (((q₁ - Real.pi) / 2 : ℝ) : ℂ)) *
      (((1 / 2 : ℝ) * Real.cos ((q₁ - Real.pi) / 2) * Real.sin θ * Real.cos θ : ℝ) : ℂ) =
    (1 / 2 : ℂ) * (Real.cos ((q₁ - Real.pi) / 2) : ℂ) *
      Complex.exp (Complex.I * (((q₁ - Real.pi) / 2 : ℝ) : ℂ)) *
      (Real.cos θ : ℂ) * (Real.sin θ : ℂ) by push_cast; ring] at h

/-- Leading $O(\varepsilon)$ asymptotic of $D_2$ near $L_{100}$ (Eq. `eq:Dq_limit`, line 2). -/
theorem tendsto_rotSymbol_l100Ray_one (q₁ θ : ℝ) :
    Filter.Tendsto (fun ε : ℝ ↦ rotSymbol (l100Ray q₁ ε θ) 1 / (ε : ℂ))
      (nhdsWithin 0 {(0 : ℝ)}ᶜ)
      (nhds ((Real.sin ((q₁ - Real.pi) / 2) : ℂ) *
        Complex.exp (Complex.I * (((q₁ - Real.pi) / 2 : ℝ) : ℂ)) * (Real.cos θ : ℂ))) := by
  have h := tendsto_rotSymbol_l100Ray_aux (p := 1)
    (by simpa only [pow_one] using tendsto_scaled_rotRealDir_one q₁ θ)
  simpa [mul_comm, mul_left_comm, mul_assoc] using h

/-- Leading $O(\varepsilon)$ asymptotic of $D_3$ near $L_{100}$ (Eq. `eq:Dq_limit`, line 3). -/
theorem tendsto_rotSymbol_l100Ray_two (q₁ θ : ℝ) :
    Filter.Tendsto (fun ε : ℝ ↦ rotSymbol (l100Ray q₁ ε θ) 2 / (ε : ℂ))
      (nhdsWithin 0 {(0 : ℝ)}ᶜ)
      (nhds ((Real.sin ((q₁ - Real.pi) / 2) : ℂ) *
        Complex.exp (Complex.I * (((q₁ - Real.pi) / 2 : ℝ) : ℂ)) * (Real.sin θ : ℂ))) := by
  have h := tendsto_rotSymbol_l100Ray_aux (p := 1)
    (by simpa only [pow_one] using tendsto_scaled_rotRealDir_two q₁ θ)
  simpa [mul_comm, mul_left_comm, mul_assoc] using h

end L100Asymptotics

end Papers.arxiv_2405_11168
