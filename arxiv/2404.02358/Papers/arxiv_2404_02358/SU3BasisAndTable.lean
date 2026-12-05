module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elija Perrier, Christopher S. Jackson,
   "Solving the $KP$ problem with the Global Cartan Decomposition", arXiv:2404.02358 (v1),
   https://arxiv.org/abs/2404.02358v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Lie.Unitary
public import Mathlib.LinearAlgebra.Matrix.Hermitian

import Mathlib.Analysis.Real.Sqrt

/-!
# SU(3) Gell-Mann Basis, AIII(3,1) Cartan Basis, and Commutation Table

This module defines the fundamental representation generators of $\mathfrak{su}(3)$ via the eight
Gell-Mann matrices $\lambda_1, \dots, \lambda_8$ (`su3Lam 0 .. su3Lam 7`), the adapted
$SU(3)/S(U(1) \times U(2))$ Cartan-Weyl basis $H_{\mathrm{III}}, H_{\mathrm{III}}^\perp$, the
auxiliary diagonal generators $H_{\mathrm{III}}^{\perp''}, H_{\mathrm{III}}''$, and the full
64-entry Table 1 commutator relations.

## Main declarations

* `Papers.arxiv_2404_02358.su3Lam`: 0-based Gell-Mann matrices `λ₁ .. λ₈` (`Fin 8`).
* `Papers.arxiv_2404_02358.I_smul_su3Lam_mem_su`, `neg_I_smul_su3Lam_mem_su`,
  `traceBilinForm_I_smul_su3Lam`, `su3Lam_cube_eq_self`, `su3Lam_linearIndependent`.
* `Papers.arxiv_2404_02358.su3HIII`, `su3HIIIPerp`, `su3HIIIPerpPP`, `su3HIIIPP`:
  adapted diagonal basis elements and their explicit diagonal matrix forms.
* `Papers.arxiv_2404_02358.su3TableGen`, `su3TableEntry`, `bracket_su3TableGen`:
  full 64-entry Table 1 commutation relations (repaired at `(-iλ₅, -iλ₇)`).
* `Papers.arxiv_2404_02358.bracket_I_smul_su3Lam_root`: root-space brackets of `iλ₅` (`L1225`).

## Source correspondence

Formalizes Section 3.2 (, lines 700–855 and 1225–1232) of
`arXiv:2404.02358v1` (`main.tex`):
* Equations (702–754): Gell-Mann matrices $\lambda_1, \dots, \lambda_8$.
* Table 1 (, lines 760–801): 64-entry commutator table.
* Lines 812–818, 842–855: $H_{\mathrm{III}}$, $H_{\mathrm{III}}^\perp$,
  $H_{\mathrm{III}}^{\perp''}$, $H_{\mathrm{III}}''$ basis changes.
* Lines 1225–1231: root-space commutation relations with $i\lambda_5$.

## Formalization Notes

* Table 1 (`L789`, `L797`): `[-iλ₅, -iλ₇] = -iλ₂` and `[-iλ₇, -iλ₅] = iλ₂` (printed with
  opposite signs).
* `L842`: `H_III^{\perp''} = -(\sqrt{3} H_{III} + H_{III}^\perp)/2 = \mathrm{diag}(0, -1, 1)`
  (printed `\mathrm{diag}(0, 1, -1)`).
* `L850`: `H_III'' = (-3 H_{III}^\perp - \sqrt{3} H_{III})/2 = \mathrm{diag}(-1, -1, 2)`
  (printed `\mathrm{diag}(-2, 1, 1)`).
* `L1231`: `[iλ₅, iλ₄] = 2i H_{III}^\perp` and `[iλ₅, iλ₃] = -iλ₄` (printed `2iλ₃` and
  `-2iλ₄`).
-/

public section

open Complex
open scoped Matrix BigOperators

namespace Papers.arxiv_2404_02358

attribute [local instance 100] LieRing.ofAssociativeRing

private lemma fin3_cases {P : Fin 3 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ i : Fin 3, P i
  | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1 | ⟨2, _⟩ => h2

private lemma fin8_cases {P : Fin 8 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3)
    (h4 : P 4) (h5 : P 5) (h6 : P 6) (h7 : P 7) : ∀ k : Fin 8, P k
  | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1 | ⟨2, _⟩ => h2 | ⟨3, _⟩ => h3
  | ⟨4, _⟩ => h4 | ⟨5, _⟩ => h5 | ⟨6, _⟩ => h6 | ⟨7, _⟩ => h7

/-! ### 1. Gell-Mann Matrices and Basic Algebraic Properties -/

/-- The eight Gell-Mann matrices $\lambda_1, \dots, \lambda_8$ indexed by `k : Fin 8`
(`su3Lam 0 .. su3Lam 7`, `L702–L754`). -/
noncomputable def su3Lam (k : Fin 8) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j : Fin 3 ↦
    if k = 0 then if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1 else 0
    else if k = 1 then if i = 0 ∧ j = 1 then -I else if i = 1 ∧ j = 0 then I else 0
    else if k = 2 then if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then -1 else 0
    else if k = 3 then if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 1 else 0
    else if k = 4 then if i = 0 ∧ j = 2 then -I else if i = 2 ∧ j = 0 then I else 0
    else if k = 5 then if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 1 else 0
    else if k = 6 then if i = 1 ∧ j = 2 then -I else if i = 2 ∧ j = 1 then I else 0
    else if (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 1) then ((Real.sqrt 3 : ℝ) : ℂ)⁻¹
    else if i = 2 ∧ j = 2 then -2 * ((Real.sqrt 3 : ℝ) : ℂ)⁻¹ else 0

/-- Definitional unfolding of `su3Lam`. -/
theorem su3Lam_def (k : Fin 8) :
    su3Lam k = Matrix.of fun i j : Fin 3 ↦
      if k = 0 then if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1 else 0
      else if k = 1 then if i = 0 ∧ j = 1 then -I else if i = 1 ∧ j = 0 then I else 0
      else if k = 2 then if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then -1 else 0
      else if k = 3 then if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 1 else 0
      else if k = 4 then if i = 0 ∧ j = 2 then -I else if i = 2 ∧ j = 0 then I else 0
      else if k = 5 then if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 1 else 0
      else if k = 6 then if i = 1 ∧ j = 2 then -I else if i = 2 ∧ j = 1 then I else 0
      else if (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 1) then ((Real.sqrt 3 : ℝ) : ℂ)⁻¹
      else if i = 2 ∧ j = 2 then -2 * ((Real.sqrt 3 : ℝ) : ℂ)⁻¹ else 0 := by rfl

/-- Entrywise evaluation of `su3Lam`. -/
@[simp]
theorem su3Lam_apply (k : Fin 8) (i j : Fin 3) :
    su3Lam k i j =
      if k = 0 then if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1 else 0
      else if k = 1 then if i = 0 ∧ j = 1 then -I else if i = 1 ∧ j = 0 then I else 0
      else if k = 2 then if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then -1 else 0
      else if k = 3 then if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 1 else 0
      else if k = 4 then if i = 0 ∧ j = 2 then -I else if i = 2 ∧ j = 0 then I else 0
      else if k = 5 then if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 1 else 0
      else if k = 6 then if i = 1 ∧ j = 2 then -I else if i = 2 ∧ j = 1 then I else 0
      else if (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 1) then ((Real.sqrt 3 : ℝ) : ℂ)⁻¹
      else if i = 2 ∧ j = 2 then -2 * ((Real.sqrt 3 : ℝ) : ℂ)⁻¹ else 0 := by rfl

private lemma sqrt3_ne_zero_C : ((Real.sqrt 3 : ℝ) : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (by positivity)

private lemma sqrt3_sq_C : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
  norm_cast; exact Real.sq_sqrt (by norm_num)

private lemma sqrt3_inv_conj : star ((Real.sqrt 3 : ℝ) : ℂ)⁻¹ = ((Real.sqrt 3 : ℝ) : ℂ)⁻¹ := by
  rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]

/-- Every Gell-Mann matrix `su3Lam k` is Hermitian (`(su3Lam k)ᴴ = su3Lam k`). -/
@[simp]
theorem su3Lam_conjTranspose (k : Fin 8) : (su3Lam k)ᴴ = su3Lam k := by
  ext i j
  rw [Matrix.conjTranspose_apply]
  induction k using fin8_cases <;>
    induction i using fin3_cases <;>
    induction j using fin3_cases <;> simp

/-- Every Gell-Mann matrix `su3Lam k` satisfies `Matrix.IsHermitian`. -/
theorem su3Lam_isHermitian (k : Fin 8) : (su3Lam k).IsHermitian :=
  su3Lam_conjTranspose k

/-- Every Gell-Mann matrix `su3Lam k` has trace zero. -/
@[simp]
theorem trace_su3Lam (k : Fin 8) : Matrix.trace (su3Lam k) = 0 := by
  induction k using fin8_cases
  case h7 =>
    simp only [Matrix.trace, Fin.isValue, Matrix.diag_apply, su3Lam_apply, Fin.reduceEq,
      ↓reduceIte, Fin.sum_univ_three, true_or, or_true, or_self, and_self]
    ring
  all_goals
    simp only [Matrix.trace, Fin.isValue, Matrix.diag_apply, su3Lam_apply, Fin.sum_univ_three]
    norm_num

private lemma real_smul_eq_complex_smul_mat {n : Type*} (r : ℝ) (A : Matrix n n ℂ) :
    r • A = (r : ℂ) • A := by ext i j; simp [Complex.real_smul]

private lemma smul_I_mem_su_of_hermitian_traceless {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hH : Aᴴ = A) (htr : Matrix.trace A = 0) :
    I • A ∈ LieAlgebra.Unitary.su n := by
  rw [LieAlgebra.Unitary.mem_su]
  exact ⟨by rw [Matrix.conjTranspose_smul, hH, Complex.star_def, Complex.conj_I, neg_smul],
    by rw [Matrix.trace_smul, htr, smul_zero]⟩

/-- `I • su3Lam k` lies in `LieAlgebra.Unitary.su (Fin 3)` for every `k : Fin 8`. -/
theorem I_smul_su3Lam_mem_su (k : Fin 8) : I • su3Lam k ∈ LieAlgebra.Unitary.su (Fin 3) :=
  smul_I_mem_su_of_hermitian_traceless (su3Lam_conjTranspose k) (trace_su3Lam k)

/-- `(-I) • su3Lam k` lies in `LieAlgebra.Unitary.su (Fin 3)` for every `k : Fin 8`. -/
theorem neg_I_smul_su3Lam_mem_su (k : Fin 8) : (-I) • su3Lam k ∈ LieAlgebra.Unitary.su (Fin 3) := by
  rw [neg_smul]; exact (LieAlgebra.Unitary.su (Fin 3)).neg_mem (I_smul_su3Lam_mem_su k)

private lemma trace_su3Lam_mul_row (j : Fin 8) (hj : j ≠ 7) :
    ∀ k : Fin 8, Matrix.trace (su3Lam j * su3Lam k) = if j = k then (2 : ℂ) else 0 := by
  intro k
  induction j using fin8_cases
  case h7 => exact absurd rfl hj
  all_goals
    induction k using fin8_cases <;>
      simp only [Matrix.trace, Fin.isValue, Matrix.diag_apply, Matrix.mul_apply, su3Lam_apply,
        Fin.reduceEq, ↓reduceIte, neg_mul, ite_mul, mul_ite, mul_one, mul_neg, zero_mul, mul_zero,
        Fin.sum_univ_three, true_and, and_true, zero_ne_one, and_false, or_false, false_and,
        one_ne_zero, false_or, or_self, add_zero, zero_add, neg_zero, neg_neg, add_neg_cancel,
        Complex.I_mul_I] <;>
      ring

private lemma trace_su3Lam_mul_su3Lam (j k : Fin 8) :
    Matrix.trace (su3Lam j * su3Lam k) = if j = k then (2 : ℂ) else 0 := by
  by_cases hj : j = 7
  · subst hj
    induction k using fin8_cases <;>
      simp only [Matrix.trace, Fin.isValue, Matrix.diag_apply, Matrix.mul_apply, su3Lam_apply,
        Fin.reduceEq, ↓reduceIte, neg_mul, ite_mul, mul_ite, mul_one, mul_neg, zero_mul, mul_zero,
        Fin.sum_univ_three, true_and, and_true, zero_ne_one, and_false, or_false, false_and,
        one_ne_zero, false_or, or_self, neg_zero, neg_neg]
    case h7 =>
      have hinv : ((Real.sqrt 3 : ℝ) : ℂ)⁻¹ ^ 2 = (3 : ℂ)⁻¹ := by rw [inv_pow, sqrt3_sq_C]
      linear_combination 6 * hinv
    all_goals ring
  · exact trace_su3Lam_mul_row j hj k

/-- Trace bilinear form orthogonality of the Gell-Mann generators:
`traceBilinForm (Fin 3) (I • su3Lam j) (I • su3Lam k) = if j = k then 2 else 0`. -/
theorem traceBilinForm_I_smul_su3Lam (j k : Fin 8) :
    LieAlgebra.Unitary.traceBilinForm (Fin 3) (I • su3Lam j) (I • su3Lam k) =
      if j = k then 2 else 0 := by
  rw [LieAlgebra.Unitary.traceBilinForm_apply, Matrix.conjTranspose_smul, su3Lam_conjTranspose,
    Complex.star_def, Complex.conj_I, Matrix.smul_mul, Matrix.mul_smul, smul_smul, neg_mul,
    Complex.I_mul_I, neg_neg, one_smul, trace_su3Lam_mul_su3Lam]
  split_ifs <;> simp

/-- Trace bilinear form orthogonality of `(-I) • su3Lam`:
`traceBilinForm (Fin 3) ((-I) • su3Lam j) ((-I) • su3Lam k) = if j = k then 2 else 0`. -/
theorem traceBilinForm_neg_I_smul_su3Lam (j k : Fin 8) :
    LieAlgebra.Unitary.traceBilinForm (Fin 3) ((-I) • su3Lam j) ((-I) • su3Lam k) =
      if j = k then 2 else 0 := by
  have h := traceBilinForm_I_smul_su3Lam j k
  simpa only [neg_smul, map_neg, LinearMap.neg_apply, neg_neg] using h

private lemma su_coe_sum {ι : Type*} (s : Finset ι) (f : ι → LieAlgebra.Unitary.su (Fin 3)) :
    ((∑ k ∈ s, f k : LieAlgebra.Unitary.su (Fin 3)) : Matrix (Fin 3) (Fin 3) ℂ) =
      ∑ k ∈ s, (f k : Matrix (Fin 3) (Fin 3) ℂ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- The eight generators `⟨I • su3Lam k, _⟩` are `ℝ`-linearly independent in `su (Fin 3)`. -/
theorem su3Lam_linearIndependent :
    LinearIndependent ℝ
      (fun k : Fin 8 ↦
        (⟨I • su3Lam k, I_smul_su3Lam_mem_su k⟩ : LieAlgebra.Unitary.su (Fin 3))) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  have hmat : ∑ k : Fin 8, c k • (I • su3Lam k) = 0 := by
    have hv := congrArg Subtype.val hc
    simpa only [su_coe_sum, SetLike.val_smul, ZeroMemClass.coe_zero] using hv
  have hbil := congrArg (fun M ↦ LieAlgebra.Unitary.traceBilinForm (Fin 3) M (I • su3Lam j)) hmat
  simp only [map_sum, LinearMap.map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    map_zero, LinearMap.zero_apply, traceBilinForm_I_smul_su3Lam, mul_ite, mul_zero,
    Finset.sum_ite_eq'] at hbil
  simp only [Finset.mem_univ, ↓reduceIte] at hbil
  linarith

/-- For `k ≠ 7` (`λ₁ .. λ₇`), every Gell-Mann matrix satisfies `su3Lam k ^ 3 = su3Lam k`. -/
theorem su3Lam_cube_eq_self {k : Fin 8} (hk : k ≠ 7) : su3Lam k ^ 3 = su3Lam k := by
  induction k using fin8_cases
  case h7 => exact absurd rfl hk
  all_goals
    ext i j
    induction i using fin3_cases <;> induction j using fin3_cases <;>
      simp [pow_succ, Matrix.mul_apply, Fin.sum_univ_three]

/-! ### 2. Adapted $H_{\mathrm{III}}$ / $H_{\mathrm{III}}^\perp$ Basis and Diagonal Forms -/

/-- Adapted Cartan basis element $H_{\mathrm{III}} = -\frac{\sqrt{3}}{2}\lambda_3 +
\frac{1}{2}\lambda_8$ (`L812`). -/
noncomputable def su3HIII : Matrix (Fin 3) (Fin 3) ℂ :=
  (-(Real.sqrt 3 / 2 : ℝ) : ℂ) • su3Lam 2 + ((1 / 2 : ℝ) : ℂ) • su3Lam 7

/-- Orthogonal Cartan partner $H_{\mathrm{III}}^\perp = \frac{1}{2}\lambda_3 +
\frac{\sqrt{3}}{2}\lambda_8$ (`L813`). -/
noncomputable def su3HIIIPerp : Matrix (Fin 3) (Fin 3) ℂ :=
  ((1 / 2 : ℝ) : ℂ) • su3Lam 2 + ((Real.sqrt 3 / 2 : ℝ) : ℂ) • su3Lam 7

/-- Auxiliary microwave generator $H_{\mathrm{III}}^{\perp''} = -\frac{\sqrt{3} H_{\mathrm{III}} +
H_{\mathrm{III}}^\perp}{2}$ (`L842`). -/
noncomputable def su3HIIIPerpPP : Matrix (Fin 3) (Fin 3) ℂ :=
  (-(1 / 2 : ℝ) : ℂ) • ((Real.sqrt 3 : ℂ) • su3HIII + su3HIIIPerp)

/-- Auxiliary diagonal generator $H_{\mathrm{III}}'' = \frac{-3 H_{\mathrm{III}}^\perp -
\sqrt{3} H_{\mathrm{III}}}{2}$ (`L850`). -/
noncomputable def su3HIIIPP : Matrix (Fin 3) (Fin 3) ℂ :=
  ((1 / 2 : ℝ) : ℂ) • ((-(3 : ℂ)) • su3HIIIPerp - (Real.sqrt 3 : ℂ) • su3HIII)

theorem su3HIII_def :
    su3HIII = (-(Real.sqrt 3 / 2 : ℝ) : ℂ) • su3Lam 2 + ((1 / 2 : ℝ) : ℂ) • su3Lam 7 := by rfl

theorem su3HIIIPerp_def :
    su3HIIIPerp = ((1 / 2 : ℝ) : ℂ) • su3Lam 2 + ((Real.sqrt 3 / 2 : ℝ) : ℂ) • su3Lam 7 := by rfl

theorem su3HIIIPerpPP_def :
    su3HIIIPerpPP = (-(1 / 2 : ℝ) : ℂ) • ((Real.sqrt 3 : ℂ) • su3HIII + su3HIIIPerp) := by rfl

theorem su3HIIIPP_def :
    su3HIIIPP = ((1 / 2 : ℝ) : ℂ) • ((-(3 : ℂ)) • su3HIIIPerp - (Real.sqrt 3 : ℂ) • su3HIII) := by
  rfl

private lemma smul_diagonal_C {n : Type*} [DecidableEq n] (c : ℂ) (d : n → ℂ) :
    c • Matrix.diagonal d = Matrix.diagonal (fun i ↦ c * d i) := by
  ext i j; by_cases h : i = j <;> simp [h]

private lemma su3_diag_comb (a b c d e : ℂ)
    (h0 : a + b * ((Real.sqrt 3 : ℝ) : ℂ)⁻¹ = c)
    (h1 : -a + b * ((Real.sqrt 3 : ℝ) : ℂ)⁻¹ = d)
    (h2 : b * (-2 * ((Real.sqrt 3 : ℝ) : ℂ)⁻¹) = e) :
    a • su3Lam 2 + b • su3Lam 7 = Matrix.diagonal ![c, d, e] := by
  ext i j; induction i using fin3_cases <;> induction j using fin3_cases
  · simpa [su3Lam_apply] using h0
  case h1.h1 => simpa [su3Lam_apply] using h1
  case h2.h2 => simpa [su3Lam_apply] using h2
  all_goals simp [su3Lam_apply]

/-- Explicit diagonal matrix form of `su3HIII` (`L812`):
`((Real.sqrt 3 : ℂ)⁻¹) • Matrix.diagonal ![-1, 2, -1]`. -/
theorem su3HIII_eq_diagonal :
    su3HIII = ((Real.sqrt 3 : ℝ) : ℂ)⁻¹ • Matrix.diagonal ![-1, 2, -1] := by
  have hdiag : ((Real.sqrt 3 : ℝ) : ℂ)⁻¹ • Matrix.diagonal ![-1, 2, -1] =
      Matrix.diagonal ![-((Real.sqrt 3 : ℝ) : ℂ)⁻¹, 2 * ((Real.sqrt 3 : ℝ) : ℂ)⁻¹,
        -((Real.sqrt 3 : ℝ) : ℂ)⁻¹] := by
    rw [smul_diagonal_C]; congr 1; ext i; induction i using fin3_cases
    · simp
    · simp [mul_comm]
    · simp
  rw [su3HIII_def, hdiag]; refine su3_diag_comb _ _ _ _ _ ?_ ?_ ?_
  · push_cast; field_simp [sqrt3_ne_zero_C]; rw [sqrt3_sq_C]; ring
  · push_cast; field_simp [sqrt3_ne_zero_C]; rw [sqrt3_sq_C]; ring
  · push_cast; field_simp [sqrt3_ne_zero_C]

/-- Explicit diagonal matrix form of `su3HIIIPerp` (`L813`): `Matrix.diagonal ![1, 0, -1]`. -/
theorem su3HIIIPerp_eq_diagonal :
    su3HIIIPerp = Matrix.diagonal ![1, 0, -1] := by
  have hne : (Real.sqrt 3 : ℂ) ≠ 0 := sqrt3_ne_zero_C
  rw [su3HIIIPerp_def]
  refine su3_diag_comb _ _ _ _ _ ?_ ?_ ?_
  · push_cast; field_simp [hne]; norm_num
  · push_cast; field_simp [hne]; ring
  · push_cast; field_simp [hne]

/-- True diagonal matrix form of `su3HIIIPerpPP` (`L842` repaired):
`Matrix.diagonal ![0, -1, 1]`. -/
theorem su3HIIIPerpPP_eq_diagonal :
    su3HIIIPerpPP = Matrix.diagonal ![0, -1, 1] := by
  have hne : (Real.sqrt 3 : ℂ) ≠ 0 := sqrt3_ne_zero_C
  rw [su3HIIIPerpPP_def, su3HIII_eq_diagonal, su3HIIIPerp_eq_diagonal, smul_diagonal_C,
    smul_diagonal_C, Matrix.diagonal_add, smul_diagonal_C]
  congr 1; ext i; induction i using fin3_cases
  · change (-(1 / 2 : ℝ) : ℂ) * ((Real.sqrt 3 : ℂ) *
      (((Real.sqrt 3 : ℝ) : ℂ)⁻¹ * (-1)) + 1) = 0; push_cast; field_simp [hne]; ring
  · change (-(1 / 2 : ℝ) : ℂ) * ((Real.sqrt 3 : ℂ) *
      (((Real.sqrt 3 : ℝ) : ℂ)⁻¹ * 2) + 0) = -1; push_cast; field_simp [hne]; norm_num
  · change (-(1 / 2 : ℝ) : ℂ) * ((Real.sqrt 3 : ℂ) *
      (((Real.sqrt 3 : ℝ) : ℂ)⁻¹ * (-1)) + (-1)) = 1; push_cast; field_simp [hne]; ring

/-- True diagonal matrix form of `su3HIIIPP` (`L850` repaired):
`Matrix.diagonal ![-1, -1, 2]`. -/
theorem su3HIIIPP_eq_diagonal :
    su3HIIIPP = Matrix.diagonal ![-1, -1, 2] := by
  have hne : (Real.sqrt 3 : ℂ) ≠ 0 := sqrt3_ne_zero_C
  rw [su3HIIIPP_def, su3HIII_eq_diagonal, su3HIIIPerp_eq_diagonal, smul_diagonal_C,
    smul_diagonal_C, smul_diagonal_C, Matrix.diagonal_sub, smul_diagonal_C]
  congr 1; ext i; induction i using fin3_cases
  · change ((1 / 2 : ℝ) : ℂ) * ((-(3 : ℂ)) * 1 - (Real.sqrt 3 : ℂ) *
      (((Real.sqrt 3 : ℝ) : ℂ)⁻¹ * (-1))) = -1; push_cast; field_simp [hne]; ring
  · change ((1 / 2 : ℝ) : ℂ) * ((-(3 : ℂ)) * 0 - (Real.sqrt 3 : ℂ) *
      (((Real.sqrt 3 : ℝ) : ℂ)⁻¹ * 2)) = -1; push_cast; field_simp [hne]; norm_num
  · change ((1 / 2 : ℝ) : ℂ) * ((-(3 : ℂ)) * (-1) - (Real.sqrt 3 : ℂ) *
      (((Real.sqrt 3 : ℝ) : ℂ)⁻¹ * (-1))) = 2; push_cast; field_simp [hne]; ring

@[simp] theorem su3HIII_conjTranspose : su3HIIIᴴ = su3HIII := by
  rw [su3HIII_eq_diagonal, Matrix.conjTranspose_smul, sqrt3_inv_conj, Matrix.diagonal_conjTranspose]
  ext i j; induction i using fin3_cases <;> induction j using fin3_cases <;> simp

@[simp] theorem su3HIIIPerp_conjTranspose : su3HIIIPerpᴴ = su3HIIIPerp := by
  rw [su3HIIIPerp_eq_diagonal, Matrix.diagonal_conjTranspose]
  ext i j; induction i using fin3_cases <;> induction j using fin3_cases <;> simp

@[simp] theorem trace_su3HIII : Matrix.trace su3HIII = 0 := by
  rw [su3HIII_eq_diagonal, Matrix.trace_smul, Matrix.trace_diagonal]
  simp [Fin.sum_univ_three]; norm_num

@[simp] theorem trace_su3HIIIPerp : Matrix.trace su3HIIIPerp = 0 := by
  rw [su3HIIIPerp_eq_diagonal, Matrix.trace_diagonal]; simp [Fin.sum_univ_three]

theorem I_smul_su3HIII_mem_su : I • su3HIII ∈ LieAlgebra.Unitary.su (Fin 3) :=
  smul_I_mem_su_of_hermitian_traceless su3HIII_conjTranspose trace_su3HIII

theorem neg_I_smul_su3HIII_mem_su : (-I) • su3HIII ∈ LieAlgebra.Unitary.su (Fin 3) := by
  rw [neg_smul]; exact (LieAlgebra.Unitary.su (Fin 3)).neg_mem I_smul_su3HIII_mem_su

theorem I_smul_su3HIIIPerp_mem_su : I • su3HIIIPerp ∈ LieAlgebra.Unitary.su (Fin 3) :=
  smul_I_mem_su_of_hermitian_traceless su3HIIIPerp_conjTranspose trace_su3HIIIPerp

theorem neg_I_smul_su3HIIIPerp_mem_su : (-I) • su3HIIIPerp ∈ LieAlgebra.Unitary.su (Fin 3) := by
  rw [neg_smul]; exact (LieAlgebra.Unitary.su (Fin 3)).neg_mem I_smul_su3HIIIPerp_mem_su

/-- Inverse change of basis expressing `su3Lam 2` (`λ₃`) via `su3HIII`, `su3HIIIPerp` (`L817`). -/
theorem su3Lam_two_eq_HIII :
    su3Lam 2 = (-(Real.sqrt 3 / 2 : ℝ) : ℂ) • su3HIII + ((1 / 2 : ℝ) : ℂ) • su3HIIIPerp := by
  rw [su3HIII_def, su3HIIIPerp_def]
  have hc2 : (-(Real.sqrt 3 / 2 : ℝ) : ℂ) ^ 2 + ((1 / 2 : ℝ) : ℂ) ^ 2 = 1 := by
    push_cast; ring_nf; rw [sqrt3_sq_C]; norm_num
  have hc7 : (-(Real.sqrt 3 / 2 : ℝ) : ℂ) * ((1 / 2 : ℝ) : ℂ) +
      ((1 / 2 : ℝ) : ℂ) * ((Real.sqrt 3 / 2 : ℝ) : ℂ) = 0 := by push_cast; ring
  calc su3Lam 2 = (1 : ℂ) • su3Lam 2 + (0 : ℂ) • su3Lam 7 := by simp
    _ = _ := by rw [← hc2, ← hc7, sq]; module

/-- Inverse change of basis expressing `su3Lam 7` (`λ₈`) via `su3HIII`, `su3HIIIPerp` (`L817`). -/
theorem su3Lam_seven_eq_HIII :
    su3Lam 7 = ((1 / 2 : ℝ) : ℂ) • su3HIII + ((Real.sqrt 3 / 2 : ℝ) : ℂ) • su3HIIIPerp := by
  rw [su3HIII_def, su3HIIIPerp_def]
  have hc2 : ((1 / 2 : ℝ) : ℂ) * (-(Real.sqrt 3 / 2 : ℝ) : ℂ) +
      ((Real.sqrt 3 / 2 : ℝ) : ℂ) * ((1 / 2 : ℝ) : ℂ) = 0 := by push_cast; ring
  have hc7 : ((1 / 2 : ℝ) : ℂ) ^ 2 + ((Real.sqrt 3 / 2 : ℝ) : ℂ) ^ 2 = 1 := by
    push_cast; ring_nf; rw [sqrt3_sq_C]; norm_num
  calc su3Lam 7 = (0 : ℂ) • su3Lam 2 + (1 : ℂ) • su3Lam 7 := by simp
    _ = _ := by rw [← hc2, ← hc7, sq]; module

/-- Convenience identity `λ₃ + √3 λ₈ = 2 H_III^⊥` (`L818`). -/
theorem su3Lam_two_add_sqrt3_su3Lam_seven :
    su3Lam 2 + (Real.sqrt 3 : ℂ) • su3Lam 7 = (2 : ℂ) • su3HIIIPerp := by
  rw [su3HIIIPerp_def]
  have hc2 : (2 : ℂ) * ((1 / 2 : ℝ) : ℂ) = 1 := by norm_num
  have hc7 : (2 : ℂ) * ((Real.sqrt 3 / 2 : ℝ) : ℂ) = Real.sqrt 3 := by push_cast; ring
  calc su3Lam 2 + (Real.sqrt 3 : ℂ) • su3Lam 7
      = ((2 : ℂ) * ((1 / 2 : ℝ) : ℂ)) • su3Lam 2 +
          ((2 : ℂ) * ((Real.sqrt 3 / 2 : ℝ) : ℂ)) • su3Lam 7 := by rw [hc2, hc7, one_smul]
    _ = _ := by module

/-- Convenience identity `-λ₃ + √3 λ₈ = √3 H_III + H_III^⊥` (`L818`). -/
theorem neg_su3Lam_two_add_sqrt3_su3Lam_seven :
    -su3Lam 2 + (Real.sqrt 3 : ℂ) • su3Lam 7 = (Real.sqrt 3 : ℂ) • su3HIII + su3HIIIPerp := by
  rw [su3HIII_def, su3HIIIPerp_def]
  have hc2 : (Real.sqrt 3 : ℂ) * (-(Real.sqrt 3 / 2 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) = -1 := by
    push_cast; ring_nf; rw [sqrt3_sq_C]; norm_num
  have hc7 : (Real.sqrt 3 : ℂ) * ((1 / 2 : ℝ) : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) =
      Real.sqrt 3 := by push_cast; ring
  calc -su3Lam 2 + (Real.sqrt 3 : ℂ) • su3Lam 7
      = (-1 : ℂ) • su3Lam 2 + (Real.sqrt 3 : ℂ) • su3Lam 7 := by rw [neg_one_smul]
    _ = _ := by rw [← hc2, ← hc7]; module

theorem traceBilinForm_I_smul_su3HIII_self :
    LieAlgebra.Unitary.traceBilinForm (Fin 3) (I • su3HIII) (I • su3HIII) = 2 := by
  rw [LieAlgebra.Unitary.traceBilinForm_apply, Matrix.conjTranspose_smul, su3HIII_conjTranspose,
    Complex.star_def, Complex.conj_I, Matrix.smul_mul, Matrix.mul_smul, smul_smul, neg_mul,
    Complex.I_mul_I, neg_neg, one_smul, su3HIII_eq_diagonal, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.trace_smul, Matrix.trace_smul, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
  have hc : ((Real.sqrt 3 : ℝ) : ℂ)⁻¹ • (((Real.sqrt 3 : ℝ) : ℂ)⁻¹ •
      ∑ i : Fin 3, (![-1, 2, -1] i * ![-1, 2, -1] i : ℂ)) = 2 := by
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, smul_eq_mul]
    field_simp [sqrt3_ne_zero_C]; rw [sqrt3_sq_C]; norm_num
  rw [hc]; simp

theorem traceBilinForm_I_smul_su3HIIIPerp_self :
    LieAlgebra.Unitary.traceBilinForm (Fin 3) (I • su3HIIIPerp) (I • su3HIIIPerp) = 2 := by
  rw [LieAlgebra.Unitary.traceBilinForm_apply, Matrix.conjTranspose_smul,
    su3HIIIPerp_conjTranspose, Complex.star_def, Complex.conj_I, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul, su3HIIIPerp_eq_diagonal,
    Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
  norm_num [Fin.sum_univ_three]

theorem traceBilinForm_I_smul_su3HIII_HIIIPerp :
    LieAlgebra.Unitary.traceBilinForm (Fin 3) (I • su3HIII) (I • su3HIIIPerp) = 0 := by
  rw [LieAlgebra.Unitary.traceBilinForm_apply, Matrix.conjTranspose_smul, su3HIII_conjTranspose,
    Complex.star_def, Complex.conj_I, Matrix.smul_mul, Matrix.mul_smul, smul_smul, neg_mul,
    Complex.I_mul_I, neg_neg, one_smul, su3HIII_eq_diagonal, su3HIIIPerp_eq_diagonal,
    Matrix.smul_mul, Matrix.trace_smul, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
  simp [Fin.sum_univ_three]

/-! ### 3. Full 64-Entry Table 1 Commutation Relations (L760–L798) -/

/-- The eight generators ordering the rows and columns of Table 1 (`L765`):
`-iλ₁, -iλ₂, -iH_III, -iH_III^⊥, -iλ₄, -iλ₅, -iλ₆, -iλ₇`. -/
noncomputable def su3TableGen (a : Fin 8) : Matrix (Fin 3) (Fin 3) ℂ :=
  if a = 0 then (-I) • su3Lam 0 else if a = 1 then (-I) • su3Lam 1
  else if a = 2 then (-I) • su3HIII else if a = 3 then (-I) • su3HIIIPerp
  else if a = 4 then (-I) • su3Lam 3 else if a = 5 then (-I) • su3Lam 4
  else if a = 6 then (-I) • su3Lam 5 else (-I) • su3Lam 6

/-- Definitional unfolding of `su3TableGen`. -/
theorem su3TableGen_def (a : Fin 8) :
    su3TableGen a =
      if a = 0 then (-I) • su3Lam 0 else if a = 1 then (-I) • su3Lam 1
      else if a = 2 then (-I) • su3HIII else if a = 3 then (-I) • su3HIIIPerp
      else if a = 4 then (-I) • su3Lam 3 else if a = 5 then (-I) • su3Lam 4
      else if a = 6 then (-I) • su3Lam 5 else (-I) • su3Lam 6 := by rfl

@[simp] theorem su3TableGen_zero : su3TableGen 0 = (-I) • su3Lam 0 := by simp [su3TableGen_def]
@[simp] theorem su3TableGen_one : su3TableGen 1 = (-I) • su3Lam 1 := by simp [su3TableGen_def]
@[simp] theorem su3TableGen_two : su3TableGen 2 = (-I) • su3HIII := by simp [su3TableGen_def]
@[simp] theorem su3TableGen_three : su3TableGen 3 = (-I) • su3HIIIPerp := by simp [su3TableGen_def]
@[simp] theorem su3TableGen_four : su3TableGen 4 = (-I) • su3Lam 3 := by simp [su3TableGen_def]
@[simp] theorem su3TableGen_five : su3TableGen 5 = (-I) • su3Lam 4 := by simp [su3TableGen_def]
@[simp] theorem su3TableGen_six : su3TableGen 6 = (-I) • su3Lam 5 := by simp [su3TableGen_def]
@[simp] theorem su3TableGen_seven : su3TableGen 7 = (-I) • su3Lam 6 := by simp [su3TableGen_def]

/-- Every Table 1 generator lies in `LieAlgebra.Unitary.su (Fin 3)`. -/
theorem su3TableGen_mem_su (a : Fin 8) : su3TableGen a ∈ LieAlgebra.Unitary.su (Fin 3) := by
  induction a using fin8_cases <;>
    simp only [su3TableGen_zero, su3TableGen_one, su3TableGen_two, su3TableGen_three,
      su3TableGen_four, su3TableGen_five, su3TableGen_six, su3TableGen_seven]
  case h2 => exact neg_I_smul_su3HIII_mem_su
  case h3 => exact neg_I_smul_su3HIIIPerp_mem_su
  all_goals exact neg_I_smul_su3Lam_mem_su _

private lemma traceBilinForm_I_smul_su3Lam_HIII (k : Fin 8) (hk2 : k ≠ 2) (hk7 : k ≠ 7) :
    LieAlgebra.Unitary.traceBilinForm (Fin 3) (I • su3Lam k) (I • su3HIII) = 0 ∧
    LieAlgebra.Unitary.traceBilinForm (Fin 3) (I • su3Lam k) (I • su3HIIIPerp) = 0 := by
  have hm : ∀ (r : ℝ) (M : Matrix (Fin 3) (Fin 3) ℂ), I • ((r : ℂ) • M) = r • (I • M) :=
    fun r M ↦ by rw [← real_smul_eq_complex_smul_mat, smul_comm]
  have h2 : ∀ r : ℝ,
      LieAlgebra.Unitary.traceBilinForm (Fin 3) (I • su3Lam k) (r • (I • su3Lam 2)) = 0 :=
    fun r ↦ by rw [map_smul, traceBilinForm_I_smul_su3Lam]; simp only [hk2, ↓reduceIte, smul_zero]
  have h7 : ∀ r : ℝ,
      LieAlgebra.Unitary.traceBilinForm (Fin 3) (I • su3Lam k) (r • (I • su3Lam 7)) = 0 :=
    fun r ↦ by rw [map_smul, traceBilinForm_I_smul_su3Lam]; simp only [hk7, ↓reduceIte, smul_zero]
  rw [su3HIII_def, su3HIIIPerp_def, smul_add, smul_add, neg_smul, smul_neg, hm, hm, hm, hm]
  exact ⟨by rw [map_add, map_neg, h2, h7]; norm_num, by rw [map_add, h2, h7]; norm_num⟩

/-- Trace bilinear form orthogonality of the Table 1 generators:
`traceBilinForm (Fin 3) (su3TableGen a) (su3TableGen b) = if a = b then 2 else 0`. -/
theorem traceBilinForm_su3TableGen (a b : Fin 8) :
    LieAlgebra.Unitary.traceBilinForm (Fin 3) (su3TableGen a) (su3TableGen b) =
      if a = b then 2 else 0 := by
  induction a using fin8_cases <;> induction b using fin8_cases <;>
    simp only [su3TableGen_zero, su3TableGen_one, su3TableGen_two, su3TableGen_three,
      su3TableGen_four, su3TableGen_five, su3TableGen_six, su3TableGen_seven,
      neg_smul, map_neg, LinearMap.neg_apply, neg_neg]
  all_goals first
    | exact traceBilinForm_I_smul_su3Lam _ _ | exact traceBilinForm_I_smul_su3HIII_self
    | exact traceBilinForm_I_smul_su3HIIIPerp_self | exact traceBilinForm_I_smul_su3HIII_HIIIPerp
    | (rw [LieAlgebra.Unitary.traceBilinForm_comm]; exact traceBilinForm_I_smul_su3HIII_HIIIPerp)
    | (apply (traceBilinForm_I_smul_su3Lam_HIII _ _ _).1 <;> decide)
    | (apply (traceBilinForm_I_smul_su3Lam_HIII _ _ _).2 <;> decide)
    | (rw [LieAlgebra.Unitary.traceBilinForm_comm];
       apply (traceBilinForm_I_smul_su3Lam_HIII _ _ _).1 <;> decide)
    | (rw [LieAlgebra.Unitary.traceBilinForm_comm];
       apply (traceBilinForm_I_smul_su3Lam_HIII _ _ _).2 <;> decide)

/-- The repaired 64-entry Table 1 matrix (`L760–L798`) giving `⁅su3TableGen a, su3TableGen b⁆`. -/
noncomputable def su3TableEntry (a b : Fin 8) : Matrix (Fin 3) (Fin 3) ℂ :=
  if a = 0 then (if b = 1 then (I * Real.sqrt 3) • su3HIII - I • su3HIIIPerp
    else if b = 2 then (-I * Real.sqrt 3) • su3Lam 1 else if b = 3 then I • su3Lam 1
    else if b = 4 then (-I) • su3Lam 6 else if b = 5 then I • su3Lam 5
    else if b = 6 then (-I) • su3Lam 4 else if b = 7 then I • su3Lam 3 else 0)
  else if a = 1 then (if b = 0 then (-I * Real.sqrt 3) • su3HIII + I • su3HIIIPerp
    else if b = 2 then (I * Real.sqrt 3) • su3Lam 0 else if b = 3 then (-I) • su3Lam 0
    else if b = 4 then (-I) • su3Lam 5 else if b = 5 then (-I) • su3Lam 6
    else if b = 6 then I • su3Lam 3 else if b = 7 then I • su3Lam 4 else 0)
  else if a = 2 then (if b = 0 then (I * Real.sqrt 3) • su3Lam 1
    else if b = 1 then (-I * Real.sqrt 3) • su3Lam 0
    else if b = 6 then (-I * Real.sqrt 3) • su3Lam 6
    else if b = 7 then (I * Real.sqrt 3) • su3Lam 5 else 0)
  else if a = 3 then (if b = 0 then (-I) • su3Lam 1 else if b = 1 then I • su3Lam 0
    else if b = 4 then (-2 * I) • su3Lam 4 else if b = 5 then (2 * I) • su3Lam 3
    else if b = 6 then (-I) • su3Lam 6 else if b = 7 then I • su3Lam 5 else 0)
  else if a = 4 then (if b = 0 then I • su3Lam 6 else if b = 1 then I • su3Lam 5
    else if b = 3 then (2 * I) • su3Lam 4 else if b = 5 then (-2 * I) • su3HIIIPerp
    else if b = 6 then (-I) • su3Lam 1 else if b = 7 then (-I) • su3Lam 0 else 0)
  else if a = 5 then (if b = 0 then (-I) • su3Lam 5 else if b = 1 then I • su3Lam 6
    else if b = 3 then (-2 * I) • su3Lam 3 else if b = 4 then (2 * I) • su3HIIIPerp
    else if b = 6 then I • su3Lam 0 else if b = 7 then (-I) • su3Lam 1 else 0)
  else if a = 6 then (if b = 0 then I • su3Lam 4 else if b = 1 then (-I) • su3Lam 3
    else if b = 2 then (I * Real.sqrt 3) • su3Lam 6 else if b = 3 then I • su3Lam 6
    else if b = 4 then I • su3Lam 1 else if b = 5 then (-I) • su3Lam 0
    else if b = 7 then (-I) • ((Real.sqrt 3 : ℂ) • su3HIII + su3HIIIPerp) else 0)
  else (if b = 0 then (-I) • su3Lam 3 else if b = 1 then (-I) • su3Lam 4
    else if b = 2 then (-I * Real.sqrt 3) • su3Lam 5 else if b = 3 then (-I) • su3Lam 5
    else if b = 4 then I • su3Lam 0 else if b = 5 then I • su3Lam 1
    else if b = 6 then I • ((Real.sqrt 3 : ℂ) • su3HIII + su3HIIIPerp) else 0)

/-- Definitional unfolding of `su3TableEntry`. -/
theorem su3TableEntry_def (a b : Fin 8) :
    su3TableEntry a b =
      if a = 0 then (if b = 1 then (I * Real.sqrt 3) • su3HIII - I • su3HIIIPerp
        else if b = 2 then (-I * Real.sqrt 3) • su3Lam 1 else if b = 3 then I • su3Lam 1
        else if b = 4 then (-I) • su3Lam 6 else if b = 5 then I • su3Lam 5
        else if b = 6 then (-I) • su3Lam 4 else if b = 7 then I • su3Lam 3 else 0)
      else if a = 1 then (if b = 0 then (-I * Real.sqrt 3) • su3HIII + I • su3HIIIPerp
        else if b = 2 then (I * Real.sqrt 3) • su3Lam 0 else if b = 3 then (-I) • su3Lam 0
        else if b = 4 then (-I) • su3Lam 5 else if b = 5 then (-I) • su3Lam 6
        else if b = 6 then I • su3Lam 3 else if b = 7 then I • su3Lam 4 else 0)
      else if a = 2 then (if b = 0 then (I * Real.sqrt 3) • su3Lam 1
        else if b = 1 then (-I * Real.sqrt 3) • su3Lam 0
        else if b = 6 then (-I * Real.sqrt 3) • su3Lam 6
        else if b = 7 then (I * Real.sqrt 3) • su3Lam 5 else 0)
      else if a = 3 then (if b = 0 then (-I) • su3Lam 1 else if b = 1 then I • su3Lam 0
        else if b = 4 then (-2 * I) • su3Lam 4 else if b = 5 then (2 * I) • su3Lam 3
        else if b = 6 then (-I) • su3Lam 6 else if b = 7 then I • su3Lam 5 else 0)
      else if a = 4 then (if b = 0 then I • su3Lam 6 else if b = 1 then I • su3Lam 5
        else if b = 3 then (2 * I) • su3Lam 4 else if b = 5 then (-2 * I) • su3HIIIPerp
        else if b = 6 then (-I) • su3Lam 1 else if b = 7 then (-I) • su3Lam 0 else 0)
      else if a = 5 then (if b = 0 then (-I) • su3Lam 5 else if b = 1 then I • su3Lam 6
        else if b = 3 then (-2 * I) • su3Lam 3 else if b = 4 then (2 * I) • su3HIIIPerp
        else if b = 6 then I • su3Lam 0 else if b = 7 then (-I) • su3Lam 1 else 0)
      else if a = 6 then (if b = 0 then I • su3Lam 4 else if b = 1 then (-I) • su3Lam 3
        else if b = 2 then (I * Real.sqrt 3) • su3Lam 6 else if b = 3 then I • su3Lam 6
        else if b = 4 then I • su3Lam 1 else if b = 5 then (-I) • su3Lam 0
        else if b = 7 then (-I) • ((Real.sqrt 3 : ℂ) • su3HIII + su3HIIIPerp) else 0)
      else (if b = 0 then (-I) • su3Lam 3 else if b = 1 then (-I) • su3Lam 4
        else if b = 2 then (-I * Real.sqrt 3) • su3Lam 5 else if b = 3 then (-I) • su3Lam 5
        else if b = 4 then I • su3Lam 0 else if b = 5 then I • su3Lam 1
        else if b = 6 then I • ((Real.sqrt 3 : ℂ) • su3HIII + su3HIIIPerp) else 0) := by rfl

private lemma bracket_diagonal_left (d : Fin 3 → ℂ) (A : Matrix (Fin 3) (Fin 3) ℂ) :
    ⁅Matrix.diagonal d, A⁆ = Matrix.of fun i j ↦ (d i - d j) * A i j := by
  ext i j; change (Matrix.diagonal d * A - A * Matrix.diagonal d) i j = _
  simp only [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.of_apply]; ring
private lemma diagHIII_val (i : Fin 3) :
    (![-1, 2, -1] : Fin 3 → ℂ) i = if i = 0 then -1 else if i = 1 then 2 else -1 := by
  induction i using fin3_cases <;> simp
private lemma diagHIIIPerp_val (i : Fin 3) :
    (![1, 0, -1] : Fin 3 → ℂ) i = if i = 0 then 1 else if i = 1 then 0 else -1 := by
  induction i using fin3_cases <;> simp
private lemma diagHIII_eq_1 : ((Real.sqrt 3 : ℝ) : ℂ)⁻¹ * (-1 - 2) = I * Real.sqrt 3 * I := by
  field_simp [sqrt3_ne_zero_C]; rw [sqrt3_sq_C, Complex.I_sq]; ring
private lemma diagHIII_eq_2 : ((Real.sqrt 3 : ℝ) : ℂ)⁻¹ * (2 + 1) = -(I * Real.sqrt 3 * I) := by
  field_simp [sqrt3_ne_zero_C]; rw [sqrt3_sq_C, Complex.I_sq]; ring
private lemma diagHIII_eq_3 : -(((Real.sqrt 3 : ℝ) : ℂ)⁻¹ * (-1 - 2) * I) = I * Real.sqrt 3 := by
  field_simp [sqrt3_ne_zero_C]; rw [sqrt3_sq_C]; ring
private lemma diagHIII_eq_4 : ((Real.sqrt 3 : ℝ) : ℂ)⁻¹ * (2 + 1) * I = I * Real.sqrt 3 := by
  field_simp [sqrt3_ne_zero_C]; rw [sqrt3_sq_C]; ring
private lemma diagHIII_eq_5 : -(((Real.sqrt 3 : ℝ) : ℂ)⁻¹ * (2 + 1)) = I * Real.sqrt 3 * I := by
  field_simp [sqrt3_ne_zero_C]; rw [sqrt3_sq_C, Complex.I_sq]; ring
private lemma diagHIII_eq_6 : -(I * (Real.sqrt 3 : ℂ) * I * I) = I * Real.sqrt 3 := by
  rw [mul_assoc, mul_assoc, Complex.I_mul_I, mul_neg_one, mul_neg, neg_neg]
private lemma neg_one_sub_one_C : (-1 - 1 : ℂ) = -2 := by norm_num
private lemma one_add_one_C : (1 + 1 : ℂ) = 2 := by norm_num

private lemma bracket_neg_I_lam0_lam1 :
    ⁅(-I) • su3Lam 0, (-I) • su3Lam 1⁆ = (I * Real.sqrt 3) • su3HIII - I • su3HIIIPerp := by
  have h1 : ⁅(-I) • su3Lam 0, (-I) • su3Lam 1⁆ = (-2 * I) • su3Lam 2 := by
    change ((-I) • su3Lam 0) * ((-I) • su3Lam 1) - ((-I) • su3Lam 1) * ((-I) • su3Lam 0) = _
    ext i j; induction i using fin3_cases <;> induction j using fin3_cases <;>
      simp [Matrix.mul_apply, two_mul, sub_eq_add_neg]
  rw [h1, su3Lam_two_eq_HIII, smul_add, smul_smul, smul_smul]
  have c1 : (-2 * I) * (-(Real.sqrt 3 / 2 : ℝ) : ℂ) = I * Real.sqrt 3 := by push_cast; ring
  have c2 : (-2 * I) * ((1 / 2 : ℝ) : ℂ) = -I := by push_cast; ring
  rw [c1, c2, neg_smul, ← sub_eq_add_neg]

private lemma bracket_neg_I_lam5_lam6 :
    ⁅(-I) • su3Lam 5, (-I) • su3Lam 6⁆ =
      (-I) • ((Real.sqrt 3 : ℂ) • su3HIII + su3HIIIPerp) := by
  have hdiag : (Real.sqrt 3 : ℂ) • su3HIII + su3HIIIPerp = Matrix.diagonal ![0, 2, -2] := by
    rw [su3HIII_eq_diagonal, su3HIIIPerp_eq_diagonal, smul_diagonal_C, smul_diagonal_C,
      Matrix.diagonal_add]
    congr 1; ext i; induction i using fin3_cases
    · dsimp; rw [mul_neg_one, mul_neg, mul_inv_cancel₀ sqrt3_ne_zero_C]; norm_num
    · dsimp; rw [← mul_assoc, mul_inv_cancel₀ sqrt3_ne_zero_C]; norm_num
    · dsimp; rw [mul_neg_one, mul_neg, mul_inv_cancel₀ sqrt3_ne_zero_C]; norm_num
  rw [hdiag]
  change ((-I) • su3Lam 5) * ((-I) • su3Lam 6) - ((-I) • su3Lam 6) * ((-I) • su3Lam 5) = _
  ext i j; induction i using fin3_cases <;> induction j using fin3_cases <;>
    simp [Matrix.mul_apply, Matrix.diagonal, mul_two, sub_eq_add_neg]

private lemma bracket_diag_HIII_lam (k : Fin 8) :
    ⁅(-I) • su3HIII, (-I) • su3Lam k⁆ =
      Matrix.of fun i j ↦ -(((Real.sqrt 3 : ℝ) : ℂ)⁻¹ *
        ((![-1, 2, -1] : Fin 3 → ℂ) i - ![-1, 2, -1] j) * su3Lam k i j) := by
  rw [su3HIII_eq_diagonal, smul_diagonal_C, smul_diagonal_C, bracket_diagonal_left]
  ext i j; simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  ring_nf; rw [Complex.I_sq]; ring

private lemma bracket_diag_HIIIPerp_lam (k : Fin 8) :
    ⁅(-I) • su3HIIIPerp, (-I) • su3Lam k⁆ =
      Matrix.of fun i j ↦ -((![1, 0, -1] : Fin 3 → ℂ) i - ![1, 0, -1] j) * su3Lam k i j := by
  rw [su3HIIIPerp_eq_diagonal, smul_diagonal_C, bracket_diagonal_left]
  ext i j; simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  ring_nf; rw [Complex.I_sq]; ring

private lemma bracket_lam_su3Lam_entry {j k : Fin 8} {c : ℂ} {l : Fin 8}
    (h : ∀ i i' : Fin 3, (((-I) • su3Lam j) * ((-I) • su3Lam k) -
      ((-I) • su3Lam k) * ((-I) • su3Lam j)) i i' = (c • su3Lam l) i i') :
    ⁅(-I) • su3Lam j, (-I) • su3Lam k⁆ = c • su3Lam l := by ext i i'; exact h i i'

private lemma bracket_row0_upper {b : Fin 8} (hb : (0 : Fin 8) < b) :
    ⁅su3TableGen 0, su3TableGen b⁆ = su3TableEntry 0 b := by
  induction b using fin8_cases
  · exact absurd hb (by decide)
  · simpa [su3TableEntry] using bracket_neg_I_lam0_lam1
  · rw [su3TableGen_zero, su3TableGen_two, ← lie_skew, bracket_diag_HIII_lam 0]
    simp only [su3TableEntry, Fin.reduceEq, ↓reduceIte]
    ext i j; induction i using fin3_cases <;> induction j using fin3_cases <;>
      simp [su3Lam_apply, diagHIII_val, diagHIII_eq_1, diagHIII_eq_2]
  · rw [su3TableGen_zero, su3TableGen_three, ← lie_skew, bracket_diag_HIIIPerp_lam 0]
    simp only [su3TableEntry, Fin.reduceEq, ↓reduceIte]
    ext i j; induction i using fin3_cases <;> induction j using fin3_cases <;>
      simp [su3Lam_apply, diagHIIIPerp_val]
  all_goals
    simp only [su3TableGen_zero, su3TableGen_four, su3TableGen_five, su3TableGen_six,
      su3TableGen_seven, su3TableEntry, Fin.reduceEq, ↓reduceIte]
    apply bracket_lam_su3Lam_entry
    intro i j; induction i using fin3_cases <;> induction j using fin3_cases <;>
      simp [Matrix.mul_apply]

private lemma bracket_row1_upper {b : Fin 8} (hb : (1 : Fin 8) < b) :
    ⁅su3TableGen 1, su3TableGen b⁆ = su3TableEntry 1 b := by
  induction b using fin8_cases
  case h0 | h1 => exact absurd hb (by decide)
  · rw [su3TableGen_one, su3TableGen_two, ← lie_skew, bracket_diag_HIII_lam 1]
    simp only [su3TableEntry, Fin.reduceEq, ↓reduceIte]
    ext i j; induction i using fin3_cases <;> induction j using fin3_cases <;>
      simp [su3Lam_apply, diagHIII_val, diagHIII_eq_3, diagHIII_eq_4]
  · rw [su3TableGen_one, su3TableGen_three, ← lie_skew, bracket_diag_HIIIPerp_lam 1]
    simp only [su3TableEntry, Fin.reduceEq, ↓reduceIte]
    ext i j; induction i using fin3_cases <;> induction j using fin3_cases <;>
      simp [su3Lam_apply, diagHIIIPerp_val]
  all_goals
    simp only [su3TableGen_one, su3TableGen_four, su3TableGen_five, su3TableGen_six,
      su3TableGen_seven, su3TableEntry, Fin.reduceEq, ↓reduceIte]
    apply bracket_lam_su3Lam_entry
    intro i j; induction i using fin3_cases <;> induction j using fin3_cases <;>
      simp [Matrix.mul_apply]

private lemma bracket_row2_upper {b : Fin 8} (hb : (2 : Fin 8) < b) :
    ⁅su3TableGen 2, su3TableGen b⁆ = su3TableEntry 2 b := by
  induction b using fin8_cases
  case h0 | h1 | h2 => exact absurd hb (by decide)
  · rw [su3TableGen_two, su3TableGen_three, su3HIII_eq_diagonal, su3HIIIPerp_eq_diagonal,
      smul_diagonal_C, smul_diagonal_C, bracket_diagonal_left]
    simp only [su3TableEntry, Fin.reduceEq, ↓reduceIte]
    ext i j; induction i using fin3_cases <;> induction j using fin3_cases <;> simp
  case h4 | h5 =>
    simp only [su3TableGen_two, su3TableGen_four, su3TableGen_five, su3TableEntry, Fin.reduceEq,
      ↓reduceIte]
    rw [bracket_diag_HIII_lam]
    ext i j; induction i using fin3_cases <;> induction j using fin3_cases <;>
      simp [su3Lam_apply, diagHIII_val]
  all_goals
    simp only [su3TableGen_two, su3TableGen_six, su3TableGen_seven, su3TableEntry, Fin.reduceEq,
      ↓reduceIte]
    rw [bracket_diag_HIII_lam]
    ext i j; induction i using fin3_cases <;> induction j using fin3_cases <;>
      simp [su3Lam_apply, diagHIII_val, diagHIII_eq_1, diagHIII_eq_4, diagHIII_eq_5, diagHIII_eq_6]

private lemma bracket_row3_upper {b : Fin 8} (hb : (3 : Fin 8) < b) :
    ⁅su3TableGen 3, su3TableGen b⁆ = su3TableEntry 3 b := by
  induction b using fin8_cases
  case h0 | h1 | h2 | h3 => exact absurd hb (by decide)
  all_goals
    simp only [su3TableGen_three, su3TableGen_four, su3TableGen_five, su3TableGen_six,
      su3TableGen_seven, su3TableEntry, Fin.reduceEq, ↓reduceIte]
    rw [bracket_diag_HIIIPerp_lam]
    ext i j; induction i using fin3_cases <;> induction j using fin3_cases <;>
      simp [su3Lam_apply, diagHIIIPerp_val, mul_assoc, neg_one_sub_one_C, one_add_one_C]

private lemma bracket_row4_upper {b : Fin 8} (hb : (4 : Fin 8) < b) :
    ⁅su3TableGen 4, su3TableGen b⁆ = su3TableEntry 4 b := by
  induction b using fin8_cases
  case h0 | h1 | h2 | h3 | h4 => exact absurd hb (by decide)
  · simp only [su3TableGen_four, su3TableGen_five, su3TableEntry, Fin.reduceEq, ↓reduceIte]
    change ((-I) • su3Lam 3) * ((-I) • su3Lam 4) - ((-I) • su3Lam 4) * ((-I) • su3Lam 3) = _
    rw [su3HIIIPerp_eq_diagonal]
    ext i j; induction i using fin3_cases <;> induction j using fin3_cases <;>
      simp [Matrix.mul_apply, Matrix.diagonal, two_mul, sub_eq_add_neg]
  all_goals
    simp only [su3TableGen_four, su3TableGen_six, su3TableGen_seven, su3TableEntry,
      Fin.reduceEq, ↓reduceIte]
    apply bracket_lam_su3Lam_entry
    intro i j; induction i using fin3_cases <;> induction j using fin3_cases <;>
      simp [Matrix.mul_apply]

private lemma bracket_su3TableGen_upper {a b : Fin 8} (hab : a < b) :
    ⁅su3TableGen a, su3TableGen b⁆ = su3TableEntry a b := by
  induction a using fin8_cases
  · exact bracket_row0_upper hab
  · exact bracket_row1_upper hab
  · exact bracket_row2_upper hab
  · exact bracket_row3_upper hab
  · exact bracket_row4_upper hab
  · induction b using fin8_cases
    case h0 | h1 | h2 | h3 | h4 | h5 => exact absurd hab (by decide)
    all_goals
      simp only [su3TableGen_five, su3TableGen_six, su3TableGen_seven, su3TableEntry,
        Fin.reduceEq, ↓reduceIte]
      apply bracket_lam_su3Lam_entry
      intro i j; induction i using fin3_cases <;> induction j using fin3_cases <;>
        simp [Matrix.mul_apply]
  · induction b using fin8_cases
    case h7 => simpa [su3TableEntry] using bracket_neg_I_lam5_lam6
    all_goals exact absurd hab (by decide)
  · exact absurd hab (Fin.not_lt.mpr (Fin.le_last b))

private lemma su3TableEntry_diag (a : Fin 8) : su3TableEntry a a = 0 := by
  induction a using fin8_cases <;> simp [su3TableEntry]

private lemma su3TableEntry_skew_upper {a b : Fin 8} (hab : a < b) :
    su3TableEntry a b = -su3TableEntry b a := by
  induction a using fin8_cases
  · induction b using fin8_cases
    · exact absurd hab (by decide)
    · simp only [su3TableEntry, Fin.reduceEq, ↓reduceIte]; module
    all_goals simp only [su3TableEntry, Fin.reduceEq, ↓reduceIte, neg_smul, neg_mul, neg_neg]
  · induction b using fin8_cases
    case h0 | h1 => exact absurd hab (by decide)
    all_goals simp only [su3TableEntry, Fin.reduceEq, ↓reduceIte, neg_smul, neg_mul, neg_neg]
  · induction b using fin8_cases
    case h0 | h1 | h2 => exact absurd hab (by decide)
    case h3 | h4 | h5 => simp only [su3TableEntry, Fin.reduceEq, ↓reduceIte, neg_zero]
    all_goals simp only [su3TableEntry, Fin.reduceEq, ↓reduceIte, neg_smul, neg_mul, neg_neg]
  · induction b using fin8_cases
    case h0 | h1 | h2 | h3 => exact absurd hab (by decide)
    all_goals simp only [su3TableEntry, Fin.reduceEq, ↓reduceIte, neg_smul, neg_mul, neg_neg]
  · induction b using fin8_cases
    case h0 | h1 | h2 | h3 | h4 => exact absurd hab (by decide)
    all_goals simp only [su3TableEntry, Fin.reduceEq, ↓reduceIte, neg_smul, neg_mul]
  · induction b using fin8_cases
    case h0 | h1 | h2 | h3 | h4 | h5 => exact absurd hab (by decide)
    all_goals simp only [su3TableEntry, Fin.reduceEq, ↓reduceIte, neg_smul, neg_neg]
  · induction b using fin8_cases
    case h7 => simp only [su3TableEntry, Fin.reduceEq, ↓reduceIte, neg_smul]
    all_goals exact absurd hab (by decide)
  · exact absurd hab (Fin.not_lt.mpr (Fin.le_last b))

/-- **Full repaired 64-entry Table 1 (`L760–L798`)**: every pairwise commutator of the
basis generators `su3TableGen a`, `su3TableGen b` equals `su3TableEntry a b`. -/
theorem bracket_su3TableGen (a b : Fin 8) :
    ⁅su3TableGen a, su3TableGen b⁆ = su3TableEntry a b := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · exact bracket_su3TableGen_upper hab
  · rw [lie_self, su3TableEntry_diag]
  · rw [← lie_skew, bracket_su3TableGen_upper hba, su3TableEntry_skew_upper hba, neg_neg]

/-- Bracket identities with `I • su3Lam`: `⁅I • A, I • B⁆ = ⁅(-I) • A, (-I) • B⁆`. -/
theorem bracket_I_smul_eq_neg_I_smul (A B : Matrix (Fin 3) (Fin 3) ℂ) :
    ⁅I • A, I • B⁆ = ⁅(-I) • A, (-I) • B⁆ := by
  change (I • A) * (I • B) - (I • B) * (I • A) =
    ((-I) • A) * ((-I) • B) - ((-I) • B) * ((-I) • A)
  simp only [neg_smul, neg_mul, mul_neg, neg_neg]

/-- **Root-space commutators with `iλ₅` (`L1225–L1232`, repaired)**:
`[iλ₅, iλ₁] = -iλ₆`, `[iλ₅, iλ₆] = iλ₁`, `[iλ₅, iλ₂] = iλ₇`, `[iλ₅, iλ₇] = -iλ₂`,
`[iλ₅, iλ₄] = 2i H_III^⊥`, and `[iλ₅, iλ₃] = -iλ₄`. -/
theorem bracket_I_smul_su3Lam_root :
    ⁅I • su3Lam 4, I • su3Lam 0⁆ = (-I) • su3Lam 5 ∧
    ⁅I • su3Lam 4, I • su3Lam 5⁆ = I • su3Lam 0 ∧
    ⁅I • su3Lam 4, I • su3Lam 1⁆ = I • su3Lam 6 ∧
    ⁅I • su3Lam 4, I • su3Lam 6⁆ = (-I) • su3Lam 1 ∧
    ⁅I • su3Lam 4, I • su3Lam 3⁆ = (2 * I) • su3HIIIPerp ∧
    ⁅I • su3Lam 4, I • su3Lam 2⁆ = (-I) • su3Lam 3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [bracket_I_smul_eq_neg_I_smul, ← su3TableGen_five, ← su3TableGen_zero,
      bracket_su3TableGen, su3TableEntry_def]; simp only [Fin.reduceEq, ↓reduceIte]
  · rw [bracket_I_smul_eq_neg_I_smul, ← su3TableGen_five, ← su3TableGen_six,
      bracket_su3TableGen, su3TableEntry_def]; simp only [Fin.reduceEq, ↓reduceIte]
  · rw [bracket_I_smul_eq_neg_I_smul, ← su3TableGen_five, ← su3TableGen_one,
      bracket_su3TableGen, su3TableEntry_def]; simp only [Fin.reduceEq, ↓reduceIte]
  · rw [bracket_I_smul_eq_neg_I_smul, ← su3TableGen_five, ← su3TableGen_seven,
      bracket_su3TableGen, su3TableEntry_def]; simp only [Fin.reduceEq, ↓reduceIte]
  · rw [bracket_I_smul_eq_neg_I_smul, ← su3TableGen_five, ← su3TableGen_four,
      bracket_su3TableGen, su3TableEntry_def]; simp only [Fin.reduceEq, ↓reduceIte]
  · rw [bracket_I_smul_eq_neg_I_smul]
    change ((-I) • su3Lam 4) * ((-I) • su3Lam 2) - ((-I) • su3Lam 2) * ((-I) • su3Lam 4) = _
    ext i j; induction i using fin3_cases <;> induction j using fin3_cases <;>
      simp [Matrix.mul_apply]

end Papers.arxiv_2404_02358
