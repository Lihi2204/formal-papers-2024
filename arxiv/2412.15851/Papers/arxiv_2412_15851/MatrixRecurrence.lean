module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bartosz Sobolewski, "On the behavior of
   binary block-counting functions under addition", arXiv:2412.15851 (v1),
   https://arxiv.org/abs/2412.15851. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2412_15851.Defs

import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Transition Matrices, Determinant Formula, and Snake Matrix Products

Matrix-recurrence algebra for Bartosz Sobolewski, *On the behavior of binary block-counting
functions under addition* (`arXiv:2412.15851v1`), under standard Lean axioms: unit-circle
exponential `expI` and row-sum norms `vecInfNorm`/`matInfNorm`; transition matrices
`charMatA`/`charMatB`/`charMatC` and constant real matrices `realMatA`/`realMatB`/`realMatC`;
bit-reversal permutation `bitRevPerm` and exact determinant of `I - C_1(θ)`; and snake matrix
products `snakeProd` and uniform powers `A^h`.

## Main declarations

- `Papers.«arxiv-2412.15851».expI`, `Papers.«arxiv-2412.15851».vecInfNorm`,
  `Papers.«arxiv-2412.15851».matInfNorm`, `Papers.«arxiv-2412.15851».matInfNorm_mul_le`,
  `Papers.«arxiv-2412.15851».matInfNorm_listProd_le`, `Papers.«arxiv-2412.15851».StateIdx`
- `Papers.«arxiv-2412.15851».charMatA`, `Papers.«arxiv-2412.15851».charMatB`,
  `Papers.«arxiv-2412.15851».charMatC`, `Papers.«arxiv-2412.15851».realMatA`,
  `Papers.«arxiv-2412.15851».realMatB`, `Papers.«arxiv-2412.15851».realMatC`
- `Papers.«arxiv-2412.15851».bitRevPerm`, `Papers.«arxiv-2412.15851».det_one_sub_charMatC_one`,
  `Papers.«arxiv-2412.15851».det_one_sub_charMatC_one_ne_zero`,
  `Papers.«arxiv-2412.15851».isUnit_one_sub_charMatC_one`,
  `Papers.«arxiv-2412.15851».isUnit_one_sub_realMatC`
- `Papers.«arxiv-2412.15851».snakeFactor`, `Papers.«arxiv-2412.15851».snakeProd`,
  `Papers.«arxiv-2412.15851».snakeProd_apply`, `Papers.«arxiv-2412.15851».snakeProd_apply_of_le`,
  `Papers.«arxiv-2412.15851».realMatA_pow_apply`

## Source correspondence

`Block_counting.tex` (`arXiv:2412.15851v1`):
- Section 2 (`\label{sec:notation}`, lines 263–267): `expI`, `vecInfNorm`, `matInfNorm`.
- Section 4.2 (`\label{subsec:recurrence}`, `\eqref{eq:gamma_rec}`, lines 857–980): `charMatA`,
  `charMatB`, `charMatC`, `realMatA`, `realMatB`, `realMatC`, `matInfNorm_charMatA`.
- Section 4.2 (`\label{prop:char_fun_rec}`, lines 949–959): `bitRevPerm`,
  `det_one_sub_charMatC_one`, `det_one_sub_charMatC_one_ne_zero`, `isUnit_one_sub_charMatC_one`.
- Section 4.2 (`\label{lem:snake_matrix_product}`, Lemma 4.7, lines 1087–1112): `snakeFactor`,
  `snakeProd`, `snakeProd_apply`, `snakeProd_apply_of_le`, `realMatA_pow_apply`.
-/

@[expose] public section

namespace Papers.arxiv_2412_15851

open scoped NNReal Matrix

/-! ### 1. Complex exponential shorthand and row-sum infinity norms -/

/-- Unit-circle complex exponential shorthand `e(θ) = exp(i θ)`. -/
noncomputable def expI (θ : ℝ) : ℂ := Complex.exp (Complex.I * (θ : ℂ))
theorem expI_def (θ : ℝ) : expI θ = Complex.exp (Complex.I * (θ : ℂ)) := rfl
@[simp, grind =] theorem expI_zero : expI 0 = 1 := by simp [expI_def]
@[simp, grind =] theorem norm_expI (θ : ℝ) : ‖expI θ‖ = 1 := Complex.norm_exp_I_mul_ofReal θ
@[simp, grind =] theorem nnnorm_expI (θ : ℝ) : ‖expI θ‖₊ = 1 := Complex.nnNorm_exp_I_mul_ofReal θ
/-- Addition law `e(θ₁ + θ₂) = e(θ₁) e(θ₂)`. -/
theorem expI_add (θ₁ θ₂ : ℝ) : expI (θ₁ + θ₂) = expI θ₁ * expI θ₂ := by
  rw [expI_def, expI_def, expI_def, Complex.ofReal_add, mul_add, Complex.exp_add]
/-- Negation law `e(-θ) = e(θ)⁻¹`. -/
theorem expI_neg (θ : ℝ) : expI (-θ) = (expI θ)⁻¹ := by
  rw [expI_def, expI_def, Complex.ofReal_neg, mul_neg, Complex.exp_neg]
/-- Integer-multiple power law `e(k θ) = e(θ)^k`. -/
theorem expI_int_mul (k : ℤ) (θ : ℝ) : expI ((k : ℝ) * θ) = (expI θ) ^ k := by
  rw [expI_def, expI_def, Complex.ofReal_mul, Complex.ofReal_intCast,
    show Complex.I * ((k : ℂ) * (θ : ℂ)) = (k : ℂ) * (Complex.I * (θ : ℂ)) by ring,
    Complex.exp_int_mul]
/-- Full-turn identity `e(2π) = 1`. -/
@[simp, grind =] theorem expI_two_pi : expI (2 * Real.pi) = 1 := by
  rw [expI_def, Complex.ofReal_mul, Complex.ofReal_ofNat, mul_comm, Complex.exp_two_pi_mul_I]
/-- Periodicity at integer multiples of `2π`: `e(2π k) = 1`. -/
theorem expI_int_mul_two_pi (k : ℤ) : expI ((k : ℝ) * (2 * Real.pi)) = 1 := by
  rw [expI_int_mul, expI_two_pi, one_zpow]
/-- Evaluation at integer multiples of `π`: `e(k π) = (-1)^k`. -/
theorem expI_int_mul_pi (k : ℤ) : expI ((k : ℝ) * Real.pi) = (-1 : ℂ) ^ k := by
  rw [expI_int_mul, expI_def, mul_comm, Complex.exp_pi_mul_I]

/-- Vector `ℓ^∞` norm `max_j ‖v_j‖` on finite-index vectors. -/
noncomputable def vecInfNorm {m : Type*} [Fintype m] {E : Type*} [SeminormedAddCommGroup E]
    (v : m → E) : ℝ := NNReal.toReal (Finset.univ.sup fun j : m ↦ ‖v j‖₊)
/-- Matrix row-sum `ℓ^∞` operator norm `max_j ∑_k ‖M_{j,k}‖`. -/
noncomputable def matInfNorm {m n : Type*} [Fintype m] [Fintype n] {E : Type*}
    [SeminormedAddCommGroup E] (M : Matrix m n E) : ℝ :=
  NNReal.toReal (Finset.univ.sup fun j : m ↦ ∑ k : n, ‖M j k‖₊)

section InfNorm
variable {l m n : Type*} [Fintype l] [Fintype m] [Fintype n]

theorem vecInfNorm_def {E : Type*} [SeminormedAddCommGroup E] (v : m → E) :
    vecInfNorm v = NNReal.toReal (Finset.univ.sup fun j : m ↦ ‖v j‖₊) := rfl
theorem matInfNorm_def {E : Type*} [SeminormedAddCommGroup E] (M : Matrix m n E) :
    matInfNorm M = NNReal.toReal (Finset.univ.sup fun j : m ↦ ∑ k : n, ‖M j k‖₊) := rfl
/-- Nonnegativity of `vecInfNorm`. -/
theorem vecInfNorm_nonneg {E : Type*} [SeminormedAddCommGroup E] (v : m → E) : 0 ≤ vecInfNorm v :=
  NNReal.coe_nonneg _
/-- Nonnegativity of `matInfNorm`. -/
theorem matInfNorm_nonneg {E : Type*} [SeminormedAddCommGroup E] (M : Matrix m n E) :
    0 ≤ matInfNorm M := NNReal.coe_nonneg _
@[simp, grind =] theorem vecInfNorm_zero {E : Type*} [SeminormedAddCommGroup E] :
    vecInfNorm (0 : m → E) = 0 := by simp [vecInfNorm_def]
@[simp, grind =] theorem matInfNorm_zero {E : Type*} [SeminormedAddCommGroup E] :
    matInfNorm (0 : Matrix m n E) = 0 := by simp [matInfNorm_def]

/-- Every component norm is bounded by `vecInfNorm`. -/
theorem norm_le_vecInfNorm {E : Type*} [SeminormedAddCommGroup E] (v : m → E) (j : m) :
    ‖v j‖ ≤ vecInfNorm v := by
  rw [vecInfNorm_def]; exact_mod_cast Finset.le_sup (f := fun i : m ↦ ‖v i‖₊) (Finset.mem_univ j)
theorem vecInfNorm_le_iff {E : Type*} [SeminormedAddCommGroup E] {v : m → E} {B : ℝ}
    (hB : 0 ≤ B) : vecInfNorm v ≤ B ↔ ∀ j : m, ‖v j‖ ≤ B := by
  let B₀ : ℝ≥0 := ⟨B, hB⟩
  rw [vecInfNorm_def, show B = NNReal.toReal B₀ from rfl, NNReal.coe_le_coe, Finset.sup_le_iff]
  simp only [Finset.mem_univ, forall_true_left, ← NNReal.coe_le_coe, coe_nnNorm]
/-- On a nonempty index type, `vecInfNorm v` equals the `Finset.sup'` maximum of `‖v j‖`. -/
theorem vecInfNorm_eq_sup'_norm {E : Type*} [SeminormedAddCommGroup E] [Nonempty m] (v : m → E) :
    vecInfNorm v = Finset.univ.sup' Finset.univ_nonempty (fun j ↦ ‖v j‖) := by
  obtain ⟨j₀⟩ := ‹Nonempty m›
  have hS : 0 ≤ Finset.univ.sup' Finset.univ_nonempty (fun j ↦ ‖v j‖) :=
    (norm_nonneg (v j₀)).trans (Finset.le_sup' (fun j ↦ ‖v j‖) (Finset.mem_univ j₀))
  refine le_antisymm ?_ (Finset.sup'_le _ _ fun j _ ↦ norm_le_vecInfNorm v j)
  exact (vecInfNorm_le_iff hS).mpr fun j ↦ Finset.le_sup' (fun i ↦ ‖v i‖) (Finset.mem_univ j)

/-- Every absolute row sum is bounded by `matInfNorm`. -/
theorem rowSum_le_matInfNorm {E : Type*} [SeminormedAddCommGroup E] (M : Matrix m n E) (j : m) :
    (∑ k : n, ‖M j k‖) ≤ matInfNorm M := by
  have hcast : (∑ k : n, ‖M j k‖) = NNReal.toReal (∑ k : n, ‖M j k‖₊) := by push_cast; rfl
  rw [hcast, matInfNorm_def, NNReal.coe_le_coe]
  exact Finset.le_sup (f := fun i : m ↦ ∑ k : n, ‖M i k‖₊) (Finset.mem_univ j)
theorem matInfNorm_le_iff {E : Type*} [SeminormedAddCommGroup E] {M : Matrix m n E} {B : ℝ}
    (hB : 0 ≤ B) : matInfNorm M ≤ B ↔ ∀ j : m, (∑ k : n, ‖M j k‖) ≤ B := by
  let B₀ : ℝ≥0 := ⟨B, hB⟩
  have hcast : ∀ j : m, (∑ k : n, ‖M j k‖) = NNReal.toReal (∑ k : n, ‖M j k‖₊) := fun j ↦ by
    push_cast; rfl
  simp_rw [hcast]
  rw [matInfNorm_def, show B = NNReal.toReal B₀ from rfl, NNReal.coe_le_coe, Finset.sup_le_iff]
  simp only [Finset.mem_univ, forall_true_left, NNReal.coe_le_coe]
/-- On a nonempty row-index type, `matInfNorm M` equals `max_j ∑_k ‖M j k‖`. -/
theorem matInfNorm_eq_sup'_rowSum {E : Type*} [SeminormedAddCommGroup E] [Nonempty m]
    (M : Matrix m n E) :
    matInfNorm M = Finset.univ.sup' Finset.univ_nonempty (fun j ↦ ∑ k : n, ‖M j k‖) := by
  obtain ⟨j₀⟩ := ‹Nonempty m›
  have hS : 0 ≤ Finset.univ.sup' Finset.univ_nonempty (fun j ↦ ∑ k : n, ‖M j k‖) :=
    (Finset.sum_nonneg fun k _ ↦ norm_nonneg _).trans
      (Finset.le_sup' (fun j ↦ ∑ k : n, ‖M j k‖) (Finset.mem_univ j₀))
  refine le_antisymm ?_ (Finset.sup'_le _ _ fun j _ ↦ rowSum_le_matInfNorm M j)
  exact (matInfNorm_le_iff hS).mpr fun j ↦
    Finset.le_sup' (fun i ↦ ∑ k : n, ‖M i k‖) (Finset.mem_univ j)

/-- Triangle inequality for `vecInfNorm`. -/
theorem vecInfNorm_add_le {E : Type*} [SeminormedAddCommGroup E] (u v : m → E) :
    vecInfNorm (u + v) ≤ vecInfNorm u + vecInfNorm v := by
  rw [vecInfNorm_le_iff (add_nonneg (vecInfNorm_nonneg u) (vecInfNorm_nonneg v))]
  exact fun j ↦ (norm_add_le (u j) (v j)).trans
    (add_le_add (norm_le_vecInfNorm u j) (norm_le_vecInfNorm v j))
/-- Triangle inequality for `matInfNorm`. -/
theorem matInfNorm_add_le {E : Type*} [SeminormedAddCommGroup E] (M N : Matrix m n E) :
    matInfNorm (M + N) ≤ matInfNorm M + matInfNorm N := by
  rw [matInfNorm_le_iff (add_nonneg (matInfNorm_nonneg M) (matInfNorm_nonneg N))]
  exact fun j ↦ (Finset.sum_le_sum fun k _ ↦ norm_add_le (M j k) (N j k)).trans <| by
    rw [Finset.sum_add_distrib]
    exact add_le_add (rowSum_le_matInfNorm M j) (rowSum_le_matInfNorm N j)
/-- Finite-sum triangle inequality for `vecInfNorm`. -/
theorem vecInfNorm_sum_le {ι E : Type*} [SeminormedAddCommGroup E] (s : Finset ι)
    (f : ι → m → E) : vecInfNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, vecInfNorm (f i) := by
  rw [vecInfNorm_le_iff (Finset.sum_nonneg fun i _ ↦ vecInfNorm_nonneg (f i))]
  intro j; rw [Finset.sum_apply]
  exact (norm_sum_le s (fun i ↦ f i j)).trans
    (Finset.sum_le_sum fun i _ ↦ norm_le_vecInfNorm (f i) j)

/-- Matrix-vector submultiplicativity `‖M v‖_∞ ≤ ‖M‖_∞ ‖v‖_∞`. -/
theorem vecInfNorm_mulVec_le {R : Type*} [SeminormedRing R] (M : Matrix m n R) (v : n → R) :
    vecInfNorm (M *ᵥ v) ≤ matInfNorm M * vecInfNorm v := by
  rw [vecInfNorm_le_iff (mul_nonneg (matInfNorm_nonneg M) (vecInfNorm_nonneg v))]
  intro j; rw [Matrix.mulVec, dotProduct]
  calc ‖∑ k : n, M j k * v k‖
      ≤ ∑ k : n, ‖M j k‖ * vecInfNorm v := (norm_sum_le _ _).trans <| Finset.sum_le_sum fun k _ ↦
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (norm_le_vecInfNorm v k) (norm_nonneg _))
    _ = (∑ k : n, ‖M j k‖) * vecInfNorm v := (Finset.sum_mul _ _ _).symm
    _ ≤ matInfNorm M * vecInfNorm v :=
        mul_le_mul_of_nonneg_right (rowSum_le_matInfNorm M j) (vecInfNorm_nonneg v)
/-- Submultiplicativity `‖M N‖_∞ ≤ ‖M‖_∞ ‖N‖_∞` of the row-sum matrix norm. -/
theorem matInfNorm_mul_le {R : Type*} [SeminormedRing R] (M : Matrix l m R) (N : Matrix m n R) :
    matInfNorm (M * N) ≤ matInfNorm M * matInfNorm N := by
  rw [matInfNorm_le_iff (mul_nonneg (matInfNorm_nonneg M) (matInfNorm_nonneg N))]
  intro i
  calc ∑ k : n, ‖(M * N) i k‖
      ≤ ∑ k : n, ∑ j : m, ‖M i j‖ * ‖N j k‖ := Finset.sum_le_sum fun k _ ↦ by
        rw [Matrix.mul_apply]
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ norm_mul_le _ _)
    _ = ∑ j : m, ‖M i j‖ * (∑ k : n, ‖N j k‖) := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm
    _ ≤ ∑ j : m, ‖M i j‖ * matInfNorm N := Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_left (rowSum_le_matInfNorm N j) (norm_nonneg _)
    _ = (∑ j : m, ‖M i j‖) * matInfNorm N := (Finset.sum_mul _ _ _).symm
    _ ≤ matInfNorm M * matInfNorm N :=
        mul_le_mul_of_nonneg_right (rowSum_le_matInfNorm M i) (matInfNorm_nonneg N)
/-- Submultiplicativity of `matInfNorm` across arbitrary finite list products of square matrices. -/
theorem matInfNorm_listProd_le [DecidableEq m] {R : Type*} [SeminormedRing R] [NormOneClass R]
    (L : List (Matrix m m R)) : matInfNorm L.prod ≤ (L.map matInfNorm).prod := by
  induction L with
  | nil =>
    rw [List.prod_nil, List.map_nil, List.prod_nil, matInfNorm_le_iff zero_le_one]
    intro j; simp [Matrix.one_apply, apply_ite norm]
  | cons M L ih =>
    rw [List.prod_cons, List.map_cons, List.prod_cons]
    exact (matInfNorm_mul_le M L.prod).trans (mul_le_mul_of_nonneg_left ih (matInfNorm_nonneg M))
end InfNorm

/-! ### 2. Coefficient matrices `A_t(θ)`, `B_t(θ)`, `C_t(θ)` and constant matrices `A`, `B`, `C` -/

/-- Index type `Fin (2 ^ (|w| - 1))` for residue states modulo `2 ^ (|w| - 1)`. -/
abbrev StateIdx (w : List Bool) : Type := Fin (2 ^ (w.length - 1))
/-- Half-shift bound `⌊j / 2⌋ < 2 ^ (|w| - 1)` for any state index `j`. -/
theorem div_two_lt_two_pow_pred {w : List Bool} (j : StateIdx w) :
    j.1 / 2 < 2 ^ (w.length - 1) := Nat.div_lt_of_lt_mul (by have := j.2; omega)
/-- Upper half-shift bound `⌊j / 2⌋ + 2 ^ (|w| - 2) < 2 ^ (|w| - 1)` when `2 ≤ |w|`. -/
theorem div_two_add_two_pow_sub_two_lt {w : List Bool} (hw : 2 ≤ w.length) (j : StateIdx w) :
    j.1 / 2 + 2 ^ (w.length - 2) < 2 ^ (w.length - 1) := by
  have hpow : 2 ^ (w.length - 1) = 2 * 2 ^ (w.length - 2) := by
    rw [mul_comm, ← pow_succ, show w.length - 2 + 1 = w.length - 1 by omega]
  have hj : j.1 < 2 * 2 ^ (w.length - 2) := hpow ▸ j.2; omega

/-- Complex `2^(|w|-1) × 2^(|w|-1)` transition matrix `A_t(θ)`. -/
noncomputable def charMatA (w : List Bool) (t : ℕ) (θ : ℝ) : Matrix (StateIdx w) (StateIdx w) ℂ :=
  Matrix.of fun j k ↦
    (if k.1 = j.1 / 2 then (1 / 2 : ℂ) * expI ((stepPhi w t j.1 : ℝ) * θ) else 0) +
    (if k.1 = j.1 / 2 + 2 ^ (w.length - 2) then
      (1 / 2 : ℂ) * expI ((stepPhi w t (j.1 + 2 ^ (w.length - 1)) : ℝ) * θ) else 0)
/-- Even-row component `B_t(θ)` of `charMatA w t θ`. -/
noncomputable def charMatB (w : List Bool) (t : ℕ) (θ : ℝ) : Matrix (StateIdx w) (StateIdx w) ℂ :=
  Matrix.of fun j k ↦ if j.1 % 2 = 0 then charMatA w t θ j k else 0
/-- Odd-row component `C_t(θ)` of `charMatA w t θ`. -/
noncomputable def charMatC (w : List Bool) (t : ℕ) (θ : ℝ) : Matrix (StateIdx w) (StateIdx w) ℂ :=
  Matrix.of fun j k ↦ if j.1 % 2 = 1 then charMatA w t θ j k else 0
/-- Constant real matrix `A = A_t(0)` with `1 / 2` at columns `⌊j/2⌋` and `⌊j/2⌋ + 2^(|w|-2)`. -/
noncomputable def realMatA (w : List Bool) : Matrix (StateIdx w) (StateIdx w) ℝ :=
  Matrix.of fun j k ↦ (if k.1 = j.1 / 2 then (1 / 2 : ℝ) else 0) +
    (if k.1 = j.1 / 2 + 2 ^ (w.length - 2) then (1 / 2 : ℝ) else 0)
/-- Constant real even-row matrix `B = B_t(0)`. -/
noncomputable def realMatB (w : List Bool) : Matrix (StateIdx w) (StateIdx w) ℝ :=
  Matrix.of fun j k ↦ if j.1 % 2 = 0 then realMatA w j k else 0
/-- Constant real odd-row matrix `C = C_t(0)`. -/
noncomputable def realMatC (w : List Bool) : Matrix (StateIdx w) (StateIdx w) ℝ :=
  Matrix.of fun j k ↦ if j.1 % 2 = 1 then realMatA w j k else 0

theorem charMatA_def (w : List Bool) (t : ℕ) (θ : ℝ) (j k : StateIdx w) :
    charMatA w t θ j k =
      (if k.1 = j.1 / 2 then (1 / 2 : ℂ) * expI ((stepPhi w t j.1 : ℝ) * θ) else 0) +
      (if k.1 = j.1 / 2 + 2 ^ (w.length - 2) then
        (1 / 2 : ℂ) * expI ((stepPhi w t (j.1 + 2 ^ (w.length - 1)) : ℝ) * θ) else 0) := rfl
theorem charMatB_def (w : List Bool) (t : ℕ) (θ : ℝ) (j k : StateIdx w) :
    charMatB w t θ j k = if j.1 % 2 = 0 then charMatA w t θ j k else 0 := rfl
theorem charMatC_def (w : List Bool) (t : ℕ) (θ : ℝ) (j k : StateIdx w) :
    charMatC w t θ j k = if j.1 % 2 = 1 then charMatA w t θ j k else 0 := rfl
theorem realMatA_def (w : List Bool) (j k : StateIdx w) :
    realMatA w j k = (if k.1 = j.1 / 2 then (1 / 2 : ℝ) else 0) +
      (if k.1 = j.1 / 2 + 2 ^ (w.length - 2) then (1 / 2 : ℝ) else 0) := rfl
theorem realMatB_def (w : List Bool) (j k : StateIdx w) :
    realMatB w j k = if j.1 % 2 = 0 then realMatA w j k else 0 := rfl
theorem realMatC_def (w : List Bool) (j k : StateIdx w) :
    realMatC w j k = if j.1 % 2 = 1 then realMatA w j k else 0 := rfl

theorem charMatA_apply_div_two (w : List Bool) (t : ℕ) (θ : ℝ) (j k : StateIdx w)
    (hk : k.1 = j.1 / 2) : charMatA w t θ j k = (1 / 2 : ℂ) * expI ((stepPhi w t j.1 : ℝ) * θ) := by
  simp [charMatA_def, hk]
theorem charMatA_apply_div_two_add (w : List Bool) (t : ℕ) (θ : ℝ) (j k : StateIdx w)
    (hk : k.1 = j.1 / 2 + 2 ^ (w.length - 2)) : charMatA w t θ j k =
      (1 / 2 : ℂ) * expI ((stepPhi w t (j.1 + 2 ^ (w.length - 1)) : ℝ) * θ) := by
  simp [charMatA_def, hk]
theorem charMatA_apply_of_ne (w : List Bool) (t : ℕ) (θ : ℝ) (j k : StateIdx w)
    (hk1 : k.1 ≠ j.1 / 2) (hk2 : k.1 ≠ j.1 / 2 + 2 ^ (w.length - 2)) :
    charMatA w t θ j k = 0 := by simp [charMatA_def, hk1, hk2]

/-- Explicit action of `charMatA w t θ` on a state vector when `2 ≤ |w|`. -/
theorem charMatA_mulVec_apply {w : List Bool} (hw : 2 ≤ w.length) (t : ℕ) (θ : ℝ)
    (v : StateIdx w → ℂ) (j : StateIdx w) :
    (charMatA w t θ *ᵥ v) j =
      (1 / 2 : ℂ) * expI ((stepPhi w t j.1 : ℝ) * θ) * v ⟨j.1 / 2, div_two_lt_two_pow_pred j⟩ +
      (1 / 2 : ℂ) * expI ((stepPhi w t (j.1 + 2 ^ (w.length - 1)) : ℝ) * θ) *
        v ⟨j.1 / 2 + 2 ^ (w.length - 2), div_two_add_two_pow_sub_two_lt hw j⟩ := by
  rw [Matrix.mulVec, dotProduct]; simp_rw [charMatA_def, add_mul]; rw [Finset.sum_add_distrib]
  set k₁ : StateIdx w := ⟨j.1 / 2, div_two_lt_two_pow_pred j⟩
  set k₂ : StateIdx w := ⟨j.1 / 2 + 2 ^ (w.length - 2), div_two_add_two_pow_sub_two_lt hw j⟩
  congr 1
  · rw [Finset.sum_eq_single k₁]
    · simp [k₁]
    · intro k _ hk; simp [show k.1 ≠ j.1 / 2 from fun h ↦ hk (Fin.ext h)]
    · intro h; exact absurd (Finset.mem_univ k₁) h
  · rw [Finset.sum_eq_single k₂]
    · simp [k₂]
    · intro k _ hk; simp [show k.1 ≠ j.1 / 2 + 2 ^ (w.length - 2) from fun h ↦ hk (Fin.ext h)]
    · intro h; exact absurd (Finset.mem_univ k₂) h

theorem charMatB_mulVec_apply (w : List Bool) (t : ℕ) (θ : ℝ) (v : StateIdx w → ℂ)
    (j : StateIdx w) :
    (charMatB w t θ *ᵥ v) j = if j.1 % 2 = 0 then (charMatA w t θ *ᵥ v) j else 0 := by
  rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
  split_ifs with hj <;> simp [charMatB_def, hj]
theorem charMatC_mulVec_apply (w : List Bool) (t : ℕ) (θ : ℝ) (v : StateIdx w → ℂ)
    (j : StateIdx w) :
    (charMatC w t θ *ᵥ v) j = if j.1 % 2 = 1 then (charMatA w t θ *ᵥ v) j else 0 := by
  rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
  split_ifs with hj <;> simp [charMatC_def, hj]

@[simp, grind =] theorem charMatA_zero (w : List Bool) (t : ℕ) :
    charMatA w t 0 = (realMatA w).map Complex.ofReal := by
  ext j k; simp [charMatA_def, realMatA_def, apply_ite Complex.ofReal]
@[simp, grind =] theorem charMatB_zero (w : List Bool) (t : ℕ) :
    charMatB w t 0 = (realMatB w).map Complex.ofReal := by
  ext j k; simp [charMatB_def, realMatB_def, apply_ite Complex.ofReal]
@[simp, grind =] theorem charMatC_zero (w : List Bool) (t : ℕ) :
    charMatC w t 0 = (realMatC w).map Complex.ofReal := by
  ext j k; simp [charMatC_def, realMatC_def, apply_ite Complex.ofReal]

/-- Decomposition `A_t(θ) = B_t(θ) + C_t(θ)` into even and odd rows. -/
theorem charMatA_eq_add (w : List Bool) (t : ℕ) (θ : ℝ) :
    charMatA w t θ = charMatB w t θ + charMatC w t θ := by
  ext j k; rw [Matrix.add_apply, charMatB_def, charMatC_def]
  rcases Nat.mod_two_eq_zero_or_one j.1 with hj | hj <;> simp [hj]
/-- Decomposition `A = B + C` of the constant real matrices. -/
theorem realMatA_eq_add (w : List Bool) : realMatA w = realMatB w + realMatC w := by
  ext j k; rw [Matrix.add_apply, realMatB_def, realMatC_def]
  rcases Nat.mod_two_eq_zero_or_one j.1 with hj | hj <;> simp [hj]

/-- Periodicity `A_{t + 2^|w|}(θ) = A_t(θ)`. -/
theorem charMatA_periodic (w : List Bool) (t : ℕ) (θ : ℝ) :
    charMatA w (t + 2 ^ w.length) θ = charMatA w t θ := by
  ext j k; simp [charMatA_def, stepPhi_periodic_t]
/-- Periodicity `B_{t + 2^|w|}(θ) = B_t(θ)`. -/
theorem charMatB_periodic (w : List Bool) (t : ℕ) (θ : ℝ) :
    charMatB w (t + 2 ^ w.length) θ = charMatB w t θ := by
  ext j k; simp [charMatB_def, charMatA_periodic]
/-- Periodicity `C_{t + 2^|w|}(θ) = C_t(θ)`. -/
theorem charMatC_periodic (w : List Bool) (t : ℕ) (θ : ℝ) :
    charMatC w (t + 2 ^ w.length) θ = charMatC w t θ := by
  ext j k; simp [charMatC_def, charMatA_periodic]

/-- Whenever `2 ^ |w| ∣ t`, `charMatA w t θ` collapses to the constant real matrix `A`. -/
theorem charMatA_of_dvd {w : List Bool} {t : ℕ} (ht : 2 ^ w.length ∣ t) (θ : ℝ) :
    charMatA w t θ = (realMatA w).map Complex.ofReal := by
  ext j k; simp [charMatA_def, realMatA_def, stepPhi_zero_of_dvd ht, apply_ite Complex.ofReal]
/-- Whenever `2 ^ |w| ∣ t`, `charMatB w t θ` collapses to `B`. -/
theorem charMatB_of_dvd {w : List Bool} {t : ℕ} (ht : 2 ^ w.length ∣ t) (θ : ℝ) :
    charMatB w t θ = (realMatB w).map Complex.ofReal := by
  ext j k; simp [charMatB_def, realMatB_def, charMatA_of_dvd ht θ, apply_ite Complex.ofReal]
/-- Whenever `2 ^ |w| ∣ t`, `charMatC w t θ` collapses to `C`. -/
theorem charMatC_of_dvd {w : List Bool} {t : ℕ} (ht : 2 ^ w.length ∣ t) (θ : ℝ) :
    charMatC w t θ = (realMatC w).map Complex.ofReal := by
  ext j k; simp [charMatC_def, realMatC_def, charMatA_of_dvd ht θ, apply_ite Complex.ofReal]

private lemma rowSum_norm_charMatA {w : List Bool} (hw : 2 ≤ w.length) (t : ℕ) (θ : ℝ)
    (j : StateIdx w) : (∑ k : StateIdx w, ‖charMatA w t θ j k‖) = 1 := by
  set k₁ : StateIdx w := ⟨j.1 / 2, div_two_lt_two_pow_pred j⟩
  set k₂ : StateIdx w := ⟨j.1 / 2 + 2 ^ (w.length - 2), div_two_add_two_pow_sub_two_lt hw j⟩
  have hk_ne : k₁ ≠ k₂ := by
    intro h; have hval := congrArg Fin.val h
    have := Nat.one_le_two_pow (n := w.length - 2); dsimp [k₁, k₂] at hval; omega
  rw [← Finset.sum_subset (Finset.subset_univ {k₁, k₂})]
  · rw [Finset.sum_pair hk_ne, charMatA_apply_div_two w t θ j k₁ rfl,
      charMatA_apply_div_two_add w t θ j k₂ rfl]
    simp only [norm_mul, norm_div, norm_one, Complex.norm_ofNat, norm_expI, mul_one]; norm_num
  · intro k _ hk; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    rw [charMatA_apply_of_ne w t θ j k (fun h ↦ hk.1 (Fin.ext h)) (fun h ↦ hk.2 (Fin.ext h)),
      norm_zero]
private lemma matInfNorm_map_ofReal {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ) :
    matInfNorm (M.map Complex.ofReal) = matInfNorm M := by simp [matInfNorm_def]

/-- For `2 ≤ |w|`, every matrix `A_t(θ)` has row-sum infinity norm `1`. -/
@[simp, grind =] theorem matInfNorm_charMatA {w : List Bool} (hw : 2 ≤ w.length) (t : ℕ) (θ : ℝ) :
    matInfNorm (charMatA w t θ) = 1 := by
  rw [matInfNorm_eq_sup'_rowSum]; simp [rowSum_norm_charMatA hw t θ]
@[simp, grind =] theorem matInfNorm_charMatB {w : List Bool} (hw : 2 ≤ w.length) (t : ℕ) (θ : ℝ) :
    matInfNorm (charMatB w t θ) = 1 := by
  refine le_antisymm ((matInfNorm_le_iff zero_le_one).mpr fun j ↦ ?_) ?_
  · by_cases hj : j.1 % 2 = 0 <;> simp [charMatB_def, hj, rowSum_norm_charMatA hw t θ j]
  · let j₀ : StateIdx w := ⟨0, Nat.two_pow_pos _⟩
    have hj₀ : (∑ k : StateIdx w, ‖charMatB w t θ j₀ k‖) = 1 := by
      simpa [charMatB_def, j₀] using rowSum_norm_charMatA hw t θ j₀
    exact hj₀ ▸ rowSum_le_matInfNorm (charMatB w t θ) j₀
@[simp, grind =] theorem matInfNorm_charMatC {w : List Bool} (hw : 2 ≤ w.length) (t : ℕ) (θ : ℝ) :
    matInfNorm (charMatC w t θ) = 1 := by
  refine le_antisymm ((matInfNorm_le_iff zero_le_one).mpr fun j ↦ ?_) ?_
  · by_cases hj : j.1 % 2 = 1 <;> simp [charMatC_def, hj, rowSum_norm_charMatA hw t θ j]
  · let j₁ : StateIdx w := ⟨1, Nat.one_lt_two_pow (by omega)⟩
    have hj₁ : (∑ k : StateIdx w, ‖charMatC w t θ j₁ k‖) = 1 := by
      simpa [charMatC_def, j₁] using rowSum_norm_charMatA hw t θ j₁
    exact hj₁ ▸ rowSum_le_matInfNorm (charMatC w t θ) j₁
/-- Mixing any even-row matrix `B_{t₁}(θ)` with any odd-row matrix `C_{t₂}(θ)` yields row-sum
infinity norm `1` when `2 ≤ |w|`. -/
@[simp, grind =]
theorem matInfNorm_charMatB_add_charMatC {w : List Bool} (hw : 2 ≤ w.length) (t₁ t₂ : ℕ) (θ : ℝ) :
    matInfNorm (charMatB w t₁ θ + charMatC w t₂ θ) = 1 := by
  rw [matInfNorm_eq_sup'_rowSum]
  have hrow : ∀ j : StateIdx w,
      (∑ k : StateIdx w, ‖charMatB w t₁ θ j k + charMatC w t₂ θ j k‖) = 1 := fun j ↦ by
    rcases Nat.mod_two_eq_zero_or_one j.1 with hj | hj
    · simpa [charMatB_def, charMatC_def, hj] using rowSum_norm_charMatA hw t₁ θ j
    · simpa [charMatB_def, charMatC_def, hj] using rowSum_norm_charMatA hw t₂ θ j
  simp only [Matrix.add_apply, hrow, Finset.sup'_const]
@[simp, grind =] theorem matInfNorm_realMatA {w : List Bool} (hw : 2 ≤ w.length) :
    matInfNorm (realMatA w) = 1 := by
  rw [← matInfNorm_map_ofReal, ← charMatA_zero w 0, matInfNorm_charMatA hw]
@[simp, grind =] theorem matInfNorm_realMatB {w : List Bool} (hw : 2 ≤ w.length) :
    matInfNorm (realMatB w) = 1 := by
  rw [← matInfNorm_map_ofReal, ← charMatB_zero w 0, matInfNorm_charMatB hw]
@[simp, grind =] theorem matInfNorm_realMatC {w : List Bool} (hw : 2 ≤ w.length) :
    matInfNorm (realMatC w) = 1 := by
  rw [← matInfNorm_map_ofReal, ← charMatC_zero w 0, matInfNorm_charMatC hw]

/-! ### 3. Bit-reversal permutation and determinant of `I - C_1(θ)` -/

private lemma wordOfNat_add {a b x y : ℕ} (hx : x < 2 ^ a) (hy : y < 2 ^ b) :
    wordOfNat (a + b) (2 ^ b * x + y) = wordOfNat a x ++ wordOfNat b y := by
  have hlt : 2 ^ b * x + y < 2 ^ (a + b) := by rw [pow_add]; nlinarith
  rw [← binWordVal_inj_of_length_eq (by simp), binWordVal_wordOfNat_of_lt hlt,
    binWordVal_append, length_wordOfNat, binWordVal_wordOfNat_of_lt hx,
    binWordVal_wordOfNat_of_lt hy]

/-- Bit-reversal permutation on `Fin (2 ^ m)`, sending `[x]_2` to `[x^R]_2`. -/
def bitRevPerm (m : ℕ) : Equiv.Perm (Fin (2 ^ m)) :=
  let f : Fin (2 ^ m) → Fin (2 ^ m) := fun x ↦ ⟨binWordVal (wordOfNat m x.1).reverse,
    by simpa using binWordVal_lt_two_pow (wordOfNat m x.1).reverse⟩
  have hinv : Function.LeftInverse f f := fun x ↦ by
    ext1; dsimp only [f]
    have hlen : (wordOfNat m x.1).reverse.length = m := by simp
    have h1 : wordOfNat m (binWordVal (wordOfNat m x.1).reverse) = (wordOfNat m x.1).reverse := by
      simpa [hlen] using wordOfNat_binWordVal (wordOfNat m x.1).reverse
    rw [h1, List.reverse_reverse, binWordVal_wordOfNat_of_lt x.2]
  { toFun := f, invFun := f, left_inv := hinv, right_inv := hinv }
@[simp, grind =] theorem bitRevPerm_apply_val (m : ℕ) (x : Fin (2 ^ m)) :
    (bitRevPerm m x).1 = binWordVal (wordOfNat m x.1).reverse := rfl
@[simp, grind =] theorem bitRevPerm_symm (m : ℕ) : (bitRevPerm m).symm = bitRevPerm m := rfl

private lemma charMatC_support_bitRev {w : List Bool} (hw : 2 ≤ w.length) {t : ℕ} {θ : ℝ}
    {j' k' : StateIdx w} (hne : charMatC w t θ j' k' ≠ 0) :
    (bitRevPerm (w.length - 1) k').1 ≤ (bitRevPerm (w.length - 1) j').1 ∧
      ((bitRevPerm (w.length - 1) k').1 = (bitRevPerm (w.length - 1) j').1 →
        (bitRevPerm (w.length - 1) j').1 = 2 ^ (w.length - 1) - 1) := by
  set r := w.length - 2; set jv := j'.1; set kv := k'.1
  have hm : w.length - 1 = r + 1 := by omega
  have hm' : w.length - 1 = 1 + r := by omega
  rw [charMatC_def] at hne
  have hj_odd : jv % 2 = 1 := by by_contra h; exact hne (by simp [jv, h])
  have hk_or : kv = jv / 2 ∨ kv = jv / 2 + 2 ^ r := by
    by_contra h; push Not at h
    exact hne (by simp [jv, hj_odd, charMatA_apply_of_ne w t θ j' k' h.1 h.2])
  have hdiv_lt : jv / 2 < 2 ^ r := by
    have hj_lt : jv < 2 ^ (r + 1) := hm ▸ j'.2; rw [pow_succ] at hj_lt; omega
  set u := wordOfNat r (jv / 2); set V := binWordVal u.reverse
  have hV_lt : V < 2 ^ r := by
    have hlen : u.reverse.length = r := by simp [u]
    simpa only [hlen] using binWordVal_lt_two_pow u.reverse
  have hj_rev : (bitRevPerm (w.length - 1) j').1 = 2 ^ r + V := by
    change binWordVal (wordOfNat (w.length - 1) jv).reverse = 2 ^ r + V
    rw [hm, wordOfNat_succ_right]; simp [hj_odd, u, V, binWordVal_cons]
  rcases hk_or with hk1 | hk2
  · have hk_word : wordOfNat (w.length - 1) kv = false :: u := by
      rw [hm', show kv = 2 ^ r * 0 + jv / 2 by omega, wordOfNat_add (by decide) hdiv_lt]; rfl
    have hk_rev : (bitRevPerm (w.length - 1) k').1 = 2 * V := by
      change binWordVal (wordOfNat (w.length - 1) kv).reverse = 2 * V
      rw [hk_word, List.reverse_cons, binWordVal_append]; simp [V]
    rw [hj_rev, hk_rev]; exact ⟨by omega, fun _ ↦ by omega⟩
  · have hk_word : wordOfNat (w.length - 1) kv = true :: u := by
      rw [hm', show kv = 2 ^ r * 1 + jv / 2 by omega, wordOfNat_add (by decide) hdiv_lt]; rfl
    have hk_rev : (bitRevPerm (w.length - 1) k').1 = 2 * V + 1 := by
      change binWordVal (wordOfNat (w.length - 1) kv).reverse = 2 * V + 1
      rw [hk_word, List.reverse_cons, binWordVal_append]; simp [V]
    rw [hj_rev, hk_rev, hm, pow_succ]; exact ⟨by omega, fun _ ↦ by omega⟩

private lemma bitRevPerm_last (m : ℕ) :
    bitRevPerm m ⟨2 ^ m - 1, Nat.sub_lt (Nat.two_pow_pos m) zero_lt_one⟩ =
      ⟨2 ^ m - 1, Nat.sub_lt (Nat.two_pow_pos m) zero_lt_one⟩ := by
  ext1; rw [bitRevPerm_apply_val]
  have hword : wordOfNat m (2 ^ m - 1) = List.replicate m true := by
    conv_lhs => rw [← binWordVal_replicate_true m]
    simpa using wordOfNat_binWordVal (List.replicate m true)
  rw [hword, List.reverse_replicate, binWordVal_replicate_true]

private lemma stepPhi_one_two_pow_sub_one {w : List Bool} (hw : 2 ≤ w.length) :
    stepPhi w 1 (2 ^ w.length - 1) =
      if w = List.replicate w.length false then 1
      else if w = List.replicate w.length true then -1 else 0 := by
  have hpow : 4 ≤ 2 ^ w.length :=
    le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by omega) hw)
  rw [stepPhi_eq_indicator_sub,
    show (2 ^ w.length - 1 + 1) % 2 ^ w.length = 0 by
      rw [Nat.sub_add_cancel (by omega), Nat.mod_self],
    Nat.mod_eq_of_lt (by omega : 2 ^ w.length - 1 < 2 ^ w.length)]
  have h0_iff : (0 = binWordVal w) ↔ w = List.replicate w.length false := by
    conv_lhs => rw [← binWordVal_replicate_false w.length]
    exact (binWordVal_inj_of_length_eq (by simp)).trans eq_comm
  have h1_iff : (2 ^ w.length - 1 = binWordVal w) ↔ w = List.replicate w.length true := by
    conv_lhs => rw [← binWordVal_replicate_true w.length]
    exact (binWordVal_inj_of_length_eq (by simp)).trans eq_comm
  have hdisj : ¬ (w = List.replicate w.length false ∧ w = List.replicate w.length true) := by
    rintro ⟨hf, ht⟩
    have hv := congrArg binWordVal (hf.symm.trans ht)
    rw [binWordVal_replicate_false, binWordVal_replicate_true] at hv; omega
  rw [if_congr h0_iff rfl rfl, if_congr h1_iff rfl rfl]
  split_ifs with hf ht
  · exact absurd ⟨hf, ht⟩ hdisj
  all_goals norm_num

/-- Closed-form determinant of `I - C_1(θ)` for any pattern `w` of length `≥ 2`. -/
theorem det_one_sub_charMatC_one {w : List Bool} (hw : 2 ≤ w.length) (θ : ℝ) :
    (1 - charMatC w 1 θ).det = (1 / 2 : ℂ) * if w = List.replicate w.length false then 2 - expI θ
      else if w = List.replicate w.length true then 2 - expI (-θ) else 1 := by
  set m := w.length - 1; set e := bitRevPerm m; set M := (1 - charMatC w 1 θ).reindex e e
  have hLower : M.IsLowerTriangular := by
    intro i j hij; have hij_lt : i < j := hij
    have hij_ne : e.symm i ≠ e.symm j := fun h ↦ hij_lt.ne (e.symm.injective h)
    simp only [M, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.sub_apply,
      Matrix.one_apply_ne hij_ne, zero_sub, neg_eq_zero]
    by_contra hne; have hsup := charMatC_support_bitRev hw hne
    rw [e.apply_symm_apply i, e.apply_symm_apply j] at hsup; exact not_le_of_gt hij_lt hsup.1
  rw [← Matrix.det_reindex_self e (1 - charMatC w 1 θ), Matrix.det_of_isLowerTriangular M hLower]
  let iLast : StateIdx w := ⟨2 ^ m - 1, Nat.sub_lt (Nat.two_pow_pos m) zero_lt_one⟩
  rw [Finset.prod_eq_single iLast]
  · have heLast : e.symm iLast = iLast := bitRevPerm_last m
    simp only [M, Matrix.reindex_apply, Matrix.submatrix_apply, heLast, Matrix.sub_apply,
      Matrix.one_apply_eq]
    have hpow_m : 2 ^ m = 2 * 2 ^ (w.length - 2) := by
      rw [mul_comm, ← pow_succ, show w.length - 2 + 1 = m by omega]
    have hpow_w : 2 ^ w.length = 2 * 2 ^ m := by
      rw [mul_comm, ← pow_succ, show m + 1 = w.length by omega]
    have h1 := Nat.one_le_two_pow (n := w.length - 2)
    have hodd : iLast.1 % 2 = 1 := by dsimp [iLast]; omega
    have hk2 : iLast.1 = iLast.1 / 2 + 2 ^ (w.length - 2) := by dsimp [iLast]; omega
    have harg : iLast.1 + 2 ^ (w.length - 1) = 2 ^ w.length - 1 := by dsimp [iLast, m] at *; omega
    rw [charMatC_def]; simp only [hodd, ↓reduceIte]
    rw [charMatA_apply_div_two_add w 1 θ iLast iLast hk2, harg, stepPhi_one_two_pow_sub_one hw]
    split_ifs
    · simp only [Int.cast_one, one_mul]; ring
    · simp only [Int.cast_neg, Int.cast_one, neg_one_mul]; ring
    · simp only [Int.cast_zero, zero_mul, expI_zero]; ring
  · intro i _ hi
    simp only [M, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.sub_apply,
      Matrix.one_apply_eq]
    suffices h0 : charMatC w 1 θ (e.symm i) (e.symm i) = 0 by simp [h0]
    by_contra hne; have hsup := charMatC_support_bitRev hw hne
    rw [e.apply_symm_apply i] at hsup; exact hi (Fin.ext (hsup.2 rfl))
  · intro h; exact absurd (Finset.mem_univ iLast) h

/-- For `2 ≤ |w|` and every `θ : ℝ`, `det(I - C_1(θ)) ≠ 0`. -/
theorem det_one_sub_charMatC_one_ne_zero {w : List Bool} (hw : 2 ≤ w.length) (θ : ℝ) :
    (1 - charMatC w 1 θ).det ≠ 0 := by
  rw [det_one_sub_charMatC_one hw θ]; refine mul_ne_zero (by norm_num) ?_
  have hsub_ne : ∀ φ : ℝ, (2 : ℂ) - expI φ ≠ 0 := fun φ h0 ↦ by
    have hnorm := congrArg (‖·‖) (sub_eq_zero.mp h0).symm
    rw [norm_expI, Complex.norm_ofNat] at hnorm; norm_num at hnorm
  split_ifs
  · exact hsub_ne θ
  · exact hsub_ne (-θ)
  · exact one_ne_zero
/-- For `2 ≤ |w|` and every `θ : ℝ`, the matrix `I - C_1(θ)` is invertible (`IsUnit`). -/
theorem isUnit_one_sub_charMatC_one {w : List Bool} (hw : 2 ≤ w.length) (θ : ℝ) :
    IsUnit (1 - charMatC w 1 θ) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr (det_one_sub_charMatC_one_ne_zero hw θ).isUnit
/-- For `2 ≤ |w|`, the real matrix `I - C` has determinant `1 / 2`. -/
theorem det_one_sub_realMatC {w : List Bool} (hw : 2 ≤ w.length) :
    (1 - realMatC w).det = 1 / 2 := by
  have hmap : Complex.ofRealHom.mapMatrix (1 - realMatC w) = 1 - charMatC w 1 0 := by
    rw [map_sub, map_one, RingHom.mapMatrix_apply, charMatC_zero]; rfl
  have hdet := congrArg Matrix.det hmap
  rw [← RingHom.map_det, det_one_sub_charMatC_one hw 0] at hdet
  have hrhs : ((1 / 2 : ℂ) * if w = List.replicate w.length false then 2 - expI 0
      else if w = List.replicate w.length true then 2 - expI (-0) else 1) = ((1 / 2 : ℝ) : ℂ) := by
    split_ifs <;> simp <;> norm_num
  exact Complex.ofReal_injective (hdet.trans hrhs)
/-- For `2 ≤ |w|`, the real matrix `I - C` is invertible (`IsUnit`). -/
theorem isUnit_one_sub_realMatC {w : List Bool} (hw : 2 ≤ w.length) : IsUnit (1 - realMatC w) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_one_sub_realMatC hw]; norm_num

/-! ### 4. Snake matrix products and powers of `A` -/

/-- Binary matrix selector `τ(false) = B`, `τ(true) = C`. -/
noncomputable def snakeFactor (w : List Bool) (b : Bool) : Matrix (StateIdx w) (StateIdx w) ℝ :=
  if b then realMatC w else realMatB w
/-- Product `τ(ε_0) τ(ε_1) ⋯ τ(ε_{h-1})` of `B` and `C` matrices along a bit word `ε`. -/
noncomputable def snakeProd (w : List Bool) (ε : List Bool) : Matrix (StateIdx w) (StateIdx w) ℝ :=
  (ε.map (snakeFactor w)).prod

@[simp, grind =] theorem snakeFactor_false (w : List Bool) : snakeFactor w false = realMatB w := rfl
@[simp, grind =] theorem snakeFactor_true (w : List Bool) : snakeFactor w true = realMatC w := rfl
@[simp, grind =] theorem snakeProd_nil (w : List Bool) : snakeProd w [] = 1 := rfl
@[grind =] theorem snakeProd_singleton (w : List Bool) (b : Bool) :
    snakeProd w [b] = snakeFactor w b := by simp [snakeProd]
@[simp, grind =] theorem snakeProd_cons (w : List Bool) (b : Bool) (ε : List Bool) :
    snakeProd w (b :: ε) = snakeFactor w b * snakeProd w ε := by simp [snakeProd]
@[simp, grind =] theorem snakeProd_append (w : List Bool) (ε₁ ε₂ : List Bool) :
    snakeProd w (ε₁ ++ ε₂) = snakeProd w ε₁ * snakeProd w ε₂ := by simp [snakeProd]

private lemma snakeFactor_apply {w : List Bool} (hw : 2 ≤ w.length) (b : Bool)
    (j k : StateIdx w) : snakeFactor w b j k =
      if j.1 = (2 * k.1 + b.toNat) % 2 ^ (w.length - 1) then (1 / 2 : ℝ) else 0 := by
  set H := 2 ^ (w.length - 2); set jv := j.1; set kv := k.1
  have hH : 1 ≤ H := Nat.one_le_two_pow
  have hM : 2 ^ (w.length - 1) = 2 * H := by
    rw [mul_comm, ← pow_succ, show w.length - 2 + 1 = w.length - 1 by omega]
  have hj_lt : jv < 2 * H := hM ▸ j.2; have hk_lt : kv < 2 * H := hM ▸ k.2
  have hrealA : realMatA w j k = if kv = jv / 2 ∨ kv = jv / 2 + H then (1 / 2 : ℝ) else 0 := by
    rw [realMatA_def]; by_cases h1 : kv = jv / 2
    · simp [jv, kv, h1, H]
    · by_cases h2 : kv = jv / 2 + H <;> simp [jv, kv, h1, h2, H]
  have hmod_iff : (jv % 2 = b.toNat ∧ (kv = jv / 2 ∨ kv = jv / 2 + H)) ↔
      jv = (2 * kv + b.toNat) % 2 ^ (w.length - 1) := by
    rw [hM]; have hb_lt : b.toNat < 2 := by cases b <;> decide
    by_cases hkH : kv < H
    · rw [Nat.mod_eq_of_lt (show 2 * kv + b.toNat < 2 * H by omega)]; omega
    · rw [show 2 * kv + b.toNat = 2 * H + (2 * (kv - H) + b.toNat) by omega, Nat.add_mod_left,
        Nat.mod_eq_of_lt (show 2 * (kv - H) + b.toNat < 2 * H by omega)]; omega
  cases b
  · simp only [snakeFactor_false, realMatB_def, hrealA, Bool.toNat_false, add_zero, ← ite_and]
    exact if_congr hmod_iff rfl rfl
  · simp only [snakeFactor_true, realMatC_def, hrealA, Bool.toNat_true, ← ite_and]
    exact if_congr hmod_iff rfl rfl

/-- Entrywise closed form for any nonempty product `τ(ε_0) ⋯ τ(ε_{h-1})` when `2 ≤ |w|`. -/
theorem snakeProd_apply {w : List Bool} (hw : 2 ≤ w.length) {ε : List Bool}
    (hε : 1 ≤ ε.length) (j k : StateIdx w) :
    snakeProd w ε j k =
      if j.1 = (2 ^ ε.length * k.1 + binWordVal ε.reverse) % 2 ^ (w.length - 1) then
        (1 : ℝ) / 2 ^ ε.length else 0 := by
  induction ε using List.reverseRecOn generalizing j k with
  | nil => simp at hε
  | append_singleton ε' b ih =>
    rcases eq_or_ne ε' [] with rfl | hne
    · simpa [one_div] using snakeFactor_apply hw b j k
    · have hε' : 1 ≤ ε'.length := List.length_pos_iff_ne_nil.mpr hne
      rw [snakeProd_append, snakeProd_singleton, Matrix.mul_apply]
      set M := 2 ^ (w.length - 1)
      let r₀ : StateIdx w := ⟨(2 * k.1 + b.toNat) % M, Nat.mod_lt _ (Nat.two_pow_pos _)⟩
      rw [Finset.sum_eq_single r₀]
      · have hfac : snakeFactor w b r₀ k = 1 / 2 := by
          rw [snakeFactor_apply hw b r₀ k]; simp [r₀, M]
        rw [hfac, ih hε' j r₀]
        have hmod : (2 ^ ε'.length * r₀.1 + binWordVal ε'.reverse) % M =
            (2 ^ (ε' ++ [b]).length * k.1 + binWordVal (ε' ++ [b]).reverse) % M := by
          dsimp [r₀]
          rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod,
            List.length_append, List.length_singleton, List.reverse_append,
            List.reverse_singleton, List.singleton_append, binWordVal_cons, List.length_reverse]
          congr 1; ring
        rw [hmod]; split_ifs
        · rw [List.length_append, List.length_singleton, pow_succ]; ring
        · ring
      · intro r _ hr
        rw [snakeFactor_apply hw b r k]; simp [M, show r.1 ≠ (2 * k.1 + b.toNat) % M from
          fun h ↦ hr (Fin.ext h)]
      · intro h; exact absurd (Finset.mem_univ r₀) h

/-- When `|w| - 1 ≤ |ε|`, `snakeProd w ε` is supported on the single row
`[(ε.take (|w| - 1))^R]_2` with constant row entries `1 / 2 ^ |ε|`. -/
theorem snakeProd_apply_of_le {w : List Bool} (hw : 2 ≤ w.length) {ε : List Bool}
    (hε : w.length - 1 ≤ ε.length) (j k : StateIdx w) :
    snakeProd w ε j k =
      if j.1 = binWordVal (ε.take (w.length - 1)).reverse then (1 : ℝ) / 2 ^ ε.length else 0 := by
  set m := w.length - 1; rw [snakeProd_apply hw (by omega) j k]
  suffices hmod :
      (2 ^ ε.length * k.1 + binWordVal ε.reverse) % 2 ^ m = binWordVal (ε.take m).reverse by
    rw [hmod]
  obtain ⟨q, hq⟩ := dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 hε) k.1
  have hrev_split : ε.reverse = (ε.drop m).reverse ++ (ε.take m).reverse := by
    conv_lhs => rw [← List.take_append_drop m ε, List.reverse_append]
  have hlen_take : (ε.take m).reverse.length = m := by
    rw [List.length_reverse, List.length_take_of_le hε]
  have hlt_take : binWordVal (ε.take m).reverse < 2 ^ m := by
    simpa only [hlen_take] using binWordVal_lt_two_pow (ε.take m).reverse
  rw [hq, hrev_split, binWordVal_append, hlen_take,
    show 2 ^ m * q + (2 ^ m * binWordVal (ε.drop m).reverse + binWordVal (ε.take m).reverse) =
      2 ^ m * (q + binWordVal (ε.drop m).reverse) + binWordVal (ε.take m).reverse by ring,
    Nat.mul_add_mod, Nat.mod_eq_of_lt hlt_take]

private def finTwoPowAddEquiv (a b : ℕ) : Fin (2 ^ a) × Fin (2 ^ b) ≃ Fin (2 ^ (a + b)) where
  toFun p := ⟨2 ^ b * p.1.1 + p.2.1, by have := p.1.2; have := p.2.2; rw [pow_add]; nlinarith⟩
  invFun x := (⟨x.1 / 2 ^ b, Nat.div_lt_of_lt_mul (by rw [mul_comm, ← pow_add]; exact x.2)⟩,
    ⟨x.1 % 2 ^ b, Nat.mod_lt _ (Nat.two_pow_pos b)⟩)
  left_inv := fun ⟨p1, p2⟩ ↦ by
    ext <;> dsimp only
    · rw [Nat.mul_add_div (Nat.two_pow_pos b), Nat.div_eq_of_lt p2.2, add_zero]
    · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt p2.2]
  right_inv x := by ext; dsimp only; exact Nat.div_add_mod x.1 (2 ^ b)
/-- Binomial-type expansion of `A ^ h` over all length-`h` snake products. -/
theorem realMatA_pow_eq_sum_snakeProd (w : List Bool) (h : ℕ) :
    realMatA w ^ h = ∑ x : Fin (2 ^ h), snakeProd w (wordOfNat h x.1) := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [pow_succ, ih, ← Equiv.sum_comp (finTwoPowAddEquiv h 1), Fintype.sum_prod_type]
    have hsum_two : ∀ y : Fin (2 ^ h),
        (∑ z : Fin (2 ^ 1), snakeProd w (wordOfNat (h + 1) (finTwoPowAddEquiv h 1 (y, z)).1)) =
          snakeProd w (wordOfNat h y.1) * realMatA w := fun y ↦ by
      change (∑ z : Fin 2, snakeProd w (wordOfNat (h + 1) (2 ^ 1 * y.1 + z.1))) = _
      rw [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, wordOfNat_add y.2 (by decide : 0 < 2 ^ 1),
        wordOfNat_add y.2 (by decide : 1 < 2 ^ 1), show wordOfNat 1 0 = [false] by decide,
        show wordOfNat 1 1 = [true] by decide, snakeProd_append, snakeProd_append,
        snakeProd_singleton, snakeProd_singleton, snakeFactor_false, snakeFactor_true, ← mul_add,
        ← realMatA_eq_add]
    simp_rw [hsum_two, ← Finset.sum_mul]
/-- For `h ≥ |w| - 1` (`2 ≤ |w|`), every entry of `A ^ h` equals `1 / 2 ^ (|w| - 1)`. -/
theorem realMatA_pow_apply {w : List Bool} (hw : 2 ≤ w.length) {h : ℕ}
    (hh : w.length - 1 ≤ h) (j k : StateIdx w) :
    (realMatA w ^ h) j k = (1 : ℝ) / 2 ^ (w.length - 1) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hh; let m := w.length - 1
  have hterm : ∀ (y : Fin (2 ^ m)) (z : Fin (2 ^ d)),
      snakeProd w (wordOfNat (m + d) (finTwoPowAddEquiv m d (y, z)).1) j k =
        if bitRevPerm m j = y then (1 : ℝ) / 2 ^ (m + d) else 0 := fun y z ↦ by
    have hword :
        wordOfNat (m + d) (finTwoPowAddEquiv m d (y, z)).1 = wordOfNat m y.1 ++ wordOfNat d z.1 :=
      wordOfNat_add y.2 z.2
    rw [hword, snakeProd_apply_of_le hw (by simp; omega) j k,
      List.take_left' (length_wordOfNat m y.1)]
    simp only [List.length_append, length_wordOfNat]
    refine if_congr ⟨fun hj ↦ ?_, fun h ↦ ?_⟩ rfl rfl
    · have h1 : j = bitRevPerm m y := Fin.ext hj; rw [h1]; exact (bitRevPerm m).symm_apply_apply y
    · subst h; exact congrArg Fin.val ((bitRevPerm m).symm_apply_apply j).symm
  calc (realMatA w ^ (m + d)) j k
      = ∑ y : Fin (2 ^ m), ∑ z : Fin (2 ^ d),
          snakeProd w (wordOfNat (m + d) (finTwoPowAddEquiv m d (y, z)).1) j k := by
        rw [realMatA_pow_eq_sum_snakeProd w (m + d), Matrix.sum_apply,
          ← Equiv.sum_comp (finTwoPowAddEquiv m d), Fintype.sum_prod_type]
    _ = ∑ y : Fin (2 ^ m), ∑ _z : Fin (2 ^ d),
          (if bitRevPerm m j = y then (1 : ℝ) / 2 ^ (m + d) else 0) :=
        Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun z _ ↦ hterm y z
    _ = (1 : ℝ) / 2 ^ m := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        rw [Finset.sum_eq_single (bitRevPerm m j)]
        · simp only [↓reduceIte, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, pow_add]; field_simp
        · intro y _ hy; simp [hy.symm]
        · intro h; exact absurd (Finset.mem_univ (bitRevPerm m j)) h
end Papers.arxiv_2412_15851
