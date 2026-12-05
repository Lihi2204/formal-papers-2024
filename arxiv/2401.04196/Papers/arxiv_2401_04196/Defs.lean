module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergio Blanes, Fernando Casas, Cesáreo
   González, Mechthild Thalhammer, "Symmetric-conjugate splitting methods for evolution
   equations of parabolic type", arXiv:2401.04196, https://arxiv.org/abs/2401.04196v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sergio Blanes, Fernando Casas, Cesáreo González,
and Mechthild Thalhammer, "Symmetric-conjugate splitting methods for evolution equations of
parabolic type", arXiv:2401.04196 (v1), https://arxiv.org/abs/2401.04196v1.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv_2401_04196/README.md.
-/

public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Normed.Algebra.Exponential

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic

/-!
# Operator Splitting Schemes, Commutator Words, and Banach-Space Stability

Core algebraic and analytic definitions and foundational theorems for complex-coefficient operator
splitting methods applied to linear evolution equations $u'(t) = (A + B) u(t)$, formalizing
Section 2 and the commutator-parity foundations of Section 3 of Blanes, Casas, González, and
Thalhammer (arXiv:2401.04196v1).

## Main declarations

- `iteratedCommutator`, `iteratedCommutator_eq_ad_iterate`:
  iterated ring commutators $\mathrm{ad}_A^\ell(B)$ and `(LieAlgebra.ad ℤ R A)^[ℓ]`.
- `LieBracketWord`: formal homogeneous Lie bracket words, basis words `wordE21`,
  `wordE31`, `wordE32`, transpose parity `LieBracketWord.transpose_eval`, and Hermitian BCH
  coefficient parity (`im_eq_zero_of_isHermitian_sum_eval_of_odd`,
  `re_eq_zero_of_isHermitian_sum_eval_of_even`).
- `uniformTimeStep`, `uniformGridPoint`: uniform time grid.
- `SplittingScheme`: $s$-stage complex splitting schemes, structural predicates
  (`IsConsistent`, `IsSymmetricConjugate`, `IsSymmetric`, `HasPositiveRealParts`,
  `HasNonnegRealParts`), even-stage half-range characterizations, evolution operators
  (`stagePrefixOp`, `complexStepOp`, `stepOp`, `exactComplexStepOp`, `exactStepOp`,
  `localErrorOp`), and classical order (`HasClassicalOrderOn`).
- `lieTrotterScheme`, `strangScheme`, `bandraukShenScheme`: elementary schemes and double-jump
  Strang composition.
- `splittingStabilityConst`, `telescopic_error_eq`, `norm_globalError_le`,
  `exists_globalError_bound_of_hasClassicalOrderOn`: Banach-space stability, telescopic error
  identity, sharp global error bound, and global $O(h^p)$ convergence.
- `not_unshifted_globalError_bound_neg_initial`: concrete counterexample showing that the
  unshifted prefactor $e^{C t_n}$ fails on negative time intervals $t_0 < T < 0$.

## Source correspondence

- Iterated commutators (Section 2, lines 185–193): `iteratedCommutator`,
  `iteratedCommutator_eq_ad_iterate`.
- Grid and splitting recurrence `\label{eq:Method}`,
  `\label{eq:Consistency}` (Section 2, lines 198–242): `uniformTimeStep`, `uniformGridPoint`,
  `SplittingScheme`, `SplittingScheme.IsConsistent`, `SplittingScheme.stepOp`.
- Symmetric-conjugate and symmetric classes `\label{eq:SCSplitting}`, `\label{eq:SSplitting}`
  (Section 2, lines 246–280): `SplittingScheme.IsSymmetricConjugate`,
  `SplittingScheme.IsSymmetric`, `SplittingScheme.HasPositiveRealParts`,
  `SplittingScheme.isSymmetricConjugate_even_iff`, `SplittingScheme.isSymmetric_even_iff`.
- Elementary schemes `\label{eq:Strang}` (Section 2, lines 284–321):
  `lieTrotterScheme`, `strangScheme`, `bandraukShenScheme`,
  `bandraukShenScheme_complexStepOp_eq_strang_comp`.
- Stability, telescopic identity, and global $O(h^p)$ bound (Section 2, lines 470–505):
  `splittingStabilityConst`, `norm_exactStepOp_le`, `SplittingScheme.norm_stepOp_le`,
  `telescopic_error_eq`, `norm_globalError_le`, `exists_globalError_bound_of_hasClassicalOrderOn`.
- Lie bracket words and Hermitian coefficient parity (Section 3, lines 608–658):
  `LieBracketWord`, `LieBracketWord.transpose_eval`,
  `im_eq_zero_of_isHermitian_sum_eval_of_odd`, `re_eq_zero_of_isHermitian_sum_eval_of_even`.

## Formalization Notes

- In arXiv:2401.04196v1, Section 2, p. 8 (`CCParabolic.tex`, line 502), the global error bound
  from the telescopic sum is written with exponential prefactor $e^{C t_n}$ instead of the
  elapsed-time factor $e^{C (t_n - t_0)} = e^{C n h}$. When $t_0 \ge 0$, $e^{C (t_n - t_0)} \le
  e^{C t_n}$ holds (`norm_globalError_uniformGrid_le_of_nonneg`); on intervals with
  $t_0 < T < 0$, $e^{C t_n}$ can be strictly smaller than $1$ and the unshifted bound fails
  (`not_unshifted_globalError_bound_neg_initial`).
-/

@[expose] public section

open scoped Matrix Topology BigOperators Nat
open Asymptotics Filter

namespace Papers.arxiv_2401_04196

/-! ### 1. Iterated Commutators and Homogeneous Lie Bracket Words -/

section IteratedCommutator
variable {R : Type*} [Ring R]

/-- Recursive iterated ring commutator $\mathrm{ad}_A^\ell(B)$. -/
def iteratedCommutator (A : R) : ℕ → R → R
  | 0, B => B
  | ℓ + 1, B => A * iteratedCommutator A ℓ B - iteratedCommutator A ℓ B * A

lemma iteratedCommutator_def (A : R) (ℓ : ℕ) (B : R) :
    iteratedCommutator A ℓ B = match ℓ with
      | 0 => B | m + 1 => A * iteratedCommutator A m B - iteratedCommutator A m B * A := by
  cases ℓ <;> rfl

@[simp, grind =] lemma iteratedCommutator_zero (A B : R) : iteratedCommutator A 0 B = B := rfl
@[simp, grind =] lemma iteratedCommutator_succ (A : R) (ℓ : ℕ) (B : R) :
    iteratedCommutator A (ℓ + 1) B = A * iteratedCommutator A ℓ B - iteratedCommutator A ℓ B * A :=
  rfl

attribute [local instance] LieRing.ofAssociativeRing in
/-- The recursive iterated ring commutator agrees with `(LieAlgebra.ad ℤ R A)^[ℓ]`. -/
theorem iteratedCommutator_eq_ad_iterate (A : R) (ℓ : ℕ) (B : R) :
    iteratedCommutator A ℓ B = (LieAlgebra.ad ℤ R A)^[ℓ] B := by
  induction ℓ with
  | zero => rfl
  | succ ℓ ih => rw [iteratedCommutator_succ, Function.iterate_succ_apply', ← ih]; rfl

end IteratedCommutator

/-- Formal binary tree of homogeneous Lie bracket words in two formal generators. -/
inductive LieBracketWord : Type
  /-- First formal generator $A$. -/
  | genA : LieBracketWord
  /-- Second formal generator $B$. -/
  | genB : LieBracketWord
  /-- Formal commutator bracket $[w_1, w_2]$. -/
  | bracket (w₁ w₂ : LieBracketWord) : LieBracketWord
  deriving DecidableEq, Repr

namespace LieBracketWord

/-- Homogeneous degree (total generator count) of a formal Lie bracket word. -/
def degree : LieBracketWord → ℕ
  | genA => 1 | genB => 1 | bracket w₁ w₂ => w₁.degree + w₂.degree

lemma degree_def (w : LieBracketWord) : w.degree = match w with
    | genA => 1 | genB => 1 | bracket w₁ w₂ => w₁.degree + w₂.degree := by cases w <;> rfl

@[simp, grind =] lemma degree_genA : genA.degree = 1 := rfl
@[simp, grind =] lemma degree_genB : genB.degree = 1 := rfl
@[simp, grind =] lemma degree_bracket (w₁ w₂ : LieBracketWord) :
    (bracket w₁ w₂).degree = w₁.degree + w₂.degree := rfl

/-- Every formal Lie bracket word in two generators has strictly positive homogeneous degree. -/
theorem degree_pos (w : LieBracketWord) : 0 < w.degree := by
  induction w with
  | genA | genB => decide
  | bracket _ _ _ _ => rw [degree_bracket]; omega

/-- Evaluation of a formal Lie bracket word on $A, B$ in a ring using $X Y - Y X$. -/
def eval {R : Type*} [NonUnitalRing R] (A B : R) : LieBracketWord → R
  | genA => A | genB => B | bracket w₁ w₂ => w₁.eval A B * w₂.eval A B - w₂.eval A B * w₁.eval A B

lemma eval_def {R : Type*} [NonUnitalRing R] (A B : R) (w : LieBracketWord) :
    w.eval A B = match w with
      | genA => A | genB => B
      | bracket w₁ w₂ => w₁.eval A B * w₂.eval A B - w₂.eval A B * w₁.eval A B := by cases w <;> rfl

@[simp, grind =] lemma eval_genA {R : Type*} [NonUnitalRing R] (A B : R) : genA.eval A B = A := rfl
@[simp, grind =] lemma eval_genB {R : Type*} [NonUnitalRing R] (A B : R) : genB.eval A B = B := rfl
@[simp, grind =] lemma eval_bracket {R : Type*} [NonUnitalRing R] (A B : R)
    (w₁ w₂ : LieBracketWord) :
    (bracket w₁ w₂).eval A B = w₁.eval A B * w₂.eval A B - w₂.eval A B * w₁.eval A B := rfl

/-- Transpose parity identity $(w(A, B))^{\mathsf{T}} = (-1)^{\deg(w) + 1} w(A, B)$ for symmetric
matrices. -/
theorem transpose_eval {n R : Type*} [Fintype n] [CommRing R] {A B : Matrix n n R}
    (hA : A.IsSymm) (hB : B.IsSymm) (w : LieBracketWord) :
    (w.eval A B)ᵀ = (-1 : R) ^ (w.degree + 1) • w.eval A B := by
  induction w with
  | genA => simpa using hA.eq
  | genB => simpa using hB.eq
  | bracket w₁ w₂ ih₁ ih₂ =>
    rw [eval_bracket, degree_bracket, Matrix.transpose_sub, Matrix.transpose_mul,
      Matrix.transpose_mul, ih₁, ih₂]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have h₁ : (-1 : R) ^ (w₁.degree + 1) * (-1 : R) ^ (w₂.degree + 1) =
        -((-1 : R) ^ (w₁.degree + w₂.degree + 1)) := by
      rw [← pow_add, show w₁.degree + 1 + (w₂.degree + 1) = (w₁.degree + w₂.degree + 1) + 1 by
        omega, pow_succ]; ring
    have h₂ : (-1 : R) ^ (w₂.degree + 1) * (-1 : R) ^ (w₁.degree + 1) =
        -((-1 : R) ^ (w₁.degree + w₂.degree + 1)) := by rw [mul_comm, h₁]
    rw [h₁, h₂]; module

/-- Odd-degree Lie bracket words evaluated on symmetric matrices are symmetric. -/
theorem isSymm_eval_of_odd {n R : Type*} [Fintype n] [CommRing R] {A B : Matrix n n R}
    (hA : A.IsSymm) (hB : B.IsSymm) {w : LieBracketWord} (hw : Odd w.degree) :
    (w.eval A B).IsSymm := by
  change (w.eval A B)ᵀ = w.eval A B
  rw [transpose_eval hA hB w, (hw.add_odd odd_one).neg_one_pow, one_smul]

/-- Even-degree Lie bracket words evaluated on symmetric matrices are skew-symmetric. -/
theorem transpose_eval_of_even {n R : Type*} [Fintype n] [CommRing R] {A B : Matrix n n R}
    (hA : A.IsSymm) (hB : B.IsSymm) {w : LieBracketWord} (hw : Even w.degree) :
    (w.eval A B)ᵀ = -w.eval A B := by
  rw [transpose_eval hA hB w, (hw.add_one).neg_one_pow, neg_one_smul]

end LieBracketWord

/-- Homogeneous degree-2 commutator basis word $E_{2,1}(A, B) = [A, B]$. -/
def wordE21 : LieBracketWord := .bracket .genA .genB
/-- First homogeneous degree-3 commutator basis word $E_{3,1}(A, B) = [A, [A, B]]$. -/
def wordE31 : LieBracketWord := .bracket .genA wordE21
/-- Second homogeneous degree-3 commutator basis word $E_{3,2}(A, B) = [B, [A, B]]$. -/
def wordE32 : LieBracketWord := .bracket .genB wordE21

lemma wordE21_def : wordE21 = .bracket .genA .genB := rfl
lemma wordE31_def : wordE31 = .bracket .genA wordE21 := rfl
lemma wordE32_def : wordE32 = .bracket .genB wordE21 := rfl
@[simp, grind =] lemma degree_wordE21 : wordE21.degree = 2 := rfl
@[simp, grind =] lemma degree_wordE31 : wordE31.degree = 3 := rfl
@[simp, grind =] lemma degree_wordE32 : wordE32.degree = 3 := rfl
@[simp, grind =] lemma eval_wordE21 {R : Type*} [NonUnitalRing R] (A B : R) :
    wordE21.eval A B = A * B - B * A := rfl
@[simp, grind =] lemma eval_wordE31 {R : Type*} [NonUnitalRing R] (A B : R) :
    wordE31.eval A B = A * (A * B - B * A) - (A * B - B * A) * A := rfl
@[simp, grind =] lemma eval_wordE32 {R : Type*} [NonUnitalRing R] (A B : R) :
    wordE32.eval A B = B * (A * B - B * A) - (A * B - B * A) * B := rfl

/-- If a complex linear combination of linearly independent odd-degree Lie bracket words evaluated
on real symmetric matrices is Hermitian, then every complex coefficient has zero imaginary part. -/
theorem im_eq_zero_of_isHermitian_sum_eval_of_odd {n K : Type*} [Fintype n]
    (A B : Matrix n n ℝ) (hA : A.IsSymm) (hB : B.IsSymm) (s : Finset K)
    (w : K → LieBracketWord) (ℓ : ℕ) (hdeg : ∀ k ∈ s, (w k).degree = ℓ)
    (hlin : LinearIndependent ℝ (fun k : s ↦ (w k.1).eval A B)) (e : K → ℂ)
    (hHerm : (∑ k ∈ s, e k • ((w k).eval A B).map Complex.ofReal).IsHermitian) (hOdd : Odd ℓ) :
    ∀ k ∈ s, (e k).im = 0 := by
  have hsum_zero : ∑ k : s, (e k.1).im • (w k.1).eval A B = 0 := by
    ext i j
    have hij := congr_arg Complex.im (congr_fun₂ hHerm.eq i j)
    simp only [Matrix.conjTranspose_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply,
      smul_eq_mul, Complex.star_def, Complex.conj_im, Complex.im_sum, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add] at hij
    have hsym : ∑ k ∈ s, (e k).im * (w k).eval A B j i = ∑ k ∈ s, (e k).im * (w k).eval A B i j :=
      Finset.sum_congr rfl fun k hk ↦ by
        rw [← Matrix.transpose_apply ((w k).eval A B) i j,
          (LieBracketWord.isSymm_eval_of_odd hA hB ((hdeg k hk).symm ▸ hOdd)).eq]
    rw [hsym] at hij
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply]
    exact (Finset.sum_coe_sort s (fun k ↦ (e k).im * (w k).eval A B i j)).trans (by linarith)
  exact fun k hk ↦ Fintype.linearIndependent_iff.mp hlin (fun x ↦ (e x.1).im) hsum_zero ⟨k, hk⟩

/-- If a complex linear combination of linearly independent even-degree Lie bracket words evaluated
on real symmetric matrices is Hermitian, then every complex coefficient has zero real part. -/
theorem re_eq_zero_of_isHermitian_sum_eval_of_even {n K : Type*} [Fintype n]
    (A B : Matrix n n ℝ) (hA : A.IsSymm) (hB : B.IsSymm) (s : Finset K)
    (w : K → LieBracketWord) (ℓ : ℕ) (hdeg : ∀ k ∈ s, (w k).degree = ℓ)
    (hlin : LinearIndependent ℝ (fun k : s ↦ (w k.1).eval A B)) (e : K → ℂ)
    (hHerm : (∑ k ∈ s, e k • ((w k).eval A B).map Complex.ofReal).IsHermitian) (hEven : Even ℓ) :
    ∀ k ∈ s, (e k).re = 0 := by
  have hsum_zero : ∑ k : s, (e k.1).re • (w k.1).eval A B = 0 := by
    ext i j
    have hij := congr_arg Complex.re (congr_fun₂ hHerm.eq i j)
    simp only [Matrix.conjTranspose_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply,
      smul_eq_mul, Complex.star_def, Complex.conj_re, Complex.re_sum, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at hij
    have hskew : ∑ k ∈ s, (e k).re * (w k).eval A B j i =
        -(∑ k ∈ s, (e k).re * (w k).eval A B i j) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have h := congr_fun₂
        (LieBracketWord.transpose_eval_of_even hA hB ((hdeg k hk).symm ▸ hEven)) i j
      simp only [Matrix.transpose_apply, Matrix.neg_apply] at h; rw [h, mul_neg]
    rw [hskew] at hij
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply]
    exact (Finset.sum_coe_sort s (fun k ↦ (e k).re * (w k).eval A B i j)).trans (by linarith)
  exact fun k hk ↦ Fintype.linearIndependent_iff.mp hlin (fun x ↦ (e x.1).re) hsum_zero ⟨k, hk⟩

/-! ### 2. Uniform Time Grid -/

/-- Uniform time step size $h = (T - t_0) / N$ dividing $[t_0, T]$ into $N$ subintervals. -/
noncomputable def uniformTimeStep (t₀ T : ℝ) (N : ℕ) : ℝ := (T - t₀) / (N : ℝ)
lemma uniformTimeStep_def (t₀ T : ℝ) (N : ℕ) : uniformTimeStep t₀ T N = (T - t₀) / (N : ℝ) := rfl

/-- On a nontrivial interval $t_0 < T$ with $N > 0$ steps, `uniformTimeStep` is positive. -/
theorem uniformTimeStep_pos {t₀ T : ℝ} {N : ℕ} (hT : t₀ < T) (hN : 0 < N) :
    0 < uniformTimeStep t₀ T N := div_pos (sub_pos.mpr hT) (Nat.cast_pos.mpr hN)

/-- Whenever $t_0 \le T$, `uniformTimeStep` is nonnegative. -/
theorem uniformTimeStep_nonneg {t₀ T : ℝ} {N : ℕ} (hT : t₀ ≤ T) : 0 ≤ uniformTimeStep t₀ T N :=
  div_nonneg (sub_nonneg.mpr hT) (Nat.cast_nonneg N)

/-- The $k$-th uniform time grid point $t_k = t_0 + k h$. -/
noncomputable def uniformGridPoint (t₀ T : ℝ) (N k : ℕ) : ℝ :=
  t₀ + (k : ℝ) * uniformTimeStep t₀ T N
lemma uniformGridPoint_def (t₀ T : ℝ) (N k : ℕ) :
    uniformGridPoint t₀ T N k = t₀ + (k : ℝ) * uniformTimeStep t₀ T N := rfl

@[simp, grind =] lemma uniformGridPoint_zero (t₀ T : ℝ) (N : ℕ) :
    uniformGridPoint t₀ T N 0 = t₀ := by simp [uniformGridPoint_def]

/-- For $N > 0$, the final grid point $t_N$ coincides with the terminal time $T$. -/
theorem uniformGridPoint_last (t₀ T : ℝ) {N : ℕ} (hN : 0 < N) : uniformGridPoint t₀ T N N = T := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [uniformGridPoint_def, uniformTimeStep_def, mul_div_cancel₀ _ hN', add_sub_cancel]

@[simp, grind =] lemma uniformGridPoint_sub_initial (t₀ T : ℝ) (N k : ℕ) :
    uniformGridPoint t₀ T N k - t₀ = (k : ℝ) * uniformTimeStep t₀ T N := by
  simp [uniformGridPoint_def]

/-! ### 3. Operator Splitting Schemes and Structural Predicates -/

section ExactEvolution
variable {𝔸 : Type*} [Ring 𝔸] [TopologicalSpace 𝔸] [IsTopologicalRing 𝔸] [Algebra ℂ 𝔸]

/-- Exact complex-time evolution operator $\mathcal{E}_z^{(F)} = \exp(z (A + B))$. -/
noncomputable def exactComplexStepOp (A B : 𝔸) (z : ℂ) : 𝔸 := NormedSpace.exp (z • (A + B))
lemma exactComplexStepOp_def (A B : 𝔸) (z : ℂ) :
    exactComplexStepOp A B z = NormedSpace.exp (z • (A + B)) := rfl
@[simp, grind =] lemma exactComplexStepOp_zero (A B : 𝔸) : exactComplexStepOp A B 0 = 1 := by
  simp [exactComplexStepOp_def]

/-- Exact real-time step evolution operator $\mathcal{E}_h^{(F)} = \exp(h (A + B))$. -/
noncomputable def exactStepOp (A B : 𝔸) (h : ℝ) : 𝔸 := exactComplexStepOp A B (h : ℂ)
lemma exactStepOp_def (A B : 𝔸) (h : ℝ) : exactStepOp A B h = exactComplexStepOp A B (h : ℂ) := rfl
@[simp, grind =] lemma exactStepOp_zero (A B : 𝔸) : exactStepOp A B 0 = 1 := by
  simp [exactStepOp_def]

end ExactEvolution

/-- In a complete normed $\mathbb{C}$-algebra, $(\mathcal{E}_h^{(F)})^n$ equals
$\mathcal{E}_{n h}^{(F)}$. -/
theorem exactStepOp_pow {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸]
    (A B : 𝔸) (h : ℝ) (n : ℕ) :
    (exactStepOp A B h) ^ n = exactStepOp A B ((n : ℝ) * h) := by
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℂ 𝔸
  rw [exactStepOp_def, exactStepOp_def, exactComplexStepOp_def, exactComplexStepOp_def,
    ← NormedSpace.exp_nsmul]
  congr 1; rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]; push_cast; rfl

/-- An $s$-stage complex operator splitting scheme $(a_j, b_j)_{j \in \mathrm{Fin}\,s}$. -/
@[ext]
structure SplittingScheme (s : ℕ) where
  /-- Stage coefficients multiplying the first sub-operator $A$. -/
  a : Fin s → ℂ
  /-- Stage coefficients multiplying the second sub-operator $B$. -/
  b : Fin s → ℂ

namespace SplittingScheme

section Predicates
variable {s : ℕ}

/-- Elementary consistency condition $\sum_j a_j = 1$ and $\sum_j b_j = 1$. -/
def IsConsistent (S : SplittingScheme s) : Prop :=
  (∑ j : Fin s, S.a j = 1) ∧ (∑ j : Fin s, S.b j = 1)
lemma isConsistent_def (S : SplittingScheme s) :
    S.IsConsistent = ((∑ j : Fin s, S.a j = 1) ∧ (∑ j : Fin s, S.b j = 1)) := rfl
@[simp, grind =] lemma isConsistent_iff (S : SplittingScheme s) :
    S.IsConsistent ↔ (∑ j : Fin s, S.a j = 1) ∧ (∑ j : Fin s, S.b j = 1) := Iff.rfl

/-- Palindromic complex-conjugate symmetry with $a_0 = 0$, $a_{s - j} = \overline{a_j}$ ($j > 0$),
and $b_{s - 1 - j} = \overline{b_j}$. -/
def IsSymmetricConjugate (S : SplittingScheme s) : Prop :=
  0 < s ∧ (∀ h0 : 0 < s, S.a ⟨0, h0⟩ = 0) ∧
    (∀ j : Fin s, (hj : 0 < j.val) → S.a ⟨s - j.val, by omega⟩ = star (S.a j)) ∧
    (∀ j : Fin s, S.b ⟨s - 1 - j.val, by omega⟩ = star (S.b j))
lemma isSymmetricConjugate_def (S : SplittingScheme s) :
    S.IsSymmetricConjugate = (0 < s ∧ (∀ h0 : 0 < s, S.a ⟨0, h0⟩ = 0) ∧
      (∀ j : Fin s, (hj : 0 < j.val) → S.a ⟨s - j.val, by omega⟩ = star (S.a j)) ∧
      (∀ j : Fin s, S.b ⟨s - 1 - j.val, by omega⟩ = star (S.b j))) := rfl
@[simp, grind =] lemma isSymmetricConjugate_iff (S : SplittingScheme s) :
    S.IsSymmetricConjugate ↔ 0 < s ∧ (∀ h0 : 0 < s, S.a ⟨0, h0⟩ = 0) ∧
      (∀ j : Fin s, (hj : 0 < j.val) → S.a ⟨s - j.val, by omega⟩ = star (S.a j)) ∧
      (∀ j : Fin s, S.b ⟨s - 1 - j.val, by omega⟩ = star (S.b j)) := Iff.rfl

/-- Strict palindromic symmetry with $a_0 = 0$, $a_{s - j} = a_j$ ($j > 0$), and
$b_{s - 1 - j} = b_j$. -/
def IsSymmetric (S : SplittingScheme s) : Prop :=
  0 < s ∧ (∀ h0 : 0 < s, S.a ⟨0, h0⟩ = 0) ∧
    (∀ j : Fin s, (hj : 0 < j.val) → S.a ⟨s - j.val, by omega⟩ = S.a j) ∧
    (∀ j : Fin s, S.b ⟨s - 1 - j.val, by omega⟩ = S.b j)
lemma isSymmetric_def (S : SplittingScheme s) :
    S.IsSymmetric = (0 < s ∧ (∀ h0 : 0 < s, S.a ⟨0, h0⟩ = 0) ∧
      (∀ j : Fin s, (hj : 0 < j.val) → S.a ⟨s - j.val, by omega⟩ = S.a j) ∧
      (∀ j : Fin s, S.b ⟨s - 1 - j.val, by omega⟩ = S.b j)) := rfl
@[simp, grind =] lemma isSymmetric_iff (S : SplittingScheme s) :
    S.IsSymmetric ↔ 0 < s ∧ (∀ h0 : 0 < s, S.a ⟨0, h0⟩ = 0) ∧
      (∀ j : Fin s, (hj : 0 < j.val) → S.a ⟨s - j.val, by omega⟩ = S.a j) ∧
      (∀ j : Fin s, S.b ⟨s - 1 - j.val, by omega⟩ = S.b j) := Iff.rfl

/-- Parabolic positivity condition $\mathrm{Re}(a_j) > 0$ ($j > 0$) and $\mathrm{Re}(b_j) > 0$. -/
def HasPositiveRealParts (S : SplittingScheme s) : Prop :=
  (∀ j : Fin s, 0 < j.val → 0 < (S.a j).re) ∧ (∀ j : Fin s, 0 < (S.b j).re)
lemma hasPositiveRealParts_def (S : SplittingScheme s) :
    S.HasPositiveRealParts =
      ((∀ j : Fin s, 0 < j.val → 0 < (S.a j).re) ∧ (∀ j : Fin s, 0 < (S.b j).re)) := rfl
@[simp, grind =] lemma hasPositiveRealParts_iff (S : SplittingScheme s) :
    S.HasPositiveRealParts ↔
      (∀ j : Fin s, 0 < j.val → 0 < (S.a j).re) ∧ (∀ j : Fin s, 0 < (S.b j).re) := Iff.rfl

/-- Parabolic stability condition $\mathrm{Re}(a_j) \ge 0$ and $\mathrm{Re}(b_j) \ge 0$. -/
def HasNonnegRealParts (S : SplittingScheme s) : Prop :=
  (∀ j : Fin s, 0 ≤ (S.a j).re) ∧ (∀ j : Fin s, 0 ≤ (S.b j).re)
lemma hasNonnegRealParts_def (S : SplittingScheme s) :
    S.HasNonnegRealParts = ((∀ j : Fin s, 0 ≤ (S.a j).re) ∧ (∀ j : Fin s, 0 ≤ (S.b j).re)) := rfl
@[simp, grind =] lemma hasNonnegRealParts_iff (S : SplittingScheme s) :
    S.HasNonnegRealParts ↔ (∀ j : Fin s, 0 ≤ (S.a j).re) ∧ (∀ j : Fin s, 0 ≤ (S.b j).re) := Iff.rfl

/-- `HasPositiveRealParts` together with $a_0 = 0$ implies `HasNonnegRealParts`. -/
theorem HasPositiveRealParts.hasNonnegRealParts {S : SplittingScheme s}
    (hpos : S.HasPositiveRealParts) (ha0 : ∀ h0 : 0 < s, S.a ⟨0, h0⟩ = 0) :
    S.HasNonnegRealParts := by
  refine ⟨fun j ↦ ?_, fun j ↦ (hpos.2 j).le⟩
  rcases Nat.eq_zero_or_pos j.val with hj0 | hjpos
  · rw [show j = ⟨0, j.pos⟩ from Fin.ext hj0, ha0 j.pos, Complex.zero_re]
  · exact (hpos.1 j hjpos).le

end Predicates

section EvenStages

private def evenReflectEquiv (r : ℕ) : Fin (2 * r) ≃ Fin (2 * r) where
  toFun j := if h : j.val = 0 then j else ⟨2 * r - j.val, by omega⟩
  invFun j := if h : j.val = 0 then j else ⟨2 * r - j.val, by omega⟩
  left_inv j := by
    by_cases hj : j.val = 0
    · simp [hj]
    · have hj' : 2 * r - j.val ≠ 0 := by omega
      ext; simp [hj, hj']; omega
  right_inv j := by
    by_cases hj : j.val = 0
    · simp [hj]
    · have hj' : 2 * r - j.val ≠ 0 := by omega
      ext; simp [hj, hj']; omega

private lemma even_half_ext_a {r : ℕ} (hr : 0 < r) (a : Fin (2 * r) → ℂ) (f : ℂ → ℂ)
    (hf : ∀ z, f (f z) = z) (hmid : a ⟨r, by omega⟩ = f (a ⟨r, by omega⟩))
    (hhalf : ∀ j : Fin (2 * r), (hj : 0 < j.val) → j.val + 1 ≤ r →
      a ⟨2 * r - j.val, by omega⟩ = f (a j))
    (j : Fin (2 * r)) (hjpos : 0 < j.val) :
    a ⟨2 * r - j.val, by omega⟩ = f (a j) := by
  rcases lt_trichotomy j.val r with hlt | heq | hgt
  · exact hhalf j hjpos hlt
  · have hrlt : r < 2 * r := by omega
    have hjeq : j = ⟨r, hrlt⟩ := Fin.ext heq
    subst hjeq
    rw [show (⟨2 * r - r, by omega⟩ : Fin (2 * r)) = ⟨r, hrlt⟩ by ext; dsimp; omega]
    exact hmid
  · let k : Fin (2 * r) := ⟨2 * r - j.val, by omega⟩
    have hkpos : 0 < k.val := by change 0 < 2 * r - j.val; omega
    have hklt : k.val + 1 ≤ r := by change (2 * r - j.val) + 1 ≤ r; omega
    have hk := hhalf k hkpos hklt
    have hjk : (⟨2 * r - k.val, by omega⟩ : Fin (2 * r)) = j := by
      ext; change 2 * r - (2 * r - j.val) = j.val; omega
    rw [hjk] at hk; rw [hk, hf]

private lemma even_half_ext_b {r : ℕ} (b : Fin (2 * r) → ℂ) (f : ℂ → ℂ) (hf : ∀ z, f (f z) = z)
    (hhalf : ∀ j : Fin (2 * r), j.val < r → b ⟨2 * r - 1 - j.val, by omega⟩ = f (b j))
    (j : Fin (2 * r)) : b ⟨2 * r - 1 - j.val, by omega⟩ = f (b j) := by
  by_cases hlt : j.val < r
  · exact hhalf j hlt
  · let k : Fin (2 * r) := ⟨2 * r - 1 - j.val, by omega⟩
    have hklt : k.val < r := by change 2 * r - 1 - j.val < r; omega
    have hk := hhalf k hklt
    have hjk : (⟨2 * r - 1 - k.val, by omega⟩ : Fin (2 * r)) = j := by
      ext; change 2 * r - 1 - (2 * r - 1 - j.val) = j.val; omega
    rw [hjk] at hk; rw [hk, hf]

/-- Under consistency and half-range conjugate symmetry on $s = 2r$ stages ($r > 0$), the central
coefficient $a_r$ is self-conjugate. -/
theorem star_mid_a_of_even_half_conj {r : ℕ} (hr : 0 < r) (S : SplittingScheme (2 * r))
    (hcons : S.IsConsistent) (ha0 : S.a ⟨0, by omega⟩ = 0)
    (ha_half : ∀ j : Fin (2 * r), (hj : 0 < j.val) → j.val + 1 ≤ r →
      S.a ⟨2 * r - j.val, by omega⟩ = star (S.a j)) :
    star (S.a ⟨r, by omega⟩) = S.a ⟨r, by omega⟩ := by
  have hsum_eq : ∑ j : Fin (2 * r), S.a (evenReflectEquiv r j) = 1 :=
    (Equiv.sum_comp (evenReflectEquiv r) S.a).trans hcons.1
  have hstar_sum : ∑ j : Fin (2 * r), star (S.a j) = 1 := by
    simpa [← star_sum] using congr_arg star hcons.1
  have hdiff : ∑ j : Fin (2 * r), (S.a (evenReflectEquiv r j) - star (S.a j)) = 0 := by
    rw [Finset.sum_sub_distrib, hsum_eq, hstar_sum, sub_self]
  let mid : Fin (2 * r) := ⟨r, by omega⟩
  have hsingle : ∑ j : Fin (2 * r), (S.a (evenReflectEquiv r j) - star (S.a j)) =
      S.a (evenReflectEquiv r mid) - star (S.a mid) := by
    refine Finset.sum_eq_single mid (fun j _ hjr ↦ ?_) (fun h ↦ absurd (Finset.mem_univ _) h)
    have hjval : j.val ≠ r := fun h ↦ hjr (Fin.ext h)
    by_cases hj0 : j.val = 0
    · have h0lt : 0 < 2 * r := Nat.mul_pos zero_lt_two hr
      have hjeq : j = ⟨0, h0lt⟩ := Fin.ext hj0
      subst hjeq; simp [evenReflectEquiv, ha0]
    · have hjpos : 0 < j.val := Nat.pos_of_ne_zero hj0
      by_cases hlt : j.val + 1 ≤ r
      · rw [show evenReflectEquiv r j = ⟨2 * r - j.val, by omega⟩ by simp [evenReflectEquiv, hj0],
          ha_half j hjpos hlt, sub_self]
      · let k : Fin (2 * r) := ⟨2 * r - j.val, by omega⟩
        have hkpos : 0 < k.val := by change 0 < 2 * r - j.val; omega
        have hklt : k.val + 1 ≤ r := by change (2 * r - j.val) + 1 ≤ r; omega
        have hk_eq := ha_half k hkpos hklt
        have hjk : (⟨2 * r - k.val, by omega⟩ : Fin (2 * r)) = j := by
          ext; change 2 * r - (2 * r - j.val) = j.val; omega
        rw [hjk] at hk_eq
        rw [show evenReflectEquiv r j = k by simp [evenReflectEquiv, hj0, k], hk_eq, star_star,
          sub_self]
  have hmid_refl : evenReflectEquiv r mid = mid := by
    ext; simp [evenReflectEquiv, mid, hr.ne']; omega
  rw [hsingle, hmid_refl] at hdiff
  exact (sub_eq_zero.mp hdiff).symm

/-- Under consistency and half-range conjugate symmetry on $s = 2r$ stages ($r > 0$), $a_r$ has
zero imaginary part. -/
theorem im_mid_a_eq_zero_of_even_half_conj {r : ℕ} (hr : 0 < r) (S : SplittingScheme (2 * r))
    (hcons : S.IsConsistent) (ha0 : S.a ⟨0, by omega⟩ = 0)
    (ha_half : ∀ j : Fin (2 * r), (hj : 0 < j.val) → j.val + 1 ≤ r →
      S.a ⟨2 * r - j.val, by omega⟩ = star (S.a j)) :
    (S.a ⟨r, by omega⟩).im = 0 :=
  Complex.conj_eq_iff_im.mp (star_mid_a_of_even_half_conj hr S hcons ha0 ha_half)

/-- For a consistent even-stage scheme ($s = 2r > 0$), `IsSymmetricConjugate` is equivalent to the
half-range condition. -/
theorem isSymmetricConjugate_even_iff {r : ℕ} (hr : 0 < r) {S : SplittingScheme (2 * r)}
    (hcons : S.IsConsistent) :
    S.IsSymmetricConjugate ↔
      S.a ⟨0, by omega⟩ = 0 ∧
        (∀ j : Fin (2 * r), (hj : 0 < j.val) → j.val + 1 ≤ r →
          S.a ⟨2 * r - j.val, by omega⟩ = star (S.a j)) ∧
        (∀ j : Fin (2 * r), j.val < r →
          S.b ⟨2 * r - 1 - j.val, by omega⟩ = star (S.b j)) :=
  ⟨fun ⟨_, ha0, ha, hb⟩ ↦ ⟨ha0 (by omega), fun j hj _ ↦ ha j hj, fun j _ ↦ hb j⟩,
    fun ⟨ha0, ha_half, hb_half⟩ ↦ ⟨by omega, fun _ ↦ ha0,
      even_half_ext_a hr S.a star star_star
        (star_mid_a_of_even_half_conj hr S hcons ha0 ha_half).symm ha_half,
      even_half_ext_b S.b star star_star hb_half⟩⟩

/-- For an even-stage scheme ($s = 2r > 0$), `IsSymmetric` is equivalent to the half-range
condition. -/
theorem isSymmetric_even_iff {r : ℕ} (hr : 0 < r) (S : SplittingScheme (2 * r)) :
    S.IsSymmetric ↔
      S.a ⟨0, by omega⟩ = 0 ∧
        (∀ j : Fin (2 * r), (hj : 0 < j.val) → j.val + 1 ≤ r →
          S.a ⟨2 * r - j.val, by omega⟩ = S.a j) ∧
        (∀ j : Fin (2 * r), j.val < r →
          S.b ⟨2 * r - 1 - j.val, by omega⟩ = S.b j) :=
  ⟨fun ⟨_, ha0, ha, hb⟩ ↦ ⟨ha0 (by omega), fun j hj _ ↦ ha j hj, fun j _ ↦ hb j⟩,
    fun ⟨ha0, ha_half, hb_half⟩ ↦ ⟨by omega, fun _ ↦ ha0,
      even_half_ext_a hr S.a id (fun _ ↦ rfl) rfl ha_half,
      even_half_ext_b S.b id (fun _ ↦ rfl) hb_half⟩⟩

end EvenStages

section EvolutionOperators
variable {s : ℕ} {𝔸 : Type*} [Ring 𝔸] [TopologicalSpace 𝔸] [IsTopologicalRing 𝔸] [Algebra ℂ 𝔸]

/-- Prefix product of the first $k \le s$ splitting stages in a topological $\mathbb{C}$-algebra. -/
noncomputable def stagePrefixOp (S : SplittingScheme s) (A B : 𝔸) (z : ℂ) : (k : ℕ) → k ≤ s → 𝔸
  | 0, _ => 1
  | k + 1, hk =>
      NormedSpace.exp ((S.b ⟨k, hk⟩ * z) • B) * NormedSpace.exp ((S.a ⟨k, hk⟩ * z) • A) *
        S.stagePrefixOp A B z k (Nat.le_of_succ_le hk)

lemma stagePrefixOp_def (S : SplittingScheme s) (A B : 𝔸) (z : ℂ) (k : ℕ) (hk : k ≤ s) :
    S.stagePrefixOp A B z k hk = match k, hk with
      | 0, _ => 1
      | m + 1, hm =>
          NormedSpace.exp ((S.b ⟨m, hm⟩ * z) • B) * NormedSpace.exp ((S.a ⟨m, hm⟩ * z) • A) *
            S.stagePrefixOp A B z m (Nat.le_of_succ_le hm) := by cases k <;> rfl

@[simp, grind =] lemma stagePrefixOp_zero (S : SplittingScheme s) (A B : 𝔸) (z : ℂ) (hk : 0 ≤ s) :
    S.stagePrefixOp A B z 0 hk = 1 := rfl
@[simp, grind =] lemma stagePrefixOp_succ (S : SplittingScheme s) (A B : 𝔸) (z : ℂ) (k : ℕ)
    (hk : k + 1 ≤ s) :
    S.stagePrefixOp A B z (k + 1) hk =
      NormedSpace.exp ((S.b ⟨k, hk⟩ * z) • B) * NormedSpace.exp ((S.a ⟨k, hk⟩ * z) • A) *
        S.stagePrefixOp A B z k (Nat.le_of_succ_le hk) := rfl
@[simp] lemma stagePrefixOp_at_zero (S : SplittingScheme s) (A B : 𝔸) (k : ℕ) (hk : k ≤ s) :
    S.stagePrefixOp A B 0 k hk = 1 := by
  induction k with | zero => rfl | succ k ih => simp [ih (Nat.le_of_succ_le hk)]

/-- Full $s$-stage complex-time numerical splitting operator $\mathcal{S}_z^{(F)}$. -/
noncomputable def complexStepOp (S : SplittingScheme s) (A B : 𝔸) (z : ℂ) : 𝔸 :=
  S.stagePrefixOp A B z s le_rfl
lemma complexStepOp_def (S : SplittingScheme s) (A B : 𝔸) (z : ℂ) :
    S.complexStepOp A B z = S.stagePrefixOp A B z s le_rfl := rfl
@[simp, grind =] lemma complexStepOp_zero (S : SplittingScheme s) (A B : 𝔸) :
    S.complexStepOp A B 0 = 1 := by simp [complexStepOp_def]

/-- Explicit expansion of `complexStepOp` for a $1$-stage splitting scheme. -/
theorem complexStepOp_one (S : SplittingScheme 1) (A B : 𝔸) (z : ℂ) :
    S.complexStepOp A B z =
      NormedSpace.exp ((S.b 0 * z) • B) * NormedSpace.exp ((S.a 0 * z) • A) := by
  simp [complexStepOp_def]

/-- Explicit expansion of `complexStepOp` for a $2$-stage splitting scheme. -/
theorem complexStepOp_two (S : SplittingScheme 2) (A B : 𝔸) (z : ℂ) :
    S.complexStepOp A B z =
      NormedSpace.exp ((S.b 1 * z) • B) * NormedSpace.exp ((S.a 1 * z) • A) *
        NormedSpace.exp ((S.b 0 * z) • B) * NormedSpace.exp ((S.a 0 * z) • A) := by
  rw [complexStepOp_def, stagePrefixOp_succ, stagePrefixOp_succ, stagePrefixOp_zero, mul_one]
  simp only [Fin.zero_eta, Fin.mk_one, mul_assoc]

/-- Explicit expansion of `complexStepOp` for a $3$-stage splitting scheme. -/
theorem complexStepOp_three (S : SplittingScheme 3) (A B : 𝔸) (z : ℂ) :
    S.complexStepOp A B z =
      NormedSpace.exp ((S.b 2 * z) • B) * NormedSpace.exp ((S.a 2 * z) • A) *
        NormedSpace.exp ((S.b 1 * z) • B) * NormedSpace.exp ((S.a 1 * z) • A) *
        NormedSpace.exp ((S.b 0 * z) • B) * NormedSpace.exp ((S.a 0 * z) • A) := by
  rw [complexStepOp_def, stagePrefixOp_succ, stagePrefixOp_succ, stagePrefixOp_succ,
    stagePrefixOp_zero, mul_one]
  change NormedSpace.exp ((S.b 2 * z) • B) * NormedSpace.exp ((S.a 2 * z) • A) *
    (NormedSpace.exp ((S.b 1 * z) • B) * NormedSpace.exp ((S.a 1 * z) • A) *
      (NormedSpace.exp ((S.b 0 * z) • B) * NormedSpace.exp ((S.a 0 * z) • A))) = _
  simp only [mul_assoc]

/-- Explicit expansion of `complexStepOp` for a $4$-stage splitting scheme. -/
theorem complexStepOp_four (S : SplittingScheme 4) (A B : 𝔸) (z : ℂ) :
    S.complexStepOp A B z =
      NormedSpace.exp ((S.b 3 * z) • B) * NormedSpace.exp ((S.a 3 * z) • A) *
        NormedSpace.exp ((S.b 2 * z) • B) * NormedSpace.exp ((S.a 2 * z) • A) *
        NormedSpace.exp ((S.b 1 * z) • B) * NormedSpace.exp ((S.a 1 * z) • A) *
        NormedSpace.exp ((S.b 0 * z) • B) * NormedSpace.exp ((S.a 0 * z) • A) := by
  rw [complexStepOp_def, stagePrefixOp_succ, stagePrefixOp_succ, stagePrefixOp_succ,
    stagePrefixOp_succ, stagePrefixOp_zero, mul_one]
  change NormedSpace.exp ((S.b 3 * z) • B) * NormedSpace.exp ((S.a 3 * z) • A) *
    (NormedSpace.exp ((S.b 2 * z) • B) * NormedSpace.exp ((S.a 2 * z) • A) *
      (NormedSpace.exp ((S.b 1 * z) • B) * NormedSpace.exp ((S.a 1 * z) • A) *
        (NormedSpace.exp ((S.b 0 * z) • B) * NormedSpace.exp ((S.a 0 * z) • A)))) = _
  simp only [mul_assoc]

/-- Full $s$-stage real-time numerical splitting operator $\mathcal{S}_h^{(F)}$ at step $h$. -/
noncomputable def stepOp (S : SplittingScheme s) (A B : 𝔸) (h : ℝ) : 𝔸 :=
  S.complexStepOp A B (h : ℂ)
lemma stepOp_def (S : SplittingScheme s) (A B : 𝔸) (h : ℝ) :
    S.stepOp A B h = S.complexStepOp A B (h : ℂ) := rfl
@[simp, grind =] lemma stepOp_zero (S : SplittingScheme s) (A B : 𝔸) : S.stepOp A B 0 = 1 := by
  simp [stepOp_def]

/-- Local splitting error operator $\mathcal{L}_h^{(F)} = \mathcal{S}_h^{(F)} -
\mathcal{E}_h^{(F)}$. -/
noncomputable def localErrorOp (S : SplittingScheme s) (A B : 𝔸) (h : ℝ) : 𝔸 :=
  S.stepOp A B h - exactStepOp A B h
lemma localErrorOp_def (S : SplittingScheme s) (A B : 𝔸) (h : ℝ) :
    S.localErrorOp A B h = S.stepOp A B h - exactStepOp A B h := rfl
@[simp, grind =] lemma localErrorOp_zero (S : SplittingScheme s) (A B : 𝔸) :
    S.localErrorOp A B 0 = 0 := by simp [localErrorOp_def]

end EvolutionOperators

section ClassicalOrder
variable {s : ℕ} {𝔸 : Type*} [SeminormedRing 𝔸] [Algebra ℂ 𝔸]

/-- Classical nonstiff order condition $\mathcal{L}_h^{(F)} = \mathcal{O}(h^{p+1})$ as $h \to 0$. -/
def HasClassicalOrderOn (S : SplittingScheme s) (A B : 𝔸) (p : ℕ) : Prop :=
  (fun h : ℝ ↦ S.localErrorOp A B h) =O[𝓝 0] (fun h : ℝ ↦ h ^ (p + 1))
lemma hasClassicalOrderOn_def (S : SplittingScheme s) (A B : 𝔸) (p : ℕ) :
    S.HasClassicalOrderOn A B p =
      ((fun h : ℝ ↦ S.localErrorOp A B h) =O[𝓝 0] (fun h : ℝ ↦ h ^ (p + 1))) := rfl
@[simp, grind =] lemma hasClassicalOrderOn_iff (S : SplittingScheme s) (A B : 𝔸) (p : ℕ) :
    S.HasClassicalOrderOn A B p ↔
      (fun h : ℝ ↦ S.localErrorOp A B h) =O[𝓝 0] (fun h : ℝ ↦ h ^ (p + 1)) := Iff.rfl

end ClassicalOrder
end SplittingScheme

/-! ### 4. Elementary Splitting Schemes -/

/-- The first-order $1$-stage Lie–Trotter splitting scheme with weights $a_0 = 1, b_0 = 1$. -/
noncomputable def lieTrotterScheme : SplittingScheme 1 := ⟨![1], ![1]⟩
lemma lieTrotterScheme_def : lieTrotterScheme = ⟨![1], ![1]⟩ := rfl
@[simp, grind =] lemma lieTrotterScheme_a_zero : lieTrotterScheme.a 0 = 1 := rfl
@[simp, grind =] lemma lieTrotterScheme_b_zero : lieTrotterScheme.b 0 = 1 := rfl

/-- The Lie–Trotter splitting scheme satisfies the consistency condition. -/
theorem lieTrotterScheme_isConsistent : lieTrotterScheme.IsConsistent := by
  simp [SplittingScheme.IsConsistent]

/-- Both stage weights of the Lie–Trotter splitting scheme have positive real part. -/
theorem lieTrotterScheme_re_pos :
    0 < (lieTrotterScheme.a 0).re ∧ 0 < (lieTrotterScheme.b 0).re := by simp

/-- The Lie–Trotter splitting scheme is not symmetric-conjugate. -/
theorem lieTrotterScheme_not_isSymmetricConjugate : ¬ lieTrotterScheme.IsSymmetricConjugate := by
  intro ⟨_, ha0, _, _⟩; simpa using ha0 (by decide)

/-- The Lie–Trotter splitting scheme is not palindromically symmetric. -/
theorem lieTrotterScheme_not_isSymmetric : ¬ lieTrotterScheme.IsSymmetric := by
  intro ⟨_, ha0, _, _⟩; simpa using ha0 (by decide)

/-- The second-order $2$-stage Strang splitting scheme with $a = (0, 1)$ and $b = (1/2, 1/2)$. -/
noncomputable def strangScheme : SplittingScheme 2 := ⟨![0, 1], ![1 / 2, 1 / 2]⟩
lemma strangScheme_def : strangScheme = ⟨![0, 1], ![1 / 2, 1 / 2]⟩ := rfl
@[simp, grind =] lemma strangScheme_a_zero : strangScheme.a 0 = 0 := rfl
@[simp, grind =] lemma strangScheme_a_one : strangScheme.a 1 = 1 := rfl
@[simp, grind =] lemma strangScheme_b_zero : strangScheme.b 0 = 1 / 2 := rfl
@[simp, grind =] lemma strangScheme_b_one : strangScheme.b 1 = 1 / 2 := rfl

/-- The Strang splitting scheme satisfies the consistency condition. -/
theorem strangScheme_isConsistent : strangScheme.IsConsistent := by
  rw [SplittingScheme.isConsistent_iff, Fin.sum_univ_two, Fin.sum_univ_two]; norm_num

/-- The Strang splitting scheme is symmetric-conjugate. -/
theorem strangScheme_isSymmetricConjugate : strangScheme.IsSymmetricConjugate := by
  refine ⟨by decide, fun _ ↦ rfl, fun j hj ↦ ?_, fun j ↦ by fin_cases j <;> simp⟩
  fin_cases j
  · simp at hj
  · simp

/-- The Strang splitting scheme is palindromically symmetric. -/
theorem strangScheme_isSymmetric : strangScheme.IsSymmetric := by
  refine ⟨by decide, fun _ ↦ rfl, fun j hj ↦ ?_, fun j ↦ by fin_cases j <;> rfl⟩
  fin_cases j
  · simp at hj
  · rfl

/-- The Strang splitting scheme has strictly positive real parts on all active stages. -/
theorem strangScheme_hasPositiveRealParts : strangScheme.HasPositiveRealParts :=
  ⟨fun j hj ↦ by fin_cases j <;> simp_all, fun j ↦ by fin_cases j <;> norm_num⟩

/-- The Strang splitting scheme has nonnegative real parts on all stages. -/
theorem strangScheme_hasNonnegRealParts : strangScheme.HasNonnegRealParts :=
  strangScheme_hasPositiveRealParts.hasNonnegRealParts (fun _ ↦ rfl)

section ElementaryStepOps
variable {𝔸 : Type*} [Ring 𝔸] [TopologicalSpace 𝔸] [IsTopologicalRing 𝔸] [Algebra ℂ 𝔸]

/-- Complex-time step operator formula $\exp(z B) \exp(z A)$ for the Lie–Trotter scheme. -/
theorem lieTrotterScheme_complexStepOp (A B : 𝔸) (z : ℂ) :
    lieTrotterScheme.complexStepOp A B z = NormedSpace.exp (z • B) * NormedSpace.exp (z • A) := by
  simp [SplittingScheme.complexStepOp_one]

/-- Real-time step operator formula $\exp(h B) \exp(h A)$ for the Lie–Trotter scheme. -/
theorem lieTrotterScheme_stepOp (A B : 𝔸) (h : ℝ) :
    lieTrotterScheme.stepOp A B h =
      NormedSpace.exp ((h : ℂ) • B) * NormedSpace.exp ((h : ℂ) • A) :=
  lieTrotterScheme_complexStepOp A B (h : ℂ)

/-- Complex-time step operator formula $\exp((z/2) B) \exp(z A) \exp((z/2) B)$ for Strang. -/
theorem strangScheme_complexStepOp (A B : 𝔸) (z : ℂ) :
    strangScheme.complexStepOp A B z =
      NormedSpace.exp ((z / 2) • B) * NormedSpace.exp (z • A) *
        NormedSpace.exp ((z / 2) • B) := by
  rw [SplittingScheme.complexStepOp_two]; simp [div_eq_inv_mul]

/-- Real-time step operator formula $\exp((h/2) B) \exp(h A) \exp((h/2) B)$ for Strang. -/
theorem strangScheme_stepOp (A B : 𝔸) (h : ℝ) :
    strangScheme.stepOp A B h =
      NormedSpace.exp (((h : ℂ) / 2) • B) * NormedSpace.exp ((h : ℂ) • A) *
        NormedSpace.exp (((h : ℂ) / 2) • B) :=
  strangScheme_complexStepOp A B (h : ℂ)

end ElementaryStepOps

/-- Complex jump coefficient $\alpha = \frac{1}{2}(1 + \mathrm{i} / \sqrt{3})$ of the Bandrauk–Shen
symmetric-conjugate splitting scheme. -/
noncomputable def bandraukShenCoeff : ℂ := (1 + Complex.I / (Real.sqrt 3 : ℂ)) / 2
lemma bandraukShenCoeff_def : bandraukShenCoeff = (1 + Complex.I / (Real.sqrt 3 : ℂ)) / 2 := rfl
@[simp, grind =] lemma bandraukShenCoeff_re : bandraukShenCoeff.re = 1 / 2 := by
  rw [bandraukShenCoeff_def]; simp
@[simp, grind =] lemma bandraukShenCoeff_im : bandraukShenCoeff.im = 1 / (2 * Real.sqrt 3) := by
  rw [bandraukShenCoeff_def]; simp; ring

/-- The Bandrauk–Shen coefficient and its complex conjugate sum to $1$. -/
theorem bandraukShenCoeff_add_star : bandraukShenCoeff + star bandraukShenCoeff = 1 := by
  apply Complex.ext
  · simp; norm_num
  · simp

/-- The Bandrauk–Shen coefficient satisfies $\alpha^3 + \overline{\alpha}^3 = 0$. -/
theorem bandraukShenCoeff_pow_three_add_star_pow_three :
    bandraukShenCoeff ^ 3 + (star bandraukShenCoeff) ^ 3 = 0 := by
  have him_sq : bandraukShenCoeff.im ^ 2 = 1 / 12 := by
    rw [bandraukShenCoeff_im]; field_simp; nlinarith [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 3)]
  apply Complex.ext
  · simp only [pow_succ, pow_zero, one_mul, Complex.add_re, Complex.mul_re, Complex.mul_im,
      Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.zero_re, bandraukShenCoeff_re]
    nlinarith [him_sq]
  · simp only [pow_succ, pow_zero, one_mul, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.zero_im, bandraukShenCoeff_re]
    ring

/-- The third-order $3$-stage Bandrauk–Shen symmetric-conjugate splitting scheme. -/
noncomputable def bandraukShenScheme : SplittingScheme 3 :=
  ⟨![0, bandraukShenCoeff, star bandraukShenCoeff],
    ![bandraukShenCoeff / 2, 1 / 2, star bandraukShenCoeff / 2]⟩
lemma bandraukShenScheme_def :
    bandraukShenScheme = ⟨![0, bandraukShenCoeff, star bandraukShenCoeff],
      ![bandraukShenCoeff / 2, 1 / 2, star bandraukShenCoeff / 2]⟩ := rfl
@[simp, grind =] lemma bandraukShenScheme_a_zero : bandraukShenScheme.a 0 = 0 := rfl
@[simp, grind =] lemma bandraukShenScheme_a_one : bandraukShenScheme.a 1 = bandraukShenCoeff := rfl
@[simp, grind =] lemma bandraukShenScheme_a_two :
    bandraukShenScheme.a 2 = star bandraukShenCoeff := rfl
@[simp, grind =] lemma bandraukShenScheme_b_zero :
    bandraukShenScheme.b 0 = bandraukShenCoeff / 2 := rfl
@[simp, grind =] lemma bandraukShenScheme_b_one : bandraukShenScheme.b 1 = 1 / 2 := rfl
@[simp, grind =] lemma bandraukShenScheme_b_two :
    bandraukShenScheme.b 2 = star bandraukShenCoeff / 2 := rfl

/-- The Bandrauk–Shen splitting scheme satisfies the consistency condition. -/
theorem bandraukShenScheme_isConsistent : bandraukShenScheme.IsConsistent := by
  rw [SplittingScheme.isConsistent_iff, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [bandraukShenScheme_a_zero, bandraukShenScheme_a_one, bandraukShenScheme_a_two,
    bandraukShenScheme_b_zero, bandraukShenScheme_b_one, bandraukShenScheme_b_two, zero_add]
  exact ⟨bandraukShenCoeff_add_star, by linear_combination (1 / 2 : ℂ) * bandraukShenCoeff_add_star⟩

/-- The Bandrauk–Shen splitting scheme is symmetric-conjugate. -/
theorem bandraukShenScheme_isSymmetricConjugate : bandraukShenScheme.IsSymmetricConjugate := by
  refine ⟨by decide, fun _ ↦ rfl, fun j hj ↦ ?_, fun j ↦ by fin_cases j <;> simp⟩
  fin_cases j
  · simp at hj
  · simp
  · simp

/-- The Bandrauk–Shen splitting scheme is not strictly symmetric. -/
theorem bandraukShenScheme_not_isSymmetric : ¬ bandraukShenScheme.IsSymmetric := by
  intro ⟨_, _, ha, _⟩
  have h21 : bandraukShenScheme.a 2 = bandraukShenScheme.a 1 := ha 1 (by decide)
  have him := congr_arg Complex.im h21
  simp only [bandraukShenScheme_a_two, bandraukShenScheme_a_one, Complex.star_def, Complex.conj_im,
    bandraukShenCoeff_im] at him
  linarith [show (0 : ℝ) < 1 / (2 * Real.sqrt 3) by positivity]

/-- The Bandrauk–Shen splitting scheme has strictly positive real parts on all active stages. -/
theorem bandraukShenScheme_hasPositiveRealParts : bandraukShenScheme.HasPositiveRealParts :=
  ⟨fun j hj ↦ by fin_cases j <;> simp_all, fun j ↦ by fin_cases j <;> simp⟩

/-- The Bandrauk–Shen splitting scheme has nonnegative real parts on all stages. -/
theorem bandraukShenScheme_hasNonnegRealParts : bandraukShenScheme.HasNonnegRealParts :=
  bandraukShenScheme_hasPositiveRealParts.hasNonnegRealParts (fun _ ↦ rfl)

/-- Double-jump composition identity: in any complete normed $\mathbb{C}$-algebra, the Bandrauk–Shen
step operator equals the composition of two Strang steps with step sizes $\overline{\alpha} z$ and
$\alpha z$. -/
theorem bandraukShenScheme_complexStepOp_eq_strang_comp {𝔸 : Type*} [NormedRing 𝔸]
    [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸] (A B : 𝔸) (z : ℂ) :
    bandraukShenScheme.complexStepOp A B z =
      strangScheme.complexStepOp A B (star bandraukShenCoeff * z) *
        strangScheme.complexStepOp A B (bandraukShenCoeff * z) := by
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℂ 𝔸
  rw [SplittingScheme.complexStepOp_three, strangScheme_complexStepOp, strangScheme_complexStepOp]
  simp only [bandraukShenScheme_a_zero, bandraukShenScheme_a_one, bandraukShenScheme_a_two,
    bandraukShenScheme_b_zero, bandraukShenScheme_b_one, bandraukShenScheme_b_two, zero_mul,
    zero_smul, NormedSpace.exp_zero, mul_one]
  have hcomm :
      Commute ((star bandraukShenCoeff * z / 2) • B) ((bandraukShenCoeff * z / 2) • B) :=
    ((Commute.refl B).smul_left _).smul_right _
  have hmerge :
      NormedSpace.exp ((star bandraukShenCoeff * z / 2) • B) *
          NormedSpace.exp ((bandraukShenCoeff * z / 2) • B) =
        NormedSpace.exp ((1 / 2 * z) • B) := by
    rw [← NormedSpace.exp_add_of_commute hcomm, ← add_smul]
    refine congr_arg NormedSpace.exp (congr_arg (fun c : ℂ ↦ c • B) ?_)
    linear_combination (z / 2) * bandraukShenCoeff_add_star
  rw [show star bandraukShenCoeff / 2 * z = star bandraukShenCoeff * z / 2 by ring,
    show bandraukShenCoeff / 2 * z = bandraukShenCoeff * z / 2 by ring, ← hmerge]
  simp only [mul_assoc]

/-- Real-step specialization of the Bandrauk–Shen double-jump Strang composition identity. -/
theorem bandraukShenScheme_stepOp_eq_strang_comp {𝔸 : Type*} [NormedRing 𝔸]
    [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸] (A B : 𝔸) (h : ℝ) :
    bandraukShenScheme.stepOp A B h =
      strangScheme.complexStepOp A B (star bandraukShenCoeff * (h : ℂ)) *
        strangScheme.complexStepOp A B (bandraukShenCoeff * (h : ℂ)) :=
  bandraukShenScheme_complexStepOp_eq_strang_comp A B (h : ℂ)

/-! ### 5. Banach-Space Stability, Telescopic Identity, and Global Error Bounds -/

/-- Operator-level telescopic error identity in any topological $\mathbb{C}$-algebra. -/
theorem telescopic_op_sub_pow {s : ℕ} {𝔸 : Type*} [Ring 𝔸] [TopologicalSpace 𝔸]
    [IsTopologicalRing 𝔸] [Algebra ℂ 𝔸] (S : SplittingScheme s) (A B : 𝔸) (h : ℝ) (n : ℕ) :
    (S.stepOp A B h) ^ n - (exactStepOp A B h) ^ n =
      ∑ k ∈ Finset.range n,
        (S.stepOp A B h) ^ (n - 1 - k) * S.localErrorOp A B h * (exactStepOp A B h) ^ k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hfactor :
        ∑ k ∈ Finset.range n,
            (S.stepOp A B h) ^ (n + 1 - 1 - k) * S.localErrorOp A B h * (exactStepOp A B h) ^ k =
          S.stepOp A B h * ∑ k ∈ Finset.range n,
            (S.stepOp A B h) ^ (n - 1 - k) * S.localErrorOp A B h * (exactStepOp A B h) ^ k := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hklt : k < n := Finset.mem_range.mp hk
      rw [show n + 1 - 1 - k = (n - 1 - k) + 1 by omega, pow_succ']; simp only [mul_assoc]
    rw [hfactor, ← ih, show n + 1 - 1 - n = 0 by omega, pow_zero, one_mul,
      SplittingScheme.localErrorOp_def, pow_succ', pow_succ']; noncomm_ring

section NormedSpaceStability
variable {s : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- Exponential growth constant
$C = \max\bigl(\|A\| + \|B\|, \sum_{j=0}^{s-1} (|a_j|\,\|A\| + |b_j|\,\|B\|)\bigr)$. -/
noncomputable def splittingStabilityConst (S : SplittingScheme s) (A B : X →L[ℂ] X) : ℝ :=
  max (‖A‖ + ‖B‖) (∑ j : Fin s, (‖S.a j‖ * ‖A‖ + ‖S.b j‖ * ‖B‖))
lemma splittingStabilityConst_def (S : SplittingScheme s) (A B : X →L[ℂ] X) :
    splittingStabilityConst S A B =
      max (‖A‖ + ‖B‖) (∑ j : Fin s, (‖S.a j‖ * ‖A‖ + ‖S.b j‖ * ‖B‖)) := rfl

/-- The splitting stability constant is always nonnegative. -/
theorem splittingStabilityConst_nonneg (S : SplittingScheme s) (A B : X →L[ℂ] X) :
    0 ≤ splittingStabilityConst S A B :=
  le_max_of_le_left (add_nonneg (norm_nonneg A) (norm_nonneg B))

/-- Exact telescopic global error identity on a complex normed space. -/
theorem telescopic_error_eq (S : SplittingScheme s) (A B : X →L[ℂ] X) (h : ℝ) (n : ℕ)
    (u₀ uInit : X) :
    ((S.stepOp A B h) ^ n) u₀ - ((exactStepOp A B h) ^ n) uInit =
      ((S.stepOp A B h) ^ n) (u₀ - uInit) +
        ∑ k ∈ Finset.range n,
          ((S.stepOp A B h) ^ (n - 1 - k) * S.localErrorOp A B h *
            (exactStepOp A B h) ^ k) uInit := by
  have hsub : ((S.stepOp A B h) ^ n) u₀ - ((exactStepOp A B h) ^ n) uInit =
      ((S.stepOp A B h) ^ n) (u₀ - uInit) +
        (((S.stepOp A B h) ^ n - (exactStepOp A B h) ^ n) uInit) := by
    simp only [map_sub, sub_apply]; abel
  rw [hsub, telescopic_op_sub_pow, FunLike.coe_sum, Finset.sum_apply]

private lemma norm_exp_clm_le (L : X →L[ℂ] X) : ‖NormedSpace.exp L‖ ≤ Real.exp ‖L‖ := by
  have hsum₁ := NormedSpace.norm_expSeries_summable' (𝕂 := ℂ) L
  have hsum₂ := Real.summable_pow_div_factorial ‖L‖
  have hterm : ∀ n : ℕ, ‖(n !⁻¹ : ℂ) • L ^ n‖ ≤ ‖L‖ ^ n / (n ! : ℝ) := by
    rintro (_ | m)
    · simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul, div_one]
      exact ContinuousLinearMap.norm_id_le
    · rw [norm_smul, norm_inv, Complex.norm_natCast, div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left (norm_pow_le' L (Nat.succ_pos m)) (by positivity)
  rw [NormedSpace.exp_eq_tsum ℂ]
  exact (norm_tsum_le_tsum_norm hsum₁).trans ((hsum₁.tsum_le_tsum hterm hsum₂).trans_eq
    (by rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]))

/-- Single-step stability bound $\|\mathcal{E}_h^{(F)}\| \le e^{C h}$ for $h \ge 0$. -/
theorem norm_exactStepOp_le (S : SplittingScheme s) (A B : X →L[ℂ] X) {h : ℝ} (hh : 0 ≤ h) :
    ‖exactStepOp A B h‖ ≤ Real.exp (splittingStabilityConst S A B * h) := by
  rw [exactStepOp_def, exactComplexStepOp_def]
  refine (norm_exp_clm_le _).trans (Real.exp_le_exp.mpr ?_)
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hh, mul_comm]
  exact (mul_le_mul_of_nonneg_right (norm_add_le A B) hh).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hh)

private lemma norm_exp_mul_ofReal_smul_le (c : ℂ) (M : X →L[ℂ] X) {h : ℝ} (hh : 0 ≤ h) :
    ‖NormedSpace.exp ((c * (h : ℂ)) • M)‖ ≤ Real.exp ((‖c‖ * ‖M‖) * h) :=
  (norm_exp_clm_le _).trans <| Real.exp_le_exp.mpr <| by
    rw [norm_smul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hh]; ring_nf; rfl

private lemma norm_stagePrefixOp_le (S : SplittingScheme s) (A B : X →L[ℂ] X) {h : ℝ} (hh : 0 ≤ h)
    (k : ℕ) (hk : k ≤ s) :
    ‖S.stagePrefixOp A B (h : ℂ) k hk‖ ≤
      Real.exp ((∑ j : Fin k, (‖S.a ⟨j.val, by omega⟩‖ * ‖A‖ + ‖S.b ⟨j.val, by omega⟩‖ * ‖B‖)) *
        h) := by
  induction k with
  | zero =>
    simp only [SplittingScheme.stagePrefixOp_zero, Finset.univ_eq_empty, Finset.sum_empty,
      zero_mul, Real.exp_zero]; exact ContinuousLinearMap.norm_id_le
  | succ k ih =>
    rw [SplittingScheme.stagePrefixOp_succ]
    refine ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _)
      (norm_nonneg _))).trans ?_
    refine (mul_le_mul (mul_le_mul (norm_exp_mul_ofReal_smul_le _ B hh)
      (norm_exp_mul_ofReal_smul_le _ A hh) (norm_nonneg _) (by positivity))
      (ih (Nat.le_of_succ_le hk)) (norm_nonneg _) (by positivity)).trans_eq ?_
    rw [← Real.exp_add, ← Real.exp_add, Fin.sum_univ_castSucc]
    congr 1; simp only [Fin.val_castSucc, Fin.val_last]; ring

/-- Single-step stability bound $\|\mathcal{S}_h^{(F)}\| \le e^{C h}$ for $h \ge 0$. -/
theorem SplittingScheme.norm_stepOp_le (S : SplittingScheme s) (A B : X →L[ℂ] X) {h : ℝ}
    (hh : 0 ≤ h) : ‖S.stepOp A B h‖ ≤ Real.exp (splittingStabilityConst S A B * h) := by
  rw [SplittingScheme.stepOp_def, SplittingScheme.complexStepOp_def]
  exact (norm_stagePrefixOp_le S A B hh s le_rfl).trans
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right _ _) hh))

private lemma norm_pow_le_exp_mul {T : X →L[ℂ] X} {C h : ℝ}
    (hT : ‖T‖ ≤ Real.exp (C * h)) (m : ℕ) : ‖T ^ m‖ ≤ Real.exp (C * ((m : ℝ) * h)) := by
  induction m with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, zero_mul, mul_zero, Real.exp_zero]
    exact ContinuousLinearMap.norm_id_le
  | succ m ih =>
    rw [pow_succ]
    refine (norm_mul_le _ _).trans ((mul_le_mul ih hT (norm_nonneg _) (by positivity)).trans_eq ?_)
    rw [← Real.exp_add]; push_cast; ring_nf

/-- Sharp global error bound at step $n$ for $h \ge 0$. -/
theorem norm_globalError_le (S : SplittingScheme s) (A B : X →L[ℂ] X) {h : ℝ} (hh : 0 ≤ h)
    (n : ℕ) (u₀ uInit : X) :
    ‖((S.stepOp A B h) ^ n) u₀ - ((exactStepOp A B h) ^ n) uInit‖ ≤
      Real.exp (splittingStabilityConst S A B * ((n : ℝ) * h)) *
        (‖u₀ - uInit‖ + (n : ℝ) * ‖S.localErrorOp A B h‖ * ‖uInit‖) := by
  set C := splittingStabilityConst S A B
  have hC : 0 ≤ C := splittingStabilityConst_nonneg S A B
  have hS := S.norm_stepOp_le A B hh
  have hE := norm_exactStepOp_le S A B hh
  rw [telescopic_error_eq]
  have hfirst : ‖((S.stepOp A B h) ^ n) (u₀ - uInit)‖ ≤
      Real.exp (C * ((n : ℝ) * h)) * ‖u₀ - uInit‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (norm_pow_le_exp_mul hS n) (norm_nonneg _))
  have hterm : ∀ k ∈ Finset.range n,
      ‖((S.stepOp A B h) ^ (n - 1 - k) * S.localErrorOp A B h * (exactStepOp A B h) ^ k) uInit‖ ≤
        Real.exp (C * ((n : ℝ) * h)) * (‖S.localErrorOp A B h‖ * ‖uInit‖) := by
    intro k hk
    have hklt : k < n := Finset.mem_range.mp hk
    have hexp_le :
        Real.exp (C * (((n - 1 - k : ℕ) : ℝ) * h)) * Real.exp (C * ((k : ℝ) * h)) ≤
          Real.exp (C * ((n : ℝ) * h)) := by
      rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
      have hreal : ((n - 1 - k : ℕ) : ℝ) + (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega)
      calc C * (((n - 1 - k : ℕ) : ℝ) * h) + C * ((k : ℝ) * h)
          = C * ((((n - 1 - k : ℕ) : ℝ) + (k : ℝ)) * h) := by ring
        _ ≤ C * ((n : ℝ) * h) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hreal hh) hC
    have hop : ‖(S.stepOp A B h) ^ (n - 1 - k) * S.localErrorOp A B h * (exactStepOp A B h) ^ k‖ ≤
        Real.exp (C * ((n : ℝ) * h)) * ‖S.localErrorOp A B h‖ := by
      have hmul := (norm_mul_le ((S.stepOp A B h) ^ (n - 1 - k) * S.localErrorOp A B h)
        ((exactStepOp A B h) ^ k)).trans
          (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      have hpow := mul_le_mul (norm_pow_le_exp_mul hS (n - 1 - k)) (norm_pow_le_exp_mul hE k)
        (norm_nonneg _) (by positivity)
      exact (hmul.trans_eq (by ring)).trans ((mul_le_mul_of_nonneg_right hpow
        (norm_nonneg _)).trans (mul_le_mul_of_nonneg_right hexp_le (norm_nonneg _)))
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      ((mul_le_mul_of_nonneg_right hop (norm_nonneg _)).trans_eq (mul_assoc _ _ _))
  have hsum : ‖∑ k ∈ Finset.range n,
      ((S.stepOp A B h) ^ (n - 1 - k) * S.localErrorOp A B h * (exactStepOp A B h) ^ k) uInit‖ ≤
      Real.exp (C * ((n : ℝ) * h)) * ((n : ℝ) * ‖S.localErrorOp A B h‖ * ‖uInit‖) := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans_eq ?_); simp; ring
  exact (norm_add_le _ _).trans ((add_le_add hfirst hsum).trans_eq (by ring))

/-- Uniform-grid specialization of the global error bound with elapsed-time prefactor
$e^{C (t_n - t_0)}$. -/
theorem norm_globalError_uniformGrid_le (S : SplittingScheme s) (A B : X →L[ℂ] X)
    {t₀ T : ℝ} (hT : t₀ ≤ T) (N n : ℕ) (u₀ uInit : X) :
    ‖((S.stepOp A B (uniformTimeStep t₀ T N)) ^ n) u₀ -
        ((exactStepOp A B (uniformTimeStep t₀ T N)) ^ n) uInit‖ ≤
      Real.exp (splittingStabilityConst S A B * (uniformGridPoint t₀ T N n - t₀)) *
        (‖u₀ - uInit‖ +
          (n : ℝ) * ‖S.localErrorOp A B (uniformTimeStep t₀ T N)‖ * ‖uInit‖) := by
  rw [uniformGridPoint_sub_initial]
  exact norm_globalError_le S A B (uniformTimeStep_nonneg hT) n u₀ uInit

/-- When $t_0 \ge 0$ and $t_0 \le T$, the elapsed-time prefactor $e^{C (t_n - t_0)}$ is bounded
above by $e^{C t_n}$. -/
theorem norm_globalError_uniformGrid_le_of_nonneg (S : SplittingScheme s) (A B : X →L[ℂ] X)
    {t₀ T : ℝ} (ht₀ : 0 ≤ t₀) (hT : t₀ ≤ T) (N n : ℕ) (u₀ uInit : X) :
    ‖((S.stepOp A B (uniformTimeStep t₀ T N)) ^ n) u₀ -
        ((exactStepOp A B (uniformTimeStep t₀ T N)) ^ n) uInit‖ ≤
      Real.exp (splittingStabilityConst S A B * uniformGridPoint t₀ T N n) *
        (‖u₀ - uInit‖ +
          (n : ℝ) * ‖S.localErrorOp A B (uniformTimeStep t₀ T N)‖ * ‖uInit‖) := by
  refine (norm_globalError_uniformGrid_le S A B hT N n u₀ uInit).trans ?_
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (by positivity)
  have hC := splittingStabilityConst_nonneg S A B; nlinarith

end NormedSpaceStability

/-- Global convergence order $O(h^p)$ on a complex Banach space. -/
theorem exists_globalError_bound_of_hasClassicalOrderOn {s : ℕ} {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (S : SplittingScheme s) (A B : X →L[ℂ] X) {t₀ T : ℝ} (hT : t₀ < T) {p : ℕ}
    (hord : S.HasClassicalOrderOn A B p) :
    ∃ K > 0, ∃ h₀ > 0, ∀ (N : ℕ), 0 < N → uniformTimeStep t₀ T N ≤ h₀ →
      ∀ (n : ℕ), n ≤ N → ∀ (u₀ uInit : X),
        ‖((S.stepOp A B (uniformTimeStep t₀ T N)) ^ n) u₀ -
            exactStepOp A B ((n : ℝ) * uniformTimeStep t₀ T N) uInit‖ ≤
          K * (‖u₀ - uInit‖ + ‖uInit‖ * (uniformTimeStep t₀ T N) ^ p) := by
  obtain ⟨c, hc⟩ := isBigO_iff.mp (SplittingScheme.hasClassicalOrderOn_iff _ _ _ _ |>.mp hord)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hc
  set c' : ℝ := max c 0
  set E : ℝ := Real.exp (splittingStabilityConst S A B * (T - t₀))
  set K : ℝ := E * max 1 (c' * (T - t₀))
  refine ⟨K, mul_pos (Real.exp_pos _) (lt_of_lt_of_le zero_lt_one (le_max_left _ _)),
    ε / 2, half_pos hε, fun N hN hh₀ n hn u₀ uInit ↦ ?_⟩
  set h := uniformTimeStep t₀ T N
  have hh_pos : 0 < h := uniformTimeStep_pos hT hN
  have hL_bound : ‖S.localErrorOp A B h‖ ≤ c' * h ^ (p + 1) := by
    have hb := hball (by rw [Real.dist_eq, sub_zero, abs_of_pos hh_pos]; linarith)
    rw [Real.norm_eq_abs, abs_pow, abs_of_pos hh_pos] at hb
    exact hb.trans (mul_le_mul_of_nonneg_right (le_max_left c 0) (by positivity))
  have hnh_le : (n : ℝ) * h ≤ T - t₀ := by
    have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    calc (n : ℝ) * h ≤ (N : ℝ) * h := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) hh_pos.le
      _ = T - t₀ := by dsimp [h]; rw [uniformTimeStep_def, mul_div_cancel₀ _ hN']
  have hexp_le : Real.exp (splittingStabilityConst S A B * ((n : ℝ) * h)) ≤ E :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hnh_le (splittingStabilityConst_nonneg S A B))
  rw [← exactStepOp_pow]
  refine (norm_globalError_le S A B hh_pos.le n u₀ uInit).trans ?_
  have hterm1 : ‖u₀ - uInit‖ ≤ max 1 (c' * (T - t₀)) * ‖u₀ - uInit‖ := by
    simpa using mul_le_mul_of_nonneg_right (le_max_left 1 (c' * (T - t₀))) (norm_nonneg _)
  have hterm2 : (n : ℝ) * ‖S.localErrorOp A B h‖ * ‖uInit‖ ≤
      max 1 (c' * (T - t₀)) * (‖uInit‖ * h ^ p) :=
    ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL_bound (Nat.cast_nonneg n))
      (norm_nonneg _)).trans_eq (by rw [pow_succ]; ring)).trans
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnh_le (le_max_right c 0))
        (by positivity)).trans (mul_le_mul_of_nonneg_right (le_max_right 1 _) (by positivity)))
  have hinner : ‖u₀ - uInit‖ + (n : ℝ) * ‖S.localErrorOp A B h‖ * ‖uInit‖ ≤
      max 1 (c' * (T - t₀)) * (‖u₀ - uInit‖ + ‖uInit‖ * h ^ p) := by linarith
  exact (mul_le_mul hexp_le hinner (by positivity) (Real.exp_pos _).le).trans_eq
    (by dsimp [K]; ring)

/-! ### 6. Counterexample to the Unshifted Exponential Prefactor $e^{C t_n}$ for $t_0 < 0$ -/

section NegativeInitialTimeCounterexample

/-- Negative-definite real symmetric matrix $A_{\mathrm{mat}} = \mathrm{diag}(-1, -7)$. -/
def counterexampleMatA : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(-1 : ℝ), 0], ![0, -7]]
/-- Negative-definite real symmetric matrix $B_{\mathrm{mat}} = [[-5, 4], [4, -5]]$. -/
def counterexampleMatB : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(-5 : ℝ), 4], ![4, -5]]

/-- `counterexampleMatA` is real symmetric. -/
theorem counterexampleMatA_isSymm : counterexampleMatA.IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- `counterexampleMatB` is real symmetric. -/
theorem counterexampleMatB_isSymm : counterexampleMatB.IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- `-counterexampleMatA` is strictly positive definite on $\mathbb{R}^2$. -/
theorem neg_counterexampleMatA_posDef : (-counterexampleMatA).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [counterexampleMatA]) fun x hx ↦ ?_
  have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra! h; exact hx (by ext i; fin_cases i <;> simp [h])
  rw [show star x ⬝ᵥ ((-counterexampleMatA) *ᵥ x) = (x 0) ^ 2 + 7 * (x 1) ^ 2 by
    simp [counterexampleMatA, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring]
  rcases hne with h0 | h1
  · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (x 1)]
  · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (x 0)]

/-- `-counterexampleMatB` is strictly positive definite on $\mathbb{R}^2$. -/
theorem neg_counterexampleMatB_posDef : (-counterexampleMatB).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [counterexampleMatB]) fun x hx ↦ ?_
  have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra! h; exact hx (by ext i; fin_cases i <;> simp [h])
  rw [show star x ⬝ᵥ ((-counterexampleMatB) *ᵥ x) = (x 0) ^ 2 + (x 1) ^ 2 + 4 * (x 0 - x 1) ^ 2 by
    simp [counterexampleMatB, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring]
  rcases hne with h0 | h1
  · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (x 1), sq_nonneg (x 0 - x 1)]
  · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (x 0), sq_nonneg (x 0 - x 1)]

/-- Bounded linear operator on `EuclideanSpace ℂ (Fin 2)` induced by `counterexampleMatA`. -/
noncomputable def counterexampleOpA : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (counterexampleMatA.map Complex.ofReal)
/-- Bounded linear operator on `EuclideanSpace ℂ (Fin 2)` induced by `counterexampleMatB`. -/
noncomputable def counterexampleOpB : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (counterexampleMatB.map Complex.ofReal)

private lemma idempotent_smul_pow_succ {𝔸 : Type*} [Ring 𝔸] [Algebra ℂ 𝔸] {P : 𝔸}
    (hP : P * P = P) (c : ℂ) (n : ℕ) : (c • P) ^ (n + 1) = (c ^ (n + 1)) • P := by
  induction n with
  | zero => simp
  | succ _ ih => rw [pow_succ, ih, smul_mul_smul_comm, hP, ← pow_succ]

private lemma exp_smul_idempotent {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸]
    {P : 𝔸} (hP : P * P = P) (c : ℂ) :
    NormedSpace.exp (c • P) = 1 + (Complex.exp c - 1) • P := by
  have hsumP := NormedSpace.expSeries_summable' (𝕂 := ℂ) (c • P)
  have hsumC := NormedSpace.expSeries_summable' (𝕂 := ℂ) c
  have hsumC_shift : Summable (fun n : ℕ ↦ ((n + 1)!⁻¹ : ℂ) * c ^ (n + 1)) := by
    simpa [smul_eq_mul] using (summable_nat_add_iff 1).mpr hsumC
  have hexpC : ∑' n : ℕ, ((n + 1)!⁻¹ : ℂ) * c ^ (n + 1) = Complex.exp c - 1 := by
    have h0 := hsumC.tsum_eq_zero_add
    rw [← congr_fun (NormedSpace.exp_eq_tsum ℂ) c, ← Complex.exp_eq_exp_ℂ] at h0
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, smul_eq_mul, mul_one] at h0
    linear_combination -h0
  rw [congr_fun (NormedSpace.exp_eq_tsum ℂ) (c • P), hsumP.tsum_eq_zero_add]
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul]; congr 1
  rw [show (fun n : ℕ ↦ ((n + 1)!⁻¹ : ℂ) • (c • P) ^ (n + 1)) =
      fun n : ℕ ↦ (((n + 1)!⁻¹ : ℂ) * c ^ (n + 1)) • P by
    ext n; rw [idempotent_smul_pow_succ hP, smul_smul]]
  simpa [hexpC] using (((ContinuousLinearMap.id ℂ ℂ).smulRight P).map_tsum hsumC_shift).symm

private lemma exp_real_neg_id_sub_idempotent (α β : ℝ) {P M : Matrix (Fin 2) (Fin 2) ℝ}
    (hP : P * P = P) (hM : M = (-α) • 1 + (-β) • P) :
    NormedSpace.exp (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (M.map Complex.ofReal)) =
      Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
        ((Real.exp (-α) • (1 + (Real.exp (-β) - 1) • P)).map Complex.ofReal) := by
  let e := Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
  let ψ : Matrix (Fin 2) (Fin 2) ℝ →+* Matrix (Fin 2) (Fin 2) ℂ :=
    RingHom.mapMatrix Complex.ofRealHom
  have hψ : ∀ X : Matrix (Fin 2) (Fin 2) ℝ, X.map Complex.ofReal = ψ X := fun _ ↦ rfl
  have hψs : ∀ (r : ℝ) (X : Matrix (Fin 2) (Fin 2) ℝ), ψ (r • X) = (r : ℂ) • ψ X := by
    intro r X; ext i j; simp [ψ]
  have hPe : e (ψ P) * e (ψ P) = e (ψ P) := by rw [← map_mul, ← map_mul, hP]
  let +nondep : NormedAlgebra ℚ (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :=
    .restrictScalars ℚ ℂ _
  have hcomm :
      Commute (((-α : ℝ) : ℂ) • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)))
        (((-β : ℝ) : ℂ) • e (ψ P)) := ((Commute.one_left _).smul_left _).smul_right _
  have hone :
      NormedSpace.exp
          (((-α : ℝ) : ℂ) • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) =
        (Real.exp (-α) : ℂ) • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) := by
    rw [← Algebra.algebraMap_eq_smul_one, ← NormedSpace.algebraMap_exp_comm,
      ← Complex.exp_eq_exp_ℂ, ← Complex.ofReal_exp, Algebra.algebraMap_eq_smul_one]
  rw [hψ, hM]; simp only [map_add, map_one, hψs, map_smul]
  rw [NormedSpace.exp_add_of_commute hcomm, hone, exp_smul_idempotent hPe, smul_mul_assoc, one_mul,
    ← Complex.ofReal_exp, hψ]
  change _ = e (ψ (Real.exp (-α) • (1 + (Real.exp (-β) - 1) • P)))
  simp only [hψs, map_add, map_one, map_smul, Complex.ofReal_sub, Complex.ofReal_one]

private lemma counterexample_localError_coord1 :
    let uInit : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 0]
    (((strangScheme.stepOp counterexampleOpA counterexampleOpB 1) uInit -
        (exactStepOp counterexampleOpA counterexampleOpB 1) uInit).ofLp 1) =
      (((1 / 4 : ℝ) * (Real.exp (-2) + Real.exp (-8) - Real.exp (-10) - Real.exp (-16)) -
          (2 / 5 : ℝ) * (Real.exp (-4) - Real.exp (-14)) : ℝ) : ℂ) := by
  dsimp only
  let e := Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
  let ψ : Matrix (Fin 2) (Fin 2) ℝ →+* Matrix (Fin 2) (Fin 2) ℂ :=
    RingHom.mapMatrix Complex.ofRealHom
  let P₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 0], ![0, 1]]
  let P₂ : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • Matrix.of ![![1, -1], ![-1, 1]]
  let P₃ : Matrix (Fin 2) (Fin 2) ℝ := (1 / 5 : ℝ) • Matrix.of ![![1, -2], ![-2, 4]]
  have hP₁ : P₁ * P₁ = P₁ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [P₁, Matrix.mul_apply, Fin.sum_univ_two]
  have hP₂ : P₂ * P₂ = P₂ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [P₂, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hP₃ : P₃ * P₃ = P₃ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [P₃, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hexpA := exp_real_neg_id_sub_idempotent 1 6 hP₁ (M := counterexampleMatA)
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [counterexampleMatA, P₁]; norm_num)
  have hexpB := exp_real_neg_id_sub_idempotent (1 / 2) 4 hP₂ (M := (1 / 2 : ℝ) • counterexampleMatB)
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [counterexampleMatB, P₂] <;> norm_num)
  have hexpAB := exp_real_neg_id_sub_idempotent 4 10 hP₃
    (M := counterexampleMatA + counterexampleMatB)
    (by ext i j; fin_cases i <;> fin_cases j <;>
      simp [counterexampleMatA, counterexampleMatB, P₃] <;> norm_num)
  have hB_half : ((1 : ℂ) / 2) • counterexampleOpB =
      e (((1 / 2 : ℝ) • counterexampleMatB).map Complex.ofReal) := by
    change ((1 : ℂ) / 2) • e (ψ counterexampleMatB) = e (ψ ((1 / 2 : ℝ) • counterexampleMatB))
    rw [← map_smul]; congr 1; ext i j; simp [ψ]
  have hAB_one : (1 : ℂ) • (counterexampleOpA + counterexampleOpB) =
      e ((counterexampleMatA + counterexampleMatB).map Complex.ofReal) := by
    rw [one_smul]
    change e (ψ counterexampleMatA) + e (ψ counterexampleMatB) =
      e (ψ (counterexampleMatA + counterexampleMatB))
    rw [← map_add, ← map_add]
  let EAr := Real.exp (-1) • (1 + (Real.exp (-6) - 1) • P₁)
  let EBr := Real.exp (-(1 / 2 : ℝ)) • (1 + (Real.exp (-4) - 1) • P₂)
  let EABr := Real.exp (-4) • (1 + (Real.exp (-10) - 1) • P₃)
  have hstep : strangScheme.stepOp counterexampleOpA counterexampleOpB 1 =
      e (ψ (EBr * EAr * EBr)) := by
    rw [strangScheme_stepOp, Complex.ofReal_one, one_smul, hB_half, hexpB]
    rw [show counterexampleOpA = e (counterexampleMatA.map Complex.ofReal) from rfl, hexpA]
    change e (ψ EBr) * e (ψ EAr) * e (ψ EBr) = e (ψ (EBr * EAr * EBr))
    rw [← map_mul, ← map_mul, ← map_mul, ← map_mul]
  have hexact : exactStepOp counterexampleOpA counterexampleOpB 1 = e (ψ EABr) := by
    rw [exactStepOp_def, exactComplexStepOp_def, Complex.ofReal_one, hAB_one, hexpAB]; rfl
  change ((strangScheme.stepOp counterexampleOpA counterexampleOpB 1) (WithLp.toLp 2 ![1, 0])).ofLp
      1 - ((exactStepOp counterexampleOpA counterexampleOpB 1) (WithLp.toLp 2 ![1, 0])).ofLp 1 = _
  rw [hstep, hexact]
  have hvec : ∀ M : Matrix (Fin 2) (Fin 2) ℝ,
      ((e (ψ M)) (WithLp.toLp 2 ![1, 0])).ofLp 1 = (M 1 0 : ℂ) := fun M ↦ by
    simp [e, ψ, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [hvec, hvec, ← Complex.ofReal_sub]; congr 1
  set x : ℝ := Real.exp (-(1 / 2 : ℝ))
  have hx : ∀ k : ℕ, Real.exp (-(k : ℝ) / 2) = x ^ k := fun k ↦ by
    dsimp [x]; rw [← Real.exp_nat_mul]; congr 1; ring
  have he : ∀ (r : ℝ) (k : ℕ), r = -(k : ℝ) / 2 → Real.exp r = x ^ k := fun r k hr ↦ hr ▸ hx k
  simp only [EAr, EBr, EABr, P₁, P₂, P₃, Matrix.mul_apply, Fin.sum_univ_two, Matrix.add_apply,
    Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, smul_eq_mul]
  rw [show Real.exp (-(1 / 2 : ℝ)) = x from rfl, he (-1) 2 (by norm_num), he (-2) 4 (by norm_num),
    he (-4) 8 (by norm_num), he (-6) 12 (by norm_num), he (-8) 16 (by norm_num),
    he (-10) 20 (by norm_num), he (-14) 28 (by norm_num), he (-16) 32 (by norm_num)]
  norm_num; ring

/-- Concrete refutation of the unshifted global error prefactor $e^{C t_n}$ on negative time
intervals $t_0 < T < 0$: on `EuclideanSpace ℂ (Fin 2)` with negative-definite real-symmetric
operators `counterexampleOpA` and `counterexampleOpB`, `strangScheme`, $t_0 = -11 < T = -10 < 0$,
$N = 1$, $n = 1$, and $u_0 = u_{\mathrm{init}} = (1, 0)^{\mathsf{T}}$, the unshifted bound fails. -/
theorem not_unshifted_globalError_bound_neg_initial :
    let X := EuclideanSpace ℂ (Fin 2)
    let A := counterexampleOpA
    let B := counterexampleOpB
    let t₀ : ℝ := -11
    let T : ℝ := -10
    let h := uniformTimeStep t₀ T 1
    let uInit : X := WithLp.toLp 2 ![1, 0]
    ¬ (‖((strangScheme.stepOp A B h) ^ 1) uInit - ((exactStepOp A B h) ^ 1) uInit‖ ≤
        Real.exp (splittingStabilityConst strangScheme A B * uniformGridPoint t₀ T 1 1) *
          (‖uInit - uInit‖ + (1 : ℝ) * ‖strangScheme.localErrorOp A B h‖ * ‖uInit‖)) := by
  dsimp only
  set A := counterexampleOpA; set B := counterexampleOpB
  set uInit : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hh : uniformTimeStep (-11) (-10) 1 = 1 := by rw [uniformTimeStep_def]; norm_num
  have ht₁ : uniformGridPoint (-11) (-10) 1 1 = -10 := by rw [uniformGridPoint_def, hh]; norm_num
  have hu_norm : ‖uInit‖ = 1 := by rw [PiLp.norm_eq_of_L2]; simp [uInit, Fin.sum_univ_two]
  rw [hh, ht₁, pow_one, pow_one, sub_self, norm_zero, zero_add, one_mul, hu_norm, mul_one]
  have he_gt_two : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
  have he2_gt_four : (4 : ℝ) < Real.exp 2 := by
    have hsq := pow_lt_pow_left₀ he_gt_two (by norm_num) (n := 2) (by norm_num)
    have hexp2 : (Real.exp 1) ^ 2 = Real.exp 2 := by rw [sq, ← Real.exp_add]; norm_num
    linarith
  have he_neg4_lt : Real.exp (-4) < (1 / 4 : ℝ) * Real.exp (-2) := by
    have hmul := mul_lt_mul_of_pos_right he2_gt_four (Real.exp_pos (-4))
    rw [show Real.exp 2 * Real.exp (-4) = Real.exp (-2) by rw [← Real.exp_add]; norm_num] at hmul
    linarith
  have he_neg2_lt : Real.exp (-2) < 1 / 4 := by
    have hmul := mul_lt_mul_of_pos_right he2_gt_four (Real.exp_pos (-2))
    rw [← Real.exp_add] at hmul; norm_num at hmul; linarith
  have htail_pos : 0 < Real.exp (-8) - Real.exp (-10) - Real.exp (-16) := by
    have he8_lt : Real.exp (-8) < Real.exp (-2) := Real.exp_lt_exp.mpr (by norm_num)
    have hprod := mul_lt_mul_of_pos_left (by linarith : Real.exp (-2) + Real.exp (-8) < 1)
      (Real.exp_pos (-8))
    rw [mul_add, ← Real.exp_add, ← Real.exp_add] at hprod; norm_num at hprod; linarith
  have hlhs_lower : (3 / 20 : ℝ) * Real.exp (-2) <
      ‖(strangScheme.stepOp A B 1) uInit - (exactStepOp A B 1) uInit‖ := by
    have hcoord_le := PiLp.norm_apply_le
      ((strangScheme.stepOp A B 1) uInit - (exactStepOp A B 1) uInit) 1
    rw [counterexample_localError_coord1, Complex.norm_real, Real.norm_eq_abs] at hcoord_le
    have hdiff_gt : (3 / 20 : ℝ) * Real.exp (-2) <
        (1 / 4 : ℝ) * (Real.exp (-2) + Real.exp (-8) - Real.exp (-10) - Real.exp (-16)) -
          (2 / 5 : ℝ) * (Real.exp (-4) - Real.exp (-14)) := by
      have := Real.exp_pos (-14); linarith
    exact (hdiff_gt.trans_le (le_abs_self _)).trans_le hcoord_le
  set C := splittingStabilityConst strangScheme A B
  have hA_norm_ge : 1 ≤ ‖A‖ := by
    have hAu : A uInit = -uInit := by
      ext i; fin_cases i <;>
        simp [A, counterexampleOpA, counterexampleMatA, uInit, Matrix.mulVec, dotProduct,
          Fin.sum_univ_two]
    have hle := ContinuousLinearMap.le_opNorm A uInit
    rwa [hAu, norm_neg, hu_norm, mul_one] at hle
  have hC_ge_one : 1 ≤ C := (by linarith [norm_nonneg B] : 1 ≤ ‖A‖ + ‖B‖).trans (le_max_left _ _)
  have hL_le : ‖strangScheme.localErrorOp A B 1‖ ≤ 2 * Real.exp C := by
    rw [SplittingScheme.localErrorOp_def]
    have hS1 := strangScheme.norm_stepOp_le A B zero_le_one
    have hE1 := norm_exactStepOp_le strangScheme A B zero_le_one
    rw [mul_one] at hS1 hE1; exact (norm_sub_le _ _).trans (by linarith)
  have hrhs_upper :
      Real.exp (C * (-10)) * ‖strangScheme.localErrorOp A B 1‖ ≤ 2 * Real.exp (-9) := by
    calc Real.exp (C * (-10)) * ‖strangScheme.localErrorOp A B 1‖
        ≤ Real.exp (C * (-10)) * (2 * Real.exp C) :=
          mul_le_mul_of_nonneg_left hL_le (Real.exp_pos _).le
      _ = 2 * Real.exp (-9 * C) := by rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
      _ ≤ 2 * Real.exp (-9) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
  have hrhs_lt_lhs : 2 * Real.exp (-9) < (3 / 20 : ℝ) * Real.exp (-2) := by
    have he7 : (128 : ℝ) < Real.exp 7 := by
      have hpow := pow_lt_pow_left₀ he_gt_two (by norm_num) (n := 7) (by norm_num)
      have hexp7 : (Real.exp 1) ^ 7 = Real.exp 7 := by rw [← Real.exp_nat_mul]; norm_num
      norm_num at hpow; linarith
    have hmul := mul_lt_mul_of_pos_right he7 (Real.exp_pos (-9))
    rw [show Real.exp 7 * Real.exp (-9) = Real.exp (-2) by rw [← Real.exp_add]; norm_num] at hmul
    have := Real.exp_pos (-9); linarith
  linarith

end NegativeInitialTimeCounterexample

end Papers.arxiv_2401_04196
