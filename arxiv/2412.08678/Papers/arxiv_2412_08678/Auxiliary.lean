

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleg Mushkarov, Nikolai Nikolov, "A Picard
   little theorem for entire functions of matrices", arXiv:2412.08678,
   https://arxiv.org/abs/2412.08678, DOI: https://doi.org/10.4171/EM/562. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.EntireCalculusComposition
public import PaperLib.Analysis.Nevanlinna.AttainedRamification
public import Papers.arxiv_2412_08678.JordanLoci

import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Analysis.Meromorphic.Divisor
import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# Auxiliary Matrix and Value-Distribution Facts for Matrix Picard

This module formalizes Section 2 (Facts 1–7) and the Section 3 matrix-evaluation bridges of Oleg
Mushkarov and Nikolai Nikolov, *"A Picard little theorem for entire functions of matrices"*
(`Elem. Math.` 81 (2026), 34–39, `arXiv:2412.08678`, DOI `10.4171/EM/562`), built directly atop
`Matrix.entireEval`, `Matrix.upperJordanBlock`, `Matrix.jordanNormalMatrix`,
`Matrix.IsSimilar`, and `Complex.IsAttainedTotallyRamified`:

1. **Auxiliary algebraic and analytic facts (Facts 1–7)**: conjugation invariance, Jordan-block
   Taylor matrix formula, block-diagonal commutation, superdiagonal powers, single-block
   similarity criterion (including literal counterexamples at `n = 0, 1`), Nevanlinna's bound on
   attained totally ramified values and exact multiplicity `2` roots, and exclusion of attained
   totally ramified values when omitting a value (plus `exp` discrepancy witness).
2. **Section 3 solver and Jordan-block obstruction bridges**: blockwise Jordan-form preimage
   solver for `Matrix.entireEval f`, non-membership of `E_a` when `f` omits `a`, unattainability
   of `Matrix.upperJordanBlock n a` (`n ≥ 2`) for totally ramified `a`, non-trivial Jordan blocks
   from roots of multiplicity `< n`, and absence of non-trivial `a`-Jordan blocks in the image when
   all `a`-points have multiplicity `≥ n`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2412.08678`):
* Section 2, Fact 1: `fact1_entireEval_conj`.
* Section 2, Fact 2: `fact2_entireEval_upperJordanBlock_eq_sum`,
  `fact2_entireEval_upperJordanBlock_apply`.
* Section 2, Fact 3: `fact3_entireEval_sigmaBlockDiag`,
  `fact3_entireEval_blockDiagonal'`, `fact3_entireEval_blockDiagonal`.
* Section 2, Fact 4: `fact4_upperTriangular_superdiagonal_pow`.
* Section 2, Fact 5: `fact5_diag_eq_of_isSimilar_upperJordanBlock`,
  `fact5_isSimilar_upperJordanBlock_of_superdiag_ne_zero`,
  `fact5_upperTriangular_similar_single_jordanBlock_iff`, `fact5_literal_counterexample_zero`,
  `fact5_literal_counterexample_one`.
* Section 2, Fact 6 (`main.tex:259-262`): `fact6_card_attainedTotallyRamified_le_two`,
  `fact6_ncard_attainedTotallyRamifiedValues_le_two`, `fact6_exists_zeroMultiplicity_eq_two`.
* Section 2, Fact 7 (`main.tex:265-266`): `fact7_not_isAttainedTotallyRamified_of_omits`,
  `exp_omits_zero_yet_isTotallyRamifiedValue`.

## Formalization Notes

See `README.md#formalization-notes` (#1–#3).
-/

public section

namespace Papers.arxiv_2412_08678

/-! ### Section 2: Matrix and Analytic Auxiliary Facts (Facts 1–7) -/

section AuxiliaryFacts

/-- **Fact 1 (`main.tex:187-189`)**: similarity equivariance of entire matrix evaluation,
`f(P⁻¹ X P) = P⁻¹ f(X) P` for every entire function `f : ℂ → ℂ` and `P ∈ GL_n(ℂ)`. -/
theorem fact1_entireEval_conj {n : ℕ} {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (X : Matrix (Fin n) (Fin n) ℂ) (P : (Matrix (Fin n) (Fin n) ℂ)ˣ) :
    Matrix.entireEval f
        ((↑P⁻¹ : Matrix (Fin n) (Fin n) ℂ) * X * (P : Matrix (Fin n) (Fin n) ℂ)) =
      (↑P⁻¹ : Matrix (Fin n) (Fin n) ℂ) * Matrix.entireEval f X *
        (P : Matrix (Fin n) (Fin n) ℂ) :=
  Matrix.entireEval_units_conj hf P⁻¹ X

/-- **Fact 2 (polynomial shift sum, `main.tex:191-210`)**: on `Matrix.upperJordanBlock k a`,
`Matrix.entireEval f` evaluates to
`∑ r ∈ Finset.range k, (iteratedDeriv r f a / r!) • TauCeti.superdiagonalShift k ^ r`. -/
theorem fact2_entireEval_upperJordanBlock_eq_sum {k : ℕ} {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (a : ℂ) :
    Matrix.entireEval f (Matrix.upperJordanBlock k a) =
      ∑ r ∈ Finset.range k,
        (iteratedDeriv r f a / (r.factorial : ℂ)) • TauCeti.superdiagonalShift k ^ r :=
  Matrix.entireEval_upperJordanBlock_eq_sum hf a

/-- **Fact 2 (entrywise, `main.tex:191-210`)**: the `(i, j)` entry of
`Matrix.entireEval f (Matrix.upperJordanBlock k a)` equals `f^{(j - i)}(a) / (j - i)!` for
`i ≤ j`, and `0` for `j < i`. -/
theorem fact2_entireEval_upperJordanBlock_apply {k : ℕ} {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (a : ℂ) (i j : Fin k) :
    Matrix.entireEval f (Matrix.upperJordanBlock k a) i j =
      if (i : ℕ) ≤ j then
        iteratedDeriv ((j : ℕ) - (i : ℕ)) f a / (((j : ℕ) - (i : ℕ)).factorial : ℂ)
      else 0 :=
  Matrix.entireEval_upperJordanBlock_apply hf a i j

/-- **Fact 3 (sigma-block diagonal, `main.tex:214-217`)**: `Matrix.entireEval` commutes with
`Matrix.sigmaBlockDiag`. -/
theorem fact3_entireEval_sigmaBlockDiag {p n : ℕ} (r : Fin p → ℕ) (hsum : ∑ i, r i = n)
    {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (B : ∀ i, Matrix (Fin (r i)) (Fin (r i)) ℂ) :
    Matrix.entireEval f (Matrix.sigmaBlockDiag r hsum B) =
      Matrix.sigmaBlockDiag r hsum fun i ↦ Matrix.entireEval f (B i) :=
  Matrix.entireEval_sigmaBlockDiag r hsum hf B

/-- **Fact 3 (general dependent blocks, `main.tex:214-217`)**: `Matrix.entireEval` commutes with
block-diagonal matrices along any block index equivalence `e : (Σ s, Fin (d s)) ≃ Fin n`. -/
theorem fact3_entireEval_blockDiagonal' {m n : ℕ} {d : Fin m → ℕ}
    (e : (Σ s, Fin (d s)) ≃ Fin n) {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (B : ∀ s, Matrix (Fin (d s)) (Fin (d s)) ℂ) :
    Matrix.entireEval f ((Matrix.blockDiagonal' B).reindex e e) =
      (Matrix.blockDiagonal' fun s ↦ Matrix.entireEval f (B s)).reindex e e := by
  rw [Matrix.entireEval_reindex hf e, Matrix.entireEval_blockDiagonal' hf B]

/-- **Fact 3 (homogeneous blocks, `main.tex:214-217`)**: `Matrix.entireEval` commutes with
homogeneous `Matrix.blockDiagonal` reindexed via `finProdFinEquiv`. -/
theorem fact3_entireEval_blockDiagonal {m k : ℕ} {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (B : Fin m → Matrix (Fin k) (Fin k) ℂ) :
    Matrix.entireEval f ((Matrix.blockDiagonal B).reindex finProdFinEquiv finProdFinEquiv) =
      (Matrix.blockDiagonal fun s ↦ Matrix.entireEval f (B s)).reindex
        finProdFinEquiv finProdFinEquiv := by
  rw [Matrix.entireEval_reindex hf finProdFinEquiv, Matrix.entireEval_blockDiagonal hf B]

/-- **Fact 4 (`main.tex:230-234`)**: if `A : Matrix (Fin n) (Fin n) ℂ` is upper triangular with
zero diagonal and constant superdiagonal `a`, then for `1 ≤ k ≤ n - 1`, diagonals `1, ..., k - 1`
of `A ^ k` vanish and the `k`-th superdiagonal of `A ^ k` is constantly `a ^ k`. -/
theorem fact4_upperTriangular_superdiagonal_pow {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hU : A.IsUpperTriangular) (h0 : ∀ i, A i i = 0) {a : ℂ}
    (h1 : ∀ (i j : Fin n), (j : ℕ) = i + 1 → A i j = a) {k : ℕ} (hk1 : 1 ≤ k)
    (hkn : k ≤ n - 1) :
    (∀ r, 1 ≤ r → r < k → ∀ (i j : Fin n), (j : ℕ) = i + r → (A ^ k) i j = 0) ∧
      (∀ (i j : Fin n), (j : ℕ) = i + k → (A ^ k) i j = a ^ k) :=
  Matrix.upperTriangular_superdiagonal_pow hU h0 h1 hk1 hkn

/-- **Fact 5 (diagonal equality, all `n : ℕ`, `main.tex:246-247`)**: any upper-triangular
matrix similar to `Matrix.upperJordanBlock n lam` has constant diagonal `lam`. -/
theorem fact5_diag_eq_of_isSimilar_upperJordanBlock {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hU : A.IsUpperTriangular) {lam : ℂ}
    (hsim : Matrix.IsSimilar A (Matrix.upperJordanBlock n lam)) :
    ∀ i : Fin n, A i i = lam :=
  Matrix.diag_eq_of_isSimilar_upperJordanBlock A hU hsim

/-- **Fact 5 (sufficiency, all `n : ℕ`, `main.tex:239-243`)**: if `A` is upper triangular with
constant diagonal `lam` and constant nonzero superdiagonal `a ≠ 0`, then
`Matrix.IsSimilar A (Matrix.upperJordanBlock n lam)`. -/
theorem fact5_isSimilar_upperJordanBlock_of_superdiag_ne_zero {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℂ} (hU : A.IsUpperTriangular) {a lam : ℂ}
    (hdiag : ∀ i : Fin n, A i i = lam)
    (h1 : ∀ (i j : Fin n), (j : ℕ) = i + 1 → A i j = a) (ha : a ≠ 0) :
    Matrix.IsSimilar A (Matrix.upperJordanBlock n lam) :=
  Matrix.isSimilar_upperJordanBlock_of_superdiag_ne_zero A hU lam a hdiag h1 ha

/-- **Fact 5 (equivalence for `n ≥ 2`, `main.tex:239-243`)**: an `n × n` (`n ≥ 2`)
upper-triangular complex matrix `A` with constant superdiagonal `a` is similar to a single Jordan
block `Matrix.upperJordanBlock n lam` iff `a ≠ 0` and every diagonal entry equals `lam`. -/
theorem fact5_upperTriangular_similar_single_jordanBlock_iff {n : ℕ} (hn : 2 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℂ} (hU : A.IsUpperTriangular) {a lam : ℂ}
    (h1 : ∀ (i j : Fin n), (j : ℕ) = i + 1 → A i j = a) :
    Matrix.IsSimilar A (Matrix.upperJordanBlock n lam) ↔ a ≠ 0 ∧ ∀ i, A i i = lam :=
  Matrix.isSimilar_upperJordanBlock_iff_of_superdiag hn A hU a lam h1

/-- Discrepancy witness for literal Fact 5 (`main.tex:239-243`) at `n = 0`: the `0 × 0` zero
matrix satisfies all literal hypotheses with `a = 0`, `lam = 0` and is similar to
`Matrix.upperJordanBlock 0 0`, yet `¬ (0 ≠ 0)`. -/
theorem fact5_literal_counterexample_zero :
    let A : Matrix (Fin 0) (Fin 0) ℂ := 0
    A.IsUpperTriangular ∧
      (∀ i j : Fin 0, (j : ℕ) = (i : ℕ) + 1 → A i j = (0 : ℂ)) ∧
      Matrix.IsSimilar A (Matrix.upperJordanBlock 0 (0 : ℂ)) ∧
      ¬ ((0 : ℂ) ≠ 0 ∧ ∀ i : Fin 0, A i i = (0 : ℂ)) := by
  refine ⟨fun i _ _ ↦ i.elim0, fun i _ _ ↦ i.elim0, ?_, fun h ↦ h.1 rfl⟩
  exact Matrix.isSimilar_iff.mpr ⟨1, by ext i; exact i.elim0⟩

/-- Discrepancy witness for literal Fact 5 (`main.tex:239-243`) at `n = 1`: the `1 × 1` zero
matrix satisfies all literal hypotheses with `a = 0`, `lam = 0` and is similar to
`Matrix.upperJordanBlock 1 0`, yet `¬ (0 ≠ 0)`. -/
theorem fact5_literal_counterexample_one :
    let A : Matrix (Fin 1) (Fin 1) ℂ := 0
    A.IsUpperTriangular ∧
      (∀ i j : Fin 1, (j : ℕ) = (i : ℕ) + 1 → A i j = (0 : ℂ)) ∧
      Matrix.IsSimilar A (Matrix.upperJordanBlock 1 (0 : ℂ)) ∧
      ¬ ((0 : ℂ) ≠ 0 ∧ ∀ i : Fin 1, A i i = (0 : ℂ)) := by
  refine ⟨fun i j hij ↦ absurd hij (by omega), fun i j hij ↦ by omega, ?_, fun h ↦ h.1 rfl⟩
  refine Matrix.isSimilar_iff.mpr ⟨1, ?_⟩
  ext i j
  fin_cases i; fin_cases j
  simp [Matrix.upperJordanBlock_apply]

/-- **Fact 6 (three-value exclusion, `main.tex:259-262`)**: any entire function `f : ℂ → ℂ` has at
most two attained totally ramified values. -/
theorem fact6_card_attainedTotallyRamified_le_two {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (a b c : ℂ) (ha : Complex.IsAttainedTotallyRamified f a)
    (hb : Complex.IsAttainedTotallyRamified f b) (hc : Complex.IsAttainedTotallyRamified f c) :
    a = b ∨ a = c ∨ b = c :=
  Complex.card_attainedTotallyRamified_le_two_of_entire hf a b c ha hb hc

/-- **Fact 6 (cardinality form, `main.tex:259-262`)**:
`(Complex.attainedTotallyRamifiedValues f).ncard ≤ 2` for every entire function `f : ℂ → ℂ`. -/
theorem fact6_ncard_attainedTotallyRamifiedValues_le_two {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    (Complex.attainedTotallyRamifiedValues f).ncard ≤ 2 :=
  Complex.ncard_attainedTotallyRamifiedValues_le_two_of_entire hf

/-- **Fact 6 (multiplicity-2 roots, `main.tex:259-262`)**: if an entire function `f : ℂ → ℂ` has
two distinct attained totally ramified values `a ≠ b`, then both `f(z) = a` and `f(z) = b` have
a root of zero multiplicity `2`. -/
theorem fact6_exists_zeroMultiplicity_eq_two {f : ℂ → ℂ} (hf : Differentiable ℂ f) {a b : ℂ}
    (hab : a ≠ b) (ha : Complex.IsAttainedTotallyRamified f a)
    (hb : Complex.IsAttainedTotallyRamified f b) :
    (∃ z, f z = a ∧ ValueDistribution.zeroMultiplicity (fun w ↦ f w - a) z = 2) ∧
      (∃ z, f z = b ∧ ValueDistribution.zeroMultiplicity (fun w ↦ f w - b) z = 2) :=
  Complex.exists_zeroMultiplicity_eq_two_of_two_attainedTotallyRamified hf hab ha hb

/-- **Fact 7 (`main.tex:265-266`)**: if a non-constant entire function `f : ℂ → ℂ` omits a value
`a`, then it has no attained totally ramified values. -/
theorem fact7_not_isAttainedTotallyRamified_of_omits {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hnc : ¬ ∃ c : ℂ, ∀ z, f z = c) {a : ℂ} (ha : ∀ z, f z ≠ a) (b : ℂ) :
    ¬ Complex.IsAttainedTotallyRamified f b :=
  Complex.not_isAttainedTotallyRamified_of_omits hf hnc ha b

/-- Discrepancy witness for Fact 7 (`main.tex:265-266`) under the literal prose definition at
`main.tex:90-92`: `Complex.exp` is non-constant entire and omits `0`, yet `0` vacuously satisfies
`Complex.IsTotallyRamifiedValue Complex.exp 0` (while failing
`Complex.IsAttainedTotallyRamified`). -/
theorem exp_omits_zero_yet_isTotallyRamifiedValue :
    Differentiable ℂ Complex.exp ∧
      (¬ ∃ c : ℂ, ∀ z, Complex.exp z = c) ∧
      (∀ z : ℂ, Complex.exp z ≠ 0) ∧
      Complex.IsTotallyRamifiedValue Complex.exp 0 ∧
      ¬ Complex.IsAttainedTotallyRamified Complex.exp 0 := by
  refine ⟨Complex.differentiable_exp, ?_, Complex.exp_ne_zero, ?_, ?_⟩
  · rintro ⟨c, hc⟩
    have h0 := hc 0
    have h1 := hc (Real.pi * Complex.I)
    rw [Complex.exp_zero] at h0
    rw [Complex.exp_pi_mul_I] at h1
    exact (by norm_num : (1 : ℂ) ≠ -1) (h0.trans h1.symm)
  · rw [Complex.isTotallyRamifiedValue_iff]
    intro z hz
    exact False.elim (Complex.exp_ne_zero z hz)
  · rw [← Complex.mem_attainedTotallyRamifiedValues, Complex.attainedTotallyRamifiedValues_exp]
    exact Set.notMem_empty 0

end AuxiliaryFacts

/-! ### Section 3 Bridges: Zero Multiplicities, Jordan-Block Preimages, and Obstructions -/

section Section3Bridges

private lemma iteratedDeriv_sub_const_of_pos {f : ℂ → ℂ} (a : ℂ) {r : ℕ} (hr : 1 ≤ r) :
    iteratedDeriv r (fun w ↦ f w - a) = iteratedDeriv r f := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  rw [iteratedDeriv_succ', iteratedDeriv_succ',
    show deriv (fun w ↦ f w - a) = deriv f from funext fun _ ↦ deriv_sub_const a]

/-- Converts `analyticOrderAt (f · - a) z` into `ValueDistribution.zeroMultiplicity`. -/
theorem analyticOrderAt_sub_eq_zeroMultiplicity {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {a : ℂ} (hne : f ≠ fun _ ↦ a) (z : ℂ) :
    analyticOrderAt (fun w ↦ f w - a) z =
      (ValueDistribution.zeroMultiplicity (fun w ↦ f w - a) z : ENat) := by
  let g : ℂ → ℂ := fun w ↦ f w - a
  have hg_diff : Differentiable ℂ g := hf.sub_const a
  have hg_mer : Meromorphic g := fun w ↦ (hg_diff.analyticAt w).meromorphicAt
  have hg_ne : ∃ w : ℂ, g w ≠ 0 := by
    by_contra! hall
    exact hne (funext fun w ↦ sub_eq_zero.mp (hall w))
  have hntop : analyticOrderAt g z ≠ ⊤ :=
    ValueDistribution.entire_analyticOrderAt_ne_top hg_diff hg_ne z
  have hmult : ValueDistribution.zeroMultiplicity g z = analyticOrderNatAt g z := by
    rw [ValueDistribution.zeroMultiplicity_def,
      MeromorphicOn.divisor_eq_analyticOrderNatAt hg_mer.meromorphicOn (hg_diff.analyticAt z)
        (Set.mem_univ z),
      Int.toNat_natCast]
  change analyticOrderAt g z = (ValueDistribution.zeroMultiplicity g z : ENat)
  rw [hmult, Nat.cast_analyticOrderNatAt hntop]

/-- If `f(z) = a` and `1 ≤ r < ValueDistribution.zeroMultiplicity (fun w ↦ f w - a) z`, then
`iteratedDeriv r f z = 0`. -/
theorem iteratedDeriv_eq_zero_of_lt_zeroMultiplicity {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {a : ℂ} (hne : f ≠ fun _ ↦ a) {z : ℂ} {r : ℕ} (hr1 : 1 ≤ r)
    (hr : r < ValueDistribution.zeroMultiplicity (fun w ↦ f w - a) z) :
    iteratedDeriv r f z = 0 := by
  let g : ℂ → ℂ := fun w ↦ f w - a
  have hg_an : AnalyticAt ℂ g z := (hf.sub_const a).analyticAt z
  have hle : ((ValueDistribution.zeroMultiplicity g z : ℕ) : ENat) ≤ analyticOrderAt g z := by
    rw [analyticOrderAt_sub_eq_zeroMultiplicity hf hne z]
  have hforall := (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hg_an).mp hle r hr
  rwa [iteratedDeriv_sub_const_of_pos a hr1] at hforall

/-- At a root `z` of `f(z) = a` with multiplicity `m = zeroMultiplicity (fun w ↦ f w - a) z`,
the `m`-th derivative `iteratedDeriv m f z` is nonzero. -/
theorem iteratedDeriv_zeroMultiplicity_ne_zero {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {a : ℂ} (hne : f ≠ fun _ ↦ a) {z : ℂ} (hfz : f z = a) :
    iteratedDeriv (ValueDistribution.zeroMultiplicity (fun w ↦ f w - a) z) f z ≠ 0 := by
  let g : ℂ → ℂ := fun w ↦ f w - a
  set m := ValueDistribution.zeroMultiplicity g z
  have hg_an : AnalyticAt ℂ g z := (hf.sub_const a).analyticAt z
  have hord : analyticOrderAt g z = (m : ENat) :=
    analyticOrderAt_sub_eq_zeroMultiplicity hf hne z
  have hne0 : analyticOrderAt g z ≠ 0 :=
    hg_an.analyticOrderAt_eq_zero.not.mpr (not_not.mpr (sub_eq_zero.mpr hfz))
  have hm1 : 1 ≤ m := by
    by_contra hlt
    have hm0 : m = 0 := by omega
    exact hne0 (by simp [hord, hm0])
  have hnz := (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero hg_an).mp hord |>.2
  rwa [iteratedDeriv_sub_const_of_pos a hm1] at hnz

private lemma isUpperTriangular_entireEval_upperJordanBlock_sub {d : ℕ} {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (lam a : ℂ) :
    (Matrix.entireEval f (Matrix.upperJordanBlock d lam) -
        a • (1 : Matrix (Fin d) (Fin d) ℂ)).IsUpperTriangular := by
  intro i j hij
  have hne : i ≠ j := ne_of_gt hij
  rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    ite_eq_right_iff.mpr (fun h ↦ absurd h hne), smul_zero, sub_zero,
    fact2_entireEval_upperJordanBlock_apply hf lam i j]
  exact ite_eq_right_iff.mpr fun hle ↦ False.elim (Nat.lt_le_asymm hij hle)

private lemma isUpperTriangular_entireEval_upperJordanBlock {d : ℕ} {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (lam : ℂ) :
    (Matrix.entireEval f (Matrix.upperJordanBlock d lam)).IsUpperTriangular := by
  intro i j hij
  rw [fact2_entireEval_upperJordanBlock_apply hf lam i j]
  exact ite_eq_right_iff.mpr fun hle ↦ False.elim (Nat.lt_le_asymm hij hle)

/-- Single-block solver: if `f : ℂ → ℂ` is entire with `f z₀ = lam` and `deriv f z₀ ≠ 0`, then
for any `k : ℕ`, `Matrix.entireEval f (Matrix.upperJordanBlock k z₀)` is similar to
`Matrix.upperJordanBlock k lam`. -/
theorem exists_isSimilar_entireEval_upperJordanBlock_of_deriv_ne_zero {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) {z₀ lam : ℂ} (hfz : f z₀ = lam) (hd : deriv f z₀ ≠ 0) (k : ℕ) :
    Matrix.IsSimilar (Matrix.entireEval f (Matrix.upperJordanBlock k z₀))
      (Matrix.upperJordanBlock k lam) := by
  refine fact5_isSimilar_upperJordanBlock_of_superdiag_ne_zero
    (isUpperTriangular_entireEval_upperJordanBlock hf z₀) ?_ ?_ hd
  · intro i
    rw [fact2_entireEval_upperJordanBlock_apply hf z₀ i i]
    simp [hfz]
  · intro i j hij
    rw [fact2_entireEval_upperJordanBlock_apply hf z₀ i j]
    have hle : (i : ℕ) ≤ (j : ℕ) := by omega
    have hdiff : (j : ℕ) - (i : ℕ) = 1 := by omega
    simp [hle, hdiff]

/-- **Blockwise Jordan-form preimage solver**: if `f : ℂ → ℂ` is entire and for every eigenvalue
`μ` of `A : Matrix (Fin n) (Fin n) ℂ` either `∃ z, f z = μ ∧ deriv f z ≠ 0` or `μ ∈ Set.range f`
with `A ∉ nonTrivialJordanSet n μ`, then `A ∈ Set.range (Matrix.entireEval f)`. -/
theorem exists_entireEval_eq_of_jordanBlock_hyp {n : ℕ} {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (A : Matrix (Fin n) (Fin n) ℂ)
    (hhyp : ∀ μ : ℂ, A ∈ eigenvalueMatrixSet n μ →
      (∃ z : ℂ, f z = μ ∧ deriv f z ≠ 0) ∨
        ((∃ z : ℂ, f z = μ) ∧ A ∉ nonTrivialJordanSet n μ)) :
    ∃ X : Matrix (Fin n) (Fin n) ℂ, Matrix.entireEval f X = A := by
  classical
  obtain ⟨p, r, lam, hsum, hrpos, hsimA⟩ := Matrix.exists_isSimilar_jordanNormalMatrix (K := ℂ) A
  have hmemEig (s : Fin p) : A ∈ eigenvalueMatrixSet n (lam s) := by
    rw [mem_eigenvalueMatrixSet_iff_hasEigenvalue]
    change Module.End.HasEigenvalue A.mulVecLin (lam s)
    rw [hsimA.hasEigenvalue_iff, Matrix.hasEigenvalue_jordanNormalMatrix_iff r lam hsum hrpos]
    exact ⟨s, rfl⟩
  have hblock (s : Fin p) :
      ∃ z : ℂ,
        Matrix.IsSimilar (Matrix.entireEval f (Matrix.upperJordanBlock (r s) z))
          (Matrix.upperJordanBlock (r s) (lam s)) := by
    rcases hhyp (lam s) (hmemEig s) with ⟨z, hfz, hd⟩ | ⟨⟨z, hfz⟩, hnotS⟩
    · exact ⟨z, exists_isSimilar_entireEval_upperJordanBlock_of_deriv_ne_zero hf hfz hd (r s)⟩
    · have hrs1 : r s = 1 := by
        by_contra hne
        have hr2 : 2 ≤ r s := by have := hrpos s; omega
        have hmemJ : Matrix.jordanNormalMatrix r lam hsum ∈ nonTrivialJordanSet n (lam s) :=
          (mem_nonTrivialJordanSet_iff_jordanNormalMatrix hrpos (lam s)).mpr ⟨s, rfl, hr2⟩
        exact hnotS ((isSimilar_mem_nonTrivialJordanSet_iff hsimA (lam s)).mpr hmemJ)
      refine ⟨z, ?_⟩
      have heq : Matrix.entireEval f (Matrix.upperJordanBlock (r s) z) =
          Matrix.upperJordanBlock (r s) (lam s) := by
        ext i j
        have hi0 : (i : ℕ) = 0 := by omega
        have hj0 : (j : ℕ) = 0 := by omega
        have hij : i = j := Fin.ext (hi0.trans hj0.symm)
        subst hij
        rw [fact2_entireEval_upperJordanBlock_apply hf z i i]
        simp [Matrix.upperJordanBlock_apply, hfz]
      rw [heq]
  choose z hz_sim using hblock
  let Y : Matrix (Fin n) (Fin n) ℂ := Matrix.jordanNormalMatrix r z hsum
  have hsim_Y : Matrix.IsSimilar (Matrix.entireEval f Y)
      (Matrix.jordanNormalMatrix r lam hsum) := by
    dsimp only [Y]
    rw [Matrix.jordanNormalMatrix_def, Matrix.jordanNormalMatrix_def,
      Matrix.entireEval_sigmaBlockDiag r hsum hf]
    exact Matrix.isSimilar_sigmaBlockDiag r hsum hz_sim
  obtain ⟨P, hP⟩ := Matrix.isSimilar_iff.mp (hsim_Y.trans hsimA.symm)
  refine ⟨P.val * Y * P.inv, ?_⟩
  rw [Matrix.entireEval_units_conj hf P Y, hP]

/-- If an entire function `f : ℂ → ℂ` omits `a`, then `Matrix.entireEval f X ∉ E_a` for every
`X : Matrix (Fin n) (Fin n) ℂ`. -/
theorem not_mem_eigenvalueMatrixSet_entireEval_of_omits {n : ℕ} {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) {a : ℂ} (ha : ∀ z, f z ≠ a) (X : Matrix (Fin n) (Fin n) ℂ) :
    Matrix.entireEval f X ∉ eigenvalueMatrixSet n a := by
  obtain ⟨p, r, lam, hsum, _, hsim⟩ := Matrix.exists_isSimilar_jordanNormalMatrix (K := ℂ) X
  obtain ⟨P, hP⟩ := Matrix.isSimilar_iff.mp hsim
  have hsim_eval :
      Matrix.IsSimilar (Matrix.entireEval f X)
        (Matrix.entireEval f (Matrix.jordanNormalMatrix r lam hsum)) := by
    refine Matrix.isSimilar_iff.mpr ⟨P, ?_⟩
    rw [← Matrix.entireEval_units_conj hf P X, hP]
  let D : ∀ s : Fin p, Matrix (Fin (r s)) (Fin (r s)) ℂ := fun s ↦
    Matrix.entireEval f (Matrix.upperJordanBlock (r s) (lam s)) - a • 1
  have hsub_D :
      (Matrix.sigmaBlockDiag r hsum fun s ↦
        Matrix.entireEval f (Matrix.upperJordanBlock (r s) (lam s))) -
        a • (1 : Matrix (Fin n) (Fin n) ℂ) = Matrix.sigmaBlockDiag r hsum D := by
    rw [← Algebra.algebraMap_eq_smul_one, ← Matrix.sigmaBlockDiag_algebraMap r hsum a,
      ← Matrix.sigmaBlockDiag_sub]
    congr 1
    ext s
    simp [D, Algebra.algebraMap_eq_smul_one]
  rw [isSimilar_mem_eigenvalueMatrixSet_iff hsim_eval a, Matrix.jordanNormalMatrix_def,
    Matrix.entireEval_sigmaBlockDiag r hsum hf, mem_eigenvalueMatrixSet_iff, hsub_D]
  have htri : (Matrix.sigmaBlockDiag r hsum D).IsUpperTriangular :=
    Matrix.isUpperTriangular_sigmaBlockDiag r hsum fun s ↦
      isUpperTriangular_entireEval_upperJordanBlock_sub hf (lam s) a
  rw [Matrix.det_of_isUpperTriangular htri]
  refine Finset.prod_ne_zero_iff.mpr fun idx _ ↦ ?_
  let e := finSigmaFinEquiv.trans (finCongr hsum)
  set q := e.symm idx
  have hidx : idx = Fin.cast hsum (finSigmaFinEquiv ⟨q.1, q.2⟩) := by
    change idx = e q
    exact (e.apply_symm_apply idx).symm
  rw [hidx, Matrix.sigmaBlockDiag_apply_same]
  dsimp only [D]
  rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
    fact2_entireEval_upperJordanBlock_apply hf (lam q.1) q.2 q.2]
  simpa using sub_ne_zero.mpr (ha (lam q.1))

private lemma pow_apply_eq_zero_of_band_two {d : ℕ} {B : Matrix (Fin d) (Fin d) ℂ}
    (hB : ∀ (i j : Fin d), (j : ℕ) < (i : ℕ) + 2 → B i j = 0) :
    ∀ m (i j : Fin d), (j : ℕ) < (i : ℕ) + 2 * m → (B ^ m) i j = 0
  | 0, i, j, hij => by
    rw [pow_zero]
    exact Matrix.one_apply_ne (by intro h; subst h; omega)
  | m + 1, i, j, hij => by
    rw [pow_succ, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    by_cases hil : (i : ℕ) + 2 * m ≤ (l : ℕ)
    · rw [hB l j (by omega), mul_zero]
    · rw [pow_apply_eq_zero_of_band_two hB m i l (by omega), zero_mul]

/-- If `n ≥ 2` and `a` is an attained totally ramified value of an entire function `f : ℂ → ℂ`,
then `Matrix.upperJordanBlock n a` does not lie in `Set.range (Matrix.entireEval f)`. -/
theorem entireEval_upperJordanBlock_notMem_range {n : ℕ} (hn : 2 ≤ n) {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) {a : ℂ} (ha : Complex.IsAttainedTotallyRamified f a) :
    Matrix.upperJordanBlock n a ∉ Set.range (Matrix.entireEval f) := by
  rintro ⟨X, hX⟩
  obtain ⟨p, r, lam, hsum, hrpos, hsimX⟩ := Matrix.exists_isSimilar_jordanNormalMatrix (K := ℂ) X
  obtain ⟨P, hP⟩ := Matrix.isSimilar_iff.mp hsimX
  let B : ∀ u : Fin p, Matrix (Fin (r u)) (Fin (r u)) ℂ := fun u ↦
    Matrix.entireEval f (Matrix.upperJordanBlock (r u) (lam u)) - a • 1
  have hsim_eval :
      Matrix.IsSimilar (Matrix.upperJordanBlock n a) (Matrix.sigmaBlockDiag r hsum fun u ↦
        Matrix.entireEval f (Matrix.upperJordanBlock (r u) (lam u))) := by
    refine Matrix.isSimilar_iff.mpr ⟨P, ?_⟩
    rw [← hX, ← Matrix.entireEval_units_conj hf P X, hP, Matrix.jordanNormalMatrix_def,
      Matrix.entireEval_sigmaBlockDiag r hsum hf]
  have hsim_B :
      Matrix.IsSimilar (TauCeti.superdiagonalShift n : Matrix (Fin n) (Fin n) ℂ)
        (Matrix.sigmaBlockDiag r hsum B) := by
    obtain ⟨Q, hQ⟩ := Matrix.isSimilar_iff.mp hsim_eval
    refine Matrix.isSimilar_iff.mpr ⟨Q, ?_⟩
    have hshift : (TauCeti.superdiagonalShift n : Matrix (Fin n) (Fin n) ℂ) =
        Matrix.upperJordanBlock n a - a • 1 := by
      rw [← Algebra.algebraMap_eq_smul_one, Matrix.upperJordanBlock_sub_algebraMap]
    have hsub_B :
        (Matrix.sigmaBlockDiag r hsum fun u ↦
          Matrix.entireEval f (Matrix.upperJordanBlock (r u) (lam u))) -
          a • (1 : Matrix (Fin n) (Fin n) ℂ) = Matrix.sigmaBlockDiag r hsum B := by
      rw [← Algebra.algebraMap_eq_smul_one, ← Matrix.sigmaBlockDiag_algebraMap r hsum a,
        ← Matrix.sigmaBlockDiag_sub]
      congr 1
      ext u
      simp [B, Algebra.algebraMap_eq_smul_one]
    rw [hshift, Matrix.mul_sub, Matrix.sub_mul, hQ, ← hsub_B]
    simp
  have hshift_n : (TauCeti.superdiagonalShift n : Matrix (Fin n) (Fin n) ℂ) ^ n = 0 := by
    ext i j
    rw [← Matrix.upperJordanBlock_zero, Matrix.upperJordanBlock_pow_apply, Matrix.zero_apply]
    split_ifs with hij
    · have hne : n - ((j : ℕ) - (i : ℕ)) ≠ 0 := by omega
      simp [hne]
    · rfl
  have hpow_n : Matrix.sigmaBlockDiag r hsum (fun u ↦ B u ^ n) = 0 := by
    have hpow := hsim_B.pow n
    rw [hshift_n, ← Matrix.sigmaBlockDiag_pow] at hpow
    exact hpow.symm.eq_zero_of_isSimilar_zero
  have hblock_pow : ∀ u, B u ^ n = 0 := fun u ↦ by
    ext i j
    have hij := congrFun (congrFun hpow_n (Fin.cast hsum (finSigmaFinEquiv ⟨u, i⟩)))
      (Fin.cast hsum (finSigmaFinEquiv ⟨u, j⟩))
    simpa [Matrix.sigmaBlockDiag_apply_same] using hij
  have hfz (u : Fin p) : f (lam u) = a := by
    have : Nonempty (Fin (r u)) := Fin.pos_iff_nonempty.mp (hrpos u)
    have hdet0 : (B u ^ n).det = 0 := by rw [hblock_pow u, Matrix.det_zero]
    rw [Matrix.det_pow] at hdet0
    have hdet_u : (B u).det = (f (lam u) - a) ^ r u := by
      rw [Matrix.det_of_isUpperTriangular
        (isUpperTriangular_entireEval_upperJordanBlock_sub hf (lam u) a)]
      have hent (i : Fin (r u)) : B u i i = f (lam u) - a := by
        dsimp only [B]
        rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
          fact2_entireEval_upperJordanBlock_apply hf (lam u) i i]
        simp
      change ∏ i : Fin (r u), B u i i = (f (lam u) - a) ^ r u
      simp_rw [hent]
      simp
    rw [hdet_u, ← pow_mul] at hdet0
    exact sub_eq_zero.mp ((pow_eq_zero_iff (by have := hrpos u; nlinarith)).mp hdet0)
  have hband (u : Fin p) (i j : Fin (r u)) (hij : (j : ℕ) < (i : ℕ) + 2) : B u i j = 0 := by
    have hd0 : deriv f (lam u) = 0 := (Complex.isAttainedTotallyRamified_iff.mp ha).2 _ (hfz u)
    rcases lt_or_ge (j : ℕ) (i : ℕ) with hlt | hle
    · exact isUpperTriangular_entireEval_upperJordanBlock_sub hf (lam u) a hlt
    · have hdiff : (j : ℕ) - (i : ℕ) = 0 ∨ (j : ℕ) - (i : ℕ) = 1 := by omega
      rcases hdiff with h0 | h1
      · have hij' : i = j := Fin.ext (by omega)
        subst hij'
        dsimp only [B]
        rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
          fact2_entireEval_upperJordanBlock_apply hf (lam u) i i]
        simp [hfz u]
      · have hne : i ≠ j := fun h ↦ by subst h; omega
        change (Matrix.entireEval f (Matrix.upperJordanBlock (r u) (lam u)) - a • 1) i j = 0
        rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
          ite_eq_right_iff.mpr (fun h ↦ absurd h hne), smul_zero, sub_zero,
          fact2_entireEval_upperJordanBlock_apply hf (lam u) i j,
          ite_eq_left_iff.mpr (fun hnle ↦ absurd hle hnle), h1]
        simp [iteratedDeriv_one, hd0]
  have hrs_le (u : Fin p) : r u ≤ n := by
    rw [← hsum]
    exact Finset.single_le_sum (fun v _ ↦ Nat.zero_le (r v)) (Finset.mem_univ u)
  have hblock_n1 (u : Fin p) : B u ^ (n - 1) = 0 := by
    ext i j
    refine pow_apply_eq_zero_of_band_two (hband u) (n - 1) i j ?_
    have hj : (j : ℕ) < r u := j.isLt
    have hle := hrs_le u
    omega
  have hpow_n1 : (Matrix.sigmaBlockDiag r hsum B) ^ (n - 1) = 0 := by
    rw [← Matrix.sigmaBlockDiag_pow]
    simp_rw [hblock_n1]
    exact Matrix.sigmaBlockDiag_zero r hsum
  have hshift0 : (TauCeti.superdiagonalShift n : Matrix (Fin n) (Fin n) ℂ) ^ (n - 1) = 0 := by
    have hpow := hsim_B.pow (n - 1)
    rw [hpow_n1] at hpow
    exact hpow.eq_zero_of_isSimilar_zero
  have hent0 := congrFun (congrFun hshift0 ⟨0, by omega⟩) ⟨n - 1, by omega⟩
  rw [← Matrix.upperJordanBlock_zero, Matrix.upperJordanBlock_pow_apply,
    Matrix.zero_apply] at hent0
  simp at hent0

/-- If `z₀` is a root of `f(z) = a` of multiplicity `m < n` for a non-constant entire function
`f : ℂ → ℂ`, then
`Matrix.entireEval f (Matrix.upperJordanBlock n z₀) ∈ nonTrivialJordanSet n a`. -/
theorem entireEval_upperJordanBlock_mem_nonTrivialJordanSet_of_mult_lt {n : ℕ} {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) {a : ℂ} (hne : f ≠ fun _ ↦ a) {z₀ : ℂ} (hfz : f z₀ = a)
    (hmult : ValueDistribution.zeroMultiplicity (fun w ↦ f w - a) z₀ < n) :
    Matrix.entireEval f (Matrix.upperJordanBlock n z₀) ∈ nonTrivialJordanSet n a := by
  let M : Matrix (Fin n) (Fin n) ℂ := Matrix.entireEval f (Matrix.upperJordanBlock n z₀)
  let B : Matrix (Fin n) (Fin n) ℂ := M - a • 1
  have hB_diag : ∀ i : Fin n, B i i = 0 := fun i ↦ by
    simp [B, M, fact2_entireEval_upperJordanBlock_apply hf z₀ i i, hfz]
  have hnil : IsNilpotent B := by
    refine ⟨n, ?_⟩
    have hpow := Matrix.pow_card_eq_zero_of_isUpperTriangular_of_diag_eq_zero
      (isUpperTriangular_entireEval_upperJordanBlock_sub hf z₀ a) hB_diag
    simpa [Fintype.card_fin] using hpow
  have hne_mat : M ≠ a • 1 := by
    intro heq
    set m := ValueDistribution.zeroMultiplicity (fun w ↦ f w - a) z₀
    have hm_pos : 1 ≤ m := by
      have hg_an : AnalyticAt ℂ (fun w ↦ f w - a) z₀ := (hf.sub_const a).analyticAt z₀
      have hg_ne0 : analyticOrderAt (fun w ↦ f w - a) z₀ ≠ 0 :=
        hg_an.analyticOrderAt_eq_zero.not.mpr (not_not.mpr (sub_eq_zero.mpr hfz))
      have hord : analyticOrderAt (fun w ↦ f w - a) z₀ = (m : ENat) :=
        analyticOrderAt_sub_eq_zeroMultiplicity hf hne z₀
      by_contra hlt
      have hm0 : m = 0 := by omega
      exact hg_ne0 (by simp [hord, hm0])
    have hn_pos : 0 < n := lt_of_le_of_lt (Nat.zero_le m) hmult
    have hent := congrFun (congrFun heq ⟨0, hn_pos⟩) ⟨m, hmult⟩
    have hm_ne0 : (⟨0, hn_pos⟩ : Fin n) ≠ ⟨m, hmult⟩ := by
      intro h0
      have := congrArg Fin.val h0
      dsimp only at this
      omega
    rw [Matrix.smul_apply, Matrix.one_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hm_ne0),
      smul_zero] at hent
    change Matrix.entireEval f (Matrix.upperJordanBlock n z₀) ⟨0, hn_pos⟩ ⟨m, hmult⟩ = 0 at hent
    rw [fact2_entireEval_upperJordanBlock_apply hf z₀] at hent
    simp only [zero_le, ↓reduceIte, Nat.sub_zero, div_eq_zero_iff, Nat.cast_eq_zero] at hent
    rcases hent with hder | hfac
    · exact iteratedDeriv_zeroMultiplicity_ne_zero hf hne hfz hder
    · exact Nat.factorial_ne_zero m hfac
  exact mem_nonTrivialJordanSet_of_isNilpotent_shift_ne_zero hnil hne_mat

/-- If `f : ℂ → ℂ` is entire (`f ≠ fun _ ↦ a`) and every root `z` of `f(z) = a` has multiplicity
at least `n`, then for every `X : Matrix (Fin n) (Fin n) ℂ`,
`Matrix.entireEval f X ∉ nonTrivialJordanSet n a`. -/
theorem not_mem_nonTrivialJordanSet_entireEval_of_forall_mult_ge {n : ℕ} {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) {a : ℂ} (hne : f ≠ fun _ ↦ a)
    (hge : ∀ z : ℂ, f z = a → n ≤ ValueDistribution.zeroMultiplicity (fun w ↦ f w - a) z)
    (X : Matrix (Fin n) (Fin n) ℂ) :
    Matrix.entireEval f X ∉ nonTrivialJordanSet n a := by
  intro hmem
  obtain ⟨p, r, lam, hsum, hrpos, hsimX⟩ := Matrix.exists_isSimilar_jordanNormalMatrix (K := ℂ) X
  obtain ⟨P, hP⟩ := Matrix.isSimilar_iff.mp hsimX
  have hsim_eval :
      Matrix.IsSimilar (Matrix.entireEval f X)
        (Matrix.sigmaBlockDiag r hsum fun s ↦
          Matrix.entireEval f (Matrix.upperJordanBlock (r s) (lam s))) := by
    refine Matrix.isSimilar_iff.mpr ⟨P, ?_⟩
    rw [← Matrix.entireEval_units_conj hf P X, hP, Matrix.jordanNormalMatrix_def,
      Matrix.entireEval_sigmaBlockDiag r hsum hf]
  rw [isSimilar_mem_nonTrivialJordanSet_iff hsim_eval a,
    mem_nonTrivialJordanSet_iff_finrank_lt] at hmem
  let B : ∀ s : Fin p, Matrix (Fin (r s)) (Fin (r s)) ℂ := fun s ↦
    Matrix.entireEval f (Matrix.upperJordanBlock (r s) (lam s)) - a • 1
  have hsub_eq : (Matrix.sigmaBlockDiag r hsum fun s ↦
      Matrix.entireEval f (Matrix.upperJordanBlock (r s) (lam s))) -
      a • (1 : Matrix (Fin n) (Fin n) ℂ) = Matrix.sigmaBlockDiag r hsum B := by
    rw [← Algebra.algebraMap_eq_smul_one, ← Matrix.sigmaBlockDiag_algebraMap r hsum a,
      ← Matrix.sigmaBlockDiag_sub]
    congr 1
    ext s
    simp [B, Algebra.algebraMap_eq_smul_one]
  rw [hsub_eq, ← Matrix.sigmaBlockDiag_pow, Matrix.finrank_ker_sigmaBlockDiag,
    Matrix.finrank_ker_sigmaBlockDiag] at hmem
  have hrs_le (s : Fin p) : r s ≤ n := by
    rw [← hsum]
    exact Finset.single_le_sum (fun v _ ↦ Nat.zero_le (r v)) (Finset.mem_univ s)
  have hker_eq (s : Fin p) :
      Module.finrank ℂ (LinearMap.ker (B s).mulVecLin) =
        Module.finrank ℂ (LinearMap.ker (B s ^ n).mulVecLin) := by
    by_cases hfs : f (lam s) = a
    · have hB0 : B s = 0 := by
        ext i j
        simp only [B, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
          Matrix.zero_apply, fact2_entireEval_upperJordanBlock_apply hf (lam s) i j]
        by_cases hij : (i : ℕ) ≤ (j : ℕ)
        · simp only [hij, ↓reduceIte]
          by_cases heq : i = j
          · subst heq; simp [hfs]
          · have hr1 : 1 ≤ (j : ℕ) - (i : ℕ) := by
              have hlt : (i : ℕ) < (j : ℕ) := lt_of_le_of_ne hij (fun h ↦ heq (Fin.ext h))
              omega
            have hr_lt : (j : ℕ) - (i : ℕ) <
                ValueDistribution.zeroMultiplicity (fun w ↦ f w - a) (lam s) := by
              have hle := hrs_le s
              have hj_lt : (j : ℕ) < r s := j.isLt
              have hge_s := hge (lam s) hfs
              omega
            simp [heq, iteratedDeriv_eq_zero_of_lt_zeroMultiplicity hf hne hr1 hr_lt]
        · have hne' : i ≠ j := fun h ↦ by subst h; omega
          simp [hij, hne']
      rw [hB0, zero_pow (by have h := hrpos s; have := hrs_le s; omega)]
    · have hdet_ne : (B s).det ≠ 0 := by
        rw [Matrix.det_of_isUpperTriangular
          (isUpperTriangular_entireEval_upperJordanBlock_sub hf (lam s) a)]
        refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_
        simp [fact2_entireEval_upperJordanBlock_apply hf (lam s) i i, sub_ne_zero.mpr hfs]
      have hinj : Function.Injective (B s).mulVecLin := by
        rw [← LinearMap.ker_eq_bot]
        refine not_not.mp ((LinearMap.det_eq_zero_iff_ker_ne_bot (f := (B s).mulVecLin)).not.mp ?_)
        change (Matrix.toLin' (B s)).det ≠ 0
        rw [LinearMap.det_toLin']
        exact hdet_ne
      have hinjPow : Function.Injective (B s ^ n).mulVecLin := by
        change Function.Injective (Matrix.toLin' (B s ^ n))
        rw [Matrix.toLin'_pow, FunLike.coe_pow_eq_iterate]
        exact hinj.iterate n
      rw [LinearMap.ker_eq_bot.2 hinj, LinearMap.ker_eq_bot.2 hinjPow]
  simp_rw [hker_eq] at hmem
  exact lt_irrefl _ hmem

end Section3Bridges

end Papers.arxiv_2412_08678
