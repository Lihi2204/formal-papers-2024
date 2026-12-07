module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petr Blaschke, "Coval description of the
   boundary of a numerical range and the secondary values of a matrix", arXiv:2410.03744 (v3),
   https://arxiv.org/abs/2410.03744. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_03744.Defs
public import Papers.arxiv_2410_03744.ConjugateIdentities
public import PaperLib.Analysis.Matrix.SchurTriangular
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Explicit Secondary Polynomial Formula (`anticharexplicit`)

Formalization of Lemma `anticharexplicit` and Remark L1497–1505 in Section 4.2 (L1487–1545) of
Petr Blaschke's *Coval description of the boundary of a numerical range and the secondary values
of a matrix* (`arXiv:2410.03744v3`).

## Main declarations

- `Papers.arxiv_2410_03744.elemSymm`, `Papers.arxiv_2410_03744.elemSymm_eq_esymm`:
  elementary symmetric invariants $e_k(A)$ of the characteristic polynomial of $A$.
- `Papers.arxiv_2410_03744.adjugate_x_sub_eq_sum`:
  polynomial expansion $\mathrm{adj}(xI - A) = \sum_{j,k} (-1)^k e_k(A) x^{n-1-j-k} A^j$.
- `Papers.arxiv_2410_03744.anticharexplicit`,
  `Papers.arxiv_2410_03744.secondaryPoly_eq_sum`,
  `Papers.arxiv_2410_03744.secondaryPoly_indep`,
  `Papers.arxiv_2410_03744.secondaryPoly_coeff_top`,
  `Papers.arxiv_2410_03744.secondaryPoly_natDegree_eq`:
  explicit formula for the secondary polynomial, conjugate independence, leading coefficient
  $t_1(A)$, and $n=2,3,4$ specializations.

## Source correspondence

- `covalnumrange3rev.tex` §4.2 (L1487–1545).

## Formalization notes

None in the results formalized in this module; see `Papers/arxiv_2410_03744/README.md`
(`## Formalization Notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2410_03744

open Complex Matrix Polynomial

/-! ### Explicit Secondary Polynomial Formula (`anticharexplicit`, L1487–1545) -/

section SecondaryPolynomialFormula

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Elementary symmetric invariant $e_k(A) = (-1)^k [x^{n-k}] \chi_A(x)$ of a complex matrix. -/
def elemSymm (A : Matrix n n ℂ) (k : ℕ) : ℂ :=
  (-1 : ℂ) ^ k * A.charpoly.coeff (Fintype.card n - k)

/-- Definitional expansion of `elemSymm`. -/
theorem elemSymm_def (A : Matrix n n ℂ) (k : ℕ) :
    elemSymm A k = (-1 : ℂ) ^ k * A.charpoly.coeff (Fintype.card n - k) := by rfl

@[simp]
theorem elemSymm_zero (A : Matrix n n ℂ) : elemSymm A 0 = 1 := by
  rw [elemSymm_def, pow_zero, one_mul, Nat.sub_zero, ← Matrix.charpoly_natDegree_eq_dim A]
  exact A.charpoly_monic.leadingCoeff

@[simp]
theorem elemSymm_one [Nonempty n] (A : Matrix n n ℂ) : elemSymm A 1 = A.trace := by
  rw [elemSymm_def, pow_one, Matrix.trace_eq_neg_charpoly_coeff]; ring

theorem elemSymm_eq_esymm (A : Matrix n n ℂ) {k : ℕ} (hk : k ≤ Fintype.card n) :
    elemSymm A k = Multiset.esymm A.charpoly.roots k := by
  have hle : Fintype.card n - k ≤ A.charpoly.natDegree := by
    rw [Matrix.charpoly_natDegree_eq_dim]; exact Nat.sub_le _ _
  have hc := Polynomial.coeff_eq_esymm_roots_of_splits (IsAlgClosed.splits A.charpoly) hle
  rw [Matrix.charpoly_natDegree_eq_dim, A.charpoly_monic.leadingCoeff, one_mul,
    Nat.sub_sub_self hk] at hc
  rw [elemSymm_def, hc, ← mul_assoc, ← mul_pow]
  norm_num

/-- Polynomial expansion of the resolvent adjugate (L1517):
$\mathrm{adj}(xI - A) = \sum_{j=0}^{n-1} \sum_{k=0}^{n-1-j} (-1)^k e_k(A) x^{n-1-j-k} A^j$. -/
theorem adjugate_x_sub_eq_sum (A : Matrix n n ℂ) (x : ℂ) :
    (x • (1 : Matrix n n ℂ) - A).adjugate =
      ∑ j ∈ Finset.range (Fintype.card n),
        ∑ k ∈ Finset.range (Fintype.card n - j),
          ((-1 : ℂ) ^ k * elemSymm A k * x ^ (Fintype.card n - 1 - j - k)) • A ^ j := by
  set N := Fintype.card n
  let P (y : ℂ) : Matrix n n ℂ :=
    ∑ j ∈ Finset.range N,
      ∑ k ∈ Finset.range (N - j),
        ((-1 : ℂ) ^ k * elemSymm A k * y ^ (N - 1 - j - k)) • A ^ j
  have hgeom (y : ℂ) (m : ℕ) :
      (y • (1 : Matrix n n ℂ) - A) * ∑ j ∈ Finset.range m, y ^ (m - 1 - j) • A ^ j =
        y ^ m • 1 - A ^ m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_smul]
      have hshift : ∑ j ∈ Finset.range m, y ^ (m - j) • A ^ j =
          y • ∑ j ∈ Finset.range m, y ^ (m - 1 - j) • A ^ j := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hlt : j < m := Finset.mem_range.mp hj
        rw [smul_smul, ← pow_succ', show m - j = m - 1 - j + 1 by omega]
      rw [hshift, mul_add, Matrix.mul_smul, ih, smul_sub, smul_smul, ← pow_succ',
        sub_mul, Matrix.smul_mul, Matrix.one_mul, ← pow_succ']
      abel
  have h_mul (y : ℂ) : (y • (1 : Matrix n n ℂ) - A) * P y = A.charpoly.eval y • 1 := by
    have hP_swap : P y = ∑ k ∈ Finset.range N,
        A.charpoly.coeff (N - k) • ∑ j ∈ Finset.range (N - k), y ^ (N - 1 - k - j) • A ^ j := by
      have hcoeff (k : ℕ) : (-1 : ℂ) ^ k * elemSymm A k = A.charpoly.coeff (N - k) := by
        rw [elemSymm_def, ← mul_assoc, ← mul_pow]
        dsimp only [N]
        norm_num
      dsimp only [P]
      simp_rw [hcoeff, Finset.smul_sum, smul_smul]
      rw [Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_nbij' (fun p ↦ ⟨p.2, p.1⟩) (fun q ↦ ⟨q.2, q.1⟩) ?_ ?_ ?_ ?_ ?_
      · rintro ⟨j, k⟩ h; simp only [Finset.mem_sigma, Finset.mem_range] at h ⊢; omega
      · rintro ⟨k, j⟩ h; simp only [Finset.mem_sigma, Finset.mem_range] at h ⊢; omega
      · rintro ⟨j, k⟩ _; rfl
      · rintro ⟨k, j⟩ _; rfl
      · rintro ⟨j, k⟩ h; simp only [Finset.mem_sigma, Finset.mem_range] at h
        rw [show N - 1 - j - k = N - 1 - k - j by omega]
    rw [hP_swap, Finset.mul_sum]
    have hterm : ∑ k ∈ Finset.range N, (y • (1 : Matrix n n ℂ) - A) *
        (A.charpoly.coeff (N - k) • ∑ j ∈ Finset.range (N - k), y ^ (N - 1 - k - j) • A ^ j) =
        ∑ k ∈ Finset.range (N + 1),
          A.charpoly.coeff (N - k) • (y ^ (N - k) • (1 : Matrix n n ℂ) - A ^ (N - k)) := by
      rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, pow_zero, one_smul, sub_self, smul_zero,
        add_zero]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_lt : k < N := Finset.mem_range.mp hk
      rw [Matrix.mul_smul]
      congr 1
      have hsub : ∀ j ∈ Finset.range (N - k), N - 1 - k - j = N - k - 1 - j := fun j _ ↦ by omega
      rw [Finset.sum_congr rfl fun j hj ↦ by rw [hsub j hj]]
      exact hgeom y (N - k)
    have hrefl := Finset.sum_range_reflect
      (fun r ↦ A.charpoly.coeff r • (y ^ r • (1 : Matrix n n ℂ) - A ^ r)) (N + 1)
    simp only [Nat.add_sub_cancel] at hrefl
    rw [hterm, hrefl]
    simp only [smul_sub, Finset.sum_sub_distrib, smul_smul, ← Finset.sum_smul]
    have hdeg : A.charpoly.natDegree < N + 1 := by
      rw [Matrix.charpoly_natDegree_eq_dim]; omega
    have hev : ∑ r ∈ Finset.range (N + 1), A.charpoly.coeff r * y ^ r = A.charpoly.eval y :=
      (Polynomial.eval_eq_sum_range' hdeg y).symm
    have haev : ∑ r ∈ Finset.range (N + 1), A.charpoly.coeff r • A ^ r =
        Polynomial.aeval A A.charpoly :=
      (Polynomial.aeval_eq_sum_range' hdeg A).symm
    rw [hev, haev, Matrix.aeval_self_charpoly, sub_zero]
  have hdet (y : ℂ) : (y • (1 : Matrix n n ℂ) - A).det = A.charpoly.eval y := by
    rw [Matrix.eval_charpoly]
    congr 1
    ext i j
    by_cases h : i = j <;> simp [Matrix.scalar_apply, h]
  have h_smul (y : ℂ) : A.charpoly.eval y • (y • (1 : Matrix n n ℂ) - A).adjugate =
      A.charpoly.eval y • P y := by
    calc A.charpoly.eval y • (y • (1 : Matrix n n ℂ) - A).adjugate
        = ((y • (1 : Matrix n n ℂ) - A).adjugate * (y • 1 - A)) *
            (y • (1 : Matrix n n ℂ) - A).adjugate := by
          rw [Matrix.adjugate_mul, hdet, Matrix.smul_mul, Matrix.one_mul]
      _ = (y • (1 : Matrix n n ℂ) - A).adjugate *
            ((y • 1 - A) * (y • (1 : Matrix n n ℂ) - A).adjugate) := by
          rw [Matrix.mul_assoc]
      _ = (y • (1 : Matrix n n ℂ) - A).adjugate * ((y • 1 - A) * P y) := by
          rw [Matrix.mul_adjugate, hdet, h_mul]
      _ = ((y • (1 : Matrix n n ℂ) - A).adjugate * (y • 1 - A)) * P y := by
          rw [Matrix.mul_assoc]
      _ = A.charpoly.eval y • P y := by
          rw [Matrix.adjugate_mul, hdet, Matrix.smul_mul, Matrix.one_mul]
  have heval_entry (y : ℂ) (i j : n) :
      (y • (1 : Matrix n n ℂ) - A).adjugate i j = (A.charmatrix.adjugate i j).eval y := by
    have hev_cm : (Polynomial.evalRingHom y).mapMatrix A.charmatrix =
        y • (1 : Matrix n n ℂ) - A := by
      ext a b
      by_cases hab : a = b <;> simp [Matrix.charmatrix, hab]
    have h := congrArg (fun M : Matrix n n ℂ ↦ M i j)
      (hev_cm ▸ RingHom.map_adjugate (Polynomial.evalRingHom y) A.charmatrix)
    simpa [RingHom.mapMatrix_apply, Matrix.map_apply] using h.symm
  ext i j
  let q : Polynomial ℂ :=
    ∑ j' ∈ Finset.range N,
      ∑ k ∈ Finset.range (N - j'),
        Polynomial.C ((-1 : ℂ) ^ k * elemSymm A k * ((A ^ j') i j)) *
          Polynomial.X ^ (N - 1 - j' - k)
  have hq_eval (y : ℂ) : q.eval y = P y i j := by
    dsimp only [q, P]
    rw [← Polynomial.coe_evalRingHom, map_sum]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun j' _ ↦ ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    ring
  have hpoly_eq : A.charmatrix.adjugate i j = q := by
    apply mul_left_cancel₀ A.charpoly_monic.ne_zero
    apply Polynomial.funext
    intro y
    rw [Polynomial.eval_mul, Polynomial.eval_mul, ← heval_entry y i j, hq_eval y]
    simpa [Matrix.smul_apply, smul_eq_mul] using
      congrArg (fun M : Matrix n n ℂ ↦ M i j) (h_smul y)
  rw [heval_entry x i j, hpoly_eq, hq_eval x]

/-- **Explicit formula for the secondary polynomial (`Lemma anticharexplicit`, L1490)**:
$\mathrm{tr}(\mathrm{adj}(xI - A)(A^* - \bar{A})) =
\sum_{j=1}^{n-1}\sum_{k=0}^{n-1-j} t_j(A)\, x^{n-1-j-k} (-1)^k e_k(A)$. -/
theorem anticharexplicit {A Abar : Matrix n n ℂ} (hconj : IsConjugateMatrix A Abar) (x : ℂ) :
    (secondaryPoly A Abar).eval x =
      ∑ j ∈ Finset.Ico 1 (Fintype.card n),
        ∑ k ∈ Finset.range (Fintype.card n - j),
          nonNormalityTrace j A Abar * x ^ (Fintype.card n - 1 - j - k) *
            (-1 : ℂ) ^ k * elemSymm A k := by
  set N := Fintype.card n
  rw [eval_secondaryPoly, adjugate_x_sub_eq_sum]
  simp only [Finset.sum_mul, Matrix.trace_sum, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
    ← nonNormalityTrace_def]
  rcases Nat.eq_zero_or_pos N with hN | hN
  · rw [show N = 0 from hN, show Fintype.card n = 0 from hN]
    simp
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hN]
  have h0 : ∑ k ∈ Finset.range (N - 0),
      ((-1 : ℂ) ^ k * elemSymm A k * x ^ (N - 1 - 0 - k)) *
        nonNormalityTrace 0 A Abar = 0 := by
    simp [nonNormalityTrace_zero_eq_zero hconj]
  rw [h0, zero_add]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Polynomial form of `anticharexplicit` for `secondaryPoly A Abar`. -/
theorem secondaryPoly_eq_sum {A Abar : Matrix n n ℂ} (hconj : IsConjugateMatrix A Abar) :
    secondaryPoly A Abar =
      ∑ j ∈ Finset.Ico 1 (Fintype.card n),
        ∑ k ∈ Finset.range (Fintype.card n - j),
          Polynomial.C (nonNormalityTrace j A Abar * (-1 : ℂ) ^ k * elemSymm A k) *
            Polynomial.X ^ (Fintype.card n - 1 - j - k) := by
  apply Polynomial.funext
  intro x
  rw [anticharexplicit hconj x, ← Polynomial.coe_evalRingHom, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]
  ring

/-- `secondaryPoly A Abar` is independent of the choice of matrix conjugate `Abar`. -/
theorem secondaryPoly_indep {A Abar₁ Abar₂ : Matrix n n ℂ}
    (h₁ : IsConjugateMatrix A Abar₁) (h₂ : IsConjugateMatrix A Abar₂) :
    secondaryPoly A Abar₁ = secondaryPoly A Abar₂ := by
  rw [secondaryPoly_eq_sum h₁, secondaryPoly_eq_sum h₂]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rw [nonNormalityTrace_indep h₁ h₂ j]

theorem secondaryPoly_natDegree_le {A Abar : Matrix n n ℂ} (hconj : IsConjugateMatrix A Abar) :
    (secondaryPoly A Abar).natDegree ≤ Fintype.card n - 2 := by
  rw [secondaryPoly_eq_sum hconj]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj ↦ ?_
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ ↦ ?_
  have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)

/-- For $n \ge 2$, the degree-$(n-2)$ coefficient of `secondaryPoly A Abar` is
$t_1(A) = \Delta_{\mathrm{F}}^2(A)$. -/
theorem secondaryPoly_coeff_top {A Abar : Matrix n n ℂ} (hn : 2 ≤ Fintype.card n)
    (hconj : IsConjugateMatrix A Abar) :
    (secondaryPoly A Abar).coeff (Fintype.card n - 2) = (A.normalityDepartureSq : ℂ) := by
  set N := Fintype.card n
  rw [secondaryPoly_eq_sum hconj, ← Polynomial.lcoeff_apply, map_sum]
  have h1 : 1 ∈ Finset.Ico 1 N := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
  rw [Finset.sum_eq_single 1]
  · rw [map_sum]
    have h0 : 0 ∈ Finset.range (N - 1) := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single 0]
    · simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow, pow_zero, mul_one,
        elemSymm_zero, nonNormalityTrace_one_eq_normalityDepartureSq hconj]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h]
    · intro k hk hk0
      simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
      rw [ite_eq_right_iff.mpr (by rw [Finset.mem_range] at hk; omega)]
    · exact fun h ↦ absurd h0 h
  · intro j hj hj1
    rw [map_sum]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
    have hj_ge : 1 ≤ j := (Finset.mem_Ico.mp hj).1
    have hj_lt : j < N := (Finset.mem_Ico.mp hj).2
    rw [Finset.mem_range] at hk
    rw [ite_eq_right_iff.mpr (by omega)]
  · exact fun h ↦ absurd h1 h

theorem secondaryPoly_natDegree_eq {A Abar : Matrix n n ℂ} (hn : 2 ≤ Fintype.card n)
    (hconj : IsConjugateMatrix A Abar) (hnot : ¬ IsStarNormal A) :
    (secondaryPoly A Abar).natDegree = Fintype.card n - 2 := by
  refine le_antisymm (secondaryPoly_natDegree_le hconj) (Polynomial.le_natDegree_of_ne_zero ?_)
  rw [secondaryPoly_coeff_top hn hconj, Complex.ofReal_ne_zero]
  exact mt (Matrix.normalityDepartureSq_eq_zero_iff_isStarNormal A).mp hnot

theorem secondaryPoly_eq_zero_of_isStarNormal {A Abar : Matrix n n ℂ}
    (hnorm : IsStarNormal A) (hconj : IsConjugateMatrix A Abar) :
    secondaryPoly A Abar = 0 := by
  rw [secondaryPoly_def, isConjugateMatrix_eq_conjTranspose_of_isStarNormal hnorm hconj,
    sub_self]
  simp

/-- Explicit $2 \times 2$ specialization (L1500): secondary polynomial is constant $t_1(A)$. -/
theorem eval_secondaryPoly_fin_two {A Abar : Matrix (Fin 2) (Fin 2) ℂ}
    (hconj : IsConjugateMatrix A Abar) (x : ℂ) :
    (secondaryPoly A Abar).eval x = nonNormalityTrace 1 A Abar := by
  rw [anticharexplicit hconj x, Fintype.card_fin, show Finset.Ico 1 2 = {1} by decide]
  simp

/-- Explicit $3 \times 3$ specialization (L1501):
$\mathrm{tr}(\mathrm{adj}(xI - A)(A^* - \bar{A})) = t_1(A)(x - e_1(A)) + t_2(A)$. -/
theorem eval_secondaryPoly_fin_three {A Abar : Matrix (Fin 3) (Fin 3) ℂ}
    (hconj : IsConjugateMatrix A Abar) (x : ℂ) :
    (secondaryPoly A Abar).eval x =
      nonNormalityTrace 1 A Abar * (x - elemSymm A 1) + nonNormalityTrace 2 A Abar := by
  rw [anticharexplicit hconj x, Fintype.card_fin, show Finset.Ico 1 3 = {1, 2} by decide,
    Finset.sum_pair (by decide)]
  simp only [show (3 - 1 : ℕ) = 2 by rfl, show (3 - 2 : ℕ) = 1 by rfl,
    Finset.sum_range_succ, Finset.sum_range_zero, zero_add, elemSymm_zero]
  ring

/-- Explicit $4 \times 4$ specialization (L1502):
$\mathrm{tr}(\mathrm{adj}(xI - A)(A^* - \bar{A})) =
t_1(A)(x^2 - e_1(A)x + e_2(A)) + t_2(A)(x - e_1(A)) + t_3(A)$. -/
theorem eval_secondaryPoly_fin_four {A Abar : Matrix (Fin 4) (Fin 4) ℂ}
    (hconj : IsConjugateMatrix A Abar) (x : ℂ) :
    (secondaryPoly A Abar).eval x =
      nonNormalityTrace 1 A Abar * (x ^ 2 - elemSymm A 1 * x + elemSymm A 2) +
        nonNormalityTrace 2 A Abar * (x - elemSymm A 1) + nonNormalityTrace 3 A Abar := by
  rw [anticharexplicit hconj x, Fintype.card_fin, show Finset.Ico 1 4 = {1, 2, 3} by decide,
    Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
    Finset.sum_pair (by decide : (2 : ℕ) ≠ 3)]
  simp only [show (4 - 1 : ℕ) = 3 by rfl, show (4 - 2 : ℕ) = 2 by rfl,
    show (4 - 3 : ℕ) = 1 by rfl, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    elemSymm_zero]
  ring

end SecondaryPolynomialFormula

end Papers.arxiv_2410_03744
