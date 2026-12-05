module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petr Blaschke, "Coval description of the
   boundary of a numerical range and the secondary values of a matrix", arXiv:2410.03744 (v1),
   https://arxiv.org/abs/2410.03744. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_03744.Defs
public import Papers.arxiv_2410_03744.CopolarAndGreedy
public import Papers.arxiv_2410_03744.ConjugateMatrix
public import Papers.arxiv_2410_03744.ConjugateIdentities
public import Papers.arxiv_2410_03744.SecondaryPolyFormula
public import PaperLib.Analysis.Matrix.SchurTriangular
public import Mathlib.Analysis.Convex.Hull

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases

/-!
# Main Coval Expansion Theorem and Normal Matrix Case

Formalization of Theorem `maint` (L1352–1447), Remark L1448–1462, Example `numrangenormal`
(L1463–1483), and Section 1 Theorem `maintint` (L256–261) of Petr Blaschke's *Coval description of
the boundary of a numerical range and the secondary values of a matrix* (`arXiv:2410.03744v1`).

## Main declarations

- `Papers.arxiv_2410_03744.f0`, `Papers.arxiv_2410_03744.covalFactor`:
  auxiliary homogeneous polynomial $f_0(x, y, z) = \det(xI - yA^* - zA)$ and linear coval factors.
- `Papers.arxiv_2410_03744.coeff_det_map_C_add_X_smul_one`:
  Jacobi's identity $[X^1] \det(M + X B) = \mathrm{tr}(\mathrm{adj}(M) B)$.
- `Papers.arxiv_2410_03744.coval_expansion_maint`,
  `Papers.arxiv_2410_03744.coval_expansion_maintint`:
  main coval expansion of $\det(p(A))$ with eigenvalues, secondary values, real $\gamma_k$, and
  infinity-pole power property $\omega_j^m = q$.
- `Papers.arxiv_2410_03744.det_pedalMatrix_eq_prod_of_isStarNormal`,
  `Papers.arxiv_2410_03744.numericalRange_eq_convexHull_of_isStarNormal`:
  normal matrix determinant factorization and $W(A) = \mathrm{conv}(\sigma(A))$.

## Source correspondence

- `covalnumrange3rev.tex` §1 (`\label{maintint}`, L256–261) and §4.2 (L1352–1483).

## Formalization notes

None in the results formalized in this module; see `Papers/arxiv_2410_03744/README.md`
(`## Formalization Notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2410_03744

open Complex Matrix Polynomial
open scoped InnerProductSpace

/-! ### Main Coval Expansion (`Theorem maint`, `Theorem maintint`) and Normal Case -/

section MainCovalTheorem

private abbrev X₃ (i : Fin 3) : MvPolynomial (Fin 3) ℂ := MvPolynomial.X i

/-- Auxiliary three-variable polynomial $f_0(x, y, z) = \det(xI - yA^* - zA)$ (L1372). -/
def f0 {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) : MvPolynomial (Fin 3) ℂ :=
  Matrix.det ((MvPolynomial.X (0 : Fin 3) : MvPolynomial (Fin 3) ℂ) •
      (1 : Matrix n n (MvPolynomial (Fin 3) ℂ)) -
    (MvPolynomial.X (1 : Fin 3) : MvPolynomial (Fin 3) ℂ) • Aᴴ.map MvPolynomial.C -
    (MvPolynomial.X (2 : Fin 3) : MvPolynomial (Fin 3) ℂ) • A.map MvPolynomial.C)

/-- Definitional expansion of `f0`. -/
theorem f0_def {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) :
    f0 A = Matrix.det ((MvPolynomial.X (0 : Fin 3) : MvPolynomial (Fin 3) ℂ) •
        (1 : Matrix n n (MvPolynomial (Fin 3) ℂ)) -
      (MvPolynomial.X (1 : Fin 3) : MvPolynomial (Fin 3) ℂ) • Aᴴ.map MvPolynomial.C -
      (MvPolynomial.X (2 : Fin 3) : MvPolynomial (Fin 3) ℂ) • A.map MvPolynomial.C) := by rfl

@[simp]
theorem eval_f0 {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (x y z : ℂ) :
    MvPolynomial.eval ![x, y, z] (f0 A) = (x • (1 : Matrix n n ℂ) - y • Aᴴ - z • A).det := by
  let φ : MvPolynomial (Fin 3) ℂ →+* ℂ := MvPolynomial.eval ![x, y, z]
  rw [f0_def, show (MvPolynomial.eval ![x, y, z]) (Matrix.det _) = φ (Matrix.det _) from rfl,
    RingHom.map_det φ]
  congr 1; ext i j; by_cases hij : i = j <;> simp [φ, hij]

theorem f0_isHomogeneous {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) :
    (f0 A).IsHomogeneous (Fintype.card n) := by
  refine (isHomogeneous_iff_real_scaling (f0 A) (Fintype.card n)).mpr fun t x y z ↦ ?_
  simp only [eval_f0]
  have hmat : ((t : ℂ) * (x : ℂ)) • (1 : Matrix n n ℂ) - ((t : ℂ) * (y : ℂ)) • Aᴴ -
      ((t : ℂ) * (z : ℂ)) • A = (t : ℂ) • ((x : ℂ) • 1 - (y : ℂ) • Aᴴ - (z : ℂ) • A) := by
    ext i j; by_cases hij : i = j <;> simp [hij] <;> ring
  rw [hmat, Matrix.det_smul]

theorem swapConjPoly_f0 {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) :
    swapConjPoly (f0 A) = f0 A := by
  refine (swapConjPoly_eq_self_iff_real_eval (f0 A)).mpr fun x y z ↦ ?_
  simp only [eval_f0, ← Matrix.det_conjTranspose]
  congr 1; ext i j
  by_cases hij : i = j
  · subst hij; simp; ring
  · simp [hij, Ne.symm hij]; ring

theorem eval_f0_pedal {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (p θ : ℝ) :
    MvPolynomial.eval ![(p : ℂ), Complex.exp (Complex.I * (θ : ℂ)) / (2 * Complex.I),
        -Complex.exp (-(Complex.I * (θ : ℂ))) / (2 * Complex.I)] (f0 A) =
      (pedalMatrix p θ A).det := by
  rw [eval_f0, pedalMatrix_def]; congr 1; ext i j; by_cases hij : i = j <;> simp [hij] <;> ring

/-- Linear coval factor associated with an extended pole `c : CovalPole`. -/
def covalFactor (c : CovalPole) : MvPolynomial (Fin 3) ℂ :=
  match c with
  | .finite a => (MvPolynomial.X (0 : Fin 3) : MvPolynomial (Fin 3) ℂ) -
      MvPolynomial.C (star a) * MvPolynomial.X 1 - MvPolynomial.C a * MvPolynomial.X 2
  | .atInf b => -MvPolynomial.C (star b) * (MvPolynomial.X (1 : Fin 3) :
      MvPolynomial (Fin 3) ℂ) - MvPolynomial.C b * MvPolynomial.X 2

theorem covalFactor_def (c : CovalPole) :
    covalFactor c = match c with
      | .finite a => (MvPolynomial.X (0 : Fin 3) : MvPolynomial (Fin 3) ℂ) -
          MvPolynomial.C (star a) * MvPolynomial.X 1 - MvPolynomial.C a * MvPolynomial.X 2
      | .atInf b => -MvPolynomial.C (star b) * (MvPolynomial.X (1 : Fin 3) :
          MvPolynomial (Fin 3) ℂ) - MvPolynomial.C b * MvPolynomial.X 2 := by rfl

@[simp]
theorem covalFactor_finite (a : ℂ) :
    covalFactor (.finite a) = (MvPolynomial.X (0 : Fin 3) : MvPolynomial (Fin 3) ℂ) -
      MvPolynomial.C (star a) * MvPolynomial.X 1 - MvPolynomial.C a * MvPolynomial.X 2 := by rfl

@[simp]
theorem covalFactor_atInf (b : ℂ) :
    covalFactor (.atInf b) = -MvPolynomial.C (star b) * (MvPolynomial.X (1 : Fin 3) :
      MvPolynomial (Fin 3) ℂ) - MvPolynomial.C b * MvPolynomial.X 2 := by rfl

theorem eval_covalFactor_pedal (p θ : ℝ) (c : CovalPole) :
    MvPolynomial.eval ![(p : ℂ), Complex.exp (Complex.I * (θ : ℂ)) / (2 * Complex.I),
        -Complex.exp (-(Complex.I * (θ : ℂ))) / (2 * Complex.I)] (covalFactor c) =
      (pedalCoordPole p θ c : ℂ) := by
  cases c with
  | finite a => simp [ofReal_pedalCoord_eq]; ring
  | atInf b => rw [covalFactor_atInf, pedalCoordPole_atInf_eq_sub, Complex.ofReal_sub,
      ofReal_pedalCoord_eq]; simp; ring

private lemma covalFactor_finite_isHomogeneous (a : ℂ) :
    (covalFactor (.finite a)).IsHomogeneous 1 := by
  rw [covalFactor_finite]
  exact ((MvPolynomial.isHomogeneous_X ℂ (0 : Fin 3)).sub
    (MvPolynomial.isHomogeneous_C_mul_X _ (1 : Fin 3))).sub
    (MvPolynomial.isHomogeneous_C_mul_X _ (2 : Fin 3))

private lemma pedal_yz_mul (θ : ℝ) :
    (Complex.exp (Complex.I * (θ : ℂ)) / (2 * Complex.I)) *
        (-Complex.exp (-(Complex.I * (θ : ℂ))) / (2 * Complex.I)) = (1 / 4 : ℂ) := by
  have hexp : Complex.exp (Complex.I * (θ : ℂ)) * Complex.exp (-(Complex.I * (θ : ℂ))) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hi2 : (2 * Complex.I : ℂ) * (2 * Complex.I) = -4 := by
    linear_combination 4 * Complex.I_sq
  calc
    (Complex.exp (Complex.I * (θ : ℂ)) / (2 * Complex.I)) *
        (-Complex.exp (-(Complex.I * (θ : ℂ))) / (2 * Complex.I))
        = -(Complex.exp (Complex.I * (θ : ℂ)) * Complex.exp (-(Complex.I * (θ : ℂ)))) /
            ((2 * Complex.I) * (2 * Complex.I)) := by ring
    _ = -1 / -4 := by rw [hexp, hi2]
    _ = 1 / 4 := by ring

private lemma coeff_prod_C_add_C_mul_X_one {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (a b : ι → ℂ) :
    (∏ i ∈ s, (Polynomial.C (a i) + Polynomial.C (b i) * Polynomial.X)).coeff 1 =
      ∑ i ∈ s, b i * ∏ j ∈ s.erase i, a j := by
  induction s using Finset.induction with
  | empty => simp [Polynomial.coeff_one]
  | @insert i s hi ih =>
    let P : Polynomial ℂ := ∏ j ∈ s, (Polynomial.C (a j) + Polynomial.C (b j) * Polynomial.X)
    have hP0 : P.coeff 0 = ∏ j ∈ s, a j := by
      rw [Polynomial.coeff_zero_eq_eval_zero, ← Polynomial.coe_evalRingHom, map_prod]
      simp [Polynomial.coe_evalRingHom]
    have h1 : ((Polynomial.C (a i) + Polynomial.C (b i) * Polynomial.X) * P).coeff 1 =
        a i * P.coeff 1 + b i * P.coeff 0 := by
      rw [add_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul, mul_assoc,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_mul]
    rw [Finset.prod_insert hi, show (∏ j ∈ s, _) = P from rfl, h1, ih, hP0,
      Finset.sum_insert hi, Finset.erase_insert hi, Finset.mul_sum, add_comm]
    congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hne : j ≠ i := ne_of_mem_of_not_mem hj hi
    have hins : (insert i s).erase j = insert i (s.erase j) := by
      ext k; simp only [Finset.mem_erase, Finset.mem_insert]; aesop
    rw [hins, Finset.prod_insert (fun h ↦ hi (Finset.erase_subset _ _ h))]; ring

/-- Jacobi's linear-coefficient identity: $[X^1]\det(M + X B) = \mathrm{tr}(\mathrm{adj}(M)B)$. -/
theorem coeff_det_map_C_add_X_smul_one {n : Type*} [Fintype n] [DecidableEq n]
    (M B : Matrix n n ℂ) :
    ((M.map Polynomial.C + (Polynomial.X : Polynomial ℂ) • B.map Polynomial.C).det).coeff 1 =
      (M.adjugate * B).trace := by
  rw [Matrix.det_apply, ← Polynomial.lcoeff_apply, map_sum]
  have hterm (σ : Equiv.Perm n) : (Polynomial.lcoeff ℂ 1) ((Equiv.Perm.sign σ : ℤ) •
        ∏ i : n, (M.map Polynomial.C + (Polynomial.X : Polynomial ℂ) • B.map Polynomial.C)
          (σ i) i) =
      (Equiv.Perm.sign σ : ℤ) •
        ∑ i : n, B (σ i) i * ∏ j ∈ Finset.univ.erase i, M (σ j) j := by
    rw [map_zsmul, Polynomial.lcoeff_apply]
    congr 1
    have hprod : (∏ i : n, (M.map Polynomial.C +
          (Polynomial.X : Polynomial ℂ) • B.map Polynomial.C) (σ i) i) =
        ∏ i : n, (Polynomial.C (M (σ i) i) + Polynomial.C (B (σ i) i) * Polynomial.X) :=
      Finset.prod_congr rfl fun i _ ↦ by simp [Polynomial.X_mul_C]
    rw [hprod, coeff_prod_C_add_C_mul_X_one]
  trans ∑ σ : Equiv.Perm n, (Equiv.Perm.sign σ : ℤ) •
      ∑ i : n, B (σ i) i * ∏ j ∈ Finset.univ.erase i, M (σ j) j
  · exact Finset.sum_congr rfl fun σ _ ↦ hterm σ
  simp_rw [zsmul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcol : ∑ σ : Equiv.Perm n, (Equiv.Perm.sign σ : ℂ) *
      (B (σ i) i * ∏ j ∈ Finset.univ.erase i, M (σ j) j) =
      (M.updateCol i fun r ↦ B r i).det := by
    rw [Matrix.det_apply]; refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Units.smul_def, zsmul_eq_mul]; congr 1
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Matrix.updateCol_self]
    exact congrArg (B (σ i) i * ·) (Finset.prod_congr rfl fun j hj ↦ by
      rw [Matrix.updateCol_ne (Finset.mem_erase.mp hj).1])
  rw [hcol, ← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec, dotProduct,
    Matrix.diag_apply, Matrix.mul_apply]

private lemma X1_mul_X2_ne_zero : X₃ 1 * X₃ 2 ≠ 0 := by
  rw [show X₃ 1 * X₃ 2 = MvPolynomial.monomial (Finsupp.single 1 1 + Finsupp.single 2 1) 1 by
    simp only [X₃, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]]
  exact MvPolynomial.monomial_eq_zero.not.mpr one_ne_zero

private lemma eq_zero_of_X1_mul_X2_mul_isHomogeneous_lt_two {p : MvPolynomial (Fin 3) ℂ}
    {m : ℕ} (hm : m < 2) (hhom : (X₃ 1 * X₃ 2 * p).IsHomogeneous m) :
    X₃ 1 * X₃ 2 * p = 0 := by
  let s12 : Fin 3 →₀ ℕ := Finsupp.single 1 1 + Finsupp.single 2 1
  have hX12 : X₃ 1 * X₃ 2 = MvPolynomial.monomial s12 1 := by
    simp only [X₃, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul, s12]
  have hexp : X₃ 1 * X₃ 2 * p =
      ∑ α ∈ p.support, MvPolynomial.monomial (s12 + α) (p.coeff α) := by
    conv_lhs => rw [← p.support_sum_monomial_coeff, hX12, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ ↦ by rw [MvPolynomial.monomial_mul_monomial, one_mul]
  rw [hexp]; refine Finset.sum_eq_zero fun α hα ↦ ?_; exfalso
  have hmem : s12 + α ∈ (X₃ 1 * X₃ 2 * p).support := by
    rw [hexp, MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum]
    have hfin : ∀ β ∈ p.support, β ≠ α →
        (MvPolynomial.monomial (s12 + β) (p.coeff β)).coeff (s12 + α) = 0 := fun β _ hne ↦ by
      rw [MvPolynomial.coeff_monomial, ite_eq_right_iff]
      intro h; exact absurd (add_left_cancel h) hne
    rw [Finset.sum_eq_single α hfin (fun h ↦ absurd hα h), MvPolynomial.coeff_monomial,
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    exact MvPolynomial.mem_support_iff.mp hα
  have hdeg := hhom (MvPolynomial.mem_support_iff.mp hmem)
  rw [Finsupp.weight_apply] at hdeg
  have hsum : (s12 + α) 0 + (s12 + α) 1 + (s12 + α) 2 = m := by
    simpa [Finsupp.sum_fintype, Fin.sum_univ_three] using hdeg
  simp only [Finsupp.add_apply, s12, Finsupp.single_apply] at hsum
  norm_num at hsum
  omega

private lemma greedy_case3_poles {m l : ℕ} (hl : l < m) {δ : ℂ} (hδ : δ ≠ 0) (lam : Fin l → ℂ) :
    ∃ (poles0 : Fin m → CovalPole) (q0 : ℂ),
      (∏ j : Fin l, (X₃ 0 - MvPolynomial.C (star (lam j)) * X₃ 1 - MvPolynomial.C (lam j) * X₃ 2)) *
          (∏ β ∈ negRootsFinset δ (m - l),
            (-MvPolynomial.C (star β) * X₃ 1 - MvPolynomial.C β * X₃ 2)) =
        ∏ j : Fin m, covalFactor (poles0 j) ∧
      (∀ j : Fin m, j.val < l → ∃ z : ℂ, poles0 j = .finite z) ∧
      (∀ j : Fin m, l ≤ j.val → ∃ ω : ℂ, poles0 j = .atInf ω ∧ ω ^ (m - l) = q0) := by
  have hd_ne : m - l ≠ 0 := Nat.sub_ne_zero_of_lt hl
  have hcard : Fintype.card ↥(negRootsFinset δ (m - l)) = m - l := by
    simpa using card_negRootsFinset hd_ne hδ
  let eInf : Fin (m - l) ≃ ↥(negRootsFinset δ (m - l)) := (Fintype.equivFinOfCardEq hcard).symm
  let poles0 : Fin m → CovalPole := fun j ↦
    if h : j.val < l then .finite (lam ⟨j.val, h⟩) else .atInf (eInf ⟨j.val - l, by omega⟩).1
  refine ⟨poles0, -δ, ?_, fun j hj ↦ ⟨lam ⟨j.val, hj⟩, by simp [poles0, hj]⟩, fun j hj ↦ ?_⟩
  · symm
    have hml : l + (m - l) = m := Nat.add_sub_cancel' hl.le
    rw [(Fintype.prod_equiv (finCongr hml)
      (fun j ↦ covalFactor (poles0 (Fin.cast hml j)))
      (fun j ↦ covalFactor (poles0 j)) fun _ ↦ rfl).symm, Fin.prod_univ_add]
    congr 1
    · refine Finset.prod_congr rfl fun j _ ↦ ?_
      simp [poles0, j.isLt, covalFactor_finite, X₃]
    · rw [← Finset.prod_coe_sort (negRootsFinset δ (m - l))]
      refine Fintype.prod_equiv eInf _ _ fun k ↦ ?_
      have hnot : ¬ l + k.val < l := by omega
      simp [poles0, hnot, covalFactor_atInf, X₃]
  · have hnot : ¬ j.val < l := not_lt.mpr hj
    refine ⟨(eInf ⟨j.val - l, by omega⟩).1, by simp [poles0, hnot],
      (mem_negRootsFinset_iff hd_ne).mp (eInf _).2⟩

private lemma greedy_iterate (s : ℕ) :
    ∀ (m : ℕ) (_hm : m < 2 * s) (f : MvPolynomial (Fin 3) ℂ),
      f.IsHomogeneous m → swapConjPoly f = f →
      ∃ (γ : ℕ → ℝ) (poles : ∀ k : ℕ, Fin (m - 2 * k) → CovalPole),
        f = ∑ k ∈ Finset.range s, MvPolynomial.C (γ k : ℂ) * (X₃ 1 * X₃ 2) ^ k *
            ∏ j : Fin (m - 2 * k), covalFactor (poles k j) ∧
        ∀ k ∈ Finset.range s, ∃ (l : ℕ) (_ : l ≤ m - 2 * k) (q : ℂ),
          (∀ j : Fin (m - 2 * k), j.val < l → ∃ z : ℂ, poles k j = .finite z) ∧
          (∀ j : Fin (m - 2 * k), l ≤ j.val →
            ∃ ω : ℂ, poles k j = .atInf ω ∧ ω ^ (m - 2 * k - l) = q) := by
  induction s with
  | zero => intro m hm; omega
  | succ s ih =>
    intro m hm f hf_hom hf_sym
    obtain ⟨fTilde, fSub, hsplit, hfSub_hom, hfTilde_hom, hfTilde_sym, _, _, hcases⟩ :=
      greedyalglemma f m ((isHomogeneous_iff_real_scaling f m).mp hf_hom)
        ((swapConjPoly_eq_self_iff_real_eval f).mp hf_sym)
    have hfSub : ∃ (γ0 : ℝ) (poles0 : Fin m → CovalPole) (l0 : ℕ) (_ : l0 ≤ m) (q0 : ℂ),
        fSub = MvPolynomial.C (γ0 : ℂ) * ∏ j : Fin m, covalFactor (poles0 j) ∧
        (∀ j : Fin m, j.val < l0 → ∃ z : ℂ, poles0 j = .finite z) ∧
        (∀ j : Fin m, l0 ≤ j.val → ∃ ω : ℂ, poles0 j = .atInf ω ∧ ω ^ (m - l0) = q0) := by
      rcases hcases with ⟨rfl, _⟩ | ⟨γ0, lam, _, hγ_eq, _, rfl⟩ |
          ⟨l, δ, lam, hl_lt, hδ, _, rfl⟩
      · exact ⟨0, fun _ ↦ .finite 0, m, le_rfl, 1, by simp, fun _ _ ↦ ⟨0, rfl⟩,
          fun j hj ↦ by omega⟩
      · have hγ_star : star γ0 = γ0 := by
          simpa [hγ_eq] using (swapConjPoly_eq_self_iff_real_eval f).mp hf_sym 1 0 0
        have hγ_re : (γ0.re : ℂ) = MvPolynomial.eval ![1, 0, 0] f := by
          rw [← hγ_eq, Complex.conj_eq_iff_re.mp (by simpa [Complex.star_def] using hγ_star)]
        refine ⟨γ0.re, fun j ↦ .finite (lam j), m, le_rfl, 1, ?_, fun j _ ↦ ⟨lam j, rfl⟩,
          fun j hj ↦ by omega⟩
        rw [hγ_re]
        exact congrArg (MvPolynomial.C (MvPolynomial.eval ![1, 0, 0] f) * ·)
          (Finset.prod_congr rfl fun j _ ↦ by rw [covalFactor_finite])
      · obtain ⟨poles0, q0, hprod, hfin, hinf⟩ := greedy_case3_poles hl_lt hδ lam
        exact ⟨1, poles0, l, hl_lt.le, q0, by simpa using hprod, hfin, hinf⟩
    obtain ⟨γ0, poles0, l0, hl0, q0, hfSub_eq, hfin0, hinf0⟩ := hfSub
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · have hf_eq : f = fSub := sub_eq_zero.mp <| hsplit.trans <|
        eq_zero_of_X1_mul_X2_mul_isHomogeneous_lt_two hm (hsplit ▸ hf_hom.sub hfSub_hom)
      let poles : ∀ k : ℕ, Fin (m - 2 * k) → CovalPole := fun k ↦
        if hk : k = 0 then fun j ↦ poles0 (Fin.cast (by simp [hk]) j) else fun _ ↦ .finite 0
      refine ⟨fun _ ↦ γ0, poles, ?_, ?_⟩
      · rw [Finset.sum_range_one]
        simp only [poles, ↓reduceDIte, pow_zero, mul_one, Fin.cast_eq_self]
        rw [hf_eq, hfSub_eq]
        rfl
      · intro k hk; obtain rfl : k = 0 := by simpa using hk
        refine ⟨l0, hl0, q0, fun j hj ↦ ?_, fun j hj ↦ ?_⟩
        · simp only [poles, ↓reduceDIte, Fin.cast_eq_self]; exact hfin0 _ hj
        · simp only [poles, ↓reduceDIte, Fin.cast_eq_self]; exact hinf0 _ hj
    · obtain ⟨γ', poles', hfTilde_eq, hq'⟩ := ih (m - 2) (by omega) fTilde hfTilde_hom hfTilde_sym
      let γ : ℕ → ℝ := fun k ↦ if k = 0 then γ0 else γ' (k - 1)
      let poles : ∀ k : ℕ, Fin (m - 2 * k) → CovalPole := fun k ↦
        if hk : k = 0 then fun j ↦ poles0 (Fin.cast (by simp [hk]) j)
        else fun j ↦ poles' (k - 1) (Fin.cast (by omega) j)
      refine ⟨γ, poles, ?_, ?_⟩
      · rw [eq_add_of_sub_eq' hsplit, hfSub_eq, hfTilde_eq, Finset.mul_sum,
          Finset.sum_range_succ']
        simp only [γ, ↓reduceIte, pow_zero, mul_one]
        have h0_eq : ∏ j : Fin (m - 2 * 0), covalFactor (poles 0 j) =
            ∏ j : Fin m, covalFactor (poles0 j) := by
          exact Fintype.prod_equiv (finCongr (by omega : m - 2 * 0 = m))
            (fun j ↦ covalFactor (poles 0 j))
            (fun j ↦ covalFactor (poles0 j)) fun j ↦ rfl
        rw [h0_eq, add_comm]; congr 1
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hne : k + 1 ≠ 0 := Nat.succ_ne_zero k
        simp only [hne, ↓reduceIte, Nat.add_sub_cancel, pow_succ]
        have hprod : (∏ j : Fin (m - 2 - 2 * k), covalFactor (poles' k j)) =
            ∏ j : Fin (m - 2 * (k + 1)), covalFactor (poles (k + 1) j) :=
          (Fintype.prod_equiv (finCongr (by omega : m - 2 * (k + 1) = m - 2 - 2 * k))
            (fun j ↦ covalFactor (poles (k + 1) j))
            (fun j ↦ covalFactor (poles' k j)) fun j ↦ by simp [poles]).symm
        rw [hprod]; ring
      · intro k hk
        rcases Nat.eq_zero_or_pos k with rfl | hkpos
        · exact ⟨l0, hl0, q0, fun j hj ↦ by simp only [poles, ↓reduceDIte]; exact hfin0 _ hj,
            fun j hj ↦ by simp only [poles, ↓reduceDIte]; exact hinf0 _ hj⟩
        · obtain ⟨lk, hlk, qk, hfk, hik⟩ := hq' (k - 1) (Finset.mem_range.mpr (by
            rw [Finset.mem_range] at hk; omega))
          have hk0 : k ≠ 0 := hkpos.ne'
          refine ⟨lk, by omega, qk, fun j hj ↦ ?_, fun j hj ↦ ?_⟩
          · simp only [poles, hk0, ↓reduceDIte]; exact hfk _ hj
          · simp only [poles, hk0, ↓reduceDIte]
            simpa [show m - 2 - 2 * (k - 1) - lk = m - 2 * k - lk by omega] using hik _ hj

/-- **Main Coval Expansion Theorem (`Theorem maint`, L1352–1362) and Remark (L1448–1462)**:
For any complex matrix $A \in M_n(\mathbb{C})$ with $n \ge 2$, $\det(p(A))$ admits the finite
coval expansion in terms of eigenvalues $\lambda_j$, secondary values $\lambda_j^{(2)}$,
and real coefficients $\gamma_k \in \mathbb{R}$, with poles at infinity satisfying the
common power law $\omega_j^m = q$. -/
theorem coval_expansion_maint {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (hn : 2 ≤ Fintype.card n) :
    ∃ (eig : Fin (Fintype.card n) → ℂ)
      (χ : Fin (Fintype.card n - 2) → ℂ)
      (γ : ℕ → ℝ)
      (poles : ∀ k : ℕ, Fin (Fintype.card n - 2 * k) → CovalPole),
      A.charpoly.roots = Finset.univ.val.map eig ∧
      (∀ j : Fin (Fintype.card n - 2),
        (secondaryPoly A (conjugateMatrix A)).eval (χ j) = 0) ∧
      (∀ (Abar : Matrix n n ℂ), IsConjugateMatrix A Abar →
        ∀ j : Fin (Fintype.card n - 2), (secondaryPoly A Abar).eval (χ j) = 0) ∧
      (∀ p θ : ℝ,
        (pedalMatrix p θ A).det =
          (∏ j : Fin (Fintype.card n), (pedalCoord p θ (eig j) : ℂ)) -
            ((A.normalityDepartureSq : ℂ) / 4) *
              (∏ j : Fin (Fintype.card n - 2), (pedalCoord p θ (χ j) : ℂ)) +
            ∑ k ∈ Finset.Icc 2 (Fintype.card n / 2),
              ((γ k : ℂ) / (4 : ℂ) ^ k) *
                ∏ j : Fin (Fintype.card n - 2 * k), (pedalCoordPole p θ (poles k j) : ℂ)) ∧
      (∀ k ∈ Finset.Icc 2 (Fintype.card n / 2),
        ∃ (l : ℕ) (_ : l ≤ Fintype.card n - 2 * k) (q : ℂ),
          (∀ j : Fin (Fintype.card n - 2 * k), j.val < l → ∃ z : ℂ, poles k j = .finite z) ∧
          (∀ j : Fin (Fintype.card n - 2 * k), l ≤ j.val →
            ∃ ω : ℂ, poles k j = .atInf ω ∧ ω ^ (Fintype.card n - 2 * k - l) = q)) := by
  set N := Fintype.card n
  let Abar := conjugateMatrix A
  have hconj : IsConjugateMatrix A Abar := isConjugateMatrix_conjugateMatrix A
  let rootsList : List ℂ := A.charpoly.roots.toList
  have hlen : rootsList.length = N := by
    rw [Multiset.length_toList, Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits A.charpoly),
      Matrix.charpoly_natDegree_eq_dim]
  let eig : Fin N → ℂ := fun j ↦ rootsList.get (Fin.cast hlen.symm j)
  have heig_roots : A.charpoly.roots = Finset.univ.val.map eig := by
    have hlist : rootsList = List.ofFn eig := List.ext_getElem (by simp [hlen]) fun i _ _ ↦ by
      simp [eig]
    rw [Fin.univ_val_map, ← hlist, Multiset.coe_toList]
  let f0Sub : MvPolynomial (Fin 3) ℂ := ∏ j : Fin N, covalFactor (.finite (eig j))
  have hf0Sub_det : f0Sub = Matrix.det
      (X₃ 0 • (1 : Matrix n n (MvPolynomial (Fin 3) ℂ)) -
        X₃ 1 • Abar.map MvPolynomial.C - X₃ 2 • A.map MvPolynomial.C) := by
    rw [mvPolynomial_det_linear_sub_isConjugateMatrix hconj, heig_roots, Multiset.map_map,
      ← Finset.prod_eq_multiset_prod]
    exact Finset.prod_congr rfl fun j _ ↦ by simp [covalFactor_finite]
  have hf0Sub_hom : f0Sub.IsHomogeneous N := by
    have h := MvPolynomial.IsHomogeneous.prod Finset.univ
      (fun j : Fin N ↦ covalFactor (.finite (eig j))) (fun _ ↦ 1)
      fun j _ ↦ covalFactor_finite_isHomogeneous (eig j)
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] using h
  have hf0Sub_sym : swapConjPoly f0Sub = f0Sub := by
    rw [map_prod]; refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp [covalFactor_finite, map_sub, map_mul, swapConjPoly_X, swapConjPoly_C,
      show Equiv.swap (1 : Fin 3) 2 0 = 0 by decide]; ring
  have hdiff_zero : ∀ x : ℂ, MvPolynomial.eval ![x, 0, 1] (f0 A - f0Sub) = 0 := fun x ↦ by
    rw [map_sub, eval_f0]
    have hevSub : MvPolynomial.eval ![x, 0, 1] f0Sub =
        (x • (1 : Matrix n n ℂ) - 0 • Abar - 1 • A).det := by
      let φ : MvPolynomial (Fin 3) ℂ →+* ℂ := MvPolynomial.eval ![x, 0, 1]
      rw [hf0Sub_det,
        show (MvPolynomial.eval ![x, 0, 1]) (Matrix.det _) = φ (Matrix.det _) from rfl,
        RingHom.map_det φ]
      congr 1; ext i j; by_cases hij : i = j <;> simp [φ, hij]
    simp [hevSub]
  obtain ⟨f1, hsplit1, hf1_hom, hf1_sym⟩ := greedy_case1
    ((f0_isHomogeneous A).sub hf0Sub_hom) (by rw [map_sub, swapConjPoly_f0, hf0Sub_sym])
    hdiff_zero
  have hf1_eval : ∀ x : ℂ, MvPolynomial.eval ![x, 0, 1] f1 = -(secondaryPoly A Abar).eval x := by
    intro x
    let ψ : MvPolynomial (Fin 3) ℂ →+* Polynomial ℂ :=
      MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.C x, Polynomial.X, 1]
    have hψ_rhs : (ψ (f0 A - f0Sub)).coeff 1 = MvPolynomial.eval ![x, 0, 1] f1 := by
      rw [hsplit1, map_mul, map_mul, show ψ (MvPolynomial.X 1) = Polynomial.X by simp [ψ],
        show ψ (MvPolynomial.X 2) = 1 by simp [ψ], mul_one, Polynomial.coeff_X_mul,
        Polynomial.coeff_zero_eq_eval_zero, ← Polynomial.coe_evalRingHom]
      have hcomp : (Polynomial.evalRingHom 0).comp ψ = MvPolynomial.eval ![x, 0, 1] :=
        MvPolynomial.ringHom_ext (fun _ ↦ by simp [ψ]) (fun i ↦ by fin_cases i <;> simp [ψ])
      exact RingHom.congr_fun hcomp f1
    have hψ_f0 : ψ (f0 A) =
        (((x • (1 : Matrix n n ℂ) - A).map Polynomial.C +
          (Polynomial.X : Polynomial ℂ) • (-Aᴴ).map Polynomial.C)).det := by
      rw [f0_def, RingHom.map_det ψ]
      congr 1; ext i j; by_cases hij : i = j <;> simp [ψ, hij] <;> ring
    have hψ_sub : ψ f0Sub =
        (((x • (1 : Matrix n n ℂ) - A).map Polynomial.C +
          (Polynomial.X : Polynomial ℂ) • (-Abar).map Polynomial.C)).det := by
      rw [hf0Sub_det, RingHom.map_det ψ]
      congr 1; ext i j; by_cases hij : i = j <;> simp [ψ, hij] <;> ring
    rw [← hψ_rhs, map_sub, Polynomial.coeff_sub, hψ_f0, hψ_sub,
      coeff_det_map_C_add_X_smul_one, coeff_det_map_C_add_X_smul_one, eval_secondaryPoly,
      ← Matrix.trace_sub, ← Matrix.mul_sub, ← Matrix.trace_neg, ← Matrix.mul_neg]
    congr 2
    ext i j
    simp only [Matrix.sub_apply, Matrix.neg_apply]
    ring
  have hstep1 : ∃ (χ : Fin (N - 2) → ℂ) (f2 : MvPolynomial (Fin 3) ℂ),
      (∀ j : Fin (N - 2), (secondaryPoly A Abar).eval (χ j) = 0) ∧
      f1 - MvPolynomial.C (-(A.normalityDepartureSq : ℂ)) *
          ∏ j : Fin (N - 2), covalFactor (.finite (χ j)) = X₃ 1 * X₃ 2 * f2 ∧
      f2.IsHomogeneous (N - 4) ∧ swapConjPoly f2 = f2 := by
    by_cases hnorm : IsStarNormal A
    · have hAbar : Abar = Aᴴ := isConjugateMatrix_eq_conjTranspose_of_isStarNormal hnorm hconj
      have hsec0 : secondaryPoly A Abar = 0 := secondaryPoly_eq_zero_of_isStarNormal hnorm hconj
      have hdiff0 : f0 A - f0Sub = 0 := by rw [f0_def, hf0Sub_det, hAbar, sub_self]
      have hf1_zero : f1 = 0 := mul_left_cancel₀ X1_mul_X2_ne_zero (by
        rw [← hsplit1, hdiff0, mul_zero])
      have hdep : A.normalityDepartureSq = 0 :=
        (Matrix.normalityDepartureSq_eq_zero_iff_isStarNormal A).mpr hnorm
      refine ⟨fun _ ↦ 0, 0, fun _ ↦ by simp [hsec0], by simp [hf1_zero, hdep],
        MvPolynomial.isHomogeneous_zero _ _ _, by simp [swapConjPoly_def]⟩
    · let S : Polynomial ℂ := -(secondaryPoly A Abar)
      have hS_deg : S.natDegree = N - 2 := by
        simpa [S, Polynomial.natDegree_neg] using secondaryPoly_natDegree_eq hn hconj hnorm
      have hS_lc : S.leadingCoeff = -(A.normalityDepartureSq : ℂ) := by
        rw [Polynomial.leadingCoeff, hS_deg]
        dsimp only [S]
        rw [Polynomial.coeff_neg, show N - 2 = Fintype.card n - 2 from rfl,
          secondaryPoly_coeff_top hn hconj]
      have hS_ne : -(A.normalityDepartureSq : ℂ) ≠ 0 := by
        rw [neg_ne_zero, Complex.ofReal_ne_zero]
        exact mt (Matrix.normalityDepartureSq_eq_zero_iff_isStarNormal A).mp hnorm
      let rL : List ℂ := S.roots.toList
      have hrL_len : rL.length = N - 2 := by
        rw [Multiset.length_toList, Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits S),
          hS_deg]
      let χ : Fin (N - 2) → ℂ := fun j ↦ rL.get (Fin.cast hrL_len.symm j)
      have hS_prod : S = Polynomial.C (-(A.normalityDepartureSq : ℂ)) *
          ∏ j : Fin (N - 2), (Polynomial.X - Polynomial.C (χ j)) := by
        have hrL_eq : rL = List.ofFn χ := List.ext_getElem (by simp [hrL_len]) fun i _ _ ↦ by
          simp [χ]
        conv_lhs => rw [(IsAlgClosed.splits S).eq_prod_roots, hS_lc]
        congr 1
        rw [← Multiset.coe_toList S.roots, show S.roots.toList = rL from rfl, hrL_eq,
          ← Fin.univ_val_map, Multiset.map_map, ← Finset.prod_eq_multiset_prod]
        simp
      have hχ_root : ∀ j : Fin (N - 2), (secondaryPoly A Abar).eval (χ j) = 0 := fun j ↦ by
        have hev := congrArg (Polynomial.eval (χ j)) hS_prod
        simp only [S, Polynomial.eval_neg, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X] at hev
        rw [Finset.prod_eq_zero (Finset.mem_univ j) (sub_self (χ j)), mul_zero,
          neg_eq_zero] at hev
        exact hev
      have hf1_prod : ∀ x : ℂ, MvPolynomial.eval ![x, 0, 1] f1 =
          -(A.normalityDepartureSq : ℂ) * ∏ j : Fin (N - 2), (x - χ j) := fun x ↦ by
        rw [hf1_eval x, show -(secondaryPoly A Abar).eval x = S.eval x by simp [S], hS_prod]
        simp [Polynomial.eval_prod]
      obtain ⟨hγ_eq, _, f2, hsplit2, hf2_hom, hf2_sym⟩ :=
        greedy_case2 hf1_hom hf1_sym hS_ne χ hf1_prod
      refine ⟨χ, f2, hχ_root, ?_,
        by simpa [show Fintype.card n - 2 - 2 = N - 4 by omega] using hf2_hom, hf2_sym⟩
      simpa only [← hγ_eq, covalFactor_finite, X₃] using hsplit2
  obtain ⟨χ, f2, hχ_root, hsplit2, hf2_hom, hf2_sym⟩ := hstep1
  have hχ_all : ∀ (Abar' : Matrix n n ℂ), IsConjugateMatrix A Abar' →
      ∀ j : Fin (N - 2), (secondaryPoly A Abar').eval (χ j) = 0 := fun Abar' hconj' j ↦ by
    rw [secondaryPoly_indep hconj' hconj]; exact hχ_root j
  have hrest : ∃ (γ : ℕ → ℝ) (poles : ∀ k : ℕ, Fin (N - 2 * k) → CovalPole),
      f2 = ∑ k ∈ Finset.Icc 2 (N / 2), MvPolynomial.C (γ k : ℂ) * (X₃ 1 * X₃ 2) ^ (k - 2) *
          ∏ j : Fin (N - 2 * k), covalFactor (poles k j) ∧
      ∀ k ∈ Finset.Icc 2 (N / 2), ∃ (l : ℕ) (_ : l ≤ N - 2 * k) (q : ℂ),
        (∀ j : Fin (N - 2 * k), j.val < l → ∃ z : ℂ, poles k j = .finite z) ∧
        (∀ j : Fin (N - 2 * k), l ≤ j.val →
          ∃ ω : ℂ, poles k j = .atInf ω ∧ ω ^ (N - 2 * k - l) = q) := by
    by_cases hN4 : N < 4
    · have hf2_0 : X₃ 1 * X₃ 2 * f2 = 0 := by
        have hprod_hom : (MvPolynomial.C (-(A.normalityDepartureSq : ℂ)) *
            ∏ j : Fin (N - 2), covalFactor (.finite (χ j))).IsHomogeneous (N - 2) := by
          have hp := (MvPolynomial.IsHomogeneous.prod Finset.univ
            (fun j : Fin (N - 2) ↦ covalFactor (.finite (χ j))) (fun _ ↦ 1)
            fun j _ ↦ covalFactor_finite_isHomogeneous (χ j)).C_mul
            (-(A.normalityDepartureSq : ℂ))
          simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
            mul_one] using hp
        exact eq_zero_of_X1_mul_X2_mul_isHomogeneous_lt_two (by omega)
          (hsplit2 ▸ hf1_hom.sub hprod_hom)
      refine ⟨fun _ ↦ 0, fun _ _ ↦ .finite 0, ?_, ?_⟩
      · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
        exact mul_left_cancel₀ X1_mul_X2_ne_zero (by simpa using hf2_0)
      · intro k hk; rw [Finset.Icc_eq_empty (by omega)] at hk; simp at hk
    · obtain ⟨γ', poles', hf2_eq, hq'⟩ :=
        greedy_iterate (N / 2 - 1) (N - 4) (by omega) f2 hf2_hom hf2_sym
      let γ : ℕ → ℝ := fun k ↦ γ' (k - 2)
      let poles : ∀ k : ℕ, Fin (N - 2 * k) → CovalPole := fun k ↦
        if hk : 2 ≤ k then fun j ↦ poles' (k - 2) (Fin.cast (by omega) j)
        else fun _ ↦ .finite 0
      refine ⟨γ, poles, ?_, ?_⟩
      · rw [hf2_eq]
        refine Finset.sum_nbij' (· + 2) (· - 2)
          (fun i hi ↦ by rw [Finset.mem_range] at hi; rw [Finset.mem_Icc]; omega)
          (fun k hk ↦ by rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega)
          (fun _ _ ↦ by omega) (fun k hk ↦ by rw [Finset.mem_Icc] at hk; omega) fun i _ ↦ ?_
        have h2 : 2 ≤ i + 2 := by omega
        dsimp only [γ, poles]
        simp only [h2, ↓reduceDIte]
        have hsub : ∀ (k : ℕ) (hk : k = i) (hc : N - 2 * (i + 2) = N - 4 - 2 * k),
            (∏ j : Fin (N - 4 - 2 * i), covalFactor (poles' i j)) =
              ∏ x : Fin (N - 2 * (i + 2)), covalFactor (poles' k (Fin.cast hc x)) := by
          intro k hk hc
          subst hk
          exact (Fintype.prod_equiv (finCongr hc)
            (fun j ↦ covalFactor (poles' k (Fin.cast hc j)))
            (fun j ↦ covalFactor (poles' k j)) fun _ ↦ rfl).symm
        have hpref : MvPolynomial.C (γ' i : ℂ) * (X₃ 1 * X₃ 2) ^ i =
            MvPolynomial.C (γ' (i + 2 - 2) : ℂ) * (X₃ 1 * X₃ 2) ^ (i + 2 - 2) := by
          rw [Nat.add_sub_cancel]
        rw [hpref, hsub (i + 2 - 2) (Nat.add_sub_cancel i 2) (by omega)]
      · intro k hk
        have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
        obtain ⟨lk, hlk, qk, hfk, hik⟩ := hq' (k - 2) (Finset.mem_range.mpr (by
          rw [Finset.mem_Icc] at hk; omega))
        refine ⟨lk, by omega, qk, fun j hj ↦ ?_, fun j hj ↦ ?_⟩
        · simp only [poles, hk2, ↓reduceDIte]; exact hfk _ hj
        · simp only [poles, hk2, ↓reduceDIte]
          simpa [show N - 4 - 2 * (k - 2) - lk = N - 2 * k - lk by omega] using hik _ hj
  obtain ⟨γ, poles, hf2_eq, hq_inf⟩ := hrest
  refine ⟨eig, χ, γ, poles, heig_roots, hχ_root, hχ_all, fun p θ ↦ ?_, hq_inf⟩
  have hf0_poly : f0 A = f0Sub +
      MvPolynomial.C (-(A.normalityDepartureSq : ℂ)) * (X₃ 1 * X₃ 2) *
        (∏ j : Fin (N - 2), covalFactor (.finite (χ j))) +
      ∑ k ∈ Finset.Icc 2 (N / 2), MvPolynomial.C (γ k : ℂ) * (X₃ 1 * X₃ 2) ^ k *
        ∏ j : Fin (N - 2 * k), covalFactor (poles k j) := by
    have hsum : (X₃ 1 * X₃ 2) ^ 2 * ∑ k ∈ Finset.Icc 2 (N / 2),
        MvPolynomial.C (γ k : ℂ) * (X₃ 1 * X₃ 2) ^ (k - 2) *
          ∏ j : Fin (N - 2 * k), covalFactor (poles k j) =
        ∑ k ∈ Finset.Icc 2 (N / 2), MvPolynomial.C (γ k : ℂ) * (X₃ 1 * X₃ 2) ^ k *
          ∏ j : Fin (N - 2 * k), covalFactor (poles k j) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
      rw [show (X₃ 1 * X₃ 2) ^ 2 * (MvPolynomial.C (γ k : ℂ) * (X₃ 1 * X₃ 2) ^ (k - 2) *
          ∏ j : Fin (N - 2 * k), covalFactor (poles k j)) =
          MvPolynomial.C (γ k : ℂ) * ((X₃ 1 * X₃ 2) ^ 2 * (X₃ 1 * X₃ 2) ^ (k - 2)) *
            ∏ j : Fin (N - 2 * k), covalFactor (poles k j) by ring,
        ← pow_add, show 2 + (k - 2) = k by omega]
    calc
      f0 A = f0Sub + (X₃ 1 * X₃ 2) * f1 := eq_add_of_sub_eq' hsplit1
      _ = f0Sub + (X₃ 1 * X₃ 2) * (MvPolynomial.C (-(A.normalityDepartureSq : ℂ)) *
            ∏ j : Fin (N - 2), covalFactor (.finite (χ j)) + (X₃ 1 * X₃ 2) * f2) := by
            rw [eq_add_of_sub_eq' hsplit2]
      _ = f0Sub + MvPolynomial.C (-(A.normalityDepartureSq : ℂ)) * (X₃ 1 * X₃ 2) *
            (∏ j : Fin (N - 2), covalFactor (.finite (χ j))) +
            (X₃ 1 * X₃ 2) ^ 2 * f2 := by ring
      _ = _ := by rw [hf2_eq, hsum]
  let v : Fin 3 → ℂ := ![(p : ℂ), Complex.exp (Complex.I * (θ : ℂ)) / (2 * Complex.I),
    -Complex.exp (-(Complex.I * (θ : ℂ))) / (2 * Complex.I)]
  have hv12 : MvPolynomial.eval v (X₃ 1 * X₃ 2) = (1 / 4 : ℂ) := by
    simpa [v, X₃] using pedal_yz_mul θ
  have hev_c (c : CovalPole) :
      MvPolynomial.eval v (covalFactor c) = (pedalCoordPole p θ c : ℂ) :=
    eval_covalFactor_pedal p θ c
  have hev := congrArg (MvPolynomial.eval v) hf0_poly
  rw [eval_f0_pedal] at hev
  simp only [map_add, map_mul, map_pow, map_prod, map_sum, MvPolynomial.eval_C, hev_c,
    pedalCoordPole_finite, hv12] at hev
  rw [hev]; congr 1
  · simp only [f0Sub, map_prod, hev_c, pedalCoordPole_finite]; ring
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [one_div, inv_pow, div_eq_mul_inv]

/-- **Section 1 Main Coval Theorem (`Theorem maintint`, L256–261)**:
$\det(p(A)) = \sum_{k=0}^{\lfloor n/2 \rfloor} \gamma_k \prod_{j=1}^{n-2k} p(\lambda_j^{(k+1)})$. -/
theorem coval_expansion_maintint {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (hn : 2 ≤ Fintype.card n) :
    ∃ (γ : ℕ → ℝ) (poles : ∀ k : ℕ, Fin (Fintype.card n - 2 * k) → CovalPole),
      (∀ j : Fin (Fintype.card n), ∃ eigj : ℂ,
        poles 0 j = CovalPole.finite eigj ∧ eigj ∈ A.charpoly.roots) ∧
      (∀ j : Fin (Fintype.card n - 2), ∃ χj : ℂ,
        poles 1 (Fin.cast (by omega) j) = CovalPole.finite χj ∧
          (secondaryPoly A (conjugateMatrix A)).eval χj = 0) ∧
      (∀ p θ : ℝ,
        (pedalMatrix p θ A).det =
          ∑ k ∈ Finset.range (Fintype.card n / 2 + 1),
            (γ k : ℂ) *
              ∏ j : Fin (Fintype.card n - 2 * k), (pedalCoordPole p θ (poles k j) : ℂ)) := by
  obtain ⟨eig, χ, γ0, poles0, heig, hχ, _, hdet, _⟩ := coval_expansion_maint A hn
  let γ : ℕ → ℝ := fun k ↦
    if k = 0 then 1 else if k = 1 then -(A.normalityDepartureSq) / 4 else γ0 k / 4 ^ k
  let poles : ∀ k : ℕ, Fin (Fintype.card n - 2 * k) → CovalPole := fun k ↦
    if hk0 : k = 0 then fun j ↦ .finite (eig (Fin.cast (by simp [hk0]) j))
    else if hk1 : k = 1 then fun j ↦ .finite (χ (Fin.cast (by omega) j))
    else poles0 k
  refine ⟨γ, poles, ?_, ?_, fun p θ ↦ ?_⟩
  · intro j
    refine ⟨eig (Fin.cast (by omega) j), by simp [poles], ?_⟩
    rw [heig]
    exact Multiset.mem_map.mpr
      ⟨Fin.cast (by omega) j, Finset.mem_val.mpr (Finset.mem_univ _), rfl⟩
  · intro j
    refine ⟨χ j, ?_, hχ j⟩
    simp only [poles, one_ne_zero, ↓reduceDIte, Fin.cast_eq_self]
  · rw [hdet p θ, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega),
      Finset.sum_eq_sum_Ico_succ_bot (by omega),
      show Finset.Ico 2 (Fintype.card n / 2 + 1) = Finset.Icc 2 (Fintype.card n / 2) by
        ext k; simp]
    have h0 : (γ 0 : ℂ) *
        ∏ j : Fin (Fintype.card n - 2 * 0), (pedalCoordPole p θ (poles 0 j) : ℂ) =
        ∏ j : Fin (Fintype.card n), (pedalCoord p θ (eig j) : ℂ) := by
      simp only [γ, poles, ↓reduceIte, ↓reduceDIte, Complex.ofReal_one, one_mul,
        pedalCoordPole_finite]
      exact Fintype.prod_equiv (finCongr (by omega : Fintype.card n - 2 * 0 = Fintype.card n))
        (fun j ↦ (pedalCoord p θ (eig (Fin.cast (by omega) j)) : ℂ))
        (fun j ↦ (pedalCoord p θ (eig j) : ℂ)) fun _ ↦ rfl
    have h1 : (γ 1 : ℂ) *
        ∏ j : Fin (Fintype.card n - 2 * 1), (pedalCoordPole p θ (poles 1 j) : ℂ) =
        -((A.normalityDepartureSq : ℂ) / 4) *
          ∏ j : Fin (Fintype.card n - 2), (pedalCoord p θ (χ j) : ℂ) := by
      simp only [γ, poles, one_ne_zero, ↓reduceIte, ↓reduceDIte, Complex.ofReal_div,
        Complex.ofReal_neg, Complex.ofReal_ofNat, neg_div, pedalCoordPole_finite]
      have hp1 : (∏ j : Fin (Fintype.card n - 2 * 1),
          (pedalCoord p θ (χ (Fin.cast (by omega) j)) : ℂ)) =
          ∏ j : Fin (Fintype.card n - 2), (pedalCoord p θ (χ j) : ℂ) :=
        Fintype.prod_equiv (finCongr (by omega : Fintype.card n - 2 * 1 = Fintype.card n - 2))
          (fun j ↦ (pedalCoord p θ (χ (Fin.cast (by omega) j)) : ℂ))
          (fun j ↦ (pedalCoord p θ (χ j) : ℂ)) fun _ ↦ rfl
      rw [hp1]
    have h2 : ∑ k ∈ Finset.Icc 2 (Fintype.card n / 2),
        (γ k : ℂ) * ∏ j : Fin (Fintype.card n - 2 * k), (pedalCoordPole p θ (poles k j) : ℂ) =
        ∑ k ∈ Finset.Icc 2 (Fintype.card n / 2), ((γ0 k : ℂ) / (4 : ℂ) ^ k) *
          ∏ j : Fin (Fintype.card n - 2 * k), (pedalCoordPole p θ (poles0 k j) : ℂ) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
      have hk0 : k ≠ 0 := by omega
      have hk1 : k ≠ 1 := by omega
      simp only [γ, poles, hk0, hk1, ↓reduceIte, ↓reduceDIte, Complex.ofReal_div,
        Complex.ofReal_pow, Complex.ofReal_ofNat]
    rw [h0, h1, h2]; ring

/-- **Normal-matrix determinant factorization (`Example numrangenormal`, L1464–1467)**:
for a normal matrix $A$, $\det(p(A)) = \prod_{j=1}^n p(\lambda_j)$. -/
theorem det_pedalMatrix_eq_prod_of_isStarNormal {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hnorm : IsStarNormal A) (p θ : ℝ) :
    (pedalMatrix p θ A).det =
      (A.charpoly.roots.map fun lam ↦ (pedalCoord p θ lam : ℂ)).prod := by
  have hconj := isConjugateMatrix_conjugateMatrix A
  have hbar := isConjugateMatrix_eq_conjTranspose_of_isStarNormal hnorm hconj
  rw [pedalMatrix_def, show (p : ℂ) • (1 : Matrix n n ℂ) -
      (Complex.exp (Complex.I * (θ : ℂ)) / (2 * Complex.I)) • Aᴴ +
      (Complex.exp (-(Complex.I * (θ : ℂ))) / (2 * Complex.I)) • A =
      (p : ℂ) • (1 : Matrix n n ℂ) -
      (Complex.exp (Complex.I * (θ : ℂ)) / (2 * Complex.I)) • Aᴴ -
      (-Complex.exp (-(Complex.I * (θ : ℂ))) / (2 * Complex.I)) • A by ext i j; simp; ring,
    ← hbar, det_linear_sub_isConjugateMatrix hconj]
  congr 1; refine Multiset.map_congr rfl fun lam _ ↦ ?_
  rw [ofReal_pedalCoord_eq]; ring

/-- **Normal-matrix numerical range (`Example numrangenormal`, L1482)**:
the numerical range of a normal complex matrix equals the convex hull of its eigenvalues. -/
theorem numericalRange_eq_convexHull_of_isStarNormal {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hnorm : IsStarNormal A) {d : n → ℂ}
    (hd : A.charpoly.roots = Finset.univ.val.map d) :
    A.numericalRange = convexHull ℝ (Set.range d) := by
  obtain ⟨U, hU, d', hA⟩ :=
    (Matrix.isStarNormal_iff_exists_mem_unitaryGroup_eq_mul_diagonal_mul_star A).mp hnorm
  have hU_left : star U * U = 1 := mem_unitaryGroup_iff'.mp hU
  have hU_right : U * star U = 1 := mem_unitaryGroup_iff.mp hU
  have hUAU : star U * A * U = diagonal d' := by
    rw [hA]; simp only [Matrix.mul_assoc]
    rw [hU_left, Matrix.mul_one, ← Matrix.mul_assoc (star U) U, hU_left, Matrix.one_mul]
  have hroots : Finset.univ.val.map d' = Finset.univ.val.map d := by
    have hcp : (diagonal d').charpoly = A.charpoly := by
      rw [← hUAU, Matrix.mul_assoc, Matrix.charpoly_mul_comm, Matrix.mul_assoc, hU_right,
        Matrix.mul_one]
    have hdiag_roots : (diagonal d').charpoly.roots = Finset.univ.val.map d' := by
      rw [Matrix.charpoly_diagonal, Finset.prod_eq_multiset_prod,
        show (Finset.univ.val.map fun i ↦ Polynomial.X - Polynomial.C (d' i)) =
          (Finset.univ.val.map d').map (fun z ↦ Polynomial.X - Polynomial.C z) by
          rw [Multiset.map_map]; rfl]
      exact Polynomial.roots_multiset_prod_X_sub_C (Finset.univ.val.map d')
    rw [← hd, ← hcp, hdiag_roots]
  have hrange : Set.range d' = Set.range d := by
    ext z; have hz := congrArg (z ∈ ·) hroots; simpa using hz
  rw [← hrange, ← Matrix.numericalRange_conjTranspose_mul_mul_unitary hU A,
    show Uᴴ * A * U = star U * A * U from rfl, hUAU]
  apply le_antisymm
  · intro z hz
    rw [Matrix.mem_numericalRange_iff] at hz
    obtain ⟨x, hx, rfl⟩ := hz
    have hsum_eq : ⟪x, (diagonal d').toEuclideanLin x⟫_ℂ =
        ∑ i : n, (‖x.ofLp i‖ ^ 2 : ℝ) • d' i := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [toLpLin_apply, mulVec_diagonal, RCLike.inner_apply, Complex.real_smul]
      rw [mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, mul_comm]
    have hsq : ∑ i : n, ‖x.ofLp i‖ ^ 2 = 1 := by
      simpa [hx] using (PiLp.norm_sq_eq_of_L2 (fun _ : n ↦ ℂ) x).symm
    rw [hsum_eq]
    exact (convex_convexHull ℝ (Set.range d')).sum_mem (fun i _ ↦ sq_nonneg _) hsq
      fun i _ ↦ subset_convexHull ℝ (Set.range d') ⟨i, rfl⟩
  · exact convexHull_min (Set.range_subset_iff.mpr fun i ↦ by
      simpa using Matrix.diag_mem_numericalRange (diagonal d') i)
      (Matrix.convex_numericalRange (diagonal d'))

end MainCovalTheorem

end Papers.arxiv_2410_03744
