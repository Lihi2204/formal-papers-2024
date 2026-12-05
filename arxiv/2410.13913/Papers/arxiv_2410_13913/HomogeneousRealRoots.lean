/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuqi Hu, Changyu Ren, Ziyi Wang,
   "Newton-Maclaurin type inequalities for linear combinations of elementary symmetric
   functions", arXiv:2410.13913, https://arxiv.org/abs/2410.13913, DOI:
   https://doi.org/10.1017/prm.2025.26. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

import Mathlib.Analysis.Calculus.LocalExtr.Polynomial
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Real-Rooted Homogeneous Bivariate Polynomials and Multiplicity Propagation

Bivariate homogeneous real-rootedness theory, mixed and directional partial-derivative closure,
and sharp upward root-multiplicity propagation for Shuqi Hu, Changyu Ren, and Ziyi Wang,
*Newton-Maclaurin type inequalities for linear combinations of elementary symmetric functions*
(`arXiv:2410.13913`):

1. **Univariate real-rooted derivatives & upward multiplicity (`ℝ[X]`)**: Rolle closure of
   `Polynomial.Splits` under differentiation, the algebraic Wronskian identity, and upward
   multiplicity propagation from `2 ≤ p.derivative.rootMultiplicity γ`.
2. **Real-rooted homogeneous bivariate polynomials (`MvPolynomial (Fin 2) ℝ`)**: affine chart
   dehomogenizations `dehomogX` and `dehomogY`, partial-derivative bridges, linear-factor
   characterization of `IsRealRootedHomogeneous`, coordinate symmetry, and reciprocal
   root-multiplicity inversion (`rootMultiplicity_dehomogX_eq_dehomogY_inv`).
3. **Mixed partial derivatives, directional derivatives, and sharpness**: closure and upward
   multiplicity propagation under `MvPolynomial.pderiv 0`, `MvPolynomial.pderiv 1`, mixed iterates,
   and directional derivatives `dirDeriv α`, together with downward-drop and `γ ≠ 0` sharpness
   witnesses and the general adjacent-zero impossible-gap lemma.

## Main declarations

* `Papers.arxiv_2410_13913.splits_derivative_of_splits`,
  `Papers.arxiv_2410_13913.splits_iterate_derivative_of_splits`,
  `Papers.arxiv_2410_13913.eval_derivative_sq_sub_mul_second_derivative`,
  `Papers.arxiv_2410_13913.rootMultiplicity_eq_succ_of_derivative`.
* `Papers.arxiv_2410_13913.dehomogX`, `Papers.arxiv_2410_13913.dehomogX_def`,
  `Papers.arxiv_2410_13913.dehomogY`, `Papers.arxiv_2410_13913.dehomogY_def`,
  `Papers.arxiv_2410_13913.dehomogX_pderiv_zero`,
  `Papers.arxiv_2410_13913.dehomogY_pderiv_one`,
  `Papers.arxiv_2410_13913.IsRealRootedHomogeneous`,
  `Papers.arxiv_2410_13913.isRealRootedHomogeneous_def`,
  `Papers.arxiv_2410_13913.isRealRootedHomogeneous_iff_exists_linear_factors`,
  `Papers.arxiv_2410_13913.isRealRootedHomogeneous_iff_dehomogY_splits`,
  `Papers.arxiv_2410_13913.rootMultiplicity_dehomogX_eq_dehomogY_inv`.
* `Papers.arxiv_2410_13913.IsRealRootedHomogeneous.pderiv_zero`,
  `Papers.arxiv_2410_13913.IsRealRootedHomogeneous.pderiv_one`,
  `Papers.arxiv_2410_13913.IsRealRootedHomogeneous.iterate_pderiv`,
  `Papers.arxiv_2410_13913.IsRealRootedHomogeneous.rootMultiplicity_eq_succ_of_pderiv_zero`,
  `Papers.arxiv_2410_13913.IsRealRootedHomogeneous.rootMultiplicity_eq_succ_of_pderiv_one`,
  `Papers.arxiv_2410_13913.IsRealRootedHomogeneous.rootMultiplicity_add_of_iterate_pderiv`,
  `Papers.arxiv_2410_13913.dirDeriv`, `Papers.arxiv_2410_13913.dirDeriv_def`,
  `Papers.arxiv_2410_13913.IsRealRootedHomogeneous.dirDeriv`,
  `Papers.arxiv_2410_13913.IsRealRootedHomogeneous.iterate_dirDeriv`,
  `Papers.arxiv_2410_13913.coeff_eq_zero_of_adj_eq_zero_of_isRealRootedHomogeneous`,
  `Papers.arxiv_2410_13913.realRootedHomogeneous_pderiv_zero_multiplicity_drop_counterexample`,
  `Papers.arxiv_2410_13913.realRootedHomogeneous_pderiv_one_zero_root_sharpness`.

## Source correspondence

Read against `main.tex` (`arXiv:2410.13913`):

* Lemma 2.2 (`\label{lem2.2}`, Section 2, `lines 413–429`):
  `Papers.arxiv_2410_13913.IsRealRootedHomogeneous`,
  `Papers.arxiv_2410_13913.IsRealRootedHomogeneous.pderiv_zero`,
  `Papers.arxiv_2410_13913.IsRealRootedHomogeneous.pderiv_one`,
  `Papers.arxiv_2410_13913.IsRealRootedHomogeneous.iterate_pderiv`,
  `Papers.arxiv_2410_13913.IsRealRootedHomogeneous.rootMultiplicity_eq_succ_of_pderiv_zero`,
  `Papers.arxiv_2410_13913.IsRealRootedHomogeneous.rootMultiplicity_eq_succ_of_pderiv_one`,
  `Papers.arxiv_2410_13913.IsRealRootedHomogeneous.rootMultiplicity_add_of_iterate_pderiv`.

## Formalization Notes

* **Statement discrepancy in Lemma 2.2 (`\label{lem2.2}`, second sentence)**: In
  `main.tex` (`lines 425–428`), the second sentence states that if an
  equation $Q$ obtained by partial differentiation of $F$ has a multiple root $\gamma$, then
  $\gamma$ is also a higher-multiplicity root of the equation derived *from the differentiation of*
  $Q$. Differentiating $Q$ lowers the multiplicity of a finite multiple root by $1$
  (`Papers.arxiv_2410_13913.realRootedHomogeneous_pderiv_zero_multiplicity_drop_counterexample`:
  for $F(x, y) = (x - y)^2 (x + y)$, $\gamma = 1$ has multiplicity $2$ in $F(x, 1) = 0$ and
  multiplicity $1$ in $\partial_x F(x, 1) = 0$). The classical Sylvester–Newton rule propagates
  multiplicity upward: if a partial derivative of $Q$ has a multiple root $\gamma$ (multiplicity
  $\ge 2$), then $\gamma$ is a root of $Q$ of multiplicity one greater. See
  `README.md#formalization-notes`.
-/

public section

open scoped Polynomial

namespace Papers.arxiv_2410_13913

/-! ### 1. Univariate real-rooted derivatives and upward multiplicity (`ℝ[X]`) -/

section UnivariateRealRoots

/-- By Rolle's theorem, the formal derivative of a real polynomial that splits over `ℝ` also splits
over `ℝ`. -/
theorem splits_derivative_of_splits {p : ℝ[X]} (hp : p.Splits) : p.derivative.Splits := by
  by_cases hdeg : p.natDegree ≤ 1
  · exact Polynomial.Splits.of_natDegree_le_one (p.natDegree_derivative_le.trans (by omega))
  · have hgt : 1 < p.natDegree := Nat.lt_of_not_ge hdeg
    have hp0 : p ≠ 0 := fun h ↦ by simp [h] at hgt
    have hlead : p.coeff p.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp0
    have hnd : p.derivative.natDegree = p.natDegree - 1 := by
      refine le_antisymm p.natDegree_derivative_le (Polynomial.le_natDegree_of_ne_zero ?_)
      rw [Polynomial.coeff_derivative, Nat.sub_add_cancel (by omega)]
      have hcast : ((p.natDegree - 1 : ℕ) : ℝ) + 1 ≠ 0 := by
        rw [← Nat.cast_add_one, Nat.sub_add_cancel (by omega)]
        exact Nat.cast_ne_zero.mpr (by omega)
      exact mul_ne_zero hlead hcast
    have hcard_le : p.derivative.roots.card ≤ p.derivative.natDegree := Polynomial.card_roots' _
    have hrolle : p.roots.card ≤ p.derivative.roots.card + 1 :=
      Polynomial.card_roots_le_derivative p
    have hpcard : p.roots.card = p.natDegree := hp.natDegree_eq_card_roots.symm
    exact Polynomial.splits_iff_card_roots.mpr (by omega)

/-- Iterated formal derivatives of a real polynomial that splits over `ℝ` also split over `ℝ`. -/
theorem splits_iterate_derivative_of_splits {p : ℝ[X]} (hp : p.Splits) (r : ℕ) :
    (Polynomial.derivative^[r] p).Splits := by
  induction r with
  | zero => exact hp
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    exact splits_derivative_of_splits ih

/-- Algebraic Wronskian identity for a factored real polynomial
`h = C c * ∏ i : Fin q, (X - C (r i))`: `(h'(x))^2 - h(x) h''(x)` equals `c^2` times the sum of
squares of the elementary leave-one-out products. -/
theorem eval_derivative_sq_sub_mul_second_derivative {q : ℕ} (c : ℝ) (r : Fin q → ℝ) (x : ℝ) :
    let h : ℝ[X] := Polynomial.C c * ∏ i : Fin q, (Polynomial.X - Polynomial.C (r i))
    (h.derivative.eval x) ^ 2 - h.eval x * h.derivative.derivative.eval x =
      c ^ 2 * ∑ i : Fin q, (∏ j ∈ Finset.univ.erase i, (x - r j)) ^ 2 := by
  intro h
  set u : Fin q → ℝ := fun i ↦ ∏ j ∈ Finset.univ.erase i, (x - r j)
  have hh : h.eval x = c * ∏ i : Fin q, (x - r i) := by simp [h, Polynomial.eval_prod]
  have hd1 : h.derivative =
      Polynomial.C c * ∑ i : Fin q, ∏ j ∈ Finset.univ.erase i,
        (Polynomial.X - Polynomial.C (r j)) := by simp [h, Polynomial.derivative_prod_finset]
  have hh1 : h.derivative.eval x = c * ∑ i : Fin q, u i := by
    rw [hd1, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_finsetSum]
    exact congrArg (c * ·) (Finset.sum_congr rfl fun i _ ↦ by simp [u, Polynomial.eval_prod])
  have hd2 : h.derivative.derivative =
      Polynomial.C c * ∑ i : Fin q, ∑ k ∈ Finset.univ.erase i,
        ∏ j ∈ (Finset.univ.erase i).erase k, (Polynomial.X - Polynomial.C (r j)) := by
    rw [hd1, Polynomial.derivative_C_mul, map_sum]
    exact congrArg (Polynomial.C c * ·)
      (Finset.sum_congr rfl fun i _ ↦ by simp [Polynomial.derivative_prod_finset])
  have hh2 : h.derivative.derivative.eval x =
      c * ∑ i : Fin q, ∑ k ∈ Finset.univ.erase i,
        ∏ j ∈ (Finset.univ.erase i).erase k, (x - r j) := by
    rw [hd2, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_finsetSum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Polynomial.eval_finsetSum]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [Polynomial.eval_prod]
  have hprod : ∀ i : Fin q, ∀ k ∈ Finset.univ.erase i,
      u i * u k = (∏ j : Fin q, (x - r j)) *
        ∏ j ∈ (Finset.univ.erase i).erase k, (x - r j) := fun i k hk ↦ by
    have h1 : u i = (x - r k) * ∏ j ∈ (Finset.univ.erase i).erase k, (x - r j) :=
      (Finset.mul_prod_erase (Finset.univ.erase i) (fun j ↦ x - r j) hk).symm
    have h2 : ∏ j : Fin q, (x - r j) = (x - r k) * u k :=
      (Finset.mul_prod_erase Finset.univ (fun j ↦ x - r j) (Finset.mem_univ k)).symm
    rw [h1, h2]; ring
  have hsq : (∑ i : Fin q, u i) ^ 2 =
      (∑ i : Fin q, u i ^ 2) + (∏ j : Fin q, (x - r j)) *
        ∑ i : Fin q, ∑ k ∈ Finset.univ.erase i,
          ∏ j ∈ (Finset.univ.erase i).erase k, (x - r j) := by
    rw [sq, Finset.sum_mul]
    have hsplit : ∀ i : Fin q, u i * ∑ k : Fin q, u k =
        u i ^ 2 + ∑ k ∈ Finset.univ.erase i, u i * u k := fun i ↦ by
      rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), sq]
    rw [Finset.sum_congr rfl fun i _ ↦ hsplit i, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k hk ↦ hprod i k hk
  rw [hh, hh1, hh2, mul_pow, hsq]; ring

private lemma splits_eq_prod_fin {h : ℝ[X]} (hs : h.Splits) :
    ∃ r : Fin h.natDegree → ℝ,
      h = Polynomial.C h.leadingCoeff *
        ∏ i : Fin h.natDegree, (Polynomial.X - Polynomial.C (r i)) := by
  have hcard : h.roots.toList.length = h.natDegree := by
    rw [Multiset.length_toList, ← hs.natDegree_eq_card_roots]
  refine ⟨fun i ↦ h.roots.toList.get (Fin.cast hcard.symm i), ?_⟩
  conv_lhs => rw [hs.eq_prod_roots]
  congr 1
  conv_lhs => rw [← Multiset.coe_toList h.roots, Multiset.map_coe, Multiset.prod_coe]
  have hlist : (h.roots.toList.map fun a ↦ Polynomial.X - Polynomial.C a).prod =
      ∏ i : Fin h.roots.toList.length, (Polynomial.X - Polynomial.C (h.roots.toList.get i)) := by
    rw [← List.prod_ofFn]
    exact congrArg List.prod (List.ext_get (by simp) fun n _ _ ↦ by simp)
  rw [hlist]
  exact Finset.prod_equiv (finCongr hcard) (fun _ ↦ by simp) fun i _ ↦ by simp [finCongr_apply]

/-- Upward root-multiplicity propagation for split real polynomials: if `p` splits over `ℝ`,
`p.derivative ≠ 0`, and `γ` is a multiple root of `p.derivative` (`2 ≤ rootMultiplicity`), then `γ`
is a root of `p` of multiplicity `p.derivative.rootMultiplicity γ + 1`. -/
theorem rootMultiplicity_eq_succ_of_derivative {p : ℝ[X]} (hp : p.Splits)
    (hdp : p.derivative ≠ 0) {γ : ℝ} (hμ : 2 ≤ p.derivative.rootMultiplicity γ) :
    p.rootMultiplicity γ = p.derivative.rootMultiplicity γ + 1 := by
  have hdeg : 1 ≤ p.natDegree := by
    by_contra hlt
    have hpC : p = Polynomial.C (p.coeff 0) :=
      Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_not_pos hlt)
    exact hdp (by rw [hpC, Polynomial.derivative_C])
  have hp0 : p ≠ 0 := fun h0 ↦ by subst h0; simp at hdeg
  have hd1 : p.derivative.eval γ = 0 := by
    simpa using Polynomial.isRoot_iterate_derivative_of_lt_rootMultiplicity (p := p.derivative)
      (t := γ) (n := 0) (by omega)
  have hd2 : p.derivative.derivative.eval γ = 0 := by
    simpa using Polynomial.isRoot_iterate_derivative_of_lt_rootMultiplicity (p := p.derivative)
      (t := γ) (n := 1) (by omega)
  obtain ⟨r, hp_eq⟩ := splits_eq_prod_fin hp
  have hid := eval_derivative_sq_sub_mul_second_derivative p.leadingCoeff r γ
  dsimp only at hid
  rw [← hp_eq, hd1, hd2] at hid
  have hsum0 : ∑ i : Fin p.natDegree, (∏ j ∈ Finset.univ.erase i, (γ - r j)) ^ 2 = 0 := by
    have hlead0 : p.leadingCoeff ^ 2 ≠ 0 := pow_ne_zero 2 (Polynomial.leadingCoeff_ne_zero.mpr hp0)
    have hprod0 : p.leadingCoeff ^ 2 *
        ∑ i : Fin p.natDegree, (∏ j ∈ Finset.univ.erase i, (γ - r j)) ^ 2 = 0 := by linarith
    exact (mul_eq_zero.mp hprod0).resolve_left hlead0
  have hall0 : ∀ i : Fin p.natDegree, (∏ j ∈ Finset.univ.erase i, (γ - r j)) ^ 2 = 0 := fun i ↦
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum0 i (Finset.mem_univ i)
  have hp_erase0 : ∏ j ∈ Finset.univ.erase (⟨0, hdeg⟩ : Fin p.natDegree), (γ - r j) = 0 :=
    sq_eq_zero_iff.mp (hall0 ⟨0, hdeg⟩)
  have hroot : p.IsRoot γ := by
    rw [Polynomial.IsRoot.def]
    conv_lhs => rw [hp_eq]
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
    have hmul : ∏ j : Fin p.natDegree, (γ - r j) =
        (γ - r ⟨0, hdeg⟩) * ∏ j ∈ Finset.univ.erase (⟨0, hdeg⟩ : Fin p.natDegree), (γ - r j) :=
      (Finset.mul_prod_erase Finset.univ (fun j ↦ γ - r j) (Finset.mem_univ _)).symm
    simp [Polynomial.eval_sub, hmul, hp_erase0]
  have hrel := Polynomial.derivative_rootMultiplicity_of_root hroot
  omega

end UnivariateRealRoots

/-! ### 2. Real-rooted homogeneous bivariate polynomials (`MvPolynomial (Fin 2) ℝ`) -/

section HomogeneousBivariate

/-- Affine dehomogenization $F(x, 1) \in \mathbb{R}[X]$ of a bivariate polynomial
$F \in \mathbb{R}[X_0, X_1]$ along $X_1 = 1$. -/
noncomputable def dehomogX (F : MvPolynomial (Fin 2) ℝ) : ℝ[X] :=
  MvPolynomial.aeval ![Polynomial.X, (1 : ℝ[X])] F

theorem dehomogX_def (F : MvPolynomial (Fin 2) ℝ) :
    dehomogX F = MvPolynomial.aeval ![Polynomial.X, (1 : ℝ[X])] F := by
  unfold dehomogX; rfl

/-- Affine dehomogenization $F(1, y) \in \mathbb{R}[X]$ of a bivariate polynomial
$F \in \mathbb{R}[X_0, X_1]$ along $X_0 = 1$. -/
noncomputable def dehomogY (F : MvPolynomial (Fin 2) ℝ) : ℝ[X] :=
  MvPolynomial.aeval ![(1 : ℝ[X]), Polynomial.X] F

theorem dehomogY_def (F : MvPolynomial (Fin 2) ℝ) :
    dehomogY F = MvPolynomial.aeval ![(1 : ℝ[X]), Polynomial.X] F := by
  unfold dehomogY; rfl

@[simp, grind =] theorem dehomogX_zero : dehomogX 0 = 0 := by simp [dehomogX_def]
@[simp, grind =] theorem dehomogX_one : dehomogX 1 = 1 := by simp [dehomogX_def]
@[simp, grind =] theorem dehomogX_C (c : ℝ) : dehomogX (MvPolynomial.C c) = Polynomial.C c := by
  simp [dehomogX_def]
@[simp, grind =] theorem dehomogX_X_zero : dehomogX (MvPolynomial.X 0) = Polynomial.X := by
  simp [dehomogX_def]
@[simp, grind =] theorem dehomogX_X_one : dehomogX (MvPolynomial.X 1) = 1 := by
  simp [dehomogX_def]
@[simp, grind =] theorem dehomogX_add (F G : MvPolynomial (Fin 2) ℝ) :
    dehomogX (F + G) = dehomogX F + dehomogX G := by simp [dehomogX_def]
@[simp, grind =] theorem dehomogX_sub (F G : MvPolynomial (Fin 2) ℝ) :
    dehomogX (F - G) = dehomogX F - dehomogX G := by simp [dehomogX_def]
@[simp, grind =] theorem dehomogX_neg (F : MvPolynomial (Fin 2) ℝ) :
    dehomogX (-F) = -dehomogX F := by simp [dehomogX_def]
@[simp, grind =] theorem dehomogX_mul (F G : MvPolynomial (Fin 2) ℝ) :
    dehomogX (F * G) = dehomogX F * dehomogX G := by simp [dehomogX_def]
@[simp, grind =] theorem dehomogX_pow (F : MvPolynomial (Fin 2) ℝ) (m : ℕ) :
    dehomogX (F ^ m) = (dehomogX F) ^ m := by simp [dehomogX_def]

/-- Distribution of `dehomogX` over `Finset.sum`. -/
theorem dehomogX_sum {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin 2) ℝ) :
    dehomogX (∑ i ∈ s, f i) = ∑ i ∈ s, dehomogX (f i) := by simp [dehomogX_def]

/-- Distribution of `dehomogX` over `Finset.prod`. -/
theorem dehomogX_prod {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin 2) ℝ) :
    dehomogX (∏ i ∈ s, f i) = ∏ i ∈ s, dehomogX (f i) := by simp [dehomogX_def]

@[simp, grind =] theorem dehomogY_zero : dehomogY 0 = 0 := by simp [dehomogY_def]
@[simp, grind =] theorem dehomogY_one : dehomogY 1 = 1 := by simp [dehomogY_def]
@[simp, grind =] theorem dehomogY_C (c : ℝ) : dehomogY (MvPolynomial.C c) = Polynomial.C c := by
  simp [dehomogY_def]
@[simp, grind =] theorem dehomogY_X_zero : dehomogY (MvPolynomial.X 0) = 1 := by
  simp [dehomogY_def]
@[simp, grind =] theorem dehomogY_X_one : dehomogY (MvPolynomial.X 1) = Polynomial.X := by
  simp [dehomogY_def]
@[simp, grind =] theorem dehomogY_add (F G : MvPolynomial (Fin 2) ℝ) :
    dehomogY (F + G) = dehomogY F + dehomogY G := by simp [dehomogY_def]
@[simp, grind =] theorem dehomogY_sub (F G : MvPolynomial (Fin 2) ℝ) :
    dehomogY (F - G) = dehomogY F - dehomogY G := by simp [dehomogY_def]
@[simp, grind =] theorem dehomogY_neg (F : MvPolynomial (Fin 2) ℝ) :
    dehomogY (-F) = -dehomogY F := by simp [dehomogY_def]
@[simp, grind =] theorem dehomogY_mul (F G : MvPolynomial (Fin 2) ℝ) :
    dehomogY (F * G) = dehomogY F * dehomogY G := by simp [dehomogY_def]
@[simp, grind =] theorem dehomogY_pow (F : MvPolynomial (Fin 2) ℝ) (m : ℕ) :
    dehomogY (F ^ m) = (dehomogY F) ^ m := by simp [dehomogY_def]

/-- Distribution of `dehomogY` over `Finset.sum`. -/
theorem dehomogY_sum {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin 2) ℝ) :
    dehomogY (∑ i ∈ s, f i) = ∑ i ∈ s, dehomogY (f i) := by simp [dehomogY_def]

/-- Distribution of `dehomogY` over `Finset.prod`. -/
theorem dehomogY_prod {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin 2) ℝ) :
    dehomogY (∏ i ∈ s, f i) = ∏ i ∈ s, dehomogY (f i) := by simp [dehomogY_def]

@[simp, grind =] theorem eval_dehomogX (F : MvPolynomial (Fin 2) ℝ) (x : ℝ) :
    (dehomogX F).eval x = MvPolynomial.eval ![x, 1] F := by
  induction F using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i ih => fin_cases i <;> simp [ih]

@[simp, grind =] theorem eval_dehomogY (F : MvPolynomial (Fin 2) ℝ) (y : ℝ) :
    (dehomogY F).eval y = MvPolynomial.eval ![1, y] F := by
  induction F using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i ih => fin_cases i <;> simp [ih]

/-- Dehomogenizing `∂F / ∂X₀` along `X₁ = 1` commutes with univariate formal differentiation. -/
theorem dehomogX_pderiv_zero (F : MvPolynomial (Fin 2) ℝ) :
    dehomogX (MvPolynomial.pderiv 0 F) = (dehomogX F).derivative := by
  induction F using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i ih =>
    rw [MvPolynomial.pderiv_mul, dehomogX_add, dehomogX_mul, dehomogX_mul, ih]
    fin_cases i <;> simp [Polynomial.derivative_mul]

/-- Dehomogenizing `∂F / ∂X₁` along `X₀ = 1` commutes with univariate formal differentiation. -/
theorem dehomogY_pderiv_one (F : MvPolynomial (Fin 2) ℝ) :
    dehomogY (MvPolynomial.pderiv 1 F) = (dehomogY F).derivative := by
  induction F using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i ih =>
    rw [MvPolynomial.pderiv_mul, dehomogY_add, dehomogY_mul, dehomogY_mul, ih]
    fin_cases i <;> simp [Polynomial.derivative_mul]

private lemma fin2_finsupp_eq_single_add (d : Fin 2 →₀ ℕ) :
    d = Finsupp.single 0 (d 0) + Finsupp.single 1 (d 1) := by
  ext i; fin_cases i <;> simp

private lemma monomial_fin2_eq (d : Fin 2 →₀ ℕ) (r : ℝ) :
    MvPolynomial.monomial d r =
      MvPolynomial.C r * MvPolynomial.X 0 ^ (d 0) * MvPolynomial.X 1 ^ (d 1) := by
  conv_lhs => rw [fin2_finsupp_eq_single_add d]
  have h1 : MvPolynomial.monomial (Finsupp.single (0 : Fin 2) (d 0)) r *
      MvPolynomial.monomial (Finsupp.single (1 : Fin 2) (d 1)) (1 : ℝ) =
      MvPolynomial.monomial (Finsupp.single 0 (d 0) + Finsupp.single 1 (d 1)) r := by
    rw [MvPolynomial.monomial_mul_monomial, mul_one]
  rw [← h1, ← MvPolynomial.C_mul_X_pow_eq_monomial, ← MvPolynomial.X_pow_eq_monomial]

private lemma eq_sum_dehomogX_coeff_of_isHomogeneous {n : ℕ} {F : MvPolynomial (Fin 2) ℝ}
    (hF : F.IsHomogeneous n) :
    F = ∑ k ∈ Finset.range (n + 1),
      MvPolynomial.C ((dehomogX F).coeff k) * MvPolynomial.X 0 ^ k *
        MvPolynomial.X 1 ^ (n - k) := by
  change MvPolynomial.IsWeightedHomogeneous 1 F n at hF
  induction hF using MvPolynomial.IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add p q _ _ ihp ihq =>
    conv_lhs => rw [ihp, ihq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [dehomogX_add, Polynomial.coeff_add, map_add]; ring
  | monomial d r hr =>
    have hd_sum : d 0 + d 1 = n := by
      have hw : Finsupp.weight (1 : Fin 2 → ℕ) d = d 0 + d 1 := by
        conv_lhs => rw [fin2_finsupp_eq_single_add d]
        simp [Finsupp.weight_apply, Finsupp.sum_fintype]
      omega
    rw [monomial_fin2_eq d r]
    have hdx : dehomogX (MvPolynomial.C r * MvPolynomial.X 0 ^ d 0 * MvPolynomial.X 1 ^ d 1) =
        Polynomial.C r * Polynomial.X ^ d 0 := by simp
    rw [hdx, Finset.sum_eq_single (d 0)]
    · simp [show n - d 0 = d 1 by omega]
    · intro k _ hk; simp [hk]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot

/-- For a homogeneous bivariate polynomial `F` of degree `n`, `dehomogX F = 0` iff `F = 0`. -/
theorem dehomogX_eq_zero_iff_of_isHomogeneous {n : ℕ} {F : MvPolynomial (Fin 2) ℝ}
    (hF : F.IsHomogeneous n) : dehomogX F = 0 ↔ F = 0 := by
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ by simp [h0]⟩
  rw [eq_sum_dehomogX_coeff_of_isHomogeneous hF, h0]; simp

private lemma eq_of_isHomogeneous_of_dehomogX_eq {n : ℕ} {F G : MvPolynomial (Fin 2) ℝ}
    (hF : F.IsHomogeneous n) (hG : G.IsHomogeneous n) (h : dehomogX F = dehomogX G) : F = G := by
  rw [← sub_eq_zero]
  exact (dehomogX_eq_zero_iff_of_isHomogeneous (hF.sub hG)).mp (by simp [h])

private lemma natDegree_dehomogX_le_of_isHomogeneous {n : ℕ} {F : MvPolynomial (Fin 2) ℝ}
    (hF : F.IsHomogeneous n) : (dehomogX F).natDegree ≤ n := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ ?_
  have hexp : dehomogX F =
      ∑ k ∈ Finset.range (n + 1), Polynomial.C ((dehomogX F).coeff k) * Polynomial.X ^ k := by
    conv_lhs => rw [eq_sum_dehomogX_coeff_of_isHomogeneous hF]
    rw [dehomogX_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by simp
  conv_lhs => rw [hexp]
  rw [Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hmk : m ≠ k := by have := Finset.mem_range.mp hk; omega
  simp [hmk]

private lemma dehomogX_rename_swap (F : MvPolynomial (Fin 2) ℝ) :
    dehomogX (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) F) = dehomogY F := by
  induction F using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i ih =>
    rw [map_mul, MvPolynomial.rename_X, dehomogX_mul, dehomogY_mul, ih]
    fin_cases i <;> simp

private lemma dehomogY_eq_zero_iff_of_isHomogeneous {n : ℕ} {F : MvPolynomial (Fin 2) ℝ}
    (hF : F.IsHomogeneous n) : dehomogY F = 0 ↔ F = 0 := by
  rw [← dehomogX_rename_swap, dehomogX_eq_zero_iff_of_isHomogeneous hF.rename_isHomogeneous]
  exact (MvPolynomial.renameEquiv ℝ (Equiv.swap (0 : Fin 2) 1)).map_eq_zero_iff

/-- A bivariate polynomial `F : MvPolynomial (Fin 2) ℝ` is real-rooted homogeneous of degree `n`
if it is homogeneous of degree `n`, nonzero, and its affine dehomogenization `dehomogX F` splits
into linear factors over `ℝ`. -/
def IsRealRootedHomogeneous (n : ℕ) (F : MvPolynomial (Fin 2) ℝ) : Prop :=
  F.IsHomogeneous n ∧ F ≠ 0 ∧ (dehomogX F).Splits

theorem isRealRootedHomogeneous_def (n : ℕ) (F : MvPolynomial (Fin 2) ℝ) :
    IsRealRootedHomogeneous n F ↔ F.IsHomogeneous n ∧ F ≠ 0 ∧ (dehomogX F).Splits := by
  unfold IsRealRootedHomogeneous; rfl

private lemma linear_factor_dehomogX_ne_zero {u v : ℝ} (huv : u ≠ 0 ∨ v ≠ 0) :
    (Polynomial.C u * Polynomial.X - Polynomial.C v) ≠ 0 := by
  intro h0
  have he0 : (Polynomial.C u * Polynomial.X - Polynomial.C v).eval 0 = 0 := by rw [h0]; simp
  have he1 : (Polynomial.C u * Polynomial.X - Polynomial.C v).eval 1 = 0 := by rw [h0]; simp
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    mul_zero, zero_sub, mul_one] at he0 he1
  rcases huv with hu | hv
  · exact hu (by linarith)
  · exact hv (by linarith)

private lemma linear_factor_dehomogY_ne_zero {u v : ℝ} (huv : u ≠ 0 ∨ v ≠ 0) :
    (Polynomial.C u - Polynomial.C v * Polynomial.X) ≠ 0 := by
  intro h0
  have he0 : (Polynomial.C u - Polynomial.C v * Polynomial.X).eval 0 = 0 := by rw [h0]; simp
  have he1 : (Polynomial.C u - Polynomial.C v * Polynomial.X).eval 1 = 0 := by rw [h0]; simp
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    mul_zero, sub_zero, mul_one] at he0 he1
  rcases huv with hu | hv
  · exact hu he0
  · exact hv (by linarith)

private lemma linear_bivariate_ne_zero {u v : ℝ} (huv : u ≠ 0 ∨ v ≠ 0) :
    (MvPolynomial.C u * MvPolynomial.X 0 - MvPolynomial.C v * MvPolynomial.X 1 :
        MvPolynomial (Fin 2) ℝ) ≠ 0 := fun h0 ↦
  linear_factor_dehomogX_ne_zero huv (by simpa using congrArg dehomogX h0)

private lemma prod_linear_bivariate_isHomogeneous {n : ℕ} (c : ℝ) (u v : Fin n → ℝ) :
    (MvPolynomial.C c *
      ∏ r : Fin n, (MvPolynomial.C (u r) * MvPolynomial.X (0 : Fin 2) -
        MvPolynomial.C (v r) * MvPolynomial.X 1)).IsHomogeneous n := by
  have hprod : (∏ r : Fin n, (MvPolynomial.C (u r) * MvPolynomial.X (0 : Fin 2) -
      MvPolynomial.C (v r) * MvPolynomial.X 1)).IsHomogeneous (∑ _r : Fin n, 1) :=
    MvPolynomial.IsHomogeneous.prod _ _ _ fun r _ ↦
      (MvPolynomial.isHomogeneous_C_mul_X (u r) 0).sub
        (MvPolynomial.isHomogeneous_C_mul_X (v r) 1)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hprod
  exact hprod.C_mul c

private lemma natDegree_C_mul_X_sub_C_le_one (u v : ℝ) :
    (Polynomial.C u * Polynomial.X - Polynomial.C v).natDegree ≤ 1 := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ ?_
  have hm0 : m ≠ 0 := by omega
  have hm1 : 1 ≠ m := by omega
  simp [Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C, hm0, hm1]

private lemma natDegree_C_sub_C_mul_X_le_one (u v : ℝ) :
    (Polynomial.C u - Polynomial.C v * Polynomial.X).natDegree ≤ 1 := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ ?_
  have hm0 : m ≠ 0 := by omega
  have hm1 : 1 ≠ m := by omega
  simp [Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C, hm0, hm1]

private lemma splits_dehomogY_prod_linear {n : ℕ} (c : ℝ) (u v : Fin n → ℝ) :
    (dehomogY (MvPolynomial.C c *
      ∏ r : Fin n, (MvPolynomial.C (u r) * MvPolynomial.X (0 : Fin 2) -
        MvPolynomial.C (v r) * MvPolynomial.X 1))).Splits := by
  rw [dehomogY_mul, dehomogY_C, dehomogY_prod]
  refine Polynomial.Splits.C_mul (Polynomial.Splits.prod fun r _ ↦ ?_) c
  rw [dehomogY_sub, dehomogY_mul, dehomogY_mul, dehomogY_C, dehomogY_C,
    dehomogY_X_zero, dehomogY_X_one, mul_one]
  exact Polynomial.Splits.of_natDegree_le_one (natDegree_C_sub_C_mul_X_le_one (u r) (v r))

/-- Equivalence between `IsRealRootedHomogeneous n F` and existence of a factorization into `n`
nontrivial real homogeneous linear forms `u_r X₀ - v_r X₁` up to a nonzero real scalar `c`. -/
theorem isRealRootedHomogeneous_iff_exists_linear_factors {n : ℕ}
    {F : MvPolynomial (Fin 2) ℝ} :
    IsRealRootedHomogeneous n F ↔
      ∃ (c : ℝ) (u v : Fin n → ℝ),
        c ≠ 0 ∧ (∀ r, u r ≠ 0 ∨ v r ≠ 0) ∧
          F = MvPolynomial.C c *
            ∏ r : Fin n, (MvPolynomial.C (u r) * MvPolynomial.X 0 -
              MvPolynomial.C (v r) * MvPolynomial.X 1) := by
  rw [isRealRootedHomogeneous_def]
  constructor
  · rintro ⟨hF_hom, hF_ne, hsplit⟩
    set p : ℝ[X] := dehomogX F
    have hp_ne : p ≠ 0 := fun h0 ↦ hF_ne ((dehomogX_eq_zero_iff_of_isHomogeneous hF_hom).mp h0)
    have hq_le : p.natDegree ≤ n := natDegree_dehomogX_le_of_isHomogeneous hF_hom
    obtain ⟨w, hp_eq⟩ := splits_eq_prod_fin hsplit
    let u : Fin n → ℝ := fun r ↦ if r.val < p.natDegree then 1 else 0
    let v : Fin n → ℝ := fun r ↦ if h : r.val < p.natDegree then w ⟨r.val, h⟩ else -1
    have hc : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp_ne
    have huv : ∀ r : Fin n, u r ≠ 0 ∨ v r ≠ 0 := fun r ↦ by
      by_cases h : r.val < p.natDegree
      · exact Or.inl (by simp [u, h])
      · exact Or.inr (by simp [v, h])
    refine ⟨p.leadingCoeff, u, v, hc, huv, ?_⟩
    refine eq_of_isHomogeneous_of_dehomogX_eq hF_hom
      (prod_linear_bivariate_isHomogeneous p.leadingCoeff u v) ?_
    change p = dehomogX _
    rw [dehomogX_mul, dehomogX_C, dehomogX_prod]
    conv_lhs => rw [hp_eq]
    congr 1
    classical
    have hpart : (Finset.univ : Finset (Fin n)) =
        Finset.univ.filter (fun r : Fin n ↦ r.val < p.natDegree) ∪
          Finset.univ.filter (fun r : Fin n ↦ ¬ r.val < p.natDegree) := by
      ext r
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, true_iff]
      exact em (r.val < p.natDegree)
    have hdisj : Disjoint (Finset.univ.filter (fun r : Fin n ↦ r.val < p.natDegree))
        (Finset.univ.filter (fun r : Fin n ↦ ¬ r.val < p.natDegree)) :=
      Finset.disjoint_left.mpr fun _ h1 h2 ↦ (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    rw [hpart, Finset.prod_union hdisj]
    have htail : ∏ r ∈ Finset.univ.filter (fun r : Fin n ↦ ¬ r.val < p.natDegree),
        dehomogX (MvPolynomial.C (u r) * MvPolynomial.X 0 -
          MvPolynomial.C (v r) * MvPolynomial.X 1) = 1 :=
      Finset.prod_eq_one fun r hr ↦ by
        have hnot : ¬ r.val < p.natDegree := (Finset.mem_filter.mp hr).2
        simp [u, v, hnot]
    rw [htail, mul_one]
    let emb : Fin p.natDegree → Fin n := fun i ↦ ⟨i.val, lt_of_lt_of_le i.isLt hq_le⟩
    refine Finset.prod_nbij emb
      (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩)
      (fun i _ j _ hij ↦ Fin.ext (by simpa [emb] using congrArg Fin.val hij))
      (fun r hr ↦ ⟨⟨r.val, (Finset.mem_filter.mp hr).2⟩, Finset.mem_univ _, rfl⟩)
      (fun i _ ↦ ?_)
    have hi : i.val < p.natDegree := i.isLt
    simp only [emb, u, v, hi, ↓reduceIte, ↓reduceDIte, map_one, one_mul, dehomogX_sub,
      dehomogX_mul, dehomogX_C, dehomogX_X_zero, dehomogX_X_one, mul_one]
  · rintro ⟨c, u, v, hc, huv, rfl⟩
    refine ⟨prod_linear_bivariate_isHomogeneous c u v, ?_, ?_⟩
    · refine mul_ne_zero ?_ (Finset.prod_ne_zero_iff.mpr fun r _ ↦ linear_bivariate_ne_zero (huv r))
      exact fun hC ↦ hc (Polynomial.C_eq_zero.mp (by simpa using congrArg dehomogX hC))
    · rw [dehomogX_mul, dehomogX_C, dehomogX_prod]
      refine Polynomial.Splits.C_mul (Polynomial.Splits.prod fun r _ ↦ ?_) c
      rw [dehomogX_sub, dehomogX_mul, dehomogX_mul, dehomogX_C, dehomogX_C,
        dehomogX_X_zero, dehomogX_X_one, mul_one]
      exact Polynomial.Splits.of_natDegree_le_one (natDegree_C_mul_X_sub_C_le_one (u r) (v r))

/-- Coordinate symmetry of `IsRealRootedHomogeneous`: splitting of `F(x, 1)` over `ℝ` is equivalent
to splitting of `F(1, y)` over `ℝ` for homogeneous nonzero bivariate polynomials. -/
theorem isRealRootedHomogeneous_iff_dehomogY_splits {n : ℕ} {F : MvPolynomial (Fin 2) ℝ} :
    IsRealRootedHomogeneous n F ↔ F.IsHomogeneous n ∧ F ≠ 0 ∧ (dehomogY F).Splits := by
  constructor
  · intro hF
    obtain ⟨c, u, v, _, _, hF_eq⟩ := isRealRootedHomogeneous_iff_exists_linear_factors.mp hF
    rw [isRealRootedHomogeneous_def] at hF
    exact ⟨hF.1, hF.2.1, hF_eq ▸ splits_dehomogY_prod_linear c u v⟩
  · rintro ⟨hF_hom, hF_ne, hsplitY⟩
    set σ := Equiv.swap (0 : Fin 2) 1
    set G : MvPolynomial (Fin 2) ℝ := MvPolynomial.rename σ F
    have hG : IsRealRootedHomogeneous n G := by
      rw [isRealRootedHomogeneous_def]
      exact ⟨hF_hom.rename_isHomogeneous,
        (MvPolynomial.renameEquiv ℝ σ).map_ne_zero_iff.mpr hF_ne,
        by rwa [dehomogX_rename_swap]⟩
    obtain ⟨c, u, v, _, _, hG_eq⟩ := isRealRootedHomogeneous_iff_exists_linear_factors.mp hG
    have hF_swap : MvPolynomial.rename σ G = F := by
      dsimp [G]; rw [MvPolynomial.rename_rename]
      have hid : (σ ∘ σ : Fin 2 → Fin 2) = id := by ext i; fin_cases i <;> rfl
      rw [hid, MvPolynomial.rename_id_apply]
    rw [isRealRootedHomogeneous_def]
    refine ⟨hF_hom, hF_ne, ?_⟩
    rw [← hF_swap, dehomogX_rename_swap, hG_eq]
    exact splits_dehomogY_prod_linear c u v

/-- Additive decomposition of `Polynomial.rootMultiplicity` across a finite product of nonzero
real polynomials. -/
theorem rootMultiplicity_prod_finset {ι : Type*} (s : Finset ι) (f : ι → ℝ[X])
    (hf : ∀ i ∈ s, f i ≠ 0) (γ : ℝ) :
    (∏ i ∈ s, f i).rootMultiplicity γ = ∑ i ∈ s, (f i).rootMultiplicity γ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa : f a ≠ 0 := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, f i ≠ 0 := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      Polynomial.rootMultiplicity_mul (mul_ne_zero hfa (Finset.prod_ne_zero_iff.mpr hfs)), ih hfs]

private lemma rootMultiplicity_linear_dehomogX_eq_dehomogY_inv {u v γ : ℝ}
    (huv : u ≠ 0 ∨ v ≠ 0) (hγ : γ ≠ 0) :
    (Polynomial.C u * Polynomial.X - Polynomial.C v).rootMultiplicity γ =
      (Polynomial.C u - Polynomial.C v * Polynomial.X).rootMultiplicity γ⁻¹ := by
  rcases eq_or_ne u 0 with rfl | hu
  · have hv : v ≠ 0 := huv.resolve_left (by simp)
    have hrwX : Polynomial.C (0 : ℝ) * Polynomial.X - Polynomial.C v = Polynomial.C (-v) := by simp
    have hrwY : Polynomial.C (0 : ℝ) - Polynomial.C v * Polynomial.X =
        Polynomial.C (-v) * Polynomial.X := by simp
    have hnr : ¬ (Polynomial.C (-v) * Polynomial.X).IsRoot γ⁻¹ := by
      rw [Polynomial.IsRoot.def, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      exact mul_ne_zero (neg_ne_zero.mpr hv) (inv_ne_zero hγ)
    rw [hrwX, hrwY, Polynomial.rootMultiplicity_C, Polynomial.rootMultiplicity_eq_zero hnr]
  · rcases eq_or_ne v 0 with rfl | hv
    · have hrwX : Polynomial.C u * Polynomial.X - Polynomial.C (0 : ℝ) =
          Polynomial.C u * Polynomial.X := by simp
      have hrwY : Polynomial.C u - Polynomial.C (0 : ℝ) * Polynomial.X = Polynomial.C u := by simp
      have hnr : ¬ (Polynomial.C u * Polynomial.X).IsRoot γ := by
        rw [Polynomial.IsRoot.def, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        exact mul_ne_zero hu hγ
      rw [hrwX, hrwY, Polynomial.rootMultiplicity_eq_zero hnr, Polynomial.rootMultiplicity_C]
    · classical
      have hfacX : Polynomial.C u * Polynomial.X - Polynomial.C v =
          Polynomial.C u * (Polynomial.X - Polynomial.C (v / u)) := by
        rw [mul_sub, ← Polynomial.C_mul, mul_div_cancel₀ v hu]
      have hfacY : Polynomial.C u - Polynomial.C v * Polynomial.X =
          Polynomial.C (-v) * (Polynomial.X - Polynomial.C (u / v)) := by
        have hvu : Polynomial.C v * Polynomial.C (u / v) = Polynomial.C u := by
          rw [← Polynomial.C_mul, mul_div_cancel₀ u hv]
        rw [Polynomial.C_neg, neg_mul, mul_sub, hvu]; ring
      rw [hfacX, hfacY, Polynomial.rootMultiplicity_C_mul hu,
        Polynomial.rootMultiplicity_C_mul (neg_ne_zero.mpr hv),
        Polynomial.rootMultiplicity_X_sub_C, Polynomial.rootMultiplicity_X_sub_C]
      have heq : (γ = v / u) ↔ (γ⁻¹ = u / v) := by
        rw [eq_div_iff hu, eq_div_iff hv]
        refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
        · rw [← h]; field_simp [hγ]
        · rw [← h]; field_simp [hγ]
      simp only [heq]

/-- For a real-rooted homogeneous bivariate polynomial `F` and any nonzero `γ : ℝ`, the
multiplicity of `γ` in `F(x, 1)` equals the multiplicity of `γ⁻¹` in `F(1, y)`. -/
theorem rootMultiplicity_dehomogX_eq_dehomogY_inv {n : ℕ} {F : MvPolynomial (Fin 2) ℝ}
    (hF : IsRealRootedHomogeneous n F) {γ : ℝ} (hγ : γ ≠ 0) :
    (dehomogX F).rootMultiplicity γ = (dehomogY F).rootMultiplicity γ⁻¹ := by
  obtain ⟨c, u, v, hc, huv, rfl⟩ := isRealRootedHomogeneous_iff_exists_linear_factors.mp hF
  rw [dehomogX_mul, dehomogX_C, dehomogX_prod, dehomogY_mul, dehomogY_C, dehomogY_prod,
    Polynomial.rootMultiplicity_C_mul hc, Polynomial.rootMultiplicity_C_mul hc]
  have hfX : ∀ r ∈ (Finset.univ : Finset (Fin n)),
      dehomogX (MvPolynomial.C (u r) * MvPolynomial.X 0 -
        MvPolynomial.C (v r) * MvPolynomial.X 1) ≠ 0 := fun r _ ↦ by
    simpa using linear_factor_dehomogX_ne_zero (huv r)
  have hfY : ∀ r ∈ (Finset.univ : Finset (Fin n)),
      dehomogY (MvPolynomial.C (u r) * MvPolynomial.X 0 -
        MvPolynomial.C (v r) * MvPolynomial.X 1) ≠ 0 := fun r _ ↦ by
    simpa using linear_factor_dehomogY_ne_zero (huv r)
  rw [rootMultiplicity_prod_finset Finset.univ _ hfX,
    rootMultiplicity_prod_finset Finset.univ _ hfY]
  exact Finset.sum_congr rfl fun r _ ↦ by
    simpa using rootMultiplicity_linear_dehomogX_eq_dehomogY_inv (huv r) hγ

end HomogeneousBivariate

/-! ### 3. Partial-derivative closure, directional derivatives, and multiplicity propagation -/

section PartialDerivativesAndMultiplicity

/-- Nonzero partial differentiation with respect to `X 0` preserves real-rooted homogeneity while
lowering the degree by `1`. -/
theorem IsRealRootedHomogeneous.pderiv_zero {n : ℕ} {F : MvPolynomial (Fin 2) ℝ}
    (hF : IsRealRootedHomogeneous n F) (hd : MvPolynomial.pderiv 0 F ≠ 0) :
    IsRealRootedHomogeneous (n - 1) (MvPolynomial.pderiv 0 F) := by
  rw [isRealRootedHomogeneous_def] at hF ⊢
  exact ⟨MvPolynomial.IsHomogeneous.pderiv hF.1, hd,
    dehomogX_pderiv_zero F ▸ splits_derivative_of_splits hF.2.2⟩

/-- Nonzero partial differentiation with respect to `X 1` preserves real-rooted homogeneity while
lowering the degree by `1`. -/
theorem IsRealRootedHomogeneous.pderiv_one {n : ℕ} {F : MvPolynomial (Fin 2) ℝ}
    (hF : IsRealRootedHomogeneous n F) (hd : MvPolynomial.pderiv 1 F ≠ 0) :
    IsRealRootedHomogeneous (n - 1) (MvPolynomial.pderiv 1 F) := by
  rw [isRealRootedHomogeneous_iff_dehomogY_splits]
  have hF' := (isRealRootedHomogeneous_def n F).mp hF
  exact ⟨MvPolynomial.IsHomogeneous.pderiv hF'.1, hd, dehomogY_pderiv_one F ▸
    splits_derivative_of_splits ((isRealRootedHomogeneous_iff_dehomogY_splits.mp hF).2.2)⟩

private lemma iterate_pderiv_zero_isRealRootedHomogeneous {m : ℕ} {F : MvPolynomial (Fin 2) ℝ}
    (hF : IsRealRootedHomogeneous m F) (i : ℕ) (hG : (MvPolynomial.pderiv 0)^[i] F ≠ 0) :
    IsRealRootedHomogeneous (m - i) ((MvPolynomial.pderiv 0)^[i] F) := by
  induction i with
  | zero => simpa using hF
  | succ i ih =>
    rw [Function.iterate_succ_apply'] at hG ⊢
    have hstep := (ih fun h0 ↦ hG (by rw [h0, map_zero])).pderiv_zero hG
    rwa [Nat.sub_sub] at hstep

private lemma iterate_pderiv_one_isRealRootedHomogeneous {m : ℕ} {F : MvPolynomial (Fin 2) ℝ}
    (hF : IsRealRootedHomogeneous m F) (j : ℕ) (hG : (MvPolynomial.pderiv 1)^[j] F ≠ 0) :
    IsRealRootedHomogeneous (m - j) ((MvPolynomial.pderiv 1)^[j] F) := by
  induction j with
  | zero => simpa using hF
  | succ j ih =>
    rw [Function.iterate_succ_apply'] at hG ⊢
    have hstep := (ih fun h0 ↦ hG (by rw [h0, map_zero])).pderiv_one hG
    rwa [Nat.sub_sub] at hstep

private lemma iterate_apply_ne_zero_of_iterate_ne_zero
    (f : MvPolynomial (Fin 2) ℝ → MvPolynomial (Fin 2) ℝ) (hf0 : f 0 = 0) (i : ℕ)
    {P : MvPolynomial (Fin 2) ℝ} (h : f^[i] P ≠ 0) : P ≠ 0 := by
  have hzero : ∀ k : ℕ, f^[k] 0 = 0 := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, hf0]
  rintro rfl
  exact h (hzero i)

/-- Nonzero mixed partial derivatives `(∂/∂X₀)^i (∂/∂X₁)^j F` of a real-rooted homogeneous
bivariate polynomial of degree `n` remain real-rooted homogeneous of degree `n - i - j`. -/
theorem IsRealRootedHomogeneous.iterate_pderiv {n : ℕ} {F : MvPolynomial (Fin 2) ℝ}
    (hF : IsRealRootedHomogeneous n F) (i j : ℕ)
    (hG : (MvPolynomial.pderiv 0)^[i] ((MvPolynomial.pderiv 1)^[j] F) ≠ 0) :
    IsRealRootedHomogeneous (n - i - j)
      ((MvPolynomial.pderiv 0)^[i] ((MvPolynomial.pderiv 1)^[j] F)) := by
  have hj_ne : (MvPolynomial.pderiv 1)^[j] F ≠ 0 :=
    iterate_apply_ne_zero_of_iterate_ne_zero (MvPolynomial.pderiv 0) (map_zero _) i hG
  have hi_rr := iterate_pderiv_zero_isRealRootedHomogeneous
    (iterate_pderiv_one_isRealRootedHomogeneous hF j hj_ne) i hG
  rwa [Nat.sub_right_comm] at hi_rr

/-- Upward multiplicity propagation across `MvPolynomial.pderiv 0`: if `∂F / ∂X₀ ≠ 0` and `γ` is a
multiple root (`2 ≤ rootMultiplicity`) of `dehomogX (∂F / ∂X₀)`, then `γ` is a root of `dehomogX F`
of multiplicity one greater. -/
theorem IsRealRootedHomogeneous.rootMultiplicity_eq_succ_of_pderiv_zero
    {n : ℕ} {F : MvPolynomial (Fin 2) ℝ} (hF : IsRealRootedHomogeneous n F)
    (hd : MvPolynomial.pderiv 0 F ≠ 0) {γ : ℝ}
    (hμ : 2 ≤ (dehomogX (MvPolynomial.pderiv 0 F)).rootMultiplicity γ) :
    (dehomogX F).rootMultiplicity γ =
      (dehomogX (MvPolynomial.pderiv 0 F)).rootMultiplicity γ + 1 := by
  have hF' := (isRealRootedHomogeneous_def n F).mp hF
  have hdx_ne : (dehomogX F).derivative ≠ 0 := by
    rw [← dehomogX_pderiv_zero]
    exact fun h0 ↦ hd
      ((dehomogX_eq_zero_iff_of_isHomogeneous (MvPolynomial.IsHomogeneous.pderiv hF'.1)).mp h0)
  rw [dehomogX_pderiv_zero] at hμ ⊢
  exact rootMultiplicity_eq_succ_of_derivative hF'.2.2 hdx_ne hμ

/-- Upward multiplicity propagation across `MvPolynomial.pderiv 1` in the chart `X₁ = 1`: if
`∂F / ∂X₁ ≠ 0`, `γ ≠ 0`, and `γ` is a multiple root (`2 ≤ rootMultiplicity`) of
`dehomogX (∂F / ∂X₁)`, then `γ` is a root of `dehomogX F` of multiplicity one greater. -/
theorem IsRealRootedHomogeneous.rootMultiplicity_eq_succ_of_pderiv_one
    {n : ℕ} {F : MvPolynomial (Fin 2) ℝ} (hF : IsRealRootedHomogeneous n F)
    (hd : MvPolynomial.pderiv 1 F ≠ 0) {γ : ℝ} (hγ : γ ≠ 0)
    (hμ : 2 ≤ (dehomogX (MvPolynomial.pderiv 1 F)).rootMultiplicity γ) :
    (dehomogX F).rootMultiplicity γ =
      (dehomogX (MvPolynomial.pderiv 1 F)).rootMultiplicity γ + 1 := by
  have hF' := (isRealRootedHomogeneous_def n F).mp hF
  have hG : IsRealRootedHomogeneous (n - 1) (MvPolynomial.pderiv 1 F) := hF.pderiv_one hd
  have hY_splits : (dehomogY F).Splits :=
    (isRealRootedHomogeneous_iff_dehomogY_splits.mp hF).2.2
  have hdY_ne : (dehomogY F).derivative ≠ 0 := by
    rw [← dehomogY_pderiv_one]
    exact fun h0 ↦ hd
      ((dehomogY_eq_zero_iff_of_isHomogeneous (MvPolynomial.IsHomogeneous.pderiv hF'.1)).mp h0)
  have hμY : 2 ≤ (dehomogY F).derivative.rootMultiplicity γ⁻¹ := by
    rwa [← dehomogY_pderiv_one, ← rootMultiplicity_dehomogX_eq_dehomogY_inv hG hγ]
  rw [rootMultiplicity_dehomogX_eq_dehomogY_inv hF hγ,
    rootMultiplicity_dehomogX_eq_dehomogY_inv hG hγ, dehomogY_pderiv_one]
  exact rootMultiplicity_eq_succ_of_derivative hY_splits hdY_ne hμY

private lemma rootMultiplicity_add_of_iterate_pderiv_zero {m : ℕ} {F : MvPolynomial (Fin 2) ℝ}
    (hF : IsRealRootedHomogeneous m F) (i : ℕ) (him : i ≤ m)
    (hG : (MvPolynomial.pderiv 0)^[i] F ≠ 0) {γ : ℝ}
    (hμ : 2 ≤ (dehomogX ((MvPolynomial.pderiv 0)^[i] F)).rootMultiplicity γ) :
    (dehomogX F).rootMultiplicity γ =
      (dehomogX ((MvPolynomial.pderiv 0)^[i] F)).rootMultiplicity γ + i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply'] at hG hμ ⊢
    have hprev_ne : (MvPolynomial.pderiv 0)^[i] F ≠ 0 := fun h0 ↦ hG (by rw [h0, map_zero])
    have hstep := (iterate_pderiv_zero_isRealRootedHomogeneous hF i
      hprev_ne).rootMultiplicity_eq_succ_of_pderiv_zero hG hμ
    have hih := ih (Nat.le_of_succ_le him) hprev_ne (by omega)
    omega

private lemma rootMultiplicity_add_of_iterate_pderiv_one {m : ℕ} {F : MvPolynomial (Fin 2) ℝ}
    (hF : IsRealRootedHomogeneous m F) (j : ℕ) (hjm : j ≤ m)
    (hG : (MvPolynomial.pderiv 1)^[j] F ≠ 0) {γ : ℝ} (hγ : j = 0 ∨ γ ≠ 0)
    (hμ : 2 ≤ (dehomogX ((MvPolynomial.pderiv 1)^[j] F)).rootMultiplicity γ) :
    (dehomogX F).rootMultiplicity γ =
      (dehomogX ((MvPolynomial.pderiv 1)^[j] F)).rootMultiplicity γ + j := by
  rcases hγ with rfl | hγ_ne
  · simp
  · induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply'] at hG hμ ⊢
      have hprev_ne : (MvPolynomial.pderiv 1)^[j] F ≠ 0 := fun h0 ↦ hG (by rw [h0, map_zero])
      have hstep := (iterate_pderiv_one_isRealRootedHomogeneous hF j
        hprev_ne).rootMultiplicity_eq_succ_of_pderiv_one hG hγ_ne hμ
      have hih := ih (Nat.le_of_succ_le hjm) hprev_ne (by omega)
      omega

/-- Iterated upward multiplicity propagation across mixed partial derivatives: if `i + j ≤ n`,
`G := (∂/∂X₀)^i ((∂/∂X₁)^j F) ≠ 0`, `j = 0 ∨ γ ≠ 0`, and `2 ≤ (dehomogX G).rootMultiplicity γ`,
then `(dehomogX F).rootMultiplicity γ = (dehomogX G).rootMultiplicity γ + i + j`. -/
theorem IsRealRootedHomogeneous.rootMultiplicity_add_of_iterate_pderiv
    {n i j : ℕ} {F : MvPolynomial (Fin 2) ℝ} (hF : IsRealRootedHomogeneous n F)
    (hij : i + j ≤ n)
    (hG : (MvPolynomial.pderiv 0)^[i] ((MvPolynomial.pderiv 1)^[j] F) ≠ 0) {γ : ℝ}
    (hγ : j = 0 ∨ γ ≠ 0)
    (hμ : 2 ≤ (dehomogX ((MvPolynomial.pderiv 0)^[i]
      ((MvPolynomial.pderiv 1)^[j] F))).rootMultiplicity γ) :
    (dehomogX F).rootMultiplicity γ =
      (dehomogX ((MvPolynomial.pderiv 0)^[i]
        ((MvPolynomial.pderiv 1)^[j] F))).rootMultiplicity γ + i + j := by
  have hj_ne : (MvPolynomial.pderiv 1)^[j] F ≠ 0 :=
    iterate_apply_ne_zero_of_iterate_ne_zero (MvPolynomial.pderiv 0) (map_zero _) i hG
  have hi_eq := rootMultiplicity_add_of_iterate_pderiv_zero
    (iterate_pderiv_one_isRealRootedHomogeneous hF j hj_ne) i (by omega) hG hμ
  have hj_eq := rootMultiplicity_add_of_iterate_pderiv_one hF j (by omega) hj_ne hγ (by omega)
  omega

/-- The bivariate directional derivative `α (∂F / ∂X₀) - ∂F / ∂X₁`, shifting normalized symmetric
coefficients `E_r ↦ E_{r + 1} + α E_r`. -/
noncomputable def dirDeriv (α : ℝ) (F : MvPolynomial (Fin 2) ℝ) : MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.C α * MvPolynomial.pderiv 0 F - MvPolynomial.pderiv 1 F

theorem dirDeriv_def (α : ℝ) (F : MvPolynomial (Fin 2) ℝ) :
    dirDeriv α F = MvPolynomial.C α * MvPolynomial.pderiv 0 F - MvPolynomial.pderiv 1 F := by
  unfold dirDeriv; rfl

@[simp]
theorem dirDeriv_zero (α : ℝ) : dirDeriv α 0 = 0 := by simp [dirDeriv_def]

/-- Additivity of `dirDeriv α`. -/
theorem dirDeriv_add (α : ℝ) (F G : MvPolynomial (Fin 2) ℝ) :
    dirDeriv α (F + G) = dirDeriv α F + dirDeriv α G := by
  simp only [dirDeriv_def, map_add]; ring

private noncomputable def shearPoly (α : ℝ) (F : MvPolynomial (Fin 2) ℝ) :
    MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.aeval
    ![MvPolynomial.X 0 + MvPolynomial.C α * MvPolynomial.X 1, -MvPolynomial.X 1] F

private lemma shearPoly_involutive (α : ℝ) (F : MvPolynomial (Fin 2) ℝ) :
    shearPoly α (shearPoly α F) = F := by
  induction F using MvPolynomial.induction_on with
  | C c => simp [shearPoly]
  | add p q hp hq => simp only [shearPoly, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p i ih =>
    fin_cases i
    · change shearPoly α (shearPoly α (p * MvPolynomial.X 0)) = p * MvPolynomial.X 0
      have h0 : shearPoly α (MvPolynomial.X 0) =
          MvPolynomial.X 0 + MvPolynomial.C α * MvPolynomial.X 1 := by simp [shearPoly]
      have h1 : shearPoly α (MvPolynomial.X 1) = -MvPolynomial.X 1 := by simp [shearPoly]
      have hm : ∀ a b, shearPoly α (a * b) = shearPoly α a * shearPoly α b :=
        fun a b ↦ by simp [shearPoly]
      have ha : ∀ a b, shearPoly α (a + b) = shearPoly α a + shearPoly α b :=
        fun a b ↦ by simp [shearPoly]
      have hc : shearPoly α (MvPolynomial.C α) = MvPolynomial.C α := by simp [shearPoly]
      rw [hm, h0, hm, ih, ha, h0, hm, hc, h1]
      ring
    · change shearPoly α (shearPoly α (p * MvPolynomial.X 1)) = p * MvPolynomial.X 1
      have h1 : shearPoly α (MvPolynomial.X 1) = -MvPolynomial.X 1 := by simp [shearPoly]
      have hm : ∀ a b, shearPoly α (a * b) = shearPoly α a * shearPoly α b :=
        fun a b ↦ by simp [shearPoly]
      have hn : ∀ a, shearPoly α (-a) = -shearPoly α a := fun a ↦ by simp [shearPoly]
      rw [hm, h1, hm, ih, hn, h1, neg_neg]

private lemma pderiv_one_shearPoly (α : ℝ) (F : MvPolynomial (Fin 2) ℝ) :
    MvPolynomial.pderiv 1 (shearPoly α F) = shearPoly α (dirDeriv α F) := by
  have h0 : shearPoly α (MvPolynomial.X 0) =
      MvPolynomial.X 0 + MvPolynomial.C α * MvPolynomial.X 1 := by simp [shearPoly]
  have h1 : shearPoly α (MvPolynomial.X 1) = -MvPolynomial.X 1 := by simp [shearPoly]
  have hone : shearPoly α 1 = 1 := by simp [shearPoly]
  have hzero : shearPoly α 0 = 0 := by simp [shearPoly]
  have hm : ∀ a b, shearPoly α (a * b) = shearPoly α a * shearPoly α b :=
    fun a b ↦ by simp [shearPoly]
  have ha : ∀ a b, shearPoly α (a + b) = shearPoly α a + shearPoly α b :=
    fun a b ↦ by simp [shearPoly]
  have hs : ∀ a b, shearPoly α (a - b) = shearPoly α a - shearPoly α b :=
    fun a b ↦ by simp [shearPoly]
  have hc : ∀ r, shearPoly α (MvPolynomial.C r) = MvPolynomial.C r :=
    fun r ↦ by simp [shearPoly]
  induction F using MvPolynomial.induction_on with
  | C c => simp [shearPoly, dirDeriv_def]
  | add p q hp hq => rw [ha, map_add, hp, hq, dirDeriv_add, ha]
  | mul_X p i ih =>
    fin_cases i
    · change MvPolynomial.pderiv 1 (shearPoly α (p * MvPolynomial.X 0)) =
        shearPoly α (dirDeriv α (p * MvPolynomial.X 0))
      rw [hm, h0, MvPolynomial.pderiv_mul, ih, map_add, MvPolynomial.pderiv_mul,
        MvPolynomial.pderiv_C, MvPolynomial.pderiv_X_self,
        MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1),
        dirDeriv_def α (p * MvPolynomial.X 0), MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul,
        MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1),
        hs, hm, hc, ha, hm, hm, h0, hone, ha, hm, hm, h0, hzero, dirDeriv_def α p, hs, hm, hc]
      ring
    · change MvPolynomial.pderiv 1 (shearPoly α (p * MvPolynomial.X 1)) =
        shearPoly α (dirDeriv α (p * MvPolynomial.X 1))
      rw [hm, h1, MvPolynomial.pderiv_mul, ih, map_neg, MvPolynomial.pderiv_X_self,
        dirDeriv_def α (p * MvPolynomial.X 1), MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul,
        MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0),
        hs, hm, hc, ha, hm, hm, h1, hzero, ha, hm, hm, h1, hone, dirDeriv_def α p, hs, hm, hc]
      ring

private lemma isRealRootedHomogeneous_shearPoly {n : ℕ} {F : MvPolynomial (Fin 2) ℝ}
    (α : ℝ) (hF : IsRealRootedHomogeneous n F) :
    IsRealRootedHomogeneous n (shearPoly α F) := by
  obtain ⟨c, u, v, hc, huv, rfl⟩ := isRealRootedHomogeneous_iff_exists_linear_factors.mp hF
  rw [isRealRootedHomogeneous_iff_exists_linear_factors]
  refine ⟨c, u, fun r ↦ -(α * u r + v r), hc, fun r ↦ ?_, ?_⟩
  · by_cases hu : u r = 0
    · right
      have hv : v r ≠ 0 := (huv r).resolve_left (not_not.mpr hu)
      dsimp only
      rw [hu, mul_zero, zero_add, neg_ne_zero]
      exact hv
    · exact Or.inl hu
  · simp only [shearPoly, map_mul, MvPolynomial.aeval_C, map_prod, map_sub, MvPolynomial.aeval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, map_neg, map_add, MvPolynomial.algebraMap_eq]
    congr 1
    refine Finset.prod_congr rfl fun r _ ↦ by ring

/-- Nonzero directional differentiation `dirDeriv α F` preserves real-rooted homogeneity while
lowering the degree by `1`. -/
theorem IsRealRootedHomogeneous.dirDeriv_of_ne_zero {n : ℕ} {F : MvPolynomial (Fin 2) ℝ}
    (hF : IsRealRootedHomogeneous n F) (α : ℝ) (hd : dirDeriv α F ≠ 0) :
    IsRealRootedHomogeneous (n - 1) (dirDeriv α F) := by
  have hsh_ne : MvPolynomial.pderiv 1 (shearPoly α F) ≠ 0 := by
    rw [pderiv_one_shearPoly]
    intro h0
    have := congrArg (shearPoly α) h0
    rw [shearPoly_involutive, show shearPoly α 0 = 0 by simp [shearPoly]] at this
    exact hd this
  have h1 := (isRealRootedHomogeneous_shearPoly α hF).pderiv_one hsh_ne
  rw [pderiv_one_shearPoly] at h1
  have h2 := isRealRootedHomogeneous_shearPoly α h1
  rwa [shearPoly_involutive] at h2

/-- Iterated directional differentiation `(dirDeriv α)^[s] F` preserves real-rooted homogeneity
whenever nonzero. -/
theorem IsRealRootedHomogeneous.iterate_dirDeriv_of_ne_zero {n : ℕ} {F : MvPolynomial (Fin 2) ℝ}
    (hF : IsRealRootedHomogeneous n F) (α : ℝ) (s : ℕ) (hd : (dirDeriv α)^[s] F ≠ 0) :
    IsRealRootedHomogeneous (n - s) ((dirDeriv α)^[s] F) := by
  induction s with
  | zero => simpa using hF
  | succ s ih =>
    rw [Function.iterate_succ_apply'] at hd ⊢
    have hprev : (dirDeriv α)^[s] F ≠ 0 := fun h0 ↦ hd (by rw [h0, dirDeriv_zero])
    have hstep := (ih hprev).dirDeriv_of_ne_zero α hd
    rwa [Nat.sub_sub] at hstep

/-- General impossible-gap lemma for real-rooted homogeneous bivariate polynomials: if
`H = ∑ k ∈ range (m + 1), C (a k) * X₀^{m - k} * X₁^k` is real-rooted homogeneous of degree `m`,
there exists `j₀ < q` with `a j₀ ≠ 0`, and `a q = 0` and `a (q + 1) = 0`, then `a r = 0` for all
`q ≤ r ≤ m`. -/
theorem coeff_eq_zero_of_adj_eq_zero_of_isRealRootedHomogeneous {m q : ℕ} {a : ℕ → ℝ}
    {H : MvPolynomial (Fin 2) ℝ}
    (hH_eq : H = ∑ k ∈ Finset.range (m + 1),
      MvPolynomial.C (a k) * MvPolynomial.X 0 ^ (m - k) * MvPolynomial.X 1 ^ k)
    (hH_rr : IsRealRootedHomogeneous m H)
    (hprev : ∃ j₀ < q, a j₀ ≠ 0) (hq0 : a q = 0) (hq1 : a (q + 1) = 0) :
    ∀ r, q ≤ r → r ≤ m → a r = 0 := by
  intro r hqr hrm
  by_cases hqm : m < q + 1
  · rwa [show r = q by omega]
  · have hcoeffH : ∀ k ≤ m, (dehomogX H).coeff (m - k) = a k := fun k hkm ↦ by
      rw [hH_eq, dehomogX_sum, Polynomial.finsetSum_coeff, Finset.sum_eq_single k]
      · simp
      · intro l hl hlk
        have hlm : l ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
        have hne : m - k ≠ m - l := by omega
        simp [hne]
      · intro hnot
        exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hkm)) hnot
    have hdx_iter : ∀ t : ℕ,
        dehomogX ((MvPolynomial.pderiv 0)^[t] H) = Polynomial.derivative^[t] (dehomogX H) := by
      intro t
      induction t with
      | zero => rfl
      | succ t ih => rw [Function.iterate_succ_apply', dehomogX_pderiv_zero, ih,
          Function.iterate_succ_apply']
    set t : ℕ := m - (q + 1)
    set S : ℝ[X] := dehomogX ((MvPolynomial.pderiv 0)^[t] H)
    rcases hprev with ⟨j₀, hj₀q, haj₀⟩
    have hS_ne : S ≠ 0 := by
      intro h0
      have hc := congrArg (fun P ↦ P.coeff (q + 1 - j₀)) h0
      rw [Polynomial.coeff_zero] at hc
      dsimp only [S] at hc
      rw [hdx_iter, Polynomial.coeff_iterate_derivative,
        show q + 1 - j₀ + t = m - j₀ by omega, hcoeffH j₀ (by omega)] at hc
      have hdesc_ne : ((m - j₀).descFactorial t : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (Nat.descFactorial_pos.mpr (by omega)))
      exact haj₀ ((mul_eq_zero.mp (by simpa [Algebra.smul_def] using hc)).resolve_left hdesc_ne)
    have hS_c0 : S.coeff 0 = 0 := by
      dsimp only [S]
      rw [hdx_iter, Polynomial.coeff_iterate_derivative, zero_add,
        show t = m - (q + 1) from rfl, hcoeffH (q + 1) (by omega), hq1, smul_zero]
    have hS_c1 : S.coeff 1 = 0 := by
      dsimp only [S]
      rw [hdx_iter, Polynomial.coeff_iterate_derivative,
        show 1 + t = m - q by omega, hcoeffH q (by omega), hq0, smul_zero]
    have hX2_dvd : (Polynomial.X - Polynomial.C (0 : ℝ)) ^ 2 ∣ S := by
      rw [map_zero, sub_zero, Polynomial.X_pow_dvd_iff]
      intro l hl
      rcases l with _ | _ | l
      · exact hS_c0
      · exact hS_c1
      · omega
    have hrm_S : 2 ≤ S.rootMultiplicity 0 :=
      (Polynomial.le_rootMultiplicity_iff hS_ne).mpr hX2_dvd
    have hG_ne : (MvPolynomial.pderiv 0)^[t] ((MvPolynomial.pderiv 1)^[0] H) ≠ 0 := by
      intro h0
      apply hS_ne
      simpa [S] using congrArg dehomogX h0
    have hrm_H := hH_rr.rootMultiplicity_add_of_iterate_pderiv (i := t) (j := 0) (by omega)
      hG_ne (Or.inl rfl) (by simpa [S] using hrm_S)
    have hrm_H' : S.rootMultiplicity 0 + t ≤ (dehomogX H).rootMultiplicity 0 := by
      have heq : (dehomogX H).rootMultiplicity 0 = S.rootMultiplicity 0 + t := by
        simpa [S] using hrm_H
      omega
    have hdvd : Polynomial.X ^ (m - q + 1) ∣ dehomogX H := by
      have h1 := Polynomial.pow_rootMultiplicity_dvd (dehomogX H) 0
      rw [map_zero, sub_zero] at h1
      exact (pow_dvd_pow Polynomial.X (by omega)).trans h1
    have hcoeff0 : (dehomogX H).coeff (m - r) = 0 :=
      (Polynomial.X_pow_dvd_iff.mp hdvd) (m - r) (by omega)
    rwa [hcoeffH r hrm] at hcoeff0

/-- Counterexample refuting a literal downward reading of multiplicity propagation: for
`F = (X₀ - X₁)^2 (X₀ + X₁)`, `F` is real-rooted homogeneous of degree `3` and `γ = 1` is a double
root of `dehomogX F`, whereas `dehomogX (∂F / ∂X₀)` has `γ = 1` with multiplicity `1`. -/
theorem realRootedHomogeneous_pderiv_zero_multiplicity_drop_counterexample :
    let F : MvPolynomial (Fin 2) ℝ :=
      (MvPolynomial.X 0 - MvPolynomial.X 1) ^ 2 * (MvPolynomial.X 0 + MvPolynomial.X 1)
    IsRealRootedHomogeneous 3 F ∧ MvPolynomial.pderiv 0 F ≠ 0 ∧
      (dehomogX F).rootMultiplicity 1 = 2 ∧
      (dehomogX (MvPolynomial.pderiv 0 F)).rootMultiplicity 1 = 1 := by
  intro F
  have hF_hom : F.IsHomogeneous 3 := by
    have h1 := (MvPolynomial.isHomogeneous_X ℝ (0 : Fin 2)).sub (MvPolynomial.isHomogeneous_X ℝ 1)
    have h2 := (MvPolynomial.isHomogeneous_X ℝ (0 : Fin 2)).add (MvPolynomial.isHomogeneous_X ℝ 1)
    simpa using (h1.pow 2).mul h2
  have hdx : dehomogX F =
      (Polynomial.X + Polynomial.C 1) * (Polynomial.X - Polynomial.C 1) ^ 2 := by
    simp only [F, dehomogX_mul, dehomogX_pow, dehomogX_sub, dehomogX_add, dehomogX_X_zero,
      dehomogX_X_one, map_one]; ring
  have hplus_ne : (Polynomial.X + Polynomial.C (1 : ℝ)) ≠ 0 := Polynomial.X_add_C_ne_zero 1
  have hdx_ne : dehomogX F ≠ 0 :=
    hdx ▸ mul_ne_zero hplus_ne (pow_ne_zero 2 (Polynomial.X_sub_C_ne_zero 1))
  have hF_splits : (dehomogX F).Splits :=
    hdx ▸ (Polynomial.Splits.X_add_C 1).mul ((Polynomial.Splits.X_sub_C 1).pow 2)
  have hrmF : (dehomogX F).rootMultiplicity 1 = 2 := by
    rw [hdx, Polynomial.rootMultiplicity_mul_X_sub_C_pow hplus_ne]
    have hnr : ¬ (Polynomial.X + Polynomial.C (1 : ℝ)).IsRoot 1 := by
      rw [Polynomial.IsRoot.def]; norm_num
    rw [Polynomial.rootMultiplicity_eq_zero hnr, zero_add]
  have hroot1 : (dehomogX F).IsRoot 1 := (Polynomial.rootMultiplicity_pos hdx_ne).mp (by omega)
  have hrm_pderiv : (dehomogX (MvPolynomial.pderiv 0 F)).rootMultiplicity 1 = 1 := by
    rw [dehomogX_pderiv_zero, Polynomial.derivative_rootMultiplicity_of_root hroot1, hrmF]
  have hpderiv_ne : MvPolynomial.pderiv 0 F ≠ 0 := fun h0 ↦ by
    rw [h0, dehomogX_zero, Polynomial.rootMultiplicity_zero] at hrm_pderiv; omega
  rw [isRealRootedHomogeneous_def]
  exact ⟨⟨hF_hom, fun h0 ↦ hdx_ne (by simp [h0]), hF_splits⟩, hpderiv_ne, hrmF, hrm_pderiv⟩

/-- Sharpness witness for `γ ≠ 0` in upward multiplicity propagation across `∂ / ∂X₁`:
for `F = X₀^2 (X₀^2 - X₁^2)`, `F` is real-rooted homogeneous of degree `4` and `dehomogX (∂F / ∂X₁)`
has `γ = 0` with multiplicity `2`, yet `dehomogX F` also has `γ = 0` with multiplicity `2`. -/
theorem realRootedHomogeneous_pderiv_one_zero_root_sharpness :
    let F : MvPolynomial (Fin 2) ℝ :=
      MvPolynomial.X 0 ^ 2 * (MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 2)
    IsRealRootedHomogeneous 4 F ∧ MvPolynomial.pderiv 1 F ≠ 0 ∧
      (dehomogX (MvPolynomial.pderiv 1 F)).rootMultiplicity 0 = 2 ∧
      (dehomogX F).rootMultiplicity 0 = 2 := by
  intro F
  have hF_hom : F.IsHomogeneous 4 := by
    have h1 := MvPolynomial.isHomogeneous_X_pow (R := ℝ) (0 : Fin 2) 2
    have h2 := h1.sub (MvPolynomial.isHomogeneous_X_pow (R := ℝ) 1 2)
    simpa using h1.mul h2
  have hdx : dehomogX F =
      ((Polynomial.X - Polynomial.C 1) * (Polynomial.X + Polynomial.C 1)) *
        (Polynomial.X - Polynomial.C 0) ^ 2 := by
    simp only [F, dehomogX_mul, dehomogX_pow, dehomogX_sub, dehomogX_X_zero, dehomogX_X_one,
      map_zero, map_one]; ring
  have hquad_ne : ((Polynomial.X - Polynomial.C (1 : ℝ)) *
      (Polynomial.X + Polynomial.C 1)) ≠ 0 :=
    mul_ne_zero (Polynomial.X_sub_C_ne_zero 1) (Polynomial.X_add_C_ne_zero 1)
  have hdx_ne : dehomogX F ≠ 0 :=
    hdx ▸ mul_ne_zero hquad_ne (pow_ne_zero 2 (Polynomial.X_sub_C_ne_zero 0))
  have hF_splits : (dehomogX F).Splits :=
    hdx ▸ ((Polynomial.Splits.X_sub_C 1).mul (Polynomial.Splits.X_add_C 1)).mul
      ((Polynomial.Splits.X_sub_C 0).pow 2)
  have hrmF : (dehomogX F).rootMultiplicity 0 = 2 := by
    rw [hdx, Polynomial.rootMultiplicity_mul_X_sub_C_pow hquad_ne]
    have hnr : ¬ ((Polynomial.X - Polynomial.C (1 : ℝ)) *
        (Polynomial.X + Polynomial.C 1)).IsRoot 0 := by rw [Polynomial.IsRoot.def]; norm_num
    rw [Polynomial.rootMultiplicity_eq_zero hnr, zero_add]
  have hpderiv1 : MvPolynomial.pderiv 1 F =
      MvPolynomial.C (-2 : ℝ) * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 := by
    simp only [F, MvPolynomial.pderiv_mul, map_sub, MvPolynomial.pderiv_pow,
      MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1),
      map_neg, map_ofNat]; ring
  have hrm_pderiv1 : (dehomogX (MvPolynomial.pderiv 1 F)).rootMultiplicity 0 = 2 := by
    have hdx1 : dehomogX (MvPolynomial.pderiv 1 F) =
        Polynomial.C (-2 : ℝ) * (Polynomial.X - Polynomial.C 0) ^ 2 := by rw [hpderiv1]; simp
    rw [hdx1, Polynomial.rootMultiplicity_C_mul (by norm_num),
      Polynomial.rootMultiplicity_X_sub_C_pow]
  have hpderiv1_ne : MvPolynomial.pderiv 1 F ≠ 0 := fun h0 ↦ by
    rw [h0, dehomogX_zero, Polynomial.rootMultiplicity_zero] at hrm_pderiv1; omega
  rw [isRealRootedHomogeneous_def]
  exact ⟨⟨hF_hom, fun h0 ↦ hdx_ne (by simp [h0]), hF_splits⟩, hpderiv1_ne, hrm_pderiv1, hrmF⟩

end PartialDerivativesAndMultiplicity

end Papers.arxiv_2410_13913

end
