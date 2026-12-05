module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto S. Costas-Santos, "On Polar Jacobi
   Polynomials", arXiv:2409.04502 (v1), https://arxiv.org/abs/2409.04502, DOI:
   https://doi.org/10.3390/math12172767. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2409.04502/README.md.
-/

public import PaperLib.Analysis.Polynomial.GraceSzego
public import Mathlib.Analysis.Complex.Polynomial.GaussLucas
public import Papers.arxiv_2409_04502.Defs

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Topology.Algebra.Polynomial

/-!
# Zero Location for Polar Jacobi Polynomials

Formalizes Section 3 of Roberto S. Costas-Santos, *On Polar Jacobi Polynomials*
(`arXiv:2409.04502v1`), establishing the Gauss--Lucas and Szegő composition root-location
theorems, the closed-disk bound `‖z‖ ≤ 2 + ‖ξ‖` (and general `2 * R + ‖ξ‖`), the symmetry,
common-zero, multiplicity, and level-set characterizations of Theorem 3.4, the Remark double-root
and negative-parameter witnesses, and the `Δ_ξ` / `δ_ξ` disk and exterior-ellipse bounds of
Lemma 3, together with compiling counterexamples and sharp repairs for the source statement
discrepancies in Section 3.

## Main declarations

* `Papers.«arxiv-2409.04502».gauss_lucas_rootSet`: Gauss--Lucas convex-hull containment
  (`thm:3`).
* `Papers.«arxiv-2409.04502».szego_composition_roots` and
  `Papers.«arxiv-2409.04502».thm_4_erratum_counterexample`: Szegő's composition theorem with the
  repaired `-lam * γ` sign and counterexample without negation (`thm:4`).
* `Papers.«arxiv-2409.04502».polarJacobiPoly_isRoot_norm_le_of_closedBall`,
  `Papers.«arxiv-2409.04502».polarJacobiPoly_isRoot_norm_le_two_add_norm`, and
  `Papers.«arxiv-2409.04502».thm_5_erratum_counterexample`: closed-disk root bounds and complex
  parameter counterexample (`thm:5`).
* `Papers.«arxiv-2409.04502».polarJacobiPoly_isRoot_neg_symm`,
  `Papers.«arxiv-2409.04502».isRoot_monicJacobiPoly_and_polarJacobiPoly_iff`,
  `Papers.«arxiv-2409.04502».isRoot_monicJacobiPoly_of_two_le_rootMultiplicity`,
  `Papers.«arxiv-2409.04502».thm_3_4_part2_erratum_counterexample`,
  `Papers.«arxiv-2409.04502».polarJacobiPoly_rootMultiplicity_le_two`,
  `Papers.«arxiv-2409.04502».polarJacobiPoly_multiple_root_mem_Ioo`,
  `Papers.«arxiv-2409.04502».thm_3_4_part3_erratum_counterexample`,
  `Papers.«arxiv-2409.04502».polarJacobiPoly_isRoot_iff_mem_levelSet`,
  `Papers.«arxiv-2409.04502».polarJacobiPoly_isRoot_iff_mem_levelSet_or_pole`, and
  `Papers.«arxiv-2409.04502».thm_3_4_part4_erratum_counterexample`: Theorem 3.4 items (1)--(4),
  counterexamples, and sharp repairs.
* `Papers.«arxiv-2409.04502».polarJacobiPoly_double_root_witness`,
  `Papers.«arxiv-2409.04502».polarJacobiPoly_neg_four_one_five`, and
  `Papers.«arxiv-2409.04502».remark_thm_3_4_erratum_counterexample`: Remark after Theorem 3.4.
* `Papers.«arxiv-2409.04502».poleMaxDistIcc`, `Papers.«arxiv-2409.04502».poleMinDistIcc`,
  `Papers.«arxiv-2409.04502».polarJacobiPoly_isRoot_norm_le_poleMaxDistIcc_add_one`,
  `Papers.«arxiv-2409.04502».lem_3_part1_erratum_counterexample`,
  `Papers.«arxiv-2409.04502».lem_3_part2_erratum_counterexample`,
  `Papers.«arxiv-2409.04502».polarJacobiPoly_isRoot_exterior_ellipse_symm`,
  `Papers.«arxiv-2409.04502».polarJacobiPoly_isRoot_exterior_ellipse_general`, and
  `Papers.«arxiv-2409.04502».polarJacobiPoly_isRoot_exterior_ellipse_of_two_mul_lt`: Lemma 3
  extremal distances `Δ_ξ`, `δ_ξ`, upper disk bound, exterior-ellipse bounds, and counterexamples.

## Source correspondence

* `mathematics-3160533.tex` (`arXiv:2409.04502v1`, Section 3):
  - `\label{thm:3}` (L698--702): `gauss_lucas_rootSet`.
  - `\label{thm:4}` (L710--726): `szego_composition_roots`, `thm_4_erratum_counterexample`.
  - `\label{thm:5}` (L732--760): `polarJacobiPoly_isRoot_norm_le_two_add_norm`,
    `polarJacobiPoly_isRoot_norm_le_of_closedBall`, `thm_5_erratum_counterexample`.
  - `\label{thm:3.4}`, `\label{eq:34}` (L1815--1849): `polarJacobiPoly_isRoot_neg_symm` through
    `thm_3_4_part4_erratum_counterexample`.
  - Remark after Theorem 3.4 (L1850--1866): `polarJacobiPoly_double_root_witness`,
    `polarJacobiPoly_neg_four_one_five`, `remark_thm_3_4_erratum_counterexample`.
  - `\label{lem:3}` (L1870--1919): `poleMaxDistIcc`, `poleMinDistIcc`,
    `polarJacobiPoly_isRoot_norm_le_poleMaxDistIcc_add_one` through
    `polarJacobiPoly_isRoot_exterior_ellipse_of_two_mul_lt`.
-/

public section

noncomputable section

open Finset Polynomial
open scoped Nat

namespace Papers.arxiv_2409_04502

section PrivateHelpers

private lemma reg_of_complex_re_gt_neg_one {α β : ℂ} (hα : -1 < α.re) (hβ : -1 < β.re)
    (n : ℕ) : ∀ k < n, (k : ℂ) + n + α + β + 1 ≠ 0 := fun k hk h0 ↦ by
  have hre := congrArg Complex.re h0
  simp only [Complex.add_re, Complex.natCast_re, Complex.one_re, Complex.zero_re] at hre
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  linarith

private lemma reg_shift_of_nonneg {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) {n : ℕ} (hn : 1 ≤ n) :
    ∀ k < n + 1, (k : ℂ) + (n : ℂ) + (α : ℂ) + (β : ℂ) ≠ 0 := fun k _ h0 ↦ by
  have hre := congrArg Complex.re h0
  simp only [Complex.add_re, Complex.natCast_re, Complex.ofReal_re, Complex.zero_re] at hre
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  linarith

private lemma polarJacobiPoly_mul_X_sub_C_eq_sub {K : Type*} [Field K] [CharZero K]
    (α β ξ : K) (n : ℕ) (hreg : ∀ k < n + 1, (k : K) + n + α + β ≠ 0) :
    (X - C ξ) * polarJacobiPoly K α β ξ n =
      monicJacobiPoly K (α - 1) (β - 1) (n + 1) -
        C ((monicJacobiPoly K (α - 1) (β - 1) (n + 1)).eval ξ) := by
  set M : K[X] :=
    monicJacobiPoly K (α - 1) (β - 1) (n + 1) -
      C ((monicJacobiPoly K (α - 1) (β - 1) (n + 1)).eval ξ)
  have hM_root : M.IsRoot ξ := by simp [M]
  obtain ⟨Q, hQ⟩ := dvd_iff_isRoot.mpr hM_root
  have hreg' : ∀ k < n + 1, (k : K) + ((n + 1 : ℕ) : K) + (α - 1) + (β - 1) + 1 ≠ 0 := by
    intro k hk
    convert hreg k hk using 1
    push_cast
    ring
  have hderiv := derivative_monicJacobiPoly_succ (α - 1) (β - 1) n hreg'
  simp only [sub_add_cancel] at hderiv
  have hM_deriv : M.derivative = C ((n : K) + 1) * monicJacobiPoly K α β n := by
    simpa [M] using hderiv
  have hQ_deriv : M.derivative = polarDiffOp K ξ Q := by
    rw [hQ, derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul,
      polarDiffOp_apply, add_comm]
  have hQ_eq : Q = polarJacobiPoly K α β ξ n :=
    eq_polarJacobiPoly_of_polarDiffOp (hQ_deriv.symm.trans hM_deriv)
  rw [← hQ_eq, ← hQ]

private lemma polarJacobiPoly_comp_neg_X {K : Type*} [Field K] [CharZero K]
    (α β ξ : K) (n : ℕ) :
    polarJacobiPoly K α β ξ n =
      C ((-1 : K) ^ n) * (polarJacobiPoly K β α (-ξ) n).comp (-X) := by
  symm
  refine eq_polarJacobiPoly_of_polarDiffOp ?_
  set R : K[X] := polarJacobiPoly K β α (-ξ) n
  have hR_deriv : (R.comp (-X)).derivative = -(R.derivative.comp (-X)) := by
    rw [derivative_comp, derivative_neg, derivative_X]
    ring
  have hdiff : polarDiffOp K ξ (C ((-1 : K) ^ n) * R.comp (-X)) =
      C ((-1 : K) ^ n) * (polarDiffOp K (-ξ) R).comp (-X) := by
    rw [polarDiffOp_apply, polarDiffOp_apply, derivative_C_mul, hR_deriv, add_comp, mul_comp,
      sub_comp, X_comp, C_comp]
    simp only [map_neg]
    ring
  rw [hdiff]
  have hR_op : polarDiffOp K (-ξ) R = C ((n : K) + 1) * monicJacobiPoly K β α n :=
    polarDiffOp_polarJacobiPoly β α (-ξ) n
  rw [hR_op, mul_comp, C_comp, monicJacobiPoly_comp_neg_X]
  have hsq : C ((-1 : K) ^ n) * C ((-1 : K) ^ n) = (1 : K[X]) := by
    rw [← map_mul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, map_one]
  calc
    C ((-1 : K) ^ n) * (C ((n : K) + 1) * (C ((-1 : K) ^ n) * monicJacobiPoly K α β n))
      = (C ((-1 : K) ^ n) * C ((-1 : K) ^ n)) * (C ((n : K) + 1) * monicJacobiPoly K α β n) := by
          ring
    _ = C ((n : K) + 1) * monicJacobiPoly K α β n := by rw [hsq, one_mul]

private lemma prod_lt_prod_of_nonempty {m : Multiset ℂ} (hm : m ≠ 0) {a : ℝ} (ha : 0 < a)
    {f : ℂ → ℝ} (hf : ∀ r ∈ m, a < f r) :
    a ^ m.card < (m.map f).prod := by
  induction m using Multiset.induction_on with
  | empty => exact absurd rfl hm
  | cons x t ih =>
    rw [Multiset.card_cons, pow_succ', Multiset.map_cons, Multiset.prod_cons]
    have hx : a < f x := hf x (Multiset.mem_cons_self x t)
    by_cases ht : t = 0
    · subst ht
      simp [hx]
    · have iht := ih ht fun r hr ↦ hf r (Multiset.mem_cons_of_mem hr)
      have hpow_pos : 0 < a ^ t.card := pow_pos ha t.card
      exact mul_lt_mul' hx.le iht hpow_pos.le (ha.trans hx)

private lemma prod_le_pow_of_nonneg_le {m : Multiset ℂ} {B : ℝ} (hB : 0 ≤ B) {f : ℂ → ℝ}
    (hnn : ∀ r ∈ m, 0 ≤ f r) (hle : ∀ r ∈ m, f r ≤ B) :
    (m.map f).prod ≤ B ^ m.card := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons x t ih =>
    rw [Multiset.card_cons, pow_succ', Multiset.map_cons, Multiset.prod_cons]
    have hx_nn : 0 ≤ f x := hnn x (Multiset.mem_cons_self x t)
    have hx_le : f x ≤ B := hle x (Multiset.mem_cons_self x t)
    have ht_le : (t.map f).prod ≤ B ^ t.card :=
      ih (fun r hr ↦ hnn r (Multiset.mem_cons_of_mem hr))
        (fun r hr ↦ hle r (Multiset.mem_cons_of_mem hr))
    have ht_nn : 0 ≤ (t.map f).prod :=
      Multiset.prod_nonneg fun y hy ↦ by
        rcases Multiset.mem_map.mp hy with ⟨r, hr, rfl⟩
        exact hnn r (Multiset.mem_cons_of_mem hr)
    exact mul_le_mul hx_le ht_le ht_nn hB

private lemma multiset_map_prod_mul (m : Multiset ℂ) (f g : ℂ → ℝ) :
    (m.map f).prod * (m.map g).prod = (m.map fun r ↦ f r * g r).prod := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons x t ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    calc
      (f x * (t.map f).prod) * (g x * (t.map g).prod)
        = (f x * g x) * ((t.map f).prod * (t.map g).prod) := by ring
      _ = (f x * g x) * (t.map fun r ↦ f r * g r).prod := by rw [ih]

private lemma norm_eval_eq_prod_roots {P : ℂ[X]} (hP : P.Monic) (z : ℂ) :
    ‖P.eval z‖ = (P.roots.map fun r ↦ ‖z - r‖).prod := by
  have hfac := (IsAlgClosed.splits P).eq_prod_roots
  rw [hP.leadingCoeff, map_one, one_mul] at hfac
  conv_lhs => rw [hfac]
  rw [eval_multiset_prod, Multiset.norm_prod, Multiset.map_map, Multiset.map_map]
  refine congrArg Multiset.prod (Multiset.map_congr rfl fun r _ ↦ ?_)
  simp

private lemma coeff_sum_range_C_mul_X_pow (n : ℕ) (f : ℕ → ℂ) (j : ℕ) :
    (∑ k ∈ range (n + 1), C (f k) * X ^ k).coeff j = if j ≤ n then f j else 0 := by
  have hsum : (∑ k ∈ range (n + 1), C (f k) * X ^ k).coeff j =
      ∑ k ∈ range (n + 1), (C (f k) * X ^ k).coeff j := by
    simpa only [lcoeff_apply] using map_sum (lcoeff ℂ j)
      (fun k ↦ C (f k) * X ^ k) (range (n + 1))
  rw [hsum]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  simp [Finset.mem_range]

end PrivateHelpers

section GaussLucasAndSzego

/-- **Theorem 3 (Gauss--Lucas theorem)**: for any complex polynomial `f` of positive degree, all
complex zeros of `f.derivative` lie in the real convex hull of the zeros of `f`. -/
theorem gauss_lucas_rootSet {f : ℂ[X]} (hf : 0 < f.degree) :
    f.derivative.rootSet ℂ ⊆ convexHull ℝ (f.rootSet ℂ) :=
  Polynomial.rootSet_derivative_subset_convexHull_rootSet hf

/-- **Theorem 4 (Szegő's composition theorem, sign-repaired)**: if `a, b : ℕ → ℂ` satisfy
`a n ≠ 0` and `b n ≠ 0`, `0 ≤ R`, and every complex root of
`∑ k ∈ range (n + 1), C (a k * n.choose k) * X ^ k` lies in `Metric.closedBall c R`, then every
complex root `z` of `∑ k ∈ range (n + 1), C (a k * b k * n.choose k) * X ^ k` has the form
`z = -lam * γ` for some root `lam` of `∑ k ∈ range (n + 1), C (b k * n.choose k) * X ^ k` and
some `γ ∈ Metric.closedBall c R`. -/
theorem szego_composition_roots {n : ℕ} {a b : ℕ → ℂ} {c : ℂ} {R : ℝ} (hR : 0 ≤ R)
    (ha : a n ≠ 0) (hb : b n ≠ 0)
    (hroots : ∀ w ∈ (∑ k ∈ range (n + 1),
      C (a k * (n.choose k : ℂ)) * X ^ k).rootSet ℂ, w ∈ Metric.closedBall c R)
    {z : ℂ}
    (hz : (∑ k ∈ range (n + 1), C (a k * b k * (n.choose k : ℂ)) * X ^ k).IsRoot z) :
    ∃ lam γ : ℂ,
      (∑ k ∈ range (n + 1), C (b k * (n.choose k : ℂ)) * X ^ k).IsRoot lam ∧
        γ ∈ Metric.closedBall c R ∧ z = -lam * γ :=
  Polynomial.exists_isRoot_eq_neg_mul_of_binomial_szegoComposition hR ha hb hroots hz

/-- **Erratum for Theorem 4**: without the minus sign (`z = lam * γ` instead of `z = -lam * γ`),
the composition conclusion fails at `n = 1` with `a(z) = z - 2`, `b(z) = z - 3`, and
`Metric.closedBall (2 : ℂ) (1 / 2)`, where `c(z) = z + 6` has root `z = -6` while `lam = 3`
forces `γ = -2 ∉ Metric.closedBall 2 (1 / 2)`. -/
theorem thm_4_erratum_counterexample :
    let a : ℕ → ℂ := fun k ↦ if k = 0 then -2 else 1
    let b : ℕ → ℂ := fun k ↦ if k = 0 then -3 else 1
    (0 : ℝ) ≤ 1 / 2 ∧ a 1 ≠ 0 ∧ b 1 ≠ 0 ∧
      (∀ w ∈ (∑ k ∈ range 2, C (a k * ((1 : ℕ).choose k : ℂ)) * X ^ k).rootSet ℂ,
        w ∈ Metric.closedBall (2 : ℂ) (1 / 2)) ∧
      (∑ k ∈ range 2, C (a k * b k * ((1 : ℕ).choose k : ℂ)) * X ^ k).IsRoot (-6) ∧
      ¬ ∃ lam γ : ℂ,
        (∑ k ∈ range 2, C (b k * ((1 : ℕ).choose k : ℂ)) * X ^ k).IsRoot lam ∧
          γ ∈ Metric.closedBall (2 : ℂ) (1 / 2) ∧ (-6 : ℂ) = lam * γ := by
  intro a b
  have ha_eq : ∑ k ∈ range 2, C (a k * ((1 : ℕ).choose k : ℂ)) * X ^ k = X - C 2 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp [a]
    ring
  have hb_eq : ∑ k ∈ range 2, C (b k * ((1 : ℕ).choose k : ℂ)) * X ^ k = X - C 3 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp [b]
    ring
  have hc_eq : ∑ k ∈ range 2, C (a k * b k * ((1 : ℕ).choose k : ℂ)) * X ^ k = X + C 6 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [a, b, Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, pow_zero, pow_one,
      mul_one]
    norm_num
    ring
  refine ⟨by norm_num, by norm_num [a], by norm_num [b], ?_, ?_, ?_⟩
  · intro w hw
    rw [ha_eq, mem_rootSet_of_ne (X_sub_C_ne_zero 2), coe_aeval_eq_eval] at hw
    have hw2 : w = 2 := sub_eq_zero.mp (by simpa using hw)
    subst hw2
    rw [Metric.mem_closedBall, dist_self]
    norm_num
  · rw [hc_eq, IsRoot.def]
    simp
  · rintro ⟨lam, γ, hlam, hγ, hmul⟩
    rw [hb_eq, IsRoot.def] at hlam
    have hlam3 : lam = 3 := sub_eq_zero.mp (by simpa using hlam)
    have hγ2 : γ = -2 := by
      subst hlam3
      linear_combination -(1 / 3 : ℂ) * hmul
    subst hγ2
    rw [Metric.mem_closedBall, dist_eq_norm] at hγ
    have hnorm : ‖(-2 : ℂ) - 2‖ = 4 := by
      rw [show (-2 : ℂ) - 2 = ((-4 : ℝ) : ℂ) by norm_num, Complex.norm_real]
      norm_num
    rw [hnorm] at hγ
    norm_num at hγ

end GaussLucasAndSzego

section DiskBounds

private lemma X_mul_szegoPolarKernel_eq (n : ℕ) :
    X * (∑ k ∈ range (n + 1),
        C (((n : ℂ) + 1) / ((k : ℂ) + 1) * (n.choose k : ℂ)) * X ^ k) =
      (X + 1) ^ (n + 1) - 1 := by
  have hbin := add_pow X (1 : ℂ[X]) (n + 1)
  simp only [one_pow, mul_one] at hbin
  rw [Finset.sum_range_succ'] at hbin
  simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one] at hbin
  have hsub : (X + 1) ^ (n + 1) - 1 =
      ∑ k ∈ range (n + 1), X ^ (k + 1) * (((n + 1).choose (k + 1) : ℕ) : ℂ[X]) := by
    linear_combination hbin
  rw [hsub, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk1 : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  have hnat : ((n + 1).choose (k + 1) : ℂ) * ((k : ℂ) + 1) =
      ((n : ℂ) + 1) * (n.choose k : ℂ) := by
    have h := Nat.add_one_mul_choose_eq n k
    exact_mod_cast h.symm
  have hcoeff : ((n : ℂ) + 1) / ((k : ℂ) + 1) * (n.choose k : ℂ) =
      ((n + 1).choose (k + 1) : ℂ) := by
    field_simp [hk1]
    linear_combination -hnat
  rw [hcoeff, pow_succ', ← C_eq_natCast]
  ring

/-- **Theorem 5 (general complex closed-disk bound)**: if `α, β : ℂ` satisfy the Jacobi
regularity condition `∀ k < n, (k : ℂ) + n + α + β + 1 ≠ 0`, `0 ≤ R`, and every complex root of
`monicJacobiPoly ℂ α β n` lies in `Metric.closedBall (0 : ℂ) R`, then every complex root `z` of
`polarJacobiPoly ℂ α β ξ n` lies in `Metric.closedBall (0 : ℂ) (2 * R + ‖ξ‖)`. -/
theorem polarJacobiPoly_isRoot_norm_le_of_closedBall {α β ξ : ℂ} {n : ℕ} {R : ℝ} (hR : 0 ≤ R)
    (hreg : ∀ k < n, (k : ℂ) + n + α + β + 1 ≠ 0)
    (hroots : ∀ w ∈ (monicJacobiPoly ℂ α β n).rootSet ℂ, w ∈ Metric.closedBall (0 : ℂ) R)
    {z : ℂ} (hz : (polarJacobiPoly ℂ α β ξ n).IsRoot z) :
    z ∈ Metric.closedBall (0 : ℂ) (2 * R + ‖ξ‖) := by
  set P : ℂ[X] := monicJacobiPoly ℂ α β n
  set Q : ℂ[X] := P.comp (X + C ξ)
  set B : ℂ[X] := ∑ k ∈ range (n + 1),
    C (((n : ℂ) + 1) / ((k : ℂ) + 1) * (n.choose k : ℂ)) * X ^ k
  have hP_mon : P.Monic := monicJacobiPoly_monic α β n hreg
  have hP_deg : P.natDegree = n := natDegree_monicJacobiPoly α β n hreg
  have hXξ_mon : (X + C ξ : ℂ[X]).Monic := by simpa [add_comm] using monic_X_add_C ξ
  have hXξ_deg : (X + C ξ : ℂ[X]).natDegree = 1 := by simp
  have hQ_mon : Q.Monic := by
    rw [Monic, leadingCoeff_comp (by rw [hXξ_deg]; exact one_ne_zero), hP_mon.leadingCoeff,
      hXξ_mon.leadingCoeff, one_pow, mul_one]
  have hQ_ne : Q ≠ 0 := hQ_mon.ne_zero
  have hQ_deg : Q.natDegree = n := by
    dsimp only [Q]
    rw [natDegree_comp, hP_deg, hXξ_deg, mul_one]
  have hB_cn : B.coeff n = 1 := by
    dsimp only [B]
    rw [coeff_sum_range_C_mul_X_pow]
    simp [show ((n : ℂ) + 1) ≠ 0 by exact_mod_cast Nat.succ_ne_zero n]
  have hB_ne : B ≠ 0 := fun h0 ↦ by simp [h0] at hB_cn
  have hB_deg : B.natDegree = n := by
    refine le_antisymm ?_ (le_natDegree_of_ne_zero (by rw [hB_cn]; exact one_ne_zero))
    refine natDegree_le_iff_coeff_eq_zero.mpr fun j hj ↦ ?_
    dsimp only [B]
    rw [coeff_sum_range_C_mul_X_pow]
    split_ifs <;> [omega; rfl]
  have hQ_roots : ∀ u ∈ Q.rootSet ℂ, u ∈ Metric.closedBall (-ξ) R := by
    intro u hu
    rw [mem_rootSet_of_ne hQ_ne, coe_aeval_eq_eval] at hu
    have hPu : (P.eval (u + ξ)) = 0 := by simpa [Q, eval_comp] using hu
    have huξ : u + ξ ∈ P.rootSet ℂ := (mem_rootSet_of_ne hP_mon.ne_zero).mpr hPu
    simpa [Metric.mem_closedBall, dist_eq_norm, sub_neg_eq_add] using hroots (u + ξ) huξ
  have hsz_eq : szegoComposition n Q B =
      ∑ k ∈ range (n + 1), C (((n : ℂ) + 1) / ((k : ℂ) + 1) * Q.coeff k) * X ^ k := by
    ext j
    rw [coeff_szegoComposition]
    dsimp only [B]
    rw [coeff_sum_range_C_mul_X_pow, coeff_sum_range_C_mul_X_pow]
    split_ifs with hj
    · have hch : (n.choose j : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hj).ne'
      field_simp [hch]
    · rfl
  have hpol_eq : polarJacobiPoly ℂ α β ξ n = (szegoComposition n Q B).comp (X - C ξ) := by
    rw [polarJacobiPoly_def, hsz_eq, Polynomial.sum_comp]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_comp, C_comp, X_pow_comp]
  have hz_sz : (szegoComposition n Q B).IsRoot (z - ξ) := by
    rw [IsRoot.def]
    simpa [hpol_eq, eval_comp, IsRoot.def] using hz
  obtain ⟨w₁, u, hw₁, hu, hzu⟩ :=
    exists_isRoot_eq_neg_mul_of_isRoot_szegoComposition hR hQ_ne hQ_deg hB_ne hB_deg hQ_roots hz_sz
  have hw₁_pow : (w₁ + 1) ^ (n + 1) = 1 := by
    have hmul := congrArg (eval w₁) (X_mul_szegoPolarKernel_eq n)
    have hB0 : B.eval w₁ = 0 := hw₁.eq_zero
    simp only [eval_mul, eval_X, show (∑ k ∈ range (n + 1),
      C (((n : ℂ) + 1) / ((k : ℂ) + 1) * (n.choose k : ℂ)) * X ^ k) = B from rfl, hB0, mul_zero,
      eval_sub, eval_pow, eval_add, eval_one] at hmul
    exact sub_eq_zero.mp hmul.symm
  have hw₁_add_norm : ‖w₁ + 1‖ = 1 := by
    have hpow : ‖w₁ + 1‖ ^ (n + 1) = 1 := by
      rw [← norm_pow, hw₁_pow, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg (w₁ + 1)) (Nat.succ_ne_zero n)).mp hpow
  have h1_add_w₁_norm : ‖1 + w₁‖ = 1 := by simpa [add_comm] using hw₁_add_norm
  have hw₁_norm : ‖w₁‖ ≤ 2 := by
    calc
      ‖w₁‖ = ‖(w₁ + 1) - 1‖ := by ring_nf
      _ ≤ ‖w₁ + 1‖ + ‖(1 : ℂ)‖ := norm_sub_le (w₁ + 1) 1
      _ = 2 := by rw [hw₁_add_norm, norm_one]; norm_num
  have hu_norm : ‖u + ξ‖ ≤ R := by
    simpa [Metric.mem_closedBall, dist_eq_norm, sub_neg_eq_add] using hu
  have hz_eq : z = (1 + w₁) * ξ - w₁ * (u + ξ) := by linear_combination hzu
  rw [Metric.mem_closedBall, dist_zero_right, hz_eq]
  calc
    ‖(1 + w₁) * ξ - w₁ * (u + ξ)‖
      ≤ ‖(1 + w₁) * ξ‖ + ‖w₁ * (u + ξ)‖ := norm_sub_le _ _
    _ = ‖1 + w₁‖ * ‖ξ‖ + ‖w₁‖ * ‖u + ξ‖ := by rw [norm_mul, norm_mul]
    _ ≤ 1 * ‖ξ‖ + 2 * R := add_le_add
        (mul_le_mul_of_nonneg_right h1_add_w₁_norm.le (norm_nonneg ξ))
        (mul_le_mul hw₁_norm hu_norm (norm_nonneg _) (by norm_num))
    _ = 2 * R + ‖ξ‖ := by ring

/-- **Theorem 5 (repaired for real `α, β > -1`)**: for any real `α β : ℝ` with `-1 < α` and
`-1 < β`, pole `ξ : ℂ`, and degree `n : ℕ`, every complex root `z` of
`polarJacobiPoly ℂ (α : ℂ) (β : ℂ) ξ n` lies in `Metric.closedBall (0 : ℂ) (2 + ‖ξ‖)`. -/
theorem polarJacobiPoly_isRoot_norm_le_two_add_norm {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (ξ : ℂ) (n : ℕ) {z : ℂ} (hz : (polarJacobiPoly ℂ (α : ℂ) (β : ℂ) ξ n).IsRoot z) :
    z ∈ Metric.closedBall (0 : ℂ) (2 + ‖ξ‖) := by
  have hreg := reg_of_complex_re_gt_neg_one (α := (α : ℂ)) (β := (β : ℂ))
    (by simpa using hα) (by simpa using hβ) n
  have hroots : ∀ w ∈ (monicJacobiPoly ℂ (α : ℂ) (β : ℂ) n).rootSet ℂ,
      w ∈ Metric.closedBall (0 : ℂ) 1 := by
    intro w hw
    rw [mem_rootSet_of_ne (monicJacobiPoly_ne_zero (α : ℂ) (β : ℂ) n hreg),
      coe_aeval_eq_eval] at hw
    obtain ⟨r, hr, rfl⟩ := isRoot_monicJacobiPoly_complex_ofReal_mem_Ioo hα hβ hw
    rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
    exact (abs_lt.mpr hr).le
  simpa using polarJacobiPoly_isRoot_norm_le_of_closedBall (zero_le_one' ℝ) hreg hroots hz

/-- **Erratum for Theorem 5**: for non-real complex parameters with `-1 < α.re` and `-1 < β.re`,
the disk bound `‖z‖ ≤ 2 + ‖ξ‖` can fail: at `n = 1`, `α = 2 * I`, `β = -2 * I`, and `ξ = 0`,
`polarJacobiPoly ℂ (2 * I) (-2 * I) 0 1 = X + C (4 * I)` has root `-4 * I` of norm
`4 > 2 + ‖(0 : ℂ)‖`. -/
theorem thm_5_erratum_counterexample :
    (-1 : ℝ) < (2 * Complex.I).re ∧ (-1 : ℝ) < (-2 * Complex.I).re ∧
      polarJacobiPoly ℂ (2 * Complex.I) (-2 * Complex.I) 0 1 = X + C (4 * Complex.I) ∧
      (polarJacobiPoly ℂ (2 * Complex.I) (-2 * Complex.I) 0 1).IsRoot (-4 * Complex.I) ∧
      (-4 * Complex.I) ∉ Metric.closedBall (0 : ℂ) (2 + ‖(0 : ℂ)‖) := by
  have hpol : polarJacobiPoly ℂ (2 * Complex.I) (-2 * Complex.I) 0 1 = X + C (4 * Complex.I) := by
    rw [polarJacobiPoly_one (2 * Complex.I) (-2 * Complex.I) 0 (by norm_num)]
    congr 2
    ring
  have hroot :
      (polarJacobiPoly ℂ (2 * Complex.I) (-2 * Complex.I) 0 1).IsRoot (-4 * Complex.I) := by
    rw [hpol, IsRoot.def]
    simp
  have hout : (-4 * Complex.I) ∉ Metric.closedBall (0 : ℂ) (2 + ‖(0 : ℂ)‖) := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_zero, add_zero, norm_mul,
      show (-4 : ℂ) = ((-4 : ℝ) : ℂ) by norm_num, Complex.norm_real, Complex.norm_I, mul_one]
    norm_num
  exact ⟨by norm_num, by norm_num, hpol, hroot, hout⟩

end DiskBounds

section Theorem34

/-- **Theorem 3.4(1)**: for any `α, β, ξ : ℂ` and `n : ℕ`, if `ζ` is a root of
`polarJacobiPoly ℂ α β ξ n`, then `-ζ` is a root of `polarJacobiPoly ℂ β α (-ξ) n`. -/
theorem polarJacobiPoly_isRoot_neg_symm {α β ξ : ℂ} {n : ℕ} {ζ : ℂ}
    (hζ : (polarJacobiPoly ℂ α β ξ n).IsRoot ζ) :
    (polarJacobiPoly ℂ β α (-ξ) n).IsRoot (-ζ) := by
  have hev := congrArg (eval ζ) (polarJacobiPoly_comp_neg_X α β ξ n)
  rw [IsRoot.def] at hζ ⊢
  rw [hζ, eval_mul, eval_C, eval_comp, eval_neg, eval_X] at hev
  exact (mul_eq_zero.mp hev.symm).resolve_left (pow_ne_zero n (by norm_num))

/-- **Erratum for Theorem 3.4(2)**: a nonzero root `ζ` of `monicJacobiPoly ℂ α β n` need not
be a root of `polarJacobiPoly ℂ α β ξ n`: for `n = 1`, `α = 0`, `β = 1`, `ξ = 2`, and `ζ = 1 / 3`,
`ζ ≠ 0` is a root of `monicJacobiPoly ℂ 0 1 1 = X - C (1 / 3)`, yet
`polarJacobiPoly ℂ 0 1 2 1 = X + C (4 / 3)` does not vanish at `1 / 3`. -/
theorem thm_3_4_part2_erratum_counterexample :
    (-1 : ℝ) < (0 : ℂ).re ∧ (-1 : ℝ) < (1 : ℂ).re ∧ (1 / 3 : ℂ) ≠ 0 ∧
      (monicJacobiPoly ℂ 0 1 1).IsRoot (1 / 3) ∧
      ¬ (polarJacobiPoly ℂ 0 1 2 1).IsRoot (1 / 3) := by
  have hm : monicJacobiPoly ℂ 0 1 1 = X - C (1 / 3) := by
    rw [monicJacobiPoly_one 0 1 (by norm_num)]
    rw [show ((0 : ℂ) - 1) / (0 + 1 + 2) = -(1 / 3 : ℂ) by norm_num, map_neg, sub_eq_add_neg]
  have hp : polarJacobiPoly ℂ 0 1 2 1 = X + C (4 / 3) := by
    rw [polarJacobiPoly_one 0 1 2 (by norm_num)]
    congr 2
    norm_num
  refine ⟨by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · rw [hm, IsRoot.def]
    simp
  · rw [hp, IsRoot.def]
    simp only [eval_add, eval_X, eval_C]
    norm_num

/-- **Theorem 3.4(2), sharp equivalence**: under Jacobi regularity
`∀ k < n, (k : ℂ) + n + α + β + 1 ≠ 0`, a root `ζ` of `monicJacobiPoly ℂ α β n` is also a root
of `polarJacobiPoly ℂ α β ξ n` if and only if `ζ = ξ` or `ζ` is a root of
`polarJacobiPoly ℂ α β ξ n` of multiplicity at least `2`. -/
theorem isRoot_monicJacobiPoly_and_polarJacobiPoly_iff {α β ξ : ℂ} {n : ℕ}
    (hreg : ∀ k < n, (k : ℂ) + n + α + β + 1 ≠ 0) {ζ : ℂ}
    (hζ : (monicJacobiPoly ℂ α β n).IsRoot ζ) :
    (polarJacobiPoly ℂ α β ξ n).IsRoot ζ ↔
      ζ = ξ ∨ 2 ≤ (polarJacobiPoly ℂ α β ξ n).rootMultiplicity ζ := by
  set P : ℂ[X] := polarJacobiPoly ℂ α β ξ n
  have hP0 : P ≠ 0 := polarJacobiPoly_ne_zero α β ξ n hreg
  constructor
  · intro hp
    have hop := congrArg (eval ζ) (polarDiffOp_polarJacobiPoly α β ξ n)
    rw [polarDiffOp_apply, eval_add, eval_mul, eval_sub, eval_X, eval_C, eval_mul, eval_C,
      hp.eq_zero, hζ.eq_zero, zero_add, mul_zero] at hop
    rcases mul_eq_zero.mp hop with hξ | hder
    · exact Or.inl (sub_eq_zero.mp hξ)
    · right
      obtain ⟨Q, hQ⟩ := dvd_iff_isRoot.mpr hp
      have hQ0 : Q.eval ζ = 0 := by
        have hd := congrArg (fun f ↦ f.derivative.eval ζ) hQ
        simp only [derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul,
          eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero] at hd
        exact hd.symm.trans hder
      obtain ⟨R, hR⟩ := dvd_iff_isRoot.mpr hQ0
      have hdvd : (X - C ζ) ^ 2 ∣ P := ⟨R, by rw [hQ, hR]; ring⟩
      exact (le_rootMultiplicity_iff hP0).mpr hdvd
  · rintro (rfl | hmult)
    · rw [IsRoot.def, eval_xi_polarJacobiPoly, hζ.eq_zero, mul_zero]
    · exact (rootMultiplicity_pos hP0).mp (by omega)

/-- **Theorem 3.4(2), multiple-root converse**: any root `ω` of `polarJacobiPoly ℂ α β ξ n` of
multiplicity at least `2` is a root of `monicJacobiPoly ℂ α β n`. -/
theorem isRoot_monicJacobiPoly_of_two_le_rootMultiplicity {α β ξ : ℂ} {n : ℕ} {ω : ℂ}
    (hω : 2 ≤ (polarJacobiPoly ℂ α β ξ n).rootMultiplicity ω) :
    (monicJacobiPoly ℂ α β n).IsRoot ω := by
  set P : ℂ[X] := polarJacobiPoly ℂ α β ξ n
  have hP0 : P ≠ 0 := by
    intro h0
    rw [h0, rootMultiplicity_zero] at hω
    omega
  obtain ⟨R, hR⟩ := (le_rootMultiplicity_iff hP0).mp hω
  have hPω : P.eval ω = 0 := by
    have hev := congrArg (eval ω) hR
    simpa using hev
  have hP'ω : P.derivative.eval ω = 0 := by
    have hd := congrArg (fun f ↦ f.derivative.eval ω) hR
    simpa [derivative_mul, derivative_pow] using hd
  have hop := congrArg (eval ω) (polarDiffOp_polarJacobiPoly α β ξ n)
  rw [polarDiffOp_apply, eval_add, eval_mul, eval_sub, eval_X, eval_C, eval_mul, eval_C, hPω,
    hP'ω, mul_zero, add_zero] at hop
  have hn1 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  exact (mul_eq_zero.mp hop.symm).resolve_left hn1

/-- **Theorem 3.4(3), multiplicity bound**: for all complex `α, β : ℂ` with `-1 < α.re` and
`-1 < β.re`, every root of `polarJacobiPoly ℂ α β ξ n` has multiplicity at most `2`. -/
theorem polarJacobiPoly_rootMultiplicity_le_two {α β : ℂ} (hα : -1 < α.re) (hβ : -1 < β.re)
    (ξ : ℂ) (n : ℕ) (ω : ℂ) :
    (polarJacobiPoly ℂ α β ξ n).rootMultiplicity ω ≤ 2 := by
  have hreg := reg_of_complex_re_gt_neg_one hα hβ n
  set P : ℂ[X] := polarJacobiPoly ℂ α β ξ n
  have hP0 : P ≠ 0 := polarJacobiPoly_ne_zero α β ξ n hreg
  rw [rootMultiplicity_le_iff hP0 ω 2]
  rintro ⟨R, hR⟩
  have hderiv : polarDiffOp ℂ ξ P = (X - C ω) ^ 2 *
      ((X - C ω) * R + (X - C ξ) * (3 * R + (X - C ω) * R.derivative)) := by
    rw [polarDiffOp_apply, hR, derivative_mul, derivative_pow, derivative_sub, derivative_X,
      derivative_C, sub_zero, mul_one]
    rw [show C (((2 + 1 : ℕ) : ℂ)) = (3 : ℂ[X]) by exact map_ofNat C 3]
    ring
  rw [polarDiffOp_polarJacobiPoly] at hderiv
  have hn1 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hdvd : (X - C ω) ^ 2 ∣ monicJacobiPoly ℂ α β n := by
    refine ⟨C (((n : ℂ) + 1)⁻¹) * ((X - C ω) * R + (X - C ξ) * (3 * R + (X - C ω) * R.derivative)),
      ?_⟩
    have hmul := congrArg (C (((n : ℂ) + 1)⁻¹) * ·) hderiv
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hn1, map_one, one_mul] at hmul
    rw [hmul]
    ring
  have hle2 : 2 ≤ (monicJacobiPoly ℂ α β n).rootMultiplicity ω :=
    (le_rootMultiplicity_iff (monicJacobiPoly_ne_zero α β n hreg)).mpr hdvd
  have hle1 := rootMultiplicity_monicJacobiPoly_le_one hα hβ n ω
  omega

/-- **Theorem 3.4(3), multiple-root location (repaired for real `α, β > -1`)**: for real
`α, β : ℝ` with `-1 < α` and `-1 < β`, every root of `polarJacobiPoly ℂ (α : ℂ) (β : ℂ) ξ n` of
multiplicity at least `2` is real and lies in `(-1, 1)`. -/
theorem polarJacobiPoly_multiple_root_mem_Ioo {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    {ξ : ℂ} {n : ℕ} {ω : ℂ}
    (hω : 2 ≤ (polarJacobiPoly ℂ (α : ℂ) (β : ℂ) ξ n).rootMultiplicity ω) :
    ∃ r ∈ Set.Ioo (-1 : ℝ) 1, ω = (r : ℂ) :=
  isRoot_monicJacobiPoly_complex_ofReal_mem_Ioo hα hβ
    (isRoot_monicJacobiPoly_of_two_le_rootMultiplicity hω)

/-- **Erratum for Theorem 3.4(3)**: for non-real complex parameters with `-1 < α.re` and
`-1 < β.re`, multiple roots need not lie on `[-1, 1]`: at `n = 2`, `α = 2 * I`, `β = 2 * I`, and
`ξ = -4 / 5 + 2 / 5 * I`, `polarJacobiPoly ℂ (2 * I) (2 * I) ξ 2 = (X - C ω) ^ 2` where
`ω = 2 / 5 - 1 / 5 * I` has multiplicity `2` and `ω.im = -1 / 5 ≠ 0`. -/
theorem thm_3_4_part3_erratum_counterexample :
    let α : ℂ := 2 * Complex.I
    let β : ℂ := 2 * Complex.I
    let ξ : ℂ := -4 / 5 + 2 / 5 * Complex.I
    let ω : ℂ := 2 / 5 - 1 / 5 * Complex.I
    (-1 : ℝ) < α.re ∧ (-1 : ℝ) < β.re ∧
      polarJacobiPoly ℂ α β ξ 2 = (X - C ω) ^ 2 ∧
      2 ≤ (polarJacobiPoly ℂ α β ξ 2).rootMultiplicity ω ∧
      ω.im ≠ 0 ∧ ω ∉ Complex.ofReal '' Set.Icc (-1 : ℝ) 1 := by
  intro α β ξ ω
  have hα : (-1 : ℝ) < α.re := by simp [α]
  have hβ : (-1 : ℝ) < β.re := by simp [β]
  have h2 : monicJacobiPoly ℂ α β 2 = X ^ 2 - C ((3 - 4 * Complex.I) / 25) := by
    have hd2 : α + β + 2 ≠ 0 := by
      intro h0
      have hre := congrArg Complex.re h0
      simp [α, β] at hre
    have hd3 : α + β + 3 ≠ 0 := by
      intro h0
      have hre := congrArg Complex.re h0
      simp [α, β] at hre
    have hd4 : α + β + 4 ≠ 0 := by
      intro h0
      have hre := congrArg Complex.re h0
      simp [α, β] at hre
    rw [monicJacobiPoly_two α β hd2 hd3 hd4, monicJacobiPoly_one α β hd2, monicJacobiRecBeta_def]
    have hsub : α - β = 0 := by simp [α, β]
    have hsq : β ^ 2 - α ^ 2 = 0 := by simp [α, β]
    rw [hsub, hsq, zero_div, zero_div, map_zero, sub_zero, add_zero, show X * X = X ^ 2 by ring]
    congr 1
    congr 1
    have hden : (α + β + 2) ^ 2 * (α + β + 3) ≠ 0 := mul_ne_zero (pow_ne_zero 2 hd2) hd3
    rw [div_eq_div_iff hden (by norm_num)]
    dsimp only [α, β]
    have hi2 : Complex.I ^ 2 = -1 := Complex.I_sq
    have hsq2 : (2 * Complex.I + 2 * Complex.I + 2) ^ 2 = -12 + 16 * Complex.I := by
      linear_combination 16 * hi2
    have hdenv : (2 * Complex.I + 2 * Complex.I + 2) ^ 2 * (2 * Complex.I + 2 * Complex.I + 3) =
        -100 := by
      rw [hsq2]
      linear_combination 64 * hi2
    rw [hdenv]
    linear_combination 400 * hi2
  have hpol : polarJacobiPoly ℂ α β ξ 2 = (X - C ω) ^ 2 := by
    symm
    refine eq_polarJacobiPoly_of_polarDiffOp ?_
    rw [polarDiffOp_apply, derivative_pow, derivative_sub, derivative_X, derivative_C, sub_zero,
      mul_one, h2, Nat.cast_ofNat]
    have hωξ : ω ^ 2 = (3 - 4 * Complex.I) / 25 ∧ ω + 2 * ξ = -3 * ω := by
      dsimp only [ω, ξ]
      have hi2 : Complex.I ^ 2 = -1 := Complex.I_sq
      constructor
      · linear_combination (1 / 25 : ℂ) * hi2
      · ring
    rw [show C ((2 : ℂ) + 1) * (X ^ 2 - C ((3 - 4 * Complex.I) / 25)) =
        C 3 * (X ^ 2 - C (ω ^ 2)) by rw [hωξ.1]; norm_num,
      show (X - C ω) ^ 2 + (X - C ξ) * (C 2 * (X - C ω) ^ (2 - 1)) =
        C 3 * X ^ 2 - C (4 * ω + 2 * ξ) * X + C (ω * (ω + 2 * ξ)) by
        simp only [map_ofNat, map_add, map_mul]; ring,
      show 4 * ω + 2 * ξ = 0 by linear_combination hωξ.2,
      show ω * (ω + 2 * ξ) = -3 * ω ^ 2 by rw [hωξ.2]; ring]
    simp only [map_zero, zero_mul, sub_zero, map_mul, map_neg, map_ofNat]
    ring
  have hmult : 2 ≤ (polarJacobiPoly ℂ α β ξ 2).rootMultiplicity ω := by
    rw [hpol]
    exact (le_rootMultiplicity_iff (pow_ne_zero 2 (X_sub_C_ne_zero ω))).mpr dvd_rfl
  have him : ω.im ≠ 0 := by
    dsimp only [ω]
    simp
  have hout : ω ∉ Complex.ofReal '' Set.Icc (-1 : ℝ) 1 := by
    rintro ⟨r, _, hr⟩
    exact him (by rw [← hr]; simp)
  exact ⟨hα, hβ, hpol, hmult, him, hout⟩

/-- **Theorem 3.4(4), off-pole equivalence**: under the shifted regularity condition
`∀ k < n + 1, (k : ℂ) + n + α + β ≠ 0`, a point `z ≠ ξ` is a root of
`polarJacobiPoly ℂ α β ξ n` if and only if `z ∈ polarJacobiLevelSet α β ξ n`. -/
theorem polarJacobiPoly_isRoot_iff_mem_levelSet {α β ξ : ℂ} {n : ℕ}
    (hreg : ∀ k < n + 1, (k : ℂ) + n + α + β ≠ 0) {z : ℂ} (hz : z ≠ ξ) :
    (polarJacobiPoly ℂ α β ξ n).IsRoot z ↔ z ∈ polarJacobiLevelSet α β ξ n := by
  have hev := congrArg (eval z) (polarJacobiPoly_mul_X_sub_C_eq_sub α β ξ n hreg)
  simp only [eval_mul, eval_sub, eval_X, eval_C] at hev
  rw [polarJacobiLevelSet_def, Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_singleton_iff,
    IsRoot.def]
  have hzx : z - ξ ≠ 0 := sub_ne_zero.mpr hz
  constructor
  · intro hp
    rw [hp, mul_zero] at hev
    exact ⟨sub_eq_zero.mp hev.symm, hz⟩
  · rintro ⟨hlev, _⟩
    rw [hlev, sub_self] at hev
    exact (mul_eq_zero.mp hev).resolve_left hzx

/-- **Theorem 3.4(4), full characterization for all `z : ℂ`**: under
`∀ k < n + 1, (k : ℂ) + n + α + β ≠ 0`, `z` is a root of `polarJacobiPoly ℂ α β ξ n` if and only
if either `z ∈ polarJacobiLevelSet α β ξ n` or `z = ξ` and
`(monicJacobiPoly ℂ α β n).IsRoot ξ`. -/
theorem polarJacobiPoly_isRoot_iff_mem_levelSet_or_pole {α β ξ : ℂ} {n : ℕ}
    (hreg : ∀ k < n + 1, (k : ℂ) + n + α + β ≠ 0) (z : ℂ) :
    (polarJacobiPoly ℂ α β ξ n).IsRoot z ↔
      z ∈ polarJacobiLevelSet α β ξ n ∨ (z = ξ ∧ (monicJacobiPoly ℂ α β n).IsRoot ξ) := by
  by_cases hz : z = ξ
  · subst hz
    have hnot : z ∉ polarJacobiLevelSet α β z n := by simp [polarJacobiLevelSet_def]
    have hn1 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    rw [IsRoot.def, eval_xi_polarJacobiPoly]
    constructor
    · intro h0
      exact Or.inr ⟨rfl, (mul_eq_zero.mp h0).resolve_left hn1⟩
    · rintro (h | ⟨_, hroot⟩)
      · exact absurd h hnot
      · rw [hroot.eq_zero, mul_zero]
  · rw [polarJacobiPoly_isRoot_iff_mem_levelSet hreg hz]
    exact ⟨Or.inl, fun h ↦ h.elim id fun ⟨h1, _⟩ ↦ absurd h1 hz⟩

/-- **Erratum for Theorem 3.4(4)**: when `monicJacobiPoly ℂ α β n` vanishes at `ξ`, the pole `ξ`
itself is a root of `polarJacobiPoly ℂ α β ξ n` yet is excluded from `polarJacobiLevelSet α β ξ n`:
at `n = 1`, `α = 0`, `β = 0`, `ξ = 0`, `polarJacobiPoly ℂ 0 0 0 1 = X` has root `0`, whereas
`0 ∉ polarJacobiLevelSet 0 0 0 1`. -/
theorem thm_3_4_part4_erratum_counterexample :
    (-1 : ℝ) < (0 : ℂ).re ∧ (∀ k : ℕ, k < 2 → (k : ℂ) + 1 + 0 + 0 ≠ 0) ∧
      polarJacobiPoly ℂ 0 0 0 1 = X ∧
      (polarJacobiPoly ℂ 0 0 0 1).IsRoot 0 ∧
      (0 : ℂ) ∉ polarJacobiLevelSet 0 0 0 1 := by
  have hreg : ∀ k : ℕ, k < 2 → (k : ℂ) + 1 + 0 + 0 ≠ 0 := fun k _ h0 ↦ by
    have hre := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.natCast_re, Complex.one_re, Complex.zero_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hpol : polarJacobiPoly ℂ 0 0 0 1 = X := by
    rw [polarJacobiPoly_one 0 0 0 (by norm_num)]
    simp
  refine ⟨by norm_num, hreg, hpol, by rw [hpol, IsRoot.def]; simp, ?_⟩
  simp [polarJacobiLevelSet_def]

end Theorem34

section RemarkAfterTheorem34

/-- **Remark after Theorem 3.4 (first bullet)**: multiple roots of polar Jacobi polynomials
occur for standard real parameters: for `xiPlus = (1 + 2 * √6) / 5` and
`xiMinus = (1 - 2 * √6) / 5`, `polarJacobiPoly ℝ 0 1 xiPlus 2` and `polarJacobiPoly ℝ 0 1 xiMinus 2`
are exact squares with double roots `(1 - √6) / 5` and `(1 + √6) / 5`, respectively. -/
theorem polarJacobiPoly_double_root_witness :
    let xiPlus : ℝ := (1 + 2 * Real.sqrt 6) / 5
    let xiMinus : ℝ := (1 - 2 * Real.sqrt 6) / 5
    polarJacobiPoly ℝ 0 1 xiPlus 2 = (X - C ((1 - Real.sqrt 6) / 5)) ^ 2 ∧
      polarJacobiPoly ℝ 0 1 xiMinus 2 = (X - C ((1 + Real.sqrt 6) / 5)) ^ 2 := by
  intro xiPlus xiMinus
  have hm2 : monicJacobiPoly ℝ 0 1 2 = X ^ 2 - C (2 / 5 : ℝ) * X - C (1 / 5 : ℝ) := by
    have h := congrArg (Polynomial.map (algebraMap ℚ ℝ)) monicJacobiPoly_asymmetric_one_two.2
    rw [monicJacobiPoly_map] at h
    simpa [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C,
      Polynomial.map_X] using h
  have hsqrt : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hid (ξ r : ℝ) (h1 : 4 * r + 2 * ξ = 6 / 5) (h2 : r * (r + 2 * ξ) = -3 / 5) :
      polarJacobiPoly ℝ 0 1 ξ 2 = (X - C r) ^ 2 := by
    symm
    refine eq_polarJacobiPoly_of_polarDiffOp ?_
    rw [polarDiffOp_apply, derivative_pow, derivative_sub, derivative_X, derivative_C, sub_zero,
      mul_one, hm2, Nat.cast_ofNat]
    have hLHS : (X - C r) ^ 2 + (X - C ξ) * (C 2 * (X - C r) ^ (2 - 1)) =
        C 3 * X ^ 2 - C (4 * r + 2 * ξ) * X + C (r * (r + 2 * ξ)) := by
      simp only [map_ofNat, map_add, map_mul]
      ring
    rw [hLHS, h1, h2]
    simp only [show C ((2 : ℝ) + 1) = C 3 by norm_num, mul_sub, ← mul_assoc, ← map_mul]
    norm_num
    ring
  refine ⟨hid xiPlus ((1 - Real.sqrt 6) / 5) ?_ ?_, hid xiMinus ((1 + Real.sqrt 6) / 5) ?_ ?_⟩
  · dsimp only [xiPlus]; ring
  · dsimp only [xiPlus]; linear_combination -(3 / 25 : ℝ) * hsqrt
  · dsimp only [xiMinus]; ring
  · dsimp only [xiMinus]; linear_combination -(3 / 25 : ℝ) * hsqrt

/-- **Remark after Theorem 3.4 (second bullet, sign-repaired)**: for non-standard parameters
`α = -4`, `β = 1`, `ξ = 1`, and `n = 5`,
`polarJacobiPoly ℚ (-4) 1 1 5 = (X - 1) ^ 4 * (X + C (5 / 7))`, exhibiting a root of multiplicity
`4 > 2`. -/
theorem polarJacobiPoly_neg_four_one_five :
    polarJacobiPoly ℚ (-4) 1 1 5 = (X - 1) ^ 4 * (X + C (5 / 7)) := by
  symm
  refine eq_polarJacobiPoly_of_polarDiffOp ?_
  have hreg : ∀ j : ℕ, j < 5 → (j : ℚ) + 5 + (-(4 : ℕ) : ℚ) + 1 + 1 ≠ 0 := fun j _ h0 ↦ by
    have hj0 : (0 : ℚ) ≤ (j : ℚ) := Nat.cast_nonneg j
    norm_num at h0
    linarith
  have hm5 : monicJacobiPoly ℚ (-4) 1 5 = (X - 1) ^ 4 * (X + C (3 / 7)) := by
    have hfac := monicJacobiPoly_neg_nat_left (K := ℚ) (1 : ℚ) (k := 4) (n := 5)
      (by omega) hreg
    norm_num at hfac
    rw [hfac, monicJacobiPoly_one 4 1 (by norm_num)]
    norm_num
  have h57 : (X + C (5 / 7 : ℚ) : ℚ[X]) = (X - 1) + C (12 / 7 : ℚ) := by
    rw [show (1 : ℚ[X]) = C 1 from (map_one C).symm, sub_eq_add_neg, add_assoc, ← map_neg,
      ← map_add]
    norm_num
  have hexp : (X - 1 : ℚ[X]) ^ 4 * (X + C (5 / 7)) =
      (X - C 1) ^ 5 + C (12 / 7 : ℚ) * (X - C 1) ^ 4 := by
    simp only [map_one]
    rw [h57]
    ring
  rw [hexp, map_add,
    show C (12 / 7 : ℚ) * (X - C 1) ^ 4 = (12 / 7 : ℚ) • (X - C 1) ^ 4 from
      (Polynomial.smul_eq_C_mul _).symm,
    map_smul, polarDiffOp_X_sub_C_pow, polarDiffOp_X_sub_C_pow, Polynomial.smul_eq_C_mul, hm5]
  simp only [Nat.cast_ofNat, map_one]
  have h37 : (X + C (3 / 7 : ℚ) : ℚ[X]) = (X - 1) + C (10 / 7 : ℚ) := by
    rw [show (1 : ℚ[X]) = C 1 from (map_one C).symm, sub_eq_add_neg, add_assoc, ← map_neg,
      ← map_add]
    norm_num
  rw [h37]
  have hc1 : C (5 + 1 : ℚ) = (C 6 : ℚ[X]) := by norm_num
  have hc2 : C (12 / 7 : ℚ) * C (4 + 1 : ℚ) = (C (60 / 7 : ℚ) : ℚ[X]) := by
    rw [← map_mul]; norm_num
  have hc3 : C (6 : ℚ) * C (10 / 7 : ℚ) = (C (60 / 7 : ℚ) : ℚ[X]) := by
    rw [← map_mul]; norm_num
  calc
    C (5 + 1 : ℚ) * (X - 1) ^ 5 + C (12 / 7 : ℚ) * (C (4 + 1 : ℚ) * (X - 1) ^ 4)
      = C 6 * (X - 1) ^ 5 + (C (12 / 7 : ℚ) * C (4 + 1 : ℚ)) * (X - 1) ^ 4 := by
          rw [hc1]; ring
    _ = C 6 * (X - 1) ^ 5 + C (60 / 7 : ℚ) * (X - 1) ^ 4 := by rw [hc2]
    _ = C 6 * ((X - 1) ^ 4 * ((X - 1) + C (10 / 7 : ℚ))) := by
          rw [mul_add, mul_add, ← mul_assoc, ← mul_assoc,
            mul_right_comm (C 6) ((X - 1) ^ 4) (C (10 / 7 : ℚ)), hc3]
          ring
    _ = C (5 + 1 : ℚ) * ((X - 1) ^ 4 * ((X - 1) + C (10 / 7 : ℚ))) := by rw [hc1]

/-- **Erratum for Remark after Theorem 3.4**: the paper's formula `(z - 1)^4 (z - 5/7)` has the
wrong sign on `5 / 7`; `polarJacobiPoly ℚ (-4) 1 1 5 ≠ (X - 1) ^ 4 * (X - C (5 / 7))`. -/
theorem remark_thm_3_4_erratum_counterexample :
    polarJacobiPoly ℚ (-4) 1 1 5 ≠ (X - 1) ^ 4 * (X - C (5 / 7)) := by
  intro h
  have hev := congrArg (eval (-(5 / 7 : ℚ))) h
  rw [polarJacobiPoly_neg_four_one_five] at hev
  norm_num at hev

end RemarkAfterTheorem34

section Lemma3Bounds

/-- The maximum distance `Δ_ξ = sup { ‖ξ - x‖ | x ∈ [-1, 1] }` from a pole `ξ : ℂ` to
`[-1, 1]`. -/
def poleMaxDistIcc (ξ : ℂ) : ℝ :=
  sSup ((fun x : ℝ ↦ ‖ξ - (x : ℂ)‖) '' Set.Icc (-1 : ℝ) 1)

/-- Definitional unfolding of `poleMaxDistIcc`. -/
theorem poleMaxDistIcc_def (ξ : ℂ) :
    poleMaxDistIcc ξ = sSup ((fun x : ℝ ↦ ‖ξ - (x : ℂ)‖) '' Set.Icc (-1 : ℝ) 1) := by
  unfold poleMaxDistIcc; rfl

/-- The minimum distance `δ_ξ = inf { ‖ξ - x‖ | x ∈ [-1, 1] }` from a pole `ξ : ℂ` to
`[-1, 1]`. -/
def poleMinDistIcc (ξ : ℂ) : ℝ :=
  sInf ((fun x : ℝ ↦ ‖ξ - (x : ℂ)‖) '' Set.Icc (-1 : ℝ) 1)

/-- Definitional unfolding of `poleMinDistIcc`. -/
theorem poleMinDistIcc_def (ξ : ℂ) :
    poleMinDistIcc ξ = sInf ((fun x : ℝ ↦ ‖ξ - (x : ℂ)‖) '' Set.Icc (-1 : ℝ) 1) := by
  unfold poleMinDistIcc; rfl

private lemma nonempty_dist_Icc (ξ : ℂ) :
    ((fun x : ℝ ↦ ‖ξ - (x : ℂ)‖) '' Set.Icc (-1 : ℝ) 1).Nonempty :=
  ⟨‖ξ - (0 : ℂ)‖, 0, ⟨by norm_num, by norm_num⟩, rfl⟩

private lemma bddAbove_dist_Icc (ξ : ℂ) :
    BddAbove ((fun x : ℝ ↦ ‖ξ - (x : ℂ)‖) '' Set.Icc (-1 : ℝ) 1) := by
  refine ⟨‖ξ‖ + 1, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hx1 : ‖(x : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact abs_le.mpr hx
  calc
    ‖ξ - (x : ℂ)‖ ≤ ‖ξ‖ + ‖(x : ℂ)‖ := norm_sub_le ξ (x : ℂ)
    _ ≤ ‖ξ‖ + 1 := by linarith

private lemma bddBelow_dist_Icc (ξ : ℂ) :
    BddBelow ((fun x : ℝ ↦ ‖ξ - (x : ℂ)‖) '' Set.Icc (-1 : ℝ) 1) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨x, _, rfl⟩
  exact norm_nonneg _

/-- Every `x ∈ [-1, 1]` satisfies `‖ξ - (x : ℂ)‖ ≤ poleMaxDistIcc ξ`. -/
theorem norm_sub_le_poleMaxDistIcc (ξ : ℂ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    ‖ξ - (x : ℂ)‖ ≤ poleMaxDistIcc ξ := by
  rw [poleMaxDistIcc_def]
  exact le_csSup (bddAbove_dist_Icc ξ) ⟨x, hx, rfl⟩

/-- `1 ≤ poleMaxDistIcc ξ` for every `ξ : ℂ`. -/
theorem one_le_poleMaxDistIcc (ξ : ℂ) : 1 ≤ poleMaxDistIcc ξ := by
  have hm1 := norm_sub_le_poleMaxDistIcc ξ (x := -1) ⟨le_rfl, by norm_num⟩
  have hp1 := norm_sub_le_poleMaxDistIcc ξ (x := 1) ⟨by norm_num, le_rfl⟩
  have h2 : (2 : ℝ) ≤ ‖ξ - ((-1 : ℝ) : ℂ)‖ + ‖ξ - ((1 : ℝ) : ℂ)‖ := by
    calc
      (2 : ℝ) = ‖((1 : ℝ) : ℂ) - ((-1 : ℝ) : ℂ)‖ := by norm_num
      _ = ‖(ξ - ((-1 : ℝ) : ℂ)) - (ξ - ((1 : ℝ) : ℂ))‖ := by ring_nf
      _ ≤ ‖ξ - ((-1 : ℝ) : ℂ)‖ + ‖ξ - ((1 : ℝ) : ℂ)‖ := norm_sub_le _ _
  linarith

/-- Every `x ∈ [-1, 1]` satisfies `poleMinDistIcc ξ ≤ ‖ξ - (x : ℂ)‖`. -/
theorem poleMinDistIcc_le_norm_sub (ξ : ℂ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    poleMinDistIcc ξ ≤ ‖ξ - (x : ℂ)‖ := by
  rw [poleMinDistIcc_def]
  exact csInf_le (bddBelow_dist_Icc ξ) ⟨x, hx, rfl⟩

/-- `0 ≤ poleMinDistIcc ξ` for every `ξ : ℂ`. -/
theorem poleMinDistIcc_nonneg (ξ : ℂ) : 0 ≤ poleMinDistIcc ξ := by
  rw [poleMinDistIcc_def]
  refine le_csInf (nonempty_dist_Icc ξ) ?_
  rintro _ ⟨x, _, rfl⟩
  exact norm_nonneg _

private lemma shifted_monicJacobiPoly_setup {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) {ξ z : ℂ}
    {m : ℕ} (hz : (polarJacobiPoly ℂ (α : ℂ) (β : ℂ) ξ (m + 1)).IsRoot z) :
    let P : ℂ[X] := monicJacobiPoly ℂ ((α - 1 : ℝ) : ℂ) ((β - 1 : ℝ) : ℂ) (m + 2)
    P.Monic ∧ P.roots ≠ 0 ∧ P.eval z = P.eval ξ ∧
      ∀ r ∈ P.roots, ∃ x ∈ Set.Icc (-1 : ℝ) 1, r = (x : ℂ) := by
  intro P
  have hreg := reg_shift_of_nonneg hα hβ (Nat.succ_pos m)
  have hreg_m : ∀ j < m + 2,
      (j : ℂ) + ((m + 2 : ℕ) : ℂ) + ((α - 1 : ℝ) : ℂ) + ((β - 1 : ℝ) : ℂ) + 1 ≠ 0 := by
    intro j hj
    convert hreg j hj using 1
    push_cast
    ring
  have hP_mon : P.Monic := monicJacobiPoly_monic _ _ (m + 2) hreg_m
  have hP_deg : P.natDegree = m + 2 := natDegree_monicJacobiPoly _ _ (m + 2) hreg_m
  have hcard : P.roots.card = m + 2 := by
    rw [← (IsAlgClosed.splits P).natDegree_eq_card_roots, hP_deg]
  have hroots_ne : P.roots ≠ 0 := by
    intro h0
    rw [h0, Multiset.card_zero] at hcard
    omega
  have hev_eq : P.eval z = P.eval ξ := by
    have hmul := congrArg (eval z) (polarJacobiPoly_mul_X_sub_C_eq_sub (α : ℂ) (β : ℂ) ξ
      (m + 1) hreg)
    simp only [eval_mul, eval_sub, eval_X, eval_C] at hmul
    rw [hz.eq_zero, mul_zero] at hmul
    have hP_eq : monicJacobiPoly ℂ ((α : ℂ) - 1) ((β : ℂ) - 1) (m + 2) = P := by
      dsimp only [P]
      push_cast
      rfl
    rw [hP_eq] at hmul
    exact sub_eq_zero.mp hmul.symm
  have hroots_Icc : ∀ r ∈ P.roots, ∃ x ∈ Set.Icc (-1 : ℝ) 1, r = (x : ℂ) := fun r hr ↦
    isRoot_monicJacobiPoly_shifted_mem_Icc hα hβ (Or.inl (Nat.succ_ne_zero m))
      ((mem_roots hP_mon.ne_zero).mp hr)
  exact ⟨hP_mon, hroots_ne, hev_eq, hroots_Icc⟩

/-- **Lemma 3(1) (repaired for real `α, β ≥ 0`)**: for `0 ≤ α` and `0 ≤ β`, any `ξ : ℂ`, and
any `n : ℕ`, every complex root `z` of `polarJacobiPoly ℂ (α : ℂ) (β : ℂ) ξ n` satisfies
`‖z‖ ≤ poleMaxDistIcc ξ + 1`. -/
theorem polarJacobiPoly_isRoot_norm_le_poleMaxDistIcc_add_one {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (ξ : ℂ) (n : ℕ) {z : ℂ} (hz : (polarJacobiPoly ℂ (α : ℂ) (β : ℂ) ξ n).IsRoot z) :
    ‖z‖ ≤ poleMaxDistIcc ξ + 1 := by
  cases n with
  | zero =>
    rw [polarJacobiPoly_zero, IsRoot.def, eval_one] at hz
    exact absurd hz one_ne_zero
  | succ m =>
    set P : ℂ[X] := monicJacobiPoly ℂ ((α - 1 : ℝ) : ℂ) ((β - 1 : ℝ) : ℂ) (m + 2)
    obtain ⟨hP_mon, hroots_ne, hev_eq, hroots_Icc⟩ := shifted_monicJacobiPoly_setup hα hβ hz
    by_contra hgt
    push Not at hgt
    have hξ_le : ‖P.eval ξ‖ ≤ poleMaxDistIcc ξ ^ P.roots.card := by
      rw [norm_eval_eq_prod_roots hP_mon]
      refine prod_le_pow_of_nonneg_le ((zero_le_one' ℝ).trans (one_le_poleMaxDistIcc ξ))
        (fun r _ ↦ norm_nonneg _) fun r hr ↦ ?_
      obtain ⟨x, hx, rfl⟩ := hroots_Icc r hr
      exact norm_sub_le_poleMaxDistIcc ξ hx
    have hz_gt : poleMaxDistIcc ξ ^ P.roots.card < ‖P.eval z‖ := by
      rw [norm_eval_eq_prod_roots hP_mon]
      refine prod_lt_prod_of_nonempty hroots_ne (zero_lt_one.trans_le (one_le_poleMaxDistIcc ξ))
        fun r hr ↦ ?_
      obtain ⟨x, hx, rfl⟩ := hroots_Icc r hr
      have hx1 : ‖(x : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs]
        exact abs_le.mpr hx
      have htri : ‖z‖ - ‖(x : ℂ)‖ ≤ ‖z - (x : ℂ)‖ := norm_sub_norm_le z (x : ℂ)
      linarith
    rw [hev_eq] at hz_gt
    exact hz_gt.not_ge hξ_le

/-- **Erratum for Lemma 3(1)**: for non-real complex parameters with `-1 < α.re` and `-1 < β.re`,
the bound `‖z‖ ≤ poleMaxDistIcc ξ + 1` can fail: at `n = 1`, `α = 2 * I`, `β = -2 * I`, and
`ξ = 0`, `poleMaxDistIcc 0 = 1`, whereas `polarJacobiPoly ℂ (2 * I) (-2 * I) 0 1` has root
`-4 * I` of norm `4 > poleMaxDistIcc 0 + 1`. -/
theorem lem_3_part1_erratum_counterexample :
    (-1 : ℝ) < (2 * Complex.I).re ∧ (-1 : ℝ) < (-2 * Complex.I).re ∧
      poleMaxDistIcc 0 = 1 ∧
      (polarJacobiPoly ℂ (2 * Complex.I) (-2 * Complex.I) 0 1).IsRoot (-4 * Complex.I) ∧
      poleMaxDistIcc 0 + 1 < ‖(-4 * Complex.I)‖ := by
  have hmax : poleMaxDistIcc 0 = 1 := by
    refine le_antisymm ?_ (one_le_poleMaxDistIcc 0)
    rw [poleMaxDistIcc_def]
    refine csSup_le (nonempty_dist_Icc 0) ?_
    rintro _ ⟨x, hx, rfl⟩
    dsimp only
    rw [zero_sub, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    exact abs_le.mpr hx
  have hce := thm_5_erratum_counterexample
  have hnorm : ‖(-4 * Complex.I : ℂ)‖ = 4 := by
    rw [norm_mul, show (-4 : ℂ) = ((-4 : ℝ) : ℂ) by norm_num, Complex.norm_real, Complex.norm_I,
      mul_one]
    norm_num
  refine ⟨hce.1, hce.2.1, hmax, hce.2.2.2.1, ?_⟩
  rw [hmax, hnorm]
  norm_num

/-- **Erratum for Lemma 3(2)**: even for positive integer parameters `α = 1`, `β = 7`, with
`ξ = 21 / 10`, `n = 1`, and `a = 21 / 20`, we have `1 < a` and `a < poleMinDistIcc ξ = 11 / 10`,
yet `polarJacobiPoly ℂ 1 7 (21 / 10) 1 = X + C (9 / 10)` has root `z = -9 / 10` satisfying
`‖z + 1‖ + ‖z - 1‖ = 2 ≤ 2 * a`. -/
theorem lem_3_part2_erratum_counterexample :
    let ξ : ℂ := 21 / 10
    let a : ℝ := 21 / 20
    (0 : ℝ) ≤ 1 ∧ (0 : ℝ) ≤ 7 ∧ 1 < a ∧ a < poleMinDistIcc ξ ∧
      polarJacobiPoly ℂ 1 7 ξ 1 = X + C (9 / 10) ∧
      (polarJacobiPoly ℂ 1 7 ξ 1).IsRoot (-9 / 10) ∧
      ‖(-9 / 10 : ℂ) + 1‖ + ‖(-9 / 10 : ℂ) - 1‖ ≤ 2 * a := by
  intro ξ a
  have hmin : (11 / 10 : ℝ) ≤ poleMinDistIcc ξ := by
    rw [poleMinDistIcc_def]
    refine le_csInf (nonempty_dist_Icc ξ) ?_
    rintro _ ⟨x, hx, rfl⟩
    have hξx : ξ - (x : ℂ) = (((21 / 10 - x : ℝ) : ℂ)) := by
      dsimp only [ξ]
      push_cast
      ring
    dsimp only
    rw [hξx, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [hx.2])]
    linarith [hx.2]
  have hpol : polarJacobiPoly ℂ 1 7 ξ 1 = X + C (9 / 10) := by
    rw [polarJacobiPoly_one 1 7 ξ (by norm_num)]
    congr 2
    dsimp only [ξ]
    norm_num
  have hroot : (polarJacobiPoly ℂ 1 7 ξ 1).IsRoot (-9 / 10) := by
    rw [hpol, IsRoot.def]
    simp
    norm_num
  have hellipse : ‖(-9 / 10 : ℂ) + 1‖ + ‖(-9 / 10 : ℂ) - 1‖ ≤ 2 * a := by
    have h1 : (-9 / 10 : ℂ) + 1 = ((1 / 10 : ℝ) : ℂ) := by norm_num
    have h2 : (-9 / 10 : ℂ) - 1 = ((-19 / 10 : ℝ) : ℂ) := by norm_num
    rw [h1, h2, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    dsimp only [a]
    norm_num
  exact ⟨by norm_num, by norm_num, by dsimp [a]; norm_num, by dsimp [a]; linarith, hpol, hroot,
    hellipse⟩

private lemma norm_sub_mul_norm_add_le_of_sum_norm_le {z : ℂ} {a : ℝ}
    (hz : ‖z + 1‖ + ‖z - 1‖ ≤ 2 * a) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    ‖z - (x : ℂ)‖ * ‖z + (x : ℂ)‖ ≤ a ^ 2 := by
  set A : ℝ := (‖z + 1‖ + ‖z - 1‖) / 2
  have hA_one : 1 ≤ A := by
    have h2 : (2 : ℝ) ≤ ‖z + 1‖ + ‖z - 1‖ := by
      calc
        (2 : ℝ) = ‖(2 : ℂ)‖ := by norm_num
        _ = ‖(z + 1) - (z - 1)‖ := by ring_nf
        _ ≤ ‖z + 1‖ + ‖z - 1‖ := norm_sub_le _ _
    dsimp only [A]
    linarith
  have hAa : A ≤ a := by dsimp only [A]; linarith
  obtain ⟨w, hw1, hJw⟩ := Complex.exists_one_le_norm_joukowsky_eq z
  set r : ℝ := ‖w‖
  have hr_pos : 0 < r := zero_lt_one.trans_le hw1
  have hw_ne : w ≠ 0 := norm_pos_iff.mp hr_pos
  have hsum : r + r⁻¹ = 2 * A := by
    dsimp only [r, A]
    rw [Complex.norm_add_norm_inv_eq_of_joukowsky_eq hw_ne hJw]
    ring
  have hA_eq : A = (r + r⁻¹) / 2 := by linarith
  set B : ℝ := (r - r⁻¹) / 2
  have hB_sq : B ^ 2 = A ^ 2 - 1 := by
    rw [hA_eq]
    dsimp only [B]
    field_simp [hr_pos.ne']
    ring
  have hz_eq : z = (w + w⁻¹) / 2 := by rw [← hJw, Complex.joukowsky_def]
  have hnsq : Complex.normSq w = r ^ 2 := Complex.normSq_eq_norm_sq w
  have hre_im : w.re ^ 2 + w.im ^ 2 = r ^ 2 := by
    simpa [Complex.normSq_apply, sq] using hnsq
  have hz_re : z.re = (w.re / r) * A := by
    rw [hz_eq, Complex.div_ofNat_re, Complex.add_re, Complex.inv_re, hnsq, hA_eq]
    field_simp [hr_pos.ne']
  have hz_im : z.im = (w.im / r) * B := by
    rw [hz_eq, Complex.div_ofNat_im, Complex.add_im, Complex.inv_im, hnsq]
    dsimp only [B]
    field_simp [hr_pos.ne']
    ring
  set c : ℝ := (w.re / r) ^ 2
  have hc_nonneg : 0 ≤ c := sq_nonneg _
  have him_sq : (w.im / r) ^ 2 = 1 - c := by
    dsimp only [c]
    field_simp [hr_pos.ne']
    linear_combination hre_im
  have hc_le : c ≤ 1 := by linarith [sq_nonneg (w.im / r)]
  set u : ℝ := x ^ 2
  have hu_nonneg : 0 ≤ u := sq_nonneg x
  have hu_le : u ≤ 1 := by dsimp only [u]; nlinarith [hx.1, hx.2]
  have hz_re_sq : z.re ^ 2 = c * A ^ 2 := by rw [hz_re, mul_pow]
  have hz_im_sq : z.im ^ 2 = (1 - c) * (A ^ 2 - 1) := by
    rw [hz_im, mul_pow, him_sq, hB_sq]
  have hprod_sq : (‖z - (x : ℂ)‖ * ‖z + (x : ℂ)‖) ^ 2 =
      (A ^ 2 - 1 + u + c) ^ 2 - 4 * A ^ 2 * u * c := by
    have hnorm : (‖z - (x : ℂ)‖ * ‖z + (x : ℂ)‖) ^ 2 =
        Complex.normSq (z ^ 2 - ((u : ℝ) : ℂ)) := by
      rw [← norm_mul, ← Complex.normSq_eq_norm_sq]
      congr 1
      dsimp only [u]
      push_cast
      ring
    rw [hnorm, Complex.normSq_apply]
    have hre_diff : (z ^ 2 - ((u : ℝ) : ℂ)).re = z.re ^ 2 - z.im ^ 2 - u := by
      simp [sq, Complex.mul_re]
    have him_diff : (z ^ 2 - ((u : ℝ) : ℂ)).im = 2 * z.re * z.im := by
      simp [sq, Complex.mul_im]
      ring
    rw [hre_diff, him_diff]
    calc
      (z.re ^ 2 - z.im ^ 2 - u) * (z.re ^ 2 - z.im ^ 2 - u) +
          (2 * z.re * z.im) * (2 * z.re * z.im)
        = (z.re ^ 2 + z.im ^ 2 + u) ^ 2 - 4 * u * z.re ^ 2 := by ring
      _ = (A ^ 2 - 1 + u + c) ^ 2 - 4 * A ^ 2 * u * c := by
          rw [hz_re_sq, hz_im_sq]
          ring
  have hdiff : A ^ 4 - (‖z - (x : ℂ)‖ * ‖z + (x : ℂ)‖) ^ 2 =
      2 * (A ^ 2 - 1) * ((1 - u) * (1 - c) + u * c) + (1 - (u - c) ^ 2) := by
    rw [hprod_sq]
    ring
  have hrhs_nn : 0 ≤ 2 * (A ^ 2 - 1) * ((1 - u) * (1 - c) + u * c) + (1 - (u - c) ^ 2) := by
    have hA2 : 0 ≤ A ^ 2 - 1 := by nlinarith [hA_one]
    have hmix : 0 ≤ (1 - u) * (1 - c) + u * c :=
      add_nonneg (mul_nonneg (sub_nonneg.mpr hu_le) (sub_nonneg.mpr hc_le))
        (mul_nonneg hu_nonneg hc_nonneg)
    have huc : 0 ≤ 1 - (u - c) ^ 2 := by
      rw [show 1 - (u - c) ^ 2 = (1 - (u - c)) * (1 + (u - c)) by ring]
      exact mul_nonneg (by linarith) (by linarith)
    exact add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hA2) hmix) huc
  have hsq_le : (‖z - (x : ℂ)‖ * ‖z + (x : ℂ)‖) ^ 2 ≤ (a ^ 2) ^ 2 := by
    have hA4 : A ^ 4 ≤ a ^ 4 := pow_le_pow_left₀ (by linarith) hAa 4
    linarith [show a ^ 4 = (a ^ 2) ^ 2 by ring]
  have habs := sq_le_sq.mp hsq_le
  rwa [abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)), abs_of_nonneg (sq_nonneg a)]
    at habs

private lemma rootMultiplicity_le_one_of_two_mul_lt_ellipse {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    {ξ : ℂ} {a : ℝ} (ha1 : 1 < a) (n : ℕ) {ω : ℂ} (hout : 2 * a < ‖ω + 1‖ + ‖ω - 1‖) :
    (polarJacobiPoly ℂ (α : ℂ) (β : ℂ) ξ n).rootMultiplicity ω ≤ 1 := by
  by_contra hmult
  push Not at hmult
  have hmult2 : 2 ≤ (polarJacobiPoly ℂ (α : ℂ) (β : ℂ) ξ n).rootMultiplicity ω := by omega
  obtain ⟨r, hr, rfl⟩ := polarJacobiPoly_multiple_root_mem_Ioo (by linarith : (-1 : ℝ) < α)
    (by linarith : (-1 : ℝ) < β) hmult2
  have h1 : (r : ℂ) + 1 = ((r + 1 : ℝ) : ℂ) := by push_cast; rfl
  have h2 : (r : ℂ) - 1 = ((r - 1 : ℝ) : ℂ) := by push_cast; rfl
  rw [h1, h2, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (by linarith [hr.1]), abs_of_neg (by linarith [hr.2])] at hout
  linarith

/-- **Lemma 3(2) (sharp repair in the symmetric case `α = β ≥ 0`)**: for `0 ≤ α`, `ξ : ℂ`,
`1 < a` with `a < poleMinDistIcc ξ`, and `n : ℕ`, every complex root `ω` of
`polarJacobiPoly ℂ (α : ℂ) (α : ℂ) ξ n` is simple and lies strictly outside the closed ellipse
`{z : ‖z + 1‖ + ‖z - 1‖ ≤ 2 * a}`. -/
theorem polarJacobiPoly_isRoot_exterior_ellipse_symm {α : ℝ} (hα : 0 ≤ α) {ξ : ℂ} {a : ℝ}
    (ha1 : 1 < a) (ha_lt : a < poleMinDistIcc ξ) (n : ℕ) {ω : ℂ}
    (hω : (polarJacobiPoly ℂ (α : ℂ) (α : ℂ) ξ n).IsRoot ω) :
    (polarJacobiPoly ℂ (α : ℂ) (α : ℂ) ξ n).rootMultiplicity ω ≤ 1 ∧
      2 * a < ‖ω + 1‖ + ‖ω - 1‖ := by
  have hout : 2 * a < ‖ω + 1‖ + ‖ω - 1‖ := by
    cases n with
    | zero =>
      rw [polarJacobiPoly_zero, IsRoot.def, eval_one] at hω
      exact absurd hω one_ne_zero
    | succ m =>
      set P : ℂ[X] := monicJacobiPoly ℂ ((α - 1 : ℝ) : ℂ) ((α - 1 : ℝ) : ℂ) (m + 2)
      obtain ⟨hP_mon, hroots_ne, hev_eq, hroots_Icc⟩ := shifted_monicJacobiPoly_setup hα hα hω
      by_contra hle
      push Not at hle
      have hneg_norm : ‖P.eval (-ω)‖ = ‖P.eval ω‖ := by
        dsimp only [P]
        rw [monicJacobiPoly_eval_neg, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      have hsq_le : ‖P.eval ω‖ ^ 2 ≤ (a ^ P.roots.card) ^ 2 := by
        calc
          ‖P.eval ω‖ ^ 2 = ‖P.eval ω‖ * ‖P.eval (-ω)‖ := by rw [hneg_norm, sq]
          _ = (P.roots.map fun r ↦ ‖ω - r‖).prod * (P.roots.map fun r ↦ ‖ω + r‖).prod := by
              rw [norm_eval_eq_prod_roots hP_mon ω, norm_eval_eq_prod_roots hP_mon (-ω)]
              refine congrArg (_ * ·)
                (congrArg Multiset.prod (Multiset.map_congr rfl fun r _ ↦ ?_))
              rw [show -ω - r = -(ω + r) by ring, norm_neg]
          _ = (P.roots.map fun r ↦ ‖ω - r‖ * ‖ω + r‖).prod :=
              multiset_map_prod_mul P.roots (fun r ↦ ‖ω - r‖) (fun r ↦ ‖ω + r‖)
          _ ≤ (a ^ 2) ^ P.roots.card := by
              refine prod_le_pow_of_nonneg_le (sq_nonneg a)
                (fun r _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun r hr ↦ ?_
              obtain ⟨x, hx, rfl⟩ := hroots_Icc r hr
              exact norm_sub_mul_norm_add_le_of_sum_norm_le hle hx
          _ = (a ^ P.roots.card) ^ 2 := by rw [← pow_mul, ← pow_mul, mul_comm]
      have hω_le : ‖P.eval ω‖ ≤ a ^ P.roots.card := by
        have habs := sq_le_sq.mp hsq_le
        rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (pow_nonneg (zero_le_one.trans ha1.le) _)]
          at habs
      have hξ_gt : a ^ P.roots.card < ‖P.eval ξ‖ := by
        rw [norm_eval_eq_prod_roots hP_mon]
        refine prod_lt_prod_of_nonempty hroots_ne (zero_lt_one.trans ha1) fun r hr ↦ ?_
        obtain ⟨x, hx, rfl⟩ := hroots_Icc r hr
        exact ha_lt.trans_le (poleMinDistIcc_le_norm_sub ξ hx)
      rw [hev_eq] at hω_le
      exact hξ_gt.not_ge hω_le
  exact ⟨rootMultiplicity_le_one_of_two_mul_lt_ellipse hα hα ha1 n hout, hout⟩

/-- **Lemma 3(2) (sharp repair for general `0 ≤ α`, `0 ≤ β`)**: if `1 < a` and
`a + 1 < poleMinDistIcc ξ`, then every complex root `ω` of `polarJacobiPoly ℂ (α : ℂ) (β : ℂ) ξ n`
is simple and satisfies `2 * a < ‖ω + 1‖ + ‖ω - 1‖`. -/
theorem polarJacobiPoly_isRoot_exterior_ellipse_general {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    {ξ : ℂ} {a : ℝ} (ha1 : 1 < a) (ha_lt : a + 1 < poleMinDistIcc ξ) (n : ℕ) {ω : ℂ}
    (hω : (polarJacobiPoly ℂ (α : ℂ) (β : ℂ) ξ n).IsRoot ω) :
    (polarJacobiPoly ℂ (α : ℂ) (β : ℂ) ξ n).rootMultiplicity ω ≤ 1 ∧
      2 * a < ‖ω + 1‖ + ‖ω - 1‖ := by
  have hout : 2 * a < ‖ω + 1‖ + ‖ω - 1‖ := by
    cases n with
    | zero =>
      rw [polarJacobiPoly_zero, IsRoot.def, eval_one] at hω
      exact absurd hω one_ne_zero
    | succ m =>
      set P : ℂ[X] := monicJacobiPoly ℂ ((α - 1 : ℝ) : ℂ) ((β - 1 : ℝ) : ℂ) (m + 2)
      obtain ⟨hP_mon, hroots_ne, hev_eq, hroots_Icc⟩ := shifted_monicJacobiPoly_setup hα hβ hω
      by_contra hle
      push Not at hle
      have hω_le_a : ‖ω‖ ≤ a := by
        have h2 : 2 * ‖ω‖ ≤ ‖ω + 1‖ + ‖ω - 1‖ := by
          calc
            2 * ‖ω‖ = ‖2 * ω‖ := by rw [norm_mul, Complex.norm_ofNat]
            _ = ‖(ω + 1) + (ω - 1)‖ := by ring_nf
            _ ≤ ‖ω + 1‖ + ‖ω - 1‖ := norm_add_le _ _
        linarith
      have hω_eval : ‖P.eval ω‖ ≤ (a + 1) ^ P.roots.card := by
        rw [norm_eval_eq_prod_roots hP_mon]
        refine prod_le_pow_of_nonneg_le (by linarith) (fun r _ ↦ norm_nonneg _) fun r hr ↦ ?_
        obtain ⟨x, hx, rfl⟩ := hroots_Icc r hr
        have hx1 : ‖(x : ℂ)‖ ≤ 1 := by
          rw [Complex.norm_real, Real.norm_eq_abs]
          exact abs_le.mpr hx
        calc
          ‖ω - (x : ℂ)‖ ≤ ‖ω‖ + ‖(x : ℂ)‖ := norm_sub_le ω (x : ℂ)
          _ ≤ a + 1 := add_le_add hω_le_a hx1
      have hξ_gt : (a + 1) ^ P.roots.card < ‖P.eval ξ‖ := by
        rw [norm_eval_eq_prod_roots hP_mon]
        refine prod_lt_prod_of_nonempty hroots_ne (by linarith) fun r hr ↦ ?_
        obtain ⟨x, hx, rfl⟩ := hroots_Icc r hr
        exact ha_lt.trans_le (poleMinDistIcc_le_norm_sub ξ hx)
      rw [hev_eq] at hω_eval
      exact hξ_gt.not_ge hω_eval
  exact ⟨rootMultiplicity_le_one_of_two_mul_lt_ellipse hα hβ ha1 n hout, hout⟩

/-- **Lemma 3(2) (corollary under `2 * a < poleMinDistIcc ξ`)**: for `0 ≤ α`, `0 ≤ β`, and
`1 < a` with `2 * a < poleMinDistIcc ξ`, every complex root `ω` of
`polarJacobiPoly ℂ (α : ℂ) (β : ℂ) ξ n` is simple and satisfies `2 * a < ‖ω + 1‖ + ‖ω - 1‖`. -/
theorem polarJacobiPoly_isRoot_exterior_ellipse_of_two_mul_lt {α β : ℝ} (hα : 0 ≤ α)
    (hβ : 0 ≤ β) {ξ : ℂ} {a : ℝ} (ha1 : 1 < a) (ha_lt : 2 * a < poleMinDistIcc ξ) (n : ℕ)
    {ω : ℂ} (hω : (polarJacobiPoly ℂ (α : ℂ) (β : ℂ) ξ n).IsRoot ω) :
    (polarJacobiPoly ℂ (α : ℂ) (β : ℂ) ξ n).rootMultiplicity ω ≤ 1 ∧
      2 * a < ‖ω + 1‖ + ‖ω - 1‖ :=
  polarJacobiPoly_isRoot_exterior_ellipse_general hα hβ ha1 (by linarith) n hω

end Lemma3Bounds

end Papers.arxiv_2409_04502

end
