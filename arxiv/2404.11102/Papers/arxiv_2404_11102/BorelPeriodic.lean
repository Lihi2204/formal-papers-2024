module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Molla Basir Ahamed, Sanju Mandal,
   "Existence of Solutions to Systems of General Quadratic Functional Equations in
   $\mathbb{C}^n$", arXiv:2404.11102, https://arxiv.org/abs/2404.11102. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_11102.FermatFactorization

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Multivariate Borel Independence and Shift-Periodic Polynomials

This module develops, under standard Lean axioms, the polynomial-exponential Borel linear
independence theory and the algebraic structure of shift-difference and shift-periodic multivariate
polynomials in $\mathbb{C}^n$ (`Fin n → ℂ`) required for classifying finite-order transcendental
entire solutions to systems of general quadratic functional equations:

* Multivariate Borel linear independence (`eq_zero_of_sum_mvPolynomial_mul_exp_eq_zero`) for sums
  $\sum_{i \in s} P_i(z) e^{Q_i(z)} = 0$ whose phase differences $Q_i - Q_j$ are non-constant,
  proved by common-direction homogeneous slicing to one complex variable.
* The polynomial-exponential unit-sum dichotomy (`unit_sum_exp_mvPolynomial_dichotomy`), constant
  product-exponential rigidity (`eq_C_of_mvPolynomial_mul_exp_eq_const`), and finite-order
  transcendence of non-degenerate trigonometric compositions with non-constant multivariate
  polynomials (`isFiniteOrderTranscendentalEntire_cos_sin_of_not_const`).
* Structure of `c`-shift-periodic multivariate polynomials (`IsShiftPeriodicPoly`), constant-sum
  shift rigidity (`eq_C_of_eval_shift_two_add_eq_const`), linear-plus-periodic decompositions for
  constant-difference polynomials (`exists_linear_add_periodic_of_eval_shift_two_sub_eq_const`,
  `exists_linear_firstCoord_add_periodic_of_eval_shift_two_sub_eq_const`,
  `exists_linear_add_periodic_firstPartial_zero_of_eval_shift_two_sub_eq_const`), univariate
  factorization in $\mathbb{C}^2$ (`exists_univariate_of_isShiftPeriodicPoly_dim2`), and
  three-variable counterexamples (`obs_c3_not_single_linear_form`,
  `obs_c3_general_not_single_linear_form`, `not_exists_four_univariate_linear_of_c3_periodic`).

## Main declarations

All declarations below live in `namespace Papers.«arxiv-2404.11102»`:

* `eq_zero_of_sum_mvPolynomial_mul_exp_eq_zero`, `unit_sum_exp_mvPolynomial_dichotomy`,
  `eq_C_of_mvPolynomial_mul_exp_eq_const`,
  `isFiniteOrderTranscendentalEntire_cos_sin_of_not_const`
* `IsShiftPeriodicPoly`, `isShiftPeriodicPoly_of_sum_comp_orthog`,
  `eq_C_of_eval_shift_two_add_eq_const`,
  `exists_linear_add_periodic_of_eval_shift_two_sub_eq_const`,
  `exists_linear_firstCoord_add_periodic_of_eval_shift_two_sub_eq_const`,
  `exists_linear_add_periodic_firstPartial_zero_of_eval_shift_two_sub_eq_const`,
  `exists_univariate_of_isShiftPeriodicPoly_dim2`
* `obs_c3_not_single_linear_form`, `obs_c3_general_not_single_linear_form`,
  `not_exists_four_univariate_linear_of_c3_periodic`

## Source correspondence

In `arXiv:2404.11102`:
* Subsection 1.4 (lines 398--408): `obs_c3_general_not_single_linear_form`,
  `obs_c3_not_single_linear_form`.
* Section 2 (lines 512--518, Lemma C): `eq_zero_of_sum_mvPolynomial_mul_exp_eq_zero`,
  `unit_sum_exp_mvPolynomial_dichotomy`, `eq_C_of_mvPolynomial_mul_exp_eq_const`,
  `isFiniteOrderTranscendentalEntire_cos_sin_of_not_const`.
* Section 3, Equation (3.1) and shift-difference polynomial decompositions (lines 521--526,
  610--660, 1105--1180): `IsShiftPeriodicPoly`, `isShiftPeriodicPoly_of_sum_comp_orthog`,
  `eq_C_of_eval_shift_two_add_eq_const`,
  `exists_linear_add_periodic_of_eval_shift_two_sub_eq_const`,
  `exists_linear_firstCoord_add_periodic_of_eval_shift_two_sub_eq_const`,
  `exists_linear_add_periodic_firstPartial_zero_of_eval_shift_two_sub_eq_const`,
  `exists_univariate_of_isShiftPeriodicPoly_dim2`,
  `not_exists_four_univariate_linear_of_c3_periodic`.
-/

public section

open Function Set

namespace Papers.arxiv_2404_11102

/-! ### Multivariate Borel Independence and Unit-Sum Dichotomy -/

private lemma univariate_borel_poly_exp {ι : Type*} (s : Finset ι) (a : ι → Polynomial ℂ)
    (q : ι → Polynomial ℂ) (hq : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ¬ ∃ c : ℂ, q i - q j = Polynomial.C c)
    (hsum : ∀ t : ℂ, ∑ i ∈ s, (a i).eval t * Complex.exp ((q i).eval t) = 0) :
    ∀ i ∈ s, a i = 0 := by
  classical
  have hmain : ∀ m : ℕ, ∀ (s : Finset ι) (a : ι → Polynomial ℂ) (q : ι → Polynomial ℂ),
      s.card = m → (∀ i ∈ s, a i ≠ 0) →
      (∀ i ∈ s, ∀ j ∈ s, i ≠ j → ¬ ∃ c : ℂ, q i - q j = Polynomial.C c) →
      (∀ t : ℂ, ∑ i ∈ s, (a i).eval t * Complex.exp ((q i).eval t) = 0) → s = ∅ := by
    intro m
    induction m with
    | zero => intro s _ _ hc _ _ _; exact Finset.card_eq_zero.mp hc
    | succ m ih =>
      intro s a q hc ha_nz hq_nc hsum_t
      exfalso
      have hcard_pos : 0 < s.card := by omega
      obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp hcard_pos
      let s' := s.erase i₀
      have hcard' : s'.card = m := by rw [Finset.card_erase_of_mem hi₀, hc]; rfl
      by_cases hm0 : m = 0
      · have hs_single : s = {i₀} := by
          ext j; simp only [Finset.mem_singleton]
          refine ⟨fun hj ↦ by_contra fun hji ↦ ?_, fun h ↦ h ▸ hi₀⟩
          exact Finset.notMem_empty j
            (Finset.card_eq_zero.mp (hcard'.trans hm0) ▸ Finset.mem_erase.mpr ⟨hji, hj⟩)
        have ha_eval : ∀ t : ℂ, (a i₀).eval t = 0 := fun t ↦ by
          have ht := hsum_t t
          rw [hs_single, Finset.sum_singleton] at ht
          exact (mul_eq_zero.mp ht).resolve_right (Complex.exp_ne_zero _)
        exact ha_nz i₀ hi₀ (Polynomial.funext fun t ↦ by simpa using ha_eval t)
      let step (f r : Polynomial ℂ) : Polynomial ℂ :=
        Polynomial.derivative f + f * Polynomial.derivative r
      have hstep_nz {f r : Polynomial ℂ} (hf : f ≠ 0) (hr : r.natDegree ≠ 0) : step f r ≠ 0 := by
        have hr_der : Polynomial.derivative r ≠ 0 := Polynomial.derivative_ne_zero.mpr hr
        rcases Nat.eq_zero_or_pos f.natDegree with hf0 | hfp
        · dsimp only [step]
          rw [Polynomial.derivative_eq_zero.mpr hf0, zero_add]
          exact mul_ne_zero hf hr_der
        · have hlt : (Polynomial.derivative f).natDegree <
              (f * Polynomial.derivative r).natDegree := by
            rw [Polynomial.natDegree_mul hf hr_der]
            have hder_lt : (Polynomial.derivative f).natDegree < f.natDegree := by
              rw [Polynomial.natDegree_derivative]; omega
            exact lt_of_lt_of_le hder_lt (Nat.le_add_right _ _)
          exact fun h0 ↦ hlt.ne (by rw [eq_neg_of_add_eq_zero_left h0, Polynomial.natDegree_neg])
      let B : ℕ → ι → Polynomial ℂ := fun k i ↦
        Nat.iterate (fun f ↦ step f (q i - q i₀)) k (a i)
      have hB_iter : ∀ k : ℕ, (∀ i ∈ s', B k i ≠ 0) ∧
          (∀ t : ℂ, (Polynomial.derivative^[k] (a i₀)).eval t +
            ∑ i ∈ s', (B k i).eval t * Complex.exp ((q i - q i₀).eval t) = 0) := by
        intro k
        induction k with
        | zero =>
          refine ⟨fun i hi ↦ ha_nz i (Finset.mem_of_mem_erase hi), fun t ↦ ?_⟩
          have hz := congr_arg (· * Complex.exp (-(q i₀).eval t)) (hsum_t t)
          simp only [zero_mul, ← Finset.add_sum_erase _ _ hi₀] at hz
          rw [add_mul, Finset.sum_mul] at hz
          have h1 : (a i₀).eval t * Complex.exp ((q i₀).eval t) *
              Complex.exp (-(q i₀).eval t) = (a i₀).eval t := by
            rw [mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
          have h2 : ∀ i ∈ s', (a i).eval t * Complex.exp ((q i).eval t) *
              Complex.exp (-(q i₀).eval t) =
              (a i).eval t * Complex.exp ((q i - q i₀).eval t) := fun i _ ↦ by
            rw [mul_assoc, ← Complex.exp_add, Polynomial.eval_sub, sub_eq_add_neg]
          rw [h1, Finset.sum_congr rfl h2] at hz
          exact hz
        | succ k ihk =>
          have hsucc (i : ι) : B (k + 1) i = step (B k i) (q i - q i₀) :=
            Function.iterate_succ_apply' (fun f ↦ step f (q i - q i₀)) k (a i)
          refine ⟨fun i hi ↦ ?_, fun t ↦ ?_⟩
          · rw [hsucc i]
            exact hstep_nz (ihk.1 i hi) fun h0 ↦ hq_nc i (Finset.mem_of_mem_erase hi) i₀ hi₀
              (Finset.mem_erase.mp hi).1 ⟨_, Polynomial.eq_C_of_natDegree_eq_zero h0⟩
          · let G : ℂ → ℂ := fun z ↦ (Polynomial.derivative^[k] (a i₀)).eval z +
              ∑ i ∈ s', (B k i).eval z * Complex.exp ((q i - q i₀).eval z)
            have hsum_deriv : HasDerivAt
                (fun z ↦ ∑ i ∈ s', (B k i).eval z * Complex.exp ((q i - q i₀).eval z))
                (∑ i ∈ s', (B (k + 1) i).eval t * Complex.exp ((q i - q i₀).eval t)) t := by
              have hterm (i : ι) (_ : i ∈ s') : HasDerivAt
                  (fun z ↦ (B k i).eval z * Complex.exp ((q i - q i₀).eval z))
                  ((B (k + 1) i).eval t * Complex.exp ((q i - q i₀).eval t)) t := by
                rw [hsucc i]
                convert (Polynomial.hasDerivAt (B k i) t).mul
                  ((Polynomial.hasDerivAt (q i - q i₀) t).cexp) using 1
                simp [step]; ring
              exact HasDerivAt.fun_sum hterm
            have hGd : HasDerivAt G
                ((Polynomial.derivative^[k + 1] (a i₀)).eval t +
                  ∑ i ∈ s', (B (k + 1) i).eval t * Complex.exp ((q i - q i₀).eval t)) t := by
              rw [Function.iterate_succ_apply']
              exact (Polynomial.hasDerivAt (Polynomial.derivative^[k] (a i₀)) t).add hsum_deriv
            have hG0 : G = fun _ ↦ 0 := funext ihk.2
            have hGd0 : HasDerivAt G 0 t := by rw [hG0]; exact hasDerivAt_const t (0 : ℂ)
            exact hGd.unique hGd0
      let N : ℕ := (a i₀).natDegree + 1
      obtain ⟨hBN_nz, hBN_sum⟩ := hB_iter N
      have hderN : Polynomial.derivative^[N] (a i₀) = 0 :=
        Polynomial.iterate_derivative_eq_zero (Nat.lt_succ_self _)
      have hsum' : ∀ t : ℂ, ∑ i ∈ s', (B N i).eval t * Complex.exp ((q i - q i₀).eval t) = 0 :=
        fun t ↦ by simpa [hderN] using hBN_sum t
      have hq' : ∀ i ∈ s', ∀ j ∈ s', i ≠ j →
          ¬ ∃ c : ℂ, (q i - q i₀) - (q j - q i₀) = Polynomial.C c := fun i hi j hj hij ↦ by
        rw [sub_sub_sub_cancel_right]
        exact hq_nc i (Finset.mem_of_mem_erase hi) j (Finset.mem_of_mem_erase hj) hij
      have hemp := ih s' (B N) (fun i ↦ q i - q i₀) hcard' hBN_nz hq' hsum'
      exact hm0 (hcard'.symm.trans (hemp ▸ Finset.card_empty))
  let s_nz := s.filter fun i ↦ a i ≠ 0
  have hsum_nz : ∀ t : ℂ, ∑ i ∈ s_nz, (a i).eval t * Complex.exp ((q i).eval t) = 0 := fun t ↦ by
    rw [← hsum t]
    exact Finset.sum_subset (Finset.filter_subset _ s) fun i hi hni ↦ by
      have ha0 : a i = 0 := by_contra fun h ↦ hni (Finset.mem_filter.mpr ⟨hi, h⟩)
      simp [ha0]
  have hemp := hmain s_nz.card s_nz a q rfl (fun i hi ↦ (Finset.mem_filter.mp hi).2)
    (fun i hi j hj ↦ hq i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1) hsum_nz
  intro i hi
  by_contra hnz
  exact Finset.notMem_empty i (hemp ▸ Finset.mem_filter.mpr ⟨hi, hnz⟩)

private lemma exists_common_direction_nonconst_slices {n : ℕ} {T : Type*} (t_set : Finset T)
    (F : T → MvPolynomial (Fin n) ℂ) (hnc : ∀ τ ∈ t_set, ¬ ∃ c : ℂ, F τ = MvPolynomial.C c) :
    ∃ v : Fin n → ℂ, ∀ τ ∈ t_set, ¬ ∃ c : ℂ,
      MvPolynomial.aeval (fun j ↦ Polynomial.C (v j) * Polynomial.X) (F τ) = Polynomial.C c := by
  classical
  have hhom_exists (τ : T) (hτ : τ ∈ t_set) :
      ∃ k : ℕ, 0 < k ∧ MvPolynomial.homogeneousComponent k (F τ) ≠ 0 := by
    have hdiff : F τ - MvPolynomial.C ((F τ).coeff 0) ≠ 0 := fun h0 ↦
      hnc τ hτ ⟨(F τ).coeff 0, sub_eq_zero.mp h0⟩
    obtain ⟨m, hm_supp⟩ := MvPolynomial.support_nonempty.mpr hdiff
    have hm_ne0 : m ≠ 0 := fun hm0 ↦ by
      rw [hm0] at hm_supp
      exact (MvPolynomial.mem_support_iff.mp hm_supp) (by simp [MvPolynomial.coeff_C])
    refine ⟨m.degree, ?_, fun h0 ↦ ?_⟩
    · obtain ⟨j, hj⟩ := Finsupp.support_nonempty_iff.mpr hm_ne0
      rw [Finsupp.degree_eq_sum]
      have hpos : 0 < m j := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj)
      have hle : m j ≤ ∑ i, m i :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
      exact lt_of_lt_of_le hpos hle
    · have hcoeff0 : (MvPolynomial.homogeneousComponent m.degree (F τ)).coeff m = 0 := by
        simp [h0]
      rw [MvPolynomial.coeff_homogeneousComponent, ite_eq_left rfl] at hcoeff0
      have hcoeff_diff : (F τ - MvPolynomial.C ((F τ).coeff 0)).coeff m = (F τ).coeff m := by
        have hc0 : (MvPolynomial.C ((F τ).coeff 0)).coeff m = 0 := by
          rw [MvPolynomial.coeff_C, ite_eq_right (fun h ↦ absurd h.symm hm_ne0)]
        rw [MvPolynomial.coeff_sub, hc0, sub_zero]
      exact MvPolynomial.mem_support_iff.mp hm_supp (hcoeff_diff.trans hcoeff0)
  let K : ∀ τ ∈ t_set, ℕ := fun τ hτ ↦ (hhom_exists τ hτ).choose
  let Hprod : MvPolynomial (Fin n) ℂ :=
    ∏ τ ∈ t_set.attach, MvPolynomial.homogeneousComponent (K τ.1 τ.2) (F τ.1)
  have hHprod_nz : Hprod ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro ⟨τ, hτ⟩ _
    exact (hhom_exists τ hτ).choose_spec.2
  have hex_v : ∃ v : Fin n → ℂ, MvPolynomial.eval v Hprod ≠ 0 := by
    by_contra hall; push Not at hall
    exact hHprod_nz (MvPolynomial.funext fun v ↦ by simpa using hall v)
  obtain ⟨v, hv⟩ := hex_v
  rw [map_prod, Finset.prod_ne_zero_iff] at hv
  refine ⟨v, fun τ hτ ⟨c, hc⟩ ↦ ?_⟩
  have hv_τ : MvPolynomial.eval v (MvPolynomial.homogeneousComponent (K τ hτ) (F τ)) ≠ 0 :=
    hv ⟨τ, hτ⟩ (Finset.mem_attach _ _)
  apply hv_τ
  let k := K τ hτ
  have hk_pos : 0 < k := (hhom_exists τ hτ).choose_spec.1
  let lineMap : MvPolynomial (Fin n) ℂ →ₐ[ℂ] Polynomial ℂ :=
    MvPolynomial.aeval (fun j ↦ Polynomial.C (v j) * Polynomial.X)
  have hline_hom (d : ℕ) (Q : MvPolynomial (Fin n) ℂ) (hQ : Q.IsHomogeneous d) :
      lineMap Q = Polynomial.monomial d (MvPolynomial.eval v Q) := by
    rw [Q.as_sum, map_sum, map_sum]
    have hterm (μ : Fin n →₀ ℕ) (hμ : μ ∈ Q.support) :
        lineMap (MvPolynomial.monomial μ (Q.coeff μ)) =
          Polynomial.monomial d (MvPolynomial.eval v (MvPolynomial.monomial μ (Q.coeff μ))) := by
      have hdeg : (∑ i ∈ μ.support, μ i) = d := by
        have h := hQ (MvPolynomial.mem_support_iff.mp hμ)
        rw [Finsupp.weight_apply] at h
        simpa [Finsupp.sum] using h
      simp only [lineMap, MvPolynomial.aeval_monomial, MvPolynomial.eval_monomial,
        Polynomial.algebraMap_eq, Finsupp.prod]
      have hprod : (∏ x ∈ μ.support, (Polynomial.C (v x) * Polynomial.X) ^ μ x) =
          Polynomial.C (∏ x ∈ μ.support, v x ^ μ x) * Polynomial.X ^ d := by
        simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg]
        simp
      rw [hprod, ← mul_assoc, ← Polynomial.C_mul, Polynomial.C_mul_X_pow_eq_monomial]
    rw [Finset.sum_congr rfl hterm, ← map_sum]
  have hdecomp : lineMap (F τ) = ∑ d ∈ Finset.range ((F τ).totalDegree + 1),
      Polynomial.monomial d (MvPolynomial.eval v (MvPolynomial.homogeneousComponent d (F τ))) := by
    conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent (F τ)]
    rw [map_sum]
    exact Finset.sum_congr rfl fun d _ ↦
      hline_hom d _ (MvPolynomial.homogeneousComponent_isHomogeneous d (F τ))
  have hcoeff_k := congr_arg (fun q : Polynomial ℂ ↦ q.coeff k) hc
  rw [Polynomial.coeff_C, ite_eq_right hk_pos.ne'] at hcoeff_k
  change (lineMap (F τ)).coeff k = 0 at hcoeff_k
  rw [hdecomp, Polynomial.finsetSum_coeff] at hcoeff_k
  simp only [Polynomial.coeff_monomial] at hcoeff_k
  by_cases hle : k < (F τ).totalDegree + 1
  · rw [Finset.sum_eq_single k (fun b _ hbk ↦ by simp [hbk])
      (fun hk_not ↦ absurd (Finset.mem_range.mpr hle) hk_not)] at hcoeff_k
    simp only [Finsupp.single_eq_same] at hcoeff_k
    exact hcoeff_k
  · have hzero := MvPolynomial.homogeneousComponent_eq_zero (n := k) (φ := F τ) (by omega)
    exact absurd hzero (hhom_exists τ hτ).choose_spec.2

/-- **Multivariate Borel Linear Independence for Polynomial-Exponential Sums**: if `P i` and `Q i`
are multivariate polynomials on `Fin n → ℂ` over `i ∈ s` such that `Q i - Q j` is non-constant for
all distinct `i, j ∈ s`, and `∑ i ∈ s, eval z (P i) * exp (eval z (Q i)) = 0` for all `z`, then
`P i = 0` for all `i ∈ s`. -/
theorem eq_zero_of_sum_mvPolynomial_mul_exp_eq_zero {n : ℕ} {ι : Type*} (s : Finset ι)
    (P : ι → MvPolynomial (Fin n) ℂ) (Q : ι → MvPolynomial (Fin n) ℂ)
    (hQ : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ¬ ∃ c : ℂ, Q i - Q j = MvPolynomial.C c)
    (hsum : ∀ z : Fin n → ℂ,
      ∑ i ∈ s, MvPolynomial.eval z (P i) * Complex.exp (MvPolynomial.eval z (Q i)) = 0) :
    ∀ i ∈ s, P i = 0 := by
  classical
  intro i₀ hi₀
  apply MvPolynomial.funext
  intro z₀
  rw [map_zero]
  let pairs := (s ×ˢ s).filter fun p ↦ p.1 ≠ p.2
  let shift (z : Fin n → ℂ) (M : MvPolynomial (Fin n) ℂ) : MvPolynomial (Fin n) ℂ :=
    MvPolynomial.aeval (fun j ↦ MvPolynomial.X j + MvPolynomial.C (z j)) M
  have hshift_eval (w : Fin n → ℂ) (M : MvPolynomial (Fin n) ℂ) :
      MvPolynomial.eval w (shift z₀ M) = MvPolynomial.eval (w + z₀) M := by
    have hcomp : (MvPolynomial.aeval w).comp
        (MvPolynomial.aeval (fun j ↦ MvPolynomial.X j + MvPolynomial.C (z₀ j))) =
        MvPolynomial.aeval (fun j ↦ w j + z₀ j) := by
      apply MvPolynomial.algHom_ext; intro j; simp
    change ((MvPolynomial.aeval w).comp
      (MvPolynomial.aeval (fun j ↦ MvPolynomial.X j + MvPolynomial.C (z₀ j)))) M = _
    rw [hcomp]; rfl
  have hnc_pairs : ∀ p ∈ pairs, ¬ ∃ c : ℂ, shift z₀ (Q p.1 - Q p.2) = MvPolynomial.C c := by
    rintro ⟨i, j⟩ hp ⟨c, hc⟩
    rcases Finset.mem_filter.mp hp with ⟨hij_prod, hij_ne⟩
    rcases Finset.mem_product.mp hij_prod with ⟨hi, hj⟩
    refine hQ i hi j hj hij_ne ⟨c, MvPolynomial.funext fun u ↦ ?_⟩
    have hu := congr_arg (MvPolynomial.eval (u - z₀)) hc
    rw [hshift_eval, sub_add_cancel] at hu
    simpa only [MvPolynomial.eval_C] using hu
  obtain ⟨v, hv⟩ := exists_common_direction_nonconst_slices pairs
    (fun p ↦ shift z₀ (Q p.1 - Q p.2)) hnc_pairs
  let slice (M : MvPolynomial (Fin n) ℂ) : Polynomial ℂ :=
    MvPolynomial.aeval (fun j ↦ Polynomial.C (v j) * Polynomial.X) (shift z₀ M)
  have hslice_eval (t : ℂ) (M : MvPolynomial (Fin n) ℂ) :
      (slice M).eval t = MvPolynomial.eval (t • v + z₀) M := by
    have hcomp : (Polynomial.aeval t).comp
        (MvPolynomial.aeval (fun j ↦ Polynomial.C (v j) * Polynomial.X)) =
        MvPolynomial.aeval (fun j : Fin n ↦ t * v j) := by
      apply MvPolynomial.algHom_ext; intro j
      simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, map_mul, Polynomial.aeval_C,
        Polynomial.aeval_X]
      exact mul_comm ((algebraMap ℂ ℂ) (v j)) t
    have h1 : (slice M).eval t = MvPolynomial.eval (t • v) (shift z₀ M) := by
      change ((Polynomial.aeval t).comp
        (MvPolynomial.aeval (fun j ↦ Polynomial.C (v j) * Polynomial.X))) (shift z₀ M) = _
      rw [hcomp]; rfl
    rw [h1, hshift_eval]
  have hq_nc :
      ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ¬ ∃ c : ℂ, slice (Q i) - slice (Q j) = Polynomial.C c := by
    intro i hi j hj hij ⟨c, hc⟩
    have hmem : (i, j) ∈ pairs :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hi, hj⟩, hij⟩
    refine hv (i, j) hmem ⟨c, ?_⟩
    have hsub : (MvPolynomial.aeval (fun j ↦ Polynomial.C (v j) * Polynomial.X))
        (shift z₀ (Q i - Q j)) = slice (Q i) - slice (Q j) := by
      dsimp [slice, shift]; rw [map_sub, map_sub]
    rw [hsub, hc]
  have hsum_1d (t : ℂ) :
      ∑ i ∈ s, (slice (P i)).eval t * Complex.exp ((slice (Q i)).eval t) = 0 := by
    simp_rw [hslice_eval]
    exact hsum (t • v + z₀)
  have ha0 :=
    univariate_borel_poly_exp s (fun i ↦ slice (P i)) (fun i ↦ slice (Q i)) hq_nc hsum_1d i₀ hi₀
  have hev0 := congr_arg (fun p : Polynomial ℂ ↦ p.eval 0) ha0
  have hev_z0 :=
    (hslice_eval 0 (P i₀)).symm.trans (by simpa only [Polynomial.eval_zero] using hev0)
  simpa only [zero_smul, zero_add] using hev_z0

/-- **Unit-Sum Dichotomy for Polynomial-Exponential Terms**: if `P₁, P₂` are non-zero polynomials,
`H` is a non-constant polynomial, `c₃ ≠ 0`, and
`P₁(z) exp(Q₁(z)) + P₂(z) exp(Q₂(z)) - (c₃ exp(i H(z)) + c₄) exp(i H(z)) = 1` for all `z`, then
either `P₁(z) exp(Q₁(z)) = 1` for all `z` (with `Q₁` constant) or `P₂(z) exp(Q₂(z)) = 1` for all
`z` (with `Q₂` constant). -/
theorem unit_sum_exp_mvPolynomial_dichotomy {n : ℕ}
    {P₁ P₂ Q₁ Q₂ H : MvPolynomial (Fin n) ℂ} {c₃ c₄ : ℂ}
    (_hP₁ : P₁ ≠ 0) (_hP₂ : P₂ ≠ 0) (hc₃ : c₃ ≠ 0)
    (hH : ¬ ∃ w : ℂ, H = MvPolynomial.C w)
    (hsum : ∀ z : Fin n → ℂ,
      MvPolynomial.eval z P₁ * Complex.exp (MvPolynomial.eval z Q₁) +
      MvPolynomial.eval z P₂ * Complex.exp (MvPolynomial.eval z Q₂) -
      (c₃ * Complex.exp (Complex.I * MvPolynomial.eval z H) + c₄) *
        Complex.exp (Complex.I * MvPolynomial.eval z H) = 1) :
    ((∀ z, MvPolynomial.eval z P₁ * Complex.exp (MvPolynomial.eval z Q₁) = 1) ∧
      ∃ w : ℂ, Q₁ = MvPolynomial.C w) ∨
    ((∀ z, MvPolynomial.eval z P₂ * Complex.exp (MvPolynomial.eval z Q₂) = 1) ∧
      ∃ w : ℂ, Q₂ = MvPolynomial.C w) := by
  classical
  let iH : MvPolynomial (Fin n) ℂ := MvPolynomial.C Complex.I * H
  let two_iH : MvPolynomial (Fin n) ℂ := MvPolynomial.C (2 * Complex.I) * H
  have hiH_nc : ¬ ∃ w : ℂ, iH = MvPolynomial.C w := by
    rintro ⟨w, hw⟩
    refine hH ⟨-Complex.I * w, ?_⟩
    calc H = MvPolynomial.C (-Complex.I) * iH := by
          dsimp [iH]; rw [← mul_assoc, ← map_mul]
          have : -Complex.I * Complex.I = 1 := by simp
          rw [this, map_one, one_mul]
      _ = MvPolynomial.C (-Complex.I * w) := by rw [hw, ← map_mul]
  have h2iH_nc : ¬ ∃ w : ℂ, two_iH = MvPolynomial.C w := by
    rintro ⟨w, hw⟩
    refine hH ⟨(-Complex.I / 2) * w, ?_⟩
    calc H = MvPolynomial.C (-Complex.I / 2) * two_iH := by
          dsimp [two_iH]; rw [← mul_assoc, ← map_mul]
          have : (-Complex.I / 2) * (2 * Complex.I) = 1 := by
            calc (-Complex.I / 2) * (2 * Complex.I) = -(Complex.I ^ 2) := by ring
              _ = 1 := by rw [Complex.I_sq, neg_neg]
          rw [this, map_one, one_mul]
      _ = MvPolynomial.C ((-Complex.I / 2) * w) := by rw [hw, ← map_mul]
  have h2iH_sub_iH_nc : ¬ ∃ w : ℂ, two_iH - iH = MvPolynomial.C w := by
    have heq : two_iH - iH = iH := by
      dsimp [two_iH, iH]; rw [← sub_mul, ← map_sub]
      congr 2; ring
    rwa [heq]
  let Q : Fin 5 → MvPolynomial (Fin n) ℂ := ![0, Q₁, Q₂, two_iH, iH]
  let A : Fin 5 → MvPolynomial (Fin n) ℂ :=
    ![-1, P₁, P₂, MvPolynomial.C (-c₃), MvPolynomial.C (-c₄)]
  have hsum5 (z : Fin n → ℂ) :
      ∑ k : Fin 5, MvPolynomial.eval z (A k) * Complex.exp (MvPolynomial.eval z (Q k)) = 0 := by
    rw [Fin.sum_univ_five]
    simp only [Q, A, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hz := hsum z
    simp only [map_zero, Complex.exp_zero, mul_one, map_neg, map_one, map_mul,
      MvPolynomial.eval_C, iH, two_iH]
    have hexp2 : Complex.exp (2 * Complex.I * MvPolynomial.eval z H) =
        Complex.exp (Complex.I * MvPolynomial.eval z H) *
          Complex.exp (Complex.I * MvPolynomial.eval z H) := by
      rw [← Complex.exp_add]; ring_nf
    rw [hexp2]
    linear_combination hz
  let rel (i j : Fin 5) : Prop := ∃ c : ℂ, Q i - Q j = MvPolynomial.C c
  let rep (i : Fin 5) : Fin 5 :=
    (Finset.univ.filter fun j ↦ rel i j).min'
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, 0, by simp⟩⟩
  have hrep_rel (i : Fin 5) : rel i (rep i) :=
    (Finset.mem_filter.mp (Finset.min'_mem _ _)).2
  have hrep_eq_iff (i j : Fin 5) : rep i = rep j ↔ rel i j := by
    refine ⟨fun heq ↦ ?_, fun hij ↦ ?_⟩
    · obtain ⟨c₁, hc₁⟩ := hrep_rel i
      obtain ⟨c₂, hc₂⟩ := hrep_rel j
      refine ⟨c₁ - c₂, ?_⟩
      rw [heq] at hc₁
      calc Q i - Q j = (Q i - Q (rep j)) - (Q j - Q (rep j)) := by abel
        _ = MvPolynomial.C (c₁ - c₂) := by rw [hc₁, hc₂, ← map_sub]
    · have hfilt :
          (Finset.univ.filter fun k ↦ rel i k) = Finset.univ.filter fun k ↦ rel j k := by
        apply Finset.ext
        intro k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        obtain ⟨c₀, hc₀⟩ := hij
        refine ⟨fun ⟨c₁, hc₁⟩ ↦ ⟨c₁ - c₀, ?_⟩, fun ⟨c₂, hc₂⟩ ↦ ⟨c₀ + c₂, ?_⟩⟩
        · calc Q j - Q k = (Q i - Q k) - (Q i - Q j) := by abel
            _ = MvPolynomial.C (c₁ - c₀) := by rw [hc₁, hc₀, ← map_sub]
        · calc Q i - Q k = (Q i - Q j) + (Q j - Q k) := by abel
            _ = MvPolynomial.C (c₀ + c₂) := by rw [hc₀, hc₂, ← map_add]
      dsimp only [rep]
      simp_rw [hfilt]
  let C_shift (i : Fin 5) : ℂ := (hrep_rel i).choose
  have hC_shift (i : Fin 5) : Q i = Q (rep i) + MvPolynomial.C (C_shift i) :=
    eq_add_of_sub_eq' (hrep_rel i).choose_spec
  let reps : Finset (Fin 5) := Finset.univ.image rep
  let B_rep (r : Fin 5) : MvPolynomial (Fin n) ℂ :=
    ∑ i ∈ Finset.univ.filter (fun i ↦ rep i = r),
      MvPolynomial.C (Complex.exp (C_shift i)) * A i
  have hsum_reps (z : Fin n → ℂ) :
      ∑ r ∈ reps, MvPolynomial.eval z (B_rep r) * Complex.exp (MvPolynomial.eval z (Q r)) = 0 := by
    simp only [B_rep, map_sum, Finset.sum_mul]
    have hdisj : ∀ r₁ ∈ reps, ∀ r₂ ∈ reps, r₁ ≠ r₂ →
        Disjoint (Finset.univ.filter (fun i ↦ rep i = r₁))
          (Finset.univ.filter (fun i ↦ rep i = r₂)) := fun r₁ _ r₂ _ hne ↦
      Finset.disjoint_left.mpr fun i h1 h2 ↦
        hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hcong : ∑ r ∈ reps, ∑ i ∈ Finset.univ.filter (fun i ↦ rep i = r),
        MvPolynomial.eval z (MvPolynomial.C (Complex.exp (C_shift i)) * A i) *
          Complex.exp (MvPolynomial.eval z (Q r)) =
        ∑ r ∈ reps, ∑ i ∈ Finset.univ.filter (fun i ↦ rep i = r),
          MvPolynomial.eval z (A i) * Complex.exp (MvPolynomial.eval z (Q i)) := by
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun i hi ↦ ?_
      have hir : rep i = r := (Finset.mem_filter.mp hi).2
      have hQi := congr_arg (MvPolynomial.eval z) (hC_shift i)
      simp only [map_add, MvPolynomial.eval_C, map_mul, hir] at hQi ⊢
      rw [hQi, Complex.exp_add]; ring
    rw [hcong, ← Finset.sum_biUnion hdisj]
    have hunion :
        reps.biUnion (fun r ↦ Finset.univ.filter (fun i ↦ rep i = r)) = Finset.univ := by
      ext i; simp [reps]
    rw [hunion]
    exact hsum5 z
  have hQ_reps :
      ∀ r₁ ∈ reps, ∀ r₂ ∈ reps, r₁ ≠ r₂ → ¬ ∃ c : ℂ, Q r₁ - Q r₂ = MvPolynomial.C c := by
    intro r₁ hr₁ r₂ hr₂ hne hrel
    obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp hr₁
    obtain ⟨i₂, _, rfl⟩ := Finset.mem_image.mp hr₂
    have hrep_r₁ : rep (rep i₁) = rep i₁ := (hrep_eq_iff _ _).mpr
      (let ⟨c, hc⟩ := hrep_rel i₁; ⟨-c, by rw [← neg_sub, hc, ← map_neg]⟩)
    have hrep_r₂ : rep (rep i₂) = rep i₂ := (hrep_eq_iff _ _).mpr
      (let ⟨c, hc⟩ := hrep_rel i₂; ⟨-c, by rw [← neg_sub, hc, ← map_neg]⟩)
    exact hne (hrep_r₁ ▸ hrep_r₂ ▸ (hrep_eq_iff _ _).mpr hrel)
  have hB_zero := eq_zero_of_sum_mvPolynomial_mul_exp_eq_zero reps B_rep Q hQ_reps hsum_reps
  have h0_not_3 : ¬ rel 0 3 := by
    rintro ⟨c, hc⟩; refine h2iH_nc ⟨-c, ?_⟩
    have : Q 3 = -MvPolynomial.C c := by
      have h03 : (0 : MvPolynomial (Fin n) ℂ) - two_iH = MvPolynomial.C c := hc
      calc two_iH = -(0 - two_iH) := by abel
        _ = -MvPolynomial.C c := by rw [h03]
    simpa [Q] using this
  have h0_not_4 : ¬ rel 0 4 := by
    rintro ⟨c, hc⟩; refine hiH_nc ⟨-c, ?_⟩
    have : Q 4 = -MvPolynomial.C c := by
      have h04 : (0 : MvPolynomial (Fin n) ℂ) - iH = MvPolynomial.C c := hc
      calc iH = -(0 - iH) := by abel
        _ = -MvPolynomial.C c := by rw [h04]
    simpa [Q] using this
  have h3_not_4 : ¬ rel 3 4 := h2iH_sub_iH_nc
  have hrep0 : rep 0 = 0 :=
    le_antisymm (Finset.min'_le _ 0 (Finset.mem_filter.mpr ⟨Finset.mem_univ 0, 0, by simp⟩))
      (Fin.zero_le _)
  have hB0 : B_rep 0 = 0 := hB_zero 0 (hrep0 ▸ Finset.mem_image_of_mem rep (Finset.mem_univ 0))
  have hC0 : C_shift 0 = 0 := by
    have h := hC_shift 0
    rw [hrep0] at h
    have hev := congr_arg (MvPolynomial.eval 0) h
    simp only [Q, Matrix.cons_val_zero, map_zero, MvPolynomial.eval_C, zero_add] at hev
    exact hev.symm
  have h3_ne0 : rep 3 ≠ 0 := fun h ↦ h0_not_3 ((hrep_eq_iff 0 3).mp (hrep0.trans h.symm))
  have h4_ne0 : rep 4 ≠ 0 := fun h ↦ h0_not_4 ((hrep_eq_iff 0 4).mp (hrep0.trans h.symm))
  have rel_symm {a b : Fin 5} (hab : rel a b) : rel b a :=
    let ⟨c, hc⟩ := hab; ⟨-c, by rw [← neg_sub, hc, map_neg]⟩
  by_cases h10 : rep 1 = 0
  · by_cases h20 : rep 2 = 0
    · exfalso
      have h3_not_1 : ¬ rel 3 1 := fun h31 ↦ h3_ne0 <| by
        rw [← h10, eq_comm]; exact (hrep_eq_iff 1 3).mpr (rel_symm h31)
      have h3_not_2 : ¬ rel 3 2 := fun h32 ↦ h3_ne0 <| by
        rw [← h20, eq_comm]; exact (hrep_eq_iff 2 3).mpr (rel_symm h32)
      have hfiber3 : Finset.univ.filter (fun i : Fin 5 ↦ rep i = rep 3) = {3} := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          hrep_eq_iff]
        fin_cases i
        · simp [h0_not_3]
        · exact ⟨fun h ↦ absurd (rel_symm h) h3_not_1, fun h ↦ by cases h⟩
        · exact ⟨fun h ↦ absurd (rel_symm h) h3_not_2, fun h ↦ by cases h⟩
        · exact ⟨fun _ ↦ rfl, fun _ ↦ ⟨0, by simp⟩⟩
        · exact ⟨fun h ↦ absurd (rel_symm h) h3_not_4, fun h ↦ by cases h⟩
      have hB3 : B_rep (rep 3) = 0 :=
        hB_zero (rep 3) (Finset.mem_image_of_mem rep (Finset.mem_univ 3))
      dsimp [B_rep] at hB3
      rw [hfiber3, Finset.sum_singleton] at hB3
      have hev := congr_arg (MvPolynomial.eval 0) hB3
      simp only [A, Matrix.cons_val, map_mul, MvPolynomial.eval_C, map_zero, mul_eq_zero,
        Complex.exp_ne_zero, false_or, neg_eq_zero] at hev
      exact hc₃ hev
    · left
      have hfiber0 : Finset.univ.filter (fun i : Fin 5 ↦ rep i = 0) = {0, 1} := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        fin_cases i <;> simp [hrep0, h10, h20, h3_ne0, h4_ne0]
      dsimp [B_rep] at hB0
      rw [hfiber0, Finset.sum_pair (by decide : (0 : Fin 5) ≠ 1)] at hB0
      have hQ1_const : Q₁ = MvPolynomial.C (C_shift 1) := by
        have h := hC_shift 1; rw [h10] at h; simpa [Q] using h
      refine ⟨fun z ↦ ?_, C_shift 1, hQ1_const⟩
      have hz := congr_arg (MvPolynomial.eval z) hB0
      simp only [A, Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_mul, map_neg,
        map_one, MvPolynomial.eval_C, hC0, Complex.exp_zero, one_mul, map_zero] at hz
      rw [hQ1_const, MvPolynomial.eval_C]
      linear_combination hz
  · by_cases h20 : rep 2 = 0
    · right
      have hfiber0 : Finset.univ.filter (fun i : Fin 5 ↦ rep i = 0) = {0, 2} := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        fin_cases i <;> simp [hrep0, h10, h20, h3_ne0, h4_ne0]
      dsimp [B_rep] at hB0
      rw [hfiber0, Finset.sum_pair (by decide : (0 : Fin 5) ≠ 2)] at hB0
      have hQ2_const : Q₂ = MvPolynomial.C (C_shift 2) := by
        have h := hC_shift 2; rw [h20] at h; simpa [Q] using h
      refine ⟨fun z ↦ ?_, C_shift 2, hQ2_const⟩
      have hz := congr_arg (MvPolynomial.eval z) hB0
      simp only [A, Matrix.cons_val_zero, Matrix.cons_val, map_add, map_mul, map_neg,
        map_one, MvPolynomial.eval_C, hC0, Complex.exp_zero, one_mul, map_zero] at hz
      rw [hQ2_const, MvPolynomial.eval_C]
      linear_combination hz
    · exfalso
      have hfiber0 : Finset.univ.filter (fun i : Fin 5 ↦ rep i = 0) = {0} := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        fin_cases i <;> simp [hrep0, h10, h20, h3_ne0, h4_ne0]
      dsimp [B_rep] at hB0
      rw [hfiber0, Finset.sum_singleton] at hB0
      have hz := congr_arg (MvPolynomial.eval 0) hB0
      simp [A, hC0] at hz

/-- If `P(z) * exp(Q(z)) = c` for all `z` with `c ≠ 0` and `P, Q : MvPolynomial (Fin n) ℂ`, then
both `P` and `Q` are constant polynomials. -/
theorem eq_C_of_mvPolynomial_mul_exp_eq_const {n : ℕ} {P Q : MvPolynomial (Fin n) ℂ} {c : ℂ}
    (hc : c ≠ 0)
    (h : ∀ z : Fin n → ℂ, MvPolynomial.eval z P * Complex.exp (MvPolynomial.eval z Q) = c) :
    (∃ a : ℂ, P = MvPolynomial.C a) ∧ (∃ b : ℂ, Q = MvPolynomial.C b) := by
  have hQ_const : ∃ b : ℂ, Q = MvPolynomial.C b := by
    by_contra hQ_nc
    let s : Finset (Fin 2) := {0, 1}
    let Ps : Fin 2 → MvPolynomial (Fin n) ℂ := ![P, MvPolynomial.C (-c)]
    let Qs : Fin 2 → MvPolynomial (Fin n) ℂ := ![Q, 0]
    have hQs : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ¬ ∃ w : ℂ, Qs i - Qs j = MvPolynomial.C w := by
      intro i _ j _ hij ⟨w, hw⟩
      fin_cases i <;> fin_cases j
      · exact hij rfl
      · exact hQ_nc ⟨w, by simpa [Qs] using hw⟩
      · refine hQ_nc ⟨-w, ?_⟩
        have h0Q : (0 : MvPolynomial (Fin n) ℂ) - Q = MvPolynomial.C w := by simpa [Qs] using hw
        have : Q = -MvPolynomial.C w := by linear_combination -h0Q
        rwa [← map_neg] at this
      · exact hij rfl
    have hsum (z : Fin n → ℂ) :
        ∑ i ∈ s, MvPolynomial.eval z (Ps i) * Complex.exp (MvPolynomial.eval z (Qs i)) = 0 := by
      rw [Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1)]
      simp [Ps, Qs, h z]
    have h1 := eq_zero_of_sum_mvPolynomial_mul_exp_eq_zero s Ps Qs hQs hsum 1 (by simp [s])
    have hev := congr_arg (MvPolynomial.eval 0) h1
    simp [Ps, hc] at hev
  obtain ⟨b, rfl⟩ := hQ_const
  refine ⟨⟨c * Complex.exp (-b), MvPolynomial.funext fun z ↦ ?_⟩, b, rfl⟩
  have hz := h z
  simp only [MvPolynomial.eval_C] at hz ⊢
  calc MvPolynomial.eval z P
      = (MvPolynomial.eval z P * Complex.exp b) * Complex.exp (-b) := by
          rw [mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
    _ = c * Complex.exp (-b) := by rw [hz]

/-- For `[NeZero n]`, any linear combination `z ↦ c₁ * cos (eval z P) + c₂ * sin (eval z P) + c₃`
with `c₁ ≠ 0 ∨ c₂ ≠ 0` and `P` non-constant is a finite-order transcendental entire function
(`IsFiniteOrderTranscendentalEntire`). -/
theorem isFiniteOrderTranscendentalEntire_cos_sin_of_not_const {n : ℕ} [NeZero n]
    {P : MvPolynomial (Fin n) ℂ} {c₁ c₂ c₃ : ℂ} (hc : c₁ ≠ 0 ∨ c₂ ≠ 0)
    (hP : ¬ ∃ w : ℂ, P = MvPolynomial.C w) :
    IsFiniteOrderTranscendentalEntire
      (fun z ↦ c₁ * Complex.cos (MvPolynomial.eval z P) +
        c₂ * Complex.sin (MvPolynomial.eval z P) + c₃) := by
  have hPeval : Differentiable ℂ (fun z ↦ MvPolynomial.eval z P) :=
    MvPolynomial.differentiable_eval P
  have hd_cos : Differentiable ℂ (fun z ↦ c₁ * Complex.cos (MvPolynomial.eval z P)) :=
    (Complex.differentiable_cos.comp hPeval).const_mul c₁
  have hd_sin : Differentiable ℂ (fun z ↦ c₂ * Complex.sin (MvPolynomial.eval z P)) :=
    (Complex.differentiable_sin.comp hPeval).const_mul c₂
  have hf_diff : Differentiable ℂ
      (fun z ↦ c₁ * Complex.cos (MvPolynomial.eval z P) +
        c₂ * Complex.sin (MvPolynomial.eval z P) + c₃) :=
    (hd_cos.add hd_sin).add (differentiable_const c₃)
  have ho_cos : IsFiniteSCVOrder (fun z ↦ c₁ * Complex.cos (MvPolynomial.eval z P)) :=
    (isFiniteSCVOrder_cos_mvPolynomial P).const_mul (Complex.differentiable_cos.comp hPeval) c₁
  have ho_sin : IsFiniteSCVOrder (fun z ↦ c₂ * Complex.sin (MvPolynomial.eval z P)) :=
    (isFiniteSCVOrder_sin_mvPolynomial P).const_mul (Complex.differentiable_sin.comp hPeval) c₂
  have hf_ord : IsFiniteSCVOrder
      (fun z ↦ c₁ * Complex.cos (MvPolynomial.eval z P) +
        c₂ * Complex.sin (MvPolynomial.eval z P) + c₃) :=
    (ho_cos.add hd_cos hd_sin ho_sin).add (hd_cos.add hd_sin) (differentiable_const c₃)
      (isFiniteSCVOrder_const c₃)
  rw [isFiniteOrderTranscendentalEntire_iff, isTranscendentalEntire_iff]
  refine ⟨⟨hf_diff, ?_⟩, hf_ord⟩
  rintro ⟨Q, hQ⟩
  let α₁ : ℂ := (c₁ - c₂ * Complex.I) / 2
  let α₂ : ℂ := (c₁ + c₂ * Complex.I) / 2
  let Qs : Fin 3 → MvPolynomial (Fin n) ℂ :=
    ![MvPolynomial.C Complex.I * P, MvPolynomial.C (-Complex.I) * P, 0]
  let Ps : Fin 3 → MvPolynomial (Fin n) ℂ :=
    ![MvPolynomial.C α₁, MvPolynomial.C α₂, MvPolynomial.C c₃ - Q]
  have hmul_nc {u : ℂ} (hu : u ≠ 0) : ¬ ∃ b : ℂ, MvPolynomial.C u * P = MvPolynomial.C b := by
    rintro ⟨b, hb⟩
    refine hP ⟨u⁻¹ * b, ?_⟩
    calc P = MvPolynomial.C u⁻¹ * (MvPolynomial.C u * P) := by
          rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hu, map_one, one_mul]
      _ = MvPolynomial.C (u⁻¹ * b) := by rw [hb, ← map_mul]
  have h2I : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  have hm2I : (-2 : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr two_ne_zero) Complex.I_ne_zero
  have hQs : ∀ i ∈ (Finset.univ : Finset (Fin 3)), ∀ j ∈ Finset.univ, i ≠ j →
      ¬ ∃ b : ℂ, Qs i - Qs j = MvPolynomial.C b := by
    intro i _ j _ hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · change ¬ ∃ b, Qs 0 - Qs 1 = MvPolynomial.C b
      rw [show Qs 0 - Qs 1 = MvPolynomial.C (2 * Complex.I) * P by
        dsimp [Qs]; rw [← sub_mul, ← map_sub]; congr 2; ring]; exact hmul_nc h2I
    · simpa [Qs] using hmul_nc Complex.I_ne_zero
    · change ¬ ∃ b, Qs 1 - Qs 0 = MvPolynomial.C b
      rw [show Qs 1 - Qs 0 = MvPolynomial.C (-2 * Complex.I) * P by
        dsimp [Qs]; rw [← sub_mul, ← map_sub]; congr 2; ring]; exact hmul_nc hm2I
    · exact absurd rfl hij
    · simpa [Qs] using hmul_nc (neg_ne_zero.mpr Complex.I_ne_zero)
    · change ¬ ∃ b, Qs 2 - Qs 0 = MvPolynomial.C b
      rw [show Qs 2 - Qs 0 = MvPolynomial.C (-Complex.I) * P by
        dsimp [Qs]; rw [zero_sub, ← neg_mul, ← map_neg]]
      exact hmul_nc (neg_ne_zero.mpr Complex.I_ne_zero)
    · change ¬ ∃ b, Qs 2 - Qs 1 = MvPolynomial.C b
      rw [show Qs 2 - Qs 1 = MvPolynomial.C Complex.I * P by
        dsimp [Qs]; rw [zero_sub, ← neg_mul, ← map_neg, neg_neg]]
      exact hmul_nc Complex.I_ne_zero
    · exact absurd rfl hij
  have hsum3 (z : Fin n → ℂ) :
      ∑ k : Fin 3, MvPolynomial.eval z (Ps k) * Complex.exp (MvPolynomial.eval z (Qs k)) = 0 := by
    rw [Fin.sum_univ_three]
    simp only [Ps, Qs, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      map_mul, map_sub, map_zero, MvPolynomial.eval_C, Complex.exp_zero, mul_one]
    have htrig : c₁ * Complex.cos (MvPolynomial.eval z P) +
        c₂ * Complex.sin (MvPolynomial.eval z P) =
        α₁ * Complex.exp (Complex.I * MvPolynomial.eval z P) +
          α₂ * Complex.exp (-Complex.I * MvPolynomial.eval z P) := by
      rw [Complex.cos, Complex.sin, mul_comm (MvPolynomial.eval z P) Complex.I,
        show -MvPolynomial.eval z P * Complex.I = -Complex.I * MvPolynomial.eval z P by ring]
      dsimp [α₁, α₂]; ring
    linear_combination hQ z - htrig
  have hall := eq_zero_of_sum_mvPolynomial_mul_exp_eq_zero Finset.univ Ps Qs hQs hsum3
  have hα₁ : α₁ = 0 := by
    simpa [Ps] using congr_arg (MvPolynomial.eval 0) (hall 0 (Finset.mem_univ 0))
  have hα₂ : α₂ = 0 := by
    simpa [Ps] using congr_arg (MvPolynomial.eval 0) (hall 1 (Finset.mem_univ 1))
  have hc₁0 : c₁ = 0 := by
    calc c₁ = α₁ + α₂ := by dsimp [α₁, α₂]; ring
      _ = 0 := by rw [hα₁, hα₂, add_zero]
  have hc₂0 : c₂ = 0 := by
    have hid : (α₂ - α₁) * (-Complex.I) = c₂ := by
      dsimp [α₁, α₂]
      calc ((c₁ + c₂ * Complex.I) / 2 - (c₁ - c₂ * Complex.I) / 2) * (-Complex.I)
          = -(Complex.I ^ 2) * c₂ := by ring
        _ = c₂ := by rw [Complex.I_sq]; ring
    rw [← hid, hα₁, hα₂, sub_self, zero_mul]
  exact hc.elim (fun h1 ↦ h1 hc₁0) (fun h2 ↦ h2 hc₂0)

/-! ### Shift-Periodic Polynomials and Shift-Difference Decompositions -/

/-- Shift-periodic multivariate polynomial: `eval (z + c) Ψ = eval z Ψ` for all `z : Fin n → ℂ`. -/
@[expose] def IsShiftPeriodicPoly {n : ℕ} (c : Fin n → ℂ) (Ψ : MvPolynomial (Fin n) ℂ) : Prop :=
  ∀ z : Fin n → ℂ, MvPolynomial.eval (z + c) Ψ = MvPolynomial.eval z Ψ

/-- Definitional unfolding of `IsShiftPeriodicPoly`. -/
theorem isShiftPeriodicPoly_def {n : ℕ} (c : Fin n → ℂ) (Ψ : MvPolynomial (Fin n) ℂ) :
    IsShiftPeriodicPoly c Ψ ↔
      ∀ z : Fin n → ℂ, MvPolynomial.eval (z + c) Ψ = MvPolynomial.eval z Ψ := Iff.rfl

/-- Simplifier characterization of `IsShiftPeriodicPoly`. -/
@[simp, grind =]
theorem isShiftPeriodicPoly_iff {n : ℕ} {c : Fin n → ℂ} {Ψ : MvPolynomial (Fin n) ℂ} :
    IsShiftPeriodicPoly c Ψ ↔
      ∀ z : Fin n → ℂ, MvPolynomial.eval (z + c) Ψ = MvPolynomial.eval z Ψ := Iff.rfl

/-- Any finite sum of univariate polynomials evaluated at linear forms orthogonal to `c` satisfies
`IsShiftPeriodicPoly c`. -/
theorem isShiftPeriodicPoly_of_sum_comp_orthog {n : ℕ} {ι : Type*} (s : Finset ι)
    (c : Fin n → ℂ) (d : ι → Fin n → ℂ) (H : ι → Polynomial ℂ)
    (horth : ∀ i ∈ s, linearForm (d i) c = 0) :
    IsShiftPeriodicPoly c
      (∑ i ∈ s,
        Polynomial.aeval (∑ j : Fin n, MvPolynomial.C (d i j) * MvPolynomial.X j) (H i)) := by
  intro z
  simp only [map_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have heval (w : Fin n → ℂ) :
      MvPolynomial.eval w
        (Polynomial.aeval (∑ j : Fin n, MvPolynomial.C (d i j) * MvPolynomial.X j) (H i)) =
        (H i).eval (linearForm (d i) w) := by
    change ((MvPolynomial.aeval w).comp
      (Polynomial.aeval (∑ j : Fin n, MvPolynomial.C (d i j) * MvPolynomial.X j))) (H i) = _
    have hcomp : (MvPolynomial.aeval w).comp
        (Polynomial.aeval (∑ j : Fin n, MvPolynomial.C (d i j) * MvPolynomial.X j)) =
        Polynomial.aeval (linearForm (d i) w) := by
      apply Polynomial.algHom_ext; simp [linearForm_def]
    rw [hcomp]; rfl
  rw [heval, heval, linearForm_add, horth i hi, add_zero]

private lemma eval_add_smul_eq_of_isShiftPeriodicPoly {n : ℕ} {c : Fin n → ℂ}
    {Ψ : MvPolynomial (Fin n) ℂ} (hper : IsShiftPeriodicPoly c Ψ) (w : Fin n → ℂ) (t : ℂ) :
    MvPolynomial.eval (w + t • c) Ψ = MvPolynomial.eval w Ψ := by
  let q : Polynomial ℂ :=
    MvPolynomial.aeval (fun j ↦ Polynomial.C (w j) + Polynomial.C (c j) * Polynomial.X) Ψ
  have hq_eval (s : ℂ) : q.eval s = MvPolynomial.eval (w + s • c) Ψ := by
    have hcomp : (Polynomial.aeval s).comp
        (MvPolynomial.aeval (fun j ↦ Polynomial.C (w j) + Polynomial.C (c j) * Polynomial.X)) =
        MvPolynomial.aeval (fun j : Fin n ↦ w j + s * c j) := by
      apply MvPolynomial.algHom_ext; intro j
      simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, map_add, map_mul, Polynomial.aeval_C,
        Polynomial.aeval_X, Algebra.algebraMap_self, RingHom.id_apply]
      ring
    exact AlgHom.congr_fun hcomp Ψ
  have hq_nat (k : ℕ) : q.eval (k : ℂ) = q.eval 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hstep : w + ((k + 1 : ℕ) : ℂ) • c = (w + (k : ℂ) • c) + c := by
        ext j; push_cast; simp; ring
      rw [hq_eval, hstep, hper, ← hq_eval, ih]
  have hq_const : q = Polynomial.C (q.eval 0) := by
    refine sub_eq_zero.mp (Polynomial.eq_zero_of_infinite_isRoot _ ?_)
    exact (Set.infinite_univ.image Nat.cast_injective.injOn).mono fun u hu ↦ by
      rcases hu with ⟨k, _, rfl⟩
      rw [Set.mem_ofPred_eq, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_C, hq_nat k,
        sub_self]
  have ht : q.eval t = q.eval 0 := by conv_lhs => rw [hq_const]; simp
  simpa only [zero_smul, add_zero] using (hq_eval t).symm.trans (ht.trans (hq_eval 0))

private lemma isShiftPeriodicPoly_of_eval_shift_two_eq {n : ℕ} {c : Fin n → ℂ}
    {Ψ : MvPolynomial (Fin n) ℂ}
    (hΨ_two : ∀ z : Fin n → ℂ, MvPolynomial.eval (z + (2 : ℂ) • c) Ψ = MvPolynomial.eval z Ψ) :
    IsShiftPeriodicPoly c Ψ := by
  intro z₀
  have h := eval_add_smul_eq_of_isShiftPeriodicPoly (c := (2 : ℂ) • c) hΨ_two z₀ (2⁻¹ : ℂ)
  have hsmul : (2⁻¹ : ℂ) • ((2 : ℂ) • c) = c := by rw [smul_smul]; norm_num
  rwa [hsmul] at h

/-- If `P(z + 2 • c) + P(z) = ξ` for all `z`, then `P` is the constant polynomial `C (ξ / 2)`. -/
theorem eq_C_of_eval_shift_two_add_eq_const {n : ℕ} {c : Fin n → ℂ}
    {P : MvPolynomial (Fin n) ℂ} {ξ : ℂ}
    (h : ∀ z : Fin n → ℂ, MvPolynomial.eval (z + (2 : ℂ) • c) P + MvPolynomial.eval z P = ξ) :
    P = MvPolynomial.C (ξ / 2) := by
  have hper : IsShiftPeriodicPoly ((2 : ℂ) • c) P :=
    isShiftPeriodicPoly_of_eval_shift_two_eq fun z ↦ by
      have h1 := h (z + (2 : ℂ) • c)
      have h2 := h z
      have hvec : z + (2 : ℂ) • c + (2 : ℂ) • c = z + (2 : ℂ) • ((2 : ℂ) • c) := by
        ext j; simp; ring
      rw [hvec] at h1
      linear_combination h1 - h2
  refine MvPolynomial.funext fun z ↦ ?_
  rw [MvPolynomial.eval_C]
  linear_combination (h z - hper z) / 2

/-- If `c ≠ 0` and `P(z + 2 • c) - P(z) = ξ` for all `z`, then `P` decomposes as
`L(z) + Ψ(z)` where `L` is a linear form with `L(c) = ξ / 2` and `Ψ` is a `c`-periodic
polynomial (`IsShiftPeriodicPoly c Ψ`). -/
theorem exists_linear_add_periodic_of_eval_shift_two_sub_eq_const {n : ℕ} {c : Fin n → ℂ}
    (hc : c ≠ 0) {P : MvPolynomial (Fin n) ℂ} {ξ : ℂ}
    (h : ∀ z : Fin n → ℂ, MvPolynomial.eval (z + (2 : ℂ) • c) P - MvPolynomial.eval z P = ξ) :
    ∃ (a : Fin n → ℂ) (Ψ : MvPolynomial (Fin n) ℂ),
      linearForm a c = ξ / 2 ∧ IsShiftPeriodicPoly c Ψ ∧
      P = (∑ r : Fin n, MvPolynomial.C (a r) * MvPolynomial.X r) + Ψ := by
  classical
  have hex_j : ∃ j : Fin n, c j ≠ 0 := by
    by_contra hall; push Not at hall; exact hc (funext hall)
  obtain ⟨j₀, hj₀⟩ := hex_j
  let a : Fin n → ℂ := Pi.single j₀ (ξ / (2 * c j₀))
  have hac : linearForm a c = ξ / 2 := by
    simp only [linearForm_def, a, Pi.single_apply]
    rw [Finset.sum_eq_single j₀ (fun r _ hr ↦ by simp [hr]) (by simp)]
    simp only [↓reduceIte]
    field_simp [hj₀]
  let L_poly : MvPolynomial (Fin n) ℂ := ∑ r : Fin n, MvPolynomial.C (a r) * MvPolynomial.X r
  have hL_eval (z : Fin n → ℂ) : MvPolynomial.eval z L_poly = linearForm a z := by
    simp [L_poly, linearForm_def]
  let Ψ : MvPolynomial (Fin n) ℂ := P - L_poly
  refine ⟨a, Ψ, hac, isShiftPeriodicPoly_of_eval_shift_two_eq fun z ↦ ?_, by simp [Ψ, L_poly]⟩
  simp only [Ψ, map_sub, hL_eval, linearForm_add, linearForm_smul, hac]
  linear_combination h z

/-- If `c 0 ≠ 0` (`[NeZero n]`) and `P(z + 2 • c) - P(z) = ξ` for all `z`, then `P` decomposes
as `(ξ / (2 * c 0)) * X 0 + Ψ` where `Ψ` is `c`-periodic (`IsShiftPeriodicPoly c Ψ`). -/
theorem exists_linear_firstCoord_add_periodic_of_eval_shift_two_sub_eq_const {n : ℕ} [NeZero n]
    {c : Fin n → ℂ} (hc0 : c 0 ≠ 0) {P : MvPolynomial (Fin n) ℂ} {ξ : ℂ}
    (h : ∀ z : Fin n → ℂ, MvPolynomial.eval (z + (2 : ℂ) • c) P - MvPolynomial.eval z P = ξ) :
    ∃ (Ψ : MvPolynomial (Fin n) ℂ),
      IsShiftPeriodicPoly c Ψ ∧
      P = MvPolynomial.C (ξ / (2 * c 0)) * MvPolynomial.X 0 + Ψ := by
  let L_poly : MvPolynomial (Fin n) ℂ := MvPolynomial.C (ξ / (2 * c 0)) * MvPolynomial.X 0
  let Ψ : MvPolynomial (Fin n) ℂ := P - L_poly
  refine ⟨Ψ, isShiftPeriodicPoly_of_eval_shift_two_eq fun z ↦ ?_, by simp [Ψ, L_poly]⟩
  simp only [Ψ, L_poly, map_sub, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hlin : ξ / (2 * c 0) * (z 0 + 2 * c 0) - ξ / (2 * c 0) * z 0 = ξ := by
    field_simp [hc0]; ring
  linear_combination h z - hlin

/-- If `c ≠ 0` (`[NeZero n]`), `MvPolynomial.pderiv 0 P = C a₀`, and
`P(z + 2 • c) - P(z) = ξ` for all `z`, then `P` decomposes as `L + Ψ` where `L` is a linear form
with first coefficient `a 0 = a₀` and `L(c) = ξ / 2`, while `Ψ` is `c`-periodic
(`IsShiftPeriodicPoly c Ψ`) and satisfies `MvPolynomial.pderiv 0 Ψ = 0`. -/
theorem exists_linear_add_periodic_firstPartial_zero_of_eval_shift_two_sub_eq_const
    {n : ℕ} [NeZero n] {c : Fin n → ℂ} (hc : c ≠ 0) {P : MvPolynomial (Fin n) ℂ} {ξ a₀ : ℂ}
    (hpderiv : MvPolynomial.pderiv 0 P = MvPolynomial.C a₀)
    (h : ∀ z : Fin n → ℂ, MvPolynomial.eval (z + (2 : ℂ) • c) P - MvPolynomial.eval z P = ξ) :
    ∃ (a : Fin n → ℂ) (Ψ : MvPolynomial (Fin n) ℂ),
      a 0 = a₀ ∧ linearForm a c = ξ / 2 ∧ IsShiftPeriodicPoly c Ψ ∧
      MvPolynomial.pderiv 0 Ψ = 0 ∧
      P = (∑ r : Fin n, MvPolynomial.C (a r) * MvPolynomial.X r) + Ψ := by
  by_cases hex : ∃ j : Fin n, j ≠ 0 ∧ c j ≠ 0
  · obtain ⟨j₀, hj₀_ne, hcj₀⟩ := hex
    let ξ' : ℂ := ξ - 2 * a₀ * c 0
    let a : Fin n → ℂ := Pi.single 0 a₀ + Pi.single j₀ (ξ' / (2 * c j₀))
    have ha0 : a 0 = a₀ := by
      simp [a, Pi.single_eq_of_ne' hj₀_ne]
    have hac : linearForm a c = ξ / 2 := by
      simp only [linearForm_def, a, Pi.add_apply, add_mul, Finset.sum_add_distrib, Pi.single_apply]
      have hs0 : (∑ x : Fin n, (if x = 0 then a₀ else 0) * c x) = a₀ * c 0 := by
        simp [ite_mul]
      have hsj :
          (∑ x : Fin n, (if x = j₀ then ξ' / (2 * c j₀) else 0) * c x) =
            (ξ' / (2 * c j₀)) * c j₀ := by
        simp [ite_mul]
      rw [hs0, hsj]
      dsimp [ξ']
      field_simp [hcj₀]
      ring
    let L_poly : MvPolynomial (Fin n) ℂ := ∑ r : Fin n, MvPolynomial.C (a r) * MvPolynomial.X r
    have hL_eq : L_poly = MvPolynomial.C a₀ * MvPolynomial.X 0 +
        MvPolynomial.C (ξ' / (2 * c j₀)) * MvPolynomial.X j₀ := by
      simp only [L_poly, a, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib, Pi.single_apply]
      congr 1 <;> simp [apply_ite MvPolynomial.C, ite_mul]
    have hL_eval (z : Fin n → ℂ) : MvPolynomial.eval z L_poly = linearForm a z := by
      simp [L_poly, linearForm_def]
    let Ψ : MvPolynomial (Fin n) ℂ := P - L_poly
    have hΨ_pderiv : MvPolynomial.pderiv 0 Ψ = 0 := by
      dsimp [Ψ]
      rw [map_sub, hpderiv, hL_eq, map_add, MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_X_self,
        mul_one, MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_X_of_ne hj₀_ne, mul_zero,
        add_zero, sub_self]
    refine ⟨a, Ψ, ha0, hac, isShiftPeriodicPoly_of_eval_shift_two_eq fun z ↦ ?_,
      hΨ_pderiv, by simp [Ψ, L_poly]⟩
    simp only [Ψ, map_sub, hL_eval, linearForm_add, linearForm_smul, hac]
    linear_combination h z
  · push Not at hex
    have hc0 : c 0 ≠ 0 := fun h0 ↦
      hc (funext fun j ↦ if hj : j = 0 then hj ▸ h0 else hex j hj)
    obtain ⟨Ψ, hΨ_per, hP_eq⟩ :=
      exists_linear_firstCoord_add_periodic_of_eval_shift_two_sub_eq_const hc0 h
    have hc_single : c = c 0 • Pi.single 0 1 := by
      ext j
      by_cases hj : j = 0
      · subst hj; simp
      · simp [hj, hex j hj]
    have hΨ_pderiv : MvPolynomial.pderiv 0 Ψ = 0 := by
      apply MvPolynomial.funext
      intro z₀
      rw [map_zero, ← firstPartial_mvPolynomial_eval, firstPartial_apply]
      have hline (s : ℂ) :
          MvPolynomial.eval (z₀ + s • (Pi.single 0 1 : Fin n → ℂ)) Ψ =
            MvPolynomial.eval z₀ Ψ := by
        have h1 := eval_add_smul_eq_of_isShiftPeriodicPoly hΨ_per z₀ (s / c 0)
        have hvec : (s / c 0) • c = s • (Pi.single 0 1 : Fin n → ℂ) := by
          calc (s / c 0) • c = (s / c 0) • (c 0 • Pi.single 0 1) :=
                congr_arg ((s / c 0) • ·) hc_single
            _ = s • Pi.single 0 1 := by rw [smul_smul, div_mul_cancel₀ _ hc0]
        rwa [hvec] at h1
      let γ_line : ℂ → Fin n → ℂ := fun s ↦ z₀ + s • (Pi.single 0 1 : Fin n → ℂ)
      have hγ_d : HasFDerivAt γ_line
          ((ContinuousLinearMap.id ℂ ℂ).smulRight (Pi.single 0 1 : Fin n → ℂ)) 0 := by
        simpa [γ_line] using
          (((ContinuousLinearMap.id ℂ ℂ).smulRight
            (Pi.single 0 1 : Fin n → ℂ)).hasFDerivAt (x := (0 : ℂ))).const_add z₀
      have hcomp :=
        (MvPolynomial.differentiable_eval Ψ (γ_line 0)).hasFDerivAt.comp (0 : ℂ) hγ_d
      have hconst : ((fun w ↦ MvPolynomial.eval w Ψ) ∘ γ_line) =
          fun _ : ℂ ↦ MvPolynomial.eval z₀ Ψ := funext hline
      have hc_d : HasFDerivAt ((fun w ↦ MvPolynomial.eval w Ψ) ∘ γ_line)
          (0 : ℂ →L[ℂ] ℂ) 0 := by
        rw [hconst]; exact hasFDerivAt_const (MvPolynomial.eval z₀ Ψ) (0 : ℂ)
      have heq_clm := hcomp.unique hc_d
      have heq1 := DFunLike.congr_fun heq_clm 1
      simpa [γ_line] using heq1
    have ha0_eq : a₀ = ξ / (2 * c 0) := by
      have hp := congr_arg (MvPolynomial.pderiv (0 : Fin n)) hP_eq
      rw [hpderiv, map_add, MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_X_self, mul_one,
        hΨ_pderiv, add_zero] at hp
      simpa using congr_arg (MvPolynomial.eval (0 : Fin n → ℂ)) hp
    let a : Fin n → ℂ := Pi.single 0 a₀
    have ha_sum : (∑ r : Fin n, MvPolynomial.C (a r) * MvPolynomial.X r) =
        MvPolynomial.C (ξ / (2 * c 0)) * MvPolynomial.X 0 := by
      simp [a, Pi.single_apply, apply_ite MvPolynomial.C, ite_mul, ha0_eq]
    have hac : linearForm a c = ξ / 2 := by
      simp only [linearForm_def, a, Pi.single_apply, ite_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, ha0_eq]
      field_simp [hc0]
    exact ⟨a, Ψ, by simp [a], hac, hΨ_per, hΨ_pderiv, by rwa [ha_sum]⟩

/-- In dimension `n = 2`, every `c`-periodic polynomial `Ψ : MvPolynomial (Fin 2) ℂ` with `c 1 ≠ 0`
factors as a univariate polynomial in `c 1 * X 0 - c 0 * X 1`. -/
theorem exists_univariate_of_isShiftPeriodicPoly_dim2 {c : Fin 2 → ℂ} (hc1 : c 1 ≠ 0)
    {Ψ : MvPolynomial (Fin 2) ℂ} (hper : IsShiftPeriodicPoly c Ψ) :
    ∃ R : Polynomial ℂ,
      Ψ = Polynomial.aeval (MvPolynomial.C (c 1) * MvPolynomial.X 0 -
        MvPolynomial.C (c 0) * MvPolynomial.X 1) R := by
  let R : Polynomial ℂ :=
    MvPolynomial.aeval ![Polynomial.X * Polynomial.C (c 1)⁻¹, 0] Ψ
  refine ⟨R, MvPolynomial.funext fun z ↦ ?_⟩
  have hshift := eval_add_smul_eq_of_isShiftPeriodicPoly hper z (-(z 1 / c 1))
  have hz_shift : z + (-(z 1 / c 1)) • c =
      ![(c 1 * z 0 - c 0 * z 1) * (c 1)⁻¹, 0] := by
    ext i
    fin_cases i
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      change z 0 + -(z 1 / c 1) * c 0 = (c 1 * z 0 - c 0 * z 1) * (c 1)⁻¹
      field_simp [hc1]; ring
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      change z 1 + -(z 1 / c 1) * c 1 = 0
      field_simp [hc1]; ring
  rw [hz_shift] at hshift
  have hcomp : ((MvPolynomial.aeval z).comp
      (Polynomial.aeval (MvPolynomial.C (c 1) * MvPolynomial.X 0 -
        MvPolynomial.C (c 0) * MvPolynomial.X 1))).comp
      (MvPolynomial.aeval (![Polynomial.X * Polynomial.C (c 1)⁻¹, 0] : Fin 2 → Polynomial ℂ)) =
      MvPolynomial.aeval ![(c 1 * z 0 - c 0 * z 1) * (c 1)⁻¹, 0] := by
    apply MvPolynomial.algHom_ext; intro j
    fin_cases j <;> simp [AlgHom.comp_apply]
    ring
  exact hshift.symm.trans (AlgHom.congr_fun hcomp Ψ).symm

/-! ### Three-Variable Non-Factorization Theorems -/

private lemma pderiv_aeval_linear {n : ℕ} (d : Fin n → ℂ) (i : Fin n) (p : Polynomial ℂ) :
    MvPolynomial.pderiv i
      (Polynomial.aeval (∑ j : Fin n, MvPolynomial.C (d j) * MvPolynomial.X j) p) =
      Polynomial.aeval (∑ j : Fin n, MvPolynomial.C (d j) * MvPolynomial.X j) p.derivative *
        MvPolynomial.C (d i) := by
  induction p using Polynomial.induction_on' with
  | add p q hp' hq' =>
    rw [map_add, map_add, hp', hq', Polynomial.derivative_add, map_add, add_mul]
  | monomial m a =>
    simp only [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, Polynomial.aeval_C, map_pow,
      Polynomial.aeval_X, Polynomial.derivative_C_mul_X_pow]
    change (MvPolynomial.pderiv i)
        (MvPolynomial.C a * (∑ j : Fin n, MvPolynomial.C (d j) * MvPolynomial.X j) ^ m) = _
    rw [Derivation.leibniz, MvPolynomial.pderiv_C, smul_zero, add_zero, smul_eq_mul]
    cases m with
    | zero => simp
    | succ m =>
      rw [MvPolynomial.pderiv_pow, map_sum, Nat.add_sub_cancel]
      have hterm (j : Fin n) :
          MvPolynomial.pderiv i (MvPolynomial.C (d j) * MvPolynomial.X j) =
            if j = i then MvPolynomial.C (d i) else 0 := by
        rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C, zero_mul, zero_add,
          MvPolynomial.pderiv_X, Pi.single_apply]
        split_ifs with hji
        · subst hji; rw [mul_one]
        · rw [mul_zero]
      simp_rw [hterm]
      rw [Finset.sum_ite_eq', ite_eq_left (by simp)]
      simp only [Nat.cast_add, Nat.cast_one]
      change MvPolynomial.C a * (((m : MvPolynomial (Fin n) ℂ) + 1) *
        (∑ j, MvPolynomial.C (d j) * MvPolynomial.X j) ^ m * MvPolynomial.C (d i)) =
        MvPolynomial.C a * MvPolynomial.C ((m : ℂ) + 1) *
          (∑ j, MvPolynomial.C (d j) * MvPolynomial.X j) ^ m * MvPolynomial.C (d i)
      have hc : ((m : MvPolynomial (Fin n) ℂ) + 1) = MvPolynomial.C ((m : ℂ) + 1) := by
        rw [map_add, map_natCast, map_one]
      rw [hc]; ring

/-- In dimension `n = 3`, a `c`-periodic polynomial `Ψ` need not factor through a single linear
form: for `c = ![1, 1, 1]` and `Ψ = (X 0 - X 1) * (X 1 - X 2)`, `Ψ` satisfies
`IsShiftPeriodicPoly c Ψ`, while there exist no `d : Fin 3 → ℂ` and `R : Polynomial ℂ` such that
`Ψ = Polynomial.aeval (∑ j, C (d j) * X j) R`. -/
theorem obs_c3_not_single_linear_form :
    let c : Fin 3 → ℂ := ![1, 1, 1]
    let Ψ : MvPolynomial (Fin 3) ℂ :=
      (MvPolynomial.X 0 - MvPolynomial.X 1) * (MvPolynomial.X 1 - MvPolynomial.X 2)
    IsShiftPeriodicPoly c Ψ ∧
      ¬ ∃ (d : Fin 3 → ℂ) (R : Polynomial ℂ),
        Ψ = Polynomial.aeval (∑ j : Fin 3, MvPolynomial.C (d j) * MvPolynomial.X j) R := by
  intro c Ψ
  refine ⟨fun z ↦ ?_, ?_⟩
  · simp only [Ψ, c, map_mul, map_sub, MvPolynomial.eval_X, Pi.add_apply]
    change (z 0 + ![1, 1, 1] 0 - (z 1 + ![1, 1, 1] 1)) *
        (z 1 + ![1, 1, 1] 1 - (z 2 + ![1, 1, 1] 2)) =
      (z 0 - z 1) * (z 1 - z 2)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  · rintro ⟨d, R, hR⟩
    have hgrad (w : Fin 3 → ℂ) (i : Fin 3) :
        MvPolynomial.eval w (MvPolynomial.pderiv i Ψ) =
          R.derivative.eval (linearForm d w) * d i := by
      rw [congr_arg (MvPolynomial.pderiv i) hR, pderiv_aeval_linear d i R]
      have hcomp : ((MvPolynomial.aeval w).comp
          (Polynomial.aeval
            (∑ j : Fin 3, MvPolynomial.C (d j) * MvPolynomial.X j))) R.derivative =
          R.derivative.eval (linearForm d w) := by
        have hc' : (MvPolynomial.aeval w).comp
            (Polynomial.aeval (∑ j : Fin 3, MvPolynomial.C (d j) * MvPolynomial.X j)) =
            Polynomial.aeval (linearForm d w) := by
          apply Polynomial.algHom_ext; simp [linearForm_def]
        rw [hc']; rfl
      simp only [map_mul, MvPolynomial.eval_C]
      exact congrArg (· * d i) hcomp
    have h0_eval (i : Fin 3) (w : Fin 3 → ℂ) :
        MvPolynomial.eval w (MvPolynomial.pderiv i Ψ) =
          ![w 1 - w 2, (w 0 - w 1) - (w 1 - w 2), -(w 0 - w 1)] i := by
      have hp0 : MvPolynomial.pderiv 0 Ψ = MvPolynomial.X 1 - MvPolynomial.X 2 := by
        simp [Ψ, MvPolynomial.pderiv_X]
      have hp1 : MvPolynomial.pderiv 1 Ψ =
          (MvPolynomial.X 0 - MvPolynomial.X 1) - (MvPolynomial.X 1 - MvPolynomial.X 2) := by
        simp [Ψ, MvPolynomial.pderiv_X]; ring
      have hp2 : MvPolynomial.pderiv 2 Ψ = -(MvPolynomial.X 0 - MvPolynomial.X 1) := by
        simp [Ψ, MvPolynomial.pderiv_X]
      fin_cases i
      · simp [hp0]
      · simp [hp1]
      · simp [hp2]
    let w₁ : Fin 3 → ℂ := ![0, 1, 0]
    let w₂ : Fin 3 → ℂ := ![1, 0, 0]
    have hw₁0 := (hgrad w₁ 0).symm.trans (h0_eval 0 w₁)
    have hw₂0 := (hgrad w₂ 0).symm.trans (h0_eval 0 w₂)
    have hw₂2 := (hgrad w₂ 2).symm.trans (h0_eval 2 w₂)
    have h10 : R.derivative.eval (linearForm d w₁) * d 0 = 1 := by
      rw [hw₁0]; norm_num [w₁]
    have h20 : R.derivative.eval (linearForm d w₂) * d 0 = 0 := by
      rw [hw₂0]; norm_num [w₂]
    have h22 : R.derivative.eval (linearForm d w₂) * d 2 = -1 := by
      rw [hw₂2]; norm_num [w₂]
    have hd0 : d 0 ≠ 0 := left_ne_zero_of_mul_eq_one (by rw [mul_comm]; exact h10)
    have hrw₂ : R.derivative.eval (linearForm d w₂) = 0 := (mul_eq_zero.mp h20).resolve_right hd0
    rw [hrw₂, zero_mul] at h22
    exact zero_ne_one (by linear_combination -h22 : (0 : ℂ) = 1)

/-- For any `c A : Fin 3 → ℂ` with `c 0 * c 1 * c 2 ≠ 0`, the polynomial
`p(z) = A₀ z₀ + A₁ z₁ + A₂ z₂ + (c₀ z₁ - c₁ z₀)^2 + (c₁ z₂ - c₂ z₁)^2` satisfies
`p(z + c) - p(z) = linearForm A c` for all `z`, yet admits no representation of the form
`p = L + H(β₀ X₀ + β₁ X₁ + β₂ X₂) + C ξ`. -/
theorem obs_c3_general_not_single_linear_form {c A : Fin 3 → ℂ}
    (hc : c 0 * c 1 * c 2 ≠ 0) :
    let p : MvPolynomial (Fin 3) ℂ :=
      (∑ r : Fin 3, MvPolynomial.C (A r) * MvPolynomial.X r) +
        (MvPolynomial.C (c 0) * MvPolynomial.X 1 - MvPolynomial.C (c 1) * MvPolynomial.X 0) ^ 2 +
        (MvPolynomial.C (c 1) * MvPolynomial.X 2 - MvPolynomial.C (c 2) * MvPolynomial.X 1) ^ 2
    let ξ : ℂ := linearForm A c
    (∀ z : Fin 3 → ℂ, MvPolynomial.eval (z + c) p - MvPolynomial.eval z p = ξ) ∧
      ¬ ∃ (a β : Fin 3 → ℂ) (H : Polynomial ℂ),
        p = (∑ r : Fin 3, MvPolynomial.C (a r) * MvPolynomial.X r) +
          Polynomial.aeval (∑ r : Fin 3, MvPolynomial.C (β r) * MvPolynomial.X r) H +
          MvPolynomial.C ξ := by
  intro p ξ
  refine ⟨fun z ↦ ?_, ?_⟩
  · simp only [p, ξ, linearForm_def, Fin.sum_univ_three, map_add, map_sub, map_pow, map_mul,
      MvPolynomial.eval_C, MvPolynomial.eval_X, Pi.add_apply]
    ring
  · rintro ⟨a, β, H, hp⟩
    let Lβ : MvPolynomial (Fin 3) ℂ := ∑ r : Fin 3, MvPolynomial.C (β r) * MvPolynomial.X r
    let K : ℂ := H.derivative.derivative.eval 0
    have hhess_rhs (i j : Fin 3) :
        MvPolynomial.eval 0 (MvPolynomial.pderiv i (MvPolynomial.pderiv j p)) =
          K * β i * β j := by
      have hp1 : MvPolynomial.pderiv j p =
          MvPolynomial.C (a j) + Polynomial.aeval Lβ H.derivative * MvPolynomial.C (β j) := by
        rw [hp, map_add, map_add, MvPolynomial.pderiv_C, add_zero,
          pderiv_aeval_linear β j H]
        congr 1
        simp [MvPolynomial.pderiv_X, Pi.single_apply]
      have hp2 : MvPolynomial.pderiv i (MvPolynomial.pderiv j p) =
          (Polynomial.aeval Lβ H.derivative.derivative * MvPolynomial.C (β i)) *
            MvPolynomial.C (β j) := by
        rw [hp1, map_add, MvPolynomial.pderiv_C, zero_add, MvPolynomial.pderiv_mul,
          MvPolynomial.pderiv_C, mul_zero, add_zero, pderiv_aeval_linear β i H.derivative]
      rw [hp2]
      have hev0 : MvPolynomial.eval 0 (Polynomial.aeval Lβ H.derivative.derivative) = K := by
        have hcomp : (MvPolynomial.aeval (0 : Fin 3 → ℂ)).comp (Polynomial.aeval Lβ) =
            Polynomial.aeval (0 : ℂ) := by
          apply Polynomial.algHom_ext; simp [Lβ]
        exact AlgHom.congr_fun hcomp H.derivative.derivative
      simp only [map_mul, MvPolynomial.eval_C, hev0]
    have hp_d1 : MvPolynomial.pderiv 1 p = MvPolynomial.C (A 1) +
        2 * (MvPolynomial.C (c 0) * MvPolynomial.X 1 -
          MvPolynomial.C (c 1) * MvPolynomial.X 0) * MvPolynomial.C (c 0) +
        2 * (MvPolynomial.C (c 1) * MvPolynomial.X 2 -
          MvPolynomial.C (c 2) * MvPolynomial.X 1) * (-MvPolynomial.C (c 2)) := by
      dsimp [p]
      simp only [Fin.sum_univ_three, map_add, map_sub, MvPolynomial.pderiv_pow,
        MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_X, Pi.single_apply]
      norm_num
    have hp_d2 : MvPolynomial.pderiv 2 p = MvPolynomial.C (A 2) +
        2 * (MvPolynomial.C (c 1) * MvPolynomial.X 2 -
          MvPolynomial.C (c 2) * MvPolynomial.X 1) * MvPolynomial.C (c 1) := by
      dsimp [p]
      simp only [Fin.sum_univ_three, map_add, map_sub, MvPolynomial.pderiv_pow,
        MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_X, Pi.single_apply]
      norm_num
    have h01 : K * β 0 * β 1 = -2 * c 1 * c 0 := by
      rw [← hhess_rhs 0 1, hp_d1]
      simp [MvPolynomial.pderiv_X, map_ofNat]; ring
    have h21 : K * β 2 * β 1 = -2 * c 1 * c 2 := by
      rw [← hhess_rhs 2 1, hp_d1]
      simp [MvPolynomial.pderiv_X, map_ofNat]; ring
    have h02 : K * β 0 * β 2 = 0 := by
      rw [← hhess_rhs 0 2, hp_d2]
      simp [MvPolynomial.pderiv_X]
    have hprod : 4 * c 1 * (c 0 * c 1 * c 2) = 0 := calc
      4 * c 1 * (c 0 * c 1 * c 2)
          = (-2 * c 1 * c 0) * (-2 * c 1 * c 2) := by ring
      _ = (K * β 0 * β 1) * (K * β 2 * β 1) := by rw [← h01, ← h21]
      _ = (K * β 0 * β 2) * (K * β 1 ^ 2) := by ring
      _ = 0 := by rw [h02, zero_mul]
    have hc1 : c 1 ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hc)
    exact mul_ne_zero (mul_ne_zero (by norm_num) hc1) hc hprod

private lemma coeff_aeval_linear_bin8 (α β : ℂ) (p : Polynomial ℂ) {k : ℕ} (hk : k ≤ 8) :
    (Polynomial.aeval
      (MvPolynomial.C α * MvPolynomial.X (0 : Fin 2) +
        MvPolynomial.C β * MvPolynomial.X (1 : Fin 2)) p).coeff
      (Finsupp.single 0 (8 - k) + Finsupp.single 1 k) =
      p.coeff 8 * (Nat.choose 8 k : ℂ) * α ^ (8 - k) * β ^ k := by
  let L : MvPolynomial (Fin 2) ℂ :=
    MvPolynomial.C α * MvPolynomial.X (0 : Fin 2) + MvPolynomial.C β * MvPolynomial.X (1 : Fin 2)
  let μ : Fin 2 →₀ ℕ := Finsupp.single 0 (8 - k) + Finsupp.single 1 k
  have hpow (r : ℕ) :
      (L ^ r).coeff μ =
        if r = 8 then (Nat.choose 8 k : ℂ) * α ^ (8 - k) * β ^ k else 0 := by
    dsimp [L]
    rw [add_comm (MvPolynomial.C α * _), add_pow, MvPolynomial.coeff_sum]
    have hterm (s : ℕ) :
        ((MvPolynomial.C β * MvPolynomial.X (1 : Fin 2)) ^ s *
          (MvPolynomial.C α * MvPolynomial.X (0 : Fin 2)) ^ (r - s) *
          (r.choose s : MvPolynomial (Fin 2) ℂ)).coeff μ =
          if Finsupp.single 0 (r - s) + Finsupp.single 1 s = μ then
            (r.choose s : ℂ) * (α ^ (r - s) * β ^ s)
          else 0 := by
      have h0 : (MvPolynomial.C α * MvPolynomial.X (0 : Fin 2)) ^ (r - s) =
          MvPolynomial.monomial (Finsupp.single 0 (r - s)) (α ^ (r - s)) := by
        rw [mul_pow, ← map_pow, MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial,
          mul_one]
      have h1 : (MvPolynomial.C β * MvPolynomial.X (1 : Fin 2)) ^ s =
          MvPolynomial.monomial (Finsupp.single 1 s) (β ^ s) := by
        rw [mul_pow, ← map_pow, MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial,
          mul_one]
      have hc : (r.choose s : MvPolynomial (Fin 2) ℂ) = MvPolynomial.C (r.choose s : ℂ) := by
        rw [map_natCast]
      rw [h1, h0, hc, MvPolynomial.monomial_mul_monomial, add_comm (Finsupp.single 1 s),
        mul_comm (β ^ s), mul_comm _ (MvPolynomial.C _), MvPolynomial.C_mul_monomial,
        MvPolynomial.coeff_monomial]
    simp_rw [hterm]
    split_ifs with hr8
    · subst hr8
      rw [Finset.sum_eq_single k]
      · simp only [μ, ↓reduceIte]; ring
      · intro s _ hsk
        refine ite_eq_right fun heq ↦ hsk ?_
        simpa [μ] using congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 1) heq
      · intro hk_not
        exact absurd (Finset.mem_range.mpr (by omega)) hk_not
    · refine Finset.sum_eq_zero fun s hs ↦ ite_eq_right fun heq ↦ hr8 ?_
      have hs_le : s ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
      have h0 : r - s = 8 - k := by simpa [μ] using congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 0) heq
      have h1 : s = k := by simpa [μ] using congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 1) heq
      omega
  change (Polynomial.aeval L p).coeff μ = _
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have hlin := map_add (MvPolynomial.coeffAddMonoidHom μ)
      (Polynomial.aeval L p) (Polynomial.aeval L q)
    simp only [MvPolynomial.coeffAddMonoidHom_apply] at hlin
    rw [map_add (Polynomial.aeval L), hlin, Polynomial.coeff_add, hp, hq]
    ring
  | monomial r c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, Polynomial.aeval_C,
      MvPolynomial.algebraMap_eq, map_pow, Polynomial.aeval_X, MvPolynomial.coeff_C_mul, hpow r,
      Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coeff_monomial]
    split_ifs with hr8
    · subst hr8; simp only [Finsupp.single_eq_same]; ring
    · simp only [Finsupp.single_eq_of_ne (Ne.symm hr8)]; ring

/-- For `c = ![1, 1, 1]`, the `c`-periodic polynomial `Ψ = (X 0 - X 1) ^ 4 * (X 1 - X 2) ^ 4` in
`MvPolynomial (Fin 3) ℂ` satisfies `IsShiftPeriodicPoly c Ψ`, yet admits no representation as a
sum of four univariate polynomials in linear forms. -/
theorem not_exists_four_univariate_linear_of_c3_periodic :
    let c : Fin 3 → ℂ := ![1, 1, 1]
    let Ψ : MvPolynomial (Fin 3) ℂ :=
      (MvPolynomial.X 0 - MvPolynomial.X 1) ^ 4 * (MvPolynomial.X 1 - MvPolynomial.X 2) ^ 4
    IsShiftPeriodicPoly c Ψ ∧
      ¬ ∃ (d : Fin 4 → Fin 3 → ℂ) (H : Fin 4 → Polynomial ℂ),
        Ψ = ∑ m : Fin 4,
          Polynomial.aeval (∑ j : Fin 3, MvPolynomial.C (d m j) * MvPolynomial.X j) (H m) := by
  intro c Ψ
  refine ⟨fun z ↦ ?_, ?_⟩
  · simp only [Ψ, c, map_mul, map_pow, map_sub, MvPolynomial.eval_X, Pi.add_apply]
    change (z 0 + ![1, 1, 1] 0 - (z 1 + ![1, 1, 1] 1)) ^ 4 *
        (z 1 + ![1, 1, 1] 1 - (z 2 + ![1, 1, 1] 2)) ^ 4 =
      (z 0 - z 1) ^ 4 * (z 1 - z 2) ^ 4
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  · rintro ⟨d, H, hΨ⟩
    let φ : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ :=
      MvPolynomial.aeval ![MvPolynomial.X 0, 0, -MvPolynomial.X 1]
    let α : Fin 4 → ℂ := fun m ↦ d m 0
    let β : Fin 4 → ℂ := fun m ↦ -d m 2
    have hφ_lhs : φ Ψ = MvPolynomial.X 0 ^ 4 * MvPolynomial.X 1 ^ 4 := by simp [φ, Ψ]
    have hφ_rhs : φ (∑ m : Fin 4,
        Polynomial.aeval (∑ j : Fin 3, MvPolynomial.C (d m j) * MvPolynomial.X j) (H m)) =
        ∑ m : Fin 4, Polynomial.aeval
          (MvPolynomial.C (α m) * MvPolynomial.X 0 + MvPolynomial.C (β m) * MvPolynomial.X 1)
          (H m) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hcomp : φ.comp
          (Polynomial.aeval (∑ j : Fin 3, MvPolynomial.C (d m j) * MvPolynomial.X j)) =
          Polynomial.aeval
            (MvPolynomial.C (α m) * MvPolynomial.X 0 +
              MvPolynomial.C (β m) * MvPolynomial.X 1) := by
        apply Polynomial.algHom_ext
        simp only [AlgHom.comp_apply, Polynomial.aeval_X, Fin.sum_univ_three, map_add, map_mul,
          φ, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, MvPolynomial.aeval_X,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_zero, add_zero, α, β,
          map_neg]
        ring
      exact AlgHom.congr_fun hcomp (H m)
    have hQ : (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) ^ 4 * MvPolynomial.X 1 ^ 4 =
        ∑ m : Fin 4, Polynomial.aeval
          (MvPolynomial.C (α m) * MvPolynomial.X 0 + MvPolynomial.C (β m) * MvPolynomial.X 1)
          (H m) := by
      rw [← hφ_lhs, ← hφ_rhs, hΨ]
    let μ (k : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 (8 - k) + Finsupp.single 1 k
    let catMat (Q : MvPolynomial (Fin 2) ℂ) : Matrix (Fin 5) (Fin 5) ℂ :=
      Matrix.of fun i j ↦ ((Nat.choose 8 (i.1 + j.1) : ℂ))⁻¹ * Q.coeff (μ (i.1 + j.1))
    let γ : ℂ := ((Nat.choose 8 4 : ℂ))⁻¹
    have hγ : γ ≠ 0 :=
      inv_ne_zero (by exact_mod_cast (Nat.choose_pos (by decide : 4 ≤ 8)).ne')
    let J : Matrix (Fin 5) (Fin 5) ℂ :=
      catMat ((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) ^ 4 * MvPolynomial.X 1 ^ 4)
    have hJ_entry (i j : Fin 5) : J i j = if i.1 + j.1 = 4 then γ else 0 := by
      dsimp [J, catMat]
      have hmon : (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) ^ 4 * MvPolynomial.X 1 ^ 4 =
          MvPolynomial.monomial (μ 4) 1 := by
        rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
          MvPolynomial.monomial_mul_monomial, one_mul]
      rw [hmon, MvPolynomial.coeff_monomial]
      split_ifs with h1 h2 h2
      · simp [γ, h2]
      · exact absurd (by simpa [μ] using congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 1) h1.symm) h2
      · exact absurd (by rw [h2]) h1
      · exact mul_zero _
    have hJ_sq : J * J = (γ ^ 2) • (1 : Matrix (Fin 5) (Fin 5) ℂ) := by
      ext i j
      simp only [Matrix.mul_apply, hJ_entry, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      by_cases hij : i = j
      · subst hij
        let k₀ : Fin 5 := ⟨4 - i.1, by omega⟩
        rw [Finset.sum_eq_single k₀]
        · have hk₀ : i.1 + k₀.1 = 4 ∧ k₀.1 + i.1 = 4 := by dsimp [k₀]; omega
          rw [ite_eq_left hk₀.1, ite_eq_left hk₀.2]; simp [sq]
        · intro k _ hkk₀
          rw [ite_eq_right (fun hsum ↦ hkk₀ (Fin.ext (by dsimp [k₀]; omega))), zero_mul]
        · exact fun hk₀_not ↦ absurd (Finset.mem_univ k₀) hk₀_not
      · rw [ite_eq_right hij, mul_zero]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        by_cases hik : i.1 + k.1 = 4
        · rw [ite_eq_left hik, ite_eq_right (fun hkj ↦ hij (Fin.ext (by omega))), mul_zero]
        · rw [ite_eq_right hik, zero_mul]
    have hJ_det_ne : J.det ≠ 0 := fun hdet0 ↦ by
      have hsq := congr_arg Matrix.det hJ_sq
      rw [Matrix.det_mul, hdet0, zero_mul, Matrix.det_smul, Fintype.card_fin, Matrix.det_one,
        mul_one] at hsq
      exact pow_ne_zero 5 (pow_ne_zero 2 hγ) hsq.symm
    let A : Matrix (Fin 5) (Fin 5) ℂ := Matrix.of fun i r ↦
      if hr : r.1 < 4 then
        (H ⟨r.1, hr⟩).coeff 8 * α ⟨r.1, hr⟩ ^ (4 - i.1) * β ⟨r.1, hr⟩ ^ i.1
      else 0
    let B : Matrix (Fin 5) (Fin 5) ℂ := Matrix.of fun r j ↦
      if hr : r.1 < 4 then α ⟨r.1, hr⟩ ^ (4 - j.1) * β ⟨r.1, hr⟩ ^ j.1 else 0
    have hAB_eq : J = A * B := by
      change catMat ((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) ^ 4 * MvPolynomial.X 1 ^ 4) =
        A * B
      rw [hQ]
      ext i j
      have hij_le : i.1 + j.1 ≤ 8 := by omega
      have hchoose_ne : (Nat.choose 8 (i.1 + j.1) : ℂ) ≠ 0 := by
        exact_mod_cast (Nat.choose_pos hij_le).ne'
      have hexp_split : 8 - (i.1 + j.1) = (4 - i.1) + (4 - j.1) := by omega
      dsimp [catMat, A, B]
      rw [MvPolynomial.coeff_sum, Finset.mul_sum, Matrix.mul_apply]
      have hlhs :
          (∑ x : Fin 4, ((Nat.choose 8 (i.1 + j.1) : ℂ))⁻¹ *
            (Polynomial.aeval
              (MvPolynomial.C (α x) * MvPolynomial.X (0 : Fin 2) +
                MvPolynomial.C (β x) * MvPolynomial.X (1 : Fin 2)) (H x)).coeff
              (μ (i.1 + j.1))) =
          ∑ x : Fin 4,
            ((H x).coeff 8 * α x ^ (4 - i.1) * β x ^ i.1) *
              (α x ^ (4 - j.1) * β x ^ j.1) := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [coeff_aeval_linear_bin8 (α x) (β x) (H x) hij_le, hexp_split, pow_add, pow_add]
        field_simp [hchoose_ne]
      rw [hlhs, Fin.sum_univ_four, Fin.sum_univ_five]
      simp [Matrix.of_apply]
    have hAB_det : (A * B).det = 0 := by
      rw [Matrix.det_mul,
        Matrix.det_eq_zero_of_column_eq_zero (4 : Fin 5) (fun i ↦ by simp [A]), zero_mul]
    exact hJ_det_ne (hAB_eq ▸ hAB_det)

end Papers.arxiv_2404_11102
