module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richárd Grünwald, Zsolt Páles, "Comparison
   of Gini means with fixed number of variables", arXiv:2408.07658,
   https://arxiv.org/abs/2408.07658v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_07658.StructuralProperties

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Constructions.SumProd
import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Sequences

/-!
# Lagrange Multiplier Characterization of Gini Mean Comparison Sets

This module establishes, under standard Lean axioms, the necessary and sufficient Lagrange
multiplier characterization of the $n$-variable Gini mean comparison set $\Gamma_n(I)$ on bounded
subintervals $I \subseteq (0, \infty)$ with $0 < \inf I < \sup I < \infty$, together with
non-degenerate intended-domain inhabitation and separation witnesses for $n = 3$ on $(1, 2)$,
following Section 3 of Richárd Grünwald and Zsolt Páles, *Comparison of Gini means with fixed
number of variables* (`arXiv:2408.07658v1`).

The constrained minimum of $\sum_k \chi_{p,q}(u_k)$ on the compact admissible manifold
$$U = \Big\{u \in (0, \infty)^n \;\Big|\; \sum_{k=1}^n \chi_{r,s}(u_k) = 0 \text{ and }
  \forall i, j,\; (\inf I)\, u_j \le (\sup I)\, u_i\Big\}$$
is analyzed directly via McShane's quadratic-penalty Fritz John method using one-dimensional
coordinate variations.

## Main declarations

* `Papers.arxiv_2408_07658.mem_giniCompSet_iff_lagrange`: characterization of
  $((r, s), (p, q)) \in \Gamma_n(I)$ for bounded-above order-connected $I \subseteq (0, \infty)$
  with $0 < \inf I < \sup I$ via the inequality $1 \le G_{p,q}^{[n]}(u)$ at all interior Lagrange,
  boundary regular Karush–Kuhn–Tucker, and boundary abnormal Fritz John points.
* `Papers.arxiv_2408_07658.intended_domain_mem_giniCompSet_three_Ioo`: joint verification of all
  hypotheses of `mem_giniCompSet_iff_lagrange` and membership $((0, 1), (1, 2)) \in \Gamma_3(I)$ on
  the open interval $I = (1, 2)$.
* `Papers.arxiv_2408_07658.intended_domain_exists_boundary_lagrange_witness_three`: explicit
  non-constant positive witness $u = (3/5, 3/5, 6/5)$ inhabiting the boundary regular Lagrange
  branch for $((2, 3), (3, 4)) \in \Gamma_3((1, 2))$.
* `Papers.arxiv_2408_07658.intended_domain_not_mem_giniCompSet_three_Ioo`: explicit separation
  $((1, 2), (0, 1)) \notin \Gamma_3((1, 2))$ demonstrating nontriviality of the comparison
  relation.

## Source correspondence

* Section 3, Theorem 7: `mem_giniCompSet_iff_lagrange`.

## Formalization Notes

None.
-/

public section

open scoped Pointwise

namespace Papers.arxiv_2408_07658

/-! ### Finite-range extrema and compactness of the admissible set -/

private theorem nonempty_of_sInf_pos {I : Set ℝ} (ha : 0 < sInf I) : I.Nonempty := by
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  subst hemp
  simp at ha

private theorem sInf_range_le_apply {n : ℕ} (u : Fin n → ℝ) (k : Fin n) :
    sInf (Set.range u) ≤ u k :=
  csInf_le (Set.finite_range u).bddBelow ⟨k, rfl⟩

private theorem apply_le_sSup_range {n : ℕ} (u : Fin n → ℝ) (k : Fin n) :
    u k ≤ sSup (Set.range u) :=
  le_csSup (Set.finite_range u).bddAbove ⟨k, rfl⟩

private theorem exists_eq_sInf_range {n : ℕ} (hn : 1 ≤ n) (u : Fin n → ℝ) :
    ∃ k : Fin n, u k = sInf (Set.range u) := by
  have hne : (Set.range u).Nonempty := ⟨u ⟨0, hn⟩, ⟨0, hn⟩, rfl⟩
  exact hne.csInf_mem (Set.finite_range u)

private theorem exists_eq_sSup_range {n : ℕ} (hn : 1 ≤ n) (u : Fin n → ℝ) :
    ∃ k : Fin n, u k = sSup (Set.range u) := by
  have hne : (Set.range u).Nonempty := ⟨u ⟨0, hn⟩, ⟨0, hn⟩, rfl⟩
  exact hne.csSup_mem (Set.finite_range u)

private theorem sInf_range_le_one_and_one_le_sSup_range {n : ℕ} (hn : 1 ≤ n) {r s : ℝ}
    {u : Fin n → ℝ} (hu : ∀ k, 0 < u k) (hsum : ∑ k, giniChi r s (u k) = 0) :
    sInf (Set.range u) ≤ 1 ∧ 1 ≤ sSup (Set.range u) := by
  have huniv : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  constructor
  · by_contra hgt
    push Not at hgt
    have hpos : 0 < ∑ k, giniChi r s (u k) :=
      Finset.sum_pos (fun k _ ↦ (giniChi_pos_iff (hu k)).mpr
        (lt_of_lt_of_le hgt (sInf_range_le_apply u k))) huniv
    linarith
  · by_contra hlt
    push Not at hlt
    have hneg : ∑ k, giniChi r s (u k) < 0 :=
      Finset.sum_neg (fun k _ ↦ (giniChi_neg_iff (hu k)).mpr
        (lt_of_le_of_lt (apply_le_sSup_range u k) hlt)) huniv
    linarith

private def admissibleSet (n : ℕ) (r s a b : ℝ) : Set (Fin n → ℝ) :=
  { u : Fin n → ℝ |
    (∀ k, 0 < u k) ∧ (∑ k, giniChi r s (u k) = 0) ∧ ∀ i j, a * u j ≤ b * u i }

private theorem ones_mem_admissibleSet {n : ℕ} (r s : ℝ) {a b : ℝ} (hab : a ≤ b) :
    (fun _ : Fin n ↦ (1 : ℝ)) ∈ admissibleSet n r s a b := by
  refine ⟨fun _ ↦ zero_lt_one, ?_, fun _ _ ↦ by linarith⟩
  simp [giniChi_one]

private theorem mem_Icc_of_mem_admissibleSet {n : ℕ} (hn : 1 ≤ n) {r s a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) {u : Fin n → ℝ} (hu : u ∈ admissibleSet n r s a b) :
    ∀ k, u k ∈ Set.Icc (a / b) (b / a) := by
  rcases hu with ⟨hu_pos, hsum, hineq⟩
  obtain ⟨hmin1, hmax1⟩ := sInf_range_le_one_and_one_le_sSup_range hn hu_pos hsum
  obtain ⟨i₀, hi₀⟩ := exists_eq_sInf_range hn u
  obtain ⟨j₁, hj₁⟩ := exists_eq_sSup_range hn u
  intro k
  constructor
  · rw [div_le_iff₀ hb]
    have h1 : a ≤ a * u j₁ := by
      have : a * 1 ≤ a * u j₁ := mul_le_mul_of_nonneg_left (hj₁.symm ▸ hmax1) ha.le
      linarith
    have h2 : a * u j₁ ≤ b * u k := hineq k j₁
    linarith
  · rw [le_div_iff₀ ha]
    have h1 : a * u k ≤ b * u i₀ := hineq i₀ k
    have h2 : b * u i₀ ≤ b := by
      have : b * u i₀ ≤ b * 1 := mul_le_mul_of_nonneg_left (hi₀.symm ▸ hmin1) hb.le
      linarith
    linarith

private theorem continuousOn_sum_giniChi {n : ℕ} (p q : ℝ) {K : Set (Fin n → ℝ)}
    (hKpos : ∀ v ∈ K, ∀ k, 0 < v k) :
    ContinuousOn (fun v : Fin n → ℝ ↦ ∑ k, giniChi p q (v k)) K := by
  refine continuousOn_finsetSum Finset.univ fun k _ ↦ ?_
  exact (continuousOn_giniChi p q).comp (continuous_apply k).continuousOn
    fun v hv ↦ hKpos v hv k

private theorem isCompact_admissibleSet {n : ℕ} (hn : 1 ≤ n) (r s : ℝ) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) :
    IsCompact (admissibleSet n r s a b) := by
  let K : Set (Fin n → ℝ) := Set.pi Set.univ fun _ : Fin n ↦ Set.Icc (a / b) (b / a)
  have hK_compact : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hdiv_pos : 0 < a / b := div_pos ha hb
  have hK_pos : ∀ v ∈ K, ∀ k, 0 < v k :=
    fun v hv k ↦ lt_of_lt_of_le hdiv_pos (hv k (Set.mem_univ k)).1
  have hH_cont : ContinuousOn (fun v : Fin n → ℝ ↦ ∑ k, giniChi r s (v k)) K :=
    continuousOn_sum_giniChi r s hK_pos
  have hclosed_eq :
      IsClosed (K ∩ (fun v : Fin n → ℝ ↦ ∑ k, giniChi r s (v k)) ⁻¹' {(0 : ℝ)}) :=
    hH_cont.preimage_isClosed_of_isClosed hK_compact.isClosed isClosed_singleton
  have hclosed_ineq :
      IsClosed (⋂ (i : Fin n) (j : Fin n), { v : Fin n → ℝ | a * v j ≤ b * v i }) :=
    isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
      isClosed_le (continuous_const.mul (continuous_apply j))
        (continuous_const.mul (continuous_apply i))
  have hadm_eq :
      admissibleSet n r s a b =
        (K ∩ (fun v : Fin n → ℝ ↦ ∑ k, giniChi r s (v k)) ⁻¹' {(0 : ℝ)}) ∩
          ⋂ (i : Fin n) (j : Fin n), { v : Fin n → ℝ | a * v j ≤ b * v i } := by
    ext u
    constructor
    · intro hu
      refine ⟨⟨fun k _ ↦ mem_Icc_of_mem_admissibleSet hn ha hb hu k, hu.2.1⟩, ?_⟩
      simp only [Set.mem_iInter, Set.mem_ofPred_eq]
      exact hu.2.2
    · rintro ⟨⟨huK, hu0⟩, hu_ineq⟩
      simp only [Set.mem_iInter, Set.mem_ofPred_eq] at hu_ineq
      exact ⟨hK_pos u huK, hu0, hu_ineq⟩
  rw [hadm_eq]
  exact hK_compact.of_isClosed_subset (hclosed_eq.inter hclosed_ineq)
    fun u hu ↦ hu.1.1

/-! ### One-dimensional derivatives for McShane's quadratic penalty functional -/

private theorem hasDerivAt_sq_comp {f : ℝ → ℝ} {f' t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun x : ℝ ↦ (f x) ^ 2) (2 * f t * f') t := by
  have hmul : HasDerivAt (fun x : ℝ ↦ f x * f x) (f' * f t + f t * f') t := hf.mul hf
  have hval : f' * f t + f t * f' = 2 * f t * f' := by ring
  rw [hval] at hmul
  exact hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ sq (f x))

private theorem hasDerivAt_max_zero_sq (t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (max 0 x) ^ 2) (2 * max 0 t) t := by
  rcases lt_trichotomy t 0 with hlt | rfl | hgt
  · have hev : (fun x : ℝ ↦ (max 0 x) ^ 2) =ᶠ[nhds t] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hlt] with x hx
      rw [max_eq_left (le_of_lt hx)]
      ring
    have hd : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) (2 * max 0 t) t := by
      rw [max_eq_left hlt.le, mul_zero]
      exact hasDerivAt_const t (0 : ℝ)
    exact hd.congr_of_eventuallyEq hev
  · rw [max_self, mul_zero, hasDerivAt_iff_tendsto_slope_left_right]
    constructor
    · have hleft : HasDerivWithinAt (fun x : ℝ ↦ (max 0 x) ^ 2) 0 (Set.Iio 0) 0 := by
        refine (hasDerivWithinAt_const (0 : ℝ) (Set.Iio 0) (0 : ℝ)).congr
          (fun x hx ↦ ?_) (by simp)
        rw [max_eq_left (le_of_lt hx)]
        ring
      rwa [hasDerivWithinAt_iff_tendsto_slope, Set.sdiff_singleton_eq_self (by simp)] at hleft
    · have hright : HasDerivWithinAt (fun x : ℝ ↦ (max 0 x) ^ 2) 0 (Set.Ioi 0) 0 := by
        have hpow : HasDerivWithinAt (fun x : ℝ ↦ x ^ 2) (2 * (0 : ℝ) * 1)
            (Set.Ioi 0) 0 := (hasDerivAt_sq_comp (hasDerivAt_id' (0 : ℝ))).hasDerivWithinAt
        rw [mul_zero, zero_mul] at hpow
        exact hpow.congr (fun x hx ↦ by rw [max_eq_right (le_of_lt hx)]) (by simp)
      rwa [hasDerivWithinAt_iff_tendsto_slope, Set.sdiff_singleton_eq_self (by simp)] at hright
  · have hev : (fun x : ℝ ↦ (max 0 x) ^ 2) =ᶠ[nhds t] fun x ↦ x ^ 2 := by
      filter_upwards [Ioi_mem_nhds hgt] with x hx
      rw [max_eq_right (le_of_lt hx)]
    have hd : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * max 0 t) t := by
      rw [max_eq_right hgt.le]
      have hpow := hasDerivAt_sq_comp (hasDerivAt_id' t)
      rwa [mul_one] at hpow
    exact hd.congr_of_eventuallyEq hev

private theorem max_zero_mul_min_zero (x : ℝ) : max 0 x * min 0 x = 0 := by
  rcases le_total x 0 with hx | hx <;> simp [hx]

private theorem hasDerivAt_update_apply {n : ℕ} (v : Fin n → ℝ) (k j : Fin n) (t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Function.update v k x j) (if j = k then 1 else 0) t := by
  by_cases hjk : j = k
  · subst hjk
    rw [ite_eq_left rfl]
    exact (hasDerivAt_id' t).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x ↦ Function.update_self j x v)
  · rw [ite_eq_right hjk]
    exact (hasDerivAt_const t (v j)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x ↦ Function.update_of_ne hjk x v)

private theorem hasDerivAt_sum_giniChi_update {n : ℕ} (p q : ℝ) (v : Fin n → ℝ)
    (k : Fin n) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun x : ℝ ↦ ∑ i, giniChi p q (Function.update v k x i))
      (deriv (giniChi p q) t) t := by
  have hsum : HasDerivAt (fun x : ℝ ↦ ∑ i, giniChi p q (Function.update v k x i))
      (∑ i : Fin n, if i = k then deriv (giniChi p q) t else 0) t := by
    refine HasDerivAt.fun_sum fun i _ ↦ ?_
    by_cases hik : i = k
    · subst hik
      rw [ite_eq_left rfl]
      exact (differentiableAt_giniChi ht).hasDerivAt.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun x ↦ congrArg (giniChi p q) (Function.update_self i x v))
    · rw [ite_eq_right hik]
      exact (hasDerivAt_const t (giniChi p q (v i))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun x ↦
          congrArg (giniChi p q) (Function.update_of_ne hik x v))
  have hval : (∑ i : Fin n, if i = k then deriv (giniChi p q) t else 0) =
      deriv (giniChi p q) t := by simp
  rwa [hval] at hsum

private noncomputable def penaltyFunc {n : ℕ} (uStar : Fin n → ℝ) (r s p q a b cPen : ℝ)
    (v : Fin n → ℝ) : ℝ :=
  (∑ i, giniChi p q (v i)) + (1 / 2) * (∑ i, (v i - uStar i) ^ 2) +
    (cPen / 2) * (∑ i, giniChi r s (v i)) ^ 2 +
    (cPen / 2) * ∑ i, ∑ j, (max 0 (a * v j - b * v i)) ^ 2

private theorem hasDerivAt_penaltyFunc_update {n : ℕ} (uStar : Fin n → ℝ)
    (r s p q a b cPen : ℝ) {v : Fin n → ℝ} (k : Fin n) (hv : 0 < v k) :
    HasDerivAt (fun x : ℝ ↦ penaltyFunc uStar r s p q a b cPen (Function.update v k x))
      (deriv (giniChi p q) (v k) + (v k - uStar k) +
        (cPen * ∑ i, giniChi r s (v i)) * deriv (giniChi r s) (v k) +
        a * (∑ i, cPen * max 0 (a * v k - b * v i)) -
        b * (∑ j, cPen * max 0 (a * v j - b * v k))) (v k) := by
  have hd_pq := hasDerivAt_sum_giniChi_update p q v k hv
  have hd_sq : HasDerivAt
      (fun x : ℝ ↦ (1 / 2 : ℝ) * ∑ i, (Function.update v k x i - uStar i) ^ 2)
      (v k - uStar k) (v k) := by
    have hsum : HasDerivAt (fun x : ℝ ↦ ∑ i, (Function.update v k x i - uStar i) ^ 2)
        (∑ i : Fin n, if i = k then 2 * (v k - uStar k) else 0) (v k) := by
      refine HasDerivAt.fun_sum fun i _ ↦ ?_
      by_cases hik : i = k
      · subst hik
        rw [ite_eq_left rfl]
        have hpow := hasDerivAt_sq_comp ((hasDerivAt_id' (v i)).sub_const (uStar i))
        rw [mul_one] at hpow
        exact hpow.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦
          congrArg (fun z : ℝ ↦ (z - uStar i) ^ 2) (Function.update_self i x v))
      · rw [ite_eq_right hik]
        exact (hasDerivAt_const (v k) ((v i - uStar i) ^ 2)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun x ↦
            congrArg (fun z : ℝ ↦ (z - uStar i) ^ 2) (Function.update_of_ne hik x v))
    have hmul := hsum.const_mul (1 / 2 : ℝ)
    have hval : (1 / 2 : ℝ) * (∑ i : Fin n, if i = k then 2 * (v k - uStar k) else 0) =
        v k - uStar k := by
      rw [Finset.sum_ite_eq' Finset.univ k, ite_eq_left (Finset.mem_univ k)]
      ring
    rwa [hval] at hmul
  have hd_rs_inner := hasDerivAt_sum_giniChi_update r s v k hv
  have hd_rs : HasDerivAt
      (fun x : ℝ ↦ (cPen / 2) * (∑ i, giniChi r s (Function.update v k x i)) ^ 2)
      ((cPen * ∑ i, giniChi r s (v i)) * deriv (giniChi r s) (v k)) (v k) := by
    have hmul := (hasDerivAt_sq_comp hd_rs_inner).const_mul (cPen / 2)
    have hval : (cPen / 2) *
        (2 * (∑ i, giniChi r s (Function.update v k (v k) i)) * deriv (giniChi r s) (v k)) =
        (cPen * ∑ i, giniChi r s (v i)) * deriv (giniChi r s) (v k) := by
      rw [Function.update_eq_self]
      ring
    rwa [hval] at hmul
  have hd_ineq : HasDerivAt
      (fun x : ℝ ↦ (cPen / 2) * ∑ i, ∑ j,
        (max 0 (a * Function.update v k x j - b * Function.update v k x i)) ^ 2)
      (a * (∑ i, cPen * max 0 (a * v k - b * v i)) -
        b * (∑ j, cPen * max 0 (a * v j - b * v k))) (v k) := by
    have hdouble : HasDerivAt
        (fun x : ℝ ↦ ∑ i, ∑ j,
          (max 0 (a * Function.update v k x j - b * Function.update v k x i)) ^ 2)
        (∑ i : Fin n, ∑ j : Fin n,
          2 * max 0 (a * v j - b * v i) *
            (a * (if j = k then 1 else 0) - b * (if i = k then 1 else 0))) (v k) := by
      refine HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦ ?_
      have hlin : HasDerivAt
          (fun x : ℝ ↦ a * Function.update v k x j - b * Function.update v k x i)
          (a * (if j = k then 1 else 0) - b * (if i = k then 1 else 0)) (v k) :=
        ((hasDerivAt_update_apply v k j (v k)).const_mul a).sub
          ((hasDerivAt_update_apply v k i (v k)).const_mul b)
      have hcomp := (hasDerivAt_max_zero_sq
        (a * Function.update v k (v k) j - b * Function.update v k (v k) i)).comp (v k) hlin
      rw [Function.update_eq_self] at hcomp
      exact hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
    have hmul := hdouble.const_mul (cPen / 2)
    have hval :
        (cPen / 2) * (∑ i : Fin n, ∑ j : Fin n,
          2 * max 0 (a * v j - b * v i) *
            (a * (if j = k then 1 else 0) - b * (if i = k then 1 else 0))) =
        a * (∑ i, cPen * max 0 (a * v k - b * v i)) -
          b * (∑ j, cPen * max 0 (a * v j - b * v k)) := by
      rw [Finset.mul_sum]
      have hsplit :
          (∑ i : Fin n, (cPen / 2) * ∑ j : Fin n,
            2 * max 0 (a * v j - b * v i) *
              (a * (if j = k then 1 else 0) - b * (if i = k then 1 else 0))) =
            (∑ i : Fin n, ∑ j : Fin n,
              if j = k then a * (cPen * max 0 (a * v j - b * v i)) else 0) -
            (∑ i : Fin n, ∑ j : Fin n,
              if i = k then b * (cPen * max 0 (a * v j - b * v i)) else 0) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs <;> ring
      rw [hsplit]
      have hfirst :
          (∑ i : Fin n, ∑ j : Fin n,
            if j = k then a * (cPen * max 0 (a * v j - b * v i)) else 0) =
            a * ∑ i : Fin n, cPen * max 0 (a * v k - b * v i) := by
        simp [Finset.mul_sum]
      have hsecond :
          (∑ i : Fin n, ∑ j : Fin n,
            if i = k then b * (cPen * max 0 (a * v j - b * v i)) else 0) =
            b * ∑ j : Fin n, cPen * max 0 (a * v j - b * v k) := by
        have h1 : ∀ i : Fin n,
            (∑ j : Fin n, if i = k then b * (cPen * max 0 (a * v j - b * v i)) else 0) =
              if i = k then ∑ j : Fin n, b * (cPen * max 0 (a * v j - b * v i)) else 0 := by
          intro i
          split_ifs <;> simp
        simp_rw [h1]
        simp [Finset.mul_sum]
      rw [hfirst, hsecond]
    rwa [hval] at hmul
  have htot := ((hd_pq.add hd_sq).add hd_rs).add hd_ineq
  have htot_val :
      deriv (giniChi p q) (v k) + (v k - uStar k) +
        (cPen * ∑ i, giniChi r s (v i)) * deriv (giniChi r s) (v k) +
        (a * (∑ i, cPen * max 0 (a * v k - b * v i)) -
          b * (∑ j, cPen * max 0 (a * v j - b * v k))) =
      deriv (giniChi p q) (v k) + (v k - uStar k) +
        (cPen * ∑ i, giniChi r s (v i)) * deriv (giniChi r s) (v k) +
        a * (∑ i, cPen * max 0 (a * v k - b * v i)) -
        b * (∑ j, cPen * max 0 (a * v j - b * v k)) := by
    ring
  rw [htot_val] at htot
  exact htot.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)

/-! ### McShane quadratic-penalty Fritz John multipliers on the admissible set -/

private theorem fritz_john_admissibleSet {n : ℕ} (hn : 1 ≤ n) {r s p q a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) {uStar : Fin n → ℝ}
    (huStar : uStar ∈ admissibleSet n r s a b)
    (hmin : IsMinOn (fun u : Fin n → ℝ ↦ ∑ k, giniChi p q (u k))
      (admissibleSet n r s a b) uStar) :
    ∃ (lam mu : ℝ) (nu : Fin n → Fin n → ℝ),
      0 ≤ lam ∧
      (∀ i j, 0 ≤ nu i j) ∧
      lam + |mu| + (∑ i, ∑ j, nu i j) = 1 ∧
      (∀ i j, nu i j * (a * uStar j - b * uStar i) = 0) ∧
      ∀ k, lam * deriv (giniChi p q) (uStar k) + mu * deriv (giniChi r s) (uStar k) +
        a * (∑ i, nu i k) - b * (∑ j, nu k j) = 0 := by
  have huStar_box := mem_Icc_of_mem_admissibleSet hn ha hb huStar
  let δ : ℝ := a / (2 * b)
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  let B : Set (Fin n → ℝ) :=
    Set.pi Set.univ fun k : Fin n ↦ Set.Icc (uStar k - δ) (uStar k + δ)
  have hB_compact : IsCompact B := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have huStar_B : uStar ∈ B := fun k _ ↦ ⟨by linarith, by linarith⟩
  have hB_pos : ∀ v ∈ B, ∀ k, 0 < v k := by
    intro v hv k
    have hlo : uStar k - δ ≤ v k := (hv k (Set.mem_univ k)).1
    have hu_lo : a / b ≤ uStar k := (huStar_box k).1
    have hhalf : a / b - δ = a / (2 * b) := by dsimp only [δ]; field_simp; ring
    linarith
  let F : (Fin n → ℝ) → ℝ := fun v ↦ ∑ k, giniChi p q (v k)
  let H : (Fin n → ℝ) → ℝ := fun v ↦ ∑ k, giniChi r s (v k)
  have hF_cont : ContinuousOn F B := continuousOn_sum_giniChi p q hB_pos
  have hH_cont : ContinuousOn H B := continuousOn_sum_giniChi r s hB_pos
  obtain ⟨w₀, hw₀B, hw₀_min⟩ := hB_compact.exists_isMinOn ⟨uStar, huStar_B⟩ hF_cont
  let C : ℝ := F uStar - F w₀
  have hΦ_cont : ∀ m : ℕ, ContinuousOn (penaltyFunc uStar r s p q a b ((m : ℝ) + 1)) B := by
    intro m
    have hsq : ContinuousOn (fun v : Fin n → ℝ ↦ (1 / 2 : ℝ) * ∑ i, (v i - uStar i) ^ 2) B :=
      continuousOn_const.mul (continuousOn_finsetSum _ fun i _ ↦
        ((continuous_apply i).sub continuous_const).continuousOn.pow 2)
    have hrs : ContinuousOn (fun v : Fin n → ℝ ↦ (((m : ℝ) + 1) / 2) * (H v) ^ 2) B :=
      continuousOn_const.mul (hH_cont.pow 2)
    have hineq : ContinuousOn (fun v : Fin n → ℝ ↦ (((m : ℝ) + 1) / 2) *
        ∑ i, ∑ j, (max 0 (a * v j - b * v i)) ^ 2) B :=
      continuousOn_const.mul (continuousOn_finsetSum _ fun i _ ↦
        continuousOn_finsetSum _ fun j _ ↦
          (continuous_const.max ((continuous_const.mul (continuous_apply j)).sub
            (continuous_const.mul (continuous_apply i)))).continuousOn.pow 2)
    exact ((hF_cont.add hsq).add hrs).add hineq
  have hΦ_uStar : ∀ m : ℕ, penaltyFunc uStar r s p q a b ((m : ℝ) + 1) uStar = F uStar := by
    intro m
    have hH0 : H uStar = 0 := huStar.2.1
    have hmax0 : ∀ i j, max 0 (a * uStar j - b * uStar i) = 0 :=
      fun i j ↦ max_eq_left (sub_nonpos.mpr (huStar.2.2 i j))
    simp [penaltyFunc, F, H, hH0, hmax0]
  choose v hvB hv_min using fun m : ℕ ↦
    hB_compact.exists_isMinOn ⟨uStar, huStar_B⟩ (hΦ_cont m)
  have hv_le_uStar : ∀ m : ℕ, penaltyFunc uStar r s p q a b ((m : ℝ) + 1) (v m) ≤ F uStar := by
    intro m
    rw [← hΦ_uStar m]
    exact isMinOn_iff.mp (hv_min m) uStar huStar_B
  have hpen_bounds : ∀ m : ℕ,
      F (v m) + (1 / 2) * (∑ k, (v m k - uStar k) ^ 2) ≤ F uStar ∧
      (H (v m)) ^ 2 ≤ 2 * C / ((m : ℝ) + 1) ∧
      ∀ i j, (max 0 (a * v m j - b * v m i)) ^ 2 ≤ 2 * C / ((m : ℝ) + 1) := by
    intro m
    have hm_pos : 0 < (m : ℝ) + 1 := by positivity
    have hsq_nonneg : 0 ≤ ∑ k, (v m k - uStar k) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hrs_nonneg : 0 ≤ (H (v m)) ^ 2 := sq_nonneg _
    have hineq_nonneg : 0 ≤ ∑ i, ∑ j, (max 0 (a * v m j - b * v m i)) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have htot := hv_le_uStar m
    dsimp only [penaltyFunc] at htot
    have hFw₀ : F w₀ ≤ F (v m) := isMinOn_iff.mp hw₀_min (v m) (hvB m)
    refine ⟨by nlinarith, ?_, fun i j ↦ ?_⟩
    · rw [le_div_iff₀ hm_pos]
      dsimp only [C]
      nlinarith
    · rw [le_div_iff₀ hm_pos]
      have hterm : (max 0 (a * v m j - b * v m i)) ^ 2 ≤
          ∑ i', ∑ j', (max 0 (a * v m j' - b * v m i')) ^ 2 := by
        have h1 : (max 0 (a * v m j - b * v m i)) ^ 2 ≤
            ∑ j', (max 0 (a * v m j' - b * v m i)) ^ 2 :=
          Finset.single_le_sum (f := fun j' : Fin n ↦ (max 0 (a * v m j' - b * v m i)) ^ 2)
            (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
        have h2 : ∑ j', (max 0 (a * v m j' - b * v m i)) ^ 2 ≤
            ∑ i', ∑ j', (max 0 (a * v m j' - b * v m i')) ^ 2 :=
          Finset.single_le_sum
            (f := fun i' : Fin n ↦ ∑ j', (max 0 (a * v m j' - b * v m i')) ^ 2)
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
        exact h1.trans h2
      dsimp only [C]
      nlinarith
  obtain ⟨vBar, hvBarB, φ, hφ_mono, hv_sub_lim⟩ := hB_compact.isSeqCompact hvB
  have hzero_bound : Filter.Tendsto (fun l : ℕ ↦ 2 * C / ((φ l : ℝ) + 1))
      Filter.atTop (nhds 0) := by
    have hinv : Filter.Tendsto (fun l : ℕ ↦ 1 / ((l : ℝ) + 1)) Filter.atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hsub_inv : Filter.Tendsto (fun l : ℕ ↦ 1 / ((φ l : ℝ) + 1)) Filter.atTop (nhds 0) :=
      hinv.comp hφ_mono.tendsto_atTop
    have heq : (fun l : ℕ ↦ 2 * C / ((φ l : ℝ) + 1)) =
        fun l : ℕ ↦ (2 * C) * (1 / ((φ l : ℝ) + 1)) := by ext l; ring
    rw [heq]
    simpa using tendsto_const_nhds.mul hsub_inv
  have hv_nhdsWithin : Filter.Tendsto (v ∘ φ) Filter.atTop (nhdsWithin vBar B) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hv_sub_lim
      (Filter.Eventually.of_forall fun l ↦ hvB (φ l))
  have hH_vBar : H vBar = 0 := by
    have hsq_lim1 : Filter.Tendsto (fun l : ℕ ↦ (H (v (φ l))) ^ 2) Filter.atTop
        (nhds ((H vBar) ^ 2)) :=
      ((hH_cont vBar hvBarB).tendsto.comp hv_nhdsWithin).pow 2
    have hsq_lim0 : Filter.Tendsto (fun l : ℕ ↦ (H (v (φ l))) ^ 2) Filter.atTop (nhds 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hzero_bound
        (fun l ↦ sq_nonneg _) (fun l ↦ (hpen_bounds (φ l)).2.1)
    exact sq_eq_zero_iff.mp (tendsto_nhds_unique hsq_lim1 hsq_lim0)
  have hineq_vBar : ∀ i j, a * vBar j ≤ b * vBar i := by
    intro i j
    have hmax_lim1 : Filter.Tendsto
        (fun l : ℕ ↦ (max 0 (a * v (φ l) j - b * v (φ l) i)) ^ 2) Filter.atTop
        (nhds ((max 0 (a * vBar j - b * vBar i)) ^ 2)) := by
      have hlin_lim : Filter.Tendsto (fun l : ℕ ↦ a * v (φ l) j - b * v (φ l) i)
          Filter.atTop (nhds (a * vBar j - b * vBar i)) :=
        (tendsto_const_nhds.mul ((continuous_apply j).tendsto vBar |>.comp hv_sub_lim)).sub
          (tendsto_const_nhds.mul ((continuous_apply i).tendsto vBar |>.comp hv_sub_lim))
      exact (tendsto_const_nhds.max hlin_lim).pow 2
    have hmax_lim0 : Filter.Tendsto
        (fun l : ℕ ↦ (max 0 (a * v (φ l) j - b * v (φ l) i)) ^ 2) Filter.atTop (nhds 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hzero_bound
        (fun l ↦ sq_nonneg _) (fun l ↦ (hpen_bounds (φ l)).2.2 i j)
    have hmax0 : max 0 (a * vBar j - b * vBar i) = 0 :=
      sq_eq_zero_iff.mp (tendsto_nhds_unique hmax_lim1 hmax_lim0)
    have hle0 : a * vBar j - b * vBar i ≤ 0 := by
      have := le_max_right 0 (a * vBar j - b * vBar i)
      linarith
    linarith
  have hvBar_adm : vBar ∈ admissibleSet n r s a b :=
    ⟨hB_pos vBar hvBarB, hH_vBar, hineq_vBar⟩
  have hvBar_eq : vBar = uStar := by
    have hF_ge : F uStar ≤ F vBar := isMinOn_iff.mp hmin vBar hvBar_adm
    have hlim_lhs : Filter.Tendsto
        (fun l : ℕ ↦ F (v (φ l)) + (1 / 2) * ∑ k, (v (φ l) k - uStar k) ^ 2)
        Filter.atTop (nhds (F vBar + (1 / 2) * ∑ k, (vBar k - uStar k) ^ 2)) := by
      have hF_lim := (hF_cont vBar hvBarB).tendsto.comp hv_nhdsWithin
      have hsq_lim : Filter.Tendsto (fun l : ℕ ↦ ∑ k, (v (φ l) k - uStar k) ^ 2)
          Filter.atTop (nhds (∑ k, (vBar k - uStar k) ^ 2)) :=
        tendsto_finsetSum _ fun k _ ↦
          (((continuous_apply k).tendsto vBar |>.comp hv_sub_lim).sub tendsto_const_nhds).pow 2
      exact hF_lim.add (tendsto_const_nhds.mul hsq_lim)
    have hle_lim : F vBar + (1 / 2) * (∑ k, (vBar k - uStar k) ^ 2) ≤ F uStar :=
      le_of_tendsto hlim_lhs (Filter.Eventually.of_forall fun l ↦ (hpen_bounds (φ l)).1)
    have hsum_le : ∑ k, (vBar k - uStar k) ^ 2 ≤ 0 := by linarith
    have hsum_eq : ∑ k, (vBar k - uStar k) ^ 2 = 0 :=
      le_antisymm hsum_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hall_zero : ∀ k ∈ (Finset.univ : Finset (Fin n)), (vBar k - uStar k) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum_eq
    ext k
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (hall_zero k (Finset.mem_univ k)))
  rw [hvBar_eq] at hv_sub_lim
  have hev_Ioo : ∀ᶠ l in Filter.atTop,
      ∀ k : Fin n, v (φ l) k ∈ Set.Ioo (uStar k - δ) (uStar k + δ) := by
    rw [Filter.eventually_all]
    intro k
    have hk_lim : Filter.Tendsto (fun l : ℕ ↦ v (φ l) k) Filter.atTop (nhds (uStar k)) :=
      (continuous_apply k).tendsto uStar |>.comp hv_sub_lim
    exact hk_lim.eventually (Ioo_mem_nhds (by linarith) (by linarith))
  obtain ⟨L₀, hL₀⟩ := Filter.eventually_atTop.mp hev_Ioo
  let idx : ℕ → ℕ := fun l ↦ φ (l + L₀)
  let w : ℕ → Fin n → ℝ := fun l ↦ v (idx l)
  let cPen : ℕ → ℝ := fun l ↦ (idx l : ℝ) + 1
  have hw_lim : Filter.Tendsto w Filter.atTop (nhds uStar) :=
    hv_sub_lim.comp (Filter.tendsto_add_atTop_nat L₀)
  have hw_Ioo : ∀ l k, w l k ∈ Set.Ioo (uStar k - δ) (uStar k + δ) :=
    fun l k ↦ hL₀ (l + L₀) (Nat.le_add_left L₀ l) k
  have hw_pos : ∀ l k, 0 < w l k := fun l k ↦ hB_pos (w l) (hvB (idx l)) k
  let muTilde : ℕ → ℝ := fun l ↦ cPen l * H (w l)
  let nuTilde : ℕ → Fin n → Fin n → ℝ :=
    fun l i j ↦ cPen l * max 0 (a * w l j - b * w l i)
  have hnuTilde_nonneg : ∀ l i j, 0 ≤ nuTilde l i j := by
    intro l i j
    dsimp only [nuTilde, cPen]
    positivity
  have hstat_unnorm : ∀ l k,
      deriv (giniChi p q) (w l k) + (w l k - uStar k) +
        muTilde l * deriv (giniChi r s) (w l k) +
        a * (∑ i, nuTilde l i k) - b * (∑ j, nuTilde l k j) = 0 := by
    intro l k
    have hloc : IsLocalMin
        (fun x : ℝ ↦ penaltyFunc uStar r s p q a b (cPen l) (Function.update (w l) k x))
        (w l k) := by
      have hmem_nhds : Set.Ioo (uStar k - δ) (uStar k + δ) ∈ nhds (w l k) :=
        Ioo_mem_nhds (hw_Ioo l k).1 (hw_Ioo l k).2
      refine Filter.eventually_of_mem hmem_nhds fun x hx ↦ ?_
      have hupd_B : Function.update (w l) k x ∈ B := by
        intro j _
        by_cases hjk : j = k
        · subst hjk
          rw [Function.update_self]
          exact ⟨hx.1.le, hx.2.le⟩
        · rw [Function.update_of_ne hjk]
          exact hvB (idx l) j (Set.mem_univ j)
      simpa [Function.update_eq_self] using isMinOn_iff.mp (hv_min (idx l)) _ hupd_B
    exact hloc.hasDerivAt_eq_zero
      (hasDerivAt_penaltyFunc_update uStar r s p q a b (cPen l) k (hw_pos l k))
  let S : ℕ → ℝ := fun l ↦ 1 + |muTilde l| + ∑ i, ∑ j, nuTilde l i j
  have hS_ge_one : ∀ l, 1 ≤ S l := by
    intro l
    have hsum_nonneg : 0 ≤ ∑ i, ∑ j, nuTilde l i j :=
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hnuTilde_nonneg l i j
    have habs : 0 ≤ |muTilde l| := abs_nonneg _
    dsimp only [S]
    linarith
  have hS_pos : ∀ l, 0 < S l := fun l ↦ lt_of_lt_of_le zero_lt_one (hS_ge_one l)
  let multSeq : ℕ → ℝ × ℝ × (Fin n → Fin n → ℝ) :=
    fun l ↦ (1 / S l, muTilde l / S l, fun i j ↦ nuTilde l i j / S l)
  let Kmult : Set (ℝ × ℝ × (Fin n → Fin n → ℝ)) :=
    Set.Icc (0 : ℝ) 1 ×ˢ
      (Set.Icc (-1 : ℝ) 1 ×ˢ
        Set.pi Set.univ fun _ : Fin n ↦ Set.pi Set.univ fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1)
  have hKmult_compact : IsCompact Kmult :=
    isCompact_Icc.prod
      (isCompact_Icc.prod (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc))
  have hmult_mem : ∀ l, multSeq l ∈ Kmult := by
    intro l
    have hSl_pos := hS_pos l
    have hSl_ge := hS_ge_one l
    have hsum_nonneg : 0 ≤ ∑ i, ∑ j, nuTilde l i j :=
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hnuTilde_nonneg l i j
    refine ⟨⟨by positivity, div_le_one_of_le₀ hSl_ge hSl_pos.le⟩,
      ⟨?_, ?_⟩, fun i _ j _ ↦ ⟨div_nonneg (hnuTilde_nonneg l i j) hSl_pos.le, ?_⟩⟩
    · rw [le_div_iff₀ hSl_pos]
      have := neg_abs_le (muTilde l)
      dsimp only [S] at hSl_pos ⊢
      linarith
    · rw [div_le_iff₀ hSl_pos]
      have := le_abs_self (muTilde l)
      dsimp only [S]
      linarith
    · refine div_le_one_of_le₀ ?_ hSl_pos.le
      have h1 : nuTilde l i j ≤ ∑ j', nuTilde l i j' :=
        Finset.single_le_sum (fun j' _ ↦ hnuTilde_nonneg l i j') (Finset.mem_univ j)
      have h2 : ∑ j', nuTilde l i j' ≤ ∑ i', ∑ j', nuTilde l i' j' :=
        Finset.single_le_sum (fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦ hnuTilde_nonneg l i' j')
          (Finset.mem_univ i)
      have habs : 0 ≤ |muTilde l| := abs_nonneg _
      dsimp only [S]
      linarith
  obtain ⟨⟨lam, mu, nu⟩, hlim_mem, ψ, hψ_mono, hψ_lim⟩ := hKmult_compact.isSeqCompact hmult_mem
  have hlam_lim : Filter.Tendsto (fun m ↦ (multSeq (ψ m)).1) Filter.atTop (nhds lam) :=
    continuous_fst.tendsto _ |>.comp hψ_lim
  have hmu_lim : Filter.Tendsto (fun m ↦ (multSeq (ψ m)).2.1) Filter.atTop (nhds mu) :=
    (continuous_fst.comp continuous_snd).tendsto _ |>.comp hψ_lim
  have hnu_lim : ∀ i j, Filter.Tendsto (fun m ↦ (multSeq (ψ m)).2.2 i j)
      Filter.atTop (nhds (nu i j)) := by
    intro i j
    exact ((continuous_apply j).comp ((continuous_apply i).comp
      (continuous_snd.comp continuous_snd))).tendsto _ |>.comp hψ_lim
  have hw_ψ : ∀ k, Filter.Tendsto (fun m ↦ w (ψ m) k) Filter.atTop (nhds (uStar k)) :=
    fun k ↦ ((continuous_apply k).tendsto uStar |>.comp hw_lim).comp hψ_mono.tendsto_atTop
  refine ⟨lam, mu, nu, hlim_mem.1.1,
    fun i j ↦ (hlim_mem.2.2 i (Set.mem_univ i) j (Set.mem_univ j)).1, ?_, ?_, ?_⟩
  · have hnorm_one : ∀ m : ℕ,
        (multSeq (ψ m)).1 + |(multSeq (ψ m)).2.1| +
          (∑ i, ∑ j, (multSeq (ψ m)).2.2 i j) = 1 := by
      intro m
      have hSne : S (ψ m) ≠ 0 := (hS_pos (ψ m)).ne'
      have habs_div : |muTilde (ψ m) / S (ψ m)| = |muTilde (ψ m)| / S (ψ m) := by
        rw [abs_div, abs_of_pos (hS_pos (ψ m))]
      dsimp only [multSeq]
      rw [habs_div]
      simp_rw [← Finset.sum_div]
      have htot : 1 / S (ψ m) + |muTilde (ψ m)| / S (ψ m) +
          (∑ i, ∑ j, nuTilde (ψ m) i j) / S (ψ m) = S (ψ m) / S (ψ m) := by
        dsimp only [S]
        ring
      rw [htot, div_self hSne]
    have hnorm_lim : Filter.Tendsto
        (fun m : ℕ ↦ (multSeq (ψ m)).1 + |(multSeq (ψ m)).2.1| +
          ∑ i, ∑ j, (multSeq (ψ m)).2.2 i j)
        Filter.atTop (nhds (lam + |mu| + ∑ i, ∑ j, nu i j)) :=
      (hlam_lim.add hmu_lim.abs).add
        (tendsto_finsetSum _ fun i _ ↦ tendsto_finsetSum _ fun j _ ↦ hnu_lim i j)
    have hconst1 : Filter.Tendsto
        (fun m : ℕ ↦ (multSeq (ψ m)).1 + |(multSeq (ψ m)).2.1| +
          ∑ i, ∑ j, (multSeq (ψ m)).2.2 i j)
        Filter.atTop (nhds 1) := by
      simp_rw [hnorm_one]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique hnorm_lim hconst1
  · intro i j
    have hcompl_seq : ∀ m : ℕ,
        (multSeq (ψ m)).2.2 i j * min 0 (a * w (ψ m) j - b * w (ψ m) i) = 0 := by
      intro m
      dsimp only [multSeq, nuTilde]
      have hprod := max_zero_mul_min_zero (a * w (ψ m) j - b * w (ψ m) i)
      calc
        cPen (ψ m) * max 0 (a * w (ψ m) j - b * w (ψ m) i) / S (ψ m) *
            min 0 (a * w (ψ m) j - b * w (ψ m) i) =
          (cPen (ψ m) / S (ψ m)) *
            (max 0 (a * w (ψ m) j - b * w (ψ m) i) *
              min 0 (a * w (ψ m) j - b * w (ψ m) i)) := by ring
        _ = 0 := by rw [hprod, mul_zero]
    have hmin_lim : Filter.Tendsto
        (fun m : ℕ ↦ min 0 (a * w (ψ m) j - b * w (ψ m) i)) Filter.atTop
        (nhds (min 0 (a * uStar j - b * uStar i))) :=
      tendsto_const_nhds.min
        ((tendsto_const_nhds.mul (hw_ψ j)).sub (tendsto_const_nhds.mul (hw_ψ i)))
    have hprod_lim := (hnu_lim i j).mul hmin_lim
    have hconst0 : Filter.Tendsto
        (fun m : ℕ ↦ (multSeq (ψ m)).2.2 i j * min 0 (a * w (ψ m) j - b * w (ψ m) i))
        Filter.atTop (nhds 0) := by
      simp_rw [hcompl_seq]
      exact tendsto_const_nhds
    have hzero : nu i j * min 0 (a * uStar j - b * uStar i) = 0 :=
      tendsto_nhds_unique hprod_lim hconst0
    rwa [min_eq_right (sub_nonpos.mpr (huStar.2.2 i j))] at hzero
  · intro k
    have hstat_seq : ∀ m : ℕ,
        (multSeq (ψ m)).1 * deriv (giniChi p q) (w (ψ m) k) +
          (multSeq (ψ m)).1 * (w (ψ m) k - uStar k) +
          (multSeq (ψ m)).2.1 * deriv (giniChi r s) (w (ψ m) k) +
          a * (∑ i, (multSeq (ψ m)).2.2 i k) -
          b * (∑ j, (multSeq (ψ m)).2.2 k j) = 0 := by
      intro m
      have hun := hstat_unnorm (ψ m) k
      dsimp only [multSeq]
      simp_rw [← Finset.sum_div]
      have hdiv :
          1 / S (ψ m) * deriv (giniChi p q) (w (ψ m) k) +
            1 / S (ψ m) * (w (ψ m) k - uStar k) +
            muTilde (ψ m) / S (ψ m) * deriv (giniChi r s) (w (ψ m) k) +
            a * ((∑ i, nuTilde (ψ m) i k) / S (ψ m)) -
            b * ((∑ j, nuTilde (ψ m) k j) / S (ψ m)) =
          (deriv (giniChi p q) (w (ψ m) k) + (w (ψ m) k - uStar k) +
            muTilde (ψ m) * deriv (giniChi r s) (w (ψ m) k) +
            a * (∑ i, nuTilde (ψ m) i k) - b * (∑ j, nuTilde (ψ m) k j)) / S (ψ m) := by
        ring
      rw [hdiv, hun, zero_div]
    have hw_nhds_pos : Filter.Tendsto (fun m ↦ w (ψ m) k) Filter.atTop
        (nhdsWithin (uStar k) (Set.Ioi 0)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hw_ψ k)
        (Filter.Eventually.of_forall fun m ↦ hw_pos (ψ m) k)
    have hdpq_lim : Filter.Tendsto (fun m ↦ deriv (giniChi p q) (w (ψ m) k))
        Filter.atTop (nhds (deriv (giniChi p q) (uStar k))) :=
      (continuousOn_deriv_giniChi p q (uStar k) (huStar.1 k)).tendsto.comp hw_nhds_pos
    have hdrs_lim : Filter.Tendsto (fun m ↦ deriv (giniChi r s) (w (ψ m) k))
        Filter.atTop (nhds (deriv (giniChi r s) (uStar k))) :=
      (continuousOn_deriv_giniChi r s (uStar k) (huStar.1 k)).tendsto.comp hw_nhds_pos
    have hpen_term_lim : Filter.Tendsto
        (fun m ↦ (multSeq (ψ m)).1 * (w (ψ m) k - uStar k))
        Filter.atTop (nhds (lam * (uStar k - uStar k))) :=
      hlam_lim.mul ((hw_ψ k).sub tendsto_const_nhds)
    have htot_lim : Filter.Tendsto
        (fun m : ℕ ↦ (multSeq (ψ m)).1 * deriv (giniChi p q) (w (ψ m) k) +
          (multSeq (ψ m)).1 * (w (ψ m) k - uStar k) +
          (multSeq (ψ m)).2.1 * deriv (giniChi r s) (w (ψ m) k) +
          a * (∑ i, (multSeq (ψ m)).2.2 i k) -
          b * (∑ j, (multSeq (ψ m)).2.2 k j))
        Filter.atTop
        (nhds (lam * deriv (giniChi p q) (uStar k) + lam * (uStar k - uStar k) +
          mu * deriv (giniChi r s) (uStar k) +
          a * (∑ i, nu i k) - b * (∑ j, nu k j))) :=
      ((((hlam_lim.mul hdpq_lim).add hpen_term_lim).add (hmu_lim.mul hdrs_lim)).add
        (tendsto_const_nhds.mul (tendsto_finsetSum Finset.univ fun i _ ↦ hnu_lim i k))).sub
        (tendsto_const_nhds.mul (tendsto_finsetSum Finset.univ fun j _ ↦ hnu_lim k j))
    have hconst0 : Filter.Tendsto
        (fun m : ℕ ↦ (multSeq (ψ m)).1 * deriv (giniChi p q) (w (ψ m) k) +
          (multSeq (ψ m)).1 * (w (ψ m) k - uStar k) +
          (multSeq (ψ m)).2.1 * deriv (giniChi r s) (w (ψ m) k) +
          a * (∑ i, (multSeq (ψ m)).2.2 i k) -
          b * (∑ j, (multSeq (ψ m)).2.2 k j))
        Filter.atTop (nhds 0) := by
      simp_rw [hstat_seq]
      exact tendsto_const_nhds
    have heq0 := tendsto_nhds_unique htot_lim hconst0
    linarith

/-! ### Reduction from Fritz John multipliers to the three Lagrange branches -/

private theorem lagrange_branches_of_fritz_john {n : ℕ} (hn : 1 ≤ n) {r s p q a b : ℝ}
    (ha : 0 < a) (hab : a < b) {u : Fin n → ℝ}
    (hu : u ∈ admissibleSet n r s a b)
    {lam mu : ℝ} {nu : Fin n → Fin n → ℝ}
    (hlam : 0 ≤ lam) (hnu : ∀ i j, 0 ≤ nu i j)
    (hnorm : lam + |mu| + (∑ i, ∑ j, nu i j) = 1)
    (hcompl : ∀ i j, nu i j * (a * u j - b * u i) = 0)
    (hstat : ∀ k, lam * deriv (giniChi p q) (u k) + mu * deriv (giniChi r s) (u k) +
      a * (∑ i, nu i k) - b * (∑ j, nu k j) = 0) :
    (giniMean n r s u = 1 ∧
        sSup (Set.range u) * a < sInf (Set.range u) * b ∧
        ∃ ρ : ℝ, ∀ k, deriv (giniChi p q) (u k) + ρ * deriv (giniChi r s) (u k) = 0) ∨
      (giniMean n r s u = 1 ∧
        sSup (Set.range u) * a = sInf (Set.range u) * b ∧
        ∃ ρ : ℝ, ∀ k,
          (u k = sInf (Set.range u) →
            0 ≤ deriv (giniChi p q) (u k) + ρ * deriv (giniChi r s) (u k)) ∧
          (u k ∈ Set.Ioo (sInf (Set.range u)) (sSup (Set.range u)) →
            deriv (giniChi p q) (u k) + ρ * deriv (giniChi r s) (u k) = 0) ∧
          (u k = sSup (Set.range u) →
            deriv (giniChi p q) (u k) + ρ * deriv (giniChi r s) (u k) ≤ 0)) ∨
      (giniMean n r s u = 1 ∧
        sSup (Set.range u) * a = sInf (Set.range u) * b ∧
        ∃ ρ : ℝ, ρ ≠ 0 ∧ ∀ k,
          (u k = sInf (Set.range u) → 0 ≤ ρ * deriv (giniChi r s) (u k)) ∧
          (u k ∈ Set.Ioo (sInf (Set.range u)) (sSup (Set.range u)) →
            ρ * deriv (giniChi r s) (u k) = 0) ∧
          (u k = sSup (Set.range u) → ρ * deriv (giniChi r s) (u k) ≤ 0)) := by
  have hb : 0 < b := lt_trans ha hab
  rcases hu with ⟨hu_pos, hsum_rs, hineq⟩
  have hmean_eq : giniMean n r s u = 1 := by
    symm
    rw [eq_giniMean_iff_sum_giniChi_eq_zero hn zero_lt_one hu_pos]
    simpa [div_one] using hsum_rs.symm
  obtain ⟨i₀, hi₀⟩ := exists_eq_sInf_range hn u
  obtain ⟨j₁, hj₁⟩ := exists_eq_sSup_range hn u
  have hspread_le : sSup (Set.range u) * a ≤ sInf (Set.range u) * b := by
    have := hineq i₀ j₁
    rw [hi₀, hj₁] at this
    linarith
  rcases lt_or_eq_of_le hspread_le with hlt | heq
  · left
    have hnu_zero : ∀ i j, nu i j = 0 := by
      intro i j
      have h1 : a * u j ≤ a * sSup (Set.range u) :=
        mul_le_mul_of_nonneg_left (apply_le_sSup_range u j) ha.le
      have h2 : b * sInf (Set.range u) ≤ b * u i :=
        mul_le_mul_of_nonneg_left (sInf_range_le_apply u i) hb.le
      have hstrict : a * u j - b * u i < 0 := by linarith
      exact (mul_eq_zero.mp (hcompl i j)).resolve_right hstrict.ne
    have hstat_simple : ∀ k,
        lam * deriv (giniChi p q) (u k) + mu * deriv (giniChi r s) (u k) = 0 := by
      intro k
      have hk := hstat k
      have hc0 : ∑ i, nu i k = 0 := Finset.sum_eq_zero fun i _ ↦ hnu_zero i k
      have hr0 : ∑ j, nu k j = 0 := Finset.sum_eq_zero fun j _ ↦ hnu_zero k j
      rw [hc0, hr0] at hk
      linarith
    have hlam_pos : 0 < lam := by
      rcases eq_or_lt_of_le hlam with rfl | hpos
      · exfalso
        have hmu_abs : |mu| = 1 := by
          have hn0 : (∑ i, ∑ j, nu i j) = 0 :=
            Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ hnu_zero i j
          rw [hn0] at hnorm
          linarith
        have hmu_ne : mu ≠ 0 := fun h0 ↦ by simp [h0] at hmu_abs
        have hdrs0 : ∀ k, deriv (giniChi r s) (u k) = 0 := by
          intro k
          have hk := hstat_simple k
          simp only [zero_mul, zero_add, mul_eq_zero] at hk
          exact hk.resolve_left hmu_ne
        let k₀ : Fin n := ⟨0, hn⟩
        have hconst : ∀ k, u k = u k₀ :=
          fun k ↦ eq_of_deriv_giniChi_eq_zero (hu_pos k) (hu_pos k₀) (hdrs0 k) (hdrs0 k₀)
        have hsum_const : (n : ℝ) * giniChi r s (u k₀) = 0 := by
          have : (∑ k, giniChi r s (u k)) = ∑ _ : Fin n, giniChi r s (u k₀) :=
            Finset.sum_congr rfl fun k _ ↦ by rw [hconst k]
          rw [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_rs
          exact hsum_rs
        have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
        have hchi0 : giniChi r s (u k₀) = 0 :=
          (mul_eq_zero.mp hsum_const).resolve_left hn_ne
        have hu1 : u k₀ = 1 := (giniChi_eq_zero_iff (hu_pos k₀)).mp hchi0
        have hd1 : deriv (giniChi r s) 1 = 0 := hu1 ▸ hdrs0 k₀
        rw [deriv_giniChi_one] at hd1
        exact one_ne_zero hd1
      · exact hpos
    refine ⟨hmean_eq, hlt, ⟨mu / lam, fun k ↦ ?_⟩⟩
    have hk := hstat_simple k
    have hne : lam ≠ 0 := hlam_pos.ne'
    calc
      deriv (giniChi p q) (u k) + (mu / lam) * deriv (giniChi r s) (u k) =
          (lam * deriv (giniChi p q) (u k) + mu * deriv (giniChi r s) (u k)) / lam := by
        field_simp
      _ = 0 := by rw [hk, zero_div]
  · right
    have hsInf_pos : 0 < sInf (Set.range u) := hi₀ ▸ hu_pos i₀
    have hmin_lt_max : sInf (Set.range u) < sSup (Set.range u) := by
      have h1 : sInf (Set.range u) * a < sInf (Set.range u) * b :=
        mul_lt_mul_of_pos_left hab hsInf_pos
      rw [← heq] at h1
      exact lt_of_mul_lt_mul_right h1 ha.le
    have hnu_off : ∀ i j,
        (u i ≠ sInf (Set.range u) ∨ u j ≠ sSup (Set.range u)) → nu i j = 0 := by
      intro i j hor
      have h1 : a * u j ≤ a * sSup (Set.range u) :=
        mul_le_mul_of_nonneg_left (apply_le_sSup_range u j) ha.le
      have h2 : b * sInf (Set.range u) ≤ b * u i :=
        mul_le_mul_of_nonneg_left (sInf_range_le_apply u i) hb.le
      have hdiff_ne : a * u j - b * u i ≠ 0 := by
        intro h0
        have heq_ij : a * u j = b * u i := sub_eq_zero.mp h0
        have hui_eq : u i = sInf (Set.range u) := by
          have : b * sInf (Set.range u) = b * u i := by linarith
          exact (mul_left_cancel₀ hb.ne' this).symm
        have huj_eq : u j = sSup (Set.range u) := by
          have : a * u j = a * sSup (Set.range u) := by linarith
          exact mul_left_cancel₀ ha.ne' this
        rcases hor with hni | hnj
        · exact hni hui_eq
        · exact hnj huj_eq
      exact (mul_eq_zero.mp (hcompl i j)).resolve_right hdiff_ne
    have hcol_zero : ∀ k, u k ≠ sSup (Set.range u) → ∑ i, nu i k = 0 :=
      fun k hk ↦ Finset.sum_eq_zero fun i _ ↦ hnu_off i k (Or.inr hk)
    have hrow_zero : ∀ k, u k ≠ sInf (Set.range u) → ∑ j, nu k j = 0 :=
      fun k hk ↦ Finset.sum_eq_zero fun j _ ↦ hnu_off k j (Or.inl hk)
    have hsigns : ∀ k,
        (u k = sInf (Set.range u) →
          0 ≤ lam * deriv (giniChi p q) (u k) + mu * deriv (giniChi r s) (u k)) ∧
        (u k ∈ Set.Ioo (sInf (Set.range u)) (sSup (Set.range u)) →
          lam * deriv (giniChi p q) (u k) + mu * deriv (giniChi r s) (u k) = 0) ∧
        (u k = sSup (Set.range u) →
          lam * deriv (giniChi p q) (u k) + mu * deriv (giniChi r s) (u k) ≤ 0) := by
      intro k
      have hk := hstat k
      refine ⟨fun hk_inf ↦ ?_, fun hk_ioo ↦ ?_, fun hk_sup ↦ ?_⟩
      · have hne_sup : u k ≠ sSup (Set.range u) := by rw [hk_inf]; exact hmin_lt_max.ne
        have hc0 := hcol_zero k hne_sup
        have hrow_nonneg : 0 ≤ ∑ j, nu k j := Finset.sum_nonneg fun j _ ↦ hnu k j
        nlinarith
      · have hc0 := hcol_zero k hk_ioo.2.ne
        have hr0 := hrow_zero k hk_ioo.1.ne'
        rw [hc0, hr0] at hk
        linarith
      · have hne_inf : u k ≠ sInf (Set.range u) := by rw [hk_sup]; exact hmin_lt_max.ne'
        have hr0 := hrow_zero k hne_inf
        have hcol_nonneg : 0 ≤ ∑ i, nu i k := Finset.sum_nonneg fun i _ ↦ hnu i k
        nlinarith
    rcases eq_or_lt_of_le hlam with rfl | hlam_pos
    · right
      have hmu_ne : mu ≠ 0 := by
        intro hmu0
        subst hmu0
        have hall_nu : ∀ i j, nu i j = 0 := by
          intro i j
          by_cases hi : u i = sInf (Set.range u)
          · have hne_sup : u i ≠ sSup (Set.range u) := by rw [hi]; exact hmin_lt_max.ne
            have hc0 := hcol_zero i hne_sup
            have hst := hstat i
            rw [hc0] at hst
            have hrow0 : ∑ j', nu i j' = 0 := by nlinarith
            exact (Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦ hnu i j').mp hrow0 j
              (Finset.mem_univ j)
          · exact hnu_off i j (Or.inl hi)
        simp [hall_nu] at hnorm
      refine ⟨hmean_eq, heq, ⟨mu, hmu_ne, fun k ↦ ?_⟩⟩
      obtain ⟨hs1, hs2, hs3⟩ := hsigns k
      simp only [zero_mul, zero_add] at hs1 hs2 hs3
      exact ⟨hs1, hs2, hs3⟩
    · left
      refine ⟨hmean_eq, heq, ⟨mu / lam, fun k ↦ ?_⟩⟩
      obtain ⟨hs1, hs2, hs3⟩ := hsigns k
      have hne : lam ≠ 0 := hlam_pos.ne'
      have hident : deriv (giniChi p q) (u k) + (mu / lam) * deriv (giniChi r s) (u k) =
          (lam * deriv (giniChi p q) (u k) + mu * deriv (giniChi r s) (u k)) / lam := by
        field_simp
      rw [hident]
      exact ⟨fun h ↦ div_nonneg (hs1 h) hlam_pos.le,
        fun h ↦ by rw [hs2 h, zero_div],
        fun h ↦ div_nonpos_of_nonpos_of_nonneg (hs3 h) hlam_pos.le⟩

/-! ### Main Lagrange multiplier characterization of $\Gamma_n(I)$ -/

/-- Necessary and sufficient Lagrange multiplier characterization of $((r, s), (p, q)) \in
\Gamma_n(I)$ on a bounded-above order-connected subinterval $I \subseteq (0, \infty)$ with
$0 < \inf I < \sup I$ and $1 \le n$: comparison holds if and only if $1 \le G_{p,q}^{[n]}(u)$
for every positive $n$-tuple $u$ satisfying $G_{r,s}^{[n]}(u) = 1$ together with one of the
interior Lagrange, boundary regular Karush–Kuhn–Tucker, or boundary abnormal Fritz John
stationarity conditions. -/
theorem mem_giniCompSet_iff_lagrange {I : Set ℝ}
    (hIpos : I ⊆ Set.Ioi 0) (hIint : I.OrdConnected) (hbdd : BddAbove I)
    (ha : 0 < sInf I) (hab : sInf I < sSup I) {n : ℕ} (hn : 1 ≤ n) (r s p q : ℝ) :
    ((r, s), (p, q)) ∈ giniCompSet n I ↔
      ∀ u : Fin n → ℝ, (∀ k, 0 < u k) →
        ((giniMean n r s u = 1 ∧
            sSup (Set.range u) * sInf I < sInf (Set.range u) * sSup I ∧
            ∃ ρ : ℝ, ∀ k, deriv (giniChi p q) (u k) + ρ * deriv (giniChi r s) (u k) = 0) ∨
          (giniMean n r s u = 1 ∧
            sSup (Set.range u) * sInf I = sInf (Set.range u) * sSup I ∧
            ∃ ρ : ℝ, ∀ k,
              (u k = sInf (Set.range u) →
                0 ≤ deriv (giniChi p q) (u k) + ρ * deriv (giniChi r s) (u k)) ∧
              (u k ∈ Set.Ioo (sInf (Set.range u)) (sSup (Set.range u)) →
                deriv (giniChi p q) (u k) + ρ * deriv (giniChi r s) (u k) = 0) ∧
              (u k = sSup (Set.range u) →
                deriv (giniChi p q) (u k) + ρ * deriv (giniChi r s) (u k) ≤ 0)) ∨
          (giniMean n r s u = 1 ∧
            sSup (Set.range u) * sInf I = sInf (Set.range u) * sSup I ∧
            ∃ ρ : ℝ, ρ ≠ 0 ∧ ∀ k,
              (u k = sInf (Set.range u) → 0 ≤ ρ * deriv (giniChi r s) (u k)) ∧
              (u k ∈ Set.Ioo (sInf (Set.range u)) (sSup (Set.range u)) →
                ρ * deriv (giniChi r s) (u k) = 0) ∧
              (u k = sSup (Set.range u) → ρ * deriv (giniChi r s) (u k) ≤ 0))) →
        1 ≤ giniMean n p q u := by
  have hIne : I.Nonempty := nonempty_of_sInf_pos ha
  have hb : 0 < sSup I := lt_trans ha hab
  rw [mem_giniCompSet_iff_forall_sum_giniChi_nonneg hIpos hIne hIint hn r s p q]
  constructor
  · intro hcomp u hu hbranch
    have hcommon : giniMean n r s u = 1 ∧
        sSup (Set.range u) * sInf I ≤ sInf (Set.range u) * sSup I := by
      rcases hbranch with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩
      · exact ⟨h1, h2.le⟩
      · exact ⟨h1, h2.le⟩
      · exact ⟨h1, h2.le⟩
    have hsum_rs : ∑ k, giniChi r s (u k) = 0 := by
      have h0 := (eq_giniMean_iff_sum_giniChi_eq_zero hn zero_lt_one hu).mp hcommon.1.symm
      simpa [div_one] using h0.symm
    have hspread : sSup (Set.range u) * sInf (I * I⁻¹) ≤ sInf (Set.range u) := by
      rw [sInf_mul_inv_eq_div hIpos hIne hbdd, ← mul_div_assoc, div_le_iff₀ hb]
      exact hcommon.2
    have hsum_pq := hcomp u hu hsum_rs hspread
    rw [le_giniMean_iff_sum_giniChi_nonneg hn zero_lt_one hu]
    simpa [div_one] using hsum_pq
  · intro hlag u hu hsum_rs hspread
    let a := sInf I
    let b := sSup I
    have hadm_compact : IsCompact (admissibleSet n r s a b) :=
      isCompact_admissibleSet hn r s ha hb
    have hadm_ne : (admissibleSet n r s a b).Nonempty :=
      ⟨fun _ ↦ 1, ones_mem_admissibleSet r s hab.le⟩
    have hF_cont : ContinuousOn (fun v : Fin n → ℝ ↦ ∑ k, giniChi p q (v k))
        (admissibleSet n r s a b) :=
      continuousOn_sum_giniChi p q fun v hv ↦ hv.1
    obtain ⟨uStar, huStar_adm, huStar_min⟩ := hadm_compact.exists_isMinOn hadm_ne hF_cont
    obtain ⟨lam, mu, nu, hlam, hnu, hnorm, hcompl, hstat⟩ :=
      fritz_john_admissibleSet hn ha hb huStar_adm huStar_min
    have hbranches := lagrange_branches_of_fritz_john hn ha hab huStar_adm
      hlam hnu hnorm hcompl hstat
    have h1_le : 1 ≤ giniMean n p q uStar := hlag uStar huStar_adm.1 hbranches
    have hmin_nonneg : 0 ≤ ∑ k, giniChi p q (uStar k) := by
      have h := (le_giniMean_iff_sum_giniChi_nonneg hn zero_lt_one huStar_adm.1).mp h1_le
      simpa [div_one] using h
    have hu_adm : u ∈ admissibleSet n r s a b := by
      refine ⟨hu, hsum_rs, fun i j ↦ ?_⟩
      have hspread' : sSup (Set.range u) * (a / b) ≤ sInf (Set.range u) := by
        simpa [a, b, sInf_mul_inv_eq_div hIpos hIne hbdd] using hspread
      have hmul : sSup (Set.range u) * a ≤ sInf (Set.range u) * b := by
        rw [← mul_div_assoc, div_le_iff₀ hb] at hspread'
        exact hspread'
      have h1 : a * u j ≤ a * sSup (Set.range u) :=
        mul_le_mul_of_nonneg_left (apply_le_sSup_range u j) ha.le
      have h2 : b * sInf (Set.range u) ≤ b * u i :=
        mul_le_mul_of_nonneg_left (sInf_range_le_apply u i) hb.le
      linarith
    exact hmin_nonneg.trans (isMinOn_iff.mp huStar_min u hu_adm)

/-! ### Non-degenerate intended-domain inhabitation and separation witnesses -/

/-- Joint consistency and inhabitation of all hypotheses and the membership conclusion of
`mem_giniCompSet_iff_lagrange` for $n = 3$, $(r, s) = (0, 1)$, $(p, q) = (1, 2)$ on the open
interval $I = (1, 2)$. -/
theorem intended_domain_mem_giniCompSet_three_Ioo :
    Set.Ioo (1 : ℝ) 2 ⊆ Set.Ioi 0 ∧
      (Set.Ioo (1 : ℝ) 2).OrdConnected ∧
      BddAbove (Set.Ioo (1 : ℝ) 2) ∧
      0 < sInf (Set.Ioo (1 : ℝ) 2) ∧
      sInf (Set.Ioo (1 : ℝ) 2) < sSup (Set.Ioo (1 : ℝ) 2) ∧
      1 ≤ (3 : ℕ) ∧
      ((0, 1), (1, 2)) ∈ giniCompSet 3 (Set.Ioo (1 : ℝ) 2) := by
  have h12 : (1 : ℝ) < 2 := by norm_num
  have hIpos : Set.Ioo (1 : ℝ) 2 ⊆ Set.Ioi 0 := fun _ hx ↦ lt_trans zero_lt_one hx.1
  have hsInf : sInf (Set.Ioo (1 : ℝ) 2) = 1 := csInf_Ioo h12
  have hsSup : sSup (Set.Ioo (1 : ℝ) 2) = 2 := csSup_Ioo h12
  have hn : 1 ≤ (3 : ℕ) := by decide
  refine ⟨hIpos, Set.ordConnected_Ioo, bddAbove_Ioo, ?_, ?_, hn, ?_⟩
  · rw [hsInf]; exact zero_lt_one
  · rw [hsInf, hsSup]; exact h12
  · rw [mem_giniCompSet_iff]
    intro x hx
    exact giniMean_mono_params hn zero_le_one one_le_two fun i ↦ hIpos (hx i)

/-- Explicit non-constant positive vector $u = (3/5, 3/5, 6/5)$ inhabiting the boundary regular
Karush–Kuhn–Tucker branch of `mem_giniCompSet_iff_lagrange` (with multiplier $\rho = -2$) for
$((2, 3), (3, 4)) \in \Gamma_3((1, 2))$. -/
theorem intended_domain_exists_boundary_lagrange_witness_three :
    ((2, 3), (3, 4)) ∈ giniCompSet 3 (Set.Ioo (1 : ℝ) 2) ∧
      ∃ u : Fin 3 → ℝ, (∀ k, 0 < u k) ∧
        sInf (Set.range u) < sSup (Set.range u) ∧
        giniMean 3 2 3 u = 1 ∧
        sSup (Set.range u) * sInf (Set.Ioo (1 : ℝ) 2) =
          sInf (Set.range u) * sSup (Set.Ioo (1 : ℝ) 2) ∧
        (∃ ρ : ℝ, ∀ k,
          (u k = sInf (Set.range u) →
            0 ≤ deriv (giniChi 3 4) (u k) + ρ * deriv (giniChi 2 3) (u k)) ∧
          (u k ∈ Set.Ioo (sInf (Set.range u)) (sSup (Set.range u)) →
            deriv (giniChi 3 4) (u k) + ρ * deriv (giniChi 2 3) (u k) = 0) ∧
          (u k = sSup (Set.range u) →
            deriv (giniChi 3 4) (u k) + ρ * deriv (giniChi 2 3) (u k) ≤ 0)) ∧
        1 ≤ giniMean 3 3 4 u := by
  have h12 : (1 : ℝ) < 2 := by norm_num
  have hn : 1 ≤ (3 : ℕ) := by decide
  have hmem : ((2, 3), (3, 4)) ∈ giniCompSet 3 (Set.Ioo (1 : ℝ) 2) := by
    rw [mem_giniCompSet_iff]
    intro x hx
    exact giniMean_mono_params hn (by norm_num) (by norm_num)
      fun i ↦ lt_trans zero_lt_one (hx i).1
  refine ⟨hmem, ![3 / 5, 3 / 5, 6 / 5], ?_⟩
  let u : Fin 3 → ℝ := ![3 / 5, 3 / 5, 6 / 5]
  have hu_pos : ∀ k : Fin 3, 0 < u k := by
    intro k; fin_cases k <;> simp [u]
  have hsInf_u : sInf (Set.range u) = 3 / 5 := by
    refine le_antisymm ?_ ?_
    · exact csInf_le (Set.finite_range u).bddBelow ⟨0, by simp [u]⟩
    · refine le_csInf ⟨u 0, 0, rfl⟩ ?_
      rintro _ ⟨k, rfl⟩
      fin_cases k <;> simp [u]; norm_num
  have hsSup_u : sSup (Set.range u) = 6 / 5 := by
    refine le_antisymm ?_ ?_
    · refine csSup_le ⟨u 0, 0, rfl⟩ ?_
      rintro _ ⟨k, rfl⟩
      fin_cases k <;> simp [u] <;> norm_num
    · exact le_csSup (Set.finite_range u).bddAbove ⟨2, by simp [u]⟩
  have h23 : (2 : ℝ) ≠ 3 := by norm_num
  have h34 : (3 : ℝ) ≠ 4 := by norm_num
  have hG23 : giniMean 3 2 3 u = 1 := by
    symm
    rw [eq_giniMean_iff_sum_giniChi_eq_zero hn zero_lt_one hu_pos]
    rw [Fin.sum_univ_three]
    simp only [u, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      div_one, giniChi_of_ne h23]
    norm_num
  have hG34 : 1 ≤ giniMean 3 3 4 u := by
    rw [le_giniMean_iff_sum_giniChi_nonneg hn zero_lt_one hu_pos]
    rw [Fin.sum_univ_three]
    simp only [u, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      div_one, giniChi_of_ne h34]
    norm_num
  refine ⟨hu_pos, ?_, hG23, ?_, ⟨-2, fun k ↦ ?_⟩, hG34⟩
  · rw [hsInf_u, hsSup_u]; norm_num
  · rw [hsInf_u, hsSup_u, csInf_Ioo h12, csSup_Ioo h12]; norm_num
  · rw [hsInf_u, hsSup_u]
    have hd23_lo : deriv (giniChi 2 3) (3 / 5 : ℝ) = -3 / 25 := by
      rw [deriv_giniChi_of_ne h23 (by norm_num)]; norm_num
    have hd34_lo : deriv (giniChi 3 4) (3 / 5 : ℝ) = -27 / 125 := by
      rw [deriv_giniChi_of_ne h34 (by norm_num)]; norm_num
    have hd23_hi : deriv (giniChi 2 3) (6 / 5 : ℝ) = 48 / 25 := by
      rw [deriv_giniChi_of_ne h23 (by norm_num)]; norm_num
    have hd34_hi : deriv (giniChi 3 4) (6 / 5 : ℝ) = 324 / 125 := by
      rw [deriv_giniChi_of_ne h34 (by norm_num)]; norm_num
    fin_cases k
    · change (u 0 = 3 / 5 → 0 ≤ deriv (giniChi 3 4) (u 0) + -2 * deriv (giniChi 2 3) (u 0)) ∧
        (u 0 ∈ Set.Ioo (3 / 5) (6 / 5) →
          deriv (giniChi 3 4) (u 0) + -2 * deriv (giniChi 2 3) (u 0) = 0) ∧
        (u 0 = 6 / 5 → deriv (giniChi 3 4) (u 0) + -2 * deriv (giniChi 2 3) (u 0) ≤ 0)
      have hu0 : u 0 = 3 / 5 := rfl
      rw [hu0, hd34_lo, hd23_lo]
      exact ⟨fun _ ↦ by norm_num, fun h ↦ absurd h.1 (lt_irrefl _), fun h ↦ by norm_num at h⟩
    · change (u 1 = 3 / 5 → 0 ≤ deriv (giniChi 3 4) (u 1) + -2 * deriv (giniChi 2 3) (u 1)) ∧
        (u 1 ∈ Set.Ioo (3 / 5) (6 / 5) →
          deriv (giniChi 3 4) (u 1) + -2 * deriv (giniChi 2 3) (u 1) = 0) ∧
        (u 1 = 6 / 5 → deriv (giniChi 3 4) (u 1) + -2 * deriv (giniChi 2 3) (u 1) ≤ 0)
      have hu1 : u 1 = 3 / 5 := rfl
      rw [hu1, hd34_lo, hd23_lo]
      exact ⟨fun _ ↦ by norm_num, fun h ↦ absurd h.1 (lt_irrefl _), fun h ↦ by norm_num at h⟩
    · change (u 2 = 3 / 5 → 0 ≤ deriv (giniChi 3 4) (u 2) + -2 * deriv (giniChi 2 3) (u 2)) ∧
        (u 2 ∈ Set.Ioo (3 / 5) (6 / 5) →
          deriv (giniChi 3 4) (u 2) + -2 * deriv (giniChi 2 3) (u 2) = 0) ∧
        (u 2 = 6 / 5 → deriv (giniChi 3 4) (u 2) + -2 * deriv (giniChi 2 3) (u 2) ≤ 0)
      have hu2 : u 2 = 6 / 5 := rfl
      rw [hu2, hd34_hi, hd23_hi]
      exact ⟨fun h ↦ by norm_num at h, fun h ↦ absurd h.2 (lt_irrefl _), fun _ ↦ by norm_num⟩

/-- Explicit separation witness $((1, 2), (0, 1)) \notin \Gamma_3((1, 2))$ evaluated on
$x = (5/4, 5/4, 7/4) \in (1, 2)^3$, demonstrating that $\Gamma_3((1, 2))$ is a proper subset of
$\mathbb{R}^2 \times \mathbb{R}^2$. -/
theorem intended_domain_not_mem_giniCompSet_three_Ioo :
    ((1, 2), (0, 1)) ∉ giniCompSet 3 (Set.Ioo (1 : ℝ) 2) := by
  rw [mem_giniCompSet_iff]
  intro h
  let x : Fin 3 → ℝ := ![5 / 4, 5 / 4, 7 / 4]
  have hx_mem : ∀ i : Fin 3, x i ∈ Set.Ioo (1 : ℝ) 2 := by
    intro i; fin_cases i <;> simp [x] <;> norm_num
  have hle := h x hx_mem
  have h12 : (1 : ℝ) ≠ 2 := by norm_num
  have h01 : (0 : ℝ) ≠ 1 := by norm_num
  rw [giniMean_of_ne h12, giniMean_of_ne h01] at hle
  simp only [Fin.sum_univ_three, x, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at hle
  norm_num at hle

end Papers.arxiv_2408_07658
