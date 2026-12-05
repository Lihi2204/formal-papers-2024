module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jason Li, Owen Li, "A Simple and Fast
   Algorithm for Fair Cuts", arXiv:2411.19098, https://arxiv.org/abs/2411.19098. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2411_19098.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Threshold Cut Lemma (`arXiv:2411.19098`, Lemma 10)

Formalization of Lemma 10 (`lem:threshold-cut`, `main.tex:286-335`): given a directed graph `G`,
a potential vector `φ : V → ℝ`, and a demand `d : V → ℝ` with `φᵀ (d - D_G C_G f_φ) > 0`, sorting
the vertices by decreasing potential `φ` yields a prefix cut `S ⊂ V` with
`∑_{v ∈ S} d_v > c_G(∂⃗ S)` (and for `d = τ (1_s - 1_t)` with `τ > 0`, an `(s, t)`-cut of capacity
strictly less than `τ`).

We formalize both:
1. The exact continuous integral identities of `main.tex:307-329` (`intervalIntegral` on `[-M, M]`),
2. The discrete sorted-prefix telescoping identity, explicit incremental prefix sweep algorithm
   `findThresholdCut`, and the `∑_v (inDeg v + outDeg v) = 2 * G.arcCount` sweep-work bound
   (`main.tex:334`).

## Main definitions

- `potentialFlow`: the `{0, 1}` flow `f_φ(u, v) = 1[φ_u > φ_v]` (`main.tex:288-291`).
- `thresholdSet`, `demandSum`: `V_{>x}` and `Δ(S) = ∑_{v ∈ S} d_v` (`main.tex:301-304`).
- `prefixSet`, `decreasingOrder`, `sweepStep`, `findThresholdCut`: decreasing potential order and
  incremental prefix-cut sweep algorithm (`main.tex:294, 334`).

## Main results

- `dotProduct_divergence_capDiag_potentialFlow`: `φᵀ (D_G C_G f_φ)` equals the positive-drop sum.
- `integral_demandSum_thresholdSet`, `integral_cutCap_thresholdSet`: continuous integral identities
  (`main.tex:307-326`).
- `threshold_cut_prefix_exists` (**Lemma 10**, `lem:threshold-cut`, `main.tex:286-297`): existence
  of a prefix cut `S` (also a threshold cut `V_{>x}`) satisfying `c_G(∂⃗ S) < ∑_{v ∈ S} d_v`.
- `findThresholdCut_spec`, `findThresholdCut_st_cut`: correctness of the explicit prefix-sweep
  algorithm and the `(s, t)`-cut specialization (`main.tex:296, 330-334`).
- `sum_outDeg_add_inDeg_eq_two_mul_arcCount`: total incremental sweep edge work equals `2 m`
  (`main.tex:334`).
-/

public section

namespace Papers.arxiv_2411_19098

open scoped BigOperators Matrix

section PotentialFlow

variable {V : Type*}

/-- The potential-induced congestion vector `f_φ ∈ {0, 1}^{V × V}` defined by
`(f_φ)_{u,v} = 1` if `φ_u > φ_v` and `0` otherwise (`main.tex:288-291`). -/
public noncomputable def potentialFlow (φ : V → ℝ) : V × V → ℝ :=
  let _ := Classical.decRel ((· < ·) : ℝ → ℝ → Prop)
  fun e ↦ if φ e.2 < φ e.1 then 1 else 0

/-- Evaluation lemma for `potentialFlow`. -/
public theorem potentialFlow_apply (φ : V → ℝ) (u v : V) :
    potentialFlow φ (u, v) = if φ v < φ u then 1 else 0 := by
  classical
  simp [potentialFlow]

/-- `potentialFlow φ` has entries in `[0, 1]`. -/
public theorem potentialFlow_mem_Icc (φ : V → ℝ) (e : V × V) :
    0 ≤ potentialFlow φ e ∧ potentialFlow φ e ≤ 1 := by
  rw [potentialFlow_apply]
  split_ifs <;> norm_num

/-- Sum of demands in a vertex subset `S`: `Δ(S) = ∑_{v ∈ S} d_v` (`main.tex:303`). -/
public def demandSum (d : V → ℝ) (S : Finset V) : ℝ :=
  ∑ v ∈ S, d v

/-- Unfolding lemma for `demandSum`. -/
public theorem demandSum_eq_sum (d : V → ℝ) (S : Finset V) :
    demandSum d S = ∑ v ∈ S, d v := by
  rfl

/-- `demandSum` on `∅` is `0`. -/
@[simp]
public theorem demandSum_empty (d : V → ℝ) : demandSum d ∅ = 0 := by
  simp [demandSum]

variable [Fintype V]

/-- Upper-level threshold set `V_{>x} = {v ∈ V : φ_v > x}` (`main.tex:301`). -/
public noncomputable def thresholdSet (φ : V → ℝ) (x : ℝ) : Finset V :=
  let _ := Classical.decPred fun v : V ↦ x < φ v
  Finset.univ.filter fun v : V ↦ x < φ v

/-- Membership characterization for `thresholdSet`. -/
public theorem mem_thresholdSet (φ : V → ℝ) (x : ℝ) (v : V) :
    v ∈ thresholdSet φ x ↔ x < φ v := by
  classical
  simp [thresholdSet]

/-- `demandSum` on `Finset.univ` is `0` when `IsDemand d`. -/
public theorem demandSum_univ {d : V → ℝ} (hd : IsDemand d) :
    demandSum d Finset.univ = 0 :=
  (isDemand_iff).1 hd

variable [DecidableEq V]

/-- Key algebraic identity (`main.tex:321-323`):
`φᵀ (D_G C_G f_φ) = ∑_{u, v} c_G(u, v) * max 0 (φ u - φ v)`. -/
public theorem dotProduct_divergence_capDiag_potentialFlow (G : DirGraph V) (φ : V → ℝ) :
    φ ⬝ᵥ ((divergenceMatrix V * capDiag G) *ᵥ potentialFlow φ) =
      ∑ u : V, ∑ v : V, G.cap u v * max 0 (φ u - φ v) := by
  rw [dotProduct]
  simp_rw [divergenceMatrix_mul_capDiag_mulVec, netOutflow_eq_sum_sub, Finset.mul_sum,
    mul_sub, Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun v u ↦ φ v * (G.cap u v * potentialFlow φ (u, v)))]
  simp only [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
  rw [potentialFlow_apply]
  by_cases h : φ v < φ u
  · simp only [h, ↓reduceIte, mul_one]
    rw [max_eq_right (by linarith)]
    ring
  · simp only [h, ↓reduceIte, mul_zero, sub_self]
    rw [max_eq_left (by linarith), mul_zero]

/-- For every `f : V × V → ℝ` with `0 ≤ f e ≤ 1`,
`φᵀ (D_G C_G f) ≤ φᵀ (D_G C_G f_φ)`. -/
public theorem dotProduct_divergence_capDiag_le_potentialFlow (G : DirGraph V) (φ : V → ℝ)
    {f : V × V → ℝ} (hf0 : ∀ e, 0 ≤ f e) (hf1 : ∀ e, f e ≤ 1) :
    φ ⬝ᵥ ((divergenceMatrix V * capDiag G) *ᵥ f) ≤
      φ ⬝ᵥ ((divergenceMatrix V * capDiag G) *ᵥ potentialFlow φ) := by
  rw [dotProduct_divergence_capDiag_potentialFlow, dotProduct]
  simp_rw [divergenceMatrix_mul_capDiag_mulVec, netOutflow_eq_sum_sub, Finset.mul_sum,
    mul_sub, Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun v u ↦ φ v * (G.cap u v * f (u, v)))]
  simp only [← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ ?_
  have hcap : 0 ≤ G.cap u v := G.cap_nonneg u v
  have h0 : 0 ≤ f (u, v) := hf0 (u, v)
  have h1 : f (u, v) ≤ 1 := hf1 (u, v)
  have hfac : φ u * (G.cap u v * f (u, v)) - φ v * (G.cap u v * f (u, v)) =
      G.cap u v * (f (u, v) * (φ u - φ v)) := by ring
  rw [hfac]
  refine mul_le_mul_of_nonneg_left ?_ hcap
  rcases le_total (φ u) (φ v) with hle | hle
  · rw [max_eq_left (by linarith)]
    nlinarith
  · rw [max_eq_right (by linarith)]
    nlinarith

end PotentialFlow

/-! ### Continuous integral identities (`main.tex:307-326`) -/

section IntegralIdentities

variable {V : Type*} [Fintype V]

private theorem ae_eq_one_on_uIoc {a c : ℝ} (hab : a ≤ c) :
    ∀ᵐ x ∂MeasureTheory.volume, x ∈ Set.uIoc a c →
      (if x < c then (1 : ℝ) else 0) = (1 : ℝ) := by
  have hne : ∀ᵐ x ∂MeasureTheory.volume, x ≠ c := MeasureTheory.ae_iff.2 (by simp)
  filter_upwards [hne] with x hxc hxmem
  rw [Set.uIoc_of_le hab] at hxmem
  have hlt : x < c := lt_of_le_of_ne hxmem.2 hxc
  simp [hlt]

private theorem eqOn_zero_on_uIoc {c b : ℝ} (hcb : c ≤ b) :
    Set.EqOn (fun x : ℝ ↦ if x < c then (1 : ℝ) else 0) (fun _ ↦ 0) (Set.uIoc c b) := by
  intro x hx
  rw [Set.uIoc_of_le hcb] at hx
  have hnot : ¬ x < c := not_lt_of_ge (le_of_lt hx.1)
  simp [hnot]

private theorem intervalIntegrable_ite_lt (a b c : ℝ) (hab : a ≤ c) (hcb : c ≤ b) :
    IntervalIntegrable (fun x : ℝ ↦ if x < c then (1 : ℝ) else 0) MeasureTheory.volume a b := by
  refine IntervalIntegrable.trans (b := c) ?_ ?_
  · exact (intervalIntegrable_const (c := (1 : ℝ))).congr_ae
      ((MeasureTheory.ae_restrict_iff' measurableSet_uIoc).2
        (by
          filter_upwards [ae_eq_one_on_uIoc hab] with x hx hxmem
          exact (hx hxmem).symm))
  · exact (intervalIntegrable_const (c := (0 : ℝ))).congr_ae
      ((MeasureTheory.ae_restrict_iff' measurableSet_uIoc).2
        (Filter.Eventually.of_forall fun x hxmem ↦ (eqOn_zero_on_uIoc hcb hxmem).symm))

private theorem integral_ite_lt_eq (a b c : ℝ) (hab : a ≤ c) (hcb : c ≤ b) :
    ∫ x in a..b, (if x < c then (1 : ℝ) else 0) = c - a := by
  have hintL : IntervalIntegrable (fun x : ℝ ↦ if x < c then (1 : ℝ) else 0)
      MeasureTheory.volume a c := intervalIntegrable_ite_lt a c c hab le_rfl
  have hintR : IntervalIntegrable (fun x : ℝ ↦ if x < c then (1 : ℝ) else 0)
      MeasureTheory.volume c b := intervalIntegrable_ite_lt c b c le_rfl hcb
  rw [← intervalIntegral.integral_add_adjacent_intervals hintL hintR]
  have hleft : ∫ x in a..c, (if x < c then (1 : ℝ) else 0) = c - a := by
    rw [intervalIntegral.integral_congr_ae (ae_eq_one_on_uIoc hab),
      intervalIntegral.integral_const]
    simp
  have hright : ∫ x in c..b, (if x < c then (1 : ℝ) else 0) = 0 := by
    have hae : ∀ᵐ x ∂MeasureTheory.volume, x ∈ Set.uIoc c b →
        (if x < c then (1 : ℝ) else 0) = (0 : ℝ) :=
      Filter.Eventually.of_forall fun x hxmem ↦ eqOn_zero_on_uIoc hcb hxmem
    rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_zero]
  rw [hleft, hright, add_zero]

private theorem integral_ite_between_eq (a b p q : ℝ)
    (hap : a ≤ p) (hpb : p ≤ b) (haq : a ≤ q) (hqb : q ≤ b) :
    ∫ x in a..b, (if x < p ∧ ¬ x < q then (1 : ℝ) else 0) = max 0 (p - q) := by
  rcases le_total p q with hle | hle
  · have hzero : ∀ x : ℝ, (if x < p ∧ ¬ x < q then (1 : ℝ) else 0) = 0 := by
      intro x
      split_ifs with h
      · exact absurd (lt_of_lt_of_le h.1 hle) h.2
      · rfl
    simp_rw [hzero]
    rw [intervalIntegral.integral_zero, max_eq_left (by linarith)]
  · have hsub : ∀ x : ℝ, (if x < p ∧ ¬ x < q then (1 : ℝ) else 0) =
        (if x < p then (1 : ℝ) else 0) - (if x < q then (1 : ℝ) else 0) := by
      intro x
      by_cases hxp : x < p <;> by_cases hxq : x < q
      · simp [hxp, hxq]
      · simp [hxp, hxq]
      · exact absurd (lt_of_lt_of_le hxq hle) hxp
      · simp [hxp, hxq]
    simp_rw [hsub]
    rw [intervalIntegral.integral_sub (intervalIntegrable_ite_lt a b p hap hpb)
      (intervalIntegrable_ite_lt a b q haq hqb),
      integral_ite_lt_eq a b p hap hpb, integral_ite_lt_eq a b q haq hqb,
      max_eq_right (by linarith)]
    ring

private theorem intervalIntegrable_ite_between (a b p q : ℝ)
    (hap : a ≤ p) (hpb : p ≤ b) (haq : a ≤ q) (hqb : q ≤ b) :
    IntervalIntegrable (fun x : ℝ ↦ if x < p ∧ ¬ x < q then (1 : ℝ) else 0)
      MeasureTheory.volume a b := by
  rcases le_total p q with hle | hle
  · have hzero : (fun x : ℝ ↦ if x < p ∧ ¬ x < q then (1 : ℝ) else 0) = fun _ ↦ 0 := by
      funext x
      split_ifs with h
      · exact absurd (lt_of_lt_of_le h.1 hle) h.2
      · rfl
    rw [hzero]
    exact intervalIntegrable_const
  · have hsub : (fun x : ℝ ↦ if x < p ∧ ¬ x < q then (1 : ℝ) else 0) =
        fun x ↦ (if x < p then (1 : ℝ) else 0) - (if x < q then (1 : ℝ) else 0) := by
      funext x
      by_cases hxp : x < p <;> by_cases hxq : x < q
      · simp [hxp, hxq]
      · simp [hxp, hxq]
      · exact absurd (lt_of_lt_of_le hxq hle) hxp
      · simp [hxp, hxq]
    rw [hsub]
    exact (intervalIntegrable_ite_lt a b p hap hpb).sub
      (intervalIntegrable_ite_lt a b q haq hqb)

private theorem intervalIntegrable_finset_sum {ι : Type*} (s : Finset ι)
    {f : ι → ℝ → ℝ} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    IntervalIntegrable (fun x ↦ ∑ i ∈ s, f i x) MeasureTheory.volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i t hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i t)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private theorem intervalIntegral_finset_sum {ι : Type*} (s : Finset ι)
    {f : ι → ℝ → ℝ} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    ∫ x in a..b, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i t hi ih =>
    simp_rw [Finset.sum_insert hi]
    have hfi := hf i (Finset.mem_insert_self i t)
    have hft : ∀ j ∈ t, IntervalIntegrable (f j) MeasureTheory.volume a b :=
      fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    rw [intervalIntegral.integral_add hfi (intervalIntegrable_finset_sum t hft), ih hft]

/-- First integral identity of Lemma 10 (`main.tex:314-317`):
`∫_{-M}^M Δ(V_{>x}) dx = φᵀ d` for every demand `d` and `M > max_v |φ_v|`. -/
public theorem integral_demandSum_thresholdSet {d : V → ℝ} (hd : IsDemand d)
    (φ : V → ℝ) {M : ℝ} (hM : ∀ v : V, |φ v| < M) :
    ∫ x in (-M)..M, demandSum d (thresholdSet φ x) = φ ⬝ᵥ d := by
  classical
  have hrewrite : ∀ x : ℝ, demandSum d (thresholdSet φ x) =
      ∑ v : V, d v * (if x < φ v then (1 : ℝ) else 0) := by
    intro x
    unfold demandSum
    have hfilt : ∑ v : V, d v * (if x < φ v then (1 : ℝ) else 0) =
        ∑ v : V, if x < φ v then d v else 0 := by
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      split_ifs <;> ring
    rw [hfilt, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext v
    simp [mem_thresholdSet]
  simp_rw [hrewrite]
  rw [intervalIntegral_finset_sum]
  · have heach : ∀ v : V, ∫ x in (-M)..M, d v * (if x < φ v then (1 : ℝ) else 0) =
        d v * (φ v + M) := by
      intro v
      have hv := abs_lt.1 (hM v)
      rw [intervalIntegral.integral_const_mul, integral_ite_lt_eq (-M) M (φ v) hv.1.le hv.2.le]
      ring
    simp_rw [heach]
    calc
      ∑ v : V, d v * (φ v + M) = (∑ v : V, φ v * d v) + M * (∑ v : V, d v) := by
            simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
            congr 1
            · refine Finset.sum_congr rfl fun v _ ↦ mul_comm _ _
            · exact mul_comm _ _
      _ = φ ⬝ᵥ d := by
            rw [(isDemand_iff).1 hd, mul_zero, add_zero]
            rfl
  · intro v _
    have hv := abs_lt.1 (hM v)
    exact (intervalIntegrable_ite_lt (-M) M (φ v) hv.1.le hv.2.le).const_mul (d v)

/-- Second integral identity of Lemma 10 (`main.tex:321-326`):
`∫_{-M}^M c_G(∂⃗ V_{>x}) dx = φᵀ (D_G C_G f_φ)` for `M > max_v |φ_v|`. -/
public theorem integral_cutCap_thresholdSet [DecidableEq V] (G : DirGraph V) (φ : V → ℝ)
    {M : ℝ} (hM : ∀ v : V, |φ v| < M) :
    ∫ x in (-M)..M, G.cutCap (thresholdSet φ x) =
      φ ⬝ᵥ ((divergenceMatrix V * capDiag G) *ᵥ potentialFlow φ) := by
  rw [dotProduct_divergence_capDiag_potentialFlow]
  have hrewrite : ∀ x : ℝ, G.cutCap (thresholdSet φ x) =
      ∑ p : V × V, G.cap p.1 p.2 * (if x < φ p.1 ∧ ¬ x < φ p.2 then (1 : ℝ) else 0) := by
    intro x
    rw [DirGraph.cutCap_eq_sum_ite, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    simp only [mem_thresholdSet]
    split_ifs <;> ring
  simp_rw [hrewrite]
  rw [intervalIntegral_finset_sum]
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    have hu := abs_lt.1 (hM u)
    have hv := abs_lt.1 (hM v)
    rw [intervalIntegral.integral_const_mul,
      integral_ite_between_eq (-M) M (φ u) (φ v) hu.1.le hu.2.le hv.1.le hv.2.le]
  · intro p _
    have hu := abs_lt.1 (hM p.1)
    have hv := abs_lt.1 (hM p.2)
    exact (intervalIntegrable_ite_between (-M) M (φ p.1) (φ p.2)
      hu.1.le hu.2.le hv.1.le hv.2.le).const_mul (G.cap p.1 p.2)

end IntegralIdentities

/-! ### Discrete sorted-prefix identity and Lemma 10 (`lem:threshold-cut`) -/

section PrefixSweep

variable {V : Type*} [Fintype V]

/-- A bijection `ord : Fin n ≃ V` is decreasing for potential `φ` if
`i ≤ j → φ (ord j) ≤ φ (ord i)`. -/
public def IsDecreasingOrder {n : ℕ} (φ : V → ℝ) (ord : Fin n ≃ V) : Prop :=
  ∀ i j : Fin n, i ≤ j → φ (ord j) ≤ φ (ord i)

/-- The `k`-th prefix `{ord 0, ..., ord (k - 1)}` of a vertex ordering `ord : Fin n ≃ V`. -/
public def prefixSet {n : ℕ} (ord : Fin n ≃ V) (k : ℕ) : Finset V :=
  Finset.univ.filter fun v : V ↦ (ord.symm v).1 < k

/-- Membership characterization for `prefixSet`. -/
public theorem mem_prefixSet {n : ℕ} (ord : Fin n ≃ V) (k : ℕ) (v : V) :
    v ∈ prefixSet ord k ↔ (ord.symm v).1 < k := by
  simp [prefixSet]

/-- `prefixSet ord 0 = ∅`. -/
@[simp]
public theorem prefixSet_zero {n : ℕ} (ord : Fin n ≃ V) : prefixSet ord 0 = ∅ := by
  ext v
  simp [mem_prefixSet]

/-- `ord ⟨k, hk⟩ ∉ prefixSet ord k`. -/
public theorem not_mem_prefixSet_self {n : ℕ} (ord : Fin n ≃ V) {k : ℕ} (hk : k < n) :
    ord ⟨k, hk⟩ ∉ prefixSet ord k := by
  simp [mem_prefixSet]

/-- Whenever `1 ≤ k` and `k < n`, `prefixSet ord k` is a nontrivial cut. -/
public theorem isCut_prefixSet {n : ℕ} (ord : Fin n ≃ V) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    IsCut (prefixSet ord k) := by
  rw [isCut_iff]
  have h0 : 0 < n := lt_of_lt_of_le hk1 (le_of_lt hkn)
  refine ⟨⟨ord ⟨0, h0⟩, by simp [mem_prefixSet]; omega⟩, fun huniv ↦ ?_⟩
  have hmem : ord ⟨k, hkn⟩ ∈ prefixSet ord k := huniv ▸ Finset.mem_univ _
  exact not_mem_prefixSet_self ord hkn hmem

/-- Whenever `ord` is decreasing for `φ` and `φ (ord ⟨k+1, _⟩) < φ (ord ⟨k, _⟩)`,
`prefixSet ord (k + 1)` equals the strict threshold set `thresholdSet φ (φ (ord ⟨k+1, _⟩))`. -/
public theorem prefixSet_eq_thresholdSet {n : ℕ} {φ : V → ℝ} {ord : Fin n ≃ V}
    (hord : IsDecreasingOrder φ ord) {k : ℕ} (hk1 : k + 1 < n)
    (hstrict : φ (ord ⟨k + 1, hk1⟩) < φ (ord ⟨k, Nat.lt_of_succ_lt hk1⟩)) :
    prefixSet ord (k + 1) = thresholdSet φ (φ (ord ⟨k + 1, hk1⟩)) := by
  ext v
  rw [mem_prefixSet, mem_thresholdSet]
  constructor
  · intro hv
    have hle : ord.symm v ≤ ⟨k, Nat.lt_of_succ_lt hk1⟩ := Nat.lt_succ_iff.1 hv
    have hge := hord (ord.symm v) ⟨k, Nat.lt_of_succ_lt hk1⟩ hle
    rw [Equiv.apply_symm_apply] at hge
    exact lt_of_lt_of_le hstrict hge
  · intro hlt
    by_contra hge
    have hle : ⟨k + 1, hk1⟩ ≤ ord.symm v := by
      change k + 1 ≤ (ord.symm v).1
      omega
    have hφ := hord ⟨k + 1, hk1⟩ (ord.symm v) hle
    rw [Equiv.apply_symm_apply] at hφ
    linarith

/-- Telescoping sum of consecutive differences along a function `g : ℕ → ℝ`. -/
private theorem sum_Ico_sub_succ (g : ℕ → ℝ) (a b : ℕ) (hab : a ≤ b) :
    ∑ k ∈ Finset.Ico a b, (g k - g (k + 1)) = g a - g b := by
  induction b with
  | zero =>
    have ha : a = 0 := Nat.le_zero.1 hab
    subst ha
    simp
  | succ m ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · have ham : a ≤ m := Nat.lt_succ_iff.1 hlt
      rw [Finset.sum_Ico_succ_top ham, ih ham]
      ring

/-- Discrete prefix telescoping identity for demands:
`∑_{k < n-1} (φ(ord k) - φ(ord (k+1))) * Δ(prefixSet ord (k+1)) = φᵀ d` when `IsDemand d`. -/
public theorem sum_gap_mul_demandSum_prefixSet {n : ℕ} (hn : 0 < n) (φ d : V → ℝ)
    (hd : IsDemand d) (ord : Fin n ≃ V) :
    ∑ k : Fin (n - 1),
        (φ (ord ⟨k.1, by omega⟩) - φ (ord ⟨k.1 + 1, by omega⟩)) *
          demandSum d (prefixSet ord (k.1 + 1)) = φ ⬝ᵥ d := by
  let g : ℕ → ℝ := fun j ↦ if h : j < n then φ (ord ⟨j, h⟩) else 0
  have hterm : ∀ k : Fin (n - 1),
      (φ (ord ⟨k.1, by omega⟩) - φ (ord ⟨k.1 + 1, by omega⟩)) *
        demandSum d (prefixSet ord (k.1 + 1)) =
      ∑ v : V, if (ord.symm v).1 ≤ k.1 then (g k.1 - g (k.1 + 1)) * d v else 0 := by
    intro k
    have hk1 : k.1 < n := by omega
    have hk2 : k.1 + 1 < n := by omega
    have hg : g k.1 - g (k.1 + 1) = φ (ord ⟨k.1, hk1⟩) - φ (ord ⟨k.1 + 1, hk2⟩) := by
      simp [g, hk1, hk2]
    rw [← hg, demandSum, Finset.mul_sum, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext v
    simp [mem_prefixSet]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  have hvsum : ∀ v : V,
      ∑ k : Fin (n - 1), (if (ord.symm v).1 ≤ k.1 then (g k.1 - g (k.1 + 1)) * d v else 0) =
        (φ v - g (n - 1)) * d v := by
    intro v
    rw [← Finset.sum_filter]
    have hbij :
        ∑ k ∈ Finset.univ.filter (fun k : Fin (n - 1) ↦ (ord.symm v).1 ≤ k.1),
          (g k.1 - g (k.1 + 1)) * d v =
        ∑ j ∈ Finset.Ico (ord.symm v).1 (n - 1), (g j - g (j + 1)) * d v := by
      refine Finset.sum_nbij (fun k ↦ k.1) ?_ ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        exact Finset.mem_Ico.2 ⟨hk, k.2⟩
      · intro k₁ _ k₂ _ heq
        exact Fin.ext heq
      · intro j hj
        rcases Finset.mem_Ico.1 hj with ⟨hlo, hhi⟩
        exact ⟨⟨j, hhi⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hlo⟩, rfl⟩
      · intro _ _
        rfl
    rw [hbij, ← Finset.sum_mul, sum_Ico_sub_succ g (ord.symm v).1 (n - 1) (by omega)]
    have hgv : g (ord.symm v).1 = φ v := by
      simp [g, (ord.symm v).2]
    rw [hgv]
  simp_rw [hvsum, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [(isDemand_iff).1 hd, mul_zero, sub_zero]
  rfl

/-- Canonical decreasing ordering of `V` by a real potential `φ : V → ℝ` (`main.tex:294`). -/
public noncomputable def decreasingOrder (φ : V → ℝ) : Fin (Fintype.card V) ≃ V :=
  let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  let σ : Equiv.Perm (Fin (Fintype.card V)) :=
    Tuple.sort (fun i : Fin (Fintype.card V) ↦ OrderDual.toDual (φ (e i)))
  σ.trans e

/-- `decreasingOrder φ` sorts vertices in decreasing order of `φ`. -/
public theorem isDecreasingOrder_decreasingOrder (φ : V → ℝ) :
    IsDecreasingOrder φ (decreasingOrder φ) := by
  intro i j hij
  have hmono : Monotone
      ((fun k : Fin (Fintype.card V) ↦ OrderDual.toDual (φ ((Fintype.equivFin V).symm k))) ∘
        Tuple.sort (fun k : Fin (Fintype.card V) ↦
          OrderDual.toDual (φ ((Fintype.equivFin V).symm k)))) :=
    Tuple.monotone_sort _
  exact hmono hij

/-- Out-degree of vertex `v` in `G` (number of positive-capacity outgoing arcs). -/
public noncomputable def DirGraph.outDeg (G : DirGraph V) (v : V) : ℕ :=
  let _ := Classical.decPred fun w : V ↦ 0 < G.cap v w
  (Finset.univ.filter fun w : V ↦ 0 < G.cap v w).card

/-- In-degree of vertex `v` in `G` (number of positive-capacity incoming arcs). -/
public noncomputable def DirGraph.inDeg (G : DirGraph V) (v : V) : ℕ :=
  let _ := Classical.decPred fun u : V ↦ 0 < G.cap u v
  (Finset.univ.filter fun u : V ↦ 0 < G.cap u v).card

/-- Exact sweep edge-inspection work bound (`main.tex:334`): summing incident arc updates
`outDeg v + inDeg v` over all vertices `v` equals `2 * G.arcCount`, giving `O(m)` sweep work
after the `O(n log n)` sort. -/
public theorem sum_outDeg_add_inDeg_eq_two_mul_arcCount (G : DirGraph V) :
    ∑ v : V, (G.outDeg v + G.inDeg v) = 2 * G.arcCount := by
  classical
  have hout : ∑ v : V, G.outDeg v = G.arcCount := by
    rw [DirGraph.arcCount_eq_card_filter]
    have h1 : ∑ v : V, G.outDeg v =
        ∑ v : V, (Finset.univ.filter fun w : V ↦ 0 < G.cap v w).card := by
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      unfold DirGraph.outDeg
      dsimp only
    rw [h1, ← Finset.card_sigma]
    refine Finset.card_bij (fun p _ ↦ (p.1, p.2)) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hp
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hp⟩
    · intro p₁ _ p₂ _ heq
      cases p₁; cases p₂
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl⟩
      rfl
    · intro e he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
      exact ⟨⟨e.1, e.2⟩, Finset.mem_sigma.2 ⟨Finset.mem_univ _,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, he⟩⟩, rfl⟩
  have hin : ∑ v : V, G.inDeg v = G.arcCount := by
    rw [DirGraph.arcCount_eq_card_filter]
    have h1 : ∑ v : V, G.inDeg v =
        ∑ v : V, (Finset.univ.filter fun u : V ↦ 0 < G.cap u v).card := by
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      unfold DirGraph.inDeg
      dsimp only
    rw [h1, ← Finset.card_sigma]
    refine Finset.card_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hp
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hp⟩
    · intro p₁ _ p₂ _ heq
      cases p₁; cases p₂
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl⟩
      rfl
    · intro e he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
      exact ⟨⟨e.2, e.1⟩, Finset.mem_sigma.2 ⟨Finset.mem_univ _,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, he⟩⟩, rfl⟩
  rw [Finset.sum_add_distrib, hout, hin, two_mul]

variable [DecidableEq V]

/-- `prefixSet ord (k + 1) = insert (ord ⟨k, hk⟩) (prefixSet ord k)`. -/
public theorem prefixSet_succ {n : ℕ} (ord : Fin n ≃ V) {k : ℕ} (hk : k < n) :
    prefixSet ord (k + 1) = insert (ord ⟨k, hk⟩) (prefixSet ord k) := by
  ext v
  simp only [mem_prefixSet, Finset.mem_insert, Nat.lt_succ_iff, le_iff_eq_or_lt]
  constructor
  · rintro (heq | hlt)
    · left
      have hsym : ord.symm v = ⟨k, hk⟩ := Fin.ext heq
      exact (ord.symm_apply_eq.1 hsym)
    · exact Or.inr hlt
  · rintro (rfl | hlt)
    · left
      simp
    · exact Or.inr hlt

/-- Discrete prefix telescoping identity for cut capacities:
`∑_{k < n-1} (φ(ord k) - φ(ord (k+1))) * c_G(∂⃗(prefixSet ord (k+1))) = φᵀ (D_G C_G f_φ)`. -/
public theorem sum_gap_mul_cutCap_prefixSet {n : ℕ} (G : DirGraph V) {φ : V → ℝ}
    {ord : Fin n ≃ V} (hord : IsDecreasingOrder φ ord) :
    ∑ k : Fin (n - 1),
        (φ (ord ⟨k.1, by omega⟩) - φ (ord ⟨k.1 + 1, by omega⟩)) *
          G.cutCap (prefixSet ord (k.1 + 1)) =
      φ ⬝ᵥ ((divergenceMatrix V * capDiag G) *ᵥ potentialFlow φ) := by
  rw [dotProduct_divergence_capDiag_potentialFlow]
  let g : ℕ → ℝ := fun j ↦ if h : j < n then φ (ord ⟨j, h⟩) else 0
  have hterm : ∀ k : Fin (n - 1),
      (φ (ord ⟨k.1, by omega⟩) - φ (ord ⟨k.1 + 1, by omega⟩)) *
        G.cutCap (prefixSet ord (k.1 + 1)) =
      ∑ u : V, ∑ v : V,
        if (ord.symm u).1 ≤ k.1 ∧ k.1 < (ord.symm v).1
        then (g k.1 - g (k.1 + 1)) * G.cap u v else 0 := by
    intro k
    have hk1 : k.1 < n := by omega
    have hk2 : k.1 + 1 < n := by omega
    have hg : g k.1 - g (k.1 + 1) = φ (ord ⟨k.1, hk1⟩) - φ (ord ⟨k.1 + 1, hk2⟩) := by
      simp [g, hk1, hk2]
    rw [← hg, DirGraph.cutCap_eq_sum_ite, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    simp only [mem_prefixSet, Nat.lt_succ_iff, not_le]
    split_ifs <;> ring
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [← Finset.sum_filter]
  have hbij :
      ∑ k ∈ Finset.univ.filter (fun k : Fin (n - 1) ↦
          (ord.symm u).1 ≤ k.1 ∧ k.1 < (ord.symm v).1),
        (g k.1 - g (k.1 + 1)) * G.cap u v =
      ∑ j ∈ Finset.Ico (ord.symm u).1 (ord.symm v).1, (g j - g (j + 1)) * G.cap u v := by
    refine Finset.sum_nbij (fun k ↦ k.1) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      exact Finset.mem_Ico.2 hk
    · intro k₁ _ k₂ _ heq
      exact Fin.ext heq
    · intro j hj
      rcases Finset.mem_Ico.1 hj with ⟨hlo, hhi⟩
      have hlt : j < n - 1 := by omega
      exact ⟨⟨j, hlt⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hlo, hhi⟩, rfl⟩
    · intro _ _
      rfl
  rw [hbij, ← Finset.sum_mul]
  rcases le_total (ord.symm u).1 (ord.symm v).1 with hle | hle
  · rw [sum_Ico_sub_succ g (ord.symm u).1 (ord.symm v).1 hle]
    have hgu : g (ord.symm u).1 = φ u := by simp [g, (ord.symm u).2]
    have hgv : g (ord.symm v).1 = φ v := by simp [g, (ord.symm v).2]
    rw [hgu, hgv]
    have hφ : φ v ≤ φ u := by
      have := hord (ord.symm u) (ord.symm v) hle
      simpa using this
    rw [max_eq_right (by linarith), mul_comm]
  · rw [Finset.Ico_eq_empty (not_lt_of_ge hle), Finset.sum_empty, zero_mul]
    have hφ : φ u ≤ φ v := by
      have := hord (ord.symm v) (ord.symm u) hle
      simpa using this
    rw [max_eq_left (by linarith), mul_zero]

/-- **Lemma 10 (`lem:threshold-cut`, `main.tex:286-297`)**: Given a directed graph `G`, a potential
vector `φ : V → ℝ`, a demand `d : V → ℝ` with `φᵀ (d - D_G C_G f_φ) > 0`, and any decreasing
ordering `ord : Fin n ≃ V` of vertices by `φ`, there exists a strict prefix `S = prefixSet ord k`
(`1 ≤ k < n`, which also equals a threshold cut `thresholdSet φ x`) such that
`c_G(∂⃗ S) < ∑_{v ∈ S} d_v`. -/
public theorem threshold_cut_prefix_exists {n : ℕ} (G : DirGraph V) {φ d : V → ℝ}
    (hd : IsDemand d)
    (hpos : 0 < φ ⬝ᵥ (d - (divergenceMatrix V * capDiag G) *ᵥ potentialFlow φ))
    {ord : Fin n ≃ V} (hord : IsDecreasingOrder φ ord) :
    ∃ k : Fin (n - 1),
      let S := prefixSet ord (k.1 + 1)
      IsCut S ∧ G.cutCap S < demandSum d S ∧
        S = thresholdSet φ (φ (ord ⟨k.1 + 1, by omega⟩)) := by
  have hn : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := Nat.eq_zero_of_not_pos h0
    subst hn0
    have : IsEmpty V := ord.symm.isEmpty
    simp [dotProduct] at hpos
  have hdiff :
      ∑ k : Fin (n - 1),
        (φ (ord ⟨k.1, by omega⟩) - φ (ord ⟨k.1 + 1, by omega⟩)) *
          (demandSum d (prefixSet ord (k.1 + 1)) - G.cutCap (prefixSet ord (k.1 + 1))) =
      φ ⬝ᵥ (d - (divergenceMatrix V * capDiag G) *ᵥ potentialFlow φ) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    rw [sum_gap_mul_demandSum_prefixSet hn φ d hd ord,
      sum_gap_mul_cutCap_prefixSet G hord, dotProduct_sub]
  rw [← hdiff] at hpos
  have hex : ∃ k ∈ (Finset.univ : Finset (Fin (n - 1))),
      0 < (φ (ord ⟨k.1, by omega⟩) - φ (ord ⟨k.1 + 1, by omega⟩)) *
        (demandSum d (prefixSet ord (k.1 + 1)) - G.cutCap (prefixSet ord (k.1 + 1))) := by
    by_contra hall
    push Not at hall
    have hle : ∑ k : Fin (n - 1),
        (φ (ord ⟨k.1, by omega⟩) - φ (ord ⟨k.1 + 1, by omega⟩)) *
          (demandSum d (prefixSet ord (k.1 + 1)) - G.cutCap (prefixSet ord (k.1 + 1))) ≤ 0 :=
      Finset.sum_nonpos fun k hk ↦ hall k hk
    linarith
  rcases hex with ⟨k, _, hkpos⟩
  have hgap_nn : 0 ≤ φ (ord ⟨k.1, by omega⟩) - φ (ord ⟨k.1 + 1, by omega⟩) := by
    have hle := hord ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩ (Nat.le_succ k.1)
    linarith
  have hgap_pos : 0 < φ (ord ⟨k.1, by omega⟩) - φ (ord ⟨k.1 + 1, by omega⟩) := by
    rcases lt_or_eq_of_le hgap_nn with hlt | heq
    · exact hlt
    · rw [← heq, zero_mul] at hkpos
      exact absurd hkpos (lt_irrefl 0)
  have hcut_lt : G.cutCap (prefixSet ord (k.1 + 1)) < demandSum d (prefixSet ord (k.1 + 1)) := by
    nlinarith
  refine ⟨k, isCut_prefixSet ord (Nat.succ_le_succ (Nat.zero_le _)) (by omega), hcut_lt,
    prefixSet_eq_thresholdSet hord (by omega) (by linarith)⟩

/-- Second part of Lemma 10 (`main.tex:296, 330-332`): when `d = τ (1_s - 1_t)` with `τ > 0`,
any cut `S` with `c_G(∂⃗ S) < ∑_{v ∈ S} d_v` is an `(s, t)`-cut of capacity `< τ`. -/
public theorem isSTCut_and_cutCap_lt_of_stDemand (G : DirGraph V) {s t : V} {τ : ℝ}
    (hτ : 0 < τ) {S : Finset V} (h : G.cutCap S < demandSum (stDemand s t τ) S) :
    IsSTCut s t S ∧ G.cutCap S < τ := by
  have hpos : 0 < demandSum (stDemand s t τ) S := lt_of_le_of_lt (G.cutCap_nonneg S) h
  have hdem : demandSum (stDemand s t τ) S =
      (if s ∈ S then τ else 0) - (if t ∈ S then τ else 0) := by
    unfold demandSum
    simp [stDemand_apply, Finset.sum_sub_distrib]
  rw [hdem] at hpos h
  by_cases hs : s ∈ S <;> by_cases ht : t ∈ S
  · simp [hs, ht] at hpos
  · simp only [hs, ht, ↓reduceIte, sub_zero] at h
    exact ⟨(isSTCut_iff).2 ⟨hs, ht⟩, h⟩
  · simp only [hs, ht, ↓reduceIte, zero_sub] at hpos
    linarith
  · simp [hs, ht] at hpos

/-- Incremental cut capacity update when adding vertex `w ∉ S` to `S` (`main.tex:334`):
`c_G(∂⃗(insert w S)) = c_G(∂⃗ S) + ∑_{v ∉ insert w S} c_G(w, v) - ∑_{u ∈ S} c_G(u, w)`. -/
public theorem DirGraph.cutCap_insert (G : DirGraph V) {S : Finset V} {w : V} (hw : w ∉ S) :
    G.cutCap (insert w S) =
      G.cutCap S + (∑ v ∈ Finset.univ \ insert w S, G.cap w v) - ∑ u ∈ S, G.cap u w := by
  have hsplit_sdiff : Finset.univ \ S = insert w (Finset.univ \ insert w S) := by
    ext v
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert]
    by_cases hvw : v = w
    · subst hvw
      simp [hw]
    · simp [hvw]
  have hw_not_mem : w ∉ Finset.univ \ insert w S := by simp
  rw [DirGraph.cutCap_eq_sum, DirGraph.cutCap_eq_sum, Finset.sum_insert hw]
  have hinner : ∑ u ∈ S, ∑ v ∈ Finset.univ \ S, G.cap u v =
      (∑ u ∈ S, G.cap u w) + ∑ u ∈ S, ∑ v ∈ Finset.univ \ insert w S, G.cap u v := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [hsplit_sdiff, Finset.sum_insert hw_not_mem]
  linarith

/-- One incremental sweep state holding `(currentPrefix, currentDemandSum, currentCutCap,
bestPrefix, bestMargin)` for the `O(m)` prefix sweep of `main.tex:334`. -/
public structure SweepState (V : Type*) where
  /-- Current prefix vertex set `S`. -/
  curr : Finset V
  /-- Current demand sum `Δ(S)`. -/
  currDemand : ℝ
  /-- Current directed cut capacity `c_G(∂⃗ S)`. -/
  currCut : ℝ
  /-- Best non-trivial prefix seen so far. -/
  best : Finset V
  /-- Margin `Δ(best) - c_G(∂⃗ best)` of `best`. -/
  bestMargin : ℝ

/-- Perform one incremental sweep step adding vertex `w` (`main.tex:334`). -/
public noncomputable def sweepStep (G : DirGraph V) (d : V → ℝ) (w : V) (st : SweepState V) :
    SweepState V :=
  let nextSet := insert w st.curr
  let nextDemand := st.currDemand + d w
  let nextCut := st.currCut +
    (∑ v ∈ Finset.univ \ nextSet, G.cap w v) - (∑ u ∈ st.curr, G.cap u w)
  let nextMargin := nextDemand - nextCut
  let _ := Classical.dec (st.bestMargin < nextMargin)
  if st.bestMargin < nextMargin then
    { curr := nextSet, currDemand := nextDemand, currCut := nextCut,
      best := nextSet, bestMargin := nextMargin }
  else
    { curr := nextSet, currDemand := nextDemand, currCut := nextCut,
      best := st.best, bestMargin := st.bestMargin }

/-- Run `k` incremental sweep steps along vertex ordering `ord : Fin n ≃ V` (`main.tex:334`). -/
public noncomputable def runSweep {n : ℕ} (G : DirGraph V) (d : V → ℝ) (ord : Fin n ≃ V) :
    (k : ℕ) → k ≤ n → SweepState V
  | 0, _ => { curr := ∅, currDemand := 0, currCut := 0, best := ∅, bestMargin := 0 }
  | k + 1, hk =>
      sweepStep G d (ord ⟨k, hk⟩) (runSweep G d ord k (Nat.le_of_succ_le hk))

/-- Explicit threshold-cut algorithm (`main.tex:294, 334`): sort vertices by decreasing potential
`φ`, sweep all proper prefixes `k = 1, ..., n - 1` incrementally, and return the best prefix cut. -/
public noncomputable def findThresholdCut (G : DirGraph V) (φ d : V → ℝ) : Finset V :=
  (runSweep G d (decreasingOrder φ) (Fintype.card V - 1) (Nat.sub_le _ _)).best

/-- Inductive invariant of `runSweep`: at step `k`, `curr = prefixSet ord k`,
`currDemand = demandSum d curr`, `currCut = G.cutCap curr`, and `bestMargin` dominates the margin
of every prefix `prefixSet ord j` with `1 ≤ j ≤ k`. -/
public theorem runSweep_inv {n : ℕ} (G : DirGraph V) (d : V → ℝ) (ord : Fin n ≃ V)
    (k : ℕ) (hk : k ≤ n) :
    let st := runSweep G d ord k hk
    st.curr = prefixSet ord k ∧
      st.currDemand = demandSum d st.curr ∧
      st.currCut = G.cutCap st.curr ∧
      st.bestMargin = demandSum d st.best - G.cutCap st.best ∧
      (st.bestMargin > 0 → ∃ j, 1 ≤ j ∧ j ≤ k ∧ st.best = prefixSet ord j) ∧
      ∀ j, 1 ≤ j → j ≤ k →
        demandSum d (prefixSet ord j) - G.cutCap (prefixSet ord j) ≤ st.bestMargin := by
  induction k with
  | zero =>
    refine ⟨by simp [runSweep], by simp [runSweep], by simp [runSweep], by simp [runSweep],
      fun h ↦ by simp [runSweep] at h, fun j hj1 hj0 ↦ by omega⟩
  | succ m ih =>
    have hm : m ≤ n := Nat.le_of_succ_le hk
    have hlt : m < n := hk
    rcases ih hm with ⟨hcurr, hdem, hcut, hbest, hbest_pos, hmax⟩
    set st := runSweep G d ord m hm
    set w := ord ⟨m, hlt⟩
    have hw : w ∉ st.curr := hcurr ▸ not_mem_prefixSet_self ord hlt
    have hnext_curr : insert w st.curr = prefixSet ord (m + 1) := by
      rw [hcurr, ← prefixSet_succ ord hlt]
    have hnext_dem : st.currDemand + d w = demandSum d (insert w st.curr) := by
      rw [hdem, demandSum, demandSum, Finset.sum_insert hw, add_comm]
    have hnext_cut :
        st.currCut + (∑ v ∈ Finset.univ \ insert w st.curr, G.cap w v) -
          (∑ u ∈ st.curr, G.cap u w) = G.cutCap (insert w st.curr) := by
      rw [hcut, G.cutCap_insert hw]
    dsimp only [runSweep, sweepStep]
    split_ifs with hcmp
    · refine ⟨hnext_curr, hnext_dem, hnext_cut, by rw [hnext_dem, hnext_cut],
        fun _ ↦ ⟨m + 1, Nat.succ_le_succ (Nat.zero_le _), le_rfl, hnext_curr⟩,
        fun j hj1 hjm ↦ ?_⟩
      rcases Nat.eq_or_lt_of_le hjm with rfl | hltj
      · rw [← hnext_curr, hnext_dem, hnext_cut]
      · exact (hmax j hj1 (Nat.lt_succ_iff.1 hltj)).trans (le_of_lt hcmp)
    · refine ⟨hnext_curr, hnext_dem, hnext_cut, hbest,
        fun hpos ↦ let ⟨j, hj1, hjm, heq⟩ := hbest_pos hpos
          ⟨j, hj1, hjm.trans (Nat.le_succ m), heq⟩,
        fun j hj1 hjm ↦ ?_⟩
      rcases Nat.eq_or_lt_of_le hjm with rfl | hltj
      · rw [← hnext_curr, ← hnext_dem, ← hnext_cut]
        exact le_of_not_gt hcmp
      · exact hmax j hj1 (Nat.lt_succ_iff.1 hltj)

/-- Correctness of the explicit threshold-cut sweep algorithm `findThresholdCut`
(**Lemma 10**, `lem:threshold-cut`, `main.tex:286-297, 334`). -/
public theorem findThresholdCut_spec (G : DirGraph V) {φ d : V → ℝ}
    (hd : IsDemand d)
    (hpos : 0 < φ ⬝ᵥ (d - (divergenceMatrix V * capDiag G) *ᵥ potentialFlow φ)) :
    let S := findThresholdCut G φ d
    IsCut S ∧ G.cutCap S < demandSum d S ∧
      ∃ j, 1 ≤ j ∧ j < Fintype.card V ∧ S = prefixSet (decreasingOrder φ) j := by
  have hex := threshold_cut_prefix_exists G hd hpos (isDecreasingOrder_decreasingOrder φ)
  rcases hex with ⟨k, _, hklt, _⟩
  have hinv := runSweep_inv G d (decreasingOrder φ) (Fintype.card V - 1) (Nat.sub_le _ _)
  rcases hinv with ⟨_, _, _, hbest, hbest_pos, hmax⟩
  have hk_margin : 0 < demandSum d (prefixSet (decreasingOrder φ) (k.1 + 1)) -
      G.cutCap (prefixSet (decreasingOrder φ) (k.1 + 1)) := by linarith
  have hle := hmax (k.1 + 1) (Nat.succ_le_succ (Nat.zero_le _)) (Nat.succ_le_of_lt k.2)
  have hmargin_pos :
      0 < (runSweep G d (decreasingOrder φ) (Fintype.card V - 1) (Nat.sub_le _ _)).bestMargin :=
    lt_of_lt_of_le hk_margin hle
  rcases hbest_pos hmargin_pos with ⟨j, hj1, hjm, hj_eq⟩
  have hcard_pos : 0 < Fintype.card V := by omega
  have hjn : j < Fintype.card V := by omega
  dsimp only [findThresholdCut]
  refine ⟨hj_eq ▸ isCut_prefixSet (decreasingOrder φ) hj1 hjn, by linarith,
    ⟨j, hj1, hjn, hj_eq⟩⟩

/-- `(s, t)`-cut specialization of `findThresholdCut` (**Lemma 10**, `main.tex:296, 330-334`):
when `d = τ (1_s - 1_t)` with `τ > 0` and `φᵀ (d - D_G C_G f_φ) > 0`, `findThresholdCut G φ d`
returns an `(s, t)`-cut `S` with `c_G(∂⃗ S) < τ`. -/
public theorem findThresholdCut_st_cut (G : DirGraph V) {s t : V} {τ : ℝ} (hτ : 0 < τ)
    {φ : V → ℝ}
    (hpos : 0 < φ ⬝ᵥ (stDemand s t τ - (divergenceMatrix V * capDiag G) *ᵥ potentialFlow φ)) :
    let S := findThresholdCut G φ (stDemand s t τ)
    IsSTCut s t S ∧ G.cutCap S < τ := by
  have hspec := findThresholdCut_spec G (isDemand_stDemand s t τ) hpos
  exact isSTCut_and_cutCap_lt_of_stDemand G hτ hspec.2.1

end PrefixSweep

end Papers.arxiv_2411_19098
