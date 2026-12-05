module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongjun Liu, Ling Xia, Shasha Yan,
   "Quasihyperbolic metric and Gromov hyperbolic spaces I", arXiv:2409.12006,
   https://arxiv.org/abs/2409.12006. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_12006.QuasihyperbolicArcs
import TauCeti.Order.Interval.Finite

/-!
# Existence of Quasihyperbolic $h$-Short Arcs

This module proves Remark 2.2 of Hongjun Liu, Ling Xia, and Shasha Yan,
*Quasihyperbolic metric and Gromov hyperbolic spaces I* (`arXiv:2409.12006`): in any open
connected proper subset $s \subsetneq E$ of a real normed space $E$, for every pair of points
$x, y \in s$ and every $h > 0$, there exists a quasihyperbolic $h$-short arc
$\alpha : x \curvearrowright y$.

## Main declarations

- `Papers.arxiv_2409_12006.QuasihyperbolicArc.refl`: degenerate zero-length quasihyperbolic arc
  joining a point $x \in s$ to itself.
- `Papers.arxiv_2409_12006.exists_quasihyperbolicShortArc`: existence of a quasihyperbolic
  $h$-short arc $\alpha : x \curvearrowright y$ for any $x, y \in s$ and $h > 0$, constructed by
  polygonal approximation of an admissible piecewise-$C^1$ curve in $s$, inductive shortcutting of
  self-intersections, and quasihyperbolic arc-length reparametrization.

## Source correspondence

Read against `main.tex` (`arXiv:2409.12006`):

- Section 2.2, Remark 2.2 (`\label{re-2}`, lines 380–388):
  `QuasihyperbolicArc.refl`, `exists_quasihyperbolicShortArc`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2409_12006

open Filter MeasureTheory Set TauCeti Topology
open scoped ENNReal

section DegenerateArc

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The degenerate zero-length quasihyperbolic arc at a point $x \in s$. -/
def QuasihyperbolicArc.refl {s : Set E} (x : QuasihyperbolicPoint s) :
    QuasihyperbolicArc s x x where
  length := 0
  length_nonneg := le_rfl
  param := fun _ ↦ x.val
  piecewiseC1 := TauCeti.IsPiecewiseC1On.of_contDiffOn contDiffOn_const
  mapsTo := fun _ _ ↦ x.property
  param_zero := rfl
  param_length := rfl
  injOn := fun t₁ ht₁ t₂ ht₂ _ ↦ by
    rw [Icc_self, mem_singleton_iff] at ht₁ ht₂
    exact ht₁.trans ht₂.symm
  length_Icc := fun {a b} ha hab hb ↦ by
    have ha0 : a = 0 := le_antisymm (hab.trans hb) ha
    have hb0 : b = 0 := le_antisymm hb (ha.trans hab)
    simp [ha0, hb0]

end DegenerateArc

section PolygonalChains

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Affine segment parametrization $[0, 1] \to E$ from $a$ to $b$. -/
private def seg (a b : E) (t : ℝ) : E :=
  (1 - t) • a + t • b

private lemma seg_zero (a b : E) : seg a b 0 = a := by
  simp [seg]

private lemma seg_one (a b : E) : seg a b 1 = b := by
  simp [seg]

private lemma seg_eq_add (a b : E) (t : ℝ) : seg a b t = a + t • (b - a) := by
  dsimp [seg]
  rw [sub_smul, one_smul, smul_sub]
  abel

private lemma seg_sub (a b : E) (t₁ t₂ : ℝ) :
    seg a b t₂ - seg a b t₁ = (t₂ - t₁) • (b - a) := by
  rw [seg_eq_add, seg_eq_add, sub_smul]
  abel

private lemma seg_injOn {a b : E} (hab : a ≠ b) : InjOn (seg a b) (Icc (0 : ℝ) 1) := by
  intro t₁ _ t₂ _ heq
  have hsub : (t₂ - t₁) • (b - a) = 0 := by
    rw [← seg_sub, heq, sub_self]
  rcases smul_eq_zero.mp hsub with ht | hv
  · linarith
  · exact absurd (sub_eq_zero.mp hv).symm hab

private lemma seg_contDiff (a b : E) : ContDiff ℝ 1 (seg a b) :=
  ((contDiff_const.sub contDiff_id).smul contDiff_const).add
    (contDiff_id.smul contDiff_const)

private lemma seg_hasDerivAt (a b : E) (t : ℝ) : HasDerivAt (seg a b) (b - a) t := by
  have heq : seg a b = fun u : ℝ ↦ a + u • (b - a) := funext (seg_eq_add a b)
  rw [heq]
  simpa using ((hasDerivAt_id t).smul_const (b - a)).const_add a

private lemma seg_subsegment_eq (a b : E) (u v τ : ℝ) :
    seg (seg a b u) (seg a b v) τ = seg a b ((1 - τ) * u + τ * v) := by
  dsimp [seg]; module

private lemma seg_subsegment_mem {s : Set E} {a b : E}
    (hmem : ∀ t ∈ Icc (0 : ℝ) 1, seg a b t ∈ s) {u v : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) :
    ∀ τ ∈ Icc (0 : ℝ) 1, seg (seg a b u) (seg a b v) τ ∈ s := by
  intro τ hτ
  rw [seg_subsegment_eq]
  exact hmem _ ⟨by nlinarith [hu.1, hv.1, hτ.1, hτ.2], by nlinarith [hu.2, hv.2, hτ.1, hτ.2]⟩

/-- Quasihyperbolic length of the straight line segment from $a$ to $b$ relative to $s$. -/
private noncomputable def segLen (s : Set E) (a b : E) : ℝ :=
  Metric.quasihyperbolicLength s (seg a b) 0 1

private lemma segLen_nonneg (s : Set E) (a b : E) : 0 ≤ segLen s a b :=
  Metric.quasihyperbolicLength_nonneg s (seg a b) 0 1

private lemma segLen_self (s : Set E) (a : E) : segLen s a a = 0 := by
  have heq : seg a a = fun _ ↦ a := by ext t; simp [seg, ← add_smul]
  simp [segLen, heq]

private lemma segLen_pos {s : Set E} (hs : IsOpen s) (hne : sᶜ.Nonempty) {a b : E}
    (hab : a ≠ b) (hmem : ∀ t ∈ Icc (0 : ℝ) 1, seg a b t ∈ s) :
    0 < segLen s a b := by
  rw [segLen, Metric.quasihyperbolicLength_eq_integral (zero_le_one' ℝ)
    fun t _ ↦ seg_hasDerivAt a b t]
  have hcont : ContinuousOn (fun t ↦ ‖b - a‖ / Metric.boundaryDist s (seg a b t))
      (Icc (0 : ℝ) 1) :=
    continuousOn_const.div ((Metric.continuous_boundaryDist s).comp
      (seg_contDiff a b).continuous).continuousOn
      fun t ht ↦ (Metric.boundaryDist_pos_of_isOpen hs hne (hmem t ht)).ne'
  exact intervalIntegral.integral_pos (zero_lt_one' ℝ) hcont
    (fun t _ ↦ div_nonneg (norm_nonneg _) (Metric.boundaryDist_nonneg s (seg a b t)))
    ⟨0, left_mem_Icc.mpr (zero_le_one' ℝ), div_pos (norm_sub_pos_iff.mpr hab.symm)
      (Metric.boundaryDist_pos_of_isOpen hs hne
        (hmem 0 (left_mem_Icc.mpr (zero_le_one' ℝ))))⟩

private lemma segLen_subsegment_le {s : Set E} (hs : IsOpen s) (hne : sᶜ.Nonempty) {a b : E}
    (hmem : ∀ t ∈ Icc (0 : ℝ) 1, seg a b t ∈ s) {u v : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) :
    segLen s (seg a b u) (seg a b v) ≤ segLen s a b := by
  have heq : seg (seg a b u) (seg a b v) = fun τ ↦ seg a b ((v - u) * τ + u) := by
    ext τ
    rw [seg_subsegment_eq]
    congr 1; ring
  rw [segLen, segLen, heq, Metric.quasihyperbolicLength_comp_mul_add, mul_zero, zero_add,
    mul_one, sub_add_cancel]
  have hord : ∀ {p q : ℝ}, p ∈ Icc (0 : ℝ) 1 → q ∈ Icc (0 : ℝ) 1 → p ≤ q →
      Metric.quasihyperbolicLength s (seg a b) p q ≤
        Metric.quasihyperbolicLength s (seg a b) 0 1 := by
    intro p q hp hq hpq
    rw [Metric.quasihyperbolicLength_eq_integral hpq (fun t _ ↦ seg_hasDerivAt a b t),
      Metric.quasihyperbolicLength_eq_integral (zero_le_one' ℝ)
        (fun t _ ↦ seg_hasDerivAt a b t)]
    have hint : IntervalIntegrable
        (fun t ↦ ‖b - a‖ / Metric.boundaryDist s (seg a b t)) volume 0 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le (zero_le_one' ℝ)]
      exact continuousOn_const.div ((Metric.continuous_boundaryDist s).comp
        (seg_contDiff a b).continuous).continuousOn
        fun t ht ↦ (Metric.boundaryDist_pos_of_isOpen hs hne (hmem t ht)).ne'
    have hnonneg : ∀ t ∈ Icc (0 : ℝ) 1,
        0 ≤ ‖b - a‖ / Metric.boundaryDist s (seg a b t) := fun t _ ↦
      div_nonneg (norm_nonneg _) (Metric.boundaryDist_nonneg s (seg a b t))
    have h1 : (∫ t in (0 : ℝ)..p, ‖b - a‖ / Metric.boundaryDist s (seg a b t)) +
        (∫ t in p..q, ‖b - a‖ / Metric.boundaryDist s (seg a b t)) =
        ∫ t in (0 : ℝ)..q, ‖b - a‖ / Metric.boundaryDist s (seg a b t) :=
      intervalIntegral.integral_add_adjacent_intervals
        (hint.mono_set (uIcc_of_le (zero_le_one' ℝ) ▸ uIcc_of_le hp.1 ▸
          Icc_subset_Icc le_rfl (hpq.trans hq.2)))
        (hint.mono_set (uIcc_of_le (zero_le_one' ℝ) ▸ uIcc_of_le hpq ▸
          Icc_subset_Icc hp.1 hq.2))
    have h2 : (∫ t in (0 : ℝ)..q, ‖b - a‖ / Metric.boundaryDist s (seg a b t)) +
        (∫ t in q..1, ‖b - a‖ / Metric.boundaryDist s (seg a b t)) =
        ∫ t in (0 : ℝ)..1, ‖b - a‖ / Metric.boundaryDist s (seg a b t) :=
      intervalIntegral.integral_add_adjacent_intervals
        (hint.mono_set (uIcc_of_le (zero_le_one' ℝ) ▸ uIcc_of_le (hp.1.trans hpq) ▸
          Icc_subset_Icc le_rfl hq.2))
        (hint.mono_set (uIcc_of_le (zero_le_one' ℝ) ▸ uIcc_of_le hq.2 ▸
          Icc_subset_Icc (hp.1.trans hpq) le_rfl))
    have hi1 : 0 ≤ ∫ t in (0 : ℝ)..p, ‖b - a‖ / Metric.boundaryDist s (seg a b t) :=
      intervalIntegral.integral_nonneg hp.1 fun t ht ↦ hnonneg t ⟨ht.1, ht.2.trans (hpq.trans hq.2)⟩
    have hi2 : 0 ≤ ∫ t in q..1, ‖b - a‖ / Metric.boundaryDist s (seg a b t) :=
      intervalIntegral.integral_nonneg hq.2 fun t ht ↦ hnonneg t ⟨(hp.1.trans hpq).trans ht.1, ht.2⟩
    linarith
  rcases le_total u v with huv | hvu
  · exact hord hu hv huv
  · rw [Metric.quasihyperbolicLength_symm]
    exact hord hv hu hvu

/-- Containment of all $n$ segments of a polygonal chain $v_0, \dots, v_n$ inside $s$. -/
private def ChainIn (s : Set E) (n : ℕ) (v : ℕ → E) : Prop :=
  ∀ i < n, ∀ t ∈ Icc (0 : ℝ) 1, seg (v i) (v (i + 1)) t ∈ s

/-- Total quasihyperbolic length of a polygonal chain $v_0, \dots, v_n$. -/
private noncomputable def chainLen (s : Set E) (n : ℕ) (v : ℕ → E) : ℝ :=
  ∑ i ∈ Finset.range n, segLen s (v i) (v (i + 1))

/-- A polygonal chain $v_0, \dots, v_n$ is simple if every segment is non-degenerate, adjacent
segments meet only at their shared endpoint, and non-adjacent segments are disjoint. -/
private def IsSimpleChain (n : ℕ) (v : ℕ → E) : Prop :=
  (∀ i < n, v i ≠ v (i + 1)) ∧
  (∀ i, i + 1 < n → ∀ u ∈ Icc (0 : ℝ) 1, ∀ w ∈ Icc (0 : ℝ) 1,
    seg (v i) (v (i + 1)) u = seg (v (i + 1)) (v (i + 2)) w → u = 1 ∧ w = 0) ∧
  (∀ i j, i + 2 ≤ j → j < n → ∀ u ∈ Icc (0 : ℝ) 1, ∀ w ∈ Icc (0 : ℝ) 1,
    seg (v i) (v (i + 1)) u ≠ seg (v j) (v (j + 1)) w)

private lemma chainLen_drop_vertex (s : Set E) {n : ℕ} (v : ℕ → E) {i : ℕ} (hi : i < n) :
    let v' : ℕ → E := fun k ↦ if k ≤ i then v k else v (k + 1)
    chainLen s (n - 1) v' + segLen s (v i) (v (i + 1)) +
      (if i + 1 < n then segLen s (v (i + 1)) (v (i + 2)) else 0) =
      chainLen s n v + if i + 1 < n then segLen s (v i) (v (i + 2)) else 0 := by
  intro v'
  have hn1 : n = (n - 1) + 1 := by omega
  rcases lt_or_ge (i + 1) n with h2 | h2
  · simp only [h2, ↓reduceIte]
    have hi1 : i < n - 1 := by omega
    have hsplit_v' : chainLen s (n - 1) v' =
        (∑ k ∈ Finset.range i, segLen s (v' k) (v' (k + 1))) +
        segLen s (v' i) (v' (i + 1)) +
        ∑ k ∈ Finset.Ico (i + 1) (n - 1), segLen s (v' k) (v' (k + 1)) := by
      rw [chainLen, ← Finset.sum_range_add_sum_Ico _ (Nat.le_of_lt hi1),
        Finset.sum_eq_sum_Ico_succ_bot hi1, add_assoc, add_left_comm]
    have hsplit_v : chainLen s n v =
        (∑ k ∈ Finset.range i, segLen s (v k) (v (k + 1))) +
        segLen s (v i) (v (i + 1)) + segLen s (v (i + 1)) (v (i + 2)) +
        ∑ k ∈ Finset.Ico (i + 2) n, segLen s (v k) (v (k + 1)) := by
      rw [chainLen, ← Finset.sum_range_add_sum_Ico _ (by omega : i + 2 ≤ n),
        Finset.sum_range_succ, Finset.sum_range_succ]
    have hleft : ∑ k ∈ Finset.range i, segLen s (v' k) (v' (k + 1)) =
        ∑ k ∈ Finset.range i, segLen s (v k) (v (k + 1)) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      simp [v', Nat.le_of_lt hk, Nat.succ_le_of_lt hk]
    have hmid : segLen s (v' i) (v' (i + 1)) = segLen s (v i) (v (i + 2)) := by
      simp [v']
    have hright : ∑ k ∈ Finset.Ico (i + 1) (n - 1), segLen s (v' k) (v' (k + 1)) =
        ∑ k ∈ Finset.Ico (i + 2) n, segLen s (v k) (v (k + 1)) := by
      refine Finset.sum_nbij (· + 1) ?_ ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_Ico] at hk ⊢
        omega
      · intro k₁ hk₁ k₂ hk₂ h
        simp only [Finset.mem_coe, Finset.mem_Ico] at hk₁ hk₂
        dsimp only at h
        omega
      · intro m hm
        simp only [Finset.mem_coe, Finset.mem_Ico] at hm ⊢
        refine ⟨m - 1, Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨by omega, by omega⟩), ?_⟩
        dsimp only; omega
      · intro k hk
        simp only [Finset.mem_Ico] at hk
        simp [v', show ¬ k ≤ i by omega, show ¬ k + 1 ≤ i by omega]
    rw [hsplit_v', hsplit_v, hleft, hmid, hright]
    ring
  · have hi_eq : i = n - 1 := by omega
    have hnot : ¬ i + 1 < n := not_lt.mpr h2
    simp only [hnot, ↓reduceIte]
    have h1 : chainLen s (n - 1) v' =
        ∑ k ∈ Finset.range (n - 1), segLen s (v k) (v (k + 1)) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      simp [v', show k ≤ i by omega, show k + 1 ≤ i by omega]
    have h2' : chainLen s n v =
        (∑ k ∈ Finset.range (n - 1), segLen s (v k) (v (k + 1))) +
        segLen s (v (n - 1)) (v n) := by
      rw [chainLen, hn1, Finset.sum_range_succ, ← hn1]
    rw [h1, h2', hi_eq, ← hn1]

private lemma exists_simple_chain {s : Set E} (hs : IsOpen s) (hne : sᶜ.Nonempty) :
    ∀ (n : ℕ) (v : ℕ → E), 1 ≤ n → v 0 ≠ v n → ChainIn s n v →
      ∃ (n' : ℕ) (v' : ℕ → E), 1 ≤ n' ∧ v' 0 = v 0 ∧ v' n' = v n ∧
        ChainIn s n' v' ∧ IsSimpleChain n' v' ∧ chainLen s n' v' ≤ chainLen s n v := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro v hn1 hne0n hchain
    by_cases hsimp : IsSimpleChain n v
    · exact ⟨n, v, hn1, rfl, rfl, hchain, hsimp, le_rfl⟩
    by_cases hc1 : ∀ i < n, v i ≠ v (i + 1)
    swap
    · push Not at hc1
      obtain ⟨i, hi, heq_vv⟩ := hc1
      -- Case 1: adjacent equal vertices `v i = v (i + 1)`
      have hn2 : 2 ≤ n := by
        by_contra hlt
        have hn_eq : n = 1 := by omega
        have hi0 : i = 0 := by omega
        rw [hn_eq] at hne0n
        rw [hi0] at heq_vv
        exact hne0n heq_vv
      let v' : ℕ → E := fun k ↦ if k ≤ i then v k else v (k + 1)
      have hv'0 : v' 0 = v 0 := by simp [v']
      have hv'n : v' (n - 1) = v n := by
        dsimp [v']
        split_ifs with hle
        · have : n - 1 = i := by omega
          have hnn : i + 1 = n := by omega
          rw [this, heq_vv, hnn]
        · have : (n - 1) + 1 = n := by omega
          rw [this]
      have hchain' : ChainIn s (n - 1) v' := by
        intro k hk t ht
        rcases lt_trichotomy k i with hlt | rfl | hgt
        · simp only [v', Nat.le_of_lt hlt, Nat.succ_le_of_lt hlt, ↓reduceIte]
          exact hchain k (by omega) t ht
        · simp only [v', le_rfl, Nat.not_succ_le_self, ↓reduceIte, heq_vv]
          exact hchain (k + 1) (by omega) t ht
        · simp only [v', not_le.mpr hgt, not_le.mpr (Nat.lt_succ_of_lt hgt), ↓reduceIte]
          exact hchain (k + 1) (by omega) t ht
      have hlen' : chainLen s (n - 1) v' = chainLen s n v := by
        have hdrop := chainLen_drop_vertex s v hi
        dsimp only at hdrop
        change chainLen s (n - 1) v' + segLen s (v i) (v (i + 1)) + _ = _ at hdrop
        rw [← heq_vv, segLen_self, add_zero] at hdrop
        split_ifs at hdrop with h2
        · exact add_right_cancel hdrop
        · exact add_right_cancel hdrop
      obtain ⟨n'', v'', hn'', hv''0, hv''n, hchain'', hsimp'', hlen''⟩ :=
        ih (n - 1) (by omega) v' (by omega) (by rw [hv'0, hv'n]; exact hne0n) hchain'
      exact ⟨n'', v'', hn'', hv''0.trans hv'0, hv''n.trans hv'n, hchain'', hsimp'',
        hlen''.trans hlen'.le⟩
    by_cases hc2 : ∀ i, i + 1 < n → ∀ u ∈ Icc (0 : ℝ) 1, ∀ w ∈ Icc (0 : ℝ) 1,
        seg (v i) (v (i + 1)) u = seg (v (i + 1)) (v (i + 2)) w → u = 1 ∧ w = 0
    swap
    · push Not at hc2
      obtain ⟨i, hi2, u, hu, w, hw, heq_adj, hnot_end⟩ := hc2
      -- Case 2: adjacent segments meet at an interior point
      have heq1 : v i ≠ v (i + 1) := hc1 i (by omega)
      have heq2 : v (i + 1) ≠ v (i + 2) := hc1 (i + 1) hi2
      have hu1 : u ≠ 1 := by
        rintro rfl
        rw [seg_one] at heq_adj
        exact hnot_end rfl (seg_injOn heq2 (left_mem_Icc.mpr zero_le_one) hw
          ((seg_zero _ _).trans heq_adj)).symm
      have hw0 : w ≠ 0 := by
        rintro rfl
        rw [seg_zero] at heq_adj
        exact hnot_end (seg_injOn heq1 hu (right_mem_Icc.mpr zero_le_one)
          (heq_adj.trans (seg_one _ _).symm)) rfl
      have hα_pos : 0 < 1 - u := sub_pos.mpr (lt_of_le_of_ne hu.2 hu1)
      have hw_pos : 0 < w := lt_of_le_of_ne hw.1 (Ne.symm hw0)
      have hvec : (1 - u) • (v i - v (i + 1)) = w • (v (i + 2) - v (i + 1)) := by
        have h1 : seg (v i) (v (i + 1)) u - v (i + 1) = (1 - u) • (v i - v (i + 1)) := by
          dsimp [seg]; module
        have h2 : seg (v (i + 1)) (v (i + 2)) w - v (i + 1) = w • (v (i + 2) - v (i + 1)) := by
          rw [seg_eq_add, add_sub_cancel_left]
        rw [← h1, ← h2, heq_adj]
      have hsub_seg : (∀ t ∈ Icc (0 : ℝ) 1, seg (v i) (v (i + 2)) t ∈ s) ∧
          segLen s (v i) (v (i + 2)) ≤
            segLen s (v i) (v (i + 1)) + segLen s (v (i + 1)) (v (i + 2)) := by
        rcases le_total (1 - u) w with hle | hle
        · have hratio : (1 - u) / w ∈ Icc (0 : ℝ) 1 :=
            ⟨div_nonneg hα_pos.le hw_pos.le, (div_le_one hw_pos).mpr hle⟩
          have hvi2 : v (i + 2) = seg (v (i + 1)) (v i) ((1 - u) / w) := by
            rw [seg_eq_add, div_eq_inv_mul, ← smul_smul, hvec, inv_smul_smul₀ hw0,
              add_sub_cancel]
          have hvi2' : v (i + 2) = seg (v i) (v (i + 1)) (1 - (1 - u) / w) := by
            rw [hvi2]; dsimp [seg]; rw [sub_sub_cancel]; abel
          have hseg0 : seg (v i) (v (i + 2)) =
              seg (seg (v i) (v (i + 1)) 0) (seg (v i) (v (i + 1)) (1 - (1 - u) / w)) := by
            rw [seg_zero, hvi2']
          have hmem_vi2 : ∀ t ∈ Icc (0 : ℝ) 1, seg (v i) (v (i + 2)) t ∈ s := by
            rw [hseg0]
            exact seg_subsegment_mem (hchain i (by omega))
              (left_mem_Icc.mpr zero_le_one) ⟨sub_nonneg.mpr hratio.2, sub_le_self 1 hratio.1⟩
          have hlen_vi2 : segLen s (v i) (v (i + 2)) ≤ segLen s (v i) (v (i + 1)) := by
            have h := segLen_subsegment_le hs hne (hchain i (by omega))
              (left_mem_Icc.mpr zero_le_one) ⟨sub_nonneg.mpr hratio.2, sub_le_self 1 hratio.1⟩
            rwa [seg_zero, ← hvi2'] at h
          exact ⟨hmem_vi2, hlen_vi2.trans (le_add_of_nonneg_right (segLen_nonneg _ _ _))⟩
        · have hratio : w / (1 - u) ∈ Icc (0 : ℝ) 1 :=
            ⟨div_nonneg hw_pos.le hα_pos.le, (div_le_one hα_pos).mpr hle⟩
          have hvi : v i = seg (v (i + 1)) (v (i + 2)) (w / (1 - u)) := by
            rw [seg_eq_add, div_eq_inv_mul, ← smul_smul, ← hvec, inv_smul_smul₀ hα_pos.ne',
              add_sub_cancel]
          have hseg1 : seg (v i) (v (i + 2)) =
              seg (seg (v (i + 1)) (v (i + 2)) (w / (1 - u))) (seg (v (i + 1)) (v (i + 2)) 1) := by
            rw [seg_one, hvi]
          have hmem_vi : ∀ t ∈ Icc (0 : ℝ) 1, seg (v i) (v (i + 2)) t ∈ s := by
            rw [hseg1]
            exact seg_subsegment_mem (hchain (i + 1) hi2) hratio (right_mem_Icc.mpr zero_le_one)
          have hlen_vi : segLen s (v i) (v (i + 2)) ≤ segLen s (v (i + 1)) (v (i + 2)) := by
            have h := segLen_subsegment_le hs hne (hchain (i + 1) hi2)
              hratio (right_mem_Icc.mpr zero_le_one)
            rwa [seg_one, ← hvi] at h
          exact ⟨hmem_vi, hlen_vi.trans (le_add_of_nonneg_left (segLen_nonneg _ _ _))⟩
      let v' : ℕ → E := fun k ↦ if k ≤ i then v k else v (k + 1)
      have hv'0 : v' 0 = v 0 := by simp [v']
      have hv'n : v' (n - 1) = v n := by
        dsimp [v']; split_ifs with hle <;> [omega; skip]
        rw [show (n - 1) + 1 = n by omega]
      have hchain' : ChainIn s (n - 1) v' := by
        intro k hk t ht
        rcases lt_trichotomy k i with hlt | rfl | hgt
        · simp only [v', Nat.le_of_lt hlt, Nat.succ_le_of_lt hlt, ↓reduceIte]
          exact hchain k (by omega) t ht
        · simp only [v', le_rfl, Nat.not_succ_le_self, ↓reduceIte]
          exact hsub_seg.1 t ht
        · simp only [v', not_le.mpr hgt, not_le.mpr (Nat.lt_succ_of_lt hgt), ↓reduceIte]
          exact hchain (k + 1) (by omega) t ht
      have hlen' : chainLen s (n - 1) v' ≤ chainLen s n v := by
        have hdrop := chainLen_drop_vertex s v (by omega : i < n)
        dsimp only at hdrop
        change chainLen s (n - 1) v' + segLen s (v i) (v (i + 1)) + _ = _ at hdrop
        simp only [hi2, ↓reduceIte] at hdrop
        linarith [hsub_seg.2]
      obtain ⟨n'', v'', hn'', hv''0, hv''n, hchain'', hsimp'', hlen''⟩ :=
        ih (n - 1) (by omega) v' (by omega) (by rw [hv'0, hv'n]; exact hne0n) hchain'
      exact ⟨n'', v'', hn'', hv''0.trans hv'0, hv''n.trans hv'n, hchain'', hsimp'',
        hlen''.trans hlen'⟩
    · -- Case 3: non-adjacent segments meet at `p = seg (v i) (v (i + 1)) u`
      have hc3 : ¬ (∀ i j, i + 2 ≤ j → j < n → ∀ u ∈ Icc (0 : ℝ) 1, ∀ w ∈ Icc (0 : ℝ) 1,
          seg (v i) (v (i + 1)) u ≠ seg (v j) (v (j + 1)) w) :=
        fun h3 ↦ hsimp ⟨hc1, hc2, h3⟩
      push Not at hc3
      obtain ⟨i, j, hij, hj, u, hu, w, hw, heq_nonadj⟩ := hc3
      let p : E := seg (v i) (v (i + 1)) u
      let n' : ℕ := n + 1 + i - j
      let v' : ℕ → E := fun k ↦ if k ≤ i then v k else if k = i + 1 then p else v (k + j - (i + 1))
      have hv'0 : v' 0 = v 0 := by simp [v']
      have hv'n : v' n' = v n := by
        dsimp [v']
        split_ifs with h1 h2
        · omega
        · omega
        · congr 1; omega
      have hchain' : ChainIn s n' v' := by
        intro k hk t ht
        rcases lt_trichotomy k i with hlt | rfl | hgt
        · simp only [v', Nat.le_of_lt hlt, Nat.succ_le_of_lt hlt, ↓reduceIte]
          exact hchain k (by omega) t ht
        · simp only [v', le_rfl, Nat.not_succ_le_self, ↓reduceIte]
          have hseg_eq : seg (v k) p t =
              seg (seg (v k) (v (k + 1)) 0) (seg (v k) (v (k + 1)) u) t := by
            simp [p, seg_zero]
          rw [hseg_eq]
          exact seg_subsegment_mem (hchain k (by omega)) (left_mem_Icc.mpr zero_le_one) hu t ht
        · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hgt) with hik | hgt2
          · subst hik
            simp only [v', Nat.not_succ_le_self, ↓reduceIte, show ¬ i + 2 ≤ i by omega,
              show i + 2 ≠ i + 1 by omega]
            rw [show i + 2 + j - (i + 1) = j + 1 by omega]
            have hseg_eq : seg p (v (j + 1)) t =
                seg (seg (v j) (v (j + 1)) w) (seg (v j) (v (j + 1)) 1) t := by
              simp [p, heq_nonadj, seg_one]
            rw [hseg_eq]
            exact seg_subsegment_mem (hchain j hj) hw (right_mem_Icc.mpr zero_le_one) t ht
          · simp only [v', not_le.mpr hgt, not_le.mpr (Nat.lt_succ_of_lt hgt),
              show k ≠ i + 1 by omega, show k + 1 ≠ i + 1 by omega, ↓reduceIte]
            rw [show k + 1 + j - (i + 1) = (k + j - (i + 1)) + 1 by omega]
            exact hchain (k + j - (i + 1)) (by omega) t ht
      have hlen' : chainLen s n' v' ≤ chainLen s n v := by
        have hsplit1 : chainLen s n' v' =
            (∑ k ∈ Finset.range i, segLen s (v' k) (v' (k + 1))) +
            segLen s (v' i) (v' (i + 1)) + segLen s (v' (i + 1)) (v' (i + 2)) +
            ∑ k ∈ Finset.Ico (i + 2) n', segLen s (v' k) (v' (k + 1)) := by
          rw [chainLen, ← Finset.sum_range_add_sum_Ico _ (by omega : i + 2 ≤ n'),
            Finset.sum_range_succ, Finset.sum_range_succ]
        have hsplit2 : chainLen s n v =
            (∑ k ∈ Finset.range i, segLen s (v k) (v (k + 1))) +
            segLen s (v i) (v (i + 1)) +
            (∑ k ∈ Finset.Ico (i + 1) j, segLen s (v k) (v (k + 1))) +
            segLen s (v j) (v (j + 1)) +
            ∑ k ∈ Finset.Ico (j + 1) n, segLen s (v k) (v (k + 1)) := by
          rw [chainLen, ← Finset.sum_range_add_sum_Ico _ (Nat.le_of_lt hj),
            Finset.sum_eq_sum_Ico_succ_bot hj,
            ← Finset.sum_range_add_sum_Ico _ (by omega : i + 1 ≤ j),
            Finset.sum_range_succ]
          ring
        have hL : ∑ k ∈ Finset.range i, segLen s (v' k) (v' (k + 1)) =
            ∑ k ∈ Finset.range i, segLen s (v k) (v (k + 1)) := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          rw [Finset.mem_range] at hk
          simp [v', Nat.le_of_lt hk, Nat.succ_le_of_lt hk]
        have hR : ∑ k ∈ Finset.Ico (i + 2) n', segLen s (v' k) (v' (k + 1)) =
            ∑ k ∈ Finset.Ico (j + 1) n, segLen s (v k) (v (k + 1)) := by
          refine Finset.sum_nbij (fun k ↦ k + j - (i + 1)) ?_ ?_ ?_ ?_
          · intro k hk; simp only [Finset.mem_Ico] at hk ⊢; omega
          · intro k₁ hk₁ k₂ hk₂ h
            simp only [Finset.mem_coe, Finset.mem_Ico] at hk₁ hk₂
            dsimp only at h
            omega
          · intro m hm; simp only [Finset.mem_coe, Finset.mem_Ico] at hm ⊢
            refine ⟨m + (i + 1) - j, Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨by omega, by omega⟩),
              ?_⟩
            dsimp only; omega
          · intro k hk; simp only [Finset.mem_Ico] at hk
            simp only [v', show ¬ k ≤ i by omega, show ¬ k + 1 ≤ i by omega,
              show k ≠ i + 1 by omega, show k + 1 ≠ i + 1 by omega, ↓reduceIte]
            rw [show k + 1 + j - (i + 1) = (k + j - (i + 1)) + 1 by omega]
        have hseg1 : segLen s (v' i) (v' (i + 1)) ≤ segLen s (v i) (v (i + 1)) := by
          have : v' i = seg (v i) (v (i + 1)) 0 := by simp [v', seg_zero]
          have : v' (i + 1) = seg (v i) (v (i + 1)) u := by simp [v', p]
          rw [‹v' i = _›, ‹v' (i + 1) = _›]
          exact segLen_subsegment_le hs hne (hchain i (by omega)) (left_mem_Icc.mpr zero_le_one) hu
        have hseg2 : segLen s (v' (i + 1)) (v' (i + 2)) ≤ segLen s (v j) (v (j + 1)) := by
          have : v' (i + 1) = seg (v j) (v (j + 1)) w := by simp [v', p, heq_nonadj]
          have : v' (i + 2) = seg (v j) (v (j + 1)) 1 := by
            simp only [v', show ¬ i + 2 ≤ i by omega, show i + 2 ≠ i + 1 by omega, ↓reduceIte,
              seg_one]
            congr 1; omega
          rw [‹v' (i + 1) = _›, ‹v' (i + 2) = _›]
          exact segLen_subsegment_le hs hne (hchain j hj) hw (right_mem_Icc.mpr zero_le_one)
        have hmid_nonneg : 0 ≤ ∑ k ∈ Finset.Ico (i + 1) j, segLen s (v k) (v (k + 1)) :=
          Finset.sum_nonneg fun k _ ↦ segLen_nonneg _ _ _
        linarith
      obtain ⟨n'', v'', hn'', hv''0, hv''n, hchain'', hsimp'', hlen''⟩ :=
        ih n' (by omega) v' (by omega) (by rw [hv'0, hv'n]; exact hne0n) hchain'
      exact ⟨n'', v'', hn'', hv''0.trans hv'0, hv''n.trans hv'n, hchain'', hsimp'',
        hlen''.trans hlen'⟩

private lemma norm_sub_le_integral_norm_deriv_of_isPiecewiseC1On {γ : ℝ → E} {a b : ℝ}
    (hab : a ≤ b) (hγ : TauCeti.IsPiecewiseC1On γ a b) :
    ‖γ b - γ a‖ ≤ ∫ t in a..b, ‖deriv γ t‖ := by
  have hint : IntervalIntegrable (fun t ↦ ‖deriv γ t‖) volume a b :=
    hγ.intervalIntegrable_deriv.norm
  obtain ⟨p, _, hC1⟩ := hγ.exists_breakpoints
  refine TauCeti.Icc_induction_of_disjoint_Ioo (p := p)
    (Q := fun c d ↦ ‖γ d - γ c‖ ≤ ∫ t in c..d, ‖deriv γ t‖)
    (fun c d hcd hsub hdisj ↦ ?_) (fun c m d hcm hmd hsub h₁ h₂ ↦ ?_) hab Subset.rfl
  · rcases hcd.eq_or_lt with rfl | hlt
    · simp
    have hc1 : ContDiffOn ℝ 1 γ (Icc c d) := hC1 c d (uIcc_of_le hab ▸ hsub) hdisj
    have hdiff : DifferentiableOn ℝ γ (uIoo c d) := fun t ht ↦ by
      rw [uIoo_of_le hlt.le] at ht
      exact ((hc1.differentiableOn one_ne_zero).differentiableAt
        (Icc_mem_nhds ht.1 ht.2)).differentiableWithinAt
    have h1 := TauCeti.norm_sub_le_densityLength (u := γ) (γ := γ) (ρ := fun _ : E ↦ (1 : ℝ))
      (uIcc_of_le hlt.le ▸ hc1.continuousOn) hdiff
      (Filter.Eventually.of_forall fun t _ ↦ by simp)
      (by simpa using hint.mono_set (uIcc_of_le hab ▸ uIcc_of_le hlt.le ▸ hsub))
    rwa [TauCeti.densityLength_eq_intervalIntegral _ _ hlt.le,
      show (fun t ↦ (1 : ℝ) * ‖deriv γ t‖) = fun t ↦ ‖deriv γ t‖ by ext t; ring] at h1
  · have htri : ‖γ d - γ c‖ ≤ ‖γ m - γ c‖ + ‖γ d - γ m‖ := by
      simpa using norm_add_le (γ m - γ c) (γ d - γ m)
    have hsub_c : a ≤ c := (hsub ⟨le_rfl, hcm.trans hmd⟩).1
    have hsub_d : d ≤ b := (hsub ⟨hcm.trans hmd, le_rfl⟩).2
    have hadd : (∫ t in c..m, ‖deriv γ t‖) + (∫ t in m..d, ‖deriv γ t‖) =
        ∫ t in c..d, ‖deriv γ t‖ :=
      intervalIntegral.integral_add_adjacent_intervals
        (hint.mono_set (uIcc_of_le hab ▸ uIcc_of_le hcm ▸ Icc_subset_Icc hsub_c (hmd.trans hsub_d)))
        (hint.mono_set (uIcc_of_le hab ▸ uIcc_of_le hmd ▸ Icc_subset_Icc (hsub_c.trans hcm) hsub_d))
    linarith

private lemma exists_chain_of_isPiecewiseC1On {s : Set E} (hs : IsOpen s) (hne : sᶜ.Nonempty)
    {γ : ℝ → E} (hγ : TauCeti.IsPiecewiseC1On γ 0 1) (hmem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ s)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (v : ℕ → E), 1 ≤ n ∧ v 0 = γ 0 ∧ v n = γ 1 ∧ ChainIn s n v ∧
      chainLen s n v < Metric.quasihyperbolicLength s γ 0 1 + ε := by
  have hγcont : ContinuousOn γ (Icc (0 : ℝ) 1) := uIcc_of_le (zero_le_one' ℝ) ▸ hγ.continuousOn
  have hbd_cont : ContinuousOn (fun t ↦ Metric.boundaryDist s (γ t)) (Icc (0 : ℝ) 1) :=
    (Metric.continuous_boundaryDist s).comp_continuousOn hγcont
  obtain ⟨t₀, ht₀, ht₀_min⟩ :=
    isCompact_Icc.exists_isMinOn ⟨0, left_mem_Icc.mpr (zero_le_one' ℝ)⟩ hbd_cont
  set δ₀ : ℝ := Metric.boundaryDist s (γ t₀)
  have hδ₀ : 0 < δ₀ := Metric.boundaryDist_pos_of_isOpen hs hne (hmem t₀ ht₀)
  have hbd_ge : ∀ t ∈ Icc (0 : ℝ) 1, δ₀ ≤ Metric.boundaryDist s (γ t) := fun t ht ↦ ht₀_min ht
  set L₀ : ℝ := Metric.quasihyperbolicLength s γ 0 1
  have hL₀ : 0 ≤ L₀ := Metric.quasihyperbolicLength_nonneg s γ 0 1
  set η : ℝ := ε / (L₀ + 1)
  have hη : 0 < η := div_pos hε (by linarith)
  have hηL : (1 + η) * L₀ < L₀ + ε := by
    have : η * L₀ < ε := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
      nlinarith
    linarith
  set ε₁ : ℝ := min (δ₀ / 4) (η * δ₀ / (2 + η))
  have hε₁ : 0 < ε₁ := lt_min (by linarith) (div_pos (mul_pos hη hδ₀) (by linarith))
  have hε₁_δ : ε₁ ≤ δ₀ / 4 := min_le_left _ _
  have hε₁_η : (2 + η) * ε₁ ≤ η * δ₀ :=
    (le_div_iff₀' (by linarith)).mp (min_le_right _ _)
  obtain ⟨δu, hδu, huc⟩ :=
    Metric.uniformContinuousOn_iff.mp (isCompact_Icc.uniformContinuousOn_of_continuous hγcont)
      ε₁ hε₁
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δu)
  let n : ℕ := N + 1
  let v : ℕ → E := fun k ↦ γ ((k : ℝ) / (n : ℝ))
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hstep : 1 / (n : ℝ) < δu := by
    rw [div_lt_iff₀ hn_pos]
    have h1 : 1 < (N : ℝ) * δu := (div_lt_iff₀ hδu).mp hN
    have hn_eq : (n : ℝ) = (N : ℝ) + 1 := by simp [n]
    rw [hn_eq, mul_add, mul_one]
    nlinarith
  have hseg_bound : ∀ k < n,
      (∀ τ ∈ Icc (0 : ℝ) 1, seg (v k) (v (k + 1)) τ ∈ s) ∧
      segLen s (v k) (v (k + 1)) ≤
        (1 + η) * Metric.quasihyperbolicLength s γ ((k : ℝ) / (n : ℝ))
          (((k + 1 : ℕ) : ℝ) / (n : ℝ)) := by
    intro k hk
    let a : ℝ := (k : ℝ) / (n : ℝ)
    let b : ℝ := ((k + 1 : ℕ) : ℝ) / (n : ℝ)
    have ha0 : 0 ≤ a := div_nonneg (Nat.cast_nonneg k) hn_pos.le
    have hab : a ≤ b := div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hn_pos.le
    have hb1 : b ≤ 1 := (div_le_one hn_pos).mpr (by exact_mod_cast Nat.succ_le_of_lt hk)
    have hba : b - a = 1 / (n : ℝ) := by
      dsimp [a, b]; push_cast; ring
    have hdist_ab : ∀ t₁ ∈ Icc a b, ∀ t₂ ∈ Icc a b, dist (γ t₁) (γ t₂) ≤ ε₁ := by
      intro t₁ ht₁ t₂ ht₂
      have ht₁' : t₁ ∈ Icc (0 : ℝ) 1 := ⟨ha0.trans ht₁.1, ht₁.2.trans hb1⟩
      have ht₂' : t₂ ∈ Icc (0 : ℝ) 1 := ⟨ha0.trans ht₂.1, ht₂.2.trans hb1⟩
      have hdt : dist t₁ t₂ < δu := by
        rw [Real.dist_eq, abs_lt]
        constructor <;> linarith [ht₁.1, ht₁.2, ht₂.1, ht₂.2]
      exact (huc t₁ ht₁' t₂ ht₂' hdt).le
    obtain ⟨tk, htk, htk_min⟩ :=
      isCompact_Icc.exists_isMinOn ⟨a, left_mem_Icc.mpr hab⟩
        (hbd_cont.mono (Icc_subset_Icc ha0 hb1))
    set Bk : ℝ := Metric.boundaryDist s (γ tk)
    have hBk_ge : δ₀ ≤ Bk := hbd_ge tk ⟨ha0.trans htk.1, htk.2.trans hb1⟩
    have hBk_sub_pos : 0 < Bk - ε₁ := by linarith
    have hdist_vk : dist (v k) (v (k + 1)) ≤ ε₁ :=
      hdist_ab a ⟨le_rfl, hab⟩ b ⟨hab, le_rfl⟩
    have hvk_ge_Bk : Bk ≤ Metric.boundaryDist s (v k) := htk_min ⟨le_rfl, hab⟩
    have hmem_seg : ∀ τ ∈ Icc (0 : ℝ) 1, seg (v k) (v (k + 1)) τ ∈ s := by
      intro τ hτ
      by_contra hnot
      have h1 : Metric.boundaryDist s (v k) ≤ dist (v k) (seg (v k) (v (k + 1)) τ) :=
        Metric.boundaryDist_le_dist_of_notMem hnot
      have h2 : dist (v k) (seg (v k) (v (k + 1)) τ) = τ * dist (v k) (v (k + 1)) := by
        rw [seg_eq_add, dist_comm, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_eq_abs, abs_of_nonneg hτ.1, ← dist_eq_norm, dist_comm]
      have h3 : τ * dist (v k) (v (k + 1)) ≤ ε₁ :=
        (mul_le_of_le_one_left dist_nonneg hτ.2).trans hdist_vk
      linarith
    have hbd_seg : ∀ τ ∈ Icc (0 : ℝ) 1,
        Bk - ε₁ ≤ Metric.boundaryDist s (seg (v k) (v (k + 1)) τ) := by
      intro τ hτ
      have h1 : Metric.boundaryDist s (v k) - Metric.boundaryDist s (seg (v k) (v (k + 1)) τ) ≤
          dist (v k) (seg (v k) (v (k + 1)) τ) :=
        (le_abs_self _).trans (Metric.abs_boundaryDist_sub_le s (v k) _)
      have h2 : dist (v k) (seg (v k) (v (k + 1)) τ) ≤ ε₁ := by
        rw [seg_eq_add, dist_comm, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_eq_abs, abs_of_nonneg hτ.1, ← dist_eq_norm, dist_comm]
        exact (mul_le_of_le_one_left dist_nonneg hτ.2).trans hdist_vk
      linarith
    have hseg_le1 : segLen s (v k) (v (k + 1)) ≤ ‖v (k + 1) - v k‖ / (Bk - ε₁) := by
      rw [segLen, Metric.quasihyperbolicLength_eq_integral (zero_le_one' ℝ)
        fun τ _ ↦ seg_hasDerivAt (v k) (v (k + 1)) τ]
      have hint_seg : IntervalIntegrable
          (fun τ ↦ ‖v (k + 1) - v k‖ / Metric.boundaryDist s (seg (v k) (v (k + 1)) τ))
          volume 0 1 := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [uIcc_of_le (zero_le_one' ℝ)]
        exact continuousOn_const.div ((Metric.continuous_boundaryDist s).comp
          (seg_contDiff (v k) (v (k + 1))).continuous).continuousOn
          fun τ hτ ↦ (Metric.boundaryDist_pos_of_isOpen hs hne (hmem_seg τ hτ)).ne'
      have hmono := intervalIntegral.integral_mono_on (zero_le_one' ℝ) hint_seg
        (intervalIntegrable_const (c := ‖v (k + 1) - v k‖ / (Bk - ε₁)))
        fun τ hτ ↦ div_le_div_of_nonneg_left (norm_nonneg _) hBk_sub_pos (hbd_seg τ hτ)
      simpa using hmono
    have hseg_le2 : ‖v (k + 1) - v k‖ ≤ ∫ t in a..b, ‖deriv γ t‖ :=
      norm_sub_le_integral_norm_deriv_of_isPiecewiseC1On hab
        (hγ.mono (uIcc_of_le (zero_le_one' ℝ) ▸ uIcc_of_le hab ▸ Icc_subset_Icc ha0 hb1))
    have hbd_upper : ∀ t ∈ Icc a b, Metric.boundaryDist s (γ t) ≤ (1 + η) * (Bk - ε₁) := by
      intro t ht
      have h1 : Metric.boundaryDist s (γ t) - Bk ≤ dist (γ t) (γ tk) :=
        (le_abs_self _).trans (Metric.abs_boundaryDist_sub_le s (γ t) (γ tk))
      have h2 : dist (γ t) (γ tk) ≤ ε₁ := hdist_ab t ht tk htk
      nlinarith
    have hint_qh : IntervalIntegrable
        (fun t ↦ Metric.quasihyperbolicDensity s (γ t) * ‖deriv γ t‖) volume a b :=
      Metric.intervalIntegrable_quasihyperbolicSpeed_of_isPiecewiseC1On hs hne
        (hγ.mono (uIcc_of_le (zero_le_one' ℝ) ▸ uIcc_of_le hab ▸ Icc_subset_Icc ha0 hb1))
        fun t ht ↦ hmem t (Icc_subset_Icc ha0 hb1 (uIcc_of_le hab ▸ ht))
    have hseg_le3 : (∫ t in a..b, ‖deriv γ t‖) / (Bk - ε₁) ≤
        (1 + η) * Metric.quasihyperbolicLength s γ a b := by
      rw [div_eq_inv_mul, ← intervalIntegral.integral_const_mul,
        Metric.quasihyperbolicLength_def, TauCeti.densityLength_eq_intervalIntegral _ _ hab,
        ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hab
        (hγ.intervalIntegrable_deriv.norm.mono_set
          (uIcc_of_le (zero_le_one' ℝ) ▸ uIcc_of_le hab ▸ Icc_subset_Icc ha0 hb1) |>.const_mul _)
        (hint_qh.const_mul _) fun t ht ↦ ?_
      rw [Metric.quasihyperbolicDensity_def]
      have hdt_pos : 0 < Metric.boundaryDist s (γ t) :=
        Metric.boundaryDist_pos_of_isOpen hs hne (hmem t (Icc_subset_Icc ha0 hb1 ht))
      have hinv : (Bk - ε₁)⁻¹ ≤ (1 + η) * (Metric.boundaryDist s (γ t))⁻¹ := by
        rw [← one_div, ← one_div, mul_one_div, div_le_div_iff₀ hBk_sub_pos hdt_pos]
        nlinarith [hbd_upper t ht]
      calc (Bk - ε₁)⁻¹ * ‖deriv γ t‖
          ≤ ((1 + η) * (Metric.boundaryDist s (γ t))⁻¹) * ‖deriv γ t‖ :=
            mul_le_mul_of_nonneg_right hinv (norm_nonneg _)
        _ = (1 + η) * ((Metric.boundaryDist s (γ t))⁻¹ * ‖deriv γ t‖) := by ring
    exact ⟨hmem_seg,
      hseg_le1.trans ((div_le_div_of_nonneg_right hseg_le2 hBk_sub_pos.le).trans hseg_le3)⟩
  have hint_full : IntervalIntegrable
      (fun t ↦ Metric.quasihyperbolicDensity s (γ t) * ‖deriv γ t‖) volume 0 1 :=
    Metric.intervalIntegrable_quasihyperbolicSpeed_of_isPiecewiseC1On hs hne hγ
      (uIcc_of_le (zero_le_one' ℝ) ▸ hmem)
  have hsum_qh : ∀ m ≤ n,
      (∑ k ∈ Finset.range m,
        Metric.quasihyperbolicLength s γ ((k : ℝ) / (n : ℝ)) (((k + 1 : ℕ) : ℝ) / (n : ℝ))) =
      Metric.quasihyperbolicLength s γ 0 ((m : ℝ) / (n : ℝ)) := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ihm =>
      rw [Finset.sum_range_succ, ihm (Nat.le_of_succ_le hm)]
      have hm1 : ((m + 1 : ℕ) : ℝ) / (n : ℝ) ≤ 1 :=
        (div_le_one hn_pos).mpr (by exact_mod_cast hm)
      have hm_mem : (m : ℝ) / (n : ℝ) ∈ uIcc (0 : ℝ) (((m + 1 : ℕ) : ℝ) / (n : ℝ)) := by
        rw [uIcc_of_le (div_nonneg (Nat.cast_nonneg _) hn_pos.le)]
        exact ⟨div_nonneg (Nat.cast_nonneg _) hn_pos.le,
          div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ m) hn_pos.le⟩
      exact Metric.quasihyperbolicLength_add hm_mem
        (hint_full.mono_set (uIcc_of_le (zero_le_one' ℝ) ▸
          uIcc_of_le (div_nonneg (Nat.cast_nonneg _) hn_pos.le) ▸
          Icc_subset_Icc le_rfl hm1))
  have hchain_len : chainLen s n v ≤ (1 + η) * L₀ := by
    calc chainLen s n v
        ≤ ∑ k ∈ Finset.range n,
            (1 + η) * Metric.quasihyperbolicLength s γ ((k : ℝ) / (n : ℝ))
              (((k + 1 : ℕ) : ℝ) / (n : ℝ)) :=
          Finset.sum_le_sum fun k hk ↦ (hseg_bound k (Finset.mem_range.mp hk)).2
      _ = (1 + η) * ∑ k ∈ Finset.range n,
            Metric.quasihyperbolicLength s γ ((k : ℝ) / (n : ℝ))
              (((k + 1 : ℕ) : ℝ) / (n : ℝ)) := by
          rw [← Finset.mul_sum]
      _ = (1 + η) * L₀ := by
          rw [hsum_qh n le_rfl, div_self hn_pos.ne']
  exact ⟨n, v, by omega, by simp [v], by simp [v],
    fun k hk ↦ (hseg_bound k hk).1, hchain_len.trans_lt hηL⟩

end PolygonalChains

section ArcLengthReparametrization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Quasihyperbolic arc-length reparametrization of a single non-degenerate segment
$[a, b] \subset s$ onto $[0, \mathrm{segLen}\ s\ a\ b]$. -/
private lemma exists_seg_unitSpeed {s : Set E} (hs : IsOpen s) (hne : sᶜ.Nonempty) {a b : E}
    (hab : a ≠ b) (hmem : ∀ t ∈ Icc (0 : ℝ) 1, seg a b t ∈ s) :
    ∃ γ : ℝ → E,
      ContDiffOn ℝ 1 γ (Icc 0 (segLen s a b)) ∧
      γ 0 = a ∧ γ (segLen s a b) = b ∧
      (∀ u ∈ Icc 0 (segLen s a b), ∃ τ ∈ Icc (0 : ℝ) 1, γ u = seg a b τ) ∧
      InjOn γ (Icc 0 (segLen s a b)) ∧
      ∀ c d : ℝ, 0 ≤ c → c ≤ d → d ≤ segLen s a b →
        Metric.quasihyperbolicLength s γ c d = d - c := by
  let L : ℝ := segLen s a b
  have hL : 0 < L := segLen_pos hs hne hab hmem
  let g : ℝ → ℝ := fun τ ↦
    ‖b - a‖ / Metric.boundaryDist s (seg a b (projIcc (0 : ℝ) 1 zero_le_one τ))
  have hg_cont : Continuous g := by
    refine continuous_const.div ((Metric.continuous_boundaryDist s).comp
      ((seg_contDiff a b).continuous.comp
        (continuous_subtype_val.comp continuous_projIcc))) fun τ ↦ ?_
    exact (Metric.boundaryDist_pos_of_isOpen hs hne
      (hmem _ (projIcc (0 : ℝ) 1 zero_le_one τ).2)).ne'
  have hg_pos : ∀ τ : ℝ, 0 < g τ := fun τ ↦
    div_pos (norm_sub_pos_iff.mpr hab.symm)
      (Metric.boundaryDist_pos_of_isOpen hs hne
        (hmem _ (projIcc (0 : ℝ) 1 zero_le_one τ).2))
  let F : ℝ → ℝ := fun τ ↦ ∫ u in (0 : ℝ)..τ, g u
  have hF_deriv : ∀ τ : ℝ, HasDerivAt F (g τ) τ := fun τ ↦
    (hg_cont.integral_hasStrictDerivAt 0 τ).hasDerivAt
  have hF_cont : Continuous F := Differentiable.continuous fun τ ↦ (hF_deriv τ).differentiableAt
  have hF_mono : StrictMono F := strictMono_of_deriv_pos fun τ ↦ by
    rw [(hF_deriv τ).deriv]; exact hg_pos τ
  have hF0 : F 0 = 0 := intervalIntegral.integral_same
  have hF1 : F 1 = L := by
    dsimp [F, L, segLen]
    rw [Metric.quasihyperbolicLength_eq_integral (zero_le_one' ℝ) fun t _ ↦ seg_hasDerivAt a b t]
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [uIcc_of_le (zero_le_one' ℝ)] at hu
    dsimp [g]
    rw [projIcc_of_mem zero_le_one hu]
  let ψ : ℝ → ℝ := Function.invFunOn F (Icc (-1 : ℝ) 2)
  have hIcc_sub : Icc 0 L ⊆ Ioo (F (-1)) (F 2) := by
    intro u hu
    have hneg1 : F (-1) < 0 := hF0 ▸ hF_mono (by norm_num : (-1 : ℝ) < 0)
    have htwo : L < F 2 := hF1 ▸ hF_mono (by norm_num : (1 : ℝ) < 2)
    exact ⟨hneg1.trans_le hu.1, hu.2.trans_lt htwo⟩
  have hIoo_sub : Ioo (F (-1)) (F 2) ⊆ F '' Icc (-1 : ℝ) 2 := by
    intro u hu
    have hmem_Icc : u ∈ Icc (F (-1)) (F 2) := ⟨hu.1.le, hu.2.le⟩
    exact intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 2) hF_cont.continuousOn hmem_Icc
  have hψ_mem_big : ∀ u ∈ Ioo (F (-1)) (F 2), ψ u ∈ Icc (-1 : ℝ) 2 ∧ F (ψ u) = u := by
    intro u hu
    have hinv := Function.invFunOn_eq (hIoo_sub hu)
    exact ⟨Function.invFunOn_mem (hIoo_sub hu), hinv⟩
  have hψ_eq_of_F : ∀ τ ∈ Icc (-1 : ℝ) 2, ψ (F τ) = τ := fun τ hτ ↦
    hF_mono.injective.injOn (Function.invFunOn_mem ⟨τ, hτ, rfl⟩) hτ
      (Function.invFunOn_eq ⟨τ, hτ, rfl⟩)
  have hψ_cont : ContinuousOn ψ (Ioo (F (-1)) (F 2)) := by
    let e : Icc (-1 : ℝ) 2 ≃ₜ Icc (F (-1)) (F 2) := by
      refine (Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective
        (fun x : Icc (-1 : ℝ) 2 ↦ (⟨F x.1, ⟨hF_mono.monotone x.2.1, hF_mono.monotone x.2.2⟩⟩ :
          Icc (F (-1)) (F 2)))
        ⟨fun x y h ↦ Subtype.ext (hF_mono.injective (congrArg Subtype.val h)),
         fun y ↦ by
           obtain ⟨τ, hτ, hτeq⟩ :=
             intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 2) hF_cont.continuousOn y.2
           exact ⟨⟨τ, hτ⟩, Subtype.ext hτeq⟩⟩) ?_)
      exact Continuous.subtype_mk (hF_cont.comp continuous_subtype_val) _
    rw [continuousOn_iff_continuous_domRestrict]
    have hrestrict : (Ioo (F (-1)) (F 2)).domRestrict ψ =
        fun u : Ioo (F (-1)) (F 2) ↦ (e.symm ⟨u.1, ⟨u.2.1.le, u.2.2.le⟩⟩).1 := by
      ext u
      have h1 : F (e.symm ⟨u.1, ⟨u.2.1.le, u.2.2.le⟩⟩).1 = u.1 :=
        congrArg Subtype.val (e.apply_symm_apply ⟨u.1, ⟨u.2.1.le, u.2.2.le⟩⟩)
      exact hF_mono.injective.injOn (hψ_mem_big u.1 u.2).1
        (e.symm ⟨u.1, ⟨u.2.1.le, u.2.2.le⟩⟩).2 ((hψ_mem_big u.1 u.2).2.trans h1.symm)
    rw [hrestrict]
    exact continuous_subtype_val.comp (e.symm.continuous.comp
      (Continuous.subtype_mk continuous_subtype_val _))
  have hψ_deriv : ∀ u ∈ Ioo (F (-1)) (F 2), HasDerivAt ψ (g (ψ u))⁻¹ u := by
    intro u hu
    have hnhds : Ioo (F (-1)) (F 2) ∈ 𝓝 u := isOpen_Ioo.mem_nhds hu
    exact HasDerivAt.of_local_left_inverse
      (hψ_cont.continuousAt hnhds) (hF_deriv (ψ u)) (hg_pos (ψ u)).ne'
      (Filter.eventually_of_mem hnhds fun y hy ↦ (hψ_mem_big y hy).2)
  have hψ_c1 : ContDiffOn ℝ 1 ψ (Ioo (F (-1)) (F 2)) := by
    refine contDiffOn_of_continuousOn_differentiableOn_deriv (fun m hm ↦ ?_) (fun m hm ↦ ?_)
    · have hm1 : m ≤ 1 := Nat.cast_le.mp hm
      interval_cases m
      · simpa only [iteratedDerivWithin_zero] using hψ_cont
      · have hd_eq : EqOn (iteratedDerivWithin 1 ψ (Ioo (F (-1)) (F 2)))
            (fun u ↦ (g (ψ u))⁻¹) (Ioo (F (-1)) (F 2)) := by
          intro u hu
          rw [iteratedDerivWithin_one, derivWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hu)]
          exact (hψ_deriv u hu).deriv
        exact ((hg_cont.comp_continuousOn hψ_cont).inv₀ fun u hu ↦ (hg_pos (ψ u)).ne').congr
          hd_eq
    · have hm0 : m < 1 := Nat.cast_lt.mp hm
      interval_cases m
      have hdiff_ψ : DifferentiableOn ℝ ψ (Ioo (F (-1)) (F 2)) :=
        fun u hu ↦ (hψ_deriv u hu).differentiableAt.differentiableWithinAt
      simpa only [iteratedDerivWithin_zero] using hdiff_ψ
  let γ : ℝ → E := seg a b ∘ ψ
  have hγ_c1 : ContDiffOn ℝ 1 γ (Icc 0 L) :=
    (seg_contDiff a b).contDiffOn.comp (hψ_c1.mono hIcc_sub) fun _ _ ↦ mem_univ _
  have hψ0 : ψ 0 = 0 := by
    have h0 := hψ_eq_of_F 0 ⟨by norm_num, by norm_num⟩
    rwa [hF0] at h0
  have hψL : ψ L = 1 := by
    have h1 := hψ_eq_of_F 1 ⟨by norm_num, by norm_num⟩
    rwa [hF1] at h1
  have hψ_Icc : ∀ u ∈ Icc 0 L, ψ u ∈ Icc (0 : ℝ) 1 := by
    intro u hu
    have hu' := hψ_mem_big u (hIcc_sub hu)
    constructor
    · by_contra hlt; push Not at hlt
      have : F (ψ u) < F 0 := hF_mono hlt
      linarith [hu.1, hu'.2, hF0]
    · by_contra hgt; push Not at hgt
      have : F 1 < F (ψ u) := hF_mono hgt
      linarith [hu.2, hu'.2, hF1]
  refine ⟨γ, hγ_c1,
    by dsimp only [γ, Function.comp_apply]; rw [hψ0, seg_zero],
    by dsimp only [γ, Function.comp_apply]; rw [hψL, seg_one],
    fun u hu ↦ ⟨ψ u, hψ_Icc u hu, rfl⟩, ?_, ?_⟩
  · intro u₁ hu₁ u₂ hu₂ heq
    have hτ := seg_injOn hab (hψ_Icc u₁ hu₁) (hψ_Icc u₂ hu₂) heq
    have hFτ := congrArg F hτ
    rwa [(hψ_mem_big u₁ (hIcc_sub hu₁)).2, (hψ_mem_big u₂ (hIcc_sub hu₂)).2] at hFτ
  · intro c d hc hcd hd
    have hsub_Icc : Icc c d ⊆ Icc 0 L := Icc_subset_Icc hc hd
    have hderiv_γ : ∀ u ∈ Ioo c d, HasDerivAt γ ((g (ψ u))⁻¹ • (b - a)) u := by
      intro u hu
      have hu' : u ∈ Ioo (F (-1)) (F 2) := hIcc_sub (hsub_Icc (Ioo_subset_Icc_self hu))
      simpa using (seg_hasDerivAt a b (ψ u)).scomp u (hψ_deriv u hu')
    rw [Metric.quasihyperbolicLength_eq_integral hcd hderiv_γ]
    have hcongr : ∫ u in c..d, ‖(g (ψ u))⁻¹ • (b - a)‖ / Metric.boundaryDist s (γ u) =
        ∫ u in c..d, (1 : ℝ) := by
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [uIcc_of_le hcd] at hu
      have hu0L : u ∈ Icc 0 L := hsub_Icc hu
      have hψu : ψ u ∈ Icc (0 : ℝ) 1 := hψ_Icc u hu0L
      have hbd_pos : 0 < Metric.boundaryDist s (γ u) :=
        Metric.boundaryDist_pos_of_isOpen hs hne (hmem (ψ u) hψu)
      have hg_val : g (ψ u) = ‖b - a‖ / Metric.boundaryDist s (γ u) := by
        dsimp [g, γ]
        rw [projIcc_of_mem zero_le_one hψu]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hg_pos (ψ u))), hg_val]
      have hba_ne : ‖b - a‖ ≠ 0 := (norm_sub_pos_iff.mpr hab.symm).ne'
      have hbd_ne : Metric.boundaryDist s (γ u) ≠ 0 := hbd_pos.ne'
      field_simp
    simp [hcongr]

/-- Cumulative quasihyperbolic length along the first $k$ segments of a polygonal chain. -/
private noncomputable def cumChainLen (s : Set E) (v : ℕ → E) : ℕ → ℝ
  | 0 => 0
  | k + 1 => cumChainLen s v k + segLen s (v k) (v (k + 1))

private lemma cumChainLen_zero (s : Set E) (v : ℕ → E) : cumChainLen s v 0 = 0 := rfl

private lemma cumChainLen_succ (s : Set E) (v : ℕ → E) (k : ℕ) :
    cumChainLen s v (k + 1) = cumChainLen s v k + segLen s (v k) (v (k + 1)) := rfl

private lemma cumChainLen_eq_chainLen (s : Set E) (v : ℕ → E) (n : ℕ) :
    cumChainLen s v n = chainLen s n v := by
  induction n with
  | zero => simp [cumChainLen, chainLen]
  | succ n ih =>
    rw [cumChainLen_succ, ih]
    conv_rhs => rw [chainLen]
    rw [chainLen, Finset.sum_range_succ]

private lemma cumChainLen_strictMono {s : Set E} (hs : IsOpen s) (hne : sᶜ.Nonempty)
    {n : ℕ} {v : ℕ → E} (hchain : ChainIn s n v) (hsimp : IsSimpleChain n v) :
    ∀ i j, i < j → j ≤ n → cumChainLen s v i < cumChainLen s v j := by
  intro i j hij hj
  induction j with
  | zero => omega
  | succ j ih =>
    have hpos : 0 < segLen s (v j) (v (j + 1)) :=
      segLen_pos hs hne (hsimp.1 j (by omega)) (hchain j (by omega))
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hij) with rfl | hlt
    · rw [cumChainLen_succ]; linarith
    · rw [cumChainLen_succ]; linarith [ih hlt (by omega)]

private lemma cumChainLen_mono (s : Set E) (v : ℕ → E) {i j : ℕ} (hij : i ≤ j) :
    cumChainLen s v i ≤ cumChainLen s v j := by
  induction hij with
  | refl => exact le_rfl
  | @step m _ ih => rw [cumChainLen_succ]; linarith [segLen_nonneg s (v m) (v (m + 1))]

/-- Gluing a family of unit-speed segment parametrizations $\gamma_k : [0, L_k] \to E$ into a single
unit-speed piecewise-$C^1$ arc parametrization on $[0, \mathrm{chainLen}\ s\ n\ v]$. -/
private lemma exists_arc_of_simple_chain {s : Set E} (hs : IsOpen s) (hne : sᶜ.Nonempty)
    {n : ℕ} {v : ℕ → E} (hn : 1 ≤ n) (hchain : ChainIn s n v) (hsimp : IsSimpleChain n v)
    {x y : QuasihyperbolicPoint s} (hx : v 0 = x.val) (hy : v n = y.val) :
    ∃ α : QuasihyperbolicArc s x y, α.length = chainLen s n v := by
  choose γ hγ_c1 hγ0 hγL hγ_seg hγ_inj hγ_len using
    fun k (hk : k < n) ↦ exists_seg_unitSpeed hs hne (hsimp.1 k hk) (hchain k hk)
  let γ' : ℕ → ℝ → E := fun k ↦ if hk : k < n then γ k hk else fun _ ↦ v n
  have hγ'eq : ∀ k (hk : k < n), γ' k = γ k hk := fun k hk ↦ by simp [γ', hk]
  let b : ℕ → ℝ := cumChainLen s v
  have hb0 : b 0 = 0 := rfl
  have hbn : b n = chainLen s n v := cumChainLen_eq_chainLen s v n
  have hb_step : ∀ k < n, b (k + 1) - b k = segLen s (v k) (v (k + 1)) := fun k _ ↦ by
    dsimp [b]; rw [cumChainLen_succ]; ring
  have hb_strict : ∀ i j, i < j → j ≤ n → b i < b j :=
    cumChainLen_strictMono hs hne hchain hsimp
  have hb_mono : ∀ {i j}, i ≤ j → b i ≤ b j := fun hij ↦ cumChainLen_mono s v hij
  let glue : ℕ → ℝ → E := Nat.rec (fun _ ↦ v 0) fun m prev t ↦
    if m = 0 then γ' 0 (t - b 0)
    else if t ≤ b m then prev t
    else γ' m (t - b m)
  have hglue_mem_seg : ∀ m (hm : m ≤ n), 1 ≤ m → ∀ t ∈ Icc (b 0) (b m),
      ∃ k < m, ∃ τ ∈ Icc (0 : ℝ) 1, t ∈ Icc (b k) (b (k + 1)) ∧
        glue m t = seg (v k) (v (k + 1)) τ := by
    intro m
    induction m with
    | zero => intro _ h1; omega
    | succ m ih =>
      intro hm _ t ht
      by_cases hm0 : m = 0
      · subst hm0
        simp only [glue, ↓reduceIte, hγ'eq 0 (by omega)]
        have hu : t - b 0 ∈ Icc 0 (segLen s (v 0) (v 1)) :=
          ⟨sub_nonneg.mpr ht.1, by linarith [ht.2, hb_step 0 (by omega)]⟩
        obtain ⟨τ, hτ, hγeq⟩ := hγ_seg 0 (by omega) (t - b 0) hu
        exact ⟨0, Nat.zero_lt_one, τ, hτ, ht, hγeq⟩
      · simp only [glue, hm0, ↓reduceIte]
        by_cases hle : t ≤ b m
        · simp only [hle, ↓reduceIte]
          obtain ⟨k, hk, τ, hτ, htk, hgeq⟩ := ih (by omega) (by omega) t ⟨ht.1, hle⟩
          exact ⟨k, Nat.lt_succ_of_lt hk, τ, hτ, htk, hgeq⟩
        · simp only [hle, ↓reduceIte, hγ'eq m (by omega)]
          push Not at hle
          have hu : t - b m ∈ Icc 0 (segLen s (v m) (v (m + 1))) :=
            ⟨sub_nonneg.mpr hle.le, by linarith [ht.2, hb_step m (by omega)]⟩
          obtain ⟨τ, hτ, hγeq⟩ := hγ_seg m (by omega) (t - b m) hu
          exact ⟨m, Nat.lt_succ_self m, τ, hτ, ⟨hle.le, ht.2⟩, hγeq⟩
  have hglue_end : ∀ m (hm : m ≤ n), 1 ≤ m → glue m (b m) = v m := by
    intro m
    induction m with
    | zero => intro _ h1; omega
    | succ m ih =>
      intro hm _
      by_cases hm0 : m = 0
      · subst hm0
        simp only [glue, ↓reduceIte, hγ'eq 0 (by omega), hb_step 0 (by omega)]
        exact hγL 0 (by omega)
      · have hnot : ¬ b (m + 1) ≤ b m := not_le.mpr (hb_strict m (m + 1) (Nat.lt_succ_self m) hm)
        simp only [glue, hm0, ↓reduceIte, hnot, hγ'eq m (by omega), hb_step m (by omega)]
        exact hγL m (by omega)
  have hglue_zero : ∀ m (hm : m ≤ n), 1 ≤ m → glue m (b 0) = v 0 := by
    intro m
    induction m with
    | zero => intro _ h1; omega
    | succ m ih =>
      intro hm _
      by_cases hm0 : m = 0
      · subst hm0
        simp only [glue, ↓reduceIte, hγ'eq 0 (by omega), sub_self]
        exact hγ0 0 (by omega)
      · have hle : b 0 ≤ b m := hb_mono (Nat.zero_le m)
        simp only [glue, hm0, ↓reduceIte, hle]
        exact ih (by omega) (by omega)
  have hglue_c1 : ∀ m (hm : m ≤ n), 1 ≤ m → TauCeti.IsPiecewiseC1On (glue m) (b 0) (b m) := by
    intro m
    induction m with
    | zero => intro _ h1; omega
    | succ m ih =>
      intro hm _
      by_cases hm0 : m = 0
      · subst hm0
        simp only [zero_add] at hm ⊢
        have heq : EqOn (glue 1) (fun t ↦ γ 0 (by omega) (t + (-b 0))) (uIcc (b 0) (b 1)) := by
          intro t _; simp [glue, hγ'eq 0 (by omega), sub_eq_add_neg]
        refine TauCeti.IsPiecewiseC1On.congr ?_ heq
        have hc1 : ContDiffOn ℝ 1 (γ 0 (by omega)) (uIcc (b 0 - b 0) (b 1 - b 0)) := by
          rw [sub_self, hb_step 0 (by omega), uIcc_of_le (segLen_nonneg _ _ _)]
          exact hγ_c1 0 (by omega)
        simpa [sub_neg_eq_add] using
          (TauCeti.IsPiecewiseC1On.of_contDiffOn hc1).comp_add_const (-b 0)
      · have heq : EqOn (glue (m + 1))
            (fun t ↦ if t ≤ b m then glue m t else γ m (by omega) (t - b m))
            (uIcc (b 0) (b (m + 1))) := by
          intro t _; simp [glue, hm0, hγ'eq m (by omega)]
        refine TauCeti.IsPiecewiseC1On.congr ?_ heq
        have hright_c1 : TauCeti.IsPiecewiseC1On (fun t ↦ γ m (by omega) (t - b m))
            (b m) (b (m + 1)) := by
          have hc1 : ContDiffOn ℝ 1 (γ m (by omega)) (uIcc (b m - b m) (b (m + 1) - b m)) := by
            rw [sub_self, hb_step m (by omega), uIcc_of_le (segLen_nonneg _ _ _)]
            exact hγ_c1 m (by omega)
          simpa [sub_eq_add_neg, sub_neg_eq_add] using
            (TauCeti.IsPiecewiseC1On.of_contDiffOn hc1).comp_add_const (-b m)
        refine (ih (by omega) (by omega)).if_le hright_c1 (hb_mono (Nat.zero_le m))
          (hb_mono (Nat.le_succ m)) ?_
        rw [hglue_end m (by omega) (by omega), sub_self, hγ0 m (by omega)]
  have hglue_len : ∀ m (hm : m ≤ n), 1 ≤ m → ∀ c d : ℝ,
      b 0 ≤ c → c ≤ d → d ≤ b m → Metric.quasihyperbolicLength s (glue m) c d = d - c := by
    intro m
    induction m with
    | zero => intro _ h1; omega
    | succ m ih =>
      intro hm _ c d hc hcd hd
      by_cases hm0 : m = 0
      · subst hm0
        simp only [zero_add] at hm hd ⊢
        have hcongr : EqOn (fun t ↦ Metric.quasihyperbolicDensity s (glue 1 t) *
            ‖deriv (glue 1) t‖)
            (fun t ↦ Metric.quasihyperbolicDensity s (γ 0 (by omega) (1 * t + (-b 0))) *
              ‖deriv (fun u ↦ γ 0 (by omega) (1 * u + (-b 0))) t‖) (uIoo c d) := by
          intro t _; simp [glue, hγ'eq 0 (by omega), sub_eq_add_neg]
        rw [Metric.quasihyperbolicLength_def,
          TauCeti.densityLength_congr_of_eqOn hcongr,
          ← Metric.quasihyperbolicLength_def,
          Metric.quasihyperbolicLength_comp_mul_add, one_mul, one_mul,
          hγ_len 0 (by omega) (c + -b 0) (d + -b 0)
            (by linarith) (by linarith) (by linarith [hb_step 0 (by omega)])]
        ring
      · have hint_all : IntervalIntegrable
            (fun t ↦ Metric.quasihyperbolicDensity s (glue (m + 1) t) *
              ‖deriv (glue (m + 1)) t‖) volume c d := by
          refine Metric.intervalIntegrable_quasihyperbolicSpeed_of_isPiecewiseC1On hs hne
            ((hglue_c1 (m + 1) hm (by omega)).mono
              (uIcc_of_le hcd ▸ uIcc_of_le (hb_mono (Nat.zero_le (m + 1))) ▸
                Icc_subset_Icc hc hd))
            fun t ht ↦ ?_
          rw [uIcc_of_le hcd] at ht
          obtain ⟨k, hk, τ, hτ, _, hgeq⟩ := hglue_mem_seg (m + 1) hm (by omega) t
            ⟨hc.trans ht.1, ht.2.trans hd⟩
          rw [hgeq]; exact hchain k (by omega) τ hτ
        rcases le_total d (b m) with hdb | hbd
        · have hcongr : EqOn (fun t ↦ Metric.quasihyperbolicDensity s (glue (m + 1) t) *
              ‖deriv (glue (m + 1)) t‖)
              (fun t ↦ Metric.quasihyperbolicDensity s (glue m t) *
                ‖deriv (glue m) t‖) (uIoo c d) := by
            intro t ht
            dsimp only
            rw [uIoo_of_le hcd] at ht
            have hle : t ≤ b m := ht.2.le.trans hdb
            have hev : glue (m + 1) =ᶠ[𝓝 t] glue m := by
              filter_upwards [Iio_mem_nhds (ht.2.trans_le hdb)] with u hu
              simp [glue, hm0, hu.le]
            rw [hev.deriv_eq]
            simp [glue, hm0, hle]
          rw [Metric.quasihyperbolicLength_def, TauCeti.densityLength_congr_of_eqOn hcongr,
            ← Metric.quasihyperbolicLength_def]
          exact ih (by omega) (by omega) c d hc hcd hdb
        · rcases le_total (b m) c with hbc | hcb
          · have hcongr : EqOn (fun t ↦ Metric.quasihyperbolicDensity s (glue (m + 1) t) *
                ‖deriv (glue (m + 1)) t‖)
                (fun t ↦ Metric.quasihyperbolicDensity s (γ m (by omega) (1 * t + (-b m))) *
                  ‖deriv (fun u ↦ γ m (by omega) (1 * u + (-b m))) t‖) (uIoo c d) := by
              intro t ht
              dsimp only
              rw [uIoo_of_le hcd] at ht
              have hnot : ¬ t ≤ b m := not_le.mpr (hbc.trans_lt ht.1)
              have hev : glue (m + 1) =ᶠ[𝓝 t]
                  (fun u ↦ γ m (by omega) (1 * u + (-b m))) := by
                filter_upwards [Ioi_mem_nhds (hbc.trans_lt ht.1)] with u hu
                simp [glue, hm0, not_le.mpr hu, hγ'eq m (by omega), sub_eq_add_neg]
              rw [hev.deriv_eq]
              simp [glue, hm0, hnot, hγ'eq m (by omega), sub_eq_add_neg]
            rw [Metric.quasihyperbolicLength_def, TauCeti.densityLength_congr_of_eqOn hcongr,
              ← Metric.quasihyperbolicLength_def,
              Metric.quasihyperbolicLength_comp_mul_add, one_mul, one_mul,
              hγ_len m (by omega) (c + -b m) (d + -b m)
                (by linarith) (by linarith) (by linarith [hb_step m (by omega)])]
            ring
          · rw [← Metric.quasihyperbolicLength_add (mem_uIcc_of_le hcb hbd) hint_all]
            have h1 : Metric.quasihyperbolicLength s (glue (m + 1)) c (b m) = b m - c := by
              have hcongr : EqOn (fun t ↦ Metric.quasihyperbolicDensity s (glue (m + 1) t) *
                  ‖deriv (glue (m + 1)) t‖)
                  (fun t ↦ Metric.quasihyperbolicDensity s (glue m t) *
                    ‖deriv (glue m) t‖) (uIoo c (b m)) := by
                intro t ht
                dsimp only
                rw [uIoo_of_le hcb] at ht
                have hev : glue (m + 1) =ᶠ[𝓝 t] glue m := by
                  filter_upwards [Iio_mem_nhds ht.2] with u hu
                  simp [glue, hm0, hu.le]
                rw [hev.deriv_eq]
                simp [glue, hm0, ht.2.le]
              rw [Metric.quasihyperbolicLength_def, TauCeti.densityLength_congr_of_eqOn hcongr,
                ← Metric.quasihyperbolicLength_def]
              exact ih (by omega) (by omega) c (b m) hc hcb le_rfl
            have h2 : Metric.quasihyperbolicLength s (glue (m + 1)) (b m) d = d - b m := by
              have hcongr : EqOn (fun t ↦ Metric.quasihyperbolicDensity s (glue (m + 1) t) *
                  ‖deriv (glue (m + 1)) t‖)
                  (fun t ↦ Metric.quasihyperbolicDensity s (γ m (by omega) (1 * t + (-b m))) *
                    ‖deriv (fun u ↦ γ m (by omega) (1 * u + (-b m))) t‖) (uIoo (b m) d) := by
                intro t ht
                dsimp only
                rw [uIoo_of_le hbd] at ht
                have hev : glue (m + 1) =ᶠ[𝓝 t]
                    (fun u ↦ γ m (by omega) (1 * u + (-b m))) := by
                  filter_upwards [Ioi_mem_nhds ht.1] with u hu
                  simp [glue, hm0, not_le.mpr hu, hγ'eq m (by omega), sub_eq_add_neg]
                rw [hev.deriv_eq]
                simp [glue, hm0, not_le.mpr ht.1, hγ'eq m (by omega), sub_eq_add_neg]
              rw [Metric.quasihyperbolicLength_def, TauCeti.densityLength_congr_of_eqOn hcongr,
                ← Metric.quasihyperbolicLength_def,
                Metric.quasihyperbolicLength_comp_mul_add, one_mul, one_mul,
                hγ_len m (by omega) (b m + -b m) (d + -b m)
                  (by linarith) (by linarith) (by linarith [hb_step m (by omega)])]
              ring
            rw [h1, h2]; ring
  have hglue_inj : ∀ m (hm : m ≤ n), 1 ≤ m → InjOn (glue m) (Icc (b 0) (b m)) := by
    intro m
    induction m with
    | zero => intro _ h1; omega
    | succ m ih =>
      intro hm _ t₁ ht₁ t₂ ht₂ heq
      by_cases hm0 : m = 0
      · subst hm0
        simp only [glue, ↓reduceIte, hγ'eq 0 (by omega)] at heq
        have hu₁ : t₁ - b 0 ∈ Icc 0 (segLen s (v 0) (v 1)) :=
          ⟨sub_nonneg.mpr ht₁.1, by linarith [ht₁.2, hb_step 0 (by omega)]⟩
        have hu₂ : t₂ - b 0 ∈ Icc 0 (segLen s (v 0) (v 1)) :=
          ⟨sub_nonneg.mpr ht₂.1, by linarith [ht₂.2, hb_step 0 (by omega)]⟩
        linarith [hγ_inj 0 (by omega) hu₁ hu₂ heq]
      · simp only [glue, hm0, ↓reduceIte] at heq
        by_cases h1 : t₁ ≤ b m <;> by_cases h2 : t₂ ≤ b m
        · simp only [h1, h2, ↓reduceIte] at heq
          exact ih (by omega) (by omega) ⟨ht₁.1, h1⟩ ⟨ht₂.1, h2⟩ heq
        · simp only [h1, h2, ↓reduceIte, hγ'eq m (by omega)] at heq
          push Not at h2
          obtain ⟨k, hk, τ₁, hτ₁, _, hgeq₁⟩ := hglue_mem_seg m (by omega) (by omega) t₁ ⟨ht₁.1, h1⟩
          have hu₂ : t₂ - b m ∈ Icc 0 (segLen s (v m) (v (m + 1))) :=
            ⟨sub_nonneg.mpr h2.le, by linarith [ht₂.2, hb_step m (by omega)]⟩
          obtain ⟨τ₂, hτ₂, hgeq₂⟩ := hγ_seg m (by omega) (t₂ - b m) hu₂
          have hseg_eq : seg (v k) (v (k + 1)) τ₁ = seg (v m) (v (m + 1)) τ₂ :=
            hgeq₁.symm.trans (heq.trans hgeq₂)
          by_cases hkm : k + 1 = m
          · subst hkm
            obtain ⟨_, hτ₂0⟩ := hsimp.2.1 k hm τ₁ hτ₁ τ₂ hτ₂ hseg_eq
            have hγ_end : γ (k + 1) (by omega) (t₂ - b (k + 1)) = γ (k + 1) (by omega) 0 := by
              rw [hgeq₂, hτ₂0, seg_zero, hγ0 (k + 1) (by omega)]
            have ht₂_eq : t₂ - b (k + 1) = 0 :=
              hγ_inj (k + 1) (by omega) hu₂ (left_mem_Icc.mpr (segLen_nonneg _ _ _)) hγ_end
            linarith
          · exact absurd hseg_eq (hsimp.2.2 k m (by omega) hm τ₁ hτ₁ τ₂ hτ₂)
        · simp only [h1, h2, ↓reduceIte, hγ'eq m (by omega)] at heq
          push Not at h1
          obtain ⟨k, hk, τ₂, hτ₂, _, hgeq₂⟩ := hglue_mem_seg m (by omega) (by omega) t₂ ⟨ht₂.1, h2⟩
          have hu₁ : t₁ - b m ∈ Icc 0 (segLen s (v m) (v (m + 1))) :=
            ⟨sub_nonneg.mpr h1.le, by linarith [ht₁.2, hb_step m (by omega)]⟩
          obtain ⟨τ₁, hτ₁, hgeq₁⟩ := hγ_seg m (by omega) (t₁ - b m) hu₁
          have hseg_eq : seg (v k) (v (k + 1)) τ₂ = seg (v m) (v (m + 1)) τ₁ :=
            hgeq₂.symm.trans (heq.symm.trans hgeq₁)
          by_cases hkm : k + 1 = m
          · subst hkm
            obtain ⟨_, hτ₁0⟩ := hsimp.2.1 k hm τ₂ hτ₂ τ₁ hτ₁ hseg_eq
            have hγ_end : γ (k + 1) (by omega) (t₁ - b (k + 1)) = γ (k + 1) (by omega) 0 := by
              rw [hgeq₁, hτ₁0, seg_zero, hγ0 (k + 1) (by omega)]
            have ht₁_eq : t₁ - b (k + 1) = 0 :=
              hγ_inj (k + 1) (by omega) hu₁ (left_mem_Icc.mpr (segLen_nonneg _ _ _)) hγ_end
            linarith
          · exact absurd hseg_eq (hsimp.2.2 k m (by omega) hm τ₂ hτ₂ τ₁ hτ₁)
        · simp only [h1, h2, ↓reduceIte, hγ'eq m (by omega)] at heq
          push Not at h1 h2
          have hu₁ : t₁ - b m ∈ Icc 0 (segLen s (v m) (v (m + 1))) :=
            ⟨sub_nonneg.mpr h1.le, by linarith [ht₁.2, hb_step m (by omega)]⟩
          have hu₂ : t₂ - b m ∈ Icc 0 (segLen s (v m) (v (m + 1))) :=
            ⟨sub_nonneg.mpr h2.le, by linarith [ht₂.2, hb_step m (by omega)]⟩
          linarith [hγ_inj m (by omega) hu₁ hu₂ heq]
  refine ⟨⟨chainLen s n v, ?_, glue n, ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl⟩
  · rw [← hbn, ← hb0]; exact hb_mono (Nat.zero_le n)
  · simpa only [hb0, hbn] using hglue_c1 n le_rfl hn
  · intro t ht
    rw [← hb0, ← hbn] at ht
    obtain ⟨k, hk, τ, hτ, _, hgeq⟩ := hglue_mem_seg n le_rfl hn t ht
    rw [hgeq]; exact hchain k hk τ hτ
  · rw [← hb0, hglue_zero n le_rfl hn, hx]
  · rw [← hbn, hglue_end n le_rfl hn, hy]
  · rw [← hb0, ← hbn]; exact hglue_inj n le_rfl hn
  · intro c d hc hcd hd
    rw [← hb0] at hc; rw [← hbn] at hd
    exact hglue_len n le_rfl hn c d hc hcd hd

end ArcLengthReparametrization

section ShortArcExistence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {s : Set E} [hs : Fact (IsOpen s)] [hconn : Fact (IsConnected s)] [hne : Fact sᶜ.Nonempty]

/-- **Remark 2.2**: in an open connected proper subset $s \subsetneq E$ of a real
normed space $E$, for any two points $x, y \in s$ and any $h > 0$, there exists a quasihyperbolic
$h$-short arc $\alpha : x \curvearrowright y$. -/
theorem exists_quasihyperbolicShortArc (x y : QuasihyperbolicPoint s) {h : ℝ} (hh : 0 < h) :
    ∃ α : QuasihyperbolicArc s x y, IsQuasihyperbolicShortArc α h := by
  rcases eq_or_ne x y with rfl | hxy
  · refine ⟨QuasihyperbolicArc.refl x, ?_⟩
    rw [isQuasihyperbolicShortArc_iff]
    exact ⟨le_of_lt hh, by simp [QuasihyperbolicArc.refl, hh.le]⟩
  have hxy_val : x.val ≠ y.val := fun hval ↦ hxy (QuasihyperbolicPoint.ext hval)
  have hedist_lt : Metric.quasihyperbolicEDist s x.val y.val < ⊤ :=
    Metric.quasihyperbolicEDist_lt_top hs.out hconn.out hne.out x.property y.property
  have hlt : Metric.quasihyperbolicEDist s x.val y.val <
      ENNReal.ofReal (dist x y + h / 2) := by
    rw [dist_quasihyperbolicPoint_eq, Metric.quasihyperbolicDist_def,
      ENNReal.ofReal_add ENNReal.toReal_nonneg (half_pos hh).le,
      ENNReal.ofReal_toReal hedist_lt.ne]
    exact ENNReal.lt_add_right hedist_lt.ne (ENNReal.ofReal_pos.mpr (half_pos hh)).ne'
  rw [Metric.quasihyperbolicEDist_def] at hlt
  obtain ⟨γ, hlt1⟩ := iInf_lt_iff.mp hlt
  obtain ⟨hγ0, hlt2⟩ := iInf_lt_iff.mp hlt1
  obtain ⟨hγ1, hlt3⟩ := iInf_lt_iff.mp hlt2
  obtain ⟨hγ_c1, hlt4⟩ := iInf_lt_iff.mp hlt3
  obtain ⟨hγ_mem, hγ_len⟩ := iInf_lt_iff.mp hlt4
  have hγ_len_real : Metric.quasihyperbolicLength s γ 0 1 < dist x y + h / 2 :=
    (ENNReal.ofReal_lt_ofReal_iff (by linarith [dist_nonneg (x := x) (y := y)])).mp hγ_len
  obtain ⟨n, v, hn1, hv0, hvn, hchain, hchain_len⟩ :=
    exists_chain_of_isPiecewiseC1On hs.out hne.out hγ_c1 hγ_mem (half_pos hh)
  obtain ⟨n', v', hn', hv'0, hv'n, hchain', hsimp', hlen'⟩ :=
    exists_simple_chain hs.out hne.out n v hn1 (by rw [hv0, hvn, hγ0, hγ1]; exact hxy_val) hchain
  obtain ⟨α, hα_len⟩ :=
    exists_arc_of_simple_chain hs.out hne.out hn' hchain' hsimp'
      (hv'0.trans (hv0.trans hγ0)) (hv'n.trans (hvn.trans hγ1))
  refine ⟨α, ?_⟩
  rw [isQuasihyperbolicShortArc_iff]
  refine ⟨hh.le, ?_⟩
  linarith

end ShortArcExistence

end Papers.arxiv_2409_12006
