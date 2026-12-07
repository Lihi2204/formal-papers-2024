module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thorben Tröbst, Rajan Udwani, "Almost Tight
   Bounds for Online Hypergraph Matching", arXiv:2402.08775, https://arxiv.org/abs/2402.08775.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_08775.Defs
public import Papers.arxiv_2402_08775.FractionalLower
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Weighted Hypergraph Water-Filling: Step Integrals, Cover Lemma, and Discrete Algorithm 2

This module provides the step-function integration bridge, the level-by-level private minimum-weight
cover lemma, and the grid-discretized realization of Algorithm 2 (`alg:weighted_wf`,
`main.tex:648-664`) with repaired `< w_e` stopping threshold (the discrete counterpart of
continuous `≤ w_e`), establishing its free-disposal validity (`IsValid k`) for all `k ≥ 2`.

## Main definitions

* `Papers.arxiv_2402_08775.intervalSum`, `Papers.arxiv_2402_08775.sortedPts`: finite-breakpoint
  step-function integration over sorted real lists.
* `Papers.arxiv_2402_08775.fillLevel`: vertex fill-level step function
  `f_i(t) = ∑_{e : i ∈ e, w_e ≥ t} y_e` (`main.tex:650-651`).
* `Papers.arxiv_2402_08775.weightedPrice`: exact integral price
  `∑_{i ∈ e} ∫_0^{w_e} (k ln k)^{f_i(t) - 1} dt` (`main.tex:653`).
* `Papers.arxiv_2402_08775.weightedWaterFillingAlg`: grid-discretized Algorithm 2
  (`alg:weighted_wf`, `main.tex:648-664`) with repaired `< w_e` stopping threshold and
  coordinated level-by-level minimal disposal covers.

## Main results

* `Papers.arxiv_2402_08775.intervalSum_eq_intervalIntegral` and
  `Papers.arxiv_2402_08775.weightedPrice_eq_intervalIntegral`: equality between finite breakpoint
  sums and Mathlib's `intervalIntegral`.
* `Papers.arxiv_2402_08775.exists_private_min_cover`: existence of a disposal cover `D` of
  saturated vertices in which every disposed edge has a private saturated vertex attaining its
  minimum incident weight.
* `Papers.arxiv_2402_08775.weightedWaterFillingAlg_isValid`: `weightedWaterFillingAlg V k` is a
  valid free-disposal online algorithm for every `k ≥ 2`.
-/

public section

namespace Papers.arxiv_2402_08775

open MeasureTheory

/-! ### Sorted breakpoint lists and step-function integrals -/

section StepIntegrals

/-- Elementary sum of a function `g` evaluated at midpoints of consecutive intervals in `pts`. -/
noncomputable def intervalSum : List ℝ → (ℝ → ℝ) → ℝ
  | [], _ => 0
  | [_], _ => 0
  | a :: b :: rest, g => (b - a) * g ((a + b) / 2) + intervalSum (b :: rest) g

/-- Strictly increasing sorted list of elements of a finite set of real numbers. -/
noncomputable def sortedPts (s : Finset ℝ) : List ℝ :=
  s.sort (· ≤ ·)

/-- Membership in `sortedPts s` coincides with membership in `s`. -/
theorem mem_sortedPts {s : Finset ℝ} {x : ℝ} : x ∈ sortedPts s ↔ x ∈ s :=
  Finset.mem_sort (· ≤ ·)

/-- `sortedPts s` is strictly increasing (`Pairwise (· < ·)`). -/
theorem sortedPts_pairwise_lt (s : Finset ℝ) : (sortedPts s).Pairwise (· < ·) := by
  have hle : (sortedPts s).Pairwise (· ≤ ·) := s.pairwise_sort (· ≤ ·)
  have hne : (sortedPts s).Pairwise (· ≠ ·) := s.sort_nodup (· ≤ ·)
  exact (hle.and hne).imp fun h ↦ lt_of_le_of_ne h.1 h.2

/-- If `s` is nonempty, `sortedPts s` is nonempty. -/
theorem sortedPts_ne_nil {s : Finset ℝ} (hs : s.Nonempty) : sortedPts s ≠ [] := by
  intro h
  obtain ⟨x, hx⟩ := hs
  have := mem_sortedPts.mpr hx
  rw [h] at this
  exact List.not_mem_nil this

/-- If `a` is a lower bound of `s` and `a ∈ s`, then `a` is the head of `sortedPts s`. -/
theorem sortedPts_head_eq {s : Finset ℝ} {a : ℝ} (ha : a ∈ s) (hmin : ∀ x ∈ s, a ≤ x)
    (hne : sortedPts s ≠ []) : (sortedPts s).head hne = a := by
  have hmem_head : (sortedPts s).head hne ∈ s := mem_sortedPts.mp (List.head_mem hne)
  have h1 : a ≤ (sortedPts s).head hne := hmin _ hmem_head
  have ha_mem : a ∈ sortedPts s := mem_sortedPts.mpr ha
  obtain ⟨hd, tl, h⟩ := List.exists_cons_of_ne_nil hne
  have hhd : (sortedPts s).head hne = hd := by simp [h]
  rw [hhd] at h1 ⊢
  rw [h] at ha_mem
  rcases List.mem_cons.mp ha_mem with rfl | htl
  · rfl
  · have hpw := sortedPts_pairwise_lt s
    rw [h, List.pairwise_cons] at hpw
    linarith [hpw.1 a htl]

/-- If `b` is an upper bound of `s` and `b ∈ s`, then `b` is the last element of `sortedPts s`. -/
theorem sortedPts_getLast_eq {s : Finset ℝ} {b : ℝ} (hb : b ∈ s) (hmax : ∀ x ∈ s, x ≤ b)
    (hne : sortedPts s ≠ []) : (sortedPts s).getLast hne = b := by
  have hmem_last : (sortedPts s).getLast hne ∈ s := mem_sortedPts.mp (List.getLast_mem hne)
  have h1 : (sortedPts s).getLast hne ≤ b := hmax _ hmem_last
  have hb_mem : b ∈ sortedPts s := mem_sortedPts.mpr hb
  have hpw := sortedPts_pairwise_lt s
  set last := (sortedPts s).getLast hne
  have hsplit : sortedPts s = (sortedPts s).dropLast ++ [last] :=
    (List.dropLast_append_getLast hne).symm
  rw [hsplit] at hb_mem hpw
  rcases List.mem_append.mp hb_mem with hinit | hsing
  · have hlt : b < last := (List.pairwise_append.mp hpw).2.2 b hinit last (by simp)
    linarith
  · exact (List.mem_singleton.mp hsing).symm

/-- No element of `s` lies strictly between two consecutive entries of `sortedPts s`. -/
theorem sortedPts_no_between {s : Finset ℝ} {i : ℕ} (hi : i + 1 < (sortedPts s).length)
    {z : ℝ} (hz : z ∈ s) :
    ¬ ((sortedPts s)[i] < z ∧ z < (sortedPts s)[i + 1]) := by
  rintro ⟨h1, h2⟩
  have hz_mem : z ∈ sortedPts s := mem_sortedPts.mpr hz
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hz_mem
  have hpw := sortedPts_pairwise_lt s
  have hlt1 : i < j := by
    by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact lt_irrefl _ h1
    · exact lt_asymm h1 ((List.pairwise_iff_getElem.mp hpw) j i (by omega) (by omega) hlt)
  have hlt2 : j < i + 1 := by
    by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact lt_irrefl _ h2
    · exact lt_asymm h2 ((List.pairwise_iff_getElem.mp hpw) (i + 1) j hi hj hlt)
  omega

/-- `intervalSum` written as a finite sum over consecutive interval indices. -/
theorem intervalSum_eq_fin_sum (pts : List ℝ) (g : ℝ → ℝ) :
    intervalSum pts g =
      ∑ r : Fin (pts.length - 1),
        (pts[r.1 + 1]'(by omega) - pts[r.1]'(by omega)) *
          g ((pts[r.1]'(by omega) + pts[r.1 + 1]'(by omega)) / 2) := by
  induction pts with
  | nil => simp [intervalSum]
  | cons a tl ih =>
    cases tl with
    | nil => simp [intervalSum]
    | cons b rest =>
      rw [intervalSum, ih]
      exact (Fin.sum_univ_succ (n := rest.length) (f := fun r : Fin (rest.length + 1) ↦
        ((a :: b :: rest)[r.1 + 1]'(by have := r.2; simp; omega) -
          (a :: b :: rest)[r.1]'(by have := r.2; simp)) *
          g (((a :: b :: rest)[r.1]'(by have := r.2; simp) +
            (a :: b :: rest)[r.1 + 1]'(by have := r.2; simp; omega)) / 2))).symm

/-- `intervalSum` of a constant function equals `(last - head) * c`. -/
theorem intervalSum_const (a : ℝ) (rest : List ℝ) (c : ℝ) :
    intervalSum (a :: rest) (fun _ ↦ c) =
      ((a :: rest).getLast (List.cons_ne_nil _ _) - a) * c := by
  induction rest generalizing a with
  | nil => simp [intervalSum]
  | cons b tl ih =>
    rw [intervalSum, ih b]
    simp only [List.getLast_cons (List.cons_ne_nil b tl)]
    ring

/-- If a function `g` is constant on each open interval `(pts[r], pts[r+1])` of a strictly
increasing list `pts`, then `g` is interval integrable on `[head, last]` and its Lebesgue
`intervalIntegral` equals `intervalSum pts g`. -/
theorem intervalSum_eq_intervalIntegral (pts : List ℝ) (hpts : pts ≠ [])
    (hpw : pts.Pairwise (· < ·)) (g : ℝ → ℝ)
    (hconst : ∀ r : Fin (pts.length - 1),
      ∀ t ∈ Set.Ioo (pts[r.1]'(by omega)) (pts[r.1 + 1]'(by omega)),
        g t = g ((pts[r.1]'(by omega) + pts[r.1 + 1]'(by omega)) / 2)) :
    IntervalIntegrable g volume (pts.head hpts) (pts.getLast hpts) ∧
      intervalSum pts g = ∫ t in (pts.head hpts)..(pts.getLast hpts), g t := by
  induction pts with
  | nil => exact (hpts rfl).elim
  | cons a tl ih =>
    cases tl with
    | nil =>
      rw [List.head_cons, List.getLast_singleton, intervalSum, intervalIntegral.integral_same]
      exact ⟨IntervalIntegrable.refl, rfl⟩
    | cons b rest =>
      have hab : a < b := (List.pairwise_cons.mp hpw).1 b (by simp)
      have hpw_tl : (b :: rest).Pairwise (· < ·) := (List.pairwise_cons.mp hpw).2
      have hconst_tl : ∀ r : Fin ((b :: rest).length - 1),
          ∀ t ∈ Set.Ioo ((b :: rest)[r.1]'(by omega)) ((b :: rest)[r.1 + 1]'(by omega)),
            g t = g (((b :: rest)[r.1]'(by omega) + (b :: rest)[r.1 + 1]'(by omega)) / 2) := by
        intro r t ht
        have hr : r.1 + 1 < (a :: b :: rest).length - 1 := by
          have := r.2; simp at this ⊢
        exact hconst ⟨r.1 + 1, hr⟩ t ht
      obtain ⟨hint_tl, heq_tl⟩ := ih (List.cons_ne_nil b rest) hpw_tl hconst_tl
      have hconst0 : ∀ t ∈ Set.Ioo a b, g t = g ((a + b) / 2) := by
        intro t ht
        exact hconst ⟨0, by simp⟩ t ht
      have hae : ∀ᵐ t ∂volume, t ∈ Set.uIoc a b → g t = g ((a + b) / 2) := by
        have hnot_b : ∀ᵐ t ∂volume, t ≠ b := by
          rw [MeasureTheory.ae_iff]
          simp
        filter_upwards [hnot_b] with t htb ht_mem
        rw [Set.uIoc_of_le hab.le] at ht_mem
        exact hconst0 t ⟨ht_mem.1, lt_of_le_of_ne ht_mem.2 htb⟩
      have hint_ab : IntervalIntegrable g volume a b := by
        have hc : IntervalIntegrable (fun _ ↦ g ((a + b) / 2)) volume a b :=
          intervalIntegrable_const
        refine hc.congr_ae ?_
        rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
        filter_upwards [hae] with t ht hmem
        exact (ht hmem).symm
      have heq_ab : (b - a) * g ((a + b) / 2) = ∫ t in a..b, g t := by
        rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const, smul_eq_mul]
      simp only [List.head_cons, List.getLast_cons (List.cons_ne_nil b rest)] at hint_tl heq_tl ⊢
      refine ⟨hint_ab.trans hint_tl, ?_⟩
      rw [intervalSum, heq_ab, heq_tl,
        intervalIntegral.integral_add_adjacent_intervals hint_ab hint_tl]

end StepIntegrals

/-! ### Fill-level step function and weighted edge price (`main.tex:650-654`) -/

section FillLevel

variable {V : Type*} [DecidableEq V]

/-- Vertex fill-level function `f_i(t) = ∑_{e : i ∈ e, w_e ≥ t} y_e` (`main.tex:650-651`). -/
noncomputable def fillLevel (arrivals : List (Finset V × ℝ)) (y : List ℝ) (i : V) (t : ℝ) : ℝ :=
  ∑ j : Fin arrivals.length,
    if i ∈ (arrivals[j.1]).1 ∧ t ≤ (arrivals[j.1]).2 then y.getD j.1 0 else 0

/-- Expansion of `fillLevel` as a finite sum over arriving edges. -/
theorem fillLevel_eq_sum (arrivals : List (Finset V × ℝ)) (y : List ℝ) (i : V) (t : ℝ) :
    fillLevel arrivals y i t =
      ∑ j : Fin arrivals.length,
        if i ∈ (arrivals[j.1]).1 ∧ t ≤ (arrivals[j.1]).2 then y.getD j.1 0 else 0 := by rfl

/-- `fillLevel` is constant on any open interval `(a, b)` containing no arriving edge weight. -/
theorem fillLevel_const_on_Ioo (arrivals : List (Finset V × ℝ)) (y : List ℝ) (i : V)
    {a b : ℝ} (hab : a < b) (hno : ∀ p ∈ arrivals, ¬ (a < p.2 ∧ p.2 < b))
    {t : ℝ} (ht : t ∈ Set.Ioo a b) :
    fillLevel arrivals y i t = fillLevel arrivals y i ((a + b) / 2) := by
  unfold fillLevel
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hnoj := hno arrivals[j.1] (List.getElem_mem j.2)
  have hiff : t ≤ (arrivals[j.1]).2 ↔ (a + b) / 2 ≤ (arrivals[j.1]).2 := by
    constructor <;> intro h
    · by_contra hlt
      push Not at hlt
      exact hnoj ⟨lt_of_lt_of_le ht.1 h, lt_trans hlt (by linarith)⟩
    · by_contra hlt
      push Not at hlt
      exact hnoj ⟨lt_of_lt_of_le (by linarith) h, lt_trans hlt ht.2⟩
  by_cases hi : i ∈ (arrivals[j.1]).1
  · simp [hi, hiff]
  · simp [hi]

/-- Local sorted breakpoints in `[0, w]` determined by the edge weights in `arrivals`. -/
noncomputable def localPts (arrivals : List (Finset V × ℝ)) (w : ℝ) : List ℝ :=
  sortedPts (insert 0 (insert w ((arrivals.map Prod.snd).toFinset.filter (fun x ↦ 0 ≤ x ∧ x ≤ w))))

/-- Weighted water-filling price `∑_{i ∈ e} ∫_0^w (k ln k)^{f_i(t) - 1} dt` (`main.tex:653`). -/
noncomputable def weightedPrice (k : ℕ) (arrivals : List (Finset V × ℝ)) (y : List ℝ)
    (e : Finset V) (w : ℝ) : ℝ :=
  if 0 ≤ w then
    ∑ i ∈ e, intervalSum (localPts arrivals w) (fun t ↦ (wfBase k) ^ (fillLevel arrivals y i t - 1))
  else 0

/-- For `0 ≤ w`, `weightedPrice` equals the exact Lebesgue `intervalIntegral` from `0` to `w`
(`main.tex:653`). -/
theorem weightedPrice_eq_intervalIntegral (k : ℕ) (arrivals : List (Finset V × ℝ)) (y : List ℝ)
    (e : Finset V) {w : ℝ} (hw : 0 ≤ w) :
    weightedPrice k arrivals y e w =
      ∑ i ∈ e, ∫ t in (0 : ℝ)..w, (wfBase k) ^ (fillLevel arrivals y i t - 1) := by
  simp only [weightedPrice, hw, ↓reduceIte]
  let S : Finset ℝ :=
    insert 0 (insert w ((arrivals.map Prod.snd).toFinset.filter (fun x ↦ 0 ≤ x ∧ x ≤ w)))
  have hS0 : (0 : ℝ) ∈ S := Finset.mem_insert_self _ _
  have hSw : w ∈ S := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hSmin : ∀ x ∈ S, 0 ≤ x := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx1
    · exact le_rfl
    · rcases Finset.mem_insert.mp hx1 with rfl | hx2
      · exact hw
      · exact (Finset.mem_filter.mp hx2).2.1
  have hSmax : ∀ x ∈ S, x ≤ w := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx1
    · exact hw
    · rcases Finset.mem_insert.mp hx1 with rfl | hx2
      · exact le_rfl
      · exact (Finset.mem_filter.mp hx2).2.2
  have hne : sortedPts S ≠ [] := sortedPts_ne_nil ⟨0, hS0⟩
  have hhead : (sortedPts S).head hne = 0 := sortedPts_head_eq hS0 hSmin hne
  have hlast : (sortedPts S).getLast hne = w := sortedPts_getLast_eq hSw hSmax hne
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hconst : ∀ r : Fin ((sortedPts S).length - 1),
      ∀ t ∈ Set.Ioo ((sortedPts S)[r.1]'(by omega)) ((sortedPts S)[r.1 + 1]'(by omega)),
        (wfBase k) ^ (fillLevel arrivals y i t - 1) =
          (wfBase k) ^ (fillLevel arrivals y i
            (((sortedPts S)[r.1]'(by omega) + (sortedPts S)[r.1 + 1]'(by omega)) / 2) - 1) := by
    intro r t ht
    have hpw := sortedPts_pairwise_lt S
    have hab : (sortedPts S)[r.1]'(by omega) < (sortedPts S)[r.1 + 1]'(by omega) :=
      (List.pairwise_iff_getElem.mp hpw) r.1 (r.1 + 1) (by omega) (by omega) (by omega)
    have hno : ∀ p ∈ arrivals,
        ¬ ((sortedPts S)[r.1]'(by omega) < p.2 ∧ p.2 < (sortedPts S)[r.1 + 1]'(by omega)) := by
      intro p hp ⟨h1, h2⟩
      have hge0 : 0 ≤ (sortedPts S)[r.1]'(by omega) :=
        hSmin _ (mem_sortedPts.mp (List.getElem_mem _))
      have hlew : (sortedPts S)[r.1 + 1]'(by omega) ≤ w :=
        hSmax _ (mem_sortedPts.mp (List.getElem_mem _))
      have hpS : p.2 ∈ S := by
        refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨?_, ?_⟩))
        · exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hp, rfl⟩)
        · exact ⟨by linarith, by linarith⟩
      exact sortedPts_no_between (by omega) hpS ⟨h1, h2⟩
    rw [fillLevel_const_on_Ioo arrivals y i hab hno ht]
  have hres := intervalSum_eq_intervalIntegral (sortedPts S) hne (sortedPts_pairwise_lt S)
    (fun t ↦ (wfBase k) ^ (fillLevel arrivals y i t - 1)) hconst
  rw [hhead, hlast] at hres
  exact hres.2

/-- Partition-refinement evaluation of `weightedPrice`: for any sorted breakpoint list `pts`
starting at `0`, reaching `w = pts[q]`, and containing every weight of `arrivals` in `[0, w]`,
`weightedPrice` equals the finite sum over the first `q` atomic intervals of `pts`. -/
theorem weightedPrice_eq_global_sum (k : ℕ) (arrivals : List (Finset V × ℝ)) (y : List ℝ)
    (e : Finset V) {pts : List ℝ} (hpw : pts.Pairwise (· < ·)) {q : ℕ} (hq : q < pts.length)
    (h0 : pts[0]'(by omega) = 0) {w : ℝ} (hw_eq : pts[q] = w)
    (hno_pts : ∀ r : Fin (pts.length - 1), ∀ p ∈ arrivals,
      ¬ (pts[r.1]'(by omega) < p.2 ∧ p.2 < pts[r.1 + 1]'(by omega))) :
    weightedPrice k arrivals y e w =
      ∑ i ∈ e, ∑ r : Fin (pts.length - 1),
        if r.1 < q then
          (pts[r.1 + 1]'(by omega) - pts[r.1]'(by omega)) *
            (wfBase k) ^ (fillLevel arrivals y i
              ((pts[r.1]'(by omega) + pts[r.1 + 1]'(by omega)) / 2) - 1)
        else 0 := by
  have hw0 : 0 ≤ w := by
    rw [← hw_eq, ← h0]
    rcases Nat.eq_zero_or_pos q with rfl | hqpos
    · exact le_rfl
    · exact ((List.pairwise_iff_getElem.mp hpw) 0 q (by omega) hq hqpos).le
  rw [weightedPrice_eq_intervalIntegral k arrivals y e hw0]
  let pfx := pts.take (q + 1)
  have hpfx_len : pfx.length = q + 1 := by simp [pfx]; omega
  have hpfx_ne : pfx ≠ [] := by intro h; rw [h] at hpfx_len; simp at hpfx_len
  have hpfx_pw : pfx.Pairwise (· < ·) := hpw.take
  have hpfx_head : pfx.head hpfx_ne = 0 := by
    rw [List.head_eq_getElem_zero]
    simp [pfx, h0]
  have hpfx_last : pfx.getLast hpfx_ne = w := by
    rw [List.getLast_eq_getElem]
    simp [pfx, hpfx_len, hw_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hconst : ∀ r : Fin (pfx.length - 1),
      ∀ t ∈ Set.Ioo (pfx[r.1]'(by omega)) (pfx[r.1 + 1]'(by omega)),
        (wfBase k) ^ (fillLevel arrivals y i t - 1) =
          (wfBase k) ^ (fillLevel arrivals y i
            ((pfx[r.1]'(by omega) + pfx[r.1 + 1]'(by omega)) / 2) - 1) := by
    intro r t ht
    have hrq : r.1 < q := by omega
    have hab : pts[r.1]'(by omega) < pts[r.1 + 1]'(by omega) :=
      (List.pairwise_iff_getElem.mp hpw) r.1 (r.1 + 1) (by omega) (by omega) (by omega)
    have ht' : t ∈ Set.Ioo (pts[r.1]'(by omega)) (pts[r.1 + 1]'(by omega)) := by
      simpa [pfx, List.getElem_take] using ht
    have hno' := hno_pts ⟨r.1, by omega⟩
    have hfl := fillLevel_const_on_Ioo arrivals y i hab hno' ht'
    simpa [pfx, List.getElem_take] using congrArg (fun z ↦ (wfBase k) ^ (z - 1)) hfl
  have hres := intervalSum_eq_intervalIntegral pfx hpfx_ne hpfx_pw
    (fun t ↦ (wfBase k) ^ (fillLevel arrivals y i t - 1)) hconst
  rw [hpfx_head, hpfx_last] at hres
  rw [← hres.2, intervalSum_eq_fin_sum]
  rw [← Finset.sum_filter]
  let f : Fin (pfx.length - 1) → Fin (pts.length - 1) := fun r ↦ ⟨r.1, by omega⟩
  refine Finset.sum_bij (fun r _ ↦ f r) ?_ ?_ ?_ ?_
  · intro r _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, f]
    omega
  · intro r₁ _ r₂ _ h
    exact Fin.ext (by simpa [f] using congrArg Fin.val h)
  · intro r hr
    have hrq : r.1 < q := (Finset.mem_filter.mp hr).2
    exact ⟨⟨r.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
  · intro r _
    simp [pfx, f, List.getElem_take]

end FillLevel

/-! ### Level-by-level private minimum-weight cover lemma -/

section PrivateMinCover

variable {V : Type*}

/-- Predicate characterizing a coordinated disposal cover `D` of saturated vertices `S`:
every `j ∈ D` has positive multiplicity and weight `< w_e`, `D` covers `S`, and every `j ∈ D`
possesses a private saturated vertex `v ∈ S ∩ e_j` not covered by any other edge in `D` whose
minimum incident positive edge weight equals `w_j`. -/
def IsPrivateMinCover (arrivals : List (Finset V × ℝ)) (n : List ℕ) (w_e : ℝ) (S : Finset V)
    (D : Finset (Fin arrivals.length)) : Prop :=
  (∀ j ∈ D, 0 < n.getD j.1 0 ∧ (arrivals[j.1]).2 < w_e) ∧
  (∀ i ∈ S, ∃ j ∈ D, i ∈ (arrivals[j.1]).1) ∧
  (∀ j ∈ D, ∃ v ∈ S,
    v ∈ (arrivals[j.1]).1 ∧
    (∀ j' ∈ D, j' ≠ j → v ∉ (arrivals[j'.1]).1) ∧
    (∀ j' : Fin arrivals.length,
      v ∈ (arrivals[j'.1]).1 → 0 < n.getD j'.1 0 → (arrivals[j.1]).2 ≤ (arrivals[j'.1]).2))

/-- Characterization of `IsPrivateMinCover`. -/
theorem isPrivateMinCover_iff {arrivals : List (Finset V × ℝ)} {n : List ℕ} {w_e : ℝ}
    {S : Finset V} {D : Finset (Fin arrivals.length)} :
    IsPrivateMinCover arrivals n w_e S D ↔
      (∀ j ∈ D, 0 < n.getD j.1 0 ∧ (arrivals[j.1]).2 < w_e) ∧
      (∀ i ∈ S, ∃ j ∈ D, i ∈ (arrivals[j.1]).1) ∧
      (∀ j ∈ D, ∃ v ∈ S,
        v ∈ (arrivals[j.1]).1 ∧
        (∀ j' ∈ D, j' ≠ j → v ∉ (arrivals[j'.1]).1) ∧
        (∀ j' : Fin arrivals.length,
          v ∈ (arrivals[j'.1]).1 → 0 < n.getD j'.1 0 →
            (arrivals[j.1]).2 ≤ (arrivals[j'.1]).2)) := by
  rfl

/-- **Private Minimum-Weight Cover Lemma**: if every vertex `i ∈ S` is incident to at least one
positive-multiplicity edge of weight `< w_e`, then there exists a disposal cover `D` satisfying
`IsPrivateMinCover arrivals n w_e S D`. -/
theorem exists_private_min_cover (arrivals : List (Finset V × ℝ)) (n : List ℕ) (w_e : ℝ)
    (S : Finset V)
    (hex : ∀ i ∈ S, ∃ j : Fin arrivals.length,
      i ∈ (arrivals[j.1]).1 ∧ 0 < n.getD j.1 0 ∧ (arrivals[j.1]).2 < w_e) :
    ∃ D : Finset (Fin arrivals.length), IsPrivateMinCover arrivals n w_e S D := by
  classical
  -- Prove by strong induction on `|S|`.
  suffices ∀ m (U : Finset V), U.card = m →
      (∀ i ∈ U, ∃ j : Fin arrivals.length,
        i ∈ (arrivals[j.1]).1 ∧ 0 < n.getD j.1 0 ∧ (arrivals[j.1]).2 < w_e) →
      ∃ D : Finset (Fin arrivals.length), IsPrivateMinCover arrivals n w_e U D from
    this S.card S rfl hex
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro U hUcard hUex
    by_cases hUne : U.Nonempty
    · -- For each `i`, define its incident positive edges and minimum incident weight `minW i`.
      let incPos : V → Finset (Fin arrivals.length) := fun i ↦
        Finset.univ.filter fun j ↦ i ∈ (arrivals[j.1]).1 ∧ 0 < n.getD j.1 0
      have hinc_ne : ∀ i ∈ U, (incPos i).Nonempty := by
        intro i hi
        obtain ⟨j, hij, hnj, _⟩ := hUex i hi
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij, hnj⟩⟩
      let minW : V → ℝ := fun i ↦
        if h : (incPos i).Nonempty then
          (incPos i).inf' h (fun j ↦ (arrivals[j.1]).2)
        else 0
      have hminW_lt : ∀ i ∈ U, minW i < w_e := by
        intro i hi
        obtain ⟨j, hij, hnj, hwj⟩ := hUex i hi
        have hne_i := hinc_ne i hi
        simp only [minW, hne_i, ↓reduceDIte]
        have hjmem : j ∈ incPos i := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij, hnj⟩
        exact lt_of_le_of_lt (Finset.inf'_le (fun j' ↦ (arrivals[j'.1]).2) hjmem) hwj
      have hminW_le : ∀ i ∈ U, ∀ j : Fin arrivals.length,
          i ∈ (arrivals[j.1]).1 → 0 < n.getD j.1 0 → minW i ≤ (arrivals[j.1]).2 := by
        intro i hi j hij hnj
        have hne_i := hinc_ne i hi
        simp only [minW, hne_i, ↓reduceDIte]
        exact Finset.inf'_le (f := fun j' : Fin arrivals.length ↦ (arrivals[j'.1]).2)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij, hnj⟩)
      have hminW_attained : ∀ i ∈ U, ∃ j : Fin arrivals.length,
          i ∈ (arrivals[j.1]).1 ∧ 0 < n.getD j.1 0 ∧ (arrivals[j.1]).2 = minW i := by
        intro i hi
        have hne_i := hinc_ne i hi
        obtain ⟨j, hj, hmin⟩ := (incPos i).exists_min_image (fun j ↦ (arrivals[j.1]).2) hne_i
        have hmem := (Finset.mem_filter.mp hj).2
        refine ⟨j, hmem.1, hmem.2, ?_⟩
        simp only [minW, hne_i, ↓reduceDIte]
        exact le_antisymm (Finset.le_inf' hne_i _ hmin) (Finset.inf'_le _ hj)
      -- Pick maximum level `W = max_{i ∈ U} minW i`.
      let W : ℝ := U.sup' hUne minW
      obtain ⟨i₀, hi₀U, hi₀W⟩ : ∃ i ∈ U, minW i = W := by
        obtain ⟨i, hi, hmax⟩ := U.exists_max_image minW hUne
        exact ⟨i, hi, le_antisymm (Finset.le_sup' minW hi) (Finset.sup'_le hUne _ hmax)⟩
      have hW_lt : W < w_e := hi₀W ▸ hminW_lt i₀ hi₀U
      let UW : Finset V := U.filter (fun i ↦ minW i = W)
      let candW : Finset (Fin arrivals.length) :=
        Finset.univ.filter fun j ↦ 0 < n.getD j.1 0 ∧ (arrivals[j.1]).2 = W
      let P : ℕ → Prop := fun sz ↦
        ∃ C ⊆ candW, C.card = sz ∧ ∀ i ∈ UW, ∃ j ∈ C, i ∈ (arrivals[j.1]).1
      have hPex : ∃ sz, P sz := by
        refine ⟨candW.card, candW, Finset.Subset.refl _, rfl, fun i hi ↦ ?_⟩
        rcases Finset.mem_filter.mp hi with ⟨hiU, hiW⟩
        obtain ⟨j, hij, hnj, hwj⟩ := hminW_attained i hiU
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnj, hwj.trans hiW⟩, hij⟩
      obtain ⟨DW, hDW_sub, hDW_card, hDW_cov⟩ := Nat.find_spec hPex
      have hDW_min : ∀ C ⊆ candW, (∀ i ∈ UW, ∃ j ∈ C, i ∈ (arrivals[j.1]).1) →
          DW.card ≤ C.card := by
        intro C hC hCcov
        rw [hDW_card]
        exact Nat.find_min' hPex ⟨C, hC, rfl, hCcov⟩
      have hDW_prop : ∀ j ∈ DW, 0 < n.getD j.1 0 ∧ (arrivals[j.1]).2 = W := fun j hj ↦
        (Finset.mem_filter.mp (hDW_sub hj)).2
      -- Minimality of `DW` yields a private vertex in `UW` for every `j ∈ DW`.
      have hDW_priv : ∀ j ∈ DW, ∃ v ∈ UW,
          v ∈ (arrivals[j.1]).1 ∧ ∀ j' ∈ DW, j' ≠ j → v ∉ (arrivals[j'.1]).1 := by
        intro j hj
        by_contra hno
        push Not at hno
        have herase_cov : ∀ i ∈ UW, ∃ j' ∈ DW.erase j, i ∈ (arrivals[j'.1]).1 := by
          intro i hi
          obtain ⟨j', hj', hij'⟩ := hDW_cov i hi
          by_cases hjj' : j' = j
          · subst hjj'
            obtain ⟨j₂, hj₂, hj₂ne, hij₂⟩ := hno i hi hij'
            exact ⟨j₂, Finset.mem_erase.mpr ⟨hj₂ne, hj₂⟩, hij₂⟩
          · exact ⟨j', Finset.mem_erase.mpr ⟨hjj', hj'⟩, hij'⟩
        have hle := hDW_min (DW.erase j) (Finset.Subset.trans (Finset.erase_subset _ _) hDW_sub)
          herase_cov
        have hlt := Finset.card_erase_lt_of_mem hj
        omega
      -- Remaining uncovered vertices `U' = {i ∈ U | minW i < W ∧ ∀ j ∈ DW, i ∉ e_j}`.
      let U' : Finset V := U.filter fun i ↦ minW i < W ∧ ∀ j ∈ DW, i ∉ (arrivals[j.1]).1
      have hU'_sub : U' ⊆ U := Finset.filter_subset _ _
      have hU'_card_lt : U'.card < m := by
        rw [← hUcard]
        refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hU'_sub, fun heq ↦ ?_⟩)
        have hi₀' : i₀ ∈ U' := heq.symm ▸ hi₀U
        have hlt := (Finset.mem_filter.mp hi₀').2.1
        linarith
      have hU'_ex : ∀ i ∈ U', ∃ j : Fin arrivals.length,
          i ∈ (arrivals[j.1]).1 ∧ 0 < n.getD j.1 0 ∧ (arrivals[j.1]).2 < w_e :=
        fun i hi ↦ hUex i (hU'_sub hi)
      obtain ⟨Drest, hDrest⟩ := ih U'.card hU'_card_lt U' rfl hU'_ex
      have hDrest_lt_W : ∀ j ∈ Drest, (arrivals[j.1]).2 < W := by
        intro j hj
        obtain ⟨v, hvU', hvj, _, hmin_v⟩ := hDrest.2.2 j hj
        have hvU : v ∈ U := hU'_sub hvU'
        have hv_lt : minW v < W := (Finset.mem_filter.mp hvU').2.1
        obtain ⟨j₁, hvj₁, hnj₁, hwj₁⟩ := hminW_attained v hvU
        have hle := hmin_v j₁ hvj₁ hnj₁
        linarith
      refine ⟨DW ∪ Drest, ?_, ?_, ?_⟩
      · intro j hj
        rcases Finset.mem_union.mp hj with hjW | hjR
        · exact ⟨(hDW_prop j hjW).1, (hDW_prop j hjW).2 ▸ hW_lt⟩
        · exact hDrest.1 j hjR
      · intro i hi
        by_cases hiW : minW i = W
        · obtain ⟨j, hj, hij⟩ := hDW_cov i (Finset.mem_filter.mpr ⟨hi, hiW⟩)
          exact ⟨j, Finset.mem_union_left _ hj, hij⟩
        · have hilt : minW i < W := lt_of_le_of_ne (Finset.le_sup' minW hi) hiW
          by_cases hcovW : ∃ j ∈ DW, i ∈ (arrivals[j.1]).1
          · obtain ⟨j, hj, hij⟩ := hcovW
            exact ⟨j, Finset.mem_union_left _ hj, hij⟩
          · push Not at hcovW
            have hi' : i ∈ U' := Finset.mem_filter.mpr ⟨hi, hilt, hcovW⟩
            obtain ⟨j, hj, hij⟩ := hDrest.2.1 i hi'
            exact ⟨j, Finset.mem_union_right _ hj, hij⟩
      · intro j hj
        rcases Finset.mem_union.mp hj with hjW | hjR
        · obtain ⟨v, hvUW, hvj, hprivW⟩ := hDW_priv j hjW
          rcases Finset.mem_filter.mp hvUW with ⟨hvU, hvW⟩
          refine ⟨v, hvU, hvj, ?_, ?_⟩
          · intro j' hj' hjne hmem
            rcases Finset.mem_union.mp hj' with hj'W | hj'R
            · exact hprivW j' hj'W hjne hmem
            · have hnj' : 0 < n.getD j'.1 0 := (hDrest.1 j' hj'R).1
              have hle : minW v ≤ (arrivals[j'.1]).2 := hminW_le v hvU j' hmem hnj'
              have hlt : (arrivals[j'.1]).2 < W := hDrest_lt_W j' hj'R
              linarith
          · intro j' hvj' hnj'
            rw [(hDW_prop j hjW).2, ← hvW]
            exact hminW_le v hvU j' hvj' hnj'
        · obtain ⟨v, hvU', hvj, hprivR, hmin_v⟩ := hDrest.2.2 j hjR
          refine ⟨v, hU'_sub hvU', hvj, ?_, hmin_v⟩
          intro j' hj' hjne hmem
          rcases Finset.mem_union.mp hj' with hj'W | hj'R
          · exact (Finset.mem_filter.mp hvU').2.2 j' hj'W hmem
          · exact hprivR j' hj'R hjne hmem
    · have hUempty : U = ∅ := Finset.not_nonempty_iff_eq_empty.mp hUne
      subst hUempty
      refine ⟨∅, ?_, ?_, ?_⟩ <;> simp

end PrivateMinCover

/-! ### Grid-discretized Algorithm 2 (`alg:weighted_wf`, `main.tex:648-664`) -/

section DiscreteAlgorithm2

variable {V : Type*} [DecidableEq V]

/-- Grid denominator `N = k ^ 2` used to discretize Algorithm 2 (`alg:weighted_wf`). -/
def gridN (k : ℕ) : ℕ :=
  k ^ 2

/-- Value of `gridN k` as `k ^ 2`. -/
theorem gridN_eq (k : ℕ) : gridN k = k ^ 2 := by rfl

/-- Encode integer multiplicities `n : List ℕ` into real edge weights `n_j / k^2`. -/
noncomputable def encodeGrid (k : ℕ) (n : List ℕ) : List ℝ :=
  n.map fun (m : ℕ) ↦ (m : ℝ) / (gridN k : ℝ)

/-- Encoding the empty list produces the empty list. -/
theorem encodeGrid_nil (k : ℕ) : encodeGrid k [] = [] := by rfl

/-- Appending `0` to an encoded grid list coincides with encoding `n ++ [0]`. -/
theorem encodeGrid_append_zero (k : ℕ) (n : List ℕ) :
    encodeGrid k n ++ [0] = encodeGrid k (n ++ [0]) := by
  simp [encodeGrid]

/-- Decode real edge weights back to integer multiplicities `⌊r * k^2 + 1 / 2⌋`. -/
noncomputable def decodeGrid (k : ℕ) (y : List ℝ) : List ℕ :=
  y.map fun r ↦ Nat.floor (r * (gridN k : ℝ) + 1 / 2)

/-- Length of `encodeGrid k n` equals `n.length`. -/
@[simp]
theorem length_encodeGrid (k : ℕ) (n : List ℕ) : (encodeGrid k n).length = n.length := by
  simp [encodeGrid]

/-- `getD` on `encodeGrid k n`. -/
theorem getD_encodeGrid (k : ℕ) (n : List ℕ) (idx : ℕ) :
    (encodeGrid k n).getD idx 0 = ((n.getD idx 0 : ℕ) : ℝ) / (gridN k : ℝ) := by
  rw [encodeGrid, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases h : n[idx]? <;> simp

/-- `decodeGrid k` is a left inverse to `encodeGrid k` whenever `0 < k`. -/
theorem decodeGrid_encodeGrid {k : ℕ} (hk : 0 < k) (n : List ℕ) :
    decodeGrid k (encodeGrid k n) = n := by
  have hNpos : (0 : ℝ) < (gridN k : ℝ) := by
    unfold gridN; positivity
  unfold decodeGrid encodeGrid
  rw [List.map_map]
  have hfn :
      ((fun r : ℝ ↦ Nat.floor (r * (gridN k : ℝ) + 1 / 2)) ∘
        fun m : ℕ ↦ (m : ℝ) / (gridN k : ℝ)) = id := by
    funext m
    dsimp only [Function.comp_def, id_eq]
    rw [div_mul_cancel₀ _ hNpos.ne', Nat.floor_eq_iff (by positivity)]
    constructor <;> linarith
  rw [hfn, List.map_id]

/-- Total integer multiplicity load at vertex `i`. -/
def natVertexLoad (arrivals : List (Finset V × ℝ)) (n : List ℕ) (i : V) : ℕ :=
  ∑ j : Fin arrivals.length, if i ∈ (arrivals[j.1]).1 then n.getD j.1 0 else 0

/-- Expansion of `natVertexLoad` as a finite sum. -/
theorem natVertexLoad_eq_sum (arrivals : List (Finset V × ℝ)) (n : List ℕ) (i : V) :
    natVertexLoad arrivals n i =
      ∑ j : Fin arrivals.length, if i ∈ (arrivals[j.1]).1 then n.getD j.1 0 else 0 := by rfl

/-- Saturated vertices of `e` whose integer load equals `gridN k`. -/
def saturatedVerts (k : ℕ) (arrivals : List (Finset V × ℝ)) (n : List ℕ) (e : Finset V) :
    Finset V :=
  e.filter fun i ↦ natVertexLoad arrivals n i = gridN k

/-- Membership characterization for `saturatedVerts`. -/
theorem mem_saturatedVerts_iff {k : ℕ} {arrivals : List (Finset V × ℝ)} {n : List ℕ}
    {e : Finset V} {i : V} :
    i ∈ saturatedVerts k arrivals n e ↔ i ∈ e ∧ natVertexLoad arrivals n i = gridN k := by
  simp [saturatedVerts]

/-- When `3 ≤ k`, `0 < w`, `n` is feasible (`natVertexLoad ≤ gridN k`), and `weightedPrice < w`,
every saturated vertex in `e` has an incident positive edge of weight strictly less than `w`. -/
theorem exists_lt_weight_of_saturated {k : ℕ} (hk : 3 ≤ k) (arrivals : List (Finset V × ℝ))
    (n : List ℕ) {e : Finset V} {w : ℝ} (hw : 0 < w)
    (hprice_lt : weightedPrice k arrivals (encodeGrid k n) e w < w)
    {i : V} (hi : i ∈ saturatedVerts k arrivals n e) :
    ∃ j : Fin arrivals.length,
      i ∈ (arrivals[j.1]).1 ∧ 0 < n.getD j.1 0 ∧ (arrivals[j.1]).2 < w := by
  by_contra hno
  push Not at hno
  rcases Finset.mem_filter.mp hi with ⟨hie, hsat⟩
  have hNpos : (0 : ℝ) < (gridN k : ℝ) := by unfold gridN; positivity
  have hfill_one : ∀ t ∈ Set.Ioo (0 : ℝ) w, fillLevel arrivals (encodeGrid k n) i t = 1 := by
    intro t ht
    unfold fillLevel
    have hterm : ∀ j : Fin arrivals.length,
        (if i ∈ (arrivals[j.1]).1 ∧ t ≤ (arrivals[j.1]).2 then (encodeGrid k n).getD j.1 0 else 0) =
          (if i ∈ (arrivals[j.1]).1 then ((n.getD j.1 0 : ℕ) : ℝ) else 0) / (gridN k : ℝ) := by
      intro j
      rw [getD_encodeGrid]
      by_cases hij : i ∈ (arrivals[j.1]).1
      · by_cases hnj : n.getD j.1 0 = 0
        · rw [hnj]
          simp [hij]
        · have hpos : 0 < n.getD j.1 0 := Nat.pos_of_ne_zero hnj
          have hwge : w ≤ (arrivals[j.1]).2 := hno j hij hpos
          have htle : t ≤ (arrivals[j.1]).2 := le_trans ht.2.le hwge
          simp [hij, htle]
      · simp [hij]
    rw [Finset.sum_congr rfl fun j _ ↦ hterm j, ← Finset.sum_div]
    have hsum_nat :
        (∑ j : Fin arrivals.length,
            if i ∈ (arrivals[j.1]).1 then ((n.getD j.1 0 : ℕ) : ℝ) else 0) =
          (natVertexLoad arrivals n i : ℝ) := by
      unfold natVertexLoad
      push_cast
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs <;> simp
    rw [hsum_nat, hsat, div_self hNpos.ne']
  have hint_i : (∫ t in (0 : ℝ)..w, (wfBase k) ^ (fillLevel arrivals (encodeGrid k n) i t - 1)) =
      w := by
    have hae : ∀ᵐ t ∂volume, t ∈ Set.uIoc (0 : ℝ) w →
        (wfBase k) ^ (fillLevel arrivals (encodeGrid k n) i t - 1) = 1 := by
      have hnot_w : ∀ᵐ t ∂volume, t ≠ w := by
        rw [MeasureTheory.ae_iff]; simp
      filter_upwards [hnot_w] with t htw hmem
      rw [Set.uIoc_of_le hw.le] at hmem
      rw [hfill_one t ⟨hmem.1, lt_of_le_of_ne hmem.2 htw⟩, sub_self, Real.rpow_zero]
    rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const, smul_eq_mul,
      sub_zero, mul_one]
  have hint_nn : ∀ v ∈ e,
      0 ≤ ∫ t in (0 : ℝ)..w, (wfBase k) ^ (fillLevel arrivals (encodeGrid k n) v t - 1) := by
    intro v _
    exact intervalIntegral.integral_nonneg hw.le fun t _ ↦
      (Real.rpow_pos_of_pos (wfBase_pos hk) _).le
  have hprice_ge : w ≤ weightedPrice k arrivals (encodeGrid k n) e w := by
    rw [weightedPrice_eq_intervalIntegral k arrivals (encodeGrid k n) e hw.le]
    calc w = ∫ t in (0 : ℝ)..w, (wfBase k) ^ (fillLevel arrivals (encodeGrid k n) i t - 1) :=
          hint_i.symm
      _ ≤ ∑ v ∈ e, ∫ t in (0 : ℝ)..w, (wfBase k) ^ (fillLevel arrivals (encodeGrid k n) v t - 1) :=
          Finset.single_le_sum hint_nn hie
  linarith

/-- Apply one coordinated disposal cover `D` and increment the last edge multiplicity by `1`. -/
def applyGridStep (arrivals : List (Finset V × ℝ)) (D : Finset (Fin arrivals.length))
    (n : List ℕ) : List ℕ :=
  List.ofFn fun j : Fin arrivals.length ↦
    if j.1 = arrivals.length - 1 then n.getD j.1 0 + 1
    else if j ∈ D then n.getD j.1 0 - 1
    else n.getD j.1 0

/-- Choice of disposal cover `D` for one discrete step of Algorithm 2 (empty if no cover exists). -/
noncomputable def chooseGridCover (k : ℕ) (arrivals : List (Finset V × ℝ)) (n : List ℕ)
    (e : Finset V) (w : ℝ) : Finset (Fin arrivals.length) := by
  classical
  exact if h : ∃ D, IsPrivateMinCover arrivals n w (saturatedVerts k arrivals n e) D then
    Classical.choose h
  else ∅

/-- If `weightedPrice < w`, `3 ≤ k`, and `0 < w`, then `chooseGridCover` satisfies
`IsPrivateMinCover`. -/
theorem chooseGridCover_spec {k : ℕ} (hk : 3 ≤ k) (arrivals : List (Finset V × ℝ)) (n : List ℕ)
    {e : Finset V} {w : ℝ} (hw : 0 < w)
    (hprice_lt : weightedPrice k arrivals (encodeGrid k n) e w < w) :
    IsPrivateMinCover arrivals n w (saturatedVerts k arrivals n e)
      (chooseGridCover k arrivals n e w) := by
  classical
  have hex : ∃ D, IsPrivateMinCover arrivals n w (saturatedVerts k arrivals n e) D :=
    exists_private_min_cover arrivals n w (saturatedVerts k arrivals n e)
      fun i hi ↦ exists_lt_weight_of_saturated hk arrivals n hw hprice_lt hi
  simp only [chooseGridCover, hex, ↓reduceDIte]
  exact Classical.choose_spec hex

/-- One discrete increment-and-dispose step of Algorithm 2. -/
noncomputable def wfGridStep (k : ℕ) (arrivals : List (Finset V × ℝ)) (n : List ℕ)
    (e : Finset V) (w : ℝ) : List ℕ :=
  applyGridStep arrivals (chooseGridCover k arrivals n e w) n

/-- Entrywise evaluation of `wfGridStep` at index `j`. -/
theorem getD_wfGridStep (k : ℕ) (arrivals : List (Finset V × ℝ)) (n : List ℕ)
    (e : Finset V) (w : ℝ) (j : Fin arrivals.length) :
    (wfGridStep k arrivals n e w).getD j.1 0 =
      if j.1 = arrivals.length - 1 then n.getD j.1 0 + 1
      else if j ∈ chooseGridCover k arrivals n e w then n.getD j.1 0 - 1
      else n.getD j.1 0 := by
  simp [wfGridStep, applyGridStep, List.getD_eq_getElem?_getD, j.2]

/-- Bounded `while`-loop of Algorithm 2 running up to `fuel` discrete steps while
`weightedPrice < w`. -/
noncomputable def wfGridLoop (k : ℕ) (arrivals : List (Finset V × ℝ)) (e : Finset V) (w : ℝ) :
    ℕ → List ℕ → List ℕ
  | 0, n => n
  | fuel + 1, n =>
    if weightedPrice k arrivals (encodeGrid k n) e w < w then
      wfGridLoop k arrivals e w fuel (wfGridStep k arrivals n e w)
    else n

/-- Zero-fuel evaluation of `wfGridLoop`. -/
theorem wfGridLoop_zero (k : ℕ) (arrivals : List (Finset V × ℝ)) (e : Finset V) (w : ℝ)
    (n : List ℕ) : wfGridLoop k arrivals e w 0 n = n := by rfl

/-- Successor-fuel recursion for `wfGridLoop`. -/
theorem wfGridLoop_succ (k : ℕ) (arrivals : List (Finset V × ℝ)) (e : Finset V) (w : ℝ)
    (fuel : ℕ) (n : List ℕ) :
    wfGridLoop k arrivals e w (fuel + 1) n =
      if weightedPrice k arrivals (encodeGrid k n) e w < w then
        wfGridLoop k arrivals e w fuel (wfGridStep k arrivals n e w)
      else n := by rfl

end DiscreteAlgorithm2

/-- Grid-discretized **Algorithm 2** (**Hypergraph Weighted Water-Filling**, `alg:weighted_wf`,
`main.tex:648-664`) with repaired `< w_e` stopping threshold and coordinated minimal disposal
covers. For `k < 3`, non-positive edge weights, or empty edges, assigns weight `0` to the arriving
edge. -/
noncomputable def weightedWaterFillingAlg (V : Type*) [DecidableEq V] (k : ℕ) :
    DetWeightedFreeDisposalAlg V where
  step hist y a :=
    if 3 ≤ k ∧ 0 < a.2 ∧ a.1.Nonempty then
      encodeGrid k (wfGridLoop k (hist ++ [a]) a.1 a.2 (gridN k) (decodeGrid k y ++ [0]))
    else y ++ [0]

/-- One-step evaluation of `weightedWaterFillingAlg`. -/
theorem weightedWaterFillingAlg_step_eq (V : Type*) [DecidableEq V] (k : ℕ)
    (hist : List (Finset V × ℝ)) (y : List ℝ) (a : Finset V × ℝ) :
    (weightedWaterFillingAlg V k).step hist y a =
      if 3 ≤ k ∧ 0 < a.2 ∧ a.1.Nonempty then
        encodeGrid k (wfGridLoop k (hist ++ [a]) a.1 a.2 (gridN k) (decodeGrid k y ++ [0]))
      else y ++ [0] := by rfl

section DiscreteAlgorithm2Invariants

variable {V : Type*} [DecidableEq V]

/-- One step of `wfGridStep` preserves length `hist.length + 1`, keeps every past multiplicity
non-increasing, increases the arriving edge's multiplicity by `1`, and preserves feasibility
`natVertexLoad ≤ gridN k`. -/
theorem wfGridStep_invariants {k : ℕ} (hk : 3 ≤ k) (hist : List (Finset V × ℝ)) (e : Finset V)
    (w : ℝ) (hw : 0 < w) {n : List ℕ} (_hlen : n.length = hist.length + 1)
    (hfeas : ∀ i, natVertexLoad (hist ++ [(e, w)]) n i ≤ gridN k)
    (hprice_lt : weightedPrice k (hist ++ [(e, w)]) (encodeGrid k n) e w < w) :
    let arr := hist ++ [(e, w)]
    let n' := wfGridStep k arr n e w
    n'.length = arr.length ∧
    (∀ j : Fin hist.length, n'.getD j.1 0 ≤ n.getD j.1 0) ∧
    n'.getD hist.length 0 = n.getD hist.length 0 + 1 ∧
    (∀ i, natVertexLoad arr n' i ≤ gridN k) := by
  intro arr n'
  have hcov := chooseGridCover_spec hk arr n hw hprice_lt
  set D := chooseGridCover k arr n e w
  have harr_len : arr.length = hist.length + 1 := by simp [arr]
  have hlast_ne : ∀ j ∈ D, j.1 ≠ arr.length - 1 := by
    intro j hj heq
    have hlt := (hcov.1 j hj).2
    have hj_eq : j.1 = hist.length := by omega
    have hw_last : (arr[j.1]).2 = w := by simp [arr, hj_eq]
    linarith
  have hlen' : n'.length = arr.length := List.length_ofFn
  have hpast : ∀ j : Fin hist.length, n'.getD j.1 0 ≤ n.getD j.1 0 := by
    intro j
    have hj_lt : j.1 < arr.length := by omega
    have hj_ne : j.1 ≠ arr.length - 1 := by omega
    have hget : n'.getD j.1 0 =
        if (⟨j.1, hj_lt⟩ : Fin arr.length) ∈ D then n.getD j.1 0 - 1 else n.getD j.1 0 := by
      simp [n', wfGridStep, applyGridStep, List.getD_eq_getElem?_getD, hj_lt, hj_ne, D]
    rw [hget]
    split_ifs <;> omega
  have hnew : n'.getD hist.length 0 = n.getD hist.length 0 + 1 := by
    have hpos : 0 < arr.length := by omega
    have hj_eq : hist.length = arr.length - 1 := by omega
    simp [n', wfGridStep, applyGridStep, List.getD_eq_getElem?_getD, hj_eq, hpos]
  have hfeas' : ∀ i, natVertexLoad arr n' i ≤ gridN k := by
    intro i
    have hterm : ∀ j : Fin arr.length,
        (if i ∈ (arr[j.1]).1 then n'.getD j.1 0 else 0) =
          if j.1 = arr.length - 1 then
            (if i ∈ e then n.getD j.1 0 + 1 else 0)
          else if j ∈ D then
            (if i ∈ (arr[j.1]).1 then n.getD j.1 0 - 1 else 0)
          else (if i ∈ (arr[j.1]).1 then n.getD j.1 0 else 0) := by
      intro j
      have hget : n'.getD j.1 0 =
          if j.1 = arr.length - 1 then n.getD j.1 0 + 1
          else if j ∈ D then n.getD j.1 0 - 1
          else n.getD j.1 0 := by
        simp [n', wfGridStep, applyGridStep, List.getD_eq_getElem?_getD, j.2, D]
      rw [hget]
      by_cases hlast : j.1 = arr.length - 1
      · have hj_eq : j.1 = hist.length := by omega
        have he_eq : (arr[j.1]).1 = e := by simp [arr, hj_eq]
        rw [he_eq]
        simp [hlast]
      · simp only [hlast, ↓reduceIte]
        by_cases hjD : j ∈ D <;> simp [hjD]
    by_cases hie : i ∈ e
    · by_cases hsat : natVertexLoad arr n i = gridN k
      · obtain ⟨j₀, hj₀D, hij₀⟩ := hcov.2.1 i (Finset.mem_filter.mpr ⟨hie, hsat⟩)
        have hnj₀ : 0 < n.getD j₀.1 0 := (hcov.1 j₀ hj₀D).1
        have hj₀_ne : j₀.1 ≠ arr.length - 1 := hlast_ne j₀ hj₀D
        let jlast : Fin arr.length := ⟨arr.length - 1, by omega⟩
        have hj₀_ne_last : j₀ ≠ jlast := fun h ↦ hj₀_ne (congrArg Fin.val h)
        have hle_sum : natVertexLoad arr n' i + 1 ≤ natVertexLoad arr n i + 1 := by
          unfold natVertexLoad
          rw [← Finset.sum_erase_add _ _ (Finset.mem_univ jlast),
            ← Finset.sum_erase_add _ _ (Finset.mem_univ jlast)]
          have hj₀_mem : j₀ ∈ Finset.univ.erase jlast :=
            Finset.mem_erase.mpr ⟨hj₀_ne_last, Finset.mem_univ _⟩
          rw [← Finset.sum_erase_add _ _ hj₀_mem, ← Finset.sum_erase_add _ _ hj₀_mem]
          have hlast_eq : (if i ∈ (arr[jlast.1]).1 then n'.getD jlast.1 0 else 0) =
              (if i ∈ (arr[jlast.1]).1 then n.getD jlast.1 0 else 0) + 1 := by
            have he_eq : (arr[jlast.1]).1 = e := by simp [jlast, arr]
            rw [hterm jlast]
            simp [jlast, hie, he_eq]
          have hj₀_eq : (if i ∈ (arr[j₀.1]).1 then n'.getD j₀.1 0 else 0) + 1 =
              (if i ∈ (arr[j₀.1]).1 then n.getD j₀.1 0 else 0) := by
            rw [hterm j₀]
            simp only [hj₀_ne, ↓reduceIte, hj₀D, hij₀]
            omega
          have hrest :
              (∑ x ∈ (Finset.univ.erase jlast).erase j₀,
                  if i ∈ (arr[x.1]).1 then n'.getD x.1 0 else 0) ≤
                ∑ x ∈ (Finset.univ.erase jlast).erase j₀,
                  if i ∈ (arr[x.1]).1 then n.getD x.1 0 else 0 := by
            refine Finset.sum_le_sum fun x hx ↦ ?_
            have hx_ne : x.1 ≠ arr.length - 1 := by
              intro heq
              exact (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1 (Fin.ext heq)
            rw [hterm x]
            simp only [hx_ne, ↓reduceIte]
            split_ifs <;> omega
          omega
        omega
      · have hlt : natVertexLoad arr n i < gridN k := lt_of_le_of_ne (hfeas i) hsat
        let jlast : Fin arr.length := ⟨arr.length - 1, by omega⟩
        have hle_sum : natVertexLoad arr n' i ≤ natVertexLoad arr n i + 1 := by
          unfold natVertexLoad
          rw [← Finset.sum_erase_add _ _ (Finset.mem_univ jlast),
            ← Finset.sum_erase_add _ _ (Finset.mem_univ jlast)]
          have hlast_eq : (if i ∈ (arr[jlast.1]).1 then n'.getD jlast.1 0 else 0) =
              (if i ∈ (arr[jlast.1]).1 then n.getD jlast.1 0 else 0) + 1 := by
            have he_eq : (arr[jlast.1]).1 = e := by simp [jlast, arr]
            rw [hterm jlast]
            simp [jlast, hie, he_eq]
          have hrest :
              (∑ x ∈ Finset.univ.erase jlast, if i ∈ (arr[x.1]).1 then n'.getD x.1 0 else 0) ≤
                ∑ x ∈ Finset.univ.erase jlast, if i ∈ (arr[x.1]).1 then n.getD x.1 0 else 0 := by
            refine Finset.sum_le_sum fun x hx ↦ ?_
            have hx_ne : x.1 ≠ arr.length - 1 := fun heq ↦
              (Finset.mem_erase.mp hx).1 (Fin.ext heq)
            rw [hterm x]
            simp only [hx_ne, ↓reduceIte]
            split_ifs <;> omega
          omega
        omega
    · have hle_sum : natVertexLoad arr n' i ≤ natVertexLoad arr n i := by
        unfold natVertexLoad
        refine Finset.sum_le_sum fun x _ ↦ ?_
        rw [hterm x]
        by_cases hlast : x.1 = arr.length - 1
        · simp [hlast, hie]
        · simp only [hlast, ↓reduceIte]
          split_ifs <;> omega
      exact le_trans hle_sum (hfeas i)
  exact ⟨hlen', hpast, hnew, hfeas'⟩

/-- Invariants preserved across `fuel` iterations of `wfGridLoop`: length preservation, free
disposal monotonicity, feasibility, and termination with `w ≤ weightedPrice` whenever
`n[hist.length] + fuel ≥ gridN k` and `e.Nonempty`. -/
theorem wfGridLoop_invariants {k : ℕ} (hk : 3 ≤ k) (hist : List (Finset V × ℝ)) (e : Finset V)
    (he : e.Nonempty) (w : ℝ) (hw : 0 < w) (fuel : ℕ) :
    ∀ n : List ℕ, n.length = hist.length + 1 →
      (∀ i, natVertexLoad (hist ++ [(e, w)]) n i ≤ gridN k) →
      let arr := hist ++ [(e, w)]
      let n' := wfGridLoop k arr e w fuel n
      n'.length = arr.length ∧
      (∀ j : Fin hist.length, n'.getD j.1 0 ≤ n.getD j.1 0) ∧
      (∀ i, natVertexLoad arr n' i ≤ gridN k) ∧
      (gridN k ≤ n.getD hist.length 0 + fuel → w ≤ weightedPrice k arr (encodeGrid k n') e w) := by
  induction fuel with
  | zero =>
    intro n hlen hfeas
    dsimp only [wfGridLoop]
    refine ⟨by simpa using hlen, fun _ ↦ le_rfl, hfeas, fun hsat ↦ ?_⟩
    obtain ⟨i₀, hi₀⟩ := he
    have hload_ge : gridN k ≤ natVertexLoad (hist ++ [(e, w)]) n i₀ := by
      unfold natVertexLoad
      have hterm : n.getD hist.length 0 ≤
          ∑ j : Fin (hist ++ [(e, w)]).length,
            if i₀ ∈ ((hist ++ [(e, w)])[j.1]).1 then n.getD j.1 0 else 0 := by
        let jlast : Fin (hist ++ [(e, w)]).length := ⟨hist.length, by simp⟩
        have h1 : (if i₀ ∈ ((hist ++ [(e, w)])[jlast.1]).1 then n.getD jlast.1 0 else 0) =
            n.getD hist.length 0 := by simp [jlast, hi₀]
        rw [← h1]
        exact Finset.single_le_sum
          (f := fun j : Fin (hist ++ [(e, w)]).length ↦
            if i₀ ∈ ((hist ++ [(e, w)])[j.1]).1 then n.getD j.1 0 else 0)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ jlast)
      omega
    have hsat_i₀ : i₀ ∈ saturatedVerts k (hist ++ [(e, w)]) n e :=
      Finset.mem_filter.mpr ⟨hi₀, le_antisymm (hfeas i₀) hload_ge⟩
    by_contra hlt
    push Not at hlt
    -- If `n[hist.length] ≥ gridN k` and total load is `≤ gridN k`, `fillLevel ≥ 1` on `(0, w)`.
    have hNpos : (0 : ℝ) < (gridN k : ℝ) := by unfold gridN; positivity
    have hfill_ge1 : ∀ t ∈ Set.Ioo (0 : ℝ) w,
        1 ≤ fillLevel (hist ++ [(e, w)]) (encodeGrid k n) i₀ t := by
      intro t ht
      unfold fillLevel
      let jlast : Fin (hist ++ [(e, w)]).length := ⟨hist.length, by simp⟩
      have hsingle :
          (if i₀ ∈ ((hist ++ [(e, w)])[jlast.1]).1 ∧ t ≤ ((hist ++ [(e, w)])[jlast.1]).2 then
              (encodeGrid k n).getD jlast.1 0 else 0) ≤
            ∑ j : Fin (hist ++ [(e, w)]).length,
              if i₀ ∈ ((hist ++ [(e, w)])[j.1]).1 ∧ t ≤ ((hist ++ [(e, w)])[j.1]).2 then
                (encodeGrid k n).getD j.1 0 else 0 :=
        Finset.single_le_sum
          (f := fun j : Fin (hist ++ [(e, w)]).length ↦
            if i₀ ∈ ((hist ++ [(e, w)])[j.1]).1 ∧ t ≤ ((hist ++ [(e, w)])[j.1]).2 then
              (encodeGrid k n).getD j.1 0 else 0)
          (fun j _ ↦ by
            split_ifs
            · rw [getD_encodeGrid]; positivity
            · exact le_rfl) (Finset.mem_univ jlast)
      have hjlast_eq :
          (if i₀ ∈ ((hist ++ [(e, w)])[jlast.1]).1 ∧ t ≤ ((hist ++ [(e, w)])[jlast.1]).2 then
              (encodeGrid k n).getD jlast.1 0 else 0) =
            ((n.getD hist.length 0 : ℕ) : ℝ) / (gridN k : ℝ) := by
        have hcond :
            i₀ ∈ ((hist ++ [(e, w)])[jlast.1]).1 ∧ t ≤ ((hist ++ [(e, w)])[jlast.1]).2 := by
          simp [jlast, hi₀, ht.2.le]
        simp only [hcond, and_self, ↓reduceIte, jlast, getD_encodeGrid]
      rw [hjlast_eq] at hsingle
      have hge : (1 : ℝ) ≤ ((n.getD hist.length 0 : ℕ) : ℝ) / (gridN k : ℝ) := by
        rw [one_le_div hNpos]
        exact_mod_cast (by omega : gridN k ≤ n.getD hist.length 0)
      linarith
    have hint_i₀ : w ≤ ∫ t in (0 : ℝ)..w,
        (wfBase k) ^ (fillLevel (hist ++ [(e, w)]) (encodeGrid k n) i₀ t - 1) := by
      have hB1 := one_lt_wfBase hk
      have hge1 : ∀ t ∈ Set.Ioo (0 : ℝ) w,
          1 ≤ (wfBase k) ^ (fillLevel (hist ++ [(e, w)]) (encodeGrid k n) i₀ t - 1) := by
        intro t ht
        have := hfill_ge1 t ht
        exact Real.one_le_rpow hB1.le (by linarith)
      have hconst_int : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume 0 w :=
        intervalIntegrable_const
      -- Obtain `IntervalIntegrable` from `weightedPrice_eq_intervalIntegral` / `intervalSum`.
      let S : Finset ℝ :=
        insert 0 (insert w
          (((hist ++ [(e, w)]).map Prod.snd).toFinset.filter (fun x ↦ 0 ≤ x ∧ x ≤ w)))
      have hS0 : (0 : ℝ) ∈ S := Finset.mem_insert_self _ _
      have hSw : w ∈ S := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      have hSmin : ∀ x ∈ S, 0 ≤ x := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx1
        · exact le_rfl
        · rcases Finset.mem_insert.mp hx1 with rfl | hx2
          · exact hw.le
          · exact (Finset.mem_filter.mp hx2).2.1
      have hSmax : ∀ x ∈ S, x ≤ w := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx1
        · exact hw.le
        · rcases Finset.mem_insert.mp hx1 with rfl | hx2
          · exact le_rfl
          · exact (Finset.mem_filter.mp hx2).2.2
      have hne : sortedPts S ≠ [] := sortedPts_ne_nil ⟨0, hS0⟩
      have hint_f : IntervalIntegrable
          (fun t ↦ (wfBase k) ^ (fillLevel (hist ++ [(e, w)]) (encodeGrid k n) i₀ t - 1))
          volume 0 w := by
        have hhead : (sortedPts S).head hne = 0 := sortedPts_head_eq hS0 hSmin hne
        have hlast : (sortedPts S).getLast hne = w := sortedPts_getLast_eq hSw hSmax hne
        have hres := intervalSum_eq_intervalIntegral (sortedPts S) hne (sortedPts_pairwise_lt S)
          (fun t ↦ (wfBase k) ^ (fillLevel (hist ++ [(e, w)]) (encodeGrid k n) i₀ t - 1)) ?_
        · rw [hhead, hlast] at hres; exact hres.1
        · intro r t ht
          have hpw := sortedPts_pairwise_lt S
          have hab : (sortedPts S)[r.1]'(by omega) < (sortedPts S)[r.1 + 1]'(by omega) :=
            (List.pairwise_iff_getElem.mp hpw) r.1 (r.1 + 1) (by omega) (by omega) (by omega)
          have hno : ∀ p ∈ hist ++ [(e, w)],
              ¬ ((sortedPts S)[r.1]'(by omega) < p.2 ∧
                p.2 < (sortedPts S)[r.1 + 1]'(by omega)) := by
            intro p hp ⟨h1, h2⟩
            have hge0 : 0 ≤ (sortedPts S)[r.1]'(by omega) :=
              hSmin _ (mem_sortedPts.mp (List.getElem_mem _))
            have hlew : (sortedPts S)[r.1 + 1]'(by omega) ≤ w :=
              hSmax _ (mem_sortedPts.mp (List.getElem_mem _))
            have hpS : p.2 ∈ S := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
              (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hp, rfl⟩),
                by linarith, by linarith⟩))
            exact sortedPts_no_between (by omega) hpS ⟨h1, h2⟩
          rw [fillLevel_const_on_Ioo _ _ i₀ hab hno ht]
      have hle_int : (∫ _t in (0 : ℝ)..w, (1 : ℝ)) ≤
          ∫ t in (0 : ℝ)..w,
            (wfBase k) ^ (fillLevel (hist ++ [(e, w)]) (encodeGrid k n) i₀ t - 1) := by
        refine intervalIntegral.integral_mono_ae_restrict hw.le hconst_int hint_f ?_
        rw [Filter.EventuallyLE, MeasureTheory.ae_restrict_iff' measurableSet_Icc]
        have hnot_0 : ∀ᵐ t ∂volume, t ≠ (0 : ℝ) := by rw [MeasureTheory.ae_iff]; simp
        have hnot_w : ∀ᵐ t ∂volume, t ≠ w := by rw [MeasureTheory.ae_iff]; simp
        filter_upwards [hnot_0, hnot_w] with t ht0 htw hmem
        exact hge1 t ⟨lt_of_le_of_ne hmem.1 ht0.symm, lt_of_le_of_ne hmem.2 htw⟩
      simpa [intervalIntegral.integral_const] using hle_int
    have hprice_ge : w ≤ weightedPrice k (hist ++ [(e, w)]) (encodeGrid k n) e w := by
      rw [weightedPrice_eq_intervalIntegral k (hist ++ [(e, w)]) (encodeGrid k n) e hw.le]
      exact le_trans hint_i₀ (Finset.single_le_sum
        (f := fun v ↦
          ∫ t in (0 : ℝ)..w, (wfBase k) ^ (fillLevel (hist ++ [(e, w)]) (encodeGrid k n) v t - 1))
        (fun v _ ↦ intervalIntegral.integral_nonneg hw.le fun t _ ↦
          (Real.rpow_pos_of_pos (wfBase_pos hk) _).le) hi₀)
    linarith
  | succ fuel ih =>
    intro n hlen hfeas
    dsimp only [wfGridLoop]
    split_ifs with hlt
    · have hstep := wfGridStep_invariants hk hist e w hw hlen hfeas hlt
      have hlen1 : (wfGridStep k (hist ++ [(e, w)]) n e w).length = hist.length + 1 := by
        simpa using hstep.1
      have hih := ih (wfGridStep k (hist ++ [(e, w)]) n e w) hlen1 hstep.2.2.2
      refine ⟨hih.1, fun j ↦ le_trans (hih.2.1 j) (hstep.2.1 j), hih.2.2.1, fun hsat ↦ ?_⟩
      exact hih.2.2.2 (by rw [hstep.2.2.1]; omega)
    · exact ⟨by simpa using hlen, fun _ ↦ le_rfl, hfeas, fun _ ↦ le_of_not_gt hlt⟩

/-- On any arrival prefix, `weightedWaterFillingAlg V k` maintains an integer grid representation
`encodeGrid k n` of exact length `arrivals.length` with feasible vertex loads `≤ gridN k`. -/
theorem weightedWaterFillingAlg_run_grid {k : ℕ} (hk : 3 ≤ k) (arrivals : List (Finset V × ℝ)) :
    ∃ n : List ℕ,
      (weightedWaterFillingAlg V k).run arrivals = encodeGrid k n ∧
      n.length = arrivals.length ∧
      ∀ i, natVertexLoad arrivals n i ≤ gridN k := by
  induction arrivals using List.reverseRecOn with
  | nil =>
    refine ⟨[], ?_, rfl, fun i ↦ ?_⟩
    · simp [encodeGrid]
    · simp [natVertexLoad]
  | append_singleton hist a ih =>
    obtain ⟨n, hrun, hlen, hfeas⟩ := ih
    rw [DetWeightedFreeDisposalAlg.run_append_singleton, hrun]
    dsimp only [weightedWaterFillingAlg]
    have hk0 : 0 < k := by omega
    have hload_ext : ∀ i, natVertexLoad (hist ++ [a]) (n ++ [0]) i = natVertexLoad hist n i := by
      intro i
      unfold natVertexLoad
      let eFin : Fin (hist.length + 1) ≃ Fin (hist ++ [a]).length := finCongr (by simp)
      rw [← Equiv.sum_comp eFin, Fin.sum_univ_castSucc]
      have hlast : (if i ∈ ((hist ++ [a])[hist.length]'(by simp)).1 then
            (n ++ [0]).getD hist.length 0 else 0) = 0 := by
        have hget : (n ++ [0]).getD hist.length 0 = 0 := by
          simp [List.getD_eq_getElem?_getD, hlen]
        rw [hget]
        simp
      have hpre :
          (∑ j : Fin hist.length,
              if i ∈ ((hist ++ [a])[j.1]'(by simp [Nat.lt_succ_of_lt j.2])).1 then
                (n ++ [0]).getD j.1 0 else 0) =
            ∑ j : Fin hist.length, if i ∈ (hist[j.1]).1 then n.getD j.1 0 else 0 := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have h1 : (hist ++ [a])[j.1]'(by simp [Nat.lt_succ_of_lt j.2]) = hist[j.1] :=
          List.getElem_append_left j.2
        have h2 : (n ++ [0]).getD j.1 0 = n.getD j.1 0 := by
          simp [List.getD_eq_getElem?_getD, hlen, j.2]
        rw [h1, h2]
      simp only [eFin, finCongr_apply, Fin.val_cast, Fin.val_castSucc, Fin.val_last]
      rw [hpre, hlast, add_zero]
    split_ifs with hcond
    · rcases hcond with ⟨_, haw, hane⟩
      rw [decodeGrid_encodeGrid hk0]
      have hloop := wfGridLoop_invariants hk hist a.1 hane a.2 haw (gridN k) (n ++ [0])
        (by simp [hlen]) (fun i ↦ by rw [hload_ext i]; exact hfeas i)
      exact ⟨wfGridLoop k (hist ++ [a]) a.1 a.2 (gridN k) (n ++ [0]), rfl, hloop.1, hloop.2.2.1⟩
    · refine ⟨n ++ [0], ?_, by simp [hlen], fun i ↦ by rw [hload_ext i]; exact hfeas i⟩
      simp [encodeGrid]

end DiscreteAlgorithm2Invariants

/-- `weightedWaterFillingAlg V k` is a valid free-disposal online algorithm for every `k ≥ 2`. -/
theorem weightedWaterFillingAlg_isValid (V : Type*) [DecidableEq V] {k : ℕ} (hk : 2 ≤ k) :
    (weightedWaterFillingAlg V k).IsValid k := by
  rw [DetWeightedFreeDisposalAlg.isValid_iff]
  intro hist a hu _
  by_cases hk3 : 3 ≤ k
  · obtain ⟨n, hrun, hlen, hfeas⟩ := weightedWaterFillingAlg_run_grid hk3 hist
    have hk0 : 0 < k := by omega
    have hNpos : (0 : ℝ) < (gridN k : ℝ) := by unfold gridN; positivity
    have hload_ext : ∀ i, natVertexLoad (hist ++ [a]) (n ++ [0]) i = natVertexLoad hist n i := by
      intro i
      unfold natVertexLoad
      let eFin : Fin (hist.length + 1) ≃ Fin (hist ++ [a]).length := finCongr (by simp)
      rw [← Equiv.sum_comp eFin, Fin.sum_univ_castSucc]
      have hlast : (if i ∈ ((hist ++ [a])[hist.length]'(by simp)).1 then
            (n ++ [0]).getD hist.length 0 else 0) = 0 := by
        have hget : (n ++ [0]).getD hist.length 0 = 0 := by
          simp [List.getD_eq_getElem?_getD, hlen]
        rw [hget]
        simp
      have hpre :
          (∑ j : Fin hist.length,
              if i ∈ ((hist ++ [a])[j.1]'(by simp [Nat.lt_succ_of_lt j.2])).1 then
                (n ++ [0]).getD j.1 0 else 0) =
            ∑ j : Fin hist.length, if i ∈ (hist[j.1]).1 then n.getD j.1 0 else 0 := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have h1 : (hist ++ [a])[j.1]'(by simp [Nat.lt_succ_of_lt j.2]) = hist[j.1] :=
          List.getElem_append_left j.2
        have h2 : (n ++ [0]).getD j.1 0 = n.getD j.1 0 := by
          simp [List.getD_eq_getElem?_getD, hlen, j.2]
        rw [h1, h2]
      simp only [eFin, finCongr_apply, Fin.val_cast, Fin.val_castSucc, Fin.val_last]
      rw [hpre, hlast, add_zero]
    rw [DetWeightedFreeDisposalAlg.run_append_singleton, hrun]
    dsimp only [weightedWaterFillingAlg]
    have hmk_feas : ∀ m : List ℕ, (∀ i, natVertexLoad (hist ++ [a]) m i ≤ gridN k) →
        IsFractionalMatching ((hist ++ [a]).map Prod.fst)
          (fun j ↦ (encodeGrid k m).getD j.1 0) := by
      intro m hm
      rw [isFractionalMatching_iff]
      refine ⟨fun j ↦ ⟨?_, ?_⟩, fun v ↦ ?_⟩
      · rw [getD_encodeGrid]; positivity
      · rw [getD_encodeGrid, div_le_one hNpos]
        have hidx : j.1 < (hist ++ [a]).length := by simpa using j.2
        have hmem_map : ((hist ++ [a])[j.1]'hidx).1 ∈ (hist ++ [a]).map Prod.fst :=
          List.mem_map.mpr ⟨(hist ++ [a])[j.1]'hidx, List.getElem_mem hidx, rfl⟩
        obtain ⟨v₀, hv₀⟩ := hu.nonempty_of_pos (by omega) hmem_map
        have hle : m.getD j.1 0 ≤ natVertexLoad (hist ++ [a]) m v₀ := by
          unfold natVertexLoad
          have h1 : (if v₀ ∈ ((hist ++ [a])[j.1]'hidx).1 then m.getD j.1 0 else 0) =
              m.getD j.1 0 := by simp [hv₀]
          rw [← h1]
          exact Finset.single_le_sum
            (f := fun r : Fin (hist ++ [a]).length ↦
              if v₀ ∈ ((hist ++ [a])[r.1]).1 then m.getD r.1 0 else 0)
            (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_univ (⟨j.1, hidx⟩ : Fin (hist ++ [a]).length))
        exact_mod_cast le_trans hle (hm v₀)
      · have hsum_eq :
            (∑ j : Fin ((hist ++ [a]).map Prod.fst).length,
                if v ∈ ((hist ++ [a]).map Prod.fst)[j.1] then (encodeGrid k m).getD j.1 0 else 0) =
              (natVertexLoad (hist ++ [a]) m v : ℝ) / (gridN k : ℝ) := by
          let eFin : Fin ((hist ++ [a]).map Prod.fst).length ≃ Fin (hist ++ [a]).length :=
            finCongr (List.length_map _)
          rw [← Equiv.sum_comp eFin.symm]
          unfold natVertexLoad
          push_cast
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hget : ((hist ++ [a]).map Prod.fst)[j.1]'(by rw [List.length_map]; exact j.2) =
              ((hist ++ [a])[j.1]).1 := List.getElem_map _
          simp only [eFin, finCongr_symm, finCongr_apply, Fin.val_cast, hget, getD_encodeGrid]
          split_ifs <;> simp
        rw [hsum_eq, div_le_one hNpos]
        exact_mod_cast hm v
    split_ifs with hcond
    · rcases hcond with ⟨_, haw, hane⟩
      rw [decodeGrid_encodeGrid hk0]
      have hloop := wfGridLoop_invariants hk3 hist a.1 hane a.2 haw (gridN k) (n ++ [0])
        (by simp [hlen]) (fun i ↦ by rw [hload_ext i]; exact hfeas i)
      refine ⟨by simpa using hloop.1, hmk_feas _ hloop.2.2.1, fun j ↦ ?_⟩
      rw [getD_encodeGrid, getD_encodeGrid]
      refine div_le_div_of_nonneg_right ?_ hNpos.le
      have h1 := hloop.2.1 j
      have h2 : (n ++ [0]).getD j.1 0 = n.getD j.1 0 := by
        simp [List.getD_eq_getElem?_getD, hlen, j.2]
      rw [h2] at h1
      exact_mod_cast h1
    · have hlen_enc : (encodeGrid k n ++ [0]).length = hist.length + 1 := by simp [hlen]
      have heq_enc : encodeGrid k n ++ [0] = encodeGrid k (n ++ [0]) := by simp [encodeGrid]
      refine ⟨hlen_enc, ?_, fun j ↦ ?_⟩
      · rw [heq_enc]
        exact hmk_feas _ (fun i ↦ by rw [hload_ext i]; exact hfeas i)
      · have hget : (encodeGrid k n ++ [0]).getD j.1 0 = (encodeGrid k n).getD j.1 0 := by
          simp [List.getD_eq_getElem?_getD, hlen, j.2]
        rw [hget]
  · -- `k = 2`: algorithm always appends `0`, so `run arr = List.replicate arr.length 0`.
    have hrun_zero : ∀ l : List (Finset V × ℝ),
        (weightedWaterFillingAlg V k).run l = List.replicate l.length 0 := by
      intro l
      induction l using List.reverseRecOn with
      | nil => simp
      | append_singleton h x ih =>
        rw [DetWeightedFreeDisposalAlg.run_append_singleton, ih]
        simp [weightedWaterFillingAlg, hk3, List.replicate_succ']
    have hrep_getD : ∀ (m i : ℕ), (List.replicate m (0 : ℝ)).getD i 0 = 0 := by
      intro m i
      rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
      split_ifs <;> rfl
    rw [hrun_zero, hrun_zero]
    refine ⟨by simp, ?_, fun j ↦ by rw [hrep_getD, hrep_getD]⟩
    rw [isFractionalMatching_iff]
    refine ⟨fun j ↦ ?_, fun v ↦ ?_⟩
    · rw [hrep_getD]; norm_num
    · have hzero : (∑ j : Fin ((hist ++ [a]).map Prod.fst).length,
          if v ∈ ((hist ++ [a]).map Prod.fst)[j.1] then
            (List.replicate (hist ++ [a]).length (0 : ℝ)).getD j.1 0
          else 0) = 0 := by
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [hrep_getD]; simp
      rw [hzero]
      exact zero_le_one

end Papers.arxiv_2402_08775
