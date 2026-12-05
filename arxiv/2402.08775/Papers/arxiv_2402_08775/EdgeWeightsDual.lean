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
public import Papers.arxiv_2402_08775.EdgeWeightsGrid
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Fintype.BigOperators

/-!
# Weighted Hypergraph Water-Filling: High-Water-Mark Primal-Dual Analysis

This module proves the exact non-asymptotic competitive ratio of the grid-discretized Algorithm 2
(`weightedWaterFillingAlg V k`) on `k`-uniform weighted hypergraphs with free disposal (`k ≥ 3`),
using a global breakpoint partition and a high-water-mark revenue accounting invariant.

## Main results

* `Papers.arxiv_2402_08775.weightedWaterFillingAlg_competitive_exact`: for every `k ≥ 3`,
  `weightedWaterFillingAlg V k` is `(1 - 2 / k) * (1 - 1 / ln k) / (ln k + ln(ln k))`-competitive
  for online fractional weighted `k`-uniform hypergraph matching with free disposal.
-/

public section

namespace Papers.arxiv_2402_08775

/-! ### Elementary exponential and geometric step-sum inequalities -/

section GeomBounds

private theorem gridN_pos_real {k : ℕ} (hk : 3 ≤ k) : (0 : ℝ) < (gridN k : ℝ) := by
  rw [gridN_eq]
  have : 0 < k ^ 2 := by positivity
  exact_mod_cast this

private theorem geom_step_sum_ge {k : ℕ} (hk : 3 ≤ k) (H : ℕ) :
    (wfBase k) ^ (-(1 : ℝ) / (gridN k : ℝ)) *
      (((wfBase k) ^ ((H : ℝ) / (gridN k : ℝ) - 1) - (wfBase k) ^ (-1 : ℝ)) /
        Real.log (wfBase k)) ≤
      ∑ m ∈ Finset.range H,
        (1 / (gridN k : ℝ)) * (wfBase k) ^ ((m : ℝ) / (gridN k : ℝ) - 1) := by
  have hBpos : 0 < wfBase k := wfBase_pos hk
  have hLpos : 0 < Real.log (wfBase k) := lt_trans zero_lt_one (one_lt_log_wfBase hk)
  have hNpos : (0 : ℝ) < (gridN k : ℝ) := gridN_pos_real hk
  induction H with
  | zero => simp
  | succ h ih =>
    rw [Finset.sum_range_succ]
    have hstep_diff :
        (wfBase k) ^ (-(1 : ℝ) / (gridN k : ℝ)) *
          (((wfBase k) ^ (((h + 1 : ℕ) : ℝ) / (gridN k : ℝ) - 1) -
            (wfBase k) ^ ((h : ℝ) / (gridN k : ℝ) - 1)) / Real.log (wfBase k)) ≤
          (1 / (gridN k : ℝ)) * (wfBase k) ^ ((h : ℝ) / (gridN k : ℝ) - 1) := by
      have hexp1 : ((h + 1 : ℕ) : ℝ) / (gridN k : ℝ) - 1 =
          1 / (gridN k : ℝ) + ((h : ℝ) / (gridN k : ℝ) - 1) := by
        push_cast; ring
      have hfac :
          (wfBase k) ^ (-(1 : ℝ) / (gridN k : ℝ)) *
            ((wfBase k) ^ (((h + 1 : ℕ) : ℝ) / (gridN k : ℝ) - 1) -
              (wfBase k) ^ ((h : ℝ) / (gridN k : ℝ) - 1)) =
            (1 - (wfBase k) ^ (-(1 : ℝ) / (gridN k : ℝ))) *
              (wfBase k) ^ ((h : ℝ) / (gridN k : ℝ) - 1) := by
        rw [hexp1, Real.rpow_add hBpos]
        have hcancel :
            (wfBase k) ^ (-(1 : ℝ) / (gridN k : ℝ)) * (wfBase k) ^ (1 / (gridN k : ℝ)) = 1 := by
          rw [← Real.rpow_add hBpos]
          have : -(1 : ℝ) / (gridN k : ℝ) + 1 / (gridN k : ℝ) = 0 := by ring
          rw [this, Real.rpow_zero]
        calc (wfBase k) ^ (-(1 : ℝ) / (gridN k : ℝ)) *
              ((wfBase k) ^ (1 / (gridN k : ℝ)) * (wfBase k) ^ ((h : ℝ) / (gridN k : ℝ) - 1) -
                (wfBase k) ^ ((h : ℝ) / (gridN k : ℝ) - 1))
            = ((wfBase k) ^ (-(1 : ℝ) / (gridN k : ℝ)) * (wfBase k) ^ (1 / (gridN k : ℝ))) *
                (wfBase k) ^ ((h : ℝ) / (gridN k : ℝ) - 1) -
              (wfBase k) ^ (-(1 : ℝ) / (gridN k : ℝ)) *
                (wfBase k) ^ ((h : ℝ) / (gridN k : ℝ) - 1) := by ring
          _ = (1 - (wfBase k) ^ (-(1 : ℝ) / (gridN k : ℝ))) *
                (wfBase k) ^ ((h : ℝ) / (gridN k : ℝ) - 1) := by rw [hcancel]; ring
      have hone_sub_le : 1 - (wfBase k) ^ (-(1 : ℝ) / (gridN k : ℝ)) ≤
          Real.log (wfBase k) / (gridN k : ℝ) := by
        rw [Real.rpow_def_of_pos hBpos]
        have hexp := Real.add_one_le_exp (Real.log (wfBase k) * (-(1 : ℝ) / (gridN k : ℝ)))
        have hring : Real.log (wfBase k) * (-(1 : ℝ) / (gridN k : ℝ)) =
            -(Real.log (wfBase k) / (gridN k : ℝ)) := by ring
        linarith
      have hdiv_le : (1 - (wfBase k) ^ (-(1 : ℝ) / (gridN k : ℝ))) / Real.log (wfBase k) ≤
          1 / (gridN k : ℝ) := by
        rw [div_le_iff₀ hLpos]
        have : (1 / (gridN k : ℝ)) * Real.log (wfBase k) =
            Real.log (wfBase k) / (gridN k : ℝ) := by ring
        linarith
      have hterm_pos : 0 ≤ (wfBase k) ^ ((h : ℝ) / (gridN k : ℝ) - 1) :=
        (Real.rpow_pos_of_pos hBpos _).le
      calc (wfBase k) ^ (-(1 : ℝ) / (gridN k : ℝ)) *
            (((wfBase k) ^ (((h + 1 : ℕ) : ℝ) / (gridN k : ℝ) - 1) -
              (wfBase k) ^ ((h : ℝ) / (gridN k : ℝ) - 1)) / Real.log (wfBase k))
          = ((wfBase k) ^ (-(1 : ℝ) / (gridN k : ℝ)) *
              ((wfBase k) ^ (((h + 1 : ℕ) : ℝ) / (gridN k : ℝ) - 1) -
                (wfBase k) ^ ((h : ℝ) / (gridN k : ℝ) - 1))) / Real.log (wfBase k) := by ring
        _ = ((1 - (wfBase k) ^ (-(1 : ℝ) / (gridN k : ℝ))) / Real.log (wfBase k)) *
              (wfBase k) ^ ((h : ℝ) / (gridN k : ℝ) - 1) := by rw [hfac]; ring
        _ ≤ (1 / (gridN k : ℝ)) * (wfBase k) ^ ((h : ℝ) / (gridN k : ℝ) - 1) :=
              mul_le_mul_of_nonneg_right hdiv_le hterm_pos
    have hsplit_lhs :
        (wfBase k) ^ (-(1 : ℝ) / (gridN k : ℝ)) *
          (((wfBase k) ^ (((h + 1 : ℕ) : ℝ) / (gridN k : ℝ) - 1) - (wfBase k) ^ (-1 : ℝ)) /
            Real.log (wfBase k)) =
          (wfBase k) ^ (-(1 : ℝ) / (gridN k : ℝ)) *
            (((wfBase k) ^ ((h : ℝ) / (gridN k : ℝ) - 1) - (wfBase k) ^ (-1 : ℝ)) /
              Real.log (wfBase k)) +
          (wfBase k) ^ (-(1 : ℝ) / (gridN k : ℝ)) *
            (((wfBase k) ^ (((h + 1 : ℕ) : ℝ) / (gridN k : ℝ) - 1) -
              (wfBase k) ^ ((h : ℝ) / (gridN k : ℝ) - 1)) / Real.log (wfBase k)) := by
      ring
    linarith

private theorem rpow_neg_inv_gridN_ge {k : ℕ} (hk : 3 ≤ k) :
    1 - 2 / (k : ℝ) ≤ (wfBase k) ^ (-(1 : ℝ) / (gridN k : ℝ)) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hlog : 1 < Real.log (k : ℝ) := one_lt_log_of_three_le hk
  have hlogpos : 0 < Real.log (k : ℝ) := lt_trans zero_lt_one hlog
  have hBpos : 0 < wfBase k := wfBase_pos hk
  have hlog_le_k : Real.log (k : ℝ) ≤ (k : ℝ) := by
    have := Real.log_le_sub_one_of_pos hkpos
    linarith
  have hloglog_le : Real.log (Real.log (k : ℝ)) ≤ Real.log (k : ℝ) := by
    have := Real.log_le_sub_one_of_pos hlogpos
    linarith
  have hlogB_le : Real.log (wfBase k) ≤ 2 * (k : ℝ) := by
    rw [log_wfBase hk]
    linarith
  have hdiv_le : Real.log (wfBase k) / (gridN k : ℝ) ≤ 2 / (k : ℝ) := by
    rw [gridN_eq]
    push_cast
    calc Real.log (wfBase k) / (k : ℝ) ^ 2
        ≤ (2 * (k : ℝ)) / (k : ℝ) ^ 2 := div_le_div_of_nonneg_right hlogB_le (sq_nonneg _)
      _ = 2 / (k : ℝ) := by field_simp [hkpos.ne']
  rw [Real.rpow_def_of_pos hBpos]
  have hexp := Real.add_one_le_exp (Real.log (wfBase k) * (-(1 : ℝ) / (gridN k : ℝ)))
  have hring : Real.log (wfBase k) * (-(1 : ℝ) / (gridN k : ℝ)) =
      -(Real.log (wfBase k) / (gridN k : ℝ)) := by ring
  linarith

end GeomBounds

/-! ### Global breakpoint helpers and step accounting lemmas -/

section PrimalDualAnalysis

variable {V : Type*}

private noncomputable def globalPts (arrivals : List (Finset V × ℝ)) : List ℝ :=
  sortedPts (insert 0 (arrivals.map Prod.snd).toFinset)

private theorem globalPts_props {arrivals : List (Finset V × ℝ)} (hnn : HasNonnegWeights arrivals) :
    let pts := globalPts arrivals
    pts ≠ [] ∧
    pts.Pairwise (· < ·) ∧
    (∀ h : 0 < pts.length, pts[0]'h = 0) ∧
    (∀ w ∈ insert (0 : ℝ) (arrivals.map Prod.snd).toFinset,
      ∃ q : Fin pts.length, pts[q.1] = w) ∧
    (∀ r : Fin (pts.length - 1), ∀ p ∈ arrivals,
      ¬ (pts[r.1]'(by omega) < p.2 ∧ p.2 < pts[r.1 + 1]'(by omega))) := by
  intro pts
  let S : Finset ℝ := insert 0 (arrivals.map Prod.snd).toFinset
  have h0S : (0 : ℝ) ∈ S := Finset.mem_insert_self _ _
  have hne : pts ≠ [] := sortedPts_ne_nil ⟨0, h0S⟩
  have hpw : pts.Pairwise (· < ·) := sortedPts_pairwise_lt S
  have hmin : ∀ x ∈ S, 0 ≤ x := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact le_rfl
    · rcases List.mem_map.mp (List.mem_toFinset.mp hx') with ⟨p, hp, rfl⟩
      exact (hasNonnegWeights_iff.mp hnn) p hp
  have hhead : pts.head hne = 0 := sortedPts_head_eq h0S hmin hne
  refine ⟨hne, hpw, ?_, ?_, ?_⟩
  · intro h0
    rw [← List.head_eq_getElem_zero hne]
    exact hhead
  · intro w hw
    have hw_mem : w ∈ pts := mem_sortedPts.mpr hw
    obtain ⟨q, hq, hqw⟩ := List.getElem_of_mem hw_mem
    exact ⟨⟨q, hq⟩, hqw⟩
  · intro r p hp
    have hpS : p.2 ∈ S :=
      Finset.mem_insert_of_mem (List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hp, rfl⟩))
    have hri : r.1 + 1 < (sortedPts S).length := by
      have := r.2; dsimp [pts, globalPts, S] at this ⊢; omega
    exact sortedPts_no_between hri hpS

private theorem mid_le_iff_lt_idx {pts : List ℝ} (hpw : pts.Pairwise (· < ·))
    {q : Fin pts.length} (r : Fin (pts.length - 1)) :
    (pts[r.1]'(by omega) + pts[r.1 + 1]'(by omega)) / 2 ≤ pts[q.1] ↔ r.1 < q.1 := by
  have hab : pts[r.1]'(by omega) < pts[r.1 + 1]'(by omega) :=
    (List.pairwise_iff_getElem.mp hpw) r.1 (r.1 + 1) (by omega) (by omega) (by omega)
  constructor
  · intro hle
    by_contra hge
    push Not at hge
    have hqp : pts[q.1] ≤ pts[r.1]'(by omega) := by
      rcases eq_or_lt_of_le hge with heq | hlt
      · simp [heq]
      · exact ((List.pairwise_iff_getElem.mp hpw) q.1 r.1 q.2 (by omega) hlt).le
    linarith
  · intro hlt
    have hr1 : r.1 + 1 ≤ q.1 := hlt
    have hle : pts[r.1 + 1]'(by omega) ≤ pts[q.1] := by
      rcases eq_or_lt_of_le hr1 with heq | hlt'
      · simp [heq]
      · exact ((List.pairwise_iff_getElem.mp hpw) (r.1 + 1) q.1 (by omega) q.2 hlt').le
    linarith

private theorem sum_deltas_eq_pt {pts : List ℝ} (hpw : pts.Pairwise (· < ·))
    (h0 : ∀ h : 0 < pts.length, pts[0]'h = 0) (q : Fin pts.length) :
    (∑ r : Fin (pts.length - 1),
      if (pts[r.1]'(by omega) + pts[r.1 + 1]'(by omega)) / 2 ≤ pts[q.1] then
        pts[r.1 + 1]'(by omega) - pts[r.1]'(by omega)
      else 0) = pts[q.1] := by
  have hiff : ∀ r : Fin (pts.length - 1),
      ((pts[r.1]'(by omega) + pts[r.1 + 1]'(by omega)) / 2 ≤ pts[q.1]) ↔ r.1 < q.1 :=
    fun r ↦ mid_le_iff_lt_idx hpw r
  have h1 :
      (∑ r : Fin (pts.length - 1),
        if (pts[r.1]'(by omega) + pts[r.1 + 1]'(by omega)) / 2 ≤ pts[q.1] then
          pts[r.1 + 1]'(by omega) - pts[r.1]'(by omega)
        else 0) =
      ∑ r ∈ Finset.range q.1, (pts.getD (r + 1) 0 - pts.getD r 0) := by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun r _ ↦ r.1) ?_ ?_ ?_ ?_
    · intro r hr
      exact Finset.mem_range.mpr ((hiff r).mp (Finset.mem_filter.mp hr).2)
    · intro r₁ _ r₂ _ h; exact Fin.ext h
    · intro idx hidx
      have hiq : idx < q.1 := Finset.mem_range.mp hidx
      refine ⟨⟨idx, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hiff ⟨idx, by omega⟩).mpr hiq⟩, rfl⟩
    · intro r _
      simp [List.getD_eq_getElem?_getD, show r.1 < pts.length by omega,
        show r.1 + 1 < pts.length by omega]
  rw [h1, Finset.sum_range_sub (fun i ↦ pts.getD i 0) q.1]
  have h0pos : 0 < pts.length := Nat.lt_of_le_of_lt (Nat.zero_le _) q.2
  have h0' : pts.getD 0 0 = 0 := by
    simp [List.getD_eq_getElem?_getD, h0pos, h0 h0pos]
  have hq' : pts.getD q.1 0 = pts[q.1] := by
    simp [List.getD_eq_getElem?_getD, q.2]
  rw [hq', h0', sub_zero]

variable [DecidableEq V]

private abbrev usedWeightedVerts (arrivals : List (Finset V × ℝ)) : Finset V :=
  usedVerts (arrivals.map Prod.fst)

private theorem subset_usedWeightedVerts {arrivals : List (Finset V × ℝ)} {p : Finset V × ℝ}
    (hp : p ∈ arrivals) : p.1 ⊆ usedWeightedVerts arrivals :=
  subset_usedVerts_of_mem (List.mem_map.mpr ⟨p, hp, rfl⟩)

private noncomputable def natFillAt (pfx : List (Finset V × ℝ)) (n : List ℕ) (i : V) (t : ℝ) : ℕ :=
  ∑ j : Fin pfx.length, if i ∈ (pfx[j.1]).1 ∧ t ≤ (pfx[j.1]).2 then n.getD j.1 0 else 0

private theorem fillLevel_encodeGrid_eq (k : ℕ) (pfx : List (Finset V × ℝ)) (n : List ℕ)
    (i : V) (t : ℝ) :
    fillLevel pfx (encodeGrid k n) i t = (natFillAt pfx n i t : ℝ) / (gridN k : ℝ) := by
  rw [fillLevel_eq_sum]
  unfold natFillAt
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [getD_encodeGrid]
  split_ifs <;> simp

private noncomputable def maxDispWeight (pfx : List (Finset V × ℝ))
    (D : Finset (Fin pfx.length)) (i : V) : ℝ :=
  let inc := D.filter fun j ↦ i ∈ (pfx[j.1]).1
  if h : inc.Nonempty then inc.sup' h (fun j ↦ (pfx[j.1]).2) else 0

private theorem natFillAt_wfGridStep_le {k : ℕ} (hk : 3 ≤ k) (hist : List (Finset V × ℝ))
    (e : Finset V) (w : ℝ) (hw : 0 < w) (n : List ℕ)
    (hprice_lt : weightedPrice k (hist ++ [(e, w)]) (encodeGrid k n) e w < w)
    (i : V) {t : ℝ} (ht : 0 < t) :
    let pfx := hist ++ [(e, w)]
    let D := chooseGridCover k pfx n e w
    natFillAt pfx (wfGridStep k pfx n e w) i t ≤
      natFillAt pfx n i t + (if i ∈ e ∧ maxDispWeight pfx D i < t ∧ t ≤ w then 1 else 0) := by
  intro pfx D
  have hcov := isPrivateMinCover_iff.mp (chooseGridCover_spec hk pfx n hw hprice_lt)
  have hpfx_len : pfx.length = hist.length + 1 := by simp [pfx]
  have hlast_ne : ∀ j ∈ D, j.1 ≠ pfx.length - 1 := by
    intro j hj heq
    have hlt := (hcov.1 j hj).2
    have hj_eq : j.1 = hist.length := by omega
    have hw_last : (pfx[j.1]).2 = w := by simp [pfx, hj_eq]
    linarith
  have hget : ∀ j : Fin pfx.length,
      (wfGridStep k pfx n e w).getD j.1 0 =
        if j.1 = pfx.length - 1 then n.getD j.1 0 + 1
        else if j ∈ D then n.getD j.1 0 - 1
        else n.getD j.1 0 := fun j ↦ getD_wfGridStep k pfx n e w j
  let jlast : Fin pfx.length := ⟨pfx.length - 1, by omega⟩
  have hjlast_eq : pfx[jlast.1] = (e, w) := by simp [jlast, pfx]
  by_cases hcase : i ∈ e ∧ t ≤ w
  · by_cases hgt : maxDispWeight pfx D i < t
    · have hcond : i ∈ e ∧ maxDispWeight pfx D i < t ∧ t ≤ w := ⟨hcase.1, hgt, hcase.2⟩
      simp only [hcond, and_self, ↓reduceIte]
      unfold natFillAt
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ jlast),
        ← Finset.sum_erase_add _ _ (Finset.mem_univ jlast)]
      have hlast_term :
          (if i ∈ (pfx[jlast.1]).1 ∧ t ≤ (pfx[jlast.1]).2 then
              (wfGridStep k pfx n e w).getD jlast.1 0 else 0) =
            (if i ∈ (pfx[jlast.1]).1 ∧ t ≤ (pfx[jlast.1]).2 then n.getD jlast.1 0 else 0) + 1 := by
        rw [hjlast_eq, hget jlast]
        simp [jlast, hcase.1, hcase.2]
      have hrest :
          (∑ j ∈ Finset.univ.erase jlast,
              if i ∈ (pfx[j.1]).1 ∧ t ≤ (pfx[j.1]).2 then
                (wfGridStep k pfx n e w).getD j.1 0 else 0) ≤
            ∑ j ∈ Finset.univ.erase jlast,
              if i ∈ (pfx[j.1]).1 ∧ t ≤ (pfx[j.1]).2 then n.getD j.1 0 else 0 := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hj_ne : j.1 ≠ pfx.length - 1 := fun heq ↦ (Finset.mem_erase.mp hj).1 (Fin.ext heq)
        rw [hget j]
        simp only [hj_ne, ↓reduceIte]
        split_ifs <;> omega
      omega
    · have hle_Mi : t ≤ maxDispWeight pfx D i := not_lt.mp hgt
      have hnot : ¬ (i ∈ e ∧ maxDispWeight pfx D i < t ∧ t ≤ w) := fun h ↦ hgt h.2.1
      simp only [hnot, ↓reduceIte, add_zero]
      let inc := D.filter fun j ↦ i ∈ (pfx[j.1]).1
      have hinc_ne : inc.Nonempty := by
        by_contra hempty
        have hMi0 : maxDispWeight pfx D i = 0 := by simp [maxDispWeight, inc, hempty]
        linarith
      obtain ⟨j₀, hj₀, hj₀_max⟩ := inc.exists_max_image (fun j ↦ (pfx[j.1]).2) hinc_ne
      have hMi_eq : maxDispWeight pfx D i = (pfx[j₀.1]).2 := by
        simp only [maxDispWeight, inc, hinc_ne, ↓reduceDIte]
        exact le_antisymm (Finset.sup'_le hinc_ne _ hj₀_max)
          (Finset.le_sup' (f := fun j : Fin pfx.length ↦ (pfx[j.1]).2) hj₀)
      have hj₀D : j₀ ∈ D := (Finset.mem_filter.mp hj₀).1
      have hij₀ : i ∈ (pfx[j₀.1]).1 := (Finset.mem_filter.mp hj₀).2
      have hnj₀ : 0 < n.getD j₀.1 0 := (hcov.1 j₀ hj₀D).1
      have ht_le_j₀ : t ≤ (pfx[j₀.1]).2 := hMi_eq ▸ hle_Mi
      have hj₀_ne_last : j₀ ≠ jlast := fun h ↦ hlast_ne j₀ hj₀D (congrArg Fin.val h)
      have hj₀_ne : j₀.1 ≠ pfx.length - 1 := hlast_ne j₀ hj₀D
      have hle1 : natFillAt pfx (wfGridStep k pfx n e w) i t + 1 ≤ natFillAt pfx n i t + 1 := by
        unfold natFillAt
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ jlast),
          ← Finset.sum_erase_add _ _ (Finset.mem_univ jlast)]
        have hj₀_mem : j₀ ∈ Finset.univ.erase jlast :=
          Finset.mem_erase.mpr ⟨hj₀_ne_last, Finset.mem_univ _⟩
        rw [← Finset.sum_erase_add _ _ hj₀_mem, ← Finset.sum_erase_add _ _ hj₀_mem]
        have hlast_term :
            (if i ∈ (pfx[jlast.1]).1 ∧ t ≤ (pfx[jlast.1]).2 then
                (wfGridStep k pfx n e w).getD jlast.1 0 else 0) =
              (if i ∈ (pfx[jlast.1]).1 ∧ t ≤ (pfx[jlast.1]).2 then
                n.getD jlast.1 0 else 0) + 1 := by
          rw [hjlast_eq, hget jlast]
          simp [jlast, hcase.1, hcase.2]
        have hj₀_term :
            (if i ∈ (pfx[j₀.1]).1 ∧ t ≤ (pfx[j₀.1]).2 then
                (wfGridStep k pfx n e w).getD j₀.1 0 else 0) + 1 =
              (if i ∈ (pfx[j₀.1]).1 ∧ t ≤ (pfx[j₀.1]).2 then n.getD j₀.1 0 else 0) := by
          rw [hget j₀]
          simp only [hj₀_ne, ↓reduceIte, hj₀D, hij₀, ht_le_j₀, and_self]
          omega
        have hrest :
            (∑ j ∈ (Finset.univ.erase jlast).erase j₀,
                if i ∈ (pfx[j.1]).1 ∧ t ≤ (pfx[j.1]).2 then
                  (wfGridStep k pfx n e w).getD j.1 0 else 0) ≤
              ∑ j ∈ (Finset.univ.erase jlast).erase j₀,
                if i ∈ (pfx[j.1]).1 ∧ t ≤ (pfx[j.1]).2 then n.getD j.1 0 else 0 := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hj_ne : j.1 ≠ pfx.length - 1 := fun heq ↦
            (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1 (Fin.ext heq)
          rw [hget j]
          simp only [hj_ne, ↓reduceIte]
          split_ifs <;> omega
        omega
      omega
  · have hfalse : ¬ (i ∈ e ∧ maxDispWeight pfx D i < t ∧ t ≤ w) := fun h ↦ hcase ⟨h.1, h.2.2⟩
    simp only [hfalse, ↓reduceIte, add_zero]
    unfold natFillAt
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [hget j]
    by_cases hlast : j.1 = pfx.length - 1
    · have hj_eq : j = jlast := Fin.ext hlast
      subst hj_eq
      rw [hjlast_eq]
      simp [hcase]
    · simp only [hlast, ↓reduceIte]
      split_ifs <;> omega

private theorem alg_wfGridStep_sub {k : ℕ} (hk : 3 ≤ k) (hist : List (Finset V × ℝ))
    (e : Finset V) (w : ℝ) (hw : 0 < w) (n : List ℕ)
    (hprice_lt : weightedPrice k (hist ++ [(e, w)]) (encodeGrid k n) e w < w) :
    let pfx := hist ++ [(e, w)]
    let n' := wfGridStep k pfx n e w
    let D := chooseGridCover k pfx n e w
    (∑ j : Fin pfx.length, (pfx[j.1]).2 * ((n'.getD j.1 0 : ℕ) : ℝ) / (gridN k : ℝ)) -
      (∑ j : Fin pfx.length, (pfx[j.1]).2 * ((n.getD j.1 0 : ℕ) : ℝ) / (gridN k : ℝ)) =
    (1 / (gridN k : ℝ)) * (w - ∑ j ∈ D, (pfx[j.1]).2) := by
  intro pfx n' D
  have hcov := isPrivateMinCover_iff.mp (chooseGridCover_spec hk pfx n hw hprice_lt)
  have hpfx_len : pfx.length = hist.length + 1 := by simp [pfx]
  have hlast_ne : ∀ j ∈ D, j.1 ≠ pfx.length - 1 := by
    intro j hj heq
    have hlt := (hcov.1 j hj).2
    have hj_eq : j.1 = hist.length := by omega
    have hw_last : (pfx[j.1]).2 = w := by simp [pfx, hj_eq]
    linarith
  rw [← Finset.sum_sub_distrib]
  have hterm : ∀ j : Fin pfx.length,
      (pfx[j.1]).2 * ((n'.getD j.1 0 : ℕ) : ℝ) / (gridN k : ℝ) -
        (pfx[j.1]).2 * ((n.getD j.1 0 : ℕ) : ℝ) / (gridN k : ℝ) =
      if j.1 = pfx.length - 1 then (1 / (gridN k : ℝ)) * w
      else if j ∈ D then -((1 / (gridN k : ℝ)) * (pfx[j.1]).2)
      else 0 := by
    intro j
    rw [getD_wfGridStep k pfx n e w j]
    by_cases hlast : j.1 = pfx.length - 1
    · have hj_eq : j.1 = hist.length := by omega
      have hw_eq : (pfx[j.1]).2 = w := by simp [pfx, hj_eq]
      rw [hw_eq]
      simp only [hlast, ↓reduceIte, Nat.cast_add, Nat.cast_one]
      ring
    · simp only [hlast, ↓reduceIte]
      by_cases hjD : j ∈ D
      · have hpos : 0 < n.getD j.1 0 := (hcov.1 j hjD).1
        have hjD' : j ∈ chooseGridCover k pfx n e w := hjD
        simp only [hjD, hjD', ↓reduceIte, Nat.cast_sub hpos, Nat.cast_one]
        ring
      · have hjD' : j ∉ chooseGridCover k pfx n e w := hjD
        simp [hjD, hjD']
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j]
  let jlast : Fin pfx.length := ⟨pfx.length - 1, by omega⟩
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ jlast)]
  have hlast_val : (if jlast.1 = pfx.length - 1 then (1 / (gridN k : ℝ)) * w
      else if jlast ∈ D then -((1 / (gridN k : ℝ)) * (pfx[jlast.1]).2) else 0) =
      (1 / (gridN k : ℝ)) * w := by simp [jlast]
  have hrest_val :
      (∑ j ∈ Finset.univ.erase jlast,
          if j.1 = pfx.length - 1 then (1 / (gridN k : ℝ)) * w
          else if j ∈ D then -((1 / (gridN k : ℝ)) * (pfx[j.1]).2) else 0) =
        -(1 / (gridN k : ℝ)) * ∑ j ∈ D, (pfx[j.1]).2 := by
    have hsubD : D ⊆ Finset.univ.erase jlast := fun j hj ↦
      Finset.mem_erase.mpr ⟨fun h ↦ hlast_ne j hj (congrArg Fin.val h), Finset.mem_univ _⟩
    have hsimp : ∀ j ∈ Finset.univ.erase jlast,
        (if j.1 = pfx.length - 1 then (1 / (gridN k : ℝ)) * w
          else if j ∈ D then -((1 / (gridN k : ℝ)) * (pfx[j.1]).2) else 0) =
        if j ∈ D then -((1 / (gridN k : ℝ)) * (pfx[j.1]).2) else 0 := by
      intro j hj
      have hne : j.1 ≠ pfx.length - 1 := fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h)
      simp [hne]
    rw [Finset.sum_congr rfl hsimp, ← Finset.sum_filter]
    have hfilt : (Finset.univ.erase jlast).filter (· ∈ D) = D := by
      ext j; simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun hj ↦ hsubD hj
    rw [hfilt, Finset.sum_neg_distrib, ← Finset.mul_sum]
    ring
  rw [hlast_val, hrest_val]
  ring

private theorem payoff_private_cover_le {k : ℕ} (hk : 3 ≤ k) {arrivals hist : List (Finset V × ℝ)}
    (hnn : HasNonnegWeights arrivals) (e : Finset V) (w : ℝ) (hw : 0 < w)
    (hsub : ∀ p ∈ hist ++ [(e, w)], p ∈ arrivals) (n : List ℕ)
    (hprice_lt : weightedPrice k (hist ++ [(e, w)]) (encodeGrid k n) e w < w) :
    let pts := globalPts arrivals
    let M := pts.length - 1
    let pfx := hist ++ [(e, w)]
    let D := chooseGridCover k pfx n e w
    (∑ j ∈ D, (pfx[j.1]).2) ≤
      ∑ i ∈ e, ∑ r : Fin M,
        if (pts[r.1]'(by omega) + pts[r.1 + 1]'(by omega)) / 2 ≤ maxDispWeight pfx D i then
          (pts[r.1 + 1]'(by omega) - pts[r.1]'(by omega)) *
            (wfBase k) ^ ((natFillAt pfx n i
              ((pts[r.1]'(by omega) + pts[r.1 + 1]'(by omega)) / 2) : ℝ) / (gridN k : ℝ) - 1)
        else 0 := by
  classical
  intro pts M pfx D
  have hpts := globalPts_props hnn
  have hpw : List.Pairwise (· < ·) pts := hpts.2.1
  have h0pts : ∀ (h : 0 < pts.length), pts[0]'h = 0 := hpts.2.2.1
  have hmem_pts : ∀ w ∈ insert (0 : ℝ) (arrivals.map Prod.snd).toFinset,
      ∃ q : Fin pts.length, pts[q.1] = w := hpts.2.2.2.1
  have hcov := isPrivateMinCover_iff.mp (chooseGridCover_spec hk pfx n hw hprice_lt)
  have hNpos : (0 : ℝ) < (gridN k : ℝ) := gridN_pos_real hk
  have hBpos : 0 < wfBase k := wfBase_pos hk
  let mid : Fin M → ℝ := fun r ↦ (pts[r.1]'(by omega) + pts[r.1 + 1]'(by omega)) / 2
  let Δ : Fin M → ℝ := fun r ↦ pts[r.1 + 1]'(by omega) - pts[r.1]'(by omega)
  have hΔ_pos : ∀ r : Fin M, 0 < Δ r := fun r ↦ by
    have := (List.pairwise_iff_getElem.mp hpw) r.1 (r.1 + 1) (by omega) (by omega) (by omega)
    dsimp [Δ]; linarith
  by_cases hDne : D.Nonempty
  · obtain ⟨j_any, hj_any⟩ := hDne
    let v_any : V := Classical.choose (hcov.2.2 j_any hj_any)
    let priv : Fin pfx.length → V := fun j ↦
      if h : j ∈ D then Classical.choose (hcov.2.2 j h) else v_any
    have hpriv_spec : ∀ j (hj : j ∈ D),
        priv j ∈ saturatedVerts k pfx n e ∧
        priv j ∈ (pfx[j.1]).1 ∧
        (∀ j' ∈ D, j' ≠ j → priv j ∉ (pfx[j'.1]).1) ∧
        (∀ j' : Fin pfx.length, priv j ∈ (pfx[j'.1]).1 → 0 < n.getD j'.1 0 →
          (pfx[j.1]).2 ≤ (pfx[j'.1]).2) := by
      intro j hj
      simp only [priv, hj, ↓reduceDIte]
      exact Classical.choose_spec (hcov.2.2 j hj)
    have hpriv_mem_e : ∀ j ∈ D, priv j ∈ e := fun j hj ↦
      (mem_saturatedVerts_iff.mp (hpriv_spec j hj).1).1
    have hpriv_inj : Set.InjOn priv D := by
      intro j₁ hj₁ j₂ hj₂ heq
      by_contra hne
      have hmem₂ := (hpriv_spec j₂ hj₂).2.1
      rw [← heq] at hmem₂
      exact (hpriv_spec j₁ hj₁).2.2.1 j₂ hj₂ (Ne.symm hne) hmem₂
    have hpriv_term : ∀ j ∈ D,
        (pfx[j.1]).2 =
          ∑ r : Fin M,
            if mid r ≤ maxDispWeight pfx D (priv j) then
              Δ r * (wfBase k) ^ ((natFillAt pfx n (priv j) (mid r) : ℝ) / (gridN k : ℝ) - 1)
            else 0 := by
      intro j hj
      have hspec := hpriv_spec j hj
      let inc := D.filter fun j' ↦ priv j ∈ (pfx[j'.1]).1
      have hinc_eq : inc = {j} := by
        ext j'
        simp only [inc, Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hj'D, hmem⟩
          by_contra hne
          exact hspec.2.2.1 j' hj'D hne hmem
        · rintro rfl
          exact ⟨hj, hspec.2.1⟩
      have hMi_eq : maxDispWeight pfx D (priv j) = (pfx[j.1]).2 := by
        have hne : inc.Nonempty := by rw [hinc_eq]; exact Finset.singleton_nonempty j
        simp only [maxDispWeight, inc, hne, ↓reduceDIte]
        have h1 : ∀ j' ∈ inc, (pfx[j'.1]).2 = (pfx[j.1]).2 := by
          intro j' hj'; rw [hinc_eq, Finset.mem_singleton] at hj'; subst hj'; rfl
        exact le_antisymm (Finset.sup'_le hne _ fun j' hj' ↦ (h1 j' hj').le)
          (Finset.le_sup' (f := fun j' : Fin pfx.length ↦ (pfx[j'.1]).2)
            (Finset.mem_filter.mpr ⟨hj, hspec.2.1⟩))
      rw [hMi_eq]
      obtain ⟨qj, hqj⟩ := hmem_pts (pfx[j.1]).2 (Finset.mem_insert_of_mem
        (List.mem_toFinset.mpr (List.mem_map.mpr ⟨pfx[j.1], hsub _ (List.getElem_mem j.2), rfl⟩)))
      have hfill_sat : ∀ r : Fin M, mid r ≤ (pfx[j.1]).2 →
          natFillAt pfx n (priv j) (mid r) = gridN k := by
        intro r hr
        have hsat : natVertexLoad pfx n (priv j) = gridN k :=
          (mem_saturatedVerts_iff.mp hspec.1).2
        rw [← hsat, natVertexLoad_eq_sum]
        unfold natFillAt
        refine Finset.sum_congr rfl fun j' _ ↦ ?_
        by_cases hmem : priv j ∈ (pfx[j'.1]).1
        · by_cases hnj' : n.getD j'.1 0 = 0
          · rw [hnj']; simp [hmem]
          · have hpos : 0 < n.getD j'.1 0 := Nat.pos_of_ne_zero hnj'
            have hle : mid r ≤ (pfx[j'.1]).2 := le_trans hr (hspec.2.2.2 j' hmem hpos)
            simp [hmem, hle]
        · simp [hmem]
      have hsum_one :
          (∑ r : Fin M,
              if mid r ≤ (pfx[j.1]).2 then
                Δ r * (wfBase k) ^ ((natFillAt pfx n (priv j) (mid r) : ℝ) / (gridN k : ℝ) - 1)
              else 0) =
            ∑ r : Fin M, if mid r ≤ (pfx[j.1]).2 then Δ r else 0 := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        by_cases hr : mid r ≤ (pfx[j.1]).2
        · simp only [hr, ↓reduceIte, hfill_sat r hr, div_self hNpos.ne', sub_self,
            Real.rpow_zero, mul_one]
        · simp [hr]
      rw [hsum_one, ← hqj]
      exact (sum_deltas_eq_pt hpw h0pts qj).symm
    have hsub_img : D.image priv ⊆ e := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨j, hj, rfl⟩
      exact hpriv_mem_e j hj
    calc ∑ j ∈ D, (pfx[j.1]).2
        = ∑ j ∈ D, ∑ r : Fin M,
            if mid r ≤ maxDispWeight pfx D (priv j) then
              Δ r * (wfBase k) ^ ((natFillAt pfx n (priv j) (mid r) : ℝ) / (gridN k : ℝ) - 1)
            else 0 := Finset.sum_congr rfl hpriv_term
      _ = ∑ i ∈ D.image priv, ∑ r : Fin M,
            if mid r ≤ maxDispWeight pfx D i then
              Δ r * (wfBase k) ^ ((natFillAt pfx n i (mid r) : ℝ) / (gridN k : ℝ) - 1)
            else 0 :=
          (Finset.sum_image (f := fun i ↦ ∑ r : Fin M,
            if mid r ≤ maxDispWeight pfx D i then
              Δ r * (wfBase k) ^ ((natFillAt pfx n i (mid r) : ℝ) / (gridN k : ℝ) - 1)
            else 0) (fun a ha b hb h ↦ hpriv_inj ha hb h)).symm
      _ ≤ ∑ i ∈ e, ∑ r : Fin M,
            if mid r ≤ maxDispWeight pfx D i then
              Δ r * (wfBase k) ^ ((natFillAt pfx n i (mid r) : ℝ) / (gridN k : ℝ) - 1)
            else 0 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_img fun i _ _ ↦
            Finset.sum_nonneg fun r _ ↦ by
              split_ifs
              · exact mul_nonneg (hΔ_pos r).le (Real.rpow_pos_of_pos hBpos _).le
              · exact le_rfl
  · have hDemp : D = ∅ := Finset.not_nonempty_iff_eq_empty.mp hDne
    have hzero : ∑ j ∈ D, (pfx[j.1]).2 = 0 := by rw [hDemp, Finset.sum_empty]
    rw [hzero]
    exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun r _ ↦ by
      split_ifs
      · exact mul_nonneg (hΔ_pos r).le (Real.rpow_pos_of_pos hBpos _).le
      · exact le_rfl

/-- High-water-mark primal-dual invariant on a prefix `pfx` of `arrivals` with current grid
multiplicities `n`. -/
private structure HwmDual (k : ℕ) (arrivals pfx : List (Finset V × ℝ)) (n : List ℕ) where
  u : ℕ → ℝ
  rev : V → Fin ((globalPts arrivals).length - 1) → ℝ
  hwm : V → Fin ((globalPts arrivals).length - 1) → ℕ
  hu_nn : ∀ idx, 0 ≤ u idx
  hrev_nn : ∀ i r, 0 ≤ rev i r
  hhwm_ge : ∀ i r,
    natFillAt pfx n i
      (((globalPts arrivals)[r.1]'(by omega) + (globalPts arrivals)[r.1 + 1]'(by omega)) / 2) ≤
      hwm i r
  hrev_ge : ∀ i r,
    (∑ m ∈ Finset.range (hwm i r),
      (1 / (gridN k : ℝ)) * (wfBase k) ^ ((m : ℝ) / (gridN k : ℝ) - 1)) ≤ rev i r
  hsum_le :
    (∑ idx ∈ Finset.range pfx.length, u idx) +
      (∑ i ∈ usedWeightedVerts arrivals, ∑ r : Fin ((globalPts arrivals).length - 1),
        ((globalPts arrivals)[r.1 + 1]'(by omega) - (globalPts arrivals)[r.1]'(by omega)) *
          rev i r) ≤
      ∑ j : Fin pfx.length, (pfx[j.1]).2 * ((n.getD j.1 0 : ℕ) : ℝ) / (gridN k : ℝ)

private theorem hwmDual_step {k : ℕ} (hk : 3 ≤ k) {arrivals hist : List (Finset V × ℝ)}
    (hnn : HasNonnegWeights arrivals) (e : Finset V) (w : ℝ) (hw : 0 < w)
    (hsub : ∀ p ∈ hist ++ [(e, w)], p ∈ arrivals) (n : List ℕ)
    (hprice_lt : weightedPrice k (hist ++ [(e, w)]) (encodeGrid k n) e w < w)
    (D0 : HwmDual k arrivals (hist ++ [(e, w)]) n) :
    ∃ D1 : HwmDual k arrivals (hist ++ [(e, w)]) (wfGridStep k (hist ++ [(e, w)]) n e w),
      (∀ i r, D0.hwm i r ≤ D1.hwm i r) := by
  let pts := globalPts arrivals
  let M := pts.length - 1
  let pfx := hist ++ [(e, w)]
  let n' := wfGridStep k pfx n e w
  let D := chooseGridCover k pfx n e w
  have hpts := globalPts_props hnn
  have hpts_pos : 0 < pts.length := List.length_pos_of_ne_nil hpts.1
  have hpw : List.Pairwise (· < ·) pts := hpts.2.1
  have h0pts : ∀ (h : 0 < pts.length), pts[0]'h = 0 := hpts.2.2.1
  have hmem_pts : ∀ w ∈ insert (0 : ℝ) (arrivals.map Prod.snd).toFinset,
      ∃ q : Fin pts.length, pts[q.1] = w := hpts.2.2.2.1
  have hno_pts : ∀ r : Fin M, ∀ p ∈ pfx,
      ¬ (pts[r.1]'(by omega) < p.2 ∧ p.2 < pts[r.1 + 1]'(by omega)) :=
    fun r p hp ↦ hpts.2.2.2.2 r p (hsub p hp)
  have hcov := isPrivateMinCover_iff.mp (chooseGridCover_spec hk pfx n hw hprice_lt)
  have hNpos : (0 : ℝ) < (gridN k : ℝ) := gridN_pos_real hk
  have hBpos : 0 < wfBase k := wfBase_pos hk
  have hpfx_len : pfx.length = hist.length + 1 := by simp [pfx]
  let mid : Fin M → ℝ := fun r ↦ (pts[r.1]'(by omega) + pts[r.1 + 1]'(by omega)) / 2
  let Δ : Fin M → ℝ := fun r ↦ pts[r.1 + 1]'(by omega) - pts[r.1]'(by omega)
  have hmid_pos : ∀ r : Fin M, 0 < mid r := fun r ↦ by
    have h1 : 0 ≤ pts[r.1]'(by omega) := by
      rw [← h0pts hpts_pos]
      rcases Nat.eq_zero_or_pos r.1 with hr0 | hrpos
      · simp [hr0]
      · exact ((List.pairwise_iff_getElem.mp hpw) 0 r.1 hpts_pos (by omega) hrpos).le
    have h2 : pts[r.1]'(by omega) < pts[r.1 + 1]'(by omega) :=
      (List.pairwise_iff_getElem.mp hpw) r.1 (r.1 + 1) (by omega) (by omega) (by omega)
    dsimp [mid]; linarith
  obtain ⟨qw, hqw⟩ := hmem_pts w (Finset.mem_insert_of_mem
    (List.mem_toFinset.mpr (List.mem_map.mpr ⟨(e, w), hsub (e, w) (by simp), rfl⟩)))
  have hprice_eq :
      weightedPrice k pfx (encodeGrid k n) e w =
        ∑ i ∈ e, ∑ r : Fin M,
          if mid r ≤ w then
            Δ r * (wfBase k) ^ ((natFillAt pfx n i (mid r) : ℝ) / (gridN k : ℝ) - 1)
          else 0 := by
    rw [weightedPrice_eq_global_sum k pfx (encodeGrid k n) e hpw qw.2 (h0pts hpts_pos) hqw hno_pts]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
    have hiff : mid r ≤ w ↔ r.1 < qw.1 := by rw [← hqw]; exact mid_le_iff_lt_idx hpw r
    rw [fillLevel_encodeGrid_eq]
    by_cases hr : r.1 < qw.1
    · simp only [hiff.mpr hr, hr, ↓reduceIte]; rfl
    · simp [show ¬ mid r ≤ w from fun h ↦ hr (hiff.mp h), hr]
  have hMi_lt_w : ∀ i, maxDispWeight pfx D i < w := by
    intro i
    dsimp [maxDispWeight]
    split_ifs with h
    · rw [Finset.sup'_lt_iff]
      intro j hj
      exact (hcov.1 j (Finset.mem_filter.mp hj).1).2
    · exact hw
  let u' : ℕ → ℝ := fun idx ↦
    if idx = hist.length then
      D0.u idx + (1 / (gridN k : ℝ)) * (w - weightedPrice k pfx (encodeGrid k n) e w)
    else D0.u idx
  let rev' : V → Fin M → ℝ := fun i r ↦
    if i ∈ e ∧ maxDispWeight pfx D i < mid r ∧ mid r ≤ w then
      D0.rev i r + (1 / (gridN k : ℝ)) *
        (wfBase k) ^ ((natFillAt pfx n i (mid r) : ℝ) / (gridN k : ℝ) - 1)
    else D0.rev i r
  let hwm' : V → Fin M → ℕ := fun i r ↦ max (D0.hwm i r) (natFillAt pfx n' i (mid r))
  have hrev'_ge : ∀ i r,
      (∑ m ∈ Finset.range (hwm' i r),
        (1 / (gridN k : ℝ)) * (wfBase k) ^ ((m : ℝ) / (gridN k : ℝ) - 1)) ≤ rev' i r := by
    intro i r
    have hstep_r :
        natFillAt pfx n' i (mid r) ≤
          natFillAt pfx n i (mid r) +
            if i ∈ e ∧ maxDispWeight pfx D i < mid r ∧ mid r ≤ w then 1 else 0 :=
      natFillAt_wfGridStep_le hk hist e w hw n hprice_lt i (hmid_pos r)
    have h0ge : natFillAt pfx n i (mid r) ≤ D0.hwm i r := D0.hhwm_ge i r
    by_cases hinc : i ∈ e ∧ maxDispWeight pfx D i < mid r ∧ mid r ≤ w
    · simp only [hinc, and_self, ↓reduceIte] at hstep_r
      simp only [rev', hinc, and_self, ↓reduceIte]
      by_cases hgrow : D0.hwm i r < natFillAt pfx n' i (mid r)
      · have heq_fill : natFillAt pfx n i (mid r) = D0.hwm i r := by omega
        have heq_hwm : hwm' i r = D0.hwm i r + 1 := by dsimp [hwm']; omega
        rw [heq_hwm, Finset.sum_range_succ, heq_fill]
        linarith [D0.hrev_ge i r]
      · have heq_hwm : hwm' i r = D0.hwm i r := max_eq_left (not_lt.mp hgrow)
        rw [heq_hwm]
        have hpos_inc : 0 ≤ (1 / (gridN k : ℝ)) *
            (wfBase k) ^ ((natFillAt pfx n i (mid r) : ℝ) / (gridN k : ℝ) - 1) :=
          mul_nonneg (by positivity) (Real.rpow_pos_of_pos hBpos _).le
        linarith [D0.hrev_ge i r]
    · simp only [hinc, ↓reduceIte, add_zero] at hstep_r
      simp only [rev', hinc, ↓reduceIte]
      have heq_hwm : hwm' i r = D0.hwm i r := max_eq_left (le_trans hstep_r h0ge)
      rw [heq_hwm]
      exact D0.hrev_ge i r
  have hΔu :
      (∑ idx ∈ Finset.range pfx.length, u' idx) - (∑ idx ∈ Finset.range pfx.length, D0.u idx) =
        (1 / (gridN k : ℝ)) * (w - weightedPrice k pfx (encodeGrid k n) e w) := by
    rw [← Finset.sum_sub_distrib]
    have hmem_last : hist.length ∈ Finset.range pfx.length := by
      rw [Finset.mem_range, hpfx_len]; omega
    rw [Finset.sum_eq_single hist.length]
    · simp [u']
    · intro idx _ hne; simp [u', hne]
    · intro hnot; exact (hnot hmem_last).elim
  have he_sub : e ⊆ usedWeightedVerts arrivals :=
    subset_usedWeightedVerts (hsub (e, w) (by simp))
  have hΔrev :
      (∑ i ∈ usedWeightedVerts arrivals, ∑ r : Fin M, Δ r * rev' i r) -
        (∑ i ∈ usedWeightedVerts arrivals, ∑ r : Fin M, Δ r * D0.rev i r) =
      (1 / (gridN k : ℝ)) *
        ∑ i ∈ e, ∑ r : Fin M,
          if maxDispWeight pfx D i < mid r ∧ mid r ≤ w then
            Δ r * (wfBase k) ^ ((natFillAt pfx n i (mid r) : ℝ) / (gridN k : ℝ) - 1)
          else 0 := by
    rw [← Finset.sum_sub_distrib]
    have hinner : ∀ i ∈ usedWeightedVerts arrivals,
        (∑ r : Fin M, Δ r * rev' i r) - (∑ r : Fin M, Δ r * D0.rev i r) =
          if i ∈ e then
            (1 / (gridN k : ℝ)) * ∑ r : Fin M,
              if maxDispWeight pfx D i < mid r ∧ mid r ≤ w then
                Δ r * (wfBase k) ^ ((natFillAt pfx n i (mid r) : ℝ) / (gridN k : ℝ) - 1)
              else 0
          else 0 := by
      intro i _
      rw [← Finset.sum_sub_distrib]
      by_cases hie : i ∈ e
      · simp only [hie, ↓reduceIte, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        dsimp only [rev']
        by_cases hcond : maxDispWeight pfx D i < mid r ∧ mid r ≤ w
        · simp only [hie, hcond, and_self, ↓reduceIte]; ring
        · simp only [hie, hcond, and_false, ↓reduceIte, sub_self, mul_zero]
      · simp only [hie, ↓reduceIte]
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        simp [rev', hie]
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter]
    have hfilt : (usedWeightedVerts arrivals).filter (· ∈ e) = e := by
      ext i; simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun hi ↦ he_sub hi
    rw [hfilt, ← Finset.mul_sum]
  have hsplit_price :
      weightedPrice k pfx (encodeGrid k n) e w =
        (∑ i ∈ e, ∑ r : Fin M,
          if mid r ≤ maxDispWeight pfx D i then
            Δ r * (wfBase k) ^ ((natFillAt pfx n i (mid r) : ℝ) / (gridN k : ℝ) - 1)
          else 0) +
        (∑ i ∈ e, ∑ r : Fin M,
          if maxDispWeight pfx D i < mid r ∧ mid r ≤ w then
            Δ r * (wfBase k) ^ ((natFillAt pfx n i (mid r) : ℝ) / (gridN k : ℝ) - 1)
          else 0) := by
    rw [hprice_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hlt := hMi_lt_w i
    by_cases h1 : mid r ≤ maxDispWeight pfx D i
    · have h2 : mid r ≤ w := le_trans h1 hlt.le
      simp only [h1, h2, not_lt.mpr h1, false_and, ↓reduceIte, add_zero]
    · have hgt : maxDispWeight pfx D i < mid r := not_le.mp h1
      by_cases h2 : mid r ≤ w
      · simp [h1, h2, hgt]
      · simp [h1, h2]
  have hpayoff := payoff_private_cover_le hk hnn e w hw hsub n hprice_lt
  have hΔALG := alg_wfGridStep_sub hk hist e w hw n hprice_lt
  have hΔdual_le :
      ((∑ idx ∈ Finset.range pfx.length, u' idx) - (∑ idx ∈ Finset.range pfx.length, D0.u idx)) +
        ((∑ i ∈ usedWeightedVerts arrivals, ∑ r : Fin M, Δ r * rev' i r) -
          (∑ i ∈ usedWeightedVerts arrivals, ∑ r : Fin M, Δ r * D0.rev i r)) ≤
      (∑ j : Fin pfx.length, (pfx[j.1]).2 * ((n'.getD j.1 0 : ℕ) : ℝ) / (gridN k : ℝ)) -
        (∑ j : Fin pfx.length, (pfx[j.1]).2 * ((n.getD j.1 0 : ℕ) : ℝ) / (gridN k : ℝ)) := by
    rw [hΔu, hΔrev, hΔALG, hsplit_price]
    set S₁ := ∑ i ∈ e, ∑ r : Fin M,
      if mid r ≤ maxDispWeight pfx D i then
        Δ r * (wfBase k) ^ ((natFillAt pfx n i (mid r) : ℝ) / (gridN k : ℝ) - 1)
      else 0
    set S₂ := ∑ i ∈ e, ∑ r : Fin M,
      if maxDispWeight pfx D i < mid r ∧ mid r ≤ w then
        Δ r * (wfBase k) ^ ((natFillAt pfx n i (mid r) : ℝ) / (gridN k : ℝ) - 1)
      else 0
    have h1 : (1 / (gridN k : ℝ)) * (w - (S₁ + S₂)) + (1 / (gridN k : ℝ)) * S₂ =
        (1 / (gridN k : ℝ)) * (w - S₁) := by ring
    rw [h1]
    have hpay : ∑ j ∈ D, (pfx[j.1]).2 ≤ S₁ := hpayoff
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  refine ⟨
    { u := u'
      rev := rev'
      hwm := hwm'
      hu_nn := fun idx ↦ by
        dsimp [u']
        split_ifs
        · have : 0 ≤ (1 / (gridN k : ℝ)) * (w - weightedPrice k pfx (encodeGrid k n) e w) :=
            mul_nonneg (by positivity) (by linarith)
          linarith [D0.hu_nn idx]
        · exact D0.hu_nn idx
      hrev_nn := fun i r ↦ by
        dsimp [rev']
        split_ifs
        · have : 0 ≤ (1 / (gridN k : ℝ)) *
              (wfBase k) ^ ((natFillAt pfx n i (mid r) : ℝ) / (gridN k : ℝ) - 1) :=
            mul_nonneg (by positivity) (Real.rpow_pos_of_pos hBpos _).le
          linarith [D0.hrev_nn i r]
        · exact D0.hrev_nn i r
      hhwm_ge := fun i r ↦ le_max_right _ _
      hrev_ge := hrev'_ge
      hsum_le := by linarith [D0.hsum_le, hΔdual_le] },
    fun i r ↦ le_max_left _ _⟩

private theorem hwmDual_loop {k : ℕ} (hk : 3 ≤ k) {arrivals hist : List (Finset V × ℝ)}
    (hnn : HasNonnegWeights arrivals) (e : Finset V) (w : ℝ) (hw : 0 < w)
    (hsub : ∀ p ∈ hist ++ [(e, w)], p ∈ arrivals) (fuel : ℕ) :
    ∀ (n : List ℕ), n.length = hist.length + 1 →
      (∀ i, natVertexLoad (hist ++ [(e, w)]) n i ≤ gridN k) →
      ∀ D0 : HwmDual k arrivals (hist ++ [(e, w)]) n,
        ∃ D1 : HwmDual k arrivals (hist ++ [(e, w)])
          (wfGridLoop k (hist ++ [(e, w)]) e w fuel n),
          (∀ i r, D0.hwm i r ≤ D1.hwm i r) := by
  induction fuel with
  | zero =>
    intro n _ _ D0
    rw [wfGridLoop_zero]
    exact ⟨D0, fun _ _ ↦ le_rfl⟩
  | succ fuel ih =>
    intro n hlen hfeas D0
    by_cases hlt : weightedPrice k (hist ++ [(e, w)]) (encodeGrid k n) e w < w
    · have hwf : wfGridLoop k (hist ++ [(e, w)]) e w (fuel + 1) n =
          wfGridLoop k (hist ++ [(e, w)]) e w fuel (wfGridStep k (hist ++ [(e, w)]) n e w) := by
        rw [wfGridLoop_succ]; simp [hlt]
      rw [hwf]
      have hinv := wfGridStep_invariants hk hist e w hw hlen hfeas hlt
      obtain ⟨D1, hmono1⟩ := hwmDual_step hk hnn e w hw hsub n hlt D0
      obtain ⟨D2, hmono2⟩ := ih (wfGridStep k (hist ++ [(e, w)]) n e w)
        (by simpa using hinv.1) hinv.2.2.2 D1
      exact ⟨D2, fun i r ↦ le_trans (hmono1 i r) (hmono2 i r)⟩
    · have hwf : wfGridLoop k (hist ++ [(e, w)]) e w (fuel + 1) n = n := by
        rw [wfGridLoop_succ]; simp [hlt]
      rw [hwf]
      exact ⟨D0, fun _ _ ↦ le_rfl⟩

private theorem exists_hwmDual_final {k : ℕ} (hk : 3 ≤ k) (arrivals : List (Finset V × ℝ))
    (hu : IsKUniform k (arrivals.map Prod.fst)) (hnn : HasNonnegWeights arrivals) :
    ∃ (n : List ℕ) (D : HwmDual k arrivals arrivals n),
      (weightedWaterFillingAlg V k).run arrivals = encodeGrid k n ∧
      n.length = arrivals.length ∧
      ∀ j : Fin arrivals.length,
        (arrivals[j.1]).2 ≤
          ∑ i ∈ (arrivals[j.1]).1,
            ∑ r : Fin ((globalPts arrivals).length - 1),
              if ((globalPts arrivals)[r.1]'(by omega) +
                    (globalPts arrivals)[r.1 + 1]'(by omega)) / 2 ≤ (arrivals[j.1]).2 then
                ((globalPts arrivals)[r.1 + 1]'(by omega) - (globalPts arrivals)[r.1]'(by omega)) *
                  (wfBase k) ^ ((D.hwm i r : ℝ) / (gridN k : ℝ) - 1)
              else 0 := by
  suffices ∀ (pfx : List (Finset V × ℝ)),
      (∀ p ∈ pfx, p ∈ arrivals) →
      IsKUniform k (pfx.map Prod.fst) →
      HasNonnegWeights pfx →
      ∃ (n : List ℕ) (D : HwmDual k arrivals pfx n),
        (weightedWaterFillingAlg V k).run pfx = encodeGrid k n ∧
        n.length = pfx.length ∧
        (∀ i, natVertexLoad pfx n i ≤ gridN k) ∧
        ∀ j : Fin pfx.length,
          (pfx[j.1]).2 ≤
            ∑ i ∈ (pfx[j.1]).1,
              ∑ r : Fin ((globalPts arrivals).length - 1),
                if ((globalPts arrivals)[r.1]'(by omega) +
                      (globalPts arrivals)[r.1 + 1]'(by omega)) / 2 ≤ (pfx[j.1]).2 then
                  ((globalPts arrivals)[r.1 + 1]'(by omega) -
                      (globalPts arrivals)[r.1]'(by omega)) *
                    (wfBase k) ^ ((D.hwm i r : ℝ) / (gridN k : ℝ) - 1)
                else 0 by
    obtain ⟨n, D, hrun, hlen, _, hcov⟩ := this arrivals (fun _ h ↦ h) hu hnn
    exact ⟨n, D, hrun, hlen, hcov⟩
  intro pfx
  induction pfx using List.reverseRecOn with
  | nil =>
    intro _ _ _
    refine ⟨[],
      { u := fun _ ↦ 0
        rev := fun _ _ ↦ 0
        hwm := fun _ _ ↦ 0
        hu_nn := fun _ ↦ le_rfl
        hrev_nn := fun _ _ ↦ le_rfl
        hhwm_ge := fun _ _ ↦ by simp [natFillAt]
        hrev_ge := fun _ _ ↦ by simp
        hsum_le := by simp },
      by rw [DetWeightedFreeDisposalAlg.run_nil, encodeGrid_nil], rfl,
      fun _ ↦ by rw [natVertexLoad_eq_sum]; simp, fun j ↦ Fin.elim0 j⟩
  | append_singleton hist a ih =>
    intro hsub hup hnn_p
    have hsub_hist : ∀ p ∈ hist, p ∈ arrivals := fun p hp ↦ hsub p (by simp [hp])
    have hu_hist : IsKUniform k (hist.map Prod.fst) := by
      rw [isKUniform_iff] at hup ⊢
      intro e he
      exact hup e (by simp [he])
    have hnn_hist : HasNonnegWeights hist := by
      rw [hasNonnegWeights_iff] at hnn_p ⊢
      intro p hp
      exact hnn_p p (by simp [hp])
    obtain ⟨n, D0, hrun, hlen, hfeas, hcov0⟩ := ih hsub_hist hu_hist hnn_hist
    have hk0 : 0 < k := by omega
    have ha_ne : a.1.Nonempty := by
      have ha_mem : a.1 ∈ (hist ++ [a]).map Prod.fst := by simp
      exact hup.nonempty_of_pos (by omega) ha_mem
    have ha_nn : 0 ≤ a.2 := (hasNonnegWeights_iff.mp hnn_p) a (by simp)
    have hfill_ext : ∀ i t, natFillAt (hist ++ [a]) (n ++ [0]) i t = natFillAt hist n i t := by
      intro i t
      unfold natFillAt
      let eFin : Fin (hist.length + 1) ≃ Fin (hist ++ [a]).length := finCongr (by simp)
      rw [← Equiv.sum_comp eFin, Fin.sum_univ_castSucc]
      have hlast : (if i ∈ ((hist ++ [a])[hist.length]'(by simp)).1 ∧
            t ≤ ((hist ++ [a])[hist.length]'(by simp)).2 then
            (n ++ [0]).getD hist.length 0 else 0) = 0 := by
        have hget : (n ++ [0]).getD hist.length 0 = 0 := by
          simp [List.getD_eq_getElem?_getD, hlen]
        rw [hget]; simp
      have hpre :
          (∑ j : Fin hist.length,
              if i ∈ ((hist ++ [a])[j.1]'(by simp [Nat.lt_succ_of_lt j.2])).1 ∧
                  t ≤ ((hist ++ [a])[j.1]'(by simp [Nat.lt_succ_of_lt j.2])).2 then
                (n ++ [0]).getD j.1 0 else 0) =
            ∑ j : Fin hist.length,
              if i ∈ (hist[j.1]).1 ∧ t ≤ (hist[j.1]).2 then n.getD j.1 0 else 0 := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have h1 : (hist ++ [a])[j.1]'(by simp [Nat.lt_succ_of_lt j.2]) = hist[j.1] :=
          List.getElem_append_left j.2
        have h2 : (n ++ [0]).getD j.1 0 = n.getD j.1 0 := by
          simp [List.getD_eq_getElem?_getD, hlen, j.2]
        rw [h1, h2]
      simp only [eFin, finCongr_apply, Fin.val_cast, Fin.val_castSucc, Fin.val_last]
      rw [hpre, hlast, add_zero]
    have hload_ext : ∀ i, natVertexLoad (hist ++ [a]) (n ++ [0]) i = natVertexLoad hist n i := by
      intro i
      rw [natVertexLoad_eq_sum, natVertexLoad_eq_sum]
      let eFin : Fin (hist.length + 1) ≃ Fin (hist ++ [a]).length := finCongr (by simp)
      rw [← Equiv.sum_comp eFin, Fin.sum_univ_castSucc]
      have hlast : (if i ∈ ((hist ++ [a])[hist.length]'(by simp)).1 then
            (n ++ [0]).getD hist.length 0 else 0) = 0 := by
        have hget : (n ++ [0]).getD hist.length 0 = 0 := by
          simp [List.getD_eq_getElem?_getD, hlen]
        rw [hget]; simp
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
    have halg_ext :
        (∑ j : Fin (hist ++ [a]).length,
            ((hist ++ [a])[j.1]).2 * (((n ++ [0]).getD j.1 0 : ℕ) : ℝ) / (gridN k : ℝ)) =
          ∑ j : Fin hist.length, (hist[j.1]).2 * ((n.getD j.1 0 : ℕ) : ℝ) / (gridN k : ℝ) := by
      let eFin : Fin (hist.length + 1) ≃ Fin (hist ++ [a]).length := finCongr (by simp)
      rw [← Equiv.sum_comp eFin, Fin.sum_univ_castSucc]
      have hlast : ((hist ++ [a])[hist.length]'(by simp)).2 *
            (((n ++ [0]).getD hist.length 0 : ℕ) : ℝ) / (gridN k : ℝ) = 0 := by
        have hget : (n ++ [0]).getD hist.length 0 = 0 := by
          simp [List.getD_eq_getElem?_getD, hlen]
        rw [hget]; simp
      have hpre :
          (∑ j : Fin hist.length,
              ((hist ++ [a])[j.1]'(by simp [Nat.lt_succ_of_lt j.2])).2 *
                (((n ++ [0]).getD j.1 0 : ℕ) : ℝ) / (gridN k : ℝ)) =
            ∑ j : Fin hist.length, (hist[j.1]).2 * ((n.getD j.1 0 : ℕ) : ℝ) / (gridN k : ℝ) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have h1 : (hist ++ [a])[j.1]'(by simp [Nat.lt_succ_of_lt j.2]) = hist[j.1] :=
          List.getElem_append_left j.2
        have h2 : (n ++ [0]).getD j.1 0 = n.getD j.1 0 := by
          simp [List.getD_eq_getElem?_getD, hlen, j.2]
        rw [h1, h2]
      simp only [eFin, finCongr_apply, Fin.val_cast, Fin.val_castSucc, Fin.val_last]
      rw [hpre, hlast, add_zero]
    let D_ext : HwmDual k arrivals (hist ++ [a]) (n ++ [0]) :=
      { u := fun idx ↦ if idx < hist.length then D0.u idx else 0
        rev := D0.rev
        hwm := D0.hwm
        hu_nn := fun idx ↦ by
          split_ifs
          · exact D0.hu_nn idx
          · exact le_rfl
        hrev_nn := D0.hrev_nn
        hhwm_ge := fun i r ↦ by rw [hfill_ext]; exact D0.hhwm_ge i r
        hrev_ge := D0.hrev_ge
        hsum_le := by
          rw [halg_ext]
          have hrange : (∑ idx ∈ Finset.range (hist ++ [a]).length,
              if idx < hist.length then D0.u idx else 0) =
              ∑ idx ∈ Finset.range hist.length, D0.u idx := by
            rw [List.length_append, List.length_singleton, Finset.sum_range_succ]
            have hpre_u :
                (∑ idx ∈ Finset.range hist.length, if idx < hist.length then D0.u idx else 0) =
                  ∑ idx ∈ Finset.range hist.length, D0.u idx :=
              Finset.sum_congr rfl fun idx hidx ↦ by simp [Finset.mem_range.mp hidx]
            rw [hpre_u]
            simp
          rw [hrange]
          exact D0.hsum_le }
    have hB1 : 1 < wfBase k := one_lt_wfBase hk
    have hpts := globalPts_props hnn
    have hpts_pos : 0 < (globalPts arrivals).length := List.length_pos_of_ne_nil hpts.1
    have hpw := hpts.2.1
    have h0pts := hpts.2.2.1
    have hmem_pts := hpts.2.2.2.1
    have hno_pts := hpts.2.2.2.2
    have hNpos : (0 : ℝ) < (gridN k : ℝ) := gridN_pos_real hk
    have hrun_step : (weightedWaterFillingAlg V k).run (hist ++ [a]) =
        (weightedWaterFillingAlg V k).step hist (encodeGrid k n) a := by
      rw [DetWeightedFreeDisposalAlg.run_append_singleton, hrun]
    by_cases haw : 0 < a.2
    · have hcond : 3 ≤ k ∧ 0 < a.2 ∧ a.1.Nonempty := ⟨hk, haw, ha_ne⟩
      rw [hrun_step, weightedWaterFillingAlg_step_eq]
      simp only [hcond, and_self, ↓reduceIte, decodeGrid_encodeGrid hk0]
      set n1 := wfGridLoop k (hist ++ [a]) a.1 a.2 (gridN k) (n ++ [0])
      have hloop := wfGridLoop_invariants hk hist a.1 ha_ne a.2 haw (gridN k) (n ++ [0])
        (by simp [hlen]) (fun i ↦ by rw [hload_ext i]; exact hfeas i)
      obtain ⟨D1, hmono⟩ := hwmDual_loop hk hnn a.1 a.2 haw hsub (gridN k) (n ++ [0])
        (by simp [hlen]) (fun i ↦ by rw [hload_ext i]; exact hfeas i) D_ext
      refine ⟨n1, D1, rfl, hloop.1, hloop.2.2.1, fun j ↦ ?_⟩
      by_cases hjlt : j.1 < hist.length
      · have heq_j : (hist ++ [a])[j.1] = hist[j.1] := List.getElem_append_left hjlt
        rw [heq_j]
        refine le_trans (hcov0 ⟨j.1, hjlt⟩)
          (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun r _ ↦ ?_)
        split_ifs
        · have hΔ_nn : 0 ≤ (globalPts arrivals)[r.1 + 1]'(by omega) -
              (globalPts arrivals)[r.1]'(by omega) := by
            have := (List.pairwise_iff_getElem.mp hpw) r.1 (r.1 + 1)
              (by omega) (by omega) (by omega)
            linarith
          refine mul_le_mul_of_nonneg_left ?_ hΔ_nn
          refine Real.rpow_le_rpow_of_exponent_le hB1.le ?_
          have hle : ((D0.hwm i r : ℕ) : ℝ) ≤ ((D1.hwm i r : ℕ) : ℝ) := by
            exact_mod_cast hmono i r
          have := div_le_div_of_nonneg_right hle hNpos.le
          linarith
        · exact le_rfl
      · have hj_eq : j.1 = hist.length := by have h := j.2; simp at h; omega
        have heq_j : (hist ++ [a])[j.1] = a := by simp [hj_eq]
        rw [heq_j]
        have hprice_ge : a.2 ≤ weightedPrice k (hist ++ [a]) (encodeGrid k n1) a.1 a.2 :=
          hloop.2.2.2 (by omega)
        obtain ⟨qa, hqa⟩ := hmem_pts a.2 (Finset.mem_insert_of_mem
          (List.mem_toFinset.mpr (List.mem_map.mpr ⟨a, hsub a (by simp), rfl⟩)))
        have hprice_global :
            weightedPrice k (hist ++ [a]) (encodeGrid k n1) a.1 a.2 =
              ∑ i ∈ a.1, ∑ r : Fin ((globalPts arrivals).length - 1),
                if ((globalPts arrivals)[r.1]'(by omega) +
                      (globalPts arrivals)[r.1 + 1]'(by omega)) / 2 ≤ a.2 then
                  ((globalPts arrivals)[r.1 + 1]'(by omega) -
                      (globalPts arrivals)[r.1]'(by omega)) *
                    (wfBase k) ^ ((natFillAt (hist ++ [a]) n1 i
                      (((globalPts arrivals)[r.1]'(by omega) +
                        (globalPts arrivals)[r.1 + 1]'(by omega)) / 2) : ℝ) / (gridN k : ℝ) - 1)
                else 0 := by
          rw [weightedPrice_eq_global_sum k (hist ++ [a]) (encodeGrid k n1) a.1 hpw qa.2
            (h0pts hpts_pos) hqa (fun r p hp ↦ hno_pts r p (hsub p hp))]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
          have hiff : ((globalPts arrivals)[r.1]'(by omega) +
                (globalPts arrivals)[r.1 + 1]'(by omega)) / 2 ≤ a.2 ↔ r.1 < qa.1 := by
            rw [← hqa]; exact mid_le_iff_lt_idx hpw r
          rw [fillLevel_encodeGrid_eq]
          by_cases hr : r.1 < qa.1
          · simp [hiff.mpr hr, hr]
          · simp [show ¬ ((globalPts arrivals)[r.1]'(by omega) +
                (globalPts arrivals)[r.1 + 1]'(by omega)) / 2 ≤ a.2 from fun h ↦ hr (hiff.mp h), hr]
        rw [hprice_global] at hprice_ge
        refine le_trans hprice_ge (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun r _ ↦ ?_)
        split_ifs
        · have hΔ_nn : 0 ≤ (globalPts arrivals)[r.1 + 1]'(by omega) -
              (globalPts arrivals)[r.1]'(by omega) := by
            have := (List.pairwise_iff_getElem.mp hpw) r.1 (r.1 + 1)
              (by omega) (by omega) (by omega)
            linarith
          refine mul_le_mul_of_nonneg_left ?_ hΔ_nn
          refine Real.rpow_le_rpow_of_exponent_le hB1.le ?_
          have hle : ((natFillAt (hist ++ [a]) n1 i
              (((globalPts arrivals)[r.1]'(by omega) +
                (globalPts arrivals)[r.1 + 1]'(by omega)) / 2) : ℕ) : ℝ) ≤
              ((D1.hwm i r : ℕ) : ℝ) := Nat.cast_le.mpr (D1.hhwm_ge i r)
          have := div_le_div_of_nonneg_right hle hNpos.le
          linarith
        · exact le_rfl
    · have ha0 : a.2 = 0 := le_antisymm (not_lt.mp haw) ha_nn
      have hcond : ¬ (3 ≤ k ∧ 0 < a.2 ∧ a.1.Nonempty) := fun h ↦ haw h.2.1
      rw [hrun_step, weightedWaterFillingAlg_step_eq]
      simp only [hcond, ↓reduceIte]
      refine ⟨n ++ [0], D_ext, encodeGrid_append_zero k n, by simp [hlen],
        fun i ↦ by rw [hload_ext i]; exact hfeas i, fun j ↦ ?_⟩
      by_cases hjlt : j.1 < hist.length
      · have heq_j : (hist ++ [a])[j.1] = hist[j.1] := List.getElem_append_left hjlt
        rw [heq_j]
        exact hcov0 ⟨j.1, hjlt⟩
      · have hj_eq : j.1 = hist.length := by have h := j.2; simp at h; omega
        have heq_j : (hist ++ [a])[j.1] = a := by simp [hj_eq]
        rw [heq_j, ha0]
        refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun r _ ↦ ?_
        split_ifs
        · have hΔ_nn : 0 ≤ (globalPts arrivals)[r.1 + 1]'(by omega) -
              (globalPts arrivals)[r.1]'(by omega) := by
            have := (List.pairwise_iff_getElem.mp hpw) r.1 (r.1 + 1)
              (by omega) (by omega) (by omega)
            linarith
          exact mul_nonneg hΔ_nn (Real.rpow_pos_of_pos (wfBase_pos hk) _).le
        · exact le_rfl

end PrimalDualAnalysis

/-- Exact non-asymptotic weighted competitive ratio of Algorithm 2 (`weightedWaterFillingAlg V k`)
for `k ≥ 3`: `(1 - 2 / k) * (1 - 1 / ln k) / (ln k + ln(ln k))`. -/
theorem weightedWaterFillingAlg_competitive_exact (V : Type*) [DecidableEq V] {k : ℕ}
    (hk : 3 ≤ k) :
    (weightedWaterFillingAlg V k).IsWeightedFracCompetitive k
      ((1 - 2 / (k : ℝ)) *
        ((1 - 1 / Real.log (k : ℝ)) / (Real.log (k : ℝ) + Real.log (Real.log (k : ℝ))))) := by
  rw [DetWeightedFreeDisposalAlg.isWeightedFracCompetitive_iff]
  refine ⟨weightedWaterFillingAlg_isValid V (by omega), fun arrivals hu hnn x hx ↦ ?_⟩
  rw [isFractionalMatching_iff] at hx
  obtain ⟨n, D, hrun, _, hcov⟩ := exists_hwmDual_final hk arrivals hu hnn
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hlog : 1 < Real.log (k : ℝ) := one_lt_log_of_three_le hk
  have hlogpos : 0 < Real.log (k : ℝ) := lt_trans zero_lt_one hlog
  have hLpos : 0 < Real.log (wfBase k) := lt_trans zero_lt_one (one_lt_log_wfBase hk)
  have hBpos : 0 < wfBase k := wfBase_pos hk
  have hpts := globalPts_props hnn
  have hpw := hpts.2.1
  have h0pts := hpts.2.2.1
  have hmem_pts := hpts.2.2.2.1
  set pts := globalPts arrivals
  set M := pts.length - 1
  let Δ : Fin M → ℝ := fun r ↦ pts[r.1 + 1]'(by omega) - pts[r.1]'(by omega)
  let mid : Fin M → ℝ := fun r ↦ (pts[r.1]'(by omega) + pts[r.1 + 1]'(by omega)) / 2
  have hΔ_nn : ∀ r : Fin M, 0 ≤ Δ r := fun r ↦ by
    have := (List.pairwise_iff_getElem.mp hpw) r.1 (r.1 + 1) (by omega) (by omega) (by omega)
    dsimp [Δ]; linarith
  let R : V → ℝ := fun i ↦ ∑ r : Fin M, Δ r * D.rev i r
  have hR_nn : ∀ i, 0 ≤ R i := fun i ↦
    Finset.sum_nonneg fun r _ ↦ mul_nonneg (hΔ_nn r) (D.hrev_nn i r)
  set c := (1 - 2 / (k : ℝ)) *
    ((1 - 1 / Real.log (k : ℝ)) / (Real.log (k : ℝ) + Real.log (Real.log (k : ℝ))))
  have hedge_ge : ∀ j : Fin arrivals.length,
      c * (arrivals[j.1]).2 ≤ D.u j.1 + ∑ i ∈ (arrivals[j.1]).1, R i := by
    intro j
    set w := (arrivals[j.1]).2
    set e := (arrivals[j.1]).1
    have hw_nn : 0 ≤ w := (hasNonnegWeights_iff.mp hnn) _ (List.getElem_mem j.2)
    have hcard_eq : (e.card : ℝ) = (k : ℝ) := by
      have hmem : e ∈ arrivals.map Prod.fst :=
        List.mem_map.mpr ⟨arrivals[j.1], List.getElem_mem j.2, rfl⟩
      exact_mod_cast (isKUniform_iff.mp hu) e hmem
    obtain ⟨qj, hqj⟩ := hmem_pts w (Finset.mem_insert_of_mem
      (List.mem_toFinset.mpr (List.mem_map.mpr ⟨arrivals[j.1], List.getElem_mem j.2, rfl⟩)))
    have hsum_Δ : (∑ r : Fin M, if mid r ≤ w then Δ r else 0) = w := by
      rw [← hqj]
      exact sum_deltas_eq_pt hpw h0pts qj
    have hmul_w : w * (wfBase k) ^ (-1 : ℝ) =
        ∑ r : Fin M, if mid r ≤ w then Δ r * (wfBase k) ^ (-1 : ℝ) else 0 := by
      conv_lhs => rw [← hsum_Δ]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      split_ifs <;> ring
    have hrev_lower :
        (wfBase k) ^ (-(1 : ℝ) / (gridN k : ℝ)) *
          (w * (1 - 1 / Real.log (k : ℝ)) / Real.log (wfBase k)) ≤ ∑ i ∈ e, R i := by
      have h1 : ∀ i ∈ e,
          (∑ r : Fin M, if mid r ≤ w then
            Δ r * ((wfBase k) ^ (-(1 : ℝ) / (gridN k : ℝ)) *
              (((wfBase k) ^ ((D.hwm i r : ℝ) / (gridN k : ℝ) - 1) - (wfBase k) ^ (-1 : ℝ)) /
                Real.log (wfBase k)))
            else 0) ≤ R i := by
        intro i _
        refine Finset.sum_le_sum fun r _ ↦ ?_
        split_ifs
        · exact mul_le_mul_of_nonneg_left
            (le_trans (geom_step_sum_ge hk (D.hwm i r)) (D.hrev_ge i r)) (hΔ_nn r)
        · exact mul_nonneg (hΔ_nn r) (D.hrev_nn i r)
      have hsum_le := Finset.sum_le_sum h1
      have hrewrite :
          (∑ i ∈ e, ∑ r : Fin M, if mid r ≤ w then
            Δ r * ((wfBase k) ^ (-(1 : ℝ) / (gridN k : ℝ)) *
              (((wfBase k) ^ ((D.hwm i r : ℝ) / (gridN k : ℝ) - 1) - (wfBase k) ^ (-1 : ℝ)) /
                Real.log (wfBase k)))
            else 0) =
          (wfBase k) ^ (-(1 : ℝ) / (gridN k : ℝ)) *
            (((∑ i ∈ e, ∑ r : Fin M, if mid r ≤ w then
                Δ r * (wfBase k) ^ ((D.hwm i r : ℝ) / (gridN k : ℝ) - 1) else 0) -
              (e.card : ℝ) * w * (wfBase k) ^ (-1 : ℝ)) / Real.log (wfBase k)) := by
        have hinner : ∀ i ∈ e,
            (∑ r : Fin M, if mid r ≤ w then
              Δ r * ((wfBase k) ^ (-(1 : ℝ) / (gridN k : ℝ)) *
                (((wfBase k) ^ ((D.hwm i r : ℝ) / (gridN k : ℝ) - 1) - (wfBase k) ^ (-1 : ℝ)) /
                  Real.log (wfBase k)))
              else 0) =
            (wfBase k) ^ (-(1 : ℝ) / (gridN k : ℝ)) / Real.log (wfBase k) *
              ((∑ r : Fin M, if mid r ≤ w then
                  Δ r * (wfBase k) ^ ((D.hwm i r : ℝ) / (gridN k : ℝ) - 1) else 0) -
                w * (wfBase k) ^ (-1 : ℝ)) := by
          intro i _
          rw [hmul_w, ← Finset.sum_sub_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          split_ifs <;> ring
        rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum, Finset.sum_sub_distrib,
          Finset.sum_const, nsmul_eq_mul]
        ring
      rw [hrewrite] at hsum_le
      have hcard_inv : (e.card : ℝ) * w * (wfBase k) ^ (-1 : ℝ) = w / Real.log (k : ℝ) := by
        rw [hcard_eq, Real.rpow_neg_one, wfBase_eq]
        field_simp [hkpos.ne', hlogpos.ne']
      have hcov_j := hcov j
      have hnum_ge : w * (1 - 1 / Real.log (k : ℝ)) ≤
          (∑ i ∈ e, ∑ r : Fin M, if mid r ≤ w then
            Δ r * (wfBase k) ^ ((D.hwm i r : ℝ) / (gridN k : ℝ) - 1) else 0) -
          (e.card : ℝ) * w * (wfBase k) ^ (-1 : ℝ) := by
        rw [hcard_inv]
        have : w * (1 - 1 / Real.log (k : ℝ)) = w - w / Real.log (k : ℝ) := by ring
        linarith
      have hfac_pos : 0 ≤ (wfBase k) ^ (-(1 : ℝ) / (gridN k : ℝ)) :=
        (Real.rpow_pos_of_pos hBpos _).le
      calc (wfBase k) ^ (-(1 : ℝ) / (gridN k : ℝ)) *
            (w * (1 - 1 / Real.log (k : ℝ)) / Real.log (wfBase k))
          ≤ (wfBase k) ^ (-(1 : ℝ) / (gridN k : ℝ)) *
              (((∑ i ∈ e, ∑ r : Fin M, if mid r ≤ w then
                  Δ r * (wfBase k) ^ ((D.hwm i r : ℝ) / (gridN k : ℝ) - 1) else 0) -
                (e.card : ℝ) * w * (wfBase k) ^ (-1 : ℝ)) / Real.log (wfBase k)) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hnum_ge hLpos.le) hfac_pos
        _ ≤ ∑ i ∈ e, R i := hsum_le
    have hfactor : c * w ≤
        (wfBase k) ^ (-(1 : ℝ) / (gridN k : ℝ)) *
          (w * (1 - 1 / Real.log (k : ℝ)) / Real.log (wfBase k)) := by
      dsimp [c]
      rw [log_wfBase hk]
      have h1 : 0 ≤ w * (1 - 1 / Real.log (k : ℝ)) /
          (Real.log (k : ℝ) + Real.log (Real.log (k : ℝ))) := by
        have h1m : 0 ≤ 1 - 1 / Real.log (k : ℝ) := by
          have : 1 / Real.log (k : ℝ) ≤ 1 := (div_le_one hlogpos).mpr hlog.le
          linarith
        have hden : 0 < Real.log (k : ℝ) + Real.log (Real.log (k : ℝ)) := by
          have := Real.log_pos hlog; linarith
        positivity
      have h2 := mul_le_mul_of_nonneg_right (rpow_neg_inv_gridN_ge hk) h1
      linarith [show (1 - 2 / (k : ℝ)) *
          ((1 - 1 / Real.log (k : ℝ)) / (Real.log (k : ℝ) + Real.log (Real.log (k : ℝ)))) * w =
        (1 - 2 / (k : ℝ)) *
          (w * (1 - 1 / Real.log (k : ℝ)) /
            (Real.log (k : ℝ) + Real.log (Real.log (k : ℝ)))) by ring]
    linarith [D.hu_nn j.1]
  have hx_bounds : ∀ j : Fin arrivals.length, 0 ≤ x j ∧ x j ≤ 1 := fun j ↦
    hx.1 ⟨j.1, by simp [j.2]⟩
  have hx_load : ∀ v : V,
      (∑ j : Fin arrivals.length, if v ∈ (arrivals[j.1]).1 then x j else 0) ≤ 1 := by
    intro v
    have hv := hx.2 v
    let eFin : Fin (arrivals.map Prod.fst).length ≃ Fin arrivals.length :=
      finCongr (List.length_map _)
    rw [← Equiv.sum_comp eFin.symm] at hv
    have hsum :
        (∑ j : Fin arrivals.length,
            if v ∈ (arrivals.map Prod.fst)[(eFin.symm j).1] then
              x ⟨(eFin.symm j).1, by simpa using (eFin.symm j).2⟩
            else 0) =
          ∑ j : Fin arrivals.length, if v ∈ (arrivals[j.1]).1 then x j else 0 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hget : (arrivals.map Prod.fst)[(eFin.symm j).1] = (arrivals[j.1]).1 := by simp [eFin]
      have hval :
          (⟨(eFin.symm j).1, by simpa using (eFin.symm j).2⟩ : Fin arrivals.length) = j := by
        ext; rfl
      rw [hget, hval]
    linarith
  have halg_eq :
      (∑ j : Fin arrivals.length, (arrivals[j.1]).2 * ((n.getD j.1 0 : ℕ) : ℝ) / (gridN k : ℝ)) =
        (weightedWaterFillingAlg V k).totalWeightedVal arrivals := by
    rw [DetWeightedFreeDisposalAlg.totalWeightedVal_eq, weightedFracMatchingVal_eq_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [DetWeightedFreeDisposalAlg.runVec_apply, hrun, getD_encodeGrid]
    ring
  calc c * weightedFracMatchingVal arrivals x
      = ∑ j : Fin arrivals.length, x j * (c * (arrivals[j.1]).2) := by
        rw [weightedFracMatchingVal_eq_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
    _ ≤ ∑ j : Fin arrivals.length, x j * (D.u j.1 + ∑ i ∈ (arrivals[j.1]).1, R i) :=
        Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (hedge_ge j) (hx_bounds j).1
    _ = (∑ j : Fin arrivals.length, x j * D.u j.1) +
          (∑ j : Fin arrivals.length, ∑ i ∈ (arrivals[j.1]).1, x j * R i) := by
        simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ (∑ idx ∈ Finset.range arrivals.length, D.u idx) +
          (∑ i ∈ usedWeightedVerts arrivals, R i) := by
        refine add_le_add ?_ ?_
        · have h1 : (∑ j : Fin arrivals.length, x j * D.u j.1) ≤
              ∑ j : Fin arrivals.length, D.u j.1 := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            calc x j * D.u j.1 ≤ 1 * D.u j.1 :=
                  mul_le_mul_of_nonneg_right (hx_bounds j).2 (D.hu_nn j.1)
              _ = D.u j.1 := one_mul _
          have h2 : (∑ j : Fin arrivals.length, D.u j.1) =
              ∑ idx ∈ Finset.range arrivals.length, D.u idx := by
            rw [Fin.sum_univ_eq_sum_range]
          linarith
        · have hswap :
              (∑ j : Fin arrivals.length, ∑ i ∈ (arrivals[j.1]).1, x j * R i) =
                ∑ i ∈ usedWeightedVerts arrivals,
                  R i *
                    (∑ j : Fin arrivals.length, if i ∈ (arrivals[j.1]).1 then x j else 0) := by
            have h1 : ∀ j : Fin arrivals.length,
                (∑ i ∈ (arrivals[j.1]).1, x j * R i) =
                  ∑ i ∈ usedWeightedVerts arrivals,
                    if i ∈ (arrivals[j.1]).1 then R i * x j else 0 := by
              intro j
              rw [← Finset.sum_filter]
              have hfilt : (usedWeightedVerts arrivals).filter (· ∈ (arrivals[j.1]).1) =
                  (arrivals[j.1]).1 := by
                ext i
                simp only [Finset.mem_filter, and_iff_right_iff_imp]
                exact fun hi ↦ subset_usedWeightedVerts (List.getElem_mem j.2) hi
              rw [hfilt]
              exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
            simp_rw [h1]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            split_ifs <;> ring
          rw [hswap]
          refine Finset.sum_le_sum fun i _ ↦ ?_
          calc R i * (∑ j : Fin arrivals.length, if i ∈ (arrivals[j.1]).1 then x j else 0)
              ≤ R i * 1 := mul_le_mul_of_nonneg_left (hx_load i) (hR_nn i)
            _ = R i := mul_one _
    _ ≤ (weightedWaterFillingAlg V k).totalWeightedVal arrivals := by
        rw [← halg_eq]
        exact D.hsum_le

end Papers.arxiv_2402_08775
