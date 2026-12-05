module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timothy M. Chan, Qizheng He, Jie Xue,
   "Enclosing Points with Geometric Objects", arXiv:2402.17322,
   https://arxiv.org/abs/2402.17322. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Papers.arxiv_2402_17322.CurveWinding
public import Papers.arxiv_2402_17322.LineArrangementFaces

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Complex.Arg
import Mathlib.Analysis.Convex.Segment
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Complex.PlaneSeparation.Basic
import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.Basic
import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.Reparam
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Basic
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Gluing

/-!
# Disjoint Polygonal Feelers and Conformal Inversion

This module constructs pairwise disjoint simple `PlanarCurve` feelers inside the outer face
`U := (TauCeti.filledHull K)ᶜ` of a compact set `K ⊆ ℂ`, connecting a finite family of regular
boundary normal tips to distinct points on a small circle `sphere z₀ ε ⊆ U`, together with the
conformal inversion `z ↦ (z - z₀)⁻¹` mapping `ℂ \ closedBall z₀ ε` into `ball 0 (1 / ε)`:

- `exists_simple_polyCurve_in_open_connected`: any two distinct points in an open connected subset
  `U ⊆ ℂ` are joined by a simple piecewise-linear `PlanarCurve` inside `U`.
- `exists_disjoint_feelers_with_normal_tips`: inductive `TauCeti.janiszewski` construction of
  pairwise disjoint feelers with exact straight normal initial segments landing at distinct angles
  on `sphere z₀ ε`.
- `PlanarCurve.invert`: orientation-preserving conformal inversion `z ↦ (z - z₀)⁻¹` of a
  `PlanarCurve` avoiding `z₀`, with derivative and circle-mapping formulas.
-/

public section

namespace Papers.arxiv_2402_17322

open Bornology Complex Filter MeasureTheory Metric Set Topology
open TauCeti

/-! ### Simple polygonal curves in open connected planar domains -/

section PolygonalPaths

private def IsPolyChainIn (U : Set ℂ) (a b : ℂ) (vs : List ℂ) : Prop :=
  2 ≤ vs.length ∧
  (∀ h0 : 0 < vs.length, vs[0]'h0 = a) ∧
  (∀ hl : vs.length - 1 < vs.length, vs[vs.length - 1]'hl = b) ∧
  ∀ i (hi : i + 1 < vs.length), segment ℝ (vs[i]'(by omega)) (vs[i + 1]'hi) ⊆ U

private theorem exists_polyChainIn_of_open_connected {U : Set ℂ} (hU_open : IsOpen U)
    (hU_conn : IsConnected U) {a b : ℂ} (ha : a ∈ U) (hb : b ∈ U) :
    ∃ vs : List ℂ, IsPolyChainIn U a b vs := by
  let S : Set ℂ := {w ∈ U | ∃ vs : List ℂ, IsPolyChainIn U a w vs}
  have haS : a ∈ S := by
    refine ⟨ha, [a, a], by simp, fun _ ↦ rfl, fun _ ↦ rfl, fun i hi ↦ ?_⟩
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0
    simpa [segment_same] using ha
  have hS_open : IsOpen S := by
    rw [Metric.isOpen_iff]
    intro w ⟨hwU, vs, hlen, h0, hl, hseg⟩
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hU_open w hwU
    refine ⟨r, hr_pos, fun w' hw' ↦ ⟨hr_sub hw', vs ++ [w'], by simp; omega, ?_, ?_, ?_⟩⟩
    · intro _
      rw [List.getElem_append_left (by omega)]
      exact h0 (by omega)
    · intro _
      rw [List.getElem_append_right (by simp)]
      simp
    · intro i hi
      simp only [List.length_append, List.length_singleton] at hi
      by_cases hi1 : i + 1 < vs.length
      · rw [List.getElem_append_left (by omega), List.getElem_append_left hi1]
        exact hseg i hi1
      · have hieq : i = vs.length - 1 := by omega
        rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
        simp only [show i + 1 - vs.length = 0 by omega, List.getElem_singleton]
        have hwi : vs[i]'(by omega) = w := by simpa [hieq] using hl (by omega)
        rw [hwi]
        exact (convex_ball w r).segment_subset (mem_ball_self hr_pos) hw' |>.trans hr_sub
  have hUS_open : IsOpen (U \ S) := by
    rw [Metric.isOpen_iff]
    intro w ⟨hwU, hwNotS⟩
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hU_open w hwU
    refine ⟨r, hr_pos, fun w' hw' ↦ ⟨hr_sub hw', fun ⟨_, vs, hlen, h0, hl, hseg⟩ ↦ hwNotS ?_⟩⟩
    refine ⟨hwU, vs ++ [w], by simp; omega, ?_, ?_, ?_⟩
    · intro _
      rw [List.getElem_append_left (by omega)]
      exact h0 (by omega)
    · intro _
      rw [List.getElem_append_right (by simp)]
      simp
    · intro i hi
      simp only [List.length_append, List.length_singleton] at hi
      by_cases hi1 : i + 1 < vs.length
      · rw [List.getElem_append_left (by omega), List.getElem_append_left hi1]
        exact hseg i hi1
      · have hieq : i = vs.length - 1 := by omega
        rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
        simp only [show i + 1 - vs.length = 0 by omega, List.getElem_singleton]
        have hwi : vs[i]'(by omega) = w' := by simpa [hieq] using hl (by omega)
        rw [hwi]
        exact (convex_ball w r).segment_subset hw' (mem_ball_self hr_pos) |>.trans hr_sub
  have hU_sub : U ⊆ S := by
    have hdisj : Disjoint S (U \ S) := disjoint_sdiff_self_right
    have hunion : U ⊆ S ∪ (U \ S) := fun x hx ↦ by
      by_cases h : x ∈ S
      · exact Or.inl h
      · exact Or.inr ⟨hx, h⟩
    have hnot : ¬ (U ∩ (U \ S)).Nonempty := fun hne ↦ by
      have hne1 : (U ∩ S).Nonempty := ⟨a, ha, haS⟩
      have := hU_conn.isPreconnected S (U \ S) hS_open hUS_open hunion hne1 hne
      obtain ⟨x, -, hxS, -, hxNotS⟩ := this
      exact hxNotS hxS
    intro x hx
    by_contra hnotS
    exact hnot ⟨x, hx, hx, hnotS⟩
  exact (hU_sub hb).2

private noncomputable def segCurve (p q : ℂ) (hne : p ≠ q) : PlanarCurve where
  gamma t := p + t • (q - p)
  ac := TauCeti.absolutelyContinuousOnInterval_add_smul p (q - p) 0 1
  inj := by
    intro t₁ _ t₂ _ h
    have h1 : (t₁ - t₂) • (q - p) = 0 := by
      rw [sub_smul, add_left_cancel h, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp h1).resolve_right (sub_ne_zero.mpr hne.symm))

private theorem segCurve_gamma (p q : ℂ) (hne : p ≠ q) (t : ℝ) :
    (segCurve p q hne).gamma t = p + t • (q - p) := by
  rfl

private theorem segCurve_toSet (p q : ℂ) (hne : p ≠ q) :
    (segCurve p q hne).toSet = segment ℝ p q := by
  rw [PlanarCurve.toSet_eq, segment_eq_image']
  rfl

private theorem seg_inter_adj_subset {p q r x : ℂ} (hx1 : x ∈ segment ℝ p q)
    (hx2 : x ∈ segment ℝ q r) (hxq : x ≠ q) :
    segment ℝ p r ⊆ segment ℝ p q ∨ segment ℝ p r ⊆ segment ℝ q r := by
  rw [segment_symm, segment_eq_image'] at hx1
  rw [segment_eq_image'] at hx2
  obtain ⟨t₁, ht₁, h1⟩ := hx1
  obtain ⟨t₂, ht₂, h2⟩ := hx2
  have ht₁_pos : 0 < t₁ := by
    by_contra h
    have ht0 : t₁ = 0 := le_antisymm (le_of_not_gt h) ht₁.1
    dsimp only at h1
    rw [ht0, zero_smul, add_zero] at h1
    exact hxq h1.symm
  have ht₂_pos : 0 < t₂ := by
    by_contra h
    have ht0 : t₂ = 0 := le_antisymm (le_of_not_gt h) ht₂.1
    dsimp only at h2
    rw [ht0, zero_smul, add_zero] at h2
    exact hxq h2.symm
  have heq : t₁ • (p - q) = t₂ • (r - q) := by
    dsimp only at h1 h2
    exact add_left_cancel (h1.trans h2.symm)
  rcases le_total t₁ t₂ with hle | hle
  · left
    have hr_mem : r ∈ segment ℝ p q := by
      rw [segment_symm, segment_eq_image']
      refine ⟨t₁ / t₂, ⟨div_nonneg ht₁_pos.le ht₂_pos.le, (div_le_one ht₂_pos).mpr hle⟩, ?_⟩
      dsimp only
      rw [div_eq_inv_mul, mul_smul, heq, inv_smul_smul₀ ht₂_pos.ne']
      abel
    exact (convex_segment p q).segment_subset (left_mem_segment ℝ p q) hr_mem
  · right
    have hp_mem : p ∈ segment ℝ q r := by
      rw [segment_eq_image']
      refine ⟨t₂ / t₁, ⟨div_nonneg ht₂_pos.le ht₁_pos.le, (div_le_one ht₁_pos).mpr hle⟩, ?_⟩
      dsimp only
      rw [div_eq_inv_mul, mul_smul, ← heq, inv_smul_smul₀ ht₁_pos.ne']
      abel
    exact (convex_segment q r).segment_subset hp_mem (right_mem_segment ℝ q r)

/-- Rescale a nonempty chain of `PlanarCurve`s from `[0, L.length]` to `[0, 1]`. -/
noncomputable def rescaleCurveChain (L : List PlanarCurve) (hLne : L ≠ []) (hch : IsCurveChain L)
    (hinj : Set.InjOn (concatCurve L) (Set.Icc 0 (L.length : ℝ))) : PlanarCurve where
  gamma t := concatCurve L (t * (L.length : ℝ))
  ac := by
    have hLpos : (0 : ℝ) < (L.length : ℝ) := by
      exact_mod_cast List.length_pos_of_ne_nil hLne
    have hθ : AbsolutelyContinuousOnInterval (fun t : ℝ ↦ t * (L.length : ℝ)) 0 1 := by
      have heq : (fun t : ℝ ↦ t * (L.length : ℝ)) = fun t ↦ (0 : ℝ) + t • (L.length : ℝ) := by
        ext t; simp
      rw [heq]
      exact TauCeti.absolutelyContinuousOnInterval_add_smul 0 (L.length : ℝ) 0 1
    refine (ac_concatCurve hch).comp_monotoneOn hθ
      (fun a _ b _ hab ↦ mul_le_mul_of_nonneg_right hab hLpos.le) fun t ht ↦ ?_
    rw [Set.uIcc_of_le (zero_le_one' ℝ)] at ht
    rw [Set.uIcc_of_le hLpos.le]
    exact ⟨mul_nonneg ht.1 hLpos.le, by nlinarith [ht.2]⟩
  inj := by
    have hLpos : (0 : ℝ) < (L.length : ℝ) := by
      exact_mod_cast List.length_pos_of_ne_nil hLne
    intro t₁ ht₁ t₂ ht₂ heq
    have h1 : t₁ * (L.length : ℝ) ∈ Set.Icc 0 (L.length : ℝ) :=
      ⟨mul_nonneg ht₁.1 hLpos.le, by nlinarith [ht₁.2]⟩
    have h2 : t₂ * (L.length : ℝ) ∈ Set.Icc 0 (L.length : ℝ) :=
      ⟨mul_nonneg ht₂.1 hLpos.le, by nlinarith [ht₂.2]⟩
    exact mul_right_cancel₀ hLpos.ne' (hinj h1 h2 heq)

theorem rescaleCurveChain_gamma (L : List PlanarCurve) (hLne : L ≠ []) (hch : IsCurveChain L)
    (hinj : Set.InjOn (concatCurve L) (Set.Icc 0 (L.length : ℝ))) (t : ℝ) :
    (rescaleCurveChain L hLne hch hinj).gamma t = concatCurve L (t * (L.length : ℝ)) := by
  rfl

theorem rescaleCurveChain_toSet (L : List PlanarCurve) (hLne : L ≠ []) (hch : IsCurveChain L)
    (hinj : Set.InjOn (concatCurve L) (Set.Icc 0 (L.length : ℝ))) :
    (rescaleCurveChain L hLne hch hinj).toSet = ⋃ c ∈ L, c.toSet := by
  have hLpos : (0 : ℝ) < (L.length : ℝ) := by exact_mod_cast List.length_pos_of_ne_nil hLne
  rw [PlanarCurve.toSet_eq, ← image_concatCurve hch hLne,
    Set.uIcc_of_le (Nat.cast_nonneg L.length)]
  ext z
  simp only [Set.mem_image, rescaleCurveChain_gamma]
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t * (L.length : ℝ), ⟨mul_nonneg ht.1 hLpos.le, by nlinarith [ht.2]⟩, rfl⟩
  · rintro ⟨s, hs, rfl⟩
    refine ⟨s / (L.length : ℝ), ⟨div_nonneg hs.1 hLpos.le, (div_le_one hLpos).mpr hs.2⟩, ?_⟩
    rw [div_mul_cancel₀ _ hLpos.ne']

/-- Any two distinct points in an open connected subset `U ⊆ ℂ` are joined by a simple
piecewise-linear `PlanarCurve` contained in `U`. -/
theorem exists_simple_polyCurve_in_open_connected {U : Set ℂ} (hU_open : IsOpen U)
    (hU_conn : IsConnected U) {a b : ℂ} (ha : a ∈ U) (hb : b ∈ U) (hab : a ≠ b) :
    ∃ c : PlanarCurve, c.gamma 0 = a ∧ c.gamma 1 = b ∧ c.toSet ⊆ U := by
  classical
  have hex : ∃ n : ℕ, ∃ vs : List ℂ, vs.length = n ∧ IsPolyChainIn U a b vs := by
    obtain ⟨vs, hvs⟩ := exists_polyChainIn_of_open_connected hU_open hU_conn ha hb
    exact ⟨vs.length, vs, rfl, hvs⟩
  let m := Nat.find hex
  obtain ⟨vs, hlen_m, hlen2, h0, hl, hseg⟩ := Nat.find_spec hex
  have hmin : ∀ ws : List ℂ, IsPolyChainIn U a b ws → m ≤ ws.length := fun ws hws ↦
    Nat.find_min' hex ⟨ws, rfl, hws⟩
  have hnd : vs.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro p q hpq
    by_contra hne
    wlog hlt : p.1 < q.1 generalizing p q
    · exact this (p := q) (q := p) hpq.symm (Ne.symm hne) (by omega)
    let ws := vs.take (p.1 + 1) ++ vs.drop (q.1 + 1)
    have hwslen : ws.length = p.1 + 1 + (vs.length - (q.1 + 1)) := by
      simp only [ws, List.length_append, List.length_take, List.length_drop]; omega
    have hwslt : ws.length < m := by omega
    have hws2 : 2 ≤ ws.length := by
      by_contra hlt2
      have hp0 : p.1 = 0 := by omega
      have hql : q.1 = vs.length - 1 := by omega
      have h1 : vs[0]'(by omega) = vs[vs.length - 1]'(by omega) := by
        simpa [hp0, hql] using hpq
      exact hab ((h0 (by omega)).symm.trans (h1.trans (hl (by omega))))
    have hws_good : IsPolyChainIn U a b ws := by
      refine ⟨hws2, ?_, ?_, ?_⟩
      · intro _
        dsimp only [ws]
        rw [List.getElem_append_left (by simp), List.getElem_take]
        exact h0 (by omega)
      · intro _
        dsimp only [ws]
        by_cases hq_last : q.1 + 1 < vs.length
        · rw [List.getElem_append_right (by simp; omega), List.getElem_drop]
          have hidx : q.1 + 1 + ((vs.take (p.1 + 1) ++ vs.drop (q.1 + 1)).length - 1 -
              (vs.take (p.1 + 1)).length) = vs.length - 1 := by
            simp only [List.length_append, List.length_take, List.length_drop]; omega
          simpa only [hidx] using hl (by omega)
        · have hql : q.1 = vs.length - 1 := by omega
          rw [List.getElem_append_left (by simp; omega), List.getElem_take]
          have hidx : (vs.take (p.1 + 1) ++ vs.drop (q.1 + 1)).length - 1 = p.1 := by
            simp only [List.length_append, List.length_take, List.length_drop]; omega
          have heq_pq : vs[p.1]'p.2 = b := hpq.trans (by simpa [hql] using hl (by omega))
          simpa only [hidx] using heq_pq
      · intro i hi
        by_cases hi1 : i + 1 < p.1 + 1
        · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
            List.getElem_take, List.getElem_take]
          exact hseg i (by omega)
        · by_cases hip : i < p.1 + 1
          · have hip_eq : i = p.1 := by omega
            rw [List.getElem_append_left (by simp; omega),
              List.getElem_append_right (by simp; omega), List.getElem_take, List.getElem_drop]
            have hidx : q.1 + 1 + (i + 1 - (vs.take (p.1 + 1)).length) = q.1 + 1 := by
              simp only [List.length_take]; omega
            have hv_eq : vs[i]'(by omega) = vs[q.1]'q.2 := by simpa [hip_eq] using hpq
            rw [hv_eq]
            simpa only [hidx] using hseg q.1 (by omega)
          · rw [List.getElem_append_right (by simp; omega),
              List.getElem_append_right (by simp; omega), List.getElem_drop, List.getElem_drop]
            have hidx1 : q.1 + 1 + (i + 1 - (vs.take (p.1 + 1)).length) =
                q.1 + 1 + (i - (vs.take (p.1 + 1)).length) + 1 := by
              simp only [List.length_take]; omega
            simpa only [hidx1] using hseg (q.1 + 1 + (i - (vs.take (p.1 + 1)).length))
              (by simp only [List.length_take]; omega)
    exact absurd (hmin ws hws_good) (not_le.mpr hwslt)
  have hcons_ne : ∀ i (hi : i + 1 < vs.length), vs[i]'(by omega) ≠ vs[i + 1]'hi := fun i hi heq ↦
    absurd ((List.Nodup.getElem_inj_iff hnd).mp heq) (by omega)
  let segs : List PlanarCurve :=
    List.ofFn fun k : Fin (vs.length - 1) ↦
      segCurve (vs[k.1]'(by omega)) (vs[k.1 + 1]'(by omega)) (hcons_ne k.1 (by omega))
  have hsegs_len : segs.length = vs.length - 1 := by simp [segs]
  have hsegs_ne : segs ≠ [] := by
    intro h; have := congrArg List.length h; rw [hsegs_len] at this; simp at this; omega
  have hsegs_ch : IsCurveChain segs := by
    rw [isCurveChain_iff]
    intro k hk
    rw [hsegs_len] at hk
    simp [segs, segCurve_gamma]
  have hsegs_disj : ∀ i (hi : i < segs.length), ∀ j (hj : j < segs.length), i ≠ j →
      Disjoint (segs[i]'hi).openInterior (segs[j]'hj).toSet := by
    intro i hi j hj hij
    rw [Set.disjoint_left]
    intro x hxi hxj
    have hi' : i + 1 < vs.length := by rw [hsegs_len] at hi; omega
    have hj' : j + 1 < vs.length := by rw [hsegs_len] at hj; omega
    have hxi_mem : x ∈ segment ℝ (vs[i]'(by omega)) (vs[i + 1]'hi') := by
      have h1 := (segs[i]'hi).openInterior_subset_toSet hxi
      simpa [segs, segCurve_toSet] using h1
    have hxj_mem : x ∈ segment ℝ (vs[j]'(by omega)) (vs[j + 1]'hj') := by
      simpa [segs, segCurve_toSet] using hxj
    have hx_ne_i0 : x ≠ vs[i]'(by omega) := by
      have h1 := (segs[i]'hi).start_notMem_openInterior
      intro h; exact h1 (by simpa [segs, segCurve_gamma, h] using hxi)
    have hx_ne_i1 : x ≠ vs[i + 1]'hi' := by
      have h1 := (segs[i]'hi).end_notMem_openInterior
      intro h; exact h1 (by simpa [segs, segCurve_gamma, h] using hxi)
    -- Helper: shorten `vs` if `seg_p` and `seg_q` intersect with `p + 1 < q`.
    have hno_far : ∀ p q : ℕ, (hp : p + 1 < vs.length) → (hq : q + 1 < vs.length) →
        p + 1 < q → ∀ y : ℂ, y ∈ segment ℝ (vs[p]'(by omega)) (vs[p + 1]'hp) →
        y ∈ segment ℝ (vs[q]'(by omega)) (vs[q + 1]'hq) → False := by
      intro p q hp hq hpq y hyp hyq
      let ws := vs.take (p + 1) ++ (y :: vs.drop (q + 1))
      have hwslen : ws.length = p + 2 + (vs.length - (q + 1)) := by
        simp only [ws, List.length_append, List.length_take, List.length_cons,
          List.length_drop]; omega
      have hwslt : ws.length < m := by omega
      have hws_good : IsPolyChainIn U a b ws := by
        refine ⟨by omega, ?_, ?_, ?_⟩
        · intro _
          dsimp only [ws]
          rw [List.getElem_append_left (by simp only [List.length_take]; omega), List.getElem_take]
          exact h0 (by omega)
        · intro _
          dsimp only [ws]
          rw [List.getElem_append_right (by
            simp only [List.length_append, List.length_take, List.length_cons, List.length_drop]
            omega)]
          have hs1 : (vs.take (p + 1) ++ y :: vs.drop (q + 1)).length - 1 -
              (vs.take (p + 1)).length = (vs.length - (q + 1) - 1) + 1 := by
            simp only [List.length_append, List.length_take, List.length_cons,
              List.length_drop]; omega
          simp only [hs1, List.getElem_cons_succ, List.getElem_drop]
          have hidx : q + 1 + (vs.length - (q + 1) - 1) = vs.length - 1 := by omega
          simpa only [hidx] using hl (by omega)
        · intro k hk
          dsimp only [ws]
          by_cases hk1 : k + 1 < p + 1
          · rw [List.getElem_append_left (by simp; omega),
              List.getElem_append_left (by simp; omega), List.getElem_take, List.getElem_take]
            exact hseg k (by omega)
          · by_cases hkp : k < p + 1
            · have hk_eq : k = p := by omega
              rw [List.getElem_append_left (by simp; omega),
                List.getElem_append_right (by simp; omega), List.getElem_take]
              have h0' : p + 1 - (vs.take (p + 1)).length = 0 := by
                simp only [List.length_take]; omega
              simp only [hk_eq, h0', List.getElem_cons_zero]
              exact (convex_segment _ _).segment_subset (left_mem_segment ℝ _ _) hyp |>.trans
                (hseg p hp)
            · by_cases hky : k = p + 1
              · rw [List.getElem_append_right (by simp; omega),
                  List.getElem_append_right (by simp; omega)]
                have h0' : k - (vs.take (p + 1)).length = 0 := by
                  simp only [List.length_take]; omega
                have h1' : k + 1 - (vs.take (p + 1)).length = 1 := by
                  simp only [List.length_take]; omega
                simp only [h0', h1', List.getElem_cons_zero, List.getElem_cons_succ,
                  List.getElem_drop, add_zero]
                exact (convex_segment _ _).segment_subset hyq (right_mem_segment ℝ _ _) |>.trans
                  (hseg q hq)
              · rw [List.getElem_append_right (by simp; omega),
                  List.getElem_append_right (by simp; omega)]
                set t := k - (vs.take (p + 1)).length - 1
                have hs1 : k - (vs.take (p + 1)).length = t + 1 := by
                  dsimp only [t]; simp only [List.length_take]; omega
                have hs2 : k + 1 - (vs.take (p + 1)).length = (t + 1) + 1 := by
                  dsimp only [t]; simp only [List.length_take]; omega
                simp only [hs1, hs2, List.getElem_cons_succ, List.getElem_drop]
                have hidx : q + 1 + (t + 1) = q + 1 + t + 1 := by omega
                simpa only [hidx] using hseg (q + 1 + t)
                  (by dsimp only [t]; simp only [List.length_take]; omega)
      exact absurd (hmin ws hws_good) (not_le.mpr hwslt)
    -- Helper: shorten `vs` if `seg_p` and `seg_{p+1}` share a point `y ≠ vs[p+1]`.
    have hno_adj : ∀ p : ℕ, (hp : p + 2 < vs.length) → ∀ y : ℂ,
        y ∈ segment ℝ (vs[p]'(by omega)) (vs[p + 1]'(by omega)) →
        y ∈ segment ℝ (vs[p + 1]'(by omega)) (vs[p + 2]'hp) →
        y ≠ vs[p + 1]'(by omega) → False := by
      intro p hp y hyp1 hyp2 hyne
      have hsub_seg : segment ℝ (vs[p]'(by omega)) (vs[p + 2]'hp) ⊆ U := by
        rcases seg_inter_adj_subset hyp1 hyp2 hyne with h | h
        · exact h.trans (hseg p (by omega))
        · exact h.trans (hseg (p + 1) hp)
      let ws := vs.take (p + 1) ++ vs.drop (p + 2)
      have hwslen : ws.length = vs.length - 1 := by
        simp only [ws, List.length_append, List.length_take, List.length_drop]; omega
      have hws_good : IsPolyChainIn U a b ws := by
        refine ⟨by omega, ?_, ?_, ?_⟩
        · intro _
          dsimp only [ws]
          rw [List.getElem_append_left (by simp; omega), List.getElem_take]
          exact h0 (by omega)
        · intro _
          dsimp only [ws]
          rw [List.getElem_append_right (by simp; omega), List.getElem_drop]
          have hidx : p + 2 + ((vs.take (p + 1) ++ vs.drop (p + 2)).length - 1 -
              (vs.take (p + 1)).length) = vs.length - 1 := by
            simp only [List.length_append, List.length_take, List.length_drop]; omega
          simpa only [hidx] using hl (by omega)
        · intro k hk
          dsimp only [ws]
          by_cases hk1 : k + 1 < p + 1
          · rw [List.getElem_append_left (by simp; omega),
              List.getElem_append_left (by simp; omega), List.getElem_take, List.getElem_take]
            exact hseg k (by omega)
          · by_cases hkp : k < p + 1
            · have hk_eq : k = p := by omega
              rw [List.getElem_append_left (by simp; omega),
                List.getElem_append_right (by simp; omega), List.getElem_take, List.getElem_drop]
              have hidx : p + 2 + (k + 1 - (vs.take (p + 1)).length) = p + 2 := by
                simp only [List.length_take]; omega
              simp only [hidx]
              simpa only [hk_eq] using hsub_seg
            · rw [List.getElem_append_right (by simp; omega),
                List.getElem_append_right (by simp; omega), List.getElem_drop, List.getElem_drop]
              have hidx : p + 2 + (k + 1 - (vs.take (p + 1)).length) =
                  p + 2 + (k - (vs.take (p + 1)).length) + 1 := by
                simp only [List.length_take]; omega
              simpa only [hidx] using hseg (p + 2 + (k - (vs.take (p + 1)).length))
                (by simp only [List.length_take]; omega)
      exact absurd (hmin ws hws_good) (not_le.mpr (by omega))
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · by_cases hadj : j = i + 1
      · subst hadj
        exact hno_adj i hj' x hxi_mem hxj_mem hx_ne_i1
      · exact hno_far i j hi' hj' (by omega) x hxi_mem hxj_mem
    · by_cases hadj : i = j + 1
      · subst hadj
        exact hno_adj j hi' x hxj_mem hxi_mem hx_ne_i0
      · exact hno_far j i hj' hi' (by omega) x hxj_mem hxi_mem
  have hsegs_start_nd : (segs.map fun c ↦ c.gamma 0).Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro p q hpq
    have hp' : p.1 < vs.length - 1 := by simpa [segs] using p.2
    have hq' : q.1 < vs.length - 1 := by simpa [segs] using q.2
    have heq : vs[p.1]'(by omega) = vs[q.1]'(by omega) := by
      simpa [segs, segCurve_gamma] using hpq
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp heq)
  have hico_inj : Set.InjOn (concatCurve segs) (Set.Ico 0 (segs.length : ℝ)) :=
    injOn_concatCurve hsegs_ch hsegs_start_nd hsegs_disj
  have hicc_inj : Set.InjOn (concatCurve segs) (Set.Icc 0 (segs.length : ℝ)) := by
    intro s hs t ht heq
    have hlast_val : concatCurve segs (segs.length : ℝ) = b := by
      rw [concatCurve_length hsegs_ch hsegs_ne]
      have hidx : vs.length - 1 - 1 + 1 = vs.length - 1 := by omega
      simpa [segs, segCurve_gamma, hidx] using hl (by omega)
    have hne_last : ∀ u ∈ Set.Ico (0 : ℝ) (segs.length : ℝ), concatCurve segs u ≠ b := by
      intro u hu hbu
      let k := Nat.floor u
      have hk_lt : k < segs.length := by
        exact_mod_cast (Nat.floor_le hu.1).trans_lt hu.2
      have hu_Icc : u ∈ Set.Icc (k : ℝ) ((k : ℝ) + 1) :=
        ⟨Nat.floor_le hu.1, (Nat.lt_floor_add_one u).le⟩
      have hval : concatCurve segs u = (segs[k]'hk_lt).gamma (u - (k : ℝ)) :=
        concatCurve_apply_of_mem_Icc hsegs_ch hk_lt hu_Icc
      rw [hval] at hbu
      rcases eq_or_lt_of_le (sub_nonneg.mpr hu_Icc.1) with h0' | hpos'
      · have hstart : (segs[k]'hk_lt).gamma 0 = vs[k]'(by omega) := by
          simp [segs, segCurve_gamma]
        rw [← h0', hstart] at hbu
        have heq_b : vs[k]'(by omega) = vs[vs.length - 1]'(by omega) :=
          hbu.trans (hl (by omega)).symm
        exact absurd ((List.Nodup.getElem_inj_iff hnd).mp heq_b) (by omega)
      · have hlt1 : u - (k : ℝ) < 1 := by linarith [Nat.lt_floor_add_one u]
        have hint : b ∈ (segs[k]'hk_lt).openInterior :=
          hbu ▸ (segs[k]'hk_lt).mem_openInterior ⟨hpos', hlt1⟩
        by_cases hk_last : k = segs.length - 1
        · have hend : (segs[k]'hk_lt).gamma 1 = b := by
            have hidx : k + 1 = vs.length - 1 := by omega
            simpa [segs, segCurve_gamma, hidx] using hl (by omega)
          exact (segs[k]'hk_lt).end_notMem_openInterior (hend ▸ hint)
        · have hb_in_last : b ∈ (segs[segs.length - 1]'(by omega)).toSet := by
            have hend : (segs[segs.length - 1]'(by omega)).gamma 1 = b := by
              have hidx : vs.length - 1 - 1 + 1 = vs.length - 1 := by omega
              simpa [segs, segCurve_gamma, hidx] using hl (by omega)
            rw [PlanarCurve.toSet_eq]
            exact ⟨1, ⟨zero_le_one, le_rfl⟩, hend⟩
          exact Set.disjoint_left.mp (hsegs_disj k hk_lt (segs.length - 1) (by omega) hk_last)
            hint hb_in_last
    rcases eq_or_lt_of_le hs.2 with rfl | hslt <;> rcases eq_or_lt_of_le ht.2 with rfl | htlt
    · rfl
    · exact absurd (heq.symm.trans hlast_val) (hne_last t ⟨ht.1, htlt⟩)
    · exact absurd (heq.trans hlast_val) (hne_last s ⟨hs.1, hslt⟩)
    · exact hico_inj ⟨hs.1, hslt⟩ ⟨ht.1, htlt⟩ heq
  refine ⟨rescaleCurveChain segs hsegs_ne hsegs_ch hicc_inj, ?_, ?_, ?_⟩
  · rw [rescaleCurveChain_gamma, zero_mul, concatCurve_zero hsegs_ne]
    simpa [segs, segCurve_gamma] using h0 (by omega)
  · rw [rescaleCurveChain_gamma, one_mul, concatCurve_length hsegs_ch hsegs_ne]
    have hidx : vs.length - 1 - 1 + 1 = vs.length - 1 := by omega
    simpa [segs, segCurve_gamma, hidx] using hl (by omega)
  · rw [rescaleCurveChain_toSet]
    intro z hz
    obtain ⟨_, ⟨c, rfl⟩, _, ⟨hc, rfl⟩, hzc⟩ := hz
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc
    rw [hsegs_len] at hk
    have hzseg : z ∈ segment ℝ (vs[k]'(by omega)) (vs[k + 1]'(by omega)) := by
      simpa [segs, segCurve_toSet] using hzc
    exact hseg k (by omega) hzseg

end PolygonalPaths

/-! ### Janiszewski complement-connectivity and disjoint feelers -/

section DisjointFeelers

/-- Adding a `PlanarCurve` that meets a compact set `H` in at most one point preserves connectivity
of the complement. -/
theorem isConnected_compl_union_arc_of_subsingleton_inter {H : Set ℂ} (hH_comp : IsCompact H)
    (hH_conn : IsConnected Hᶜ) (c : PlanarCurve) (hinter : (H ∩ c.toSet).Subsingleton) :
    IsConnected (H ∪ c.toSet)ᶜ := by
  have hcomp_union : IsCompact (H ∪ c.toSet) := hH_comp.union c.isCompact_toSet
  obtain ⟨z₀, hz₀⟩ := nonempty_compl_filledHull hcomp_union.isBounded
  have hz₀_mem : z₀ ∈ (H ∪ c.toSet)ᶜ := fun h ↦ hz₀ (subset_filledHull h)
  have heq : (H ∪ c.toSet)ᶜ = connectedComponentIn (H ∪ c.toSet)ᶜ z₀ := by
    refine Set.Subset.antisymm (fun w hw ↦ ?_) (connectedComponentIn_subset _ _)
    have hzH : z₀ ∈ Hᶜ := fun h ↦ hz₀_mem (Or.inl h)
    have hwH : w ∈ Hᶜ := fun h ↦ hw (Or.inl h)
    have hzC : z₀ ∈ c.toSetᶜ := fun h ↦ hz₀_mem (Or.inr h)
    have hwC : w ∈ c.toSetᶜ := fun h ↦ hw (Or.inr h)
    exact TauCeti.janiszewski hH_comp.isClosed c.isCompact_toSet.isClosed
      hH_comp.isBounded c.isCompact_toSet.isBounded hinter.isPreconnected
      (hH_conn.isPreconnected.subset_connectedComponentIn hzH Subset.rfl hwH)
      (c.isConnected_compl_toSet.isPreconnected.subset_connectedComponentIn hzC Subset.rfl hwC)
  rw [heq]
  exact isConnected_connectedComponentIn_iff.mpr hz₀_mem

/-- Write any point `w` on `sphere z₀ ε` as `circleMap z₀ ε θ` with `θ ∈ [0, 2π)`. -/
theorem exists_angle_Ico_circleMap {z₀ w : ℂ} {ε : ℝ}
    (hw : w ∈ Metric.sphere z₀ ε) :
    ∃ θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi), circleMap z₀ ε θ = w := by
  have hnorm : ‖w - z₀‖ = ε := by simpa [Metric.mem_sphere, dist_eq_norm] using hw
  let a := Complex.arg (w - z₀)
  let θ := if 0 ≤ a then a else a + 2 * Real.pi
  have hθ_mem : θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi) := by
    have h1 := Complex.neg_pi_lt_arg (w - z₀)
    have h2 := Complex.arg_le_pi (w - z₀)
    dsimp only [θ]
    split_ifs with ha
    · exact ⟨ha, by linarith [Real.pi_pos]⟩
    · exact ⟨by linarith, by linarith⟩
  refine ⟨θ, hθ_mem, ?_⟩
  have hexp : Complex.exp (θ * Complex.I) = Complex.exp (a * Complex.I) := by
    dsimp only [θ]
    split_ifs with ha
    · rfl
    · have hsum : ((a + 2 * Real.pi : ℝ) : ℂ) * Complex.I =
          (a : ℂ) * Complex.I + 2 * Real.pi * Complex.I := by push_cast; ring
      rw [hsum, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  rw [circleMap, hexp, ← hnorm]
  have hpolar := Complex.norm_mul_exp_arg_mul_I (w - z₀)
  simp [a, hpolar]

/-- **Disjoint polygonal feelers with exact straight normal tips**:
Given a compact set `K ⊆ ℂ`, outer face `U := (TauCeti.filledHull K)ᶜ`, an open ball
`closedBall z₀ ε ⊆ U`, and `n` distinct base points `p i ∈ K` with pairwise disjoint normal tips
`segment ℝ (p i) (p i + h i • ν i)` whose non-base points lie in `U \ closedBall z₀ ε`, there exist
pairwise disjoint `PlanarCurve`s `π i` starting at `p i` with an exact straight normal initial
segment along `ν i`, remaining in `U \ closedBall z₀ ε` on `(0, 1)`, and landing at distinct angles
`θ i ∈ [0, 2π)` on `sphere z₀ ε`. -/
theorem exists_disjoint_feelers_with_normal_tips {K : Set ℂ} (hK_comp : IsCompact K)
    {z₀ : ℂ} {ε : ℝ} (hε : 0 < ε) (hball_sub : Metric.closedBall z₀ ε ⊆ (TauCeti.filledHull K)ᶜ)
    {n : ℕ} (p ν : Fin n → ℂ) (h : Fin n → ℝ)
    (hp_mem : ∀ i, p i ∈ K) (hν_ne : ∀ i, ν i ≠ 0) (hh_pos : ∀ i, 0 < h i)
    (htip_in : ∀ i, ∀ t ∈ Set.Ioc (0 : ℝ) (h i),
      p i + t • ν i ∈ (TauCeti.filledHull K)ᶜ \ Metric.closedBall z₀ ε)
    (htip_disj : ∀ i j, i ≠ j →
      Disjoint (segment ℝ (p i) (p i + h i • ν i)) (segment ℝ (p j) (p j + h j • ν j))) :
    ∃ (θ : Fin n → ℝ) (π : Fin n → PlanarCurve) (δ : Fin n → ℝ),
      (∀ i, θ i ∈ Set.Ico (0 : ℝ) (2 * Real.pi)) ∧
      Function.Injective θ ∧
      (∀ i, 0 < δ i ∧ δ i ≤ h i) ∧
      (∀ i, (π i).gamma 0 = p i) ∧
      (∀ i, (π i).gamma 1 = circleMap z₀ ε (θ i)) ∧
      (∀ i, ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        (π i).gamma t ∈ (TauCeti.filledHull K)ᶜ \ Metric.closedBall z₀ ε) ∧
      (∀ i, ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2 : ℝ),
        (π i).gamma t = p i + (2 * t * δ i) • ν i) ∧
      (∀ i j, i ≠ j → Disjoint (π i).toSet (π j).toSet) := by
  classical
  let U : Set ℂ := (TauCeti.filledHull K)ᶜ
  have hH_comp : IsCompact (TauCeti.filledHull K) :=
    Metric.isCompact_of_isClosed_isBounded hK_comp.isClosed.isClosed_filledHull
      (TauCeti.isBounded_filledHull.mpr hK_comp.isBounded)
  have hU_conn : IsConnected U := by
    have hrank : (1 : Cardinal) < Module.rank ℝ ℂ := by
      rw [Complex.rank_real_complex]; exact Cardinal.one_lt_two
    exact TauCeti.isConnected_compl_filledHull hrank hK_comp.isBounded
  let tipSeg (i : Fin n) : ClosedSegment :=
    ⟨p i, p i + h i • ν i, fun heq ↦ by
      have h0 : h i • ν i = 0 := by
        have := congrArg (· - p i) heq; simpa using this.symm
      exact (smul_ne_zero (hh_pos i).ne' (hν_ne i)) h0⟩
  let tipHalfSeg (i : Fin n) : ClosedSegment :=
    ⟨p i, p i + (h i / 2) • ν i, fun heq ↦ by
      have h0 : (h i / 2) • ν i = 0 := by
        have := congrArg (· - p i) heq; simpa using this.symm
      exact (smul_ne_zero (half_pos (hh_pos i)).ne' (hν_ne i)) h0⟩
  have htipSeg_set : ∀ i, (tipSeg i).toSet = segment ℝ (p i) (p i + h i • ν i) :=
    fun i ↦ ClosedSegment.toSet_eq (tipSeg i)
  have htipSeg_disj : ∀ i j, i ≠ j → Disjoint (tipSeg i).toSet (tipSeg j).toSet := by
    intro i j hij; rw [htipSeg_set, htipSeg_set]; exact htip_disj i j hij
  have htipSeg_mem_iff : ∀ i z, z ∈ (tipSeg i).toSet ↔
      ∃ t ∈ Set.Icc (0 : ℝ) (h i), z = p i + t • ν i := by
    intro i z
    rw [htipSeg_set, segment_eq_image']
    constructor
    · rintro ⟨s, hs, rfl⟩
      refine ⟨s * h i, ⟨mul_nonneg hs.1 (hh_pos i).le, by nlinarith [hs.2, hh_pos i]⟩, ?_⟩
      simp [add_sub_cancel_left, mul_smul]
    · rintro ⟨t, ht, rfl⟩
      refine ⟨t / h i, ⟨div_nonneg ht.1 (hh_pos i).le, (div_le_one (hh_pos i)).mpr ht.2⟩, ?_⟩
      simp only [add_sub_cancel_left]
      rw [← mul_smul, div_mul_cancel₀ _ (hh_pos i).ne']
  have htipHalf_mem_iff : ∀ i z, z ∈ (tipHalfSeg i).toSet ↔
      ∃ t ∈ Set.Icc (0 : ℝ) (h i / 2), z = p i + t • ν i := by
    intro i z
    rw [ClosedSegment.toSet_eq, segment_eq_image']
    constructor
    · rintro ⟨s, hs, rfl⟩
      refine ⟨s * (h i / 2),
        ⟨mul_nonneg hs.1 (half_pos (hh_pos i)).le, by nlinarith [hs.2, hh_pos i]⟩, ?_⟩
      simp [tipHalfSeg, add_sub_cancel_left, mul_smul]
    · rintro ⟨t, ht, rfl⟩
      refine ⟨t / (h i / 2), ⟨div_nonneg ht.1 (half_pos (hh_pos i)).le,
        (div_le_one (half_pos (hh_pos i))).mpr ht.2⟩, ?_⟩
      simp only [tipHalfSeg, add_sub_cancel_left]
      rw [← mul_smul, div_mul_cancel₀ _ (half_pos (hh_pos i)).ne']
  have htipHalf_sub : ∀ i, (tipHalfSeg i).toSet ⊆ (tipSeg i).toSet := by
    intro i z hz
    obtain ⟨t, ht, rfl⟩ := (htipHalf_mem_iff i z).mp hz
    exact (htipSeg_mem_iff i _).mpr ⟨t, ⟨ht.1, by linarith [ht.2, hh_pos i]⟩, rfl⟩
  have htip_inter_H : ∀ i, TauCeti.filledHull K ∩ (tipSeg i).toSet ⊆ {p i} := by
    intro i z ⟨hzH, hzt⟩
    obtain ⟨t, ht, rfl⟩ := (htipSeg_mem_iff i z).mp hzt
    rcases eq_or_lt_of_le ht.1 with rfl | htpos
    · simp
    · exact absurd hzH (htip_in i t ⟨htpos, ht.2⟩).1
  -- Build feelers inductively for `k = 0, ..., n`.
  suffices hstep : ∀ k : ℕ, k ≤ n →
      ∃ (θ : ∀ j : Fin n, j.1 < k → ℝ)
        (π : ∀ j : Fin n, j.1 < k → PlanarCurve)
        (δ : ∀ j : Fin n, j.1 < k → ℝ),
        (∀ j hj, θ j hj ∈ Set.Ico (0 : ℝ) (2 * Real.pi)) ∧
        (∀ j hj, 0 < δ j hj ∧ δ j hj ≤ h j) ∧
        (∀ j hj, (π j hj).gamma 0 = p j) ∧
        (∀ j hj, (π j hj).gamma 1 = circleMap z₀ ε (θ j hj)) ∧
        (∀ j hj, ∀ t ∈ Set.Ioo (0 : ℝ) 1, (π j hj).gamma t ∈ U \ Metric.closedBall z₀ ε) ∧
        (∀ j hj, ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2 : ℝ),
          (π j hj).gamma t = p j + (2 * t * δ j hj) • ν j) ∧
        (∀ j₁ hj₁ j₂ hj₂, j₁ ≠ j₂ → Disjoint (π j₁ hj₁).toSet (π j₂ hj₂).toSet) ∧
        (∀ j hj m, k ≤ m.1 → Disjoint (π j hj).toSet (tipSeg m).toSet) by
    obtain ⟨θ, π, δ, hθ, hδ, h0, h1, hoo, htip, hdisj, -⟩ := hstep n le_rfl
    refine ⟨fun i ↦ θ i i.2, fun i ↦ π i i.2, fun i ↦ δ i i.2,
      fun i ↦ hθ i i.2, ?_, fun i ↦ hδ i i.2, fun i ↦ h0 i i.2, fun i ↦ h1 i i.2,
      fun i ↦ hoo i i.2, fun i ↦ htip i i.2, fun i j hij ↦ hdisj i i.2 j j.2 hij⟩
    intro i j heq
    dsimp only at heq
    by_contra hij
    have hmem1 : circleMap z₀ ε (θ i i.2) ∈ (π i i.2).toSet := by
      rw [← h1 i i.2]; exact PlanarCurve.end_mem_toSet _
    have hmem2 : circleMap z₀ ε (θ i i.2) ∈ (π j j.2).toSet := by
      rw [heq, ← h1 j j.2]; exact PlanarCurve.end_mem_toSet _
    exact Set.disjoint_left.mp (hdisj i i.2 j j.2 hij) hmem1 hmem2
  intro k hk
  induction k with
  | zero =>
    exact ⟨fun _ h ↦ (Nat.not_lt_zero _ h).elim, fun _ h ↦ (Nat.not_lt_zero _ h).elim,
      fun _ h ↦ (Nat.not_lt_zero _ h).elim,
      fun _ h ↦ (Nat.not_lt_zero _ h).elim, fun _ h ↦ (Nat.not_lt_zero _ h).elim,
      fun _ h ↦ (Nat.not_lt_zero _ h).elim, fun _ h ↦ (Nat.not_lt_zero _ h).elim,
      fun _ h ↦ (Nat.not_lt_zero _ h).elim, fun _ h ↦ (Nat.not_lt_zero _ h).elim,
      fun _ h ↦ (Nat.not_lt_zero _ h).elim, fun _ h ↦ (Nat.not_lt_zero _ h).elim⟩
  | succ k ih =>
    obtain ⟨θ, π, δ, hθ, hδ, h0, h1, hoo, htip, hdisj, hdisj_tip⟩ := ih (by omega)
    let ik : Fin n := ⟨k, hk⟩
    -- Prove by list induction that adding pairwise-disjoint arcs meeting `filledHull K` at ≤ 1 pt
    -- preserves compactness and complement-connectivity.
    have hadd_list : ∀ (L : List PlanarCurve),
        (∀ c ∈ L, (TauCeti.filledHull K ∩ c.toSet).Subsingleton) →
        (∀ a (ha : a < L.length), ∀ b (hb : b < L.length), a ≠ b →
          Disjoint (L[a]'ha).toSet (L[b]'hb).toSet) →
        IsCompact (TauCeti.filledHull K ∪ ⋃ c ∈ L, c.toSet) ∧
          IsConnected (TauCeti.filledHull K ∪ ⋃ c ∈ L, c.toSet)ᶜ := by
      intro L
      induction L with
      | nil =>
        intro _ _; simpa [U] using ⟨hH_comp, hU_conn⟩
      | cons c cs ihL =>
        intro hsub hpw
        have hcs := ihL (fun x hx ↦ hsub x (List.mem_cons_of_mem c hx))
          (fun a ha b hb hab ↦ hpw (a + 1) (Nat.succ_lt_succ ha) (b + 1) (Nat.succ_lt_succ hb)
            (fun h ↦ hab (Nat.succ.inj h)))
        have hdisj_cs : Disjoint (⋃ x ∈ cs, x.toSet) c.toSet := by
          rw [Set.disjoint_left]
          intro z hz hzc
          obtain ⟨_, ⟨x, rfl⟩, _, ⟨hx, rfl⟩, hzx⟩ := hz
          obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hx
          exact Set.disjoint_left.mp
            (hpw 0 (Nat.zero_lt_succ _) (r + 1) (Nat.succ_lt_succ hr) (Nat.succ_ne_zero r).symm)
            hzc hzx
        have hinter : ((TauCeti.filledHull K ∪ ⋃ x ∈ cs, x.toSet) ∩ c.toSet).Subsingleton := by
          intro x ⟨hx1, hx2⟩ y ⟨hy1, hy2⟩
          have hxH : x ∈ TauCeti.filledHull K :=
            hx1.resolve_right (fun h ↦ Set.disjoint_left.mp hdisj_cs h hx2)
          have hyH : y ∈ TauCeti.filledHull K :=
            hy1.resolve_right (fun h ↦ Set.disjoint_left.mp hdisj_cs h hy2)
          exact hsub c List.mem_cons_self ⟨hxH, hx2⟩ ⟨hyH, hy2⟩
        have heq : TauCeti.filledHull K ∪ ⋃ x ∈ c :: cs, x.toSet =
            (TauCeti.filledHull K ∪ ⋃ x ∈ cs, x.toSet) ∪ c.toSet := by
          ext z
          constructor
          · rintro (hzH | hzU)
            · exact Or.inl (Or.inl hzH)
            · obtain ⟨_, ⟨x, rfl⟩, _, ⟨hx, rfl⟩, hzx⟩ := hzU
              rcases List.mem_cons.mp hx with rfl | hx'
              · exact Or.inr hzx
              · exact Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨x, hx', hzx⟩))
          · rintro ((hzH | hzU) | hzc)
            · exact Or.inl hzH
            · obtain ⟨_, ⟨x, rfl⟩, _, ⟨hx, rfl⟩, hzx⟩ := hzU
              exact Or.inr (Set.mem_iUnion₂.mpr ⟨x, List.mem_cons_of_mem c hx, hzx⟩)
            · exact Or.inr (Set.mem_iUnion₂.mpr ⟨c, List.mem_cons_self, hzc⟩)
        rw [heq]
        exact ⟨hcs.1.union c.isCompact_toSet,
          isConnected_compl_union_arc_of_subsingleton_inter hcs.1 hcs.2 c hinter⟩
    let L1 : List (Fin n) := (List.finRange n).filter (fun m ↦ k < m.1)
    let L2 : List {j : Fin n // j.1 < k} :=
      ((List.finRange n).filter (fun j ↦ j.1 < k)).attach.map
        (fun ⟨j, hj⟩ ↦ ⟨j, of_decide_eq_true (List.mem_filter.mp hj).2⟩)
    let B : Set ℂ := TauCeti.filledHull K ∪ (tipHalfSeg ik).toSet ∪
      (⋃ m ∈ L1, (tipSeg m).toSet) ∪ (⋃ j ∈ L2, (π j.1 j.2).toSet)
    -- Verify `B` is compact and `Bᶜ` is connected using `hadd_list`.
    have hL1_nd : L1.Nodup := (List.nodup_finRange n).filter _
    have hL2_nd : (L2.map Subtype.val).Nodup := by
      have hmap : L2.map Subtype.val = (List.finRange n).filter (fun j ↦ j.1 < k) := by
        simp [L2, List.map_map, Function.comp_def]
      rw [hmap]
      exact (List.nodup_finRange n).filter _
    let allArcs : List PlanarCurve :=
      (tipHalfSeg ik).toPlanarCurve ::
        (L1.map (fun m ↦ (tipSeg m).toPlanarCurve) ++ L2.map (fun j ↦ π j.1 j.2))
    have hB_eq : B = TauCeti.filledHull K ∪ ⋃ c ∈ allArcs, c.toSet := by
      ext z
      constructor
      · rintro (((hzH | hzHalf) | hzL1) | hzL2)
        · exact Or.inl hzH
        · exact Or.inr (Set.mem_iUnion₂.mpr ⟨(tipHalfSeg ik).toPlanarCurve, List.mem_cons_self,
            by rwa [ClosedSegment.toPlanarCurve_toSet]⟩)
        · obtain ⟨_, ⟨m, rfl⟩, _, ⟨hm, rfl⟩, hzm⟩ := hzL1
          exact Or.inr (Set.mem_iUnion₂.mpr ⟨(tipSeg m).toPlanarCurve,
            List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.mpr ⟨m, hm, rfl⟩)),
            by rwa [ClosedSegment.toPlanarCurve_toSet]⟩)
        · obtain ⟨_, ⟨j, rfl⟩, _, ⟨hj, rfl⟩, hzj⟩ := hzL2
          exact Or.inr (Set.mem_iUnion₂.mpr ⟨π j.1 j.2,
            List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map.mpr ⟨j, hj, rfl⟩)),
            hzj⟩)
      · rintro (hzH | hzU)
        · exact Or.inl (Or.inl (Or.inl hzH))
        · obtain ⟨_, ⟨c, rfl⟩, _, ⟨hc, rfl⟩, hzc⟩ := hzU
          rcases List.mem_cons.mp hc with rfl | hc'
          · rw [ClosedSegment.toPlanarCurve_toSet] at hzc
            exact Or.inl (Or.inl (Or.inr hzc))
          · rcases List.mem_append.mp hc' with hc1 | hc2
            · obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hc1
              rw [ClosedSegment.toPlanarCurve_toSet] at hzc
              exact Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨m, hm, hzc⟩))
            · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hc2
              exact Or.inr (Set.mem_iUnion₂.mpr ⟨j, hj, hzc⟩)
    have hall_sub : ∀ c ∈ allArcs, (TauCeti.filledHull K ∩ c.toSet).Subsingleton := by
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc'
      · rw [ClosedSegment.toPlanarCurve_toSet]
        exact subsingleton_singleton.anti
          ((Set.inter_subset_inter_right _ (htipHalf_sub ik)).trans (htip_inter_H ik))
      · rcases List.mem_append.mp hc' with hc1 | hc2
        · obtain ⟨m, -, rfl⟩ := List.mem_map.mp hc1
          rw [ClosedSegment.toPlanarCurve_toSet]
          exact subsingleton_singleton.anti (htip_inter_H m)
        · obtain ⟨⟨j, hj⟩, -, rfl⟩ := List.mem_map.mp hc2
          refine subsingleton_singleton (a := p j) |>.anti fun z ⟨hzH, hzπ⟩ ↦ ?_
          rw [PlanarCurve.toSet_eq] at hzπ
          obtain ⟨t, ht, rfl⟩ := hzπ
          rcases eq_or_lt_of_le ht.1 with rfl | ht0
          · simp [h0 j hj]
          · rcases eq_or_lt_of_le ht.2 with rfl | ht1
            · exfalso
              have hmem_cb : (π j hj).gamma 1 ∈ Metric.closedBall z₀ ε := by
                rw [h1 j hj]; exact circleMap_mem_closedBall z₀ hε.le _
              exact hball_sub hmem_cb hzH
            · exact absurd hzH (hoo j hj t ⟨ht0, ht1⟩).1
    have hall_disj : ∀ a (ha : a < allArcs.length), ∀ b (hb : b < allArcs.length), a ≠ b →
        Disjoint (allArcs[a]'ha).toSet (allArcs[b]'hb).toSet := by
      -- Prove symmetry-reduced via tags on `allArcs`.
      let tag : List (Sum Unit (Sum (Fin n) {j : Fin n // j.1 < k})) :=
        Sum.inl () :: (L1.map (fun m ↦ Sum.inr (Sum.inl m)) ++
          L2.map (fun j ↦ Sum.inr (Sum.inr j)))
      let toArc : Sum Unit (Sum (Fin n) {j : Fin n // j.1 < k}) → PlanarCurve
        | Sum.inl () => (tipHalfSeg ik).toPlanarCurve
        | Sum.inr (Sum.inl m) => (tipSeg m).toPlanarCurve
        | Sum.inr (Sum.inr j) => π j.1 j.2
      have hall_map : allArcs = tag.map toArc := by
        simp only [allArcs, tag, toArc, List.map_cons, List.map_append, List.map_map,
          Function.comp_def]
      have htag_nd : tag.Nodup := by
        rw [List.nodup_cons]
        refine ⟨fun h ↦ ?_, ?_⟩
        · rcases List.mem_append.mp h with h1 | h2
          · obtain ⟨_, -, h'⟩ := List.mem_map.mp h1; cases h'
          · obtain ⟨_, -, h'⟩ := List.mem_map.mp h2; cases h'
        · rw [List.nodup_append]
          refine ⟨hL1_nd.map (fun _ _ h ↦ Sum.inl.inj (Sum.inr.inj h)),
            (List.Nodup.of_map Subtype.val hL2_nd).map (fun _ _ h ↦ Sum.inr.inj (Sum.inr.inj h)),
            ?_⟩
          intro x hx y hy hxy
          obtain ⟨m, -, rfl⟩ := List.mem_map.mp hx
          obtain ⟨j, -, rfl⟩ := List.mem_map.mp hy
          cases hxy
      intro a ha b hb hab
      have ha' : a < tag.length := by simpa [hall_map] using ha
      have hb' : b < tag.length := by simpa [hall_map] using hb
      have hne_tag : tag[a]'ha' ≠ tag[b]'hb' := fun h ↦
        hab ((List.Nodup.getElem_inj_iff htag_nd).mp h)
      have ha_eq : allArcs[a]'ha = toArc (tag[a]'ha') := by simp [hall_map]
      have hb_eq : allArcs[b]'hb = toArc (tag[b]'hb') := by simp [hall_map]
      rw [ha_eq, hb_eq]
      have hmemA : tag[a]'ha' ∈ tag := List.getElem_mem ha'
      have hmemB : tag[b]'hb' ∈ tag := List.getElem_mem hb'
      have hdisj_pair : ∀ u ∈ tag, ∀ v ∈ tag, u ≠ v →
          Disjoint (toArc u).toSet (toArc v).toSet := by
        intro u hu v hv huv
        rcases u with ⟨⟩ | m | ⟨j, hj⟩ <;> rcases v with ⟨⟩ | m' | ⟨j', hj'⟩
        · exact absurd rfl huv
        · have hm : k < m'.1 := by
            have : m' ∈ L1 := by simpa [tag] using hv
            exact of_decide_eq_true (List.mem_filter.mp this).2
          have hne : ik ≠ m' := fun h ↦ by
            have := congrArg Fin.val h; dsimp only [ik] at this; omega
          simp only [toArc, ClosedSegment.toPlanarCurve_toSet]
          exact (htipSeg_disj ik m' hne).mono_left (htipHalf_sub ik)
        · simp only [toArc, ClosedSegment.toPlanarCurve_toSet]
          exact ((hdisj_tip j' hj' ik le_rfl).symm).mono_left (htipHalf_sub ik)
        · have hm : k < m.1 := by
            have : m ∈ L1 := by simpa [tag] using hu
            exact of_decide_eq_true (List.mem_filter.mp this).2
          have hne : m ≠ ik := fun h ↦ by
            have := congrArg Fin.val h; dsimp only [ik] at this; omega
          simp only [toArc, ClosedSegment.toPlanarCurve_toSet]
          exact (htipSeg_disj m ik hne).mono_right (htipHalf_sub ik)
        · have hne : m ≠ m' := fun h ↦ huv (by rw [h])
          simp only [toArc, ClosedSegment.toPlanarCurve_toSet]
          exact htipSeg_disj m m' hne
        · have hm : k < m.1 := by
            have : m ∈ L1 := by simpa [tag] using hu
            exact of_decide_eq_true (List.mem_filter.mp this).2
          simp only [toArc, ClosedSegment.toPlanarCurve_toSet]
          exact (hdisj_tip j' hj' m (by omega)).symm
        · simp only [toArc, ClosedSegment.toPlanarCurve_toSet]
          exact (hdisj_tip j hj ik le_rfl).mono_right (htipHalf_sub ik)
        · have hm : k < m'.1 := by
            have : m' ∈ L1 := by simpa [tag] using hv
            exact of_decide_eq_true (List.mem_filter.mp this).2
          simp only [toArc, ClosedSegment.toPlanarCurve_toSet]
          exact hdisj_tip j hj m' (by omega)
        · have hne : j ≠ j' := fun h ↦ huv (by congr 2; exact Subtype.ext h)
          exact hdisj j hj j' hj' hne
      exact hdisj_pair _ hmemA _ hmemB hne_tag
    obtain ⟨hB_comp, hBc_conn⟩ := hB_eq.symm ▸ hadd_list allArcs hall_sub hall_disj
    have hBc_open : IsOpen Bᶜ := hB_comp.isClosed.isOpen_compl
    -- Both `pk_end := p ik + h ik • ν ik` and `z₀` lie in `Bᶜ` and are distinct.
    let pk_end : ℂ := p ik + h ik • ν ik
    have hpk_in_Bc : pk_end ∈ Bᶜ := by
      intro hzB
      have hpk_tip : pk_end ∈ (tipSeg ik).toSet :=
        (htipSeg_mem_iff ik _).mpr ⟨h ik, ⟨(hh_pos ik).le, le_rfl⟩, rfl⟩
      rcases hzB with ((hzH | hzHalf) | hzL1) | hzL2
      · exact (htip_in ik (h ik) ⟨hh_pos ik, le_rfl⟩).1 hzH
      · obtain ⟨t, ht, heq⟩ := (htipHalf_mem_iff ik _).mp hzHalf
        have hsub : (h ik - t) • ν ik = 0 := by
          have := congrArg (· - p ik) heq
          simp only [pk_end, add_sub_cancel_left] at this
          rw [sub_smul, this, sub_self]
        have := (smul_eq_zero.mp hsub).resolve_right (hν_ne ik)
        linarith [ht.2, hh_pos ik]
      · obtain ⟨m, hm, hzm⟩ := Set.mem_iUnion₂.mp hzL1
        have hmk : k < m.1 := of_decide_eq_true (List.mem_filter.mp hm).2
        have hne : ik ≠ m := fun h ↦ by have := congrArg Fin.val h; dsimp only [ik] at this; omega
        exact Set.disjoint_left.mp (htipSeg_disj ik m hne) hpk_tip hzm
      · obtain ⟨⟨j, hj⟩, -, hzj⟩ := Set.mem_iUnion₂.mp hzL2
        exact Set.disjoint_left.mp (hdisj_tip j hj ik le_rfl) hzj hpk_tip
    have hz₀_in_Bc : z₀ ∈ Bᶜ := by
      intro hzB
      have hz₀_cb : z₀ ∈ Metric.closedBall z₀ ε := Metric.mem_closedBall_self hε.le
      rcases hzB with ((hzH | hzHalf) | hzL1) | hzL2
      · exact hball_sub hz₀_cb hzH
      · obtain ⟨t, ht, heq⟩ := (htipHalf_mem_iff ik _).mp hzHalf
        rcases eq_or_lt_of_le ht.1 with rfl | htpos
        · simp only [zero_smul, add_zero] at heq
          exact hball_sub hz₀_cb (heq ▸ subset_filledHull (hp_mem ik))
        · exact (htip_in ik t ⟨htpos, by linarith [ht.2, hh_pos ik]⟩).2 (heq ▸ hz₀_cb)
      · obtain ⟨m, -, hzm⟩ := Set.mem_iUnion₂.mp hzL1
        obtain ⟨t, ht, heq⟩ := (htipSeg_mem_iff m _).mp hzm
        rcases eq_or_lt_of_le ht.1 with rfl | htpos
        · simp only [zero_smul, add_zero] at heq
          exact hball_sub hz₀_cb (heq ▸ subset_filledHull (hp_mem m))
        · exact (htip_in m t ⟨htpos, ht.2⟩).2 (heq ▸ hz₀_cb)
      · obtain ⟨⟨j, hj⟩, -, hzj⟩ := Set.mem_iUnion₂.mp hzL2
        rw [PlanarCurve.toSet_eq] at hzj
        obtain ⟨t, ht, heq⟩ := hzj
        rcases eq_or_lt_of_le ht.1 with rfl | ht0
        · rw [h0 j hj] at heq
          exact hball_sub hz₀_cb (heq ▸ subset_filledHull (hp_mem j))
        · rcases eq_or_lt_of_le ht.2 with rfl | ht1
          · rw [h1 j hj] at heq
            have hnorm : ‖circleMap z₀ ε (θ j hj) - z₀‖ = ε := by
              simpa [dist_eq_norm] using
                Metric.mem_sphere.mp (circleMap_mem_sphere z₀ hε.le (θ j hj))
            rw [heq, sub_self, norm_zero] at hnorm
            linarith
          · exact (hoo j hj t ⟨ht0, ht1⟩).2 (heq ▸ hz₀_cb)
    have hpk_ne_z₀ : pk_end ≠ z₀ := fun hEq ↦
      (htip_in ik (h ik) ⟨hh_pos ik, le_rfl⟩).2 (hEq ▸ Metric.mem_closedBall_self hε.le)
    obtain ⟨γ, hγ0, hγ1, hγ_sub⟩ :=
      exists_simple_polyCurve_in_open_connected hBc_open hBc_conn hpk_in_Bc hz₀_in_Bc hpk_ne_z₀
    have hγ_cont : ContinuousOn γ.gamma (Set.Icc (0 : ℝ) 1) := by
      have hc := γ.ac.continuousOn
      rwa [Set.uIcc_of_le (zero_le_one' ℝ)] at hc
    -- First time `tStar` that `γ` hits `closedBall z₀ ε`.
    let S_cb : Set ℝ := {t ∈ Set.Icc (0 : ℝ) 1 | γ.gamma t ∈ Metric.closedBall z₀ ε}
    have hS_cb_ne : S_cb.Nonempty :=
      ⟨1, ⟨by norm_num, le_rfl⟩, hγ1 ▸ Metric.mem_closedBall_self hε.le⟩
    have hS_cb_closed : IsClosed S_cb :=
      hγ_cont.preimage_isClosed_of_isClosed isClosed_Icc Metric.isClosed_closedBall
    let tStar : ℝ := sInf S_cb
    have htStar_mem : tStar ∈ S_cb := hS_cb_closed.csInf_mem hS_cb_ne ⟨0, fun _ ht ↦ ht.1.1⟩
    have htStar_pos : 0 < tStar := by
      refine lt_of_le_of_ne htStar_mem.1.1 fun h0' ↦ ?_
      have := htStar_mem.2
      rw [← h0', hγ0] at this
      exact (htip_in ik (h ik) ⟨hh_pos ik, le_rfl⟩).2 this
    have hbefore_tStar : ∀ t ∈ Set.Ico (0 : ℝ) tStar, γ.gamma t ∉ Metric.closedBall z₀ ε :=
      fun t ht hmem ↦ (not_le.mpr ht.2) (csInf_le ⟨0, fun _ hs ↦ hs.1.1⟩
        ⟨⟨ht.1, ht.2.le.trans htStar_mem.1.2⟩, hmem⟩)
    have hγ_tStar_sph : γ.gamma tStar ∈ Metric.sphere z₀ ε := by
      rw [Metric.mem_sphere]
      refine le_antisymm (Metric.mem_closedBall.mp htStar_mem.2) ?_
      by_contra hlt
      push Not at hlt
      have hopen_b : IsOpen (Metric.ball z₀ ε) := Metric.isOpen_ball
      have hnhds : Metric.ball z₀ ε ∈ 𝓝 (γ.gamma tStar) := hopen_b.mem_nhds hlt
      have hcont_at : ContinuousWithinAt γ.gamma (Set.Icc (0 : ℝ) 1) tStar :=
        hγ_cont tStar htStar_mem.1
      obtain ⟨r, hr_pos, hr_ball⟩ := Metric.mem_nhdsWithin_iff.mp (hcont_at hnhds)
      let t' : ℝ := max 0 (tStar - r / 2)
      have ht'_lt : t' < tStar := max_lt htStar_pos (by linarith)
      have ht'_mem : t' ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨le_max_left _ _, ht'_lt.le.trans htStar_mem.1.2⟩
      have ht'_dist : dist t' tStar < r := by
        rw [Real.dist_eq, abs_of_neg (by linarith)]
        have : tStar - r / 2 ≤ t' := le_max_right _ _
        linarith
      exact hbefore_tStar t' ⟨le_max_left _ _, ht'_lt⟩
        (Metric.ball_subset_closedBall (hr_ball ⟨ht'_dist, ht'_mem⟩))
    -- Last time `t₀` in `[0, tStar]` that `γ` hits `tipSeg ik`.
    let S_tip : Set ℝ := {t ∈ Set.Icc (0 : ℝ) tStar | γ.gamma t ∈ (tipSeg ik).toSet}
    have hS_tip_ne : S_tip.Nonempty :=
      ⟨0, ⟨le_rfl, htStar_pos.le⟩,
        hγ0 ▸ (htipSeg_mem_iff ik _).mpr ⟨h ik, ⟨(hh_pos ik).le, le_rfl⟩, rfl⟩⟩
    have hS_tip_closed : IsClosed S_tip := by
      have hcont_sub : ContinuousOn γ.gamma (Set.Icc (0 : ℝ) tStar) :=
        hγ_cont.mono (Set.Icc_subset_Icc le_rfl htStar_mem.1.2)
      exact hcont_sub.preimage_isClosed_of_isClosed isClosed_Icc
        (tipSeg ik).isCompact_toSet.isClosed
    let t₀ : ℝ := sSup S_tip
    have ht₀_mem : t₀ ∈ S_tip :=
      hS_tip_closed.csSup_mem hS_tip_ne ⟨tStar, fun _ ht ↦ ht.1.2⟩
    have ht₀_lt : t₀ < tStar := by
      refine lt_of_le_of_ne ht₀_mem.1.2 fun heq ↦ ?_
      have hmem_tip := ht₀_mem.2
      rw [heq] at hmem_tip
      obtain ⟨s, hs, hse⟩ := (htipSeg_mem_iff ik _).mp hmem_tip
      rcases eq_or_lt_of_le hs.1 with rfl | hspos
      · simp only [zero_smul, add_zero] at hse
        exact hball_sub htStar_mem.2 (hse ▸ subset_filledHull (hp_mem ik))
      · exact (htip_in ik s ⟨hspos, hs.2⟩).2 (hse ▸ htStar_mem.2)
    have hafter_t₀ : ∀ t ∈ Set.Ioc t₀ tStar, γ.gamma t ∉ (tipSeg ik).toSet :=
      fun t ht hmem ↦ (not_le.mpr ht.1) (le_csSup ⟨tStar, fun _ hs ↦ hs.1.2⟩
        ⟨⟨ht₀_mem.1.1.trans ht.1.le, ht.2⟩, hmem⟩)
    obtain ⟨δk, hδk_mem, hδk_eq⟩ := (htipSeg_mem_iff ik _).mp ht₀_mem.2
    have hδk_gt_half : h ik / 2 < δk := by
      by_contra hle
      push Not at hle
      have hmem_half : γ.gamma t₀ ∈ (tipHalfSeg ik).toSet :=
        (htipHalf_mem_iff ik _).mpr ⟨δk, ⟨hδk_mem.1, hle⟩, hδk_eq⟩
      have hmem_Bc : γ.gamma t₀ ∈ Bᶜ := hγ_sub (by
        rw [PlanarCurve.toSet_eq]; exact ⟨t₀, ⟨ht₀_mem.1.1, ht₀_mem.1.2.trans htStar_mem.1.2⟩, rfl⟩)
      exact hmem_Bc (Or.inl (Or.inl (Or.inr hmem_half)))
    have hδk_pos : 0 < δk := lt_trans (half_pos (hh_pos ik)) hδk_gt_half
    obtain ⟨θk, hθk_mem, hθk_eq⟩ := exists_angle_Ico_circleMap hγ_tStar_sph
    -- Build the two-piece curve `π_k = [p ik, γ t₀] ++ γ[t₀, tStar]`, rescaled to `[0, 1]`.
    have hpk_ne_t₀ : p ik ≠ γ.gamma t₀ := fun heq ↦ by
      have h0' : δk • ν ik = 0 := by
        have := congrArg (· - p ik) (heq.trans hδk_eq); simpa using this.symm
      exact (smul_ne_zero hδk_pos.ne' (hν_ne ik)) h0'
    let seg_k : PlanarCurve := segCurve (p ik) (γ.gamma t₀) hpk_ne_t₀
    let tail_k : PlanarCurve := γ.subarc ht₀_mem.1.1 ht₀_lt htStar_mem.1.2
    let Lk : List PlanarCurve := [seg_k, tail_k]
    have hLk_ne : Lk ≠ [] := by simp [Lk]
    have hLk_ch : IsCurveChain Lk := by
      rw [isCurveChain_iff]
      intro r hr
      have hr0 : r = 0 := by simp [Lk] at hr; omega
      subst hr0
      simp [Lk, seg_k, tail_k, segCurve_gamma]
    have hseg_k_sub : seg_k.toSet ⊆ (tipSeg ik).toSet := by
      intro z hz
      rw [segCurve_toSet, segment_eq_image'] at hz
      obtain ⟨s, hs, rfl⟩ := hz
      refine (htipSeg_mem_iff ik _).mpr ⟨s * δk, ⟨mul_nonneg hs.1 hδk_pos.le,
        by nlinarith [hs.2, hδk_mem.2]⟩, ?_⟩
      simp only [hδk_eq, add_sub_cancel_left, mul_smul]
    have hLk_inj : Set.InjOn (concatCurve Lk) (Set.Icc (0 : ℝ) (Lk.length : ℝ)) := by
      have hlen2 : (Lk.length : ℝ) = 2 := by simp [Lk]
      intro s hs t ht heq
      rw [hlen2] at hs ht
      have hseg_val : ∀ u ∈ Set.Icc (0 : ℝ) 1, concatCurve Lk u = seg_k.gamma u := by
        intro u hu
        have := concatCurve_apply_of_mem_Icc hLk_ch (j := 0) (by simp [Lk]) (by simpa using hu)
        simpa [Lk] using this
      have htail_val : ∀ u ∈ Set.Icc (1 : ℝ) 2, concatCurve Lk u = tail_k.gamma (u - 1) := by
        intro u hu
        have := concatCurve_apply_of_mem_Icc hLk_ch (j := 1) (by simp [Lk])
          (by simpa [show (1 : ℝ) + 1 = 2 by norm_num] using hu)
        simpa [Lk] using this
      have hcross : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Ioc (1 : ℝ) 2,
          concatCurve Lk u ≠ concatCurve Lk v := by
        intro u hu v hv hEq
        rw [hseg_val u hu, htail_val v ⟨hv.1.le, hv.2⟩] at hEq
        have hu_tip : seg_k.gamma u ∈ (tipSeg ik).toSet :=
          hseg_k_sub (seg_k.toSet_eq ▸ ⟨u, hu, rfl⟩)
        have hv_mem : AffineMap.lineMap t₀ tStar (v - 1) ∈ Set.Ioc t₀ tStar := by
          simp only [AffineMap.lineMap_apply_ring']
          exact ⟨by nlinarith [hv.1, ht₀_lt], by nlinarith [hv.2, ht₀_lt]⟩
        simp only [tail_k, PlanarCurve.subarc_gamma] at hEq
        exact hafter_t₀ _ hv_mem (hEq ▸ hu_tip)
      rcases le_or_gt s 1 with hs1 | hs1 <;> rcases le_or_gt t 1 with ht1 | ht1
      · rw [hseg_val s ⟨hs.1, hs1⟩, hseg_val t ⟨ht.1, ht1⟩] at heq
        exact seg_k.inj ⟨hs.1, hs1⟩ ⟨ht.1, ht1⟩ heq
      · exact absurd heq (hcross s ⟨hs.1, hs1⟩ t ⟨ht1, ht.2⟩)
      · exact absurd heq.symm (hcross t ⟨ht.1, ht1⟩ s ⟨hs1, hs.2⟩)
      · rw [htail_val s ⟨hs1.le, hs.2⟩, htail_val t ⟨ht1.le, ht.2⟩] at heq
        have := tail_k.inj ⟨by linarith, by linarith [hs.2]⟩ ⟨by linarith, by linarith [ht.2]⟩ heq
        linarith
    let πk : PlanarCurve := rescaleCurveChain Lk hLk_ne hLk_ch hLk_inj
    have hπk_toSet : πk.toSet = seg_k.toSet ∪ γ.gamma '' Set.Icc t₀ tStar := by
      rw [rescaleCurveChain_toSet]
      ext z
      simp [Lk, tail_k, PlanarCurve.subarc_toSet]
    have hπk_0 : πk.gamma 0 = p ik := by
      rw [rescaleCurveChain_gamma, zero_mul, concatCurve_zero hLk_ne]
      simp [Lk, seg_k, segCurve_gamma]
    have hπk_1 : πk.gamma 1 = circleMap z₀ ε θk := by
      rw [rescaleCurveChain_gamma, one_mul, concatCurve_length hLk_ch hLk_ne]
      simpa [Lk, tail_k] using hθk_eq.symm
    have hπk_tip : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2 : ℝ), πk.gamma t = p ik + (2 * t * δk) • ν ik := by
      intro t ht
      rw [rescaleCurveChain_gamma]
      have hlen2 : (Lk.length : ℝ) = 2 := by simp [Lk]
      rw [hlen2]
      have h2t : t * 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hval := concatCurve_apply_of_mem_Icc hLk_ch (j := 0) (t := t * 2) (by simp [Lk])
        (by simpa using h2t)
      simp only [Nat.cast_zero, sub_zero, Lk, List.getElem_cons_zero] at hval
      rw [hval]
      simp only [seg_k, segCurve_gamma, hδk_eq, add_sub_cancel_left]
      rw [← mul_smul]; ring_nf
    have hπk_oo : ∀ t ∈ Set.Ioo (0 : ℝ) 1, πk.gamma t ∈ U \ Metric.closedBall z₀ ε := by
      intro t ht
      by_cases ht_half : t ≤ 1 / 2
      · rw [hπk_tip t ⟨ht.1.le, ht_half⟩]
        exact htip_in ik (2 * t * δk)
          ⟨mul_pos (mul_pos zero_lt_two ht.1) hδk_pos, by nlinarith [ht_half, hδk_mem.2]⟩
      · push Not at ht_half
        rw [rescaleCurveChain_gamma]
        have hlen2 : (Lk.length : ℝ) = 2 := by simp [Lk]
        rw [hlen2]
        have hu : t * 2 - 1 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith [ht.2]⟩
        have hval := concatCurve_apply_of_mem_Icc hLk_ch (j := 1) (t := t * 2) (by simp [Lk])
          (by constructor <;> [simp; simp] <;> linarith [ht.2])
        rw [hval]
        simp only [Nat.cast_one, Lk, List.getElem_cons_succ, List.getElem_cons_zero, tail_k,
          PlanarCurve.subarc_gamma]
        let s := AffineMap.lineMap t₀ tStar (t * 2 - 1)
        have hs_lt : s < tStar := by
          simp only [s, AffineMap.lineMap_apply_ring']; nlinarith [hu.2, ht₀_lt]
        have hs_ge : 0 ≤ s := by
          simp only [s, AffineMap.lineMap_apply_ring']; nlinarith [hu.1, ht₀_mem.1.1, ht₀_lt]
        have hs_in_B : γ.gamma s ∈ Bᶜ := hγ_sub (by
          rw [PlanarCurve.toSet_eq]; exact ⟨s, ⟨hs_ge, hs_lt.le.trans htStar_mem.1.2⟩, rfl⟩)
        exact ⟨fun hH ↦ hs_in_B (Or.inl (Or.inl (Or.inl hH))),
          hbefore_tStar s ⟨hs_ge, hs_lt⟩⟩
    have hπk_disj_prev : ∀ j (hj : j.1 < k), Disjoint πk.toSet (π j hj).toSet := by
      intro j hj
      rw [hπk_toSet, Set.disjoint_union_left]
      refine ⟨(hdisj_tip j hj ik le_rfl).symm.mono_left hseg_k_sub, ?_⟩
      rw [Set.disjoint_left]
      rintro z ⟨s, hs, rfl⟩ hzj
      have hs_Bc : γ.gamma s ∈ Bᶜ := hγ_sub (by
        rw [PlanarCurve.toSet_eq]
        exact ⟨s, ⟨ht₀_mem.1.1.trans hs.1, hs.2.trans htStar_mem.1.2⟩, rfl⟩)
      have hj_L2 : (⟨j, hj⟩ : {x : Fin n // x.1 < k}) ∈ L2 := by
        simp only [L2, List.mem_map, List.mem_attach, true_and, Subtype.exists]
        exact ⟨j, List.mem_filter.mpr ⟨List.mem_finRange j, decide_eq_true hj⟩, rfl⟩
      exact hs_Bc (Or.inr (Set.mem_iUnion₂.mpr ⟨⟨j, hj⟩, hj_L2, hzj⟩))
    have hπk_disj_future : ∀ m : Fin n, k + 1 ≤ m.1 → Disjoint πk.toSet (tipSeg m).toSet := by
      intro m hm
      rw [hπk_toSet, Set.disjoint_union_left]
      refine ⟨(htipSeg_disj ik m (fun h ↦ by
        have := congrArg Fin.val h; dsimp only [ik] at this; omega)).mono_left hseg_k_sub, ?_⟩
      rw [Set.disjoint_left]
      rintro z ⟨s, hs, rfl⟩ hzm
      have hs_Bc : γ.gamma s ∈ Bᶜ := hγ_sub (by
        rw [PlanarCurve.toSet_eq]
        exact ⟨s, ⟨ht₀_mem.1.1.trans hs.1, hs.2.trans htStar_mem.1.2⟩, rfl⟩)
      have hm_L1 : m ∈ L1 := List.mem_filter.mpr ⟨List.mem_finRange m, decide_eq_true (by omega)⟩
      exact hs_Bc (Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨m, hm_L1, hzm⟩)))
    -- Extend `(θ, π, δ)` from `k` to `k + 1`.
    refine ⟨fun j hj ↦ if hlt : j.1 < k then θ j hlt else θk,
      fun j hj ↦ if hlt : j.1 < k then π j hlt else πk,
      fun j hj ↦ if hlt : j.1 < k then δ j hlt else δk,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro j hj; dsimp only; split_ifs with hlt
      · exact hθ j hlt
      · exact hθk_mem
    · intro j hj; dsimp only; split_ifs with hlt
      · exact hδ j hlt
      · have hjeq : j = ik := Fin.ext (by dsimp only [ik]; omega)
        rw [hjeq]; exact ⟨hδk_pos, hδk_mem.2⟩
    · intro j hj; dsimp only; split_ifs with hlt
      · exact h0 j hlt
      · have hjeq : j = ik := Fin.ext (by dsimp only [ik]; omega)
        rw [hjeq]; exact hπk_0
    · intro j hj; dsimp only; split_ifs with hlt
      · exact h1 j hlt
      · exact hπk_1
    · intro j hj t ht; dsimp only; split_ifs with hlt
      · exact hoo j hlt t ht
      · exact hπk_oo t ht
    · intro j hj t ht; dsimp only; split_ifs with hlt
      · exact htip j hlt t ht
      · have hjeq : j = ik := Fin.ext (by dsimp only [ik]; omega)
        rw [hjeq]; exact hπk_tip t ht
    · intro j₁ hj₁ j₂ hj₂ hne
      dsimp only
      by_cases h1' : j₁.1 < k <;> by_cases h2' : j₂.1 < k <;> simp only [h1', h2', ↓reduceDIte]
      · exact hdisj j₁ h1' j₂ h2' hne
      · exact (hπk_disj_prev j₁ h1').symm
      · exact hπk_disj_prev j₂ h2'
      · exact absurd (Fin.ext (by omega)) hne
    · intro j hj m hm
      dsimp only; split_ifs with hlt
      · exact hdisj_tip j hlt m (by omega)
      · exact hπk_disj_future m hm

end DisjointFeelers

/-! ### Conformal inversion `z ↦ (z - z₀)⁻¹` -/

section ConformalInversion

/-- Conformal inversion `z ↦ (z - z₀)⁻¹` applied to a `PlanarCurve` avoiding `z₀`. -/
noncomputable def PlanarCurve.invert (c : PlanarCurve) (z₀ : ℂ) (hz₀ : z₀ ∉ c.toSet) :
    PlanarCurve where
  gamma t := (c.gamma t - z₀)⁻¹
  ac := by
    have hsub : AbsolutelyContinuousOnInterval (fun t ↦ c.gamma t - z₀) 0 1 :=
      c.ac.fun_sub (LipschitzWith.const (α := ℝ) z₀).lipschitzOnWith.absolutelyContinuousOnInterval
    exact hsub.comp_of_contDiffAt (φ := fun w : ℂ ↦ w⁻¹) fun w hw ↦ by
      rcases hw with ⟨t, ht, rfl⟩
      rw [Set.uIcc_of_le (zero_le_one' ℝ)] at ht
      have hne : c.gamma t - z₀ ≠ 0 := sub_ne_zero.mpr fun h ↦
        hz₀ (c.toSet_eq ▸ ⟨t, ht, h⟩)
      exact (contDiffAt_inv (𝕜 := ℂ) hne).restrict_scalars ℝ
  inj := by
    intro t₁ ht₁ t₂ ht₂ heq
    exact c.inj ht₁ ht₂ (sub_left_inj.mp (inv_injective heq))

@[simp]
theorem PlanarCurve.invert_gamma (c : PlanarCurve) (z₀ : ℂ) (hz₀ : z₀ ∉ c.toSet) (t : ℝ) :
    (c.invert z₀ hz₀).gamma t = (c.gamma t - z₀)⁻¹ := by
  rfl

theorem PlanarCurve.invert_toSet (c : PlanarCurve) (z₀ : ℂ) (hz₀ : z₀ ∉ c.toSet) :
    (c.invert z₀ hz₀).toSet = (fun z : ℂ ↦ (z - z₀)⁻¹) '' c.toSet := by
  rw [PlanarCurve.toSet_eq, PlanarCurve.toSet_eq, Set.image_image]
  rfl

theorem PlanarCurve.invert_openInterior (c : PlanarCurve) (z₀ : ℂ) (hz₀ : z₀ ∉ c.toSet) :
    (c.invert z₀ hz₀).openInterior = (fun z : ℂ ↦ (z - z₀)⁻¹) '' c.openInterior := by
  ext w
  simp only [PlanarCurve.mem_openInterior_iff, Set.mem_image, PlanarCurve.invert_gamma]
  constructor
  · rintro ⟨t, ht, rfl⟩; exact ⟨c.gamma t, ⟨t, ht, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩; exact ⟨t, ht, rfl⟩

/-- Derivative of an inverted curve: orientation-preserving scaling by `-(γ t₀ - z₀)⁻²`. -/
theorem PlanarCurve.hasDerivAt_invert (c : PlanarCurve) {z₀ : ℂ} (hz₀ : z₀ ∉ c.toSet)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0 : ℝ) 1) {v : ℂ} (hd : HasDerivAt c.gamma v t₀) :
    HasDerivAt (c.invert z₀ hz₀).gamma (-((c.gamma t₀ - z₀) ^ 2)⁻¹ * v) t₀ := by
  have hne : c.gamma t₀ - z₀ ≠ 0 := sub_ne_zero.mpr fun h ↦ hz₀ (c.toSet_eq ▸ ⟨t₀, ht₀, h⟩)
  have h1 : HasDerivAt (fun s : ℝ ↦ c.gamma s - z₀) v t₀ := hd.sub_const z₀
  have h2 : HasDerivAt (fun w : ℂ ↦ w⁻¹) (-((c.gamma t₀ - z₀) ^ 2)⁻¹) (c.gamma t₀ - z₀) :=
    hasDerivAt_inv hne
  have hcomp := (h2.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t₀ h1
  simpa [Function.comp_def, ContinuousLinearMap.smulRight_apply, PlanarCurve.invert,
    mul_comm] using hcomp

/-- Conformal inversion maps `ℂ \ closedBall z₀ ε` into `ball 0 (1 / ε)`. -/
theorem invert_mem_ball_iff {z₀ z : ℂ} {ε : ℝ} (hε : 0 < ε) (hz : z ≠ z₀) :
    (z - z₀)⁻¹ ∈ Metric.ball (0 : ℂ) (1 / ε) ↔ z ∉ Metric.closedBall z₀ ε := by
  have hpos : 0 < ‖z - z₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz)
  rw [Metric.mem_ball, Metric.mem_closedBall, dist_zero_right, dist_eq_norm, norm_inv, not_le,
    one_div, inv_lt_inv₀ hpos hε]

/-- Conformal inversion maps `circleMap z₀ ε θ` to `circleMap 0 (1 / ε) (-θ)`. -/
theorem invert_circleMap {z₀ : ℂ} {ε : ℝ} (θ : ℝ) :
    (circleMap z₀ ε θ - z₀)⁻¹ = circleMap 0 (1 / ε) (-θ) := by
  simp only [circleMap, add_sub_cancel_left, zero_add, mul_inv, one_div,
    ← Complex.exp_neg, Complex.ofReal_neg, Complex.ofReal_inv, neg_mul]

end ConformalInversion

end Papers.arxiv_2402_17322
