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

public import Papers.arxiv_2402_17322.LineArrangementDual
public import Papers.arxiv_2402_17322.PolygonalWinding

import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Telescoping Winding Number of Arrangement Face-Weight Circulations

This module proves the exact telescoping winding-number theorem `sum_faceEdgeCoeff_signedRayCross`
for any integer face weight `χ : ConnectedComponents ↥Kᶜ → ℤ` vanishing on `outerFace` in a
straight-line segment arrangement `L : Finset ClosedSegment`:
```
∑ e ∈ elemSegments L, faceEdgeCoeff L χ e * signedRayCross e.p e.q q = χ (faceOf q)
```
In particular, taking `χ` to be the indicator of all bounded faces (`face ≠ outerFace`), the
resulting signed boundary circulation evaluates to `1` on every point `q` enclosed by `L` and `0`
outside `TauCeti.filledHull K`, with support contained strictly in the elementary boundary edges
incident to `outerFace`.
-/

public section

namespace Papers.arxiv_2402_17322

open Complex Filter Metric Set Topology

section ArrangementCirculation

private theorem sort_le_idx {S : Finset ℝ} {i j : ℕ} (hi : i < (S.sort (· ≤ ·)).length)
    (hj : j < (S.sort (· ≤ ·)).length) (hij : i ≤ j) :
    (S.sort (· ≤ ·))[i]'hi ≤ (S.sort (· ≤ ·))[j]'hj := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_refl _
  · exact List.pairwise_iff_getElem.mp (Finset.pairwise_sort S (· ≤ ·)) i j hi hj hlt

private theorem sort_lt_idx {S : Finset ℝ} {i j : ℕ} (hi : i < (S.sort (· ≤ ·)).length)
    (hj : j < (S.sort (· ≤ ·)).length) (hij : i < j) :
    (S.sort (· ≤ ·))[i]'hi < (S.sort (· ≤ ·))[j]'hj := by
  have hle := sort_le_idx hi hj hij.le
  have hne : (S.sort (· ≤ ·))[i]'hi ≠ (S.sort (· ≤ ·))[j]'hj := fun heq ↦
    hij.ne ((List.Nodup.getElem_inj_iff (Finset.sort_nodup S (· ≤ ·))).mp heq)
  exact lt_of_le_of_ne hle hne

private theorem lineMap_re_eq (a b : ℂ) (t : ℝ) :
    (AffineMap.lineMap a b t).re = a.re + t * (b.re - a.re) := by
  rw [AffineMap.lineMap_apply_module]
  simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  ring

private theorem sum_fin_sub_telescope {m : ℕ} (g : Fin (m + 1) → ℤ) :
    ∑ k : Fin m, (g k.castSucc - g k.succ) = g 0 - g (Fin.last m) := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    have hrec := ih (fun i : Fin (n + 1) ↦ g i.castSucc)
    simp only [Fin.castSucc_zero] at hrec
    simp only [Fin.succ_castSucc]
    rw [hrec]
    simp only [Fin.succ_last]
    ring

private theorem eventually_sum_faceEdgeCoeff_eq (L : Finset ClosedSegment)
    (χ : ConnectedComponents ↥(unionObjects ClosedSegment.toSet L)ᶜ → ℤ)
    {z : ℂ} (hz : z ∈ (unionObjects ClosedSegment.toSet L)ᶜ) :
    ∀ᶠ w in 𝓝 z,
      (∑ e ∈ elemSegments L, faceEdgeCoeff L χ e * signedRayCross e.p e.q w) =
      (∑ e ∈ elemSegments L, faceEdgeCoeff L χ e * signedRayCross e.p e.q z) := by
  classical
  have hev_each : ∀ᶠ w in 𝓝 z, ∀ e ∈ elemSegments L,
      signedRayCross e.p e.q w - signedRayCross e.p e.q z =
        if w.im < z.im then
          (if e.q.im = z.im ∧ z.re < e.q.re then (1 : ℤ) else 0) -
          (if e.p.im = z.im ∧ z.re < e.p.re then (1 : ℤ) else 0)
        else 0 := by
    refine (Filter.eventually_all_finset (elemSegments L)).mpr fun e he ↦ ?_
    have hz_not : z ∉ segment ℝ e.p e.q := fun hmem ↦ by
      apply hz
      rw [← unionObjects_elemSegments L]
      exact mem_unionObjects_iff.mpr ⟨e, he, e.toSet_eq ▸ hmem⟩
    exact eventually_signedRayCross_sub e.p e.q z hz_not
  filter_upwards [hev_each] with w hw
  suffices hdiff :
      (∑ e ∈ elemSegments L, faceEdgeCoeff L χ e * signedRayCross e.p e.q w) -
      (∑ e ∈ elemSegments L, faceEdgeCoeff L χ e * signedRayCross e.p e.q z) = 0 by omega
  rw [← Finset.sum_sub_distrib]
  have hrew : ∑ e ∈ elemSegments L,
      (faceEdgeCoeff L χ e * signedRayCross e.p e.q w -
       faceEdgeCoeff L χ e * signedRayCross e.p e.q z) =
      ∑ e ∈ elemSegments L,
        faceEdgeCoeff L χ e * (signedRayCross e.p e.q w - signedRayCross e.p e.q z) :=
    Finset.sum_congr rfl fun e _ ↦ by ring
  rw [hrew]
  by_cases hlt : w.im < z.im
  · let V_ray : Finset ℂ := (segArrVerts L).filter fun v ↦ v.im = z.im ∧ z.re < v.re
    have hterm : ∀ e ∈ elemSegments L,
        faceEdgeCoeff L χ e * (signedRayCross e.p e.q w - signedRayCross e.p e.q z) =
        ∑ v ∈ V_ray,
          ((if e.q = v then faceEdgeCoeff L χ e else 0) -
           (if e.p = v then faceEdgeCoeff L χ e else 0)) := by
      intro e he
      rw [hw e he]
      simp only [hlt, ↓reduceIte]
      have hverts := elemSegment_endpoints_mem_verts he
      have hq_sum : (if e.q.im = z.im ∧ z.re < e.q.re then faceEdgeCoeff L χ e else 0) =
          ∑ v ∈ V_ray, if e.q = v then faceEdgeCoeff L χ e else 0 := by
        by_cases hc : e.q.im = z.im ∧ z.re < e.q.re
        · have hqV : e.q ∈ V_ray := Finset.mem_filter.mpr ⟨hverts.2, hc⟩
          simp [hc, hqV]
        · have hqV : e.q ∉ V_ray := fun h ↦ hc (Finset.mem_filter.mp h).2
          simp [hc, hqV]
      have hp_sum : (if e.p.im = z.im ∧ z.re < e.p.re then faceEdgeCoeff L χ e else 0) =
          ∑ v ∈ V_ray, if e.p = v then faceEdgeCoeff L χ e else 0 := by
        by_cases hc : e.p.im = z.im ∧ z.re < e.p.re
        · have hpV : e.p ∈ V_ray := Finset.mem_filter.mpr ⟨hverts.1, hc⟩
          simp [hc, hpV]
        · have hpV : e.p ∉ V_ray := fun h ↦ hc (Finset.mem_filter.mp h).2
          simp [hc, hpV]
      rw [Finset.sum_sub_distrib, ← hq_sum, ← hp_sum]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
    refine Finset.sum_eq_zero fun v hv ↦ ?_
    have hv_arr : v ∈ segArrVerts L := (Finset.mem_filter.mp hv).1
    have hdiv := sum_faceEdgeCoeff_div_eq_zero L χ hv_arr
    have hneg : ∑ e ∈ elemSegments L,
        ((if e.q = v then faceEdgeCoeff L χ e else 0) -
         (if e.p = v then faceEdgeCoeff L χ e else 0)) =
        -(∑ e ∈ elemSegments L,
          ((if e.p = v then faceEdgeCoeff L χ e else 0) -
           (if e.q = v then faceEdgeCoeff L χ e else 0))) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun e _ ↦ by ring
    rw [hneg, hdiv, neg_zero]
  · refine Finset.sum_eq_zero fun e he ↦ ?_
    rw [hw e he]
    simp [hlt]

/-- **Telescoping winding number of an arrangement face-weight circulation**: for any straight-line
arrangement `L` and integer face weight `χ` vanishing on `outerFace`, the signed horizontal-ray
winding sum weighted by `faceEdgeCoeff L χ` recovers `χ (faceOf q)` at every `q ∈ Kᶜ`. -/
theorem sum_faceEdgeCoeff_signedRayCross (L : Finset ClosedSegment)
    (χ : ConnectedComponents ↥(unionObjects ClosedSegment.toSet L)ᶜ → ℤ)
    (hχ_out : χ (outerFace (unionObjects ClosedSegment.toSet L)
      (isCompact_unionObjects fun s _ ↦ s.isCompact_toSet)) = 0)
    {q : ℂ} (hq : q ∈ (unionObjects ClosedSegment.toSet L)ᶜ) :
    ∑ e ∈ elemSegments L, faceEdgeCoeff L χ e * signedRayCross e.p e.q q =
      χ (ConnectedComponents.mk (⟨q, hq⟩ : ↥(unionObjects ClosedSegment.toSet L)ᶜ)) := by
  classical
  let K : Set ℂ := unionObjects ClosedSegment.toSet L
  have hK_comp : IsCompact K := isCompact_unionObjects fun s _ ↦ s.isCompact_toSet
  have hK_closed : IsClosed K := hK_comp.isClosed
  let F : ℂ → ℤ := fun z ↦ ∑ e ∈ elemSegments L, faceEdgeCoeff L χ e * signedRayCross e.p e.q z
  -- Step 1: `F` is constant on `connectedComponentIn Kᶜ q`.
  have hF_const : ∀ z ∈ connectedComponentIn Kᶜ q, F z = F q := by
    intro z hz
    let C := connectedComponentIn Kᶜ q
    let U : Set ℂ := {w | w ∈ Kᶜ ∧ F w = F q}
    let V : Set ℂ := {w | w ∈ Kᶜ ∧ F w ≠ F q}
    have hU_open : IsOpen U := by
      rw [isOpen_iff_mem_nhds]
      intro w ⟨hwK, hwF⟩
      have hev := Filter.inter_mem (hK_closed.isOpen_compl.mem_nhds hwK)
        (eventually_sum_faceEdgeCoeff_eq L χ hwK)
      filter_upwards [hev] with u ⟨huK, huF⟩
      exact ⟨huK, huF.trans hwF⟩
    have hV_open : IsOpen V := by
      rw [isOpen_iff_mem_nhds]
      intro w ⟨hwK, hwF⟩
      have hev := Filter.inter_mem (hK_closed.isOpen_compl.mem_nhds hwK)
        (eventually_sum_faceEdgeCoeff_eq L χ hwK)
      filter_upwards [hev] with u ⟨huK, huF⟩
      change F u = F w at huF
      exact ⟨huK, by rwa [huF]⟩
    have hcov : C ⊆ U ∪ V := fun w hw ↦ by
      by_cases heq : F w = F q
      · exact Or.inl ⟨connectedComponentIn_subset Kᶜ q hw, heq⟩
      · exact Or.inr ⟨connectedComponentIn_subset Kᶜ q hw, heq⟩
    by_contra hne
    have hne1 : (C ∩ U).Nonempty := ⟨q, mem_connectedComponentIn hq, hq, rfl⟩
    have hne2 : (C ∩ V).Nonempty := ⟨z, hz, connectedComponentIn_subset Kᶜ q hz, hne⟩
    obtain ⟨w, -, ⟨-, hw1⟩, ⟨-, hw2⟩⟩ :=
      isPreconnected_connectedComponentIn U V hU_open hV_open hcov hne1 hne2
    exact hw2 hw1
  -- Step 2: Pick a generic point `q'` in the same face avoiding all vertex heights.
  set f₀ : ConnectedComponents ↥Kᶜ := ConnectedComponents.mk ⟨q, hq⟩
  have hq_face : q ∈ faceSet f₀ := mem_faceSet_iff.mpr ⟨hq, rfl⟩
  obtain ⟨δ, hδ, hball_f0⟩ := Metric.isOpen_iff.mp (isOpen_faceSet hK_closed f₀) q hq_face
  have hbad_fin : ((segArrVerts L).image Complex.im : Set ℝ).Finite :=
    Finset.finite_toSet _
  obtain ⟨y', hy'_Ioo, hy'_good⟩ :=
    ((Set.Ioo_infinite (by linarith : q.im - δ < q.im + δ)).sdiff hbad_fin).nonempty
  set q' : ℂ := ⟨q.re, y'⟩
  have hq'_ball : q' ∈ Metric.ball q δ := by
    rw [Metric.mem_ball, Complex.dist_eq]
    have hsub : q' - q = ((y' - q.im : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [q']
    rw [hsub, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    exact ⟨by linarith [hy'_Ioo.1], by linarith [hy'_Ioo.2]⟩
  have hq'_face : q' ∈ faceSet f₀ := hball_f0 hq'_ball
  have hq'_compl : q' ∈ Kᶜ := faceSet_subset_compl f₀ hq'_face
  have hq'_cc : q' ∈ connectedComponentIn Kᶜ q := by
    rwa [← faceSet_mk_eq_connectedComponentIn hq]
  have hFq_eq : F q = F q' := (hF_const q' hq'_cc).symm
  have hq'_im_ne : ∀ v ∈ segArrVerts L, q'.im ≠ v.im := by
    intro v hv heq
    apply hy'_good
    exact Finset.mem_image.mpr ⟨v, hv, heq.symm⟩
  -- Step 3: Choose `R > 0` strictly east of `K`, so `q' + R ∈ faceSet (outerFace K hK_comp)`.
  obtain ⟨M, hM⟩ := hK_comp.isBounded.subset_closedBall (0 : ℂ)
  set R : ℝ := max M 0 + |q'.re| + 1
  have hR_pos : 0 < R := by
    have : 0 ≤ max M 0 := le_max_right _ _
    have : 0 ≤ |q'.re| := abs_nonneg _
    linarith
  have hK_re_lt : ∀ w ∈ K, w.re < q'.re + R := by
    intro w hw
    have hnw : ‖w‖ ≤ M := by
      have := hM hw; rwa [Metric.mem_closedBall, dist_zero_right] at this
    have hre : w.re ≤ ‖w‖ := Complex.re_le_norm w
    have hM_le : M ≤ max M 0 := le_max_left _ _
    have hqre : -|q'.re| ≤ q'.re := neg_abs_le _
    linarith
  have hqR_outer : q' + (R : ℂ) ∈ faceSet (outerFace K hK_comp) := by
    rw [faceSet_outerFace K hK_comp]
    intro hmem
    have hbd : Bornology.IsBounded (connectedComponentIn Kᶜ (q' + (R : ℂ))) :=
      TauCeti.mem_filledHull_iff.mp hmem
    obtain ⟨B, hB⟩ := hbd.subset_closedBall (0 : ℂ)
    let ray : Set ℂ := (fun t : ℝ ↦ q' + (t : ℂ)) '' Set.Ici R
    have hray_conn : IsPreconnected ray :=
      isPreconnected_Ici.image _ (by fun_prop)
    have hray_sub : ray ⊆ Kᶜ := by
      rintro _ ⟨t, ht, rfl⟩ hwK
      have hlt := hK_re_lt _ hwK
      simp only [Complex.add_re, Complex.ofReal_re] at hlt
      linarith [Set.mem_Ici.mp ht]
    have hray_in : ray ⊆ connectedComponentIn Kᶜ (q' + (R : ℂ)) :=
      hray_conn.subset_connectedComponentIn ⟨R, le_refl R, rfl⟩ hray_sub
    set t_big : ℝ := max R (max B 0 + |q'.re| + 1)
    have ht_mem : q' + (t_big : ℂ) ∈ closedBall (0 : ℂ) B :=
      hB (hray_in ⟨t_big, le_max_left _ _, rfl⟩)
    rw [Metric.mem_closedBall, dist_zero_right] at ht_mem
    have hre : (q' + (t_big : ℂ)).re ≤ ‖q' + (t_big : ℂ)‖ := Complex.re_le_norm _
    simp only [Complex.add_re, Complex.ofReal_re] at hre
    have h1 : max B 0 + |q'.re| + 1 ≤ t_big := le_max_right _ _
    have h2 : B ≤ max B 0 := le_max_left _ _
    have h3 : -|q'.re| ≤ q'.re := neg_abs_le _
    linarith
  -- Step 4: Characterize crossings of the horizontal ray `t ↦ q' + t` with `K`.
  let E_cross : Finset ClosedSegment :=
    (elemSegments L).filter fun e ↦ Cslib.Polygonal.RayCrosses e.p e.q q'
  let crossTime : ClosedSegment → ℝ := fun e ↦
    Cslib.Polygonal.horizontalIntercept e.p e.q q'.im - q'.re
  have hcross_props : ∀ e ∈ E_cross,
      0 < crossTime e ∧ crossTime e < R ∧
      q' + (crossTime e : ℂ) ∈ openSegment ℝ e.p e.q ∧
      e.p.im ≠ e.q.im := by
    intro e he
    obtain ⟨he_elem, hrc⟩ := Finset.mem_filter.mp he
    have hverts := elemSegment_endpoints_mem_verts he_elem
    have hp_ne := hq'_im_ne e.p hverts.1
    have hq_ne := hq'_im_ne e.q hverts.2
    obtain ⟨s, hs_Ioo, hs_im, hs_re⟩ := (rayCrosses_iff_exists_Ioo_of_im_ne hp_ne hq_ne).mp hrc
    have him_ne : e.p.im ≠ e.q.im := fun heq ↦ Cslib.Polygonal.not_rayCrosses_of_im_eq heq q' hrc
    have hden : e.q.im - e.p.im ≠ 0 := sub_ne_zero.mpr him_ne.symm
    have hs_eq : s = (q'.im - e.p.im) / (e.q.im - e.p.im) := by
      rw [Cslib.Polygonal.lineMap_im] at hs_im
      exact (eq_div_iff hden).mpr (by linarith)
    have hpt_eq : q' + (crossTime e : ℂ) = AffineMap.lineMap e.p e.q s := by
      apply Complex.ext
      · simp only [crossTime, Complex.add_re, Complex.ofReal_re,
          Cslib.Polygonal.horizontalIntercept, lineMap_re_eq, hs_eq]
        ring
      · simp only [Complex.add_im, Complex.ofReal_im, add_zero, hs_im]
    have hopen : q' + (crossTime e : ℂ) ∈ openSegment ℝ e.p e.q := by
      rw [hpt_eq]
      refine ⟨1 - s, s, by linarith [hs_Ioo.2], hs_Ioo.1, by ring, ?_⟩
      exact (AffineMap.lineMap_apply_module e.p e.q s).symm
    have hpos : 0 < crossTime e := by
      have hre_eq : (AffineMap.lineMap e.p e.q s).re = q'.re + crossTime e := by
        rw [← hpt_eq]; simp
      linarith
    have hltR : crossTime e < R := by
      have hmemK : q' + (crossTime e : ℂ) ∈ K := by
        dsimp only [K]; rw [← unionObjects_elemSegments L]
        exact mem_unionObjects_iff.mpr
          ⟨e, he_elem, e.toSet_eq ▸ openSegment_subset_segment ℝ _ _ hopen⟩
      have hlt := hK_re_lt _ hmemK
      simp only [Complex.add_re, Complex.ofReal_re] at hlt
      linarith
    exact ⟨hpos, hltR, hopen, him_ne⟩
  have hcross_inj : Set.InjOn crossTime (E_cross : Set ClosedSegment) := by
    intro e₁ h1 e₂ h2 heq
    by_contra hne
    have hm1 : e₁ ∈ elemSegments L := (Finset.mem_filter.mp h1).1
    have hm2 : e₂ ∈ elemSegments L := (Finset.mem_filter.mp h2).1
    have ho1 := (hcross_props e₁ h1).2.2.1
    have ho2 := (hcross_props e₂ h2).2.2.1
    rw [← heq] at ho2
    exact Set.disjoint_left.mp (elemSegment_open_disjoint_other hm1 hm2 hne) ho1
      (e₂.toSet_eq ▸ openSegment_subset_segment ℝ _ _ ho2)
  have hray_mem_K_iff : ∀ t ∈ Set.Icc (0 : ℝ) R,
      q' + (t : ℂ) ∈ K ↔ ∃ e ∈ E_cross, crossTime e = t := by
    intro t ht
    constructor
    · intro hmemK
      dsimp only [K] at hmemK
      rw [← unionObjects_elemSegments L, mem_unionObjects_iff] at hmemK
      obtain ⟨e, he_elem, hmem_e⟩ := hmemK
      have hverts := elemSegment_endpoints_mem_verts he_elem
      have hp_ne := hq'_im_ne e.p hverts.1
      have hq_ne := hq'_im_ne e.q hverts.2
      rw [e.toSet_eq, segment_eq_image] at hmem_e
      obtain ⟨s, hs_Icc, hs_eq⟩ := hmem_e
      dsimp only at hs_eq
      have hline : AffineMap.lineMap e.p e.q s = q' + (t : ℂ) := by
        rw [AffineMap.lineMap_apply_module]; exact hs_eq
      have hs_im : (AffineMap.lineMap e.p e.q s).im = q'.im := by rw [hline]; simp
      have hs_Ioo : s ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨lt_of_le_of_ne hs_Icc.1 fun h0 ↦
            hp_ne (by rw [← hs_im, ← h0, AffineMap.lineMap_apply_zero]),
         lt_of_le_of_ne hs_Icc.2 fun h1 ↦
            hq_ne (by rw [← hs_im, h1, AffineMap.lineMap_apply_one])⟩
      have ht_pos : 0 < t := lt_of_le_of_ne ht.1 fun h0 ↦ by
        apply hq'_compl
        rw [← h0, Complex.ofReal_zero, add_zero] at hline
        dsimp only [K]
        rw [← unionObjects_elemSegments L, ← hline]
        refine mem_unionObjects_iff.mpr
          ⟨e, he_elem, e.toSet_eq ▸ openSegment_subset_segment ℝ _ _ ?_⟩
        refine ⟨1 - s, s, by linarith [hs_Ioo.2], hs_Ioo.1, by ring, ?_⟩
        exact (AffineMap.lineMap_apply_module e.p e.q s).symm
      have hs_re : q'.re < (AffineMap.lineMap e.p e.q s).re := by rw [hline]; simp [ht_pos]
      have hrc : Cslib.Polygonal.RayCrosses e.p e.q q' :=
        (rayCrosses_iff_exists_Ioo_of_im_ne hp_ne hq_ne).mpr ⟨s, hs_Ioo, hs_im, hs_re⟩
      have he_cross : e ∈ E_cross := Finset.mem_filter.mpr ⟨he_elem, hrc⟩
      refine ⟨e, he_cross, ?_⟩
      have him_ne : e.p.im ≠ e.q.im := fun heq ↦
        Cslib.Polygonal.not_rayCrosses_of_im_eq heq q' hrc
      have hden : e.q.im - e.p.im ≠ 0 := sub_ne_zero.mpr him_ne.symm
      have hs_val : s = (q'.im - e.p.im) / (e.q.im - e.p.im) := by
        rw [Cslib.Polygonal.lineMap_im] at hs_im
        exact (eq_div_iff hden).mpr (by linarith)
      have hre_eq := congrArg Complex.re hline
      simp only [lineMap_re_eq, hs_val, Complex.add_re, Complex.ofReal_re] at hre_eq
      dsimp only [crossTime, Cslib.Polygonal.horizontalIntercept]
      linarith
    · rintro ⟨e, he_cross, rfl⟩
      have he_elem : e ∈ elemSegments L := (Finset.mem_filter.mp he_cross).1
      dsimp only [K]; rw [← unionObjects_elemSegments L]
      exact mem_unionObjects_iff.mpr ⟨e, he_elem,
        e.toSet_eq ▸ openSegment_subset_segment ℝ _ _ (hcross_props e he_cross).2.2.1⟩
  -- Step 5: Sort the crossing times `0 < ts[0] < ... < ts[m-1] < R` and build `m + 1` sample faces.
  let Tset : Finset ℝ := E_cross.image crossTime
  let m : ℕ := E_cross.card
  have hT_card : Tset.card = m := Finset.card_image_of_injOn hcross_inj
  let ts : List ℝ := Tset.sort (· ≤ ·)
  have hts_len : ts.length = m := by rw [Finset.length_sort, hT_card]
  have hts_sort : (Tset.sort (· ≤ ·)).length = m := hts_len
  have hex_edge : ∀ k : Fin m, ∃! e : {e // e ∈ E_cross}, crossTime e.1 = ts[k.1]'(by omega) := by
    intro k
    have hmem : ts[k.1]'(by omega) ∈ Tset := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
    obtain ⟨e, he, heq⟩ := Finset.mem_image.mp hmem
    refine ⟨⟨e, he⟩, heq, fun ⟨e', he'⟩ heq' ↦ Subtype.ext ?_⟩
    exact hcross_inj he' he (heq'.trans heq.symm)
  let edgeFun : Fin m → {e // e ∈ E_cross} := fun k ↦ (hex_edge k).choose
  have hedge_t : ∀ k : Fin m, crossTime (edgeFun k).1 = ts[k.1]'(by omega) := fun k ↦
    (hex_edge k).choose_spec.1
  have hedge_inj : Function.Injective edgeFun := by
    intro k₁ k₂ heq
    have h1 : ts[k₁.1]'(by omega) = ts[k₂.1]'(by omega) := by
      rw [← hedge_t k₁, ← hedge_t k₂, heq]
    exact Fin.ext ((List.Nodup.getElem_inj_iff (Finset.sort_nodup Tset (· ≤ ·))).mp h1)
  have hedge_bij : Function.Bijective edgeFun :=
    (Fintype.bijective_iff_injective_and_card edgeFun).mpr
      ⟨hedge_inj, by simp [Fintype.card_coe, m]⟩
  let edgeOf : Fin m ≃ {e // e ∈ E_cross} := Equiv.ofBijective edgeFun hedge_bij
  -- Boundary points `bd 0 = 0 < bd 1 = ts[0] < ... < bd m = ts[m-1] < bd (m + 1) = R`.
  let bd : ℕ → ℝ := fun k ↦
    if k = 0 then 0 else if h : k - 1 < m then ts[k - 1]'(by omega) else R
  have hbd_strict : ∀ k : Fin (m + 1), bd k.1 < bd (k.1 + 1) := by
    intro k
    dsimp only [bd]
    by_cases hk0 : k.1 = 0
    · simp only [hk0, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel]
      split_ifs with hm
      · rw [← hedge_t ⟨0, hm⟩]; exact (hcross_props _ (edgeFun ⟨0, hm⟩).2).1
      · exact hR_pos
    · have hk1 : k.1 - 1 < m := by omega
      simp only [hk0, ↓reduceIte, hk1, ↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        Nat.add_sub_cancel]
      split_ifs with hkm
      · exact sort_lt_idx (by omega) (by omega) (by omega)
      · rw [← hedge_t ⟨k.1 - 1, hk1⟩]; exact (hcross_props _ (edgeFun ⟨k.1 - 1, hk1⟩).2).2.1
  have hbd_mono : ∀ {a b : ℕ}, a ≤ b → b ≤ m + 1 → bd a ≤ bd b := by
    intro a b hab hb
    induction b with
    | zero =>
      have : a = 0 := by omega
      subst this; exact le_refl _
    | succ n ih =>
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exact le_refl _
      · exact (ih (by omega) (by omega)).trans (hbd_strict ⟨n, by omega⟩).le
  have hopen_compl : ∀ (k : Fin (m + 1)) (t : ℝ), t ∈ Set.Ioo (bd k.1) (bd (k.1 + 1)) →
      q' + (t : ℂ) ∈ Kᶜ := by
    intro k t ht hmemK
    have ht_Icc : t ∈ Set.Icc (0 : ℝ) R := by
      have h0 : (0 : ℝ) = bd 0 := by simp [bd]
      have hR : R = bd (m + 1) := by
        dsimp only [bd]
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
          lt_self_iff_false, ↓reduceDIte]
      exact ⟨by linarith [h0 ▸ hbd_mono (Nat.zero_le k.1) (by omega), ht.1],
             by linarith [hR ▸ hbd_mono (by omega : k.1 + 1 ≤ m + 1) (le_refl _), ht.2]⟩
    obtain ⟨e, he, hteq⟩ := (hray_mem_K_iff t ht_Icc).mp hmemK
    have ht_ts : t ∈ ts := (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_image.mpr ⟨e, he, hteq⟩)
    obtain ⟨j, hj, hjt⟩ := List.getElem_of_mem ht_ts
    have hj_bd : bd (j + 1) = t := by
      dsimp only [bd]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      have hjm : j < m := by omega
      simp only [hjm, ↓reduceDIte]
      exact hjt
    rcases le_or_gt (j + 1) k.1 with hle | hgt
    · have := hbd_mono hle (by omega)
      linarith [ht.1]
    · have := hbd_mono (show k.1 + 1 ≤ j + 1 by omega) (by omega)
      linarith [ht.2]
  let midT : Fin (m + 1) → ℝ := fun k ↦ (bd k.1 + bd (k.1 + 1)) / 2
  have hmid_Ioo : ∀ k : Fin (m + 1), midT k ∈ Set.Ioo (bd k.1) (bd (k.1 + 1)) := fun k ↦
    ⟨by dsimp only [midT]; linarith [hbd_strict k],
     by dsimp only [midT]; linarith [hbd_strict k]⟩
  let faceK : Fin (m + 1) → ConnectedComponents ↥Kᶜ := fun k ↦
    ConnectedComponents.mk ⟨q' + (midT k : ℂ), hopen_compl k (midT k) (hmid_Ioo k)⟩
  have hIoo_in_face : ∀ (k : Fin (m + 1)) (t : ℝ), t ∈ Set.Ioo (bd k.1) (bd (k.1 + 1)) →
      q' + (t : ℂ) ∈ faceSet (faceK k) := by
    intro k t ht
    dsimp only [faceK]
    rw [faceSet_mk_eq_connectedComponentIn]
    have hconn : IsPreconnected ((fun u : ℝ ↦ q' + (u : ℂ)) '' Set.Ioo (bd k.1) (bd (k.1 + 1))) :=
      isPreconnected_Ioo.image _ (by fun_prop)
    have hsub : (fun u : ℝ ↦ q' + (u : ℂ)) '' Set.Ioo (bd k.1) (bd (k.1 + 1)) ⊆ Kᶜ := by
      rintro _ ⟨u, hu, rfl⟩; exact hopen_compl k u hu
    exact hconn.subset_connectedComponentIn ⟨midT k, hmid_Ioo k, rfl⟩ hsub ⟨t, ht, rfl⟩
  -- Identify `faceK 0 = f₀` and `faceK (Fin.last m) = outerFace K hK_comp`.
  have hface0 : faceK 0 = f₀ := by
    have hseg : (fun u : ℝ ↦ q' + (u : ℂ)) '' Set.Ico 0 (bd 1) ⊆ Kᶜ := by
      rintro _ ⟨u, hu, rfl⟩
      rcases eq_or_lt_of_le hu.1 with rfl | hpos
      · simpa using hq'_compl
      · exact hopen_compl 0 u ⟨by simpa [bd] using hpos, hu.2⟩
    have hconn : IsPreconnected ((fun u : ℝ ↦ q' + (u : ℂ)) '' Set.Ico 0 (bd 1)) :=
      isPreconnected_Ico.image _ (by fun_prop)
    have h0_mem : q' + (midT 0 : ℂ) ∈ connectedComponentIn Kᶜ q' :=
      hconn.subset_connectedComponentIn ⟨0, ⟨le_refl _, by simpa [bd] using hbd_strict 0⟩, by simp⟩
        hseg ⟨midT 0, ⟨by have := (hmid_Ioo 0).1; simp [bd] at this; linarith, (hmid_Ioo 0).2⟩, rfl⟩
    have h0_face : q' + (midT 0 : ℂ) ∈
        faceSet (ConnectedComponents.mk (⟨q', hq'_compl⟩ : ↥Kᶜ)) := by
      rwa [faceSet_mk_eq_connectedComponentIn hq'_compl]
    exact ((mem_faceSet_iff.mp h0_face).2).trans (mem_faceSet_iff.mp hq'_face).2
  have hfaceLast : faceK (Fin.last m) = outerFace K hK_comp := by
    have hbd_last : bd (m + 1) = R := by
      dsimp only [bd]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
        lt_self_iff_false, ↓reduceDIte]
    have hseg : (fun u : ℝ ↦ q' + (u : ℂ)) '' Set.Ioc (bd m) R ⊆ Kᶜ := by
      rintro _ ⟨u, hu, rfl⟩
      rcases eq_or_lt_of_le hu.2 with rfl | hlt
      · exact faceSet_subset_compl _ hqR_outer
      · exact hopen_compl (Fin.last m) u ⟨hu.1, by simp only [Fin.val_last]; rwa [hbd_last]⟩
    have hconn : IsPreconnected ((fun u : ℝ ↦ q' + (u : ℂ)) '' Set.Ioc (bd m) R) :=
      isPreconnected_Ioc.image _ (by fun_prop)
    have hlast_lt : bd m < R := by
      have h := hbd_strict (Fin.last m)
      simp only [Fin.val_last, hbd_last] at h
      exact h
    have hmid_in : q' + (midT (Fin.last m) : ℂ) ∈ connectedComponentIn Kᶜ (q' + (R : ℂ)) :=
      hconn.subset_connectedComponentIn ⟨R, ⟨hlast_lt, le_refl _⟩, rfl⟩ hseg
        ⟨midT (Fin.last m), ⟨(hmid_Ioo (Fin.last m)).1,
          by have := (hmid_Ioo (Fin.last m)).2
             simp only [Fin.val_last, hbd_last] at this
             linarith⟩, rfl⟩
    have hmid_face : q' + (midT (Fin.last m) : ℂ) ∈
        faceSet (ConnectedComponents.mk
          (⟨q' + (R : ℂ), faceSet_subset_compl _ hqR_outer⟩ : ↥Kᶜ)) := by
      rwa [faceSet_mk_eq_connectedComponentIn]
    exact ((mem_faceSet_iff.mp hmid_face).2).trans (mem_faceSet_iff.mp hqR_outer).2
  -- Step 6: Each crossing `k : Fin m` telescopes `faceEdgeCoeff L χ e_k * signedRayCross`.
  have hstep : ∀ k : Fin m,
      faceEdgeCoeff L χ (edgeOf k).1 * signedRayCross (edgeOf k).1.p (edgeOf k).1.q q' =
        χ (faceK k.castSucc) - χ (faceK k.succ) := by
    intro k
    set e := (edgeOf k).1
    have he_cross : e ∈ E_cross := (edgeOf k).2
    have he_elem : e ∈ elemSegments L := (Finset.mem_filter.mp he_cross).1
    have hrc : Cslib.Polygonal.RayCrosses e.p e.q q' := (Finset.mem_filter.mp he_cross).2
    have htk_eq : crossTime e = bd (k.1 + 1) := by
      have h1 : crossTime e = ts[k.1]'(by omega) := by
        change crossTime (edgeFun k).1 = ts[k.1]'(by omega)
        exact hedge_t k
      rw [h1]
      dsimp only [bd]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
        k.2, ↓reduceDIte]
    set zk : ℂ := q' + (bd (k.1 + 1) : ℂ)
    have hzk_open : zk ∈ openSegment ℝ e.p e.q := by
      dsimp only [zk]; rw [← htk_eq]; exact (hcross_props e he_cross).2.2.1
    obtain ⟨ε, hε, hinter, hdet⟩ := exists_elemSegment_local_ball he_elem hzk_open
    obtain ⟨hleft_b, hright_b⟩ := local_halfBall_subset_sideFaces he_elem hzk_open hε hinter hdet
    have hgap1 : 0 < bd (k.1 + 1) - bd k.1 := sub_pos.mpr (hbd_strict k.castSucc)
    have hgap2 : 0 < bd (k.1 + 2) - bd (k.1 + 1) := sub_pos.mpr (hbd_strict k.succ)
    set η : ℝ := min ε (min (bd (k.1 + 1) - bd k.1) (bd (k.1 + 2) - bd (k.1 + 1))) / 2
    have hη_pos : 0 < η := by positivity
    have hη_lt_ε : η < ε :=
      (half_lt_self (lt_min hε (lt_min hgap1 hgap2))).trans_le (min_le_left _ _)
    have hη_lt_g1 : η < bd (k.1 + 1) - bd k.1 :=
      ((half_lt_self (lt_min hε (lt_min hgap1 hgap2))).trans_le (min_le_right _ _)).trans_le
        (min_le_left _ _)
    have hη_lt_g2 : η < bd (k.1 + 2) - bd (k.1 + 1) :=
      ((half_lt_self (lt_min hε (lt_min hgap1 hgap2))).trans_le (min_le_right _ _)).trans_le
        (min_le_right _ _)
    have hzk_det : segDet e zk = 0 := by
      have hzk_e : zk ∈ e.toSet := e.toSet_eq ▸ openSegment_subset_segment ℝ _ _ hzk_open
      rw [← e.image_toCurve_Icc] at hzk_e
      obtain ⟨u, -, hu⟩ := hzk_e
      rw [← hu]; exact segDet_toCurve e u
    have hdet_shift : ∀ s : ℝ, segDet e (zk + (s : ℂ)) = -s * (e.q.im - e.p.im) := by
      intro s
      have h1 : zk + (s : ℂ) = zk + s • (1 : ℂ) := by simp [Complex.real_smul]
      rw [h1, segDet_add_smul, hzk_det, zero_add, cross2_apply]
      simp only [Complex.one_re, Complex.one_im, Complex.sub_im, mul_zero, mul_one, zero_sub]
      ring
    have hwest_ball : zk + ((-η : ℝ) : ℂ) ∈ Metric.ball zk ε := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
        abs_neg, abs_of_pos hη_pos]
      exact hη_lt_ε
    have heast_ball : zk + (η : ℂ) ∈ Metric.ball zk ε := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hη_pos]
      exact hη_lt_ε
    have hwest_face : zk + ((-η : ℝ) : ℂ) ∈ faceSet (faceK k.castSucc) := by
      have heq : zk + ((-η : ℝ) : ℂ) = q' + ((bd (k.1 + 1) - η : ℝ) : ℂ) := by
        simp only [zk]; push_cast; ring
      rw [heq]
      exact hIoo_in_face k.castSucc (bd (k.1 + 1) - η)
        ⟨by simp only [Fin.val_castSucc]; linarith, by simp only [Fin.val_castSucc]; linarith⟩
    have heast_face : zk + (η : ℂ) ∈ faceSet (faceK k.succ) := by
      have heq : zk + (η : ℂ) = q' + ((bd (k.1 + 1) + η : ℝ) : ℂ) := by
        simp only [zk]; push_cast; ring
      rw [heq]
      exact hIoo_in_face k.succ (bd (k.1 + 1) + η)
        ⟨by simp only [Fin.val_succ]; linarith, by simp only [Fin.val_succ]; linarith⟩
    have him_ne : e.p.im ≠ e.q.im := (hcross_props e he_cross).2.2.2
    rcases lt_or_gt_of_ne him_ne with hup | hdn
    · have hwL : zk + ((-η : ℝ) : ℂ) ∈ faceSet (leftFace L e) :=
        hleft_b _ hwest_ball (by rw [hdet_shift (-η)]; nlinarith)
      have heR : zk + (η : ℂ) ∈ faceSet (rightFace L e) :=
        hright_b _ heast_ball (by rw [hdet_shift η]; nlinarith)
      have hfL : faceK k.castSucc = leftFace L e :=
        ((mem_faceSet_iff.mp hwest_face).2).symm.trans (mem_faceSet_iff.mp hwL).2
      have hfR : faceK k.succ = rightFace L e :=
        ((mem_faceSet_iff.mp heast_face).2).symm.trans (mem_faceSet_iff.mp heR).2
      rw [signedRayCross_of_rayCrosses_of_lt hrc hup, mul_one, faceEdgeCoeff_eq, hfL, hfR]
    · have hwR : zk + ((-η : ℝ) : ℂ) ∈ faceSet (rightFace L e) :=
        hright_b _ hwest_ball (by rw [hdet_shift (-η)]; nlinarith)
      have heL : zk + (η : ℂ) ∈ faceSet (leftFace L e) :=
        hleft_b _ heast_ball (by rw [hdet_shift η]; nlinarith)
      have hfR : faceK k.castSucc = rightFace L e :=
        ((mem_faceSet_iff.mp hwest_face).2).symm.trans (mem_faceSet_iff.mp hwR).2
      have hfL : faceK k.succ = leftFace L e :=
        ((mem_faceSet_iff.mp heast_face).2).symm.trans (mem_faceSet_iff.mp heL).2
      rw [signedRayCross_of_rayCrosses_of_gt hrc hdn, faceEdgeCoeff_eq, hfR, hfL]
      ring
  -- Step 7: Restrict sum to `E_cross`, reindex via `edgeOf`, and telescope!
  change F q = χ f₀
  rw [hFq_eq]
  have hsum_cross : F q' =
      ∑ e ∈ E_cross, faceEdgeCoeff L χ e * signedRayCross e.p e.q q' := by
    dsimp only [F]
    symm
    refine Finset.sum_subset (Finset.filter_subset
      (fun e : ClosedSegment ↦ Cslib.Polygonal.RayCrosses e.p e.q q') (elemSegments L)) ?_
    intro e he hnot
    have hnot_rc : ¬ Cslib.Polygonal.RayCrosses e.p e.q q' := fun h ↦
      hnot (Finset.mem_filter.mpr ⟨he, h⟩)
    rw [signedRayCross_of_not_rayCrosses hnot_rc, mul_zero]
  rw [hsum_cross, ← Finset.sum_coe_sort E_cross, ← Equiv.sum_comp edgeOf]
  have hrew : ∑ k : Fin m, faceEdgeCoeff L χ (edgeOf k).1 *
      signedRayCross (edgeOf k).1.p (edgeOf k).1.q q' =
      ∑ k : Fin m, (χ (faceK k.castSucc) - χ (faceK k.succ)) :=
    Finset.sum_congr rfl fun k _ ↦ hstep k
  rw [hrew, sum_fin_sub_telescope (fun i ↦ χ (faceK i)), hface0, hfaceLast, hχ_out, sub_zero]

end ArrangementCirculation

end Papers.arxiv_2402_17322
