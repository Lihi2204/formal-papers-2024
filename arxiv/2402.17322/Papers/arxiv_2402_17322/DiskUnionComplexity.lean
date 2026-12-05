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

public import Papers.arxiv_2402_17322.DiskGeometry

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Sym.Sym2
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2402_17322.PlanarGraphBounds
import TauCeti.Analysis.Complex.PlaneSeparation.Basic

/-!
# Linear Union Complexity and Outer-Face Circulation for Planar Disks

This module proves the Kedem–Livne–Pach–Sharir (1986) linear complexity bound for the union
boundary of `n` planar disks (`≤ 16 n` exposed elementary semicircle arcs) and constructs an
outer-face boundary circulation of cardinality at most `16 |S|` on the semicircle arrangement of
non-redundant disks (`exists_disk_outerFace_circulation`), unconditionally under standard Lean
axioms.

## Main results

- `exists_disk_outerFace_circulation`: every finite disk family `S` admits a vertex-balanced
  outer-face circulation of at most `16 * S.card` semicircle subarcs with `arcIntWind = 1` around
  every point enclosed by `unionObjects ClosedDisk.toSet S`.
-/

public section

namespace Papers.arxiv_2402_17322

open Bornology Complex Filter MeasureTheory Metric Set Topology
open TauCeti TauCeti.Contour

/-! ### Linear exposed-arc bound (`≤ 16 |S|`) and outer-face circulation for disks -/

section DiskOuterFace

/-- Core Kedem–Livne–Pach–Sharir bound for a non-redundant disk family `S₀`:
the exposed elementary semicircle arcs of `S₀` have cardinality at most `16 * S₀.card` and carry
a vertex-balanced circulation with `arcIntWind = 1` around every point enclosed by `⋃ d ∈ S₀`. -/
private theorem exists_nonRedundant_disk_outerFace_circulation (S₀ : Finset ClosedDisk)
    (hirred : ∀ d₁ ∈ S₀, ∀ d₂ ∈ S₀, d₁.toSet ⊆ d₂.toSet → d₁ = d₂)
    (hinj : Set.InjOn ClosedDisk.center (S₀ : Set ClosedDisk)) :
    let S_semi := S₀ ×ˢ (Finset.univ : Finset Bool)
    let hpw : PairwiseInterBound 2 S_semi diskSemi := diskSemi_pairwiseInterBound S₀ hinj
    ∃ chords : Finset (CurveSubarc (ClosedDisk × Bool)),
      (∀ ch ∈ chords, ch.idx ∈ S_semi ∧
        ch.src diskSemi ∈ curveArrVerts S_semi diskSemi hpw ∧
        ch.dst diskSemi ∈ curveArrVerts S_semi diskSemi hpw) ∧
      chords.card ≤ 16 * S₀.card ∧
      (∀ v : ℂ, ∑ ch ∈ chords,
        ((if ch.src diskSemi = v then (1 : ℤ) else 0) -
         (if ch.dst diskSemi = v then 1 else 0)) = 0) ∧
      (∀ q : ℂ, IsEnclosed (unionObjects ClosedDisk.toSet S₀) q →
        ∑ ch ∈ chords, arcIntWind (ch.toPlanarCurve diskSemi).gamma 0 1 q = 1) := by
  classical
  intro S_semi hpw
  let U : Set ℂ := unionObjects ClosedDisk.toSet S₀
  let B_open : Set ℂ := ⋃ d ∈ S₀, Metric.ball d.center d.radius
  let V_semi : Finset ℂ := curveArrVerts S_semi diskSemi hpw
  let E_all := elemG S_semi diskSemi hpw
  let arc := elemArc S_semi diskSemi hpw
  let E_exp := E_all.filter fun e ↦ (arc e).gamma (1 / 2) ∉ B_open
  -- Step 1: Every exposed elementary arc's open interior is disjoint from `B_open`, and every
  -- non-exposed elementary arc's open interior lies inside `B_open`.
  have hB_open_open : IsOpen B_open :=
    isOpen_biUnion fun d _ ↦ Metric.isOpen_ball
  have hopenInt_dichot : ∀ e ∈ E_all,
      ((arc e).gamma (1 / 2) ∉ B_open → Disjoint (arc e).openInterior B_open) ∧
      ((arc e).gamma (1 / 2) ∈ B_open → (arc e).openInterior ⊆ B_open) := by
    intro e he
    have hmid_mem : (arc e).gamma (1 / 2) ∈ (arc e).openInterior :=
      (arc e).mem_openInterior (by norm_num)
    have havoid_sph : ∀ d' ∈ S₀, d' ≠ e.1.1 →
        Disjoint (arc e).openInterior (Metric.sphere d'.center d'.radius) := by
      intro d' hd' hne
      rw [Set.disjoint_left]
      intro z hz hzsph
      rw [← d'.rightSemicircle_union_leftSemicircle] at hzsph
      have hex_b : ∃ b' : Bool, z ∈ (diskSemi (d', b')).toSet := by
        rcases hzsph with h | h
        · exact ⟨true, by rwa [diskSemi_true]⟩
        · exact ⟨false, by rwa [diskSemi_false]⟩
      obtain ⟨b', hzb'⟩ := hex_b
      have hz_self : z ∈ (diskSemi e.1).toSet := by
        have := (arc e).openInterior_subset_toSet hz
        rw [elemArc_toSet hpw he] at this
        obtain ⟨t, ht, rfl⟩ := this
        have hv := elem_valid hpw he
        rw [PlanarCurve.toSet_eq]
        exact ⟨t, ⟨hv.1.trans ht.1, ht.2.trans hv.2.2⟩, rfl⟩
      have hz_V : z ∈ V_semi := by
        refine (mem_curveArrVerts_iff hpw).mpr (Or.inr ⟨e.1, ((mem_elemG_iff hpw).mp he).1,
          (d', b'), Finset.mem_product.mpr ⟨hd', Finset.mem_univ _⟩,
          fun heq ↦ hne (congrArg Prod.fst heq).symm, ⟨hz_self, hzb'⟩⟩)
      rw [elemArc_openInterior hpw he] at hz
      obtain ⟨t, ht, rfl⟩ := hz
      have hv := elem_valid hpw he
      have ht_mem : t ∈ elemPts S_semi diskSemi hpw e.1 :=
        (mem_elemPts_iff hpw e.1).mpr ⟨⟨hv.1.trans ht.1.le, ht.2.le.trans hv.2.2⟩, hz_V⟩
      obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp ht_mem
      have hk : e.2 + 1 < (elemPts S_semi diskSemi hpw e.1).length := ((mem_elemG_iff hpw).mp he).2
      have hA_eq : elemA S_semi diskSemi hpw e =
          (elemPts S_semi diskSemi hpw e.1)[e.2]'(by omega) := elemA_of_lt hpw hk
      have hB_eq : elemB S_semi diskSemi hpw e =
          (elemPts S_semi diskSemi hpw e.1)[e.2 + 1]'hk := elemB_of_lt hpw hk
      rw [hA_eq, hB_eq, ← hjeq] at ht
      have hlt1 : e.2 < j := by
        by_contra hle; push Not at hle
        rcases eq_or_lt_of_le hle with rfl | hgt
        · exact lt_irrefl _ ht.1
        · exact lt_asymm ht.1 (elemPts_strict hpw e.1 hj (by omega) hgt)
      have hlt2 : j < e.2 + 1 := by
        by_contra hle; push Not at hle
        rcases eq_or_lt_of_le hle with rfl | hgt
        · exact lt_irrefl _ ht.2
        · exact lt_asymm ht.2 (elemPts_strict hpw e.1 hk hj hgt)
      omega
    have hball_dichot : ∀ d' ∈ S₀,
        ((arc e).openInterior ⊆ Metric.ball d'.center d'.radius) ∨
        Disjoint (arc e).openInterior (Metric.ball d'.center d'.radius) := by
      intro d' hd'
      by_cases hdeq : d' = e.1.1
      · right
        subst hdeq
        rw [Set.disjoint_left]
        intro z hz hzb
        have hzs := diskSemi_toSet_subset_sphere e.1
          (by
            have h1 := (arc e).openInterior_subset_toSet hz
            rw [elemArc_toSet hpw he] at h1
            obtain ⟨t, ht, htz⟩ := h1
            have hv := elem_valid hpw he
            rw [PlanarCurve.toSet_eq]
            exact ⟨t, ⟨hv.1.trans ht.1, ht.2.trans hv.2.2⟩, htz⟩)
        rw [Metric.mem_sphere] at hzs
        rw [Metric.mem_ball] at hzb
        linarith
      · have hconn := (arc e).isConnected_openInterior
        have hdisj_sph := havoid_sph d' hd' hdeq
        have hcov : (arc e).openInterior ⊆
            Metric.ball d'.center d'.radius ∪ (Metric.closedBall d'.center d'.radius)ᶜ := by
          intro z hz
          by_cases hlt : dist z d'.center < d'.radius
          · exact Or.inl hlt
          · right
            rw [Set.mem_compl_iff, Metric.mem_closedBall, not_le]
            exact lt_of_le_of_ne (not_lt.mp hlt)
              (fun heq ↦ Set.disjoint_left.mp hdisj_sph hz heq.symm)
        by_cases hit : ((arc e).openInterior ∩ Metric.ball d'.center d'.radius).Nonempty
        · left
          by_contra hnot
          obtain ⟨z, hz, hz_not⟩ := Set.not_subset.mp hnot
          have hz_out : z ∈ (Metric.closedBall d'.center d'.radius)ᶜ :=
            (hcov hz).resolve_left hz_not
          obtain ⟨w, _, hw1, hw2⟩ := hconn.isPreconnected (Metric.ball d'.center d'.radius)
            (Metric.closedBall d'.center d'.radius)ᶜ Metric.isOpen_ball
            Metric.isClosed_closedBall.isOpen_compl hcov hit ⟨z, hz, hz_out⟩
          exact hw2 (Metric.ball_subset_closedBall hw1)
        · right
          rwa [Set.not_nonempty_iff_eq_empty, ← Set.disjoint_iff_inter_eq_empty] at hit
    constructor
    · intro hnot
      rw [Set.disjoint_left]
      intro z hz hzB
      obtain ⟨_, ⟨d', rfl⟩, _, ⟨hd', rfl⟩, hzd'⟩ := hzB
      rcases hball_dichot d' hd' with hsub | hdisj
      · exact hnot (Set.mem_biUnion hd' (hsub hmid_mem))
      · exact Set.disjoint_left.mp hdisj hz hzd'
    · intro hmem
      obtain ⟨_, ⟨d', rfl⟩, _, ⟨hd', rfl⟩, hmd'⟩ := hmem
      rcases hball_dichot d' hd' with hsub | hdisj
      · exact hsub.trans (Set.subset_biUnion_of_mem
          (u := fun d : ClosedDisk ↦ Metric.ball d.center d.radius) hd')
      · exact (Set.disjoint_left.mp hdisj hmid_mem hmd').elim
  -- Step 2: Exposed endpoints avoid `B_open`.
  have hexp_ends_not_B : ∀ e ∈ E_exp,
      (arc e).gamma 0 ∉ B_open ∧ (arc e).gamma 1 ∉ B_open := by
    intro e he
    obtain ⟨he_all, he_mid⟩ := Finset.mem_filter.mp he
    have hdisj := (hopenInt_dichot e he_all).1 he_mid
    have hcont : ContinuousOn (arc e).gamma (Set.Icc 0 1) := by
      have h := (arc e).ac.continuousOn; rwa [Set.uIcc_of_le (zero_le_one' ℝ)] at h
    constructor
    · intro h0
      have hnhds := hcont.continuousWithinAt ⟨le_rfl, zero_le_one⟩ (hB_open_open.mem_nhds h0)
      obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhdsWithin_iff.mp hnhds
      set t : ℝ := min (δ / 2) (1 / 2)
      have ht_oo : t ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨lt_min (half_pos hδ_pos) (by norm_num),
          lt_of_le_of_lt (min_le_right _ _) (by norm_num)⟩
      have ht_ball : t ∈ Metric.ball (0 : ℝ) δ := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht_oo.1]
        linarith [min_le_left (δ / 2) (1 / 2)]
      exact Set.disjoint_left.mp hdisj ((arc e).mem_openInterior ht_oo)
        (hδ_sub ⟨ht_ball, ⟨ht_oo.1.le, ht_oo.2.le⟩⟩)
    · intro h1
      have hnhds := hcont.continuousWithinAt ⟨zero_le_one, le_rfl⟩ (hB_open_open.mem_nhds h1)
      obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhdsWithin_iff.mp hnhds
      set t : ℝ := 1 - min (δ / 2) (1 / 2)
      have hmin_pos : 0 < min (δ / 2) (1 / 2) := lt_min (half_pos hδ_pos) (by norm_num)
      have ht_oo : t ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨by linarith [min_le_right (δ / 2) (1 / 2)], by linarith⟩
      have ht_ball : t ∈ Metric.ball (1 : ℝ) δ := by
        rw [Metric.mem_ball, Real.dist_eq, show t - 1 = -min (δ / 2) (1 / 2) by ring, abs_neg,
          abs_of_pos hmin_pos]
        linarith [min_le_left (δ / 2) (1 / 2)]
      exact Set.disjoint_left.mp hdisj ((arc e).mem_openInterior ht_oo)
        (hδ_sub ⟨ht_ball, ⟨ht_oo.1.le, ht_oo.2.le⟩⟩)
  -- Step 3: Exposed circle-circle intersections `R` and the bound `E_exp.card ≤ 16 * S₀.card`.
  let R : Finset ℂ := (S₀.biUnion fun d₁ ↦ S₀.biUnion fun d₂ ↦
    if h : d₁ ∈ S₀ ∧ d₂ ∈ S₀ ∧ d₁ ≠ d₂ then
      (sphere_inter_sphere_ncard_le_two_general
        (r₁ := d₁.radius) (r₂ := d₂.radius)
        (fun hc ↦ h.2.2 (hinj h.1 h.2.1 hc))).1.toFinset
    else ∅).filter fun v ↦ v ∉ B_open
  have hmem_R : ∀ v : ℂ, v ∈ R ↔
      v ∉ B_open ∧ ∃ d₁ ∈ S₀, ∃ d₂ ∈ S₀, d₁ ≠ d₂ ∧
        v ∈ Metric.sphere d₁.center d₁.radius ∩ Metric.sphere d₂.center d₂.radius := by
    intro v
    simp only [R, Finset.mem_filter, Finset.mem_biUnion]
    constructor
    · rintro ⟨⟨d₁, hd₁, d₂, hd₂, hv⟩, hvB⟩
      refine ⟨hvB, d₁, hd₁, d₂, hd₂, ?_⟩
      by_cases h : d₁ ∈ S₀ ∧ d₂ ∈ S₀ ∧ d₁ ≠ d₂
      · rw [dite_eq_left h, Set.Finite.mem_toFinset] at hv
        exact ⟨h.2.2, hv⟩
      · rw [dite_eq_right h] at hv; exact (Finset.notMem_empty _ hv).elim
    · rintro ⟨hvB, d₁, hd₁, d₂, hd₂, hne, hv⟩
      refine ⟨⟨d₁, hd₁, d₂, hd₂, ?_⟩, hvB⟩
      have h : d₁ ∈ S₀ ∧ d₂ ∈ S₀ ∧ d₁ ≠ d₂ := ⟨hd₁, hd₂, hne⟩
      rw [dite_eq_left h, Set.Finite.mem_toFinset]
      exact hv
  let L_centers : Finset ℂ := S₀.image ClosedDisk.center
  have hL_card : L_centers.card = S₀.card := Finset.card_image_of_injOn hinj
  have hdisj_LR : Disjoint L_centers R := by
    rw [Finset.disjoint_left]
    intro z hzL hzR
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hzL
    exact ((hmem_R d.center).mp hzR).1 (Set.mem_biUnion hd (Metric.mem_ball_self d.radius_pos))
  -- Step 3a: Bound `R.card` via simple planar V-curve graph on `L_centers`.
  have hR_bound : R.card ≤ if 3 ≤ S₀.card then 6 * S₀.card - 12 else 2 := by
    let pairOf : ℂ → Sym2 ClosedDisk := fun v ↦
      if h : v ∈ R then
        let h2 := ((hmem_R v).mp h).2
        let d₁ := Classical.choose h2
        let d₂ := Classical.choose (Classical.choose_spec h2).2
        s(d₁, d₂)
      else s(⟨0, 1, zero_lt_one⟩, ⟨0, 1, zero_lt_one⟩)
    have hpairOf_spec : ∀ v ∈ R, ∃ d₁ ∈ S₀, ∃ d₂ ∈ S₀, d₁ ≠ d₂ ∧
        pairOf v = s(d₁, d₂) ∧
        v ∈ Metric.sphere d₁.center d₁.radius ∩ Metric.sphere d₂.center d₂.radius := by
      intro v hv
      have h2 := ((hmem_R v).mp hv).2
      refine ⟨Classical.choose h2, (Classical.choose_spec h2).1,
        Classical.choose (Classical.choose_spec h2).2,
        (Classical.choose_spec (Classical.choose_spec h2).2).1,
        (Classical.choose_spec (Classical.choose_spec h2).2).2.1, ?_,
        (Classical.choose_spec (Classical.choose_spec h2).2).2.2⟩
      simp only [pairOf, dite_eq_left hv]
    let P : Finset (Sym2 ClosedDisk) := R.image pairOf
    have hR_le_2P : R.card ≤ 2 * P.card := by
      have hfiber : ∀ e ∈ P, (R.filter fun v ↦ pairOf v = e).card ≤ 2 := by
        intro e he
        obtain ⟨v₀, hv₀, rfl⟩ := Finset.mem_image.mp he
        obtain ⟨d₁, hd₁, d₂, hd₂, hne, hpeq, -⟩ := hpairOf_spec v₀ hv₀
        obtain ⟨hfin, hnc⟩ := sphere_inter_sphere_ncard_le_two_general
          (r₁ := d₁.radius) (r₂ := d₂.radius) (fun hc ↦ hne (hinj hd₁ hd₂ hc))
        have hsub : ((R.filter fun v ↦ pairOf v = pairOf v₀) : Set ℂ) ⊆
            Metric.sphere d₁.center d₁.radius ∩ Metric.sphere d₂.center d₂.radius := by
          intro v hv
          obtain ⟨hvR, hvpeq⟩ := Finset.mem_filter.mp hv
          obtain ⟨a₁, _, a₂, _, _, hpa, hva⟩ := hpairOf_spec v hvR
          have hsym : s(a₁, a₂) = s(d₁, d₂) := hpa.symm.trans (hvpeq.trans hpeq)
          rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hva
          · exact ⟨hva.2, hva.1⟩
        rw [← Set.ncard_coe_finset]
        exact (Set.ncard_le_ncard hsub hfin).trans hnc
      calc R.card = ∑ e ∈ P, (R.filter fun v ↦ pairOf v = e).card := by
              rw [Finset.card_eq_sum_card_fiberwise (fun v hv ↦ Finset.mem_image_of_mem pairOf hv)]
        _ ≤ ∑ _e ∈ P, 2 := Finset.sum_le_sum hfiber
        _ = 2 * P.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    by_cases hS3 : 3 ≤ S₀.card
    · simp only [hS3, ↓reduceIte]
      -- For each pair `e ∈ P`, choose a unique witness vertex `wit e ∈ R` in the fiber
      -- `pairOf⁻¹(e)`.
      have hex_wit : ∀ e ∈ P, ∃ v ∈ R, ∃ d₁ ∈ S₀, ∃ d₂ ∈ S₀, d₁ ≠ d₂ ∧
          e = s(d₁, d₂) ∧ pairOf v = e ∧
          v ∈ Metric.sphere d₁.center d₁.radius ∩ Metric.sphere d₂.center d₂.radius := by
        intro e he
        obtain ⟨v, hvR, hve⟩ := Finset.mem_image.mp he
        obtain ⟨d₁, hd₁, d₂, hd₂, hne, hpeq, hvs⟩ := hpairOf_spec v hvR
        exact ⟨v, hvR, d₁, hd₁, d₂, hd₂, hne, hve.symm.trans hpeq, hve, hvs⟩
      let witV (e : Sym2 ClosedDisk) : ℂ := if h : e ∈ P then Classical.choose (hex_wit e h) else 0
      let witD1 (e : Sym2 ClosedDisk) : ClosedDisk :=
        if h : e ∈ P then Classical.choose (Classical.choose_spec (hex_wit e h)).2
        else ⟨0, 1, zero_lt_one⟩
      let witD2 (e : Sym2 ClosedDisk) : ClosedDisk :=
        if h : e ∈ P then
          Classical.choose (Classical.choose_spec (Classical.choose_spec (hex_wit e h)).2).2
        else ⟨0, 1, zero_lt_one⟩
      have hwit_spec : ∀ e ∈ P, witV e ∈ R ∧ witD1 e ∈ S₀ ∧ witD2 e ∈ S₀ ∧ witD1 e ≠ witD2 e ∧
          e = s(witD1 e, witD2 e) ∧ pairOf (witV e) = e ∧
          witV e ∈ Metric.sphere (witD1 e).center (witD1 e).radius ∩
            Metric.sphere (witD2 e).center (witD2 e).radius := fun e he ↦ by
        simp only [witV, witD1, witD2, dite_eq_left he]
        have h1 := Classical.choose_spec (hex_wit e he)
        have h2 := Classical.choose_spec h1.2
        have h3 := Classical.choose_spec h2.2
        exact ⟨h1.1, h2.1, h3.1, h3.2.1, h3.2.2.1, h3.2.2.2.1, h3.2.2.2.2⟩
      have hwit_ne : ∀ e₁ ∈ P, ∀ e₂ ∈ P, e₁ ≠ e₂ → witV e₁ ≠ witV e₂ := fun e₁ h1 e₂ h2 hne heq ↦ by
        have hp1 := (hwit_spec e₁ h1).2.2.2.2.2.1
        have hp2 := (hwit_spec e₂ h2).2.2.2.2.2.1
        rw [heq] at hp1; exact hne (hp1.symm.trans hp2)
      let gArc (e : Sym2 ClosedDisk) : PlanarCurve :=
        if h : e ∈ P then
          let hs := hwit_spec e h
          have hvB : witV e ∉ B_open := ((hmem_R _).mp hs.1).1
          have hc1_ne : (witD1 e).center ≠ witV e := fun hc ↦
            hvB (Set.mem_biUnion hs.2.1 (hc ▸ Metric.mem_ball_self (witD1 e).radius_pos))
          have hc2_ne : (witD2 e).center ≠ witV e := fun hc ↦
            hvB (Set.mem_biUnion hs.2.2.1 (hc ▸ Metric.mem_ball_self (witD2 e).radius_pos))
          have hdisj := radial_spokes_disjoint
            (fun hsub ↦ hs.2.2.2.1 (hirred _ hs.2.1 _ hs.2.2.1 hsub))
            (fun hsub ↦ hs.2.2.2.1.symm (hirred _ hs.2.2.1 _ hs.2.1 hsub))
            hs.2.2.2.2.2.2.1 hs.2.2.2.2.2.2.2
            (fun hb ↦ hvB (Set.mem_biUnion hs.2.2.1 hb))
            (fun hb ↦ hvB (Set.mem_biUnion hs.2.1 hb))
          vCurve (witD1 e).center (witV e) (witD2 e).center hc1_ne hc2_ne hdisj
        else ClosedSegment.toPlanarCurve ⟨0, 1, zero_ne_one⟩
      have hgArc_ends : ∀ e ∈ P, (gArc e).gamma 0 = (witD1 e).center ∧
          (gArc e).gamma 1 = (witD2 e).center := fun e he ↦ by
        simp only [gArc, dite_eq_left he]
        exact ⟨vCurve_gamma_zero _ _ _ _ _ _, vCurve_gamma_one _ _ _ _ _ _⟩
      have hspoke_pair_disj : ∀ {d₁ d₂ : ClosedDisk} {v₁ v₂ : ℂ},
          d₁ ∈ S₀ → d₂ ∈ S₀ → v₁ ∈ R → v₂ ∈ R → v₁ ≠ v₂ →
          v₁ ∈ Metric.sphere d₁.center d₁.radius → v₂ ∈ Metric.sphere d₂.center d₂.radius →
          Disjoint (segment ℝ d₁.center v₁ \ {d₁.center}) (segment ℝ d₂.center v₂) := by
        intro d₁ d₂ v₁ v₂ hd₁ hd₂ hv₁ hv₂ hvne hs₁ hs₂
        have hv1B := ((hmem_R v₁).mp hv₁).1
        have hv2B := ((hmem_R v₂).mp hv₂).1
        by_cases hdeq : d₁ = d₂
        · subst hdeq
          have hsc := same_center_spokes_disjoint d₁.radius_pos hs₁ hs₂ hvne
          rw [Set.disjoint_left]
          intro p ⟨hp1, hpc⟩ hp2
          exact Set.disjoint_left.mp hsc ⟨hp1, hpc⟩ ⟨hp2, hpc⟩
        · have hrs := radial_spokes_disjoint
            (fun hsub ↦ hdeq (hirred _ hd₁ _ hd₂ hsub))
            (fun hsub ↦ Ne.symm hdeq (hirred _ hd₂ _ hd₁ hsub))
            hs₁ hs₂ (fun hb ↦ hv1B (Set.mem_biUnion hd₂ hb))
            (fun hb ↦ hv2B (Set.mem_biUnion hd₁ hb))
          rw [Set.disjoint_left]
          intro p ⟨hp1, _⟩ hp2
          by_cases hpv1 : p = v₁
          · subst hpv1
            have hpv2 : p ≠ v₂ := hvne
            have hlt : dist p d₂.center < d₂.radius := by
              rw [segment_eq_image] at hp2
              obtain ⟨t, ⟨ht0, ht1⟩, hpt⟩ := hp2
              have ht_lt : t < 1 := lt_of_le_of_ne ht1 fun h ↦ hpv2 (by rw [← hpt, h]; simp)
              rw [Complex.dist_eq, show p - d₂.center = t • (v₂ - d₂.center) by
                rw [← hpt]; dsimp only; simp only [Complex.real_smul]; push_cast; ring,
                norm_smul, Real.norm_of_nonneg ht0]
              rw [Metric.mem_sphere, Complex.dist_eq] at hs₂
              rw [hs₂]; nlinarith [d₂.radius_pos]
            exact hv1B (Set.mem_biUnion hd₂ hlt)
          · by_cases hpv2 : p = v₂
            · subst hpv2
              have hlt : dist p d₁.center < d₁.radius := by
                rw [segment_eq_image] at hp1
                obtain ⟨t, ⟨ht0, ht1⟩, hpt⟩ := hp1
                have ht_lt : t < 1 := lt_of_le_of_ne ht1 fun h ↦ hpv1 (by rw [← hpt, h]; simp)
                rw [Complex.dist_eq, show p - d₁.center = t • (v₁ - d₁.center) by
                  rw [← hpt]; dsimp only; simp only [Complex.real_smul]; push_cast; ring,
                  norm_smul, Real.norm_of_nonneg ht0]
                rw [Metric.mem_sphere, Complex.dist_eq] at hs₁
                rw [hs₁]; nlinarith [d₁.radius_pos]
              exact hv2B (Set.mem_biUnion hd₁ hlt)
            · exact Set.disjoint_left.mp hrs ⟨hp1, hpv1⟩ ⟨hp2, hpv2⟩
      have hG_simp : IsSimpleArcArrangement P gArc := by
        rw [isSimpleArcArrangement_iff]
        refine ⟨?_, ?_⟩
        · rw [isArcArrangement_iff]
          intro e₁ he₁ e₂ he₂ hne
          have hs1 := hwit_spec e₁ he₁
          have hs2 := hwit_spec e₂ he₂
          have hvne := hwit_ne e₁ he₁ e₂ he₂ hne
          have hsub1 : (gArc e₁).openInterior ⊆
              (segment ℝ (witD1 e₁).center (witV e₁) \ {(witD1 e₁).center}) ∪
              (segment ℝ (witD2 e₁).center (witV e₁) \ {(witD2 e₁).center}) := by
            simp only [gArc, dite_eq_left he₁]; exact vCurve_openInterior_subset _ _ _ _ _ _
          have hsub2 : (gArc e₂).toSet ⊆
              segment ℝ (witD1 e₂).center (witV e₂) ∪ segment ℝ (witD2 e₂).center (witV e₂) := by
            simp only [gArc, dite_eq_left he₂]; exact vCurve_toSet_subset _ _ _ _ _ _
          refine Set.disjoint_of_subset hsub1 hsub2 ?_
          rw [Set.disjoint_union_left, Set.disjoint_union_right, Set.disjoint_union_right]
          exact ⟨⟨hspoke_pair_disj hs1.2.1 hs2.2.1 hs1.1 hs2.1 hvne
              hs1.2.2.2.2.2.2.1 hs2.2.2.2.2.2.2.1,
            hspoke_pair_disj hs1.2.1 hs2.2.2.1 hs1.1 hs2.1 hvne
              hs1.2.2.2.2.2.2.1 hs2.2.2.2.2.2.2.2⟩,
            ⟨hspoke_pair_disj hs1.2.2.1 hs2.2.1 hs1.1 hs2.1 hvne
              hs1.2.2.2.2.2.2.2 hs2.2.2.2.2.2.2.1,
            hspoke_pair_disj hs1.2.2.1 hs2.2.2.1 hs1.1 hs2.1 hvne
              hs1.2.2.2.2.2.2.2 hs2.2.2.2.2.2.2.2⟩⟩
        · intro e₁ he₁ e₂ he₂ hne hpair
          rw [(hgArc_ends e₁ he₁).1, (hgArc_ends e₁ he₁).2,
            (hgArc_ends e₂ he₂).1, (hgArc_ends e₂ he₂).2] at hpair
          have hs1 := hwit_spec e₁ he₁
          have hs2 := hwit_spec e₂ he₂
          have hmem1 : (witD1 e₁).center ∈ ({(witD1 e₂).center, (witD2 e₂).center} : Finset ℂ) := by
            rw [← hpair]; simp
          have hmem2 : (witD2 e₁).center ∈ ({(witD1 e₂).center, (witD2 e₂).center} : Finset ℂ) := by
            rw [← hpair]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem1 hmem2
          have hsym : s(witD1 e₁, witD2 e₁) = s(witD1 e₂, witD2 e₂) := by
            rcases hmem1 with h1 | h1 <;> rcases hmem2 with h2 | h2
            · have ha := hinj hs1.2.1 hs2.2.1 h1; have hb := hinj hs1.2.2.1 hs2.2.1 h2
              exact absurd (ha.trans hb.symm) hs1.2.2.2.1
            · rw [hinj hs1.2.1 hs2.2.1 h1, hinj hs1.2.2.1 hs2.2.2.1 h2]
            · rw [hinj hs1.2.1 hs2.2.2.1 h1, hinj hs1.2.2.1 hs2.2.1 h2, Sym2.eq_swap]
            · have ha := hinj hs1.2.1 hs2.2.2.1 h1; have hb := hinj hs1.2.2.1 hs2.2.2.1 h2
              exact absurd (ha.trans hb.symm) hs1.2.2.2.1
          exact hne (hs1.2.2.2.2.1.trans (hsym.trans hs2.2.2.2.2.1.symm))
      have hP_le := card_edges_le_three_mul_sub_six L_centers P gArc (by omega) hG_simp
        fun e he ↦ by
          rw [(hgArc_ends e he).1, (hgArc_ends e he).2]
          exact ⟨Finset.mem_image_of_mem _ (hwit_spec e he).2.1,
            Finset.mem_image_of_mem _ (hwit_spec e he).2.2.1⟩
      omega
    · simp only [hS3, ↓reduceIte]
      by_cases hS2 : S₀.card = 2
      · obtain ⟨d₁, d₂, hne, hS0_eq⟩ := Finset.card_eq_two.mp hS2
        have hd1 : d₁ ∈ S₀ := by rw [hS0_eq]; simp
        have hd2 : d₂ ∈ S₀ := by rw [hS0_eq]; simp
        obtain ⟨hfin, hnc⟩ := sphere_inter_sphere_ncard_le_two_general
          (r₁ := d₁.radius) (r₂ := d₂.radius) (fun hc ↦ hne (hinj hd1 hd2 hc))
        have hsub : (R : Set ℂ) ⊆
            Metric.sphere d₁.center d₁.radius ∩ Metric.sphere d₂.center d₂.radius := by
          intro v hv
          obtain ⟨_, a, ha, b, hb, hab, hva, hvb⟩ := (hmem_R v).mp hv
          rw [hS0_eq, Finset.mem_insert, Finset.mem_singleton] at ha hb
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · exact absurd rfl hab
          · exact ⟨hva, hvb⟩
          · exact ⟨hvb, hva⟩
          · exact absurd rfl hab
        rw [← Set.ncard_coe_finset]
        exact (Set.ncard_le_ncard hsub hfin).trans hnc
      · have hR0 : R = ∅ := by
          refine Finset.eq_empty_iff_forall_notMem.mpr fun v hv ↦ ?_
          obtain ⟨_, a, ha, b, hb, hab, _⟩ := (hmem_R v).mp hv
          have h2 : 2 ≤ S₀.card := by
            have hsub : ({a, b} : Finset ClosedDisk) ⊆ S₀ := by
              intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
              · exact ha
              · rw [Finset.mem_singleton.mp hx']; exact hb
            calc 2 = ({a, b} : Finset ClosedDisk).card := (Finset.card_pair hab).symm
              _ ≤ S₀.card := Finset.card_le_card hsub
          omega
        simp [hR0]
  -- Step 3b: Bipartite simple planar graph `H` on `L_centers ∪ R` bounds `E_H.card ≤ 14 * S₀.card`.
  let E_H : Finset (ClosedDisk × ℂ) := (S₀ ×ˢ R).filter fun p ↦
    p.2 ∈ Metric.sphere p.1.center p.1.radius
  have hEH_bound : E_H.card ≤ 14 * S₀.card := by
    by_cases hS3 : 3 ≤ S₀.card
    · let V_H : Finset ℂ := L_centers ∪ R
      have hVH_card : V_H.card = S₀.card + R.card := by
        rw [Finset.card_union_of_disjoint hdisj_LR, hL_card]
      let hArc (p : ClosedDisk × ℂ) : PlanarCurve :=
        if h : p.1.center ≠ p.2 then ClosedSegment.toPlanarCurve ⟨p.1.center, p.2, h⟩
        else ClosedSegment.toPlanarCurve ⟨0, 1, zero_ne_one⟩
      have hne_EH : ∀ p ∈ E_H, p.1.center ≠ p.2 := fun p hp hc ↦ by
        obtain ⟨hpr, hs⟩ := Finset.mem_filter.mp hp
        rw [Metric.mem_sphere, hc, dist_self] at hs
        linarith [p.1.radius_pos]
      have hH_ends : ∀ p ∈ E_H, (hArc p).gamma 0 = p.1.center ∧ (hArc p).gamma 1 = p.2 :=
        fun p hp ↦ by
          simp only [hArc, dite_eq_left (hne_EH p hp), ClosedSegment.toPlanarCurve_gamma,
            ClosedSegment.toCurve_apply, zero_smul, add_zero, one_smul, add_sub_cancel, and_self]
      have hH_simp : IsSimpleArcArrangement E_H hArc := by
        rw [isSimpleArcArrangement_iff]
        refine ⟨?_, ?_⟩
        · rw [isArcArrangement_iff]
          intro p₁ hp₁ p₂ hp₂ hne
          obtain ⟨hpr1, hs1⟩ := Finset.mem_filter.mp hp₁
          obtain ⟨hpr2, hs2⟩ := Finset.mem_filter.mp hp₂
          obtain ⟨hd1, hv1⟩ := Finset.mem_product.mp hpr1
          obtain ⟨hd2, hv2⟩ := Finset.mem_product.mp hpr2
          have hv1B := ((hmem_R p₁.2).mp hv1).1
          have hv2B := ((hmem_R p₂.2).mp hv2).1
          have hsub1 : (hArc p₁).openInterior ⊆ openSegment ℝ p₁.1.center p₁.2 := by
            intro z hz
            simp only [hArc, dite_eq_left (hne_EH p₁ hp₁), PlanarCurve.mem_openInterior_iff] at hz
            obtain ⟨t, ht, rfl⟩ := hz
            rw [openSegment_eq_image_lineMap]
            refine ⟨t, ht, ?_⟩
            simp only [ClosedSegment.toPlanarCurve_gamma, ClosedSegment.toCurve_apply,
              AffineMap.lineMap_apply_module, Complex.real_smul]
            push_cast; ring
          have hsub2 : (hArc p₂).toSet ⊆ segment ℝ p₂.1.center p₂.2 := by
            simp only [hArc, dite_eq_left (hne_EH p₂ hp₂), ClosedSegment.toPlanarCurve_toSet,
              ClosedSegment.toSet_eq]
            exact Subset.rfl
          refine Set.disjoint_of_subset hsub1 hsub2 ?_
          rw [Set.disjoint_left]
          intro z hz1 hz2
          have hz1_seg : z ∈ segment ℝ p₁.1.center p₁.2 := openSegment_subset_segment ℝ _ _ hz1
          have hz1_ne_c : z ≠ p₁.1.center := fun hc ↦ by
            rw [openSegment_eq_image_lineMap] at hz1
            obtain ⟨t, ht, htz⟩ := hz1
            have h0 : AffineMap.lineMap p₁.1.center p₁.2 t =
                AffineMap.lineMap p₁.1.center p₁.2 (0 : ℝ) := by
              rw [AffineMap.lineMap_apply_zero]; exact htz.trans hc
            have := AffineMap.lineMap_injective ℝ (hne_EH p₁ hp₁) h0; linarith [ht.1]
          have hz1_ne_v : z ≠ p₁.2 := fun hv ↦ by
            rw [openSegment_eq_image_lineMap] at hz1
            obtain ⟨t, ht, htz⟩ := hz1
            have h1' : AffineMap.lineMap p₁.1.center p₁.2 t =
                AffineMap.lineMap p₁.1.center p₁.2 (1 : ℝ) := by
              rw [AffineMap.lineMap_apply_one]; exact htz.trans hv
            have := AffineMap.lineMap_injective ℝ (hne_EH p₁ hp₁) h1'; linarith [ht.2]
          by_cases hd_eq : p₁.1 = p₂.1
          · have hv_ne : p₁.2 ≠ p₂.2 := fun hv ↦ hne (Prod.ext hd_eq hv)
            rw [← hd_eq] at hs2 hz2
            exact Set.disjoint_left.mp (same_center_spokes_disjoint p₁.1.radius_pos hs1 hs2 hv_ne)
              ⟨hz1_seg, hz1_ne_c⟩ ⟨hz2, hz1_ne_c⟩
          · have hrs := radial_spokes_disjoint
              (fun hsub ↦ hd_eq (hirred _ hd1 _ hd2 hsub))
              (fun hsub ↦ Ne.symm hd_eq (hirred _ hd2 _ hd1 hsub))
              hs1 hs2 (fun hb ↦ hv1B (Set.mem_biUnion hd2 hb))
              (fun hb ↦ hv2B (Set.mem_biUnion hd1 hb))
            by_cases hzv2 : z = p₂.2
            · subst hzv2
              rw [openSegment_eq_image_lineMap] at hz1
              obtain ⟨t, ht, htz⟩ := hz1
              have hlt : dist p₂.2 p₁.1.center < p₁.1.radius := by
                rw [Complex.dist_eq, show p₂.2 - p₁.1.center = t • (p₁.2 - p₁.1.center) by
                  rw [← htz, AffineMap.lineMap_apply_module, Complex.real_smul, Complex.real_smul,
                    Complex.real_smul]; push_cast; ring,
                  norm_smul, Real.norm_of_nonneg ht.1.le]
                rw [Metric.mem_sphere, Complex.dist_eq] at hs1
                rw [hs1]; nlinarith [p₁.1.radius_pos, ht.2]
              exact hv2B (Set.mem_biUnion hd1 hlt)
            · exact Set.disjoint_left.mp hrs ⟨hz1_seg, hz1_ne_v⟩ ⟨hz2, hzv2⟩
        · intro p₁ hp₁ p₂ hp₂ hne hpair
          rw [(hH_ends p₁ hp₁).1, (hH_ends p₁ hp₁).2,
            (hH_ends p₂ hp₂).1, (hH_ends p₂ hp₂).2] at hpair
          have h1L : p₁.1.center ∈ L_centers :=
            Finset.mem_image_of_mem _ (Finset.mem_product.mp (Finset.mem_filter.mp hp₁).1).1
          have h2L : p₂.1.center ∈ L_centers :=
            Finset.mem_image_of_mem _ (Finset.mem_product.mp (Finset.mem_filter.mp hp₂).1).1
          have h1R : p₁.2 ∈ R := (Finset.mem_product.mp (Finset.mem_filter.mp hp₁).1).2
          have h2R : p₂.2 ∈ R := (Finset.mem_product.mp (Finset.mem_filter.mp hp₂).1).2
          have hm1 : p₁.1.center ∈ ({p₂.1.center, p₂.2} : Finset ℂ) := by rw [← hpair]; simp
          have hm2 : p₁.2 ∈ ({p₂.1.center, p₂.2} : Finset ℂ) := by rw [← hpair]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
          have hc_eq : p₁.1.center = p₂.1.center := hm1.resolve_right fun h ↦
            Finset.disjoint_left.mp hdisj_LR h1L (h ▸ h2R)
          have hv_eq : p₁.2 = p₂.2 := hm2.resolve_left fun h ↦
            Finset.disjoint_left.mp hdisj_LR (h ▸ h2L) h1R
          exact hne (Prod.ext
            (hinj (Finset.mem_product.mp (Finset.mem_filter.mp hp₁).1).1
              (Finset.mem_product.mp (Finset.mem_filter.mp hp₂).1).1 hc_eq) hv_eq)
      have hH_le := card_edges_le_two_mul_sub_four_of_bipartite V_H E_H hArc (by omega) hH_simp
        (fun p hp ↦ by
          rw [(hH_ends p hp).1, (hH_ends p hp).2]
          exact ⟨Finset.mem_union_left _
              (Finset.mem_image_of_mem _ (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1),
            Finset.mem_union_right _ (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2⟩)
        (fun z ↦ decide (z ∈ L_centers))
        (fun p hp ↦ by
          rw [(hH_ends p hp).1, (hH_ends p hp).2]
          have hL : p.1.center ∈ L_centers :=
            Finset.mem_image_of_mem _ (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
          have hR : p.2 ∉ L_centers :=
            Finset.disjoint_right.mp hdisj_LR (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
          simp [hL, hR])
      simp only [hS3, ↓reduceIte] at hR_bound
      omega
    · simp only [hS3, ↓reduceIte] at hR_bound
      calc E_H.card ≤ (S₀ ×ˢ R).card := Finset.card_le_card (Finset.filter_subset _ _)
        _ = S₀.card * R.card := Finset.card_product S₀ R
        _ ≤ S₀.card * 2 := Nat.mul_le_mul_left _ hR_bound
        _ ≤ 14 * S₀.card := by omega
  -- Step 3c: Map every exposed elementary arc either to a pole start (`k = 0`, at most `2 *
  -- S₀.card`)
  -- or injectively to `(d, startPt) ∈ E_H`.
  have hE_exp_card : E_exp.card ≤ 16 * S₀.card := by
    let E_pole := E_exp.filter fun e ↦ e.2 = 0
    let E_int := E_exp.filter fun e ↦ e.2 ≠ 0
    have hsplit : E_exp.card = E_pole.card + E_int.card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext e; simp [E_pole, E_int]; tauto
      · rw [Finset.disjoint_left]; intro e h1 h2
        exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have hpole_le : E_pole.card ≤ 2 * S₀.card := by
      have hsub : E_pole.image Prod.fst ⊆ S_semi := fun p hp ↦ by
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hp
        exact ((mem_elemG_iff hpw).mp (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1).1
      have hinj_p : Set.InjOn Prod.fst (E_pole : Set ((ClosedDisk × Bool) × ℕ)) := by
        intro e₁ h1 e₂ h2 heq
        exact Prod.ext heq ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm)
      calc E_pole.card = (E_pole.image Prod.fst).card := (Finset.card_image_of_injOn hinj_p).symm
        _ ≤ S_semi.card := Finset.card_le_card hsub
        _ = 2 * S₀.card := by simp [S_semi, Finset.card_product, mul_comm]
    let toEH : ((ClosedDisk × Bool) × ℕ) → ClosedDisk × ℂ := fun e ↦ (e.1.1, (arc e).gamma 0)
    have hint_sub : E_int.image toEH ⊆ E_H := by
      intro q hq
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hq
      obtain ⟨he_exp, hk0⟩ := Finset.mem_filter.mp he
      obtain ⟨he_all, _⟩ := Finset.mem_filter.mp he_exp
      obtain ⟨hp_mem, hk_lt⟩ := (mem_elemG_iff hpw).mp he_all
      have hd_mem : e.1.1 ∈ S₀ := (Finset.mem_product.mp hp_mem).1
      have hstart_eq : (arc e).gamma 0 = (diskSemi e.1).gamma (elemA S_semi diskSemi hpw e) := by
        rw [elemArc_gamma hpw he_all, AffineMap.lineMap_apply_zero]
      have hA_oo : elemA S_semi diskSemi hpw e ∈ Set.Ioo (0 : ℝ) 1 := by
        have hlen2 : 2 ≤ (elemPts S_semi diskSemi hpw e.1).length :=
          elemPts_length_ge_two hpw hp_mem
        have hA_def : elemA S_semi diskSemi hpw e =
            (elemPts S_semi diskSemi hpw e.1)[e.2]'(by omega) := elemA_of_lt hpw hk_lt
        have h0_def : (elemPts S_semi diskSemi hpw e.1)[0]'(by omega) = 0 :=
          elemPts_first hpw hp_mem (by omega)
        have h1_def : (elemPts S_semi diskSemi hpw e.1)[(elemPts S_semi diskSemi hpw e.1).length -
            1]'(by omega) = 1 :=
          elemPts_last hpw hp_mem (by omega)
        rw [hA_def]
        exact ⟨h0_def ▸ elemPts_strict hpw e.1 (by omega) (by omega) (Nat.pos_of_ne_zero hk0),
          h1_def ▸ elemPts_strict hpw e.1 (by omega) (by omega) (by omega)⟩
      have hstart_in_V : (arc e).gamma 0 ∈ V_semi := by
        rw [hstart_eq]
        have hA_def : elemA S_semi diskSemi hpw e =
            (elemPts S_semi diskSemi hpw e.1)[e.2]'(by omega) := elemA_of_lt hpw hk_lt
        rw [hA_def]; exact (elemPts_mem_Icc hpw e.1 (by omega)).2
      have hstart_sph : (arc e).gamma 0 ∈ Metric.sphere e.1.1.center e.1.1.radius := by
        refine diskSemi_toSet_subset_sphere e.1 ?_
        rw [hstart_eq, PlanarCurve.toSet_eq]
        exact ⟨_, ⟨hA_oo.1.le, hA_oo.2.le⟩, rfl⟩
      have hstart_in_R : (arc e).gamma 0 ∈ R := by
        refine (hmem_R _).mpr ⟨(hexp_ends_not_B e he_exp).1, ?_⟩
        -- Since `(arc e).gamma 0 ∈ V_semi` and lies in `(diskSemi e.1).openInterior`, it must lie
        -- on another disk `d' ≠ e.1.1` (same-disk poles are endpoints `t = 0, 1`, not in `(0, 1)`).
        have hnot_own_pole : ∀ b : Bool, (arc e).gamma 0 ≠ (diskSemi (e.1.1, b)).gamma 0 ∧
            (arc e).gamma 0 ≠ (diskSemi (e.1.1, b)).gamma 1 := by
          intro b
          have hmem_oo : (arc e).gamma 0 ∈ (diskSemi e.1).openInterior :=
            hstart_eq ▸ (diskSemi e.1).mem_openInterior hA_oo
          by_cases hbe : b = e.1.2
          · subst hbe
            exact ⟨fun h ↦ (diskSemi e.1).start_notMem_openInterior (h ▸ hmem_oo),
              fun h ↦ (diskSemi e.1).end_notMem_openInterior (h ▸ hmem_oo)⟩
          · have h01 := e.1.1.rightSemicircle_gamma_zero
            have h10 := e.1.1.rightSemicircle_gamma_one
            cases hb1 : e.1.2 <;> cases hb2 : b
            · exact absurd (hb2.trans hb1.symm) hbe
            · have hmem_l : (arc e).gamma 0 ∈ e.1.1.leftSemicircle.openInterior := by
                have heq : e.1 = (e.1.1, false) := Prod.ext rfl hb1
                rw [heq, diskSemi_false] at hmem_oo; exact hmem_oo
              rw [diskSemi_true, h01, h10]
              exact ⟨fun h ↦ e.1.1.leftSemicircle.end_notMem_openInterior (h ▸ hmem_l),
                fun h ↦ e.1.1.leftSemicircle.start_notMem_openInterior (h ▸ hmem_l)⟩
            · have hmem_r : (arc e).gamma 0 ∈ e.1.1.rightSemicircle.openInterior := by
                have heq : e.1 = (e.1.1, true) := Prod.ext rfl hb1
                rw [heq, diskSemi_true] at hmem_oo; exact hmem_oo
              rw [diskSemi_false, ← h10, ← h01]
              exact ⟨fun h ↦ e.1.1.rightSemicircle.end_notMem_openInterior (h ▸ hmem_r),
                fun h ↦ e.1.1.rightSemicircle.start_notMem_openInterior (h ▸ hmem_r)⟩
            · exact absurd (hb2.trans hb1.symm) hbe
        rcases (mem_curveArrVerts_iff hpw).mp hstart_in_V with
          ⟨p', hp', heq'⟩ | ⟨p₁, hp₁, p₂, hp₂, hpne, ⟨hz1, hz2⟩⟩
        · have hd'_mem : p'.1 ∈ S₀ := (Finset.mem_product.mp hp').1
          by_cases hdeq : p'.1 = e.1.1
          · exfalso
            rw [← hdeq] at hnot_own_pole
            rcases heq' with h | h
            · exact (hnot_own_pole p'.2).1 h
            · exact (hnot_own_pole p'.2).2 h
          · refine ⟨e.1.1, hd_mem, p'.1, hd'_mem, Ne.symm hdeq, hstart_sph,
              diskSemi_toSet_subset_sphere p' ?_⟩
            rcases heq' with h | h
            · rw [h]; exact (diskSemi p').start_mem_toSet
            · rw [h]; exact (diskSemi p').end_mem_toSet
        · have hd1_mem : p₁.1 ∈ S₀ := (Finset.mem_product.mp hp₁).1
          have hd2_mem : p₂.1 ∈ S₀ := (Finset.mem_product.mp hp₂).1
          by_cases h12 : p₁.1 = p₂.1
          · by_cases h1e : p₁.1 = e.1.1
            · exfalso
              have hbne : p₁.2 ≠ p₂.2 := fun hb ↦ hpne (Prod.ext h12 hb)
              have hmem_poles : (arc e).gamma 0 ∈
                  ({p₁.1.rightSemicircle.gamma 0, p₁.1.rightSemicircle.gamma 1} : Set ℂ) := by
                cases hb1 : p₁.2 <;> cases hb2 : p₂.2
                · exact absurd (hb1.trans hb2.symm) hbne
                · have h1 : p₁ = (p₁.1, false) := Prod.ext rfl hb1
                  have h2 : p₂ = (p₁.1, true) := Prod.ext h12.symm hb2
                  rw [h1, diskSemi_false] at hz1; rw [h2, diskSemi_true] at hz2
                  exact p₁.1.rightSemicircle_inter_leftSemicircle ⟨hz2, hz1⟩
                · have h1 : p₁ = (p₁.1, true) := Prod.ext rfl hb1
                  have h2 : p₂ = (p₁.1, false) := Prod.ext h12.symm hb2
                  rw [h1, diskSemi_true] at hz1; rw [h2, diskSemi_false] at hz2
                  exact p₁.1.rightSemicircle_inter_leftSemicircle ⟨hz1, hz2⟩
                · exact absurd (hb1.trans hb2.symm) hbne
              rw [h1e] at hmem_poles
              have hpole_t := hnot_own_pole true
              rw [diskSemi_true] at hpole_t
              rcases hmem_poles with h | h
              · exact hpole_t.1 h
              · exact hpole_t.2 h
            · exact ⟨e.1.1, hd_mem, p₁.1, hd1_mem, Ne.symm h1e, hstart_sph,
                diskSemi_toSet_subset_sphere p₁ hz1⟩
          · exact ⟨p₁.1, hd1_mem, p₂.1, hd2_mem, h12,
              diskSemi_toSet_subset_sphere p₁ hz1, diskSemi_toSet_subset_sphere p₂ hz2⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hd_mem, hstart_in_R⟩, hstart_sph⟩
    have hint_inj : Set.InjOn toEH (E_int : Set ((ClosedDisk × Bool) × ℕ)) := by
      intro e₁ he₁ e₂ he₂ heq
      have hd_eq : e₁.1.1 = e₂.1.1 := by simpa [toEH] using congrArg Prod.fst heq
      have hpt_eq : (arc e₁).gamma 0 = (arc e₂).gamma 0 := by
        simpa [toEH] using congrArg Prod.snd heq
      obtain ⟨he₁_exp, hk₁0⟩ := Finset.mem_filter.mp he₁
      obtain ⟨he₂_exp, hk₂0⟩ := Finset.mem_filter.mp he₂
      obtain ⟨he₁_all, _⟩ := Finset.mem_filter.mp he₁_exp
      obtain ⟨he₂_all, _⟩ := Finset.mem_filter.mp he₂_exp
      obtain ⟨hp₁, hk₁_lt⟩ := (mem_elemG_iff hpw).mp he₁_all
      obtain ⟨hp₂, hk₂_lt⟩ := (mem_elemG_iff hpw).mp he₂_all
      have hA₁_oo : elemA S_semi diskSemi hpw e₁ ∈ Set.Ioo (0 : ℝ) 1 := by
        have hlen := elemPts_length_ge_two hpw hp₁
        have hA_def : elemA S_semi diskSemi hpw e₁ =
            (elemPts S_semi diskSemi hpw e₁.1)[e₁.2]'(by omega) := elemA_of_lt hpw hk₁_lt
        have h0 := elemPts_first hpw hp₁ (by omega)
        have h1 := elemPts_last hpw hp₁ (by omega)
        rw [hA_def]
        exact ⟨h0 ▸ elemPts_strict hpw e₁.1 (by omega) (by omega) (Nat.pos_of_ne_zero hk₁0),
          h1 ▸ elemPts_strict hpw e₁.1 (by omega) (by omega) (by omega)⟩
      have hA₂_oo : elemA S_semi diskSemi hpw e₂ ∈ Set.Ioo (0 : ℝ) 1 := by
        have hlen := elemPts_length_ge_two hpw hp₂
        have hA_def : elemA S_semi diskSemi hpw e₂ =
            (elemPts S_semi diskSemi hpw e₂.1)[e₂.2]'(by omega) := elemA_of_lt hpw hk₂_lt
        have h0 := elemPts_first hpw hp₂ (by omega)
        have h1 := elemPts_last hpw hp₂ (by omega)
        rw [hA_def]
        exact ⟨h0 ▸ elemPts_strict hpw e₂.1 (by omega) (by omega) (Nat.pos_of_ne_zero hk₂0),
          h1 ▸ elemPts_strict hpw e₂.1 (by omega) (by omega) (by omega)⟩
      rw [elemArc_gamma hpw he₁_all, elemArc_gamma hpw he₂_all,
        AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_zero] at hpt_eq
      have hb_eq : e₁.1.2 = e₂.1.2 := by
        by_contra hbne
        have hmem_oo1 : (diskSemi e₁.1).gamma (elemA S_semi diskSemi hpw e₁) ∈
            (diskSemi e₁.1).openInterior := (diskSemi e₁.1).mem_openInterior hA₁_oo
        have hmem2 : (diskSemi e₁.1).gamma (elemA S_semi diskSemi hpw e₁) ∈
            (diskSemi e₂.1).toSet :=
          hpt_eq ▸ (diskSemi e₂.1).toSet_eq ▸ ⟨_, ⟨hA₂_oo.1.le, hA₂_oo.2.le⟩, rfl⟩
        have hmem_poles : (diskSemi e₁.1).gamma (elemA S_semi diskSemi hpw e₁) ∈
            ({e₁.1.1.rightSemicircle.gamma 0, e₁.1.1.rightSemicircle.gamma 1} : Set ℂ) := by
          cases hb1 : e₁.1.2 <;> cases hb2 : e₂.1.2
          · exact absurd (hb1.trans hb2.symm) hbne
          · have h1 : e₁.1 = (e₁.1.1, false) := Prod.ext rfl hb1
            have h2 : e₂.1 = (e₁.1.1, true) := Prod.ext hd_eq.symm hb2
            have hm1 := (diskSemi e₁.1).openInterior_subset_toSet hmem_oo1
            have hset1 : (diskSemi e₁.1).toSet = e₁.1.1.leftSemicircle.toSet := by
              rw [h1, diskSemi_false]
            have hset2 : (diskSemi e₂.1).toSet = e₁.1.1.rightSemicircle.toSet := by
              rw [h2, diskSemi_true]
            rw [hset1] at hm1; rw [hset2] at hmem2
            exact e₁.1.1.rightSemicircle_inter_leftSemicircle ⟨hmem2, hm1⟩
          · have h1 : e₁.1 = (e₁.1.1, true) := Prod.ext rfl hb1
            have h2 : e₂.1 = (e₁.1.1, false) := Prod.ext hd_eq.symm hb2
            have hm1 := (diskSemi e₁.1).openInterior_subset_toSet hmem_oo1
            have hset1 : (diskSemi e₁.1).toSet = e₁.1.1.rightSemicircle.toSet := by
              rw [h1, diskSemi_true]
            have hset2 : (diskSemi e₂.1).toSet = e₁.1.1.leftSemicircle.toSet := by
              rw [h2, diskSemi_false]
            rw [hset1] at hm1; rw [hset2] at hmem2
            exact e₁.1.1.rightSemicircle_inter_leftSemicircle ⟨hm1, hmem2⟩
          · exact absurd (hb1.trans hb2.symm) hbne
        have h01 := e₁.1.1.rightSemicircle_gamma_zero
        have h10 := e₁.1.1.rightSemicircle_gamma_one
        cases hb1 : e₁.1.2
        · have h1 : e₁.1 = (e₁.1.1, false) := Prod.ext rfl hb1
          have hmem_l : (diskSemi e₁.1).gamma (elemA S_semi diskSemi hpw e₁) ∈
              e₁.1.1.leftSemicircle.openInterior := by
            rw [h1, diskSemi_false] at hmem_oo1 ⊢; exact hmem_oo1
          rcases hmem_poles with h | h
          · exact e₁.1.1.leftSemicircle.end_notMem_openInterior (h01 ▸ h ▸ hmem_l)
          · exact e₁.1.1.leftSemicircle.start_notMem_openInterior (h10 ▸ h ▸ hmem_l)
        · have h1 : e₁.1 = (e₁.1.1, true) := Prod.ext rfl hb1
          have hmem_r : (diskSemi e₁.1).gamma (elemA S_semi diskSemi hpw e₁) ∈
              e₁.1.1.rightSemicircle.openInterior := by
            rw [h1, diskSemi_true] at hmem_oo1 ⊢; exact hmem_oo1
          rcases hmem_poles with h | h
          · exact e₁.1.1.rightSemicircle.start_notMem_openInterior (h ▸ hmem_r)
          · exact e₁.1.1.rightSemicircle.end_notMem_openInterior (h ▸ hmem_r)
      have hp_eq : e₁.1 = e₂.1 := Prod.ext hd_eq hb_eq
      rcases e₁ with ⟨p₁, k₁⟩; rcases e₂ with ⟨p₂, k₂⟩
      dsimp only at hp_eq hk₁_lt hk₂_lt; subst hp_eq
      have hAt : elemA S_semi diskSemi hpw (p₁, k₁) = elemA S_semi diskSemi hpw (p₁, k₂) :=
        (diskSemi p₁).inj ⟨hA₁_oo.1.le, hA₁_oo.2.le⟩ ⟨hA₂_oo.1.le, hA₂_oo.2.le⟩ hpt_eq
      rw [elemA_of_lt hpw hk₁_lt, elemA_of_lt hpw hk₂_lt] at hAt
      have hk_eq : k₁ = k₂ := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact lt_irrefl _ (hAt ▸ elemPts_strict hpw p₁ (by omega) (by omega) hlt)
        · exact lt_irrefl _ (hAt ▸ elemPts_strict hpw p₁ (by omega) (by omega) hgt)
      rw [hk_eq]
    have hint_le : E_int.card ≤ E_H.card := by
      calc E_int.card = (E_int.image toEH).card := (Finset.card_image_of_injOn hint_inj).symm
        _ ≤ E_H.card := Finset.card_le_card hint_sub
    omega
  -- Step 4: `IsEnclosed U q → IsEnclosed K_exp q` via punctured connectedness of `(filledHull
  -- K_exp)ᶜ`.
  let K_exp : Set ℂ := unionObjects (fun e ↦ (arc e).toSet) E_exp
  have hK_exp_comp : IsCompact K_exp := isCompact_unionObjects fun e _ ↦ (arc e).isCompact_toSet
  have hK_exp_sub_U : K_exp ⊆ U := by
    intro z hz
    obtain ⟨e, he, hze⟩ := mem_unionObjects_iff.mp hz
    have he_all := (Finset.mem_filter.mp he).1
    rw [elemArc_toSet hpw he_all] at hze
    obtain ⟨t, ht, rfl⟩ := hze
    have hv := elem_valid hpw he_all
    exact mem_unionObjects_iff.mpr ⟨e.1.1,
      (Finset.mem_product.mp ((mem_elemG_iff hpw).mp he_all).1).1,
      diskSemi_toSet_subset_disk e.1
        ((diskSemi e.1).toSet_eq ▸ ⟨t, ⟨hv.1.trans ht.1, ht.2.trans hv.2.2⟩, rfl⟩)⟩
  have hfrontier_sub : frontier U ⊆ K_exp ∪ (V_semi : Set ℂ) := by
    intro z hz
    have hU_closed : IsClosed U := (isCompact_unionObjects fun d _ ↦ d.isCompact_toSet).isClosed
    have hzU : z ∈ U := hU_closed.frontier_subset hz
    have hB_sub_int : B_open ⊆ interior U :=
      interior_maximal (fun w hw ↦ by
        obtain ⟨_, ⟨d, rfl⟩, _, ⟨hd, rfl⟩, hwd⟩ := hw
        exact mem_unionObjects_iff.mpr ⟨d, hd,
          ClosedDisk.toSet_eq d ▸ Metric.ball_subset_closedBall hwd⟩) hB_open_open
    have hz_not_B : z ∉ B_open := fun hb ↦ hz.2 (hB_sub_int hb)
    obtain ⟨d, hd, hzd⟩ := mem_unionObjects_iff.mp hzU
    have hz_sph : z ∈ Metric.sphere d.center d.radius := by
      rw [Metric.mem_sphere]
      have hle : dist z d.center ≤ d.radius :=
        Metric.mem_closedBall.mp (ClosedDisk.toSet_eq d ▸ hzd)
      have hge : d.radius ≤ dist z d.center := not_lt.mp fun hlt ↦ hz_not_B (Set.mem_biUnion hd hlt)
      linarith
    rw [← d.rightSemicircle_union_leftSemicircle] at hz_sph
    have hz_semi : z ∈ unionObjects (fun p ↦ (diskSemi p).toSet) S_semi := by
      rcases hz_sph with h | h
      · exact mem_unionObjects_iff.mpr ⟨(d, true),
          Finset.mem_product.mpr ⟨hd, Finset.mem_univ _⟩, by rwa [diskSemi_true]⟩
      · exact mem_unionObjects_iff.mpr ⟨(d, false),
          Finset.mem_product.mpr ⟨hd, Finset.mem_univ _⟩, by rwa [diskSemi_false]⟩
    rw [← unionObjects_elemArc S_semi diskSemi hpw] at hz_semi
    obtain ⟨e, he_all, hze⟩ := mem_unionObjects_iff.mp hz_semi
    rw [PlanarCurve.toSet_eq_openInterior_union_endpoints] at hze
    rcases hze with hz_oo | hz_end
    · left
      have he_exp : e ∈ E_exp := by
        refine Finset.mem_filter.mpr ⟨he_all, fun hmid ↦ ?_⟩
        exact hz_not_B ((hopenInt_dichot e he_all).2 hmid hz_oo)
      exact mem_unionObjects_iff.mpr ⟨e, he_exp, (arc e).openInterior_subset_toSet hz_oo⟩
    · right
      have hk := ((mem_elemG_iff hpw).mp he_all).2
      have hA_V : (arc e).gamma 0 ∈ V_semi := by
        rw [elemArc_gamma hpw he_all, AffineMap.lineMap_apply_zero, elemA_of_lt hpw hk]
        exact (elemPts_mem_Icc hpw e.1 (by omega)).2
      have hB_V : (arc e).gamma 1 ∈ V_semi := by
        rw [elemArc_gamma hpw he_all, AffineMap.lineMap_apply_one, elemB_of_lt hpw hk]
        exact (elemPts_mem_Icc hpw e.1 hk).2
      rcases hz_end with rfl | rfl
      · exact hA_V
      · exact hB_V
  have hencl_K_exp : ∀ q : ℂ, IsEnclosed U q → q ∈ K_expᶜ ∧ q ∈ filledHull K_exp := by
    intro q hq
    have hq_not_U : q ∉ U := hq.notMem
    have hq_not_K : q ∈ K_expᶜ := fun h ↦ hq_not_U (hK_exp_sub_U h)
    refine ⟨hq_not_K, ?_⟩
    by_contra hq_not_hull
    set W : Set ℂ := (filledHull K_exp)ᶜ
    have hW_open : IsOpen W := hK_exp_comp.isClosed.isClosed_filledHull.isOpen_compl
    have hrank : (1 : Cardinal) < Module.rank ℝ ℂ := by
      rw [Complex.rank_real_complex]; exact Cardinal.one_lt_two
    have hW_conn : IsConnected W := isConnected_compl_filledHull hrank hK_exp_comp.isBounded
    have hWp_conn : IsConnected (W \ (V_semi : Set ℂ)) :=
      isConnected_sdiff_finset_of_isOpen hW_open hW_conn V_semi
    have hV_sub_U : (V_semi : Set ℂ) ⊆ U := by
      intro z hz
      rcases (mem_curveArrVerts_iff hpw).mp hz with
        ⟨p, hp, h0 | h1⟩ | ⟨p, hp, _, _, _, hzp, _⟩
      · exact mem_unionObjects_iff.mpr ⟨p.1, (Finset.mem_product.mp hp).1,
          diskSemi_toSet_subset_disk p (h0 ▸ (diskSemi p).start_mem_toSet)⟩
      · exact mem_unionObjects_iff.mpr ⟨p.1, (Finset.mem_product.mp hp).1,
          diskSemi_toSet_subset_disk p (h1 ▸ (diskSemi p).end_mem_toSet)⟩
      · exact mem_unionObjects_iff.mpr ⟨p.1, (Finset.mem_product.mp hp).1,
          diskSemi_toSet_subset_disk p hzp⟩
    have hq_mem : q ∈ W \ (V_semi : Set ℂ) := ⟨hq_not_hull, fun h ↦ hq_not_U (hV_sub_U h)⟩
    have hWp_sub_Uc : W \ (V_semi : Set ℂ) ⊆ Uᶜ := by
      have hU_closed : IsClosed U := (isCompact_unionObjects fun d _ ↦ d.isCompact_toSet).isClosed
      have hcov : W \ (V_semi : Set ℂ) ⊆ interior U ∪ Uᶜ := by
        intro z ⟨hzW, hzV⟩
        by_cases hzU : z ∈ U
        · left
          by_contra hnot_int
          have hfr : z ∈ frontier U := ⟨subset_closure hzU, hnot_int⟩
          rcases hfrontier_sub hfr with hK | hV
          · exact hzW (subset_filledHull hK)
          · exact hzV hV
        · exact Or.inr hzU
      by_contra hnot
      obtain ⟨z, hz, hzU⟩ := Set.not_subset.mp hnot
      have hz_int : z ∈ interior U := (hcov hz).resolve_right hzU
      obtain ⟨w, _, hw1, hw2⟩ := hWp_conn.isPreconnected (interior U) Uᶜ isOpen_interior
        hU_closed.isOpen_compl hcov ⟨z, hz, hz_int⟩ ⟨q, hq_mem, hq_not_U⟩
      exact hw2 (interior_subset hw1)
    have hWp_sub_cc : W \ (V_semi : Set ℂ) ⊆ connectedComponentIn Uᶜ q :=
      hWp_conn.isPreconnected.subset_connectedComponentIn hq_mem hWp_sub_Uc
    -- `W \ V_semi` is unbounded while `connectedComponentIn Uᶜ q` is bounded!
    have hbd_cc : IsBounded (connectedComponentIn Uᶜ q) :=
      ((isEnclosed_iff_isBounded_connectedComponentIn U q).mp hq).1
    obtain ⟨R1, hR1⟩ := hbd_cc.subset_closedBall (0 : ℂ)
    obtain ⟨R2, hR2⟩ := (isBounded_filledHull.mpr hK_exp_comp.isBounded).subset_closedBall (0 : ℂ)
    obtain ⟨R3, hR3⟩ := V_semi.finite_toSet.isBounded.subset_closedBall (0 : ℂ)
    set Rmax : ℝ := max (max R1 R2) (max R3 0) + 1
    have hRmax_pos : 0 < Rmax := by positivity
    let w : ℂ := (Rmax : ℂ)
    have hw_norm : dist w 0 = Rmax := by
      rw [dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hRmax_pos.le]
    have hw_W : w ∈ W := fun h ↦ by
      have := Metric.mem_closedBall.mp (hR2 h); linarith [le_max_right R1 R2,
        le_max_left (max R1 R2) (max R3 0)]
    have hw_V : w ∉ (V_semi : Set ℂ) := fun h ↦ by
      have := Metric.mem_closedBall.mp (hR3 h); linarith [le_max_left R3 0,
        le_max_right (max R1 R2) (max R3 0)]
    have hw_cc := Metric.mem_closedBall.mp (hR1 (hWp_sub_cc ⟨hw_W, hw_V⟩))
    linarith [le_max_left R1 R2, le_max_left (max R1 R2) (max R3 0)]
  -- Step 5: Apply `exists_curveArrangement_faces` to `E_exp` and package into `CurveSubarc` chords.
  have harr_exp : IsArcArrangement E_exp arc :=
    (isArcArrangement_elemArc S_semi diskSemi hpw).mono (Finset.filter_subset _ _)
  obtain ⟨_, leftF, rightF, -, hcirc⟩ := exists_curveArrangement_faces E_exp arc harr_exp
  let F_out := outerFace K_exp hK_exp_comp
  let χ : ConnectedComponents ↥K_expᶜ → ℤ := fun f ↦ if f = F_out then 0 else 1
  have hχ_out : χ F_out = 0 := by simp [χ]
  obtain ⟨hdiv_exp, hwind_exp⟩ := hcirc χ hχ_out
  let c : ((ClosedDisk × Bool) × ℕ) → ℤ := fun e ↦ χ (leftF e) - χ (rightF e)
  have hc_vals : ∀ e, c e = 0 ∨ c e = 1 ∨ c e = -1 := fun e ↦ by
    dsimp only [c, χ]; split_ifs <;> omega
  let E_act := E_exp.filter fun e ↦ c e ≠ 0
  let mkChord (e : (ClosedDisk × Bool) × ℕ) : CurveSubarc (ClosedDisk × Bool) :=
    if h : e ∈ E_all then
      ⟨e.1, decide (c e = 1), elemA S_semi diskSemi hpw e, elemB S_semi diskSemi hpw e,
        (elem_valid hpw h).1, (elem_valid hpw h).2.1, (elem_valid hpw h).2.2⟩
    else ⟨e.1, true, 0, 1, le_rfl, zero_lt_one, le_rfl⟩
  have hmk_inj : Set.InjOn mkChord (E_act : Set ((ClosedDisk × Bool) × ℕ)) := by
    intro e₁ h1 e₂ h2 heq
    have he1 := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).1
    have he2 := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).1
    simp only [mkChord, dite_eq_left he1, dite_eq_left he2] at heq
    have hp_eq : e₁.1 = e₂.1 := congrArg CurveSubarc.idx heq
    have hA_eq : elemA S_semi diskSemi hpw e₁ = elemA S_semi diskSemi hpw e₂ :=
      congrArg CurveSubarc.a heq
    rcases e₁ with ⟨p₁, k₁⟩; rcases e₂ with ⟨p₂, k₂⟩
    dsimp only at hp_eq; subst hp_eq
    have hk1 : k₁ + 1 < (elemPts S_semi diskSemi hpw p₁).length := ((mem_elemG_iff hpw).mp he1).2
    have hk2 : k₂ + 1 < (elemPts S_semi diskSemi hpw p₁).length := ((mem_elemG_iff hpw).mp he2).2
    rw [elemA_of_lt hpw hk1, elemA_of_lt hpw hk2] at hA_eq
    have hk_eq : k₁ = k₂ := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact lt_irrefl _ (hA_eq ▸ elemPts_strict hpw p₁ (by omega) (by omega) hlt)
      · exact lt_irrefl _ (hA_eq ▸ elemPts_strict hpw p₁ (by omega) (by omega) hgt)
    rw [hk_eq]
  let chords : Finset (CurveSubarc (ClosedDisk × Bool)) := E_act.image mkChord
  refine ⟨chords, ?_, ?_, ?_, ?_⟩
  · intro ch hch
    obtain ⟨e, he_act, rfl⟩ := Finset.mem_image.mp hch
    have he_all := (Finset.mem_filter.mp (Finset.mem_filter.mp he_act).1).1
    obtain ⟨hp_mem, hk_lt⟩ := (mem_elemG_iff hpw).mp he_all
    simp only [mkChord, dite_eq_left he_all, CurveSubarc.src_eq, CurveSubarc.dst_eq]
    have hA_V : (diskSemi e.1).gamma (elemA S_semi diskSemi hpw e) ∈ V_semi := by
      rw [elemA_of_lt hpw hk_lt]; exact (elemPts_mem_Icc hpw e.1 (by omega)).2
    have hB_V : (diskSemi e.1).gamma (elemB S_semi diskSemi hpw e) ∈ V_semi := by
      rw [elemB_of_lt hpw hk_lt]; exact (elemPts_mem_Icc hpw e.1 hk_lt).2
    refine ⟨hp_mem, ?_, ?_⟩ <;> split_ifs <;> assumption
  · calc chords.card = E_act.card := Finset.card_image_of_injOn hmk_inj
      _ ≤ E_exp.card := Finset.card_le_card (Finset.filter_subset _ _)
      _ ≤ 16 * S₀.card := hE_exp_card
  · intro v
    rw [Finset.sum_image hmk_inj]
    have hcong : ∑ e ∈ E_act,
        ((if (mkChord e).src diskSemi = v then (1 : ℤ) else 0) -
         (if (mkChord e).dst diskSemi = v then 1 else 0)) =
        ∑ e ∈ E_exp,
        ((if (arc e).gamma 0 = v then c e else 0) -
         (if (arc e).gamma 1 = v then c e else 0)) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun e he_exp ↦ ?_
      have he_all := (Finset.mem_filter.mp he_exp).1
      have hg0 : (arc e).gamma 0 = (diskSemi e.1).gamma (elemA S_semi diskSemi hpw e) := by
        rw [elemArc_gamma hpw he_all, AffineMap.lineMap_apply_zero]
      have hg1 : (arc e).gamma 1 = (diskSemi e.1).gamma (elemB S_semi diskSemi hpw e) := by
        rw [elemArc_gamma hpw he_all, AffineMap.lineMap_apply_one]
      rcases hc_vals e with h0 | h1 | hn1
      · simp [h0]
      · simp [h1, mkChord, dite_eq_left he_all, CurveSubarc.src_eq, CurveSubarc.dst_eq, hg0, hg1]
      · simp only [hn1, ne_eq, Int.reduceNeg, neg_eq_zero, one_ne_zero, not_false_eq_true,
          ↓reduceIte, mkChord, dite_eq_left he_all, CurveSubarc.src_eq, CurveSubarc.dst_eq,
          show decide ((-1 : ℤ) = 1) = false by decide, Bool.false_eq_true, hg0, hg1]
        split_ifs <;> ring
    rw [hcong]
    exact hdiv_exp v
  · intro q hq
    obtain ⟨hq_not_K, hq_hull⟩ := hencl_K_exp q hq
    have hwind_ch : ∑ ch ∈ chords, windingNumber (ch.toPlanarCurve diskSemi).gamma 0 1 q = 1 := by
      rw [Finset.sum_image hmk_inj]
      have hcong : ∑ e ∈ E_act, windingNumber ((mkChord e).toPlanarCurve diskSemi).gamma 0 1 q =
          ∑ e ∈ E_exp, (c e : ℂ) * windingNumber (arc e).gamma 0 1 q := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun e he_exp ↦ ?_
        have he_all := (Finset.mem_filter.mp he_exp).1
        have hq_not_e : q ∉ (arc e).toSet := fun h ↦
          hq_not_K (mem_unionObjects_iff.mpr ⟨e, he_exp, h⟩)
        have harc_eq : arc e =
            (diskSemi e.1).subarc (elem_valid hpw he_all).1 (elem_valid hpw he_all).2.1
              (elem_valid hpw he_all).2.2 :=
          elemArc_of_mem hpw (show e ∈ elemG S_semi diskSemi hpw from he_all)
        rcases hc_vals e with h0 | h1 | hn1
        · simp [h0]
        · simp [h1, mkChord, dite_eq_left he_all, CurveSubarc.toPlanarCurve_eq, harc_eq]
        · simp only [hn1, ne_eq, Int.reduceNeg, neg_eq_zero, one_ne_zero, not_false_eq_true,
            ↓reduceIte, mkChord, dite_eq_left he_all, CurveSubarc.toPlanarCurve_eq,
            show decide ((-1 : ℤ) = 1) = false by decide, Bool.false_eq_true, Int.cast_neg,
            Int.cast_one, neg_one_mul]
          rw [← harc_eq, PlanarCurve.windingNumber_reverse _ hq_not_e]
      rw [hcong, hwind_exp q hq_not_K]
      have hnot_out : ConnectedComponents.mk (⟨q, hq_not_K⟩ : ↥K_expᶜ) ≠ F_out := fun heq ↦ by
        have hmem := mem_faceSet_iff.mpr ⟨hq_not_K, heq⟩
        rw [faceSet_outerFace K_exp hK_exp_comp] at hmem
        exact hmem hq_hull
      simp [χ, hnot_out]
    have hdiv_ch : ∀ v : ℂ, ∑ ch ∈ chords,
        ((if (ch.toPlanarCurve diskSemi).gamma 0 = v then (1 : ℤ) else 0) -
         (if (ch.toPlanarCurve diskSemi).gamma 1 = v then 1 else 0)) = 0 := fun v ↦ by
      rw [Finset.sum_image hmk_inj]
      have hcong : ∑ e ∈ E_act,
          ((if ((mkChord e).toPlanarCurve diskSemi).gamma 0 = v then (1 : ℤ) else 0) -
           (if ((mkChord e).toPlanarCurve diskSemi).gamma 1 = v then 1 else 0)) =
          ∑ e ∈ E_exp,
          ((if (arc e).gamma 0 = v then c e else 0) -
           (if (arc e).gamma 1 = v then c e else 0)) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun e he_exp ↦ ?_
        have he_all := (Finset.mem_filter.mp he_exp).1
        have hg0 : (arc e).gamma 0 = (diskSemi e.1).gamma (elemA S_semi diskSemi hpw e) := by
          rw [elemArc_gamma hpw he_all, AffineMap.lineMap_apply_zero]
        have hg1 : (arc e).gamma 1 = (diskSemi e.1).gamma (elemB S_semi diskSemi hpw e) := by
          rw [elemArc_gamma hpw he_all, AffineMap.lineMap_apply_one]
        rcases hc_vals e with h0 | h1 | hn1
        · simp [h0]
        · simp [h1, mkChord, dite_eq_left he_all, CurveSubarc.gamma_zero_eq_src,
            CurveSubarc.gamma_one_eq_dst, CurveSubarc.src_eq, CurveSubarc.dst_eq, hg0, hg1]
        · simp only [hn1, ne_eq, Int.reduceNeg, neg_eq_zero, one_ne_zero, not_false_eq_true,
            ↓reduceIte, mkChord, dite_eq_left he_all, CurveSubarc.gamma_zero_eq_src,
            CurveSubarc.gamma_one_eq_dst, CurveSubarc.src_eq, CurveSubarc.dst_eq,
            show decide ((-1 : ℤ) = 1) = false by decide, Bool.false_eq_true, hg0, hg1]
          split_ifs <;> ring
      rw [hcong]
      exact hdiv_exp v
    have hq_not_ch : ∀ ch ∈ chords, q ∉ (ch.toPlanarCurve diskSemi).toSet := by
      intro ch hch hmem
      obtain ⟨e, he_act, rfl⟩ := Finset.mem_image.mp hch
      have he_exp := (Finset.mem_filter.mp he_act).1
      have he_all := (Finset.mem_filter.mp he_exp).1
      have hset : ((mkChord e).toPlanarCurve diskSemi).toSet = (arc e).toSet := by
        have harc_eq : arc e =
            (diskSemi e.1).subarc (elem_valid hpw he_all).1 (elem_valid hpw he_all).2.1
              (elem_valid hpw he_all).2.2 :=
          elemArc_of_mem hpw (show e ∈ elemG S_semi diskSemi hpw from he_all)
        simp only [mkChord, dite_eq_left he_all, CurveSubarc.toPlanarCurve_eq, harc_eq]
        cases decide (c e = 1)
        · simp [PlanarCurve.reverse_toSet]
        · simp
      rw [hset] at hmem
      exact hq_not_K (mem_unionObjects_iff.mpr ⟨e, he_exp, hmem⟩)
    have hre := sum_arcIntWind_eq_re_windingNumber_of_div_zero chords
      (fun ch ↦ ch.toPlanarCurve diskSemi) (fun _ ↦ 1) hdiv_ch hq_not_ch
    simp only [one_mul, Int.cast_one] at hre
    rw [hwind_ch, Complex.one_re] at hre
    exact Int.cast_injective (α := ℝ) (by simpa using hre)

/-- **Linear disk outer-face circulation (`Kedem–Livne–Pach–Sharir 1986`, `main.tex:258, 554`)**:
every finite disk family `S` admits a vertex-balanced circulation of at most `16 * S.card`
semicircle subarcs on `nonRedundantDisks S` whose `arcIntWind` sum equals `1` around every point
enclosed by `unionObjects ClosedDisk.toSet S`. -/
theorem exists_disk_outerFace_circulation (S : Finset ClosedDisk) :
    let S₀ := nonRedundantDisks S
    let S_semi := S₀ ×ˢ (Finset.univ : Finset Bool)
    let hpw := diskSemi_pairwiseInterBound S₀ (nonRedundantDisks_center_injOn S)
    ∃ chords : Finset (CurveSubarc (ClosedDisk × Bool)),
      (∀ ch ∈ chords, ch.idx ∈ S_semi ∧
        ch.src diskSemi ∈ curveArrVerts S_semi diskSemi hpw ∧
        ch.dst diskSemi ∈ curveArrVerts S_semi diskSemi hpw) ∧
      chords.card ≤ 16 * S.card ∧
      (∀ v : ℂ, ∑ ch ∈ chords,
        ((if ch.src diskSemi = v then (1 : ℤ) else 0) -
         (if ch.dst diskSemi = v then 1 else 0)) = 0) ∧
      (∀ q : ℂ, IsEnclosed (unionObjects ClosedDisk.toSet S) q →
        ∑ ch ∈ chords, arcIntWind (ch.toPlanarCurve diskSemi).gamma 0 1 q = 1) := by
  intro S₀ S_semi hpw
  obtain ⟨chords, hspec, hcard, hdiv, hwind⟩ :=
    exists_nonRedundant_disk_outerFace_circulation S₀
      (fun _ h1 _ h2 hsub ↦ nonRedundantDisks_irred h1 h2 hsub)
      (nonRedundantDisks_center_injOn S)
  refine ⟨chords, hspec, hcard.trans (Nat.mul_le_mul_left 16
    (Finset.card_le_card (nonRedundantDisks_subset S))), hdiv, fun q hq ↦ ?_⟩
  rw [← unionObjects_nonRedundantDisks S] at hq
  exact hwind q hq

end DiskOuterFace

end Papers.arxiv_2402_17322
