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

public import Papers.arxiv_2402_17322.OuterFaceFeelers

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Winding Gap Lemma and Davenport–Schinzel Bound on the Outer-Face Feeler Word

This module proves the two core topological theorems on `OuterFaceFeelerSystem`:

## Main results

- `OuterFaceFeelerSystem.gap_adj`: **Winding Gap Lemma** — if two adjacent entries `a, a + 1` in
  angle-sorted order share the same `4|S|`-alphabet letter, then every intermediate elementary side
  `m` strictly between them has `dirRightF α m = F_out`.
- `OuterFaceFeelerSystem.dedup_W4_length_le_dsMax`: proves `AvoidsAlt (s + 4) F.W4` (by ruling out
  same-curve alternations of length `3` via `CrosscutData.self_curve_disjoint_rightPocket`, and
  distinct-curve alternations of length `s + 4` via `s + 1` disjoint open parameter boxes forcing
  `s + 1` distinct intersections), yielding `(dedupAdj F.W4).length ≤ dsMax (s + 2) (4 * S.card)`.
-/

public section

namespace Papers.arxiv_2402_17322

open Complex ComplexConjugate Filter Metric Set Topology
open TauCeti TauCeti.Contour

namespace OuterFaceFeelerSystem

variable {ι : Type*} {S : Finset ι} {curve : ι → PlanarCurve} {s : ℕ}
  {hpw : PairwiseInterBound s S curve} (F : OuterFaceFeelerSystem S curve hpw)

/-- **Winding Gap Lemma**: if two adjacent entries `a, a + 1` in angle-sorted order carry the same
`4|S|`-alphabet letter, then every intermediate elementary side `m` strictly between
`(F.fOf (F.eOrd a)).2` and `(F.fOf (F.eOrd (a + 1))).2` has `F.dirRightF α m = F.F_out`. -/
theorem gap_adj {a : Fin F.N} (ha1 : a.1 + 1 < F.N)
    (hlet : F.letter4 a = F.letter4 ⟨a.1 + 1, ha1⟩)
    {m : ℕ} (hm1 : (F.fOf (F.eOrd a)).2 < m) (hm2 : m < (F.fOf (F.eOrd ⟨a.1 + 1, ha1⟩)).2) :
    F.dirRightF (F.fOf (F.eOrd a)).1 m = F.F_out := by
  classical
  let b : Fin F.N := ⟨a.1 + 1, ha1⟩
  have hαeq : (F.fOf (F.eOrd a)).1 = (F.fOf (F.eOrd b)).1 := by
    simpa [OuterFaceFeelerSystem.letter4_fst, b] using congrArg Prod.fst hlet
  have ht_lt : F.tF (F.eOrd a) < F.tF (F.eOrd b) := F.t_strictMono_same (by simp [b]) hlet
  have hφ_lt : F.φF (F.eOrd a) < F.φF (F.eOrd b) := F.hφ_ord_inc a b (by simp [b])
  have hφ_span : F.φF (F.eOrd b) < F.φF (F.eOrd a) + 2 * Real.pi := by
    linarith [(F.hφ_mem (F.eOrd a)).1, (F.hφ_mem (F.eOrd b)).2]
  obtain ⟨D, hDR, hDα, hDt1, hDt2, hDφ1, hDφ2, hDπ1, hDπ2⟩ :=
    F.mk_crosscut hαeq ht_lt hφ_lt hφ_span rfl
  obtain ⟨hv1, hd1, f₁', hf1_c, hπ1_d, hf1_0, -⟩ := F.invπ_smooth (F.eOrd a)
  obtain ⟨hv2, hd2, f₂', hf2_c, hπ2_d, hf2_0, -⟩ := F.invπ_smooth (F.eOrd b)
  have hself := D.self_curve_disjoint_rightPocket hv1 (by simpa [hDα, hDt1] using hd1)
    hv2 (by simpa [hDα, hDt2, hαeq] using hd2)
    (mul_pos zero_lt_two (F.hδ_pos (F.eOrd a))) (mul_pos zero_lt_two (F.hδ_pos (F.eOrd b)))
    hf1_c (by simpa [hDπ1] using hπ1_d) hf1_0
    hf2_c (by simpa [hDπ2] using hπ2_d) hf2_0
  have harr := isArcArrangement_elemArc S curve hpw
  -- Every active `e ∈ elemG` (`c_elem e ≠ 0`) has `ι '' (elemArc e).toSet` disjoint from
  -- `D.rightPocket`.
  have hB_disj_pocket : ∀ e ∈ elemG S curve hpw, F.c_elem e ≠ 0 →
      Disjoint ((fun z : ℂ ↦ (z - F.z₀)⁻¹) '' (elemArc S curve hpw e).toSet) D.rightPocket := by
    intro e he hce
    rw [Set.disjoint_left]
    rintro _ ⟨z, hze, rfl⟩ hwP
    by_cases hsame_curve : e.1 = (F.fOf (F.eOrd a)).1.1
    · have hz_on_dir : z ∈ (dirCurve curve (F.fOf (F.eOrd a)).1).toSet := by
        rw [elemArc_toSet hpw he] at hze; obtain ⟨t, ht, rfl⟩ := hze
        have hv := elem_valid hpw he
        have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨hv.1.trans ht.1, ht.2.trans hv.2.2⟩
        cases hb : (F.fOf (F.eOrd a)).1.2
        · exact (dirCurve curve _).toSet_eq ▸ ⟨1 - t,
            ⟨by linarith [ht_icc.2], by linarith [ht_icc.1]⟩,
            by simp [dirCurve_eq, hb, hsame_curve]⟩
        · exact (dirCurve curve _).toSet_eq ▸
            ⟨t, ht_icc, by simp [dirCurve_eq, hb, hsame_curve]⟩
      rw [PlanarCurve.toSet_eq] at hz_on_dir; obtain ⟨t, ht, hteq⟩ := hz_on_dir
      exact hself.2.2 t ht (by simpa [hDα, hteq] using hwP)
    · have hz₀_not_e : F.z₀ ∉ (elemArc S curve hpw e).toSet := fun h ↦
        F.hz₀_not_K (F.K_elem_eq_K ▸ mem_unionObjects_iff.mpr ⟨e, he, h⟩)
      let e_inv := (elemArc S curve hpw e).invert F.z₀ hz₀_not_e
      have hz_inv_mem : (z - F.z₀)⁻¹ ∈ e_inv.toSet := by
        rw [PlanarCurve.invert_toSet]; exact ⟨z, hze, rfl⟩
      obtain ⟨t_e, ht_e, hte_eq⟩ := PlanarCurve.toSet_eq e_inv ▸ hz_inv_mem
      have he_cont : ContinuousOn e_inv.gamma (Set.Icc 0 1) := by
        have h := e_inv.ac.continuousOn; rwa [Set.uIcc_of_le (zero_le_one' ℝ)] at h
      obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhdsWithin_iff.mp
        (he_cont t_e ht_e (D.isOpen_rightPocket.mem_nhds (hte_eq.symm ▸ hwP)))
      let t_oo : ℝ :=
        if t_e < 1 / 2 then min (t_e + δ / 2) (1 / 2) else max (t_e - δ / 2) (1 / 2)
      have ht_oo_mem : t_oo ∈ Set.Ioo (0 : ℝ) 1 := by
        dsimp only [t_oo]; split_ifs with hlt
        · exact ⟨lt_min (by linarith [ht_e.1]) (by norm_num),
            lt_of_le_of_lt (min_le_right _ _) (by norm_num)⟩
        · exact ⟨lt_of_lt_of_le (by norm_num) (le_max_right _ _),
            max_lt (by linarith [ht_e.2]) (by norm_num)⟩
      have ht_oo_P : e_inv.gamma t_oo ∈ D.rightPocket := by
        refine hδ_sub ⟨?_, ⟨ht_oo_mem.1.le, ht_oo_mem.2.le⟩⟩
        rw [Metric.mem_ball, Real.dist_eq]; dsimp only [t_oo]; split_ifs with hlt
        · rw [abs_of_nonneg (by linarith [le_min (by linarith : t_e ≤ t_e + δ / 2) hlt.le])]
          linarith [min_le_left (t_e + δ / 2) (1 / 2 : ℝ)]
        · rw [abs_of_nonpos (by
            linarith [max_le (by linarith : t_e - δ / 2 ≤ t_e) (le_of_not_gt hlt)])]
          linarith [le_max_left (t_e - δ / 2) (1 / 2 : ℝ)]
      have hex_je : ∃ j_e : Fin F.N, dirElemIdx S curve hpw (F.fOf j_e).1 (F.fOf j_e).2 = e := by
        have hlr : F.rightF e = F.F_out ∨ F.leftF e = F.F_out := by
          by_contra h; push Not at h; apply hce
          rw [F.c_elem_eq, F.χ_of_ne_outerFace h.2, F.χ_of_ne_outerFace h.1, sub_self]
        have he_G := (mem_elemG_iff hpw).mp he
        have he_G2 : e.2 + 1 < (elemPts S curve hpw e.1).length := he_G.2
        have hlen2 := elemPts_length_ge_two hpw he_G.1
        rcases hlr with hR | hL
        · obtain ⟨j_e, hje⟩ := F.hfOf_surj (e.1, true) e.2 he_G.1 he_G2
            (by change F.rightF (e.1, e.2) = F.F_out; exact hR)
          exact ⟨j_e, by simp [hje, dirElemIdx_eq]⟩
        · have hidx : (elemPts S curve hpw e.1).length - 2 -
              ((elemPts S curve hpw e.1).length - 2 - e.2) = e.2 := by omega
          have hk_rev : (elemPts S curve hpw e.1).length - 2 - e.2 + 1 <
              (elemPts S curve hpw (e.1, false).1).length := by dsimp only; omega
          obtain ⟨j_e, hje⟩ := F.hfOf_surj (e.1, false)
            ((elemPts S curve hpw e.1).length - 2 - e.2) he_G.1 hk_rev
            (by change F.leftF (e.1, (elemPts S curve hpw e.1).length - 2 -
                  ((elemPts S curve hpw e.1).length - 2 - e.2)) = F.F_out
                rw [hidx]; exact hL)
          refine ⟨j_e, ?_⟩
          simp only [hje, dirElemIdx_eq, Bool.false_eq_true, ↓reduceIte]
          exact Prod.ext rfl hidx
      obtain ⟨j_e, hje_eq⟩ := hex_je
      have hje_i : (F.fOf j_e).1.1 ≠ (F.fOf (F.eOrd a)).1.1 := by
        have : (F.fOf j_e).1.1 = e.1 :=
          (dirElemIdx_fst S curve hpw _ _).symm.trans (congrArg Prod.fst hje_eq)
        rwa [this]
      have he_open_disj : e_inv.openInterior ⊆ D.rightTraceᶜ := by
        intro w hw hrt
        obtain ⟨s', hs', rfl⟩ := (e_inv.mem_openInterior_iff w).mp hw
        rw [D.rightTrace_eq, D.image_crosscut] at hrt
        have hse_K : (elemArc S curve hpw e).gamma s' ∈ F.K :=
          F.K_elem_eq_K ▸ mem_unionObjects_iff.mpr
            ⟨e, he, (elemArc S curve hpw e).openInterior_subset_toSet
              ((elemArc S curve hpw e).mem_openInterior hs')⟩
        rcases hrt with ((hπ1' | hα') | hπ2') | ⟨θ, -, hcirc'⟩
        · rw [hDπ1, F.invπ_toSet] at hπ1'; obtain ⟨u, hu, hu_eq⟩ := hπ1'
          have hzu : u = (elemArc S curve hpw e).gamma s' := by
            simpa [e_inv, PlanarCurve.invert_gamma] using hu_eq
          rw [PlanarCurve.toSet_eq] at hu; obtain ⟨r, hr, rfl⟩ := hu
          rcases eq_or_lt_of_le hr.1 with rfl | hr0
          · rw [F.hπ0 (F.eOrd a)] at hzu
            have hne_e : e ≠ dirElemIdx S curve hpw (F.fOf (F.eOrd a)).1 (F.fOf (F.eOrd a)).2 :=
              fun h ↦ hsame_curve ((congrArg Prod.fst h).trans (dirElemIdx_fst S curve hpw _ _))
            have hea : dirElemIdx S curve hpw (F.fOf (F.eOrd a)).1 (F.fOf (F.eOrd a)).2 ∈
                elemG S curve hpw := by
              have hma := F.hfOf_mem (F.eOrd a); rw [mem_elemG_iff]
              cases hb : (F.fOf (F.eOrd a)).1.2 <;> simp [dirElemIdx_eq, hb, hma.1] <;> omega
            exact Set.disjoint_left.mp (isArcArrangement_iff.mp harr e he _ hea hne_e)
              ((elemArc S curve hpw e).mem_openInterior hs')
              ((elemArc S curve hpw _).openInterior_subset_toSet
                (hzu ▸ F.hpt_in_open (F.eOrd a)))
          · rcases eq_or_lt_of_le hr.2 with rfl | hr1
            · rw [F.hπ1 (F.eOrd a)] at hzu
              exact F.hcb_sub (circleMap_mem_closedBall F.z₀ F.hε_pos.le _)
                (subset_filledHull (hzu ▸ hse_K))
            · exact (F.hπ_oo (F.eOrd a) r ⟨hr0, hr1⟩).1 (subset_filledHull (hzu ▸ hse_K))
        · obtain ⟨t, ht, hteq⟩ := hα'
          have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨D.ht₁_pos.le.trans ht.1, ht.2.trans D.ht₂_lt.le⟩
          have hz_eq : (elemArc S curve hpw e).gamma s' =
              (dirCurve curve (F.fOf (F.eOrd a)).1).gamma t := by
            simpa [e_inv, hDα] using hteq.symm
          have hz_on_a : (elemArc S curve hpw e).gamma s' ∈
              (curve (F.fOf (F.eOrd a)).1.1).toSet := by
            rw [hz_eq]
            cases hb : (F.fOf (F.eOrd a)).1.2
            · exact (curve _).toSet_eq ▸
                ⟨1 - t, ⟨by linarith [ht_icc.2], by linarith [ht_icc.1]⟩,
                  by simp [dirCurve_eq, hb]⟩
            · exact (curve _).toSet_eq ▸ ⟨t, ht_icc, by simp [dirCurve_eq, hb]⟩
          have hz_V : (elemArc S curve hpw e).gamma s' ∈ curveArrVerts S curve hpw :=
            (mem_curveArrVerts_iff hpw).mpr (Or.inr
              ⟨e.1, ((mem_elemG_iff hpw).mp he).1, (F.fOf (F.eOrd a)).1.1,
                (F.hfOf_mem (F.eOrd a)).1, hsame_curve,
                (elemArc_toSet hpw he ▸ (elemArc S curve hpw e).openInterior_subset_toSet
                  ((elemArc S curve hpw e).mem_openInterior hs')).elim fun u hu ↦
                  (curve e.1).toSet_eq ▸ ⟨u, ⟨(elem_valid hpw he).1.trans hu.1.1,
                    hu.1.2.trans (elem_valid hpw he).2.2⟩, hu.2⟩,
                hz_on_a⟩)
          let u := AffineMap.lineMap (elemA S curve hpw e) (elemB S curve hpw e) s'
          have hu_oo : u ∈ Set.Ioo (elemA S curve hpw e) (elemB S curve hpw e) := by
            simp only [u, AffineMap.lineMap_apply_ring']
            have hv := (elem_valid hpw he).2.1
            exact ⟨by nlinarith [hs'.1, hv], by nlinarith [hs'.2, hv]⟩
          have hu_mem : u ∈ elemPts S curve hpw e.1 := (mem_elemPts_iff hpw e.1).mpr
            ⟨⟨(elem_valid hpw he).1.trans hu_oo.1.le, hu_oo.2.le.trans (elem_valid hpw he).2.2⟩,
              by simpa [elemArc_gamma hpw he] using hz_V⟩
          obtain ⟨r, hr, hreq⟩ := List.mem_iff_getElem.mp hu_mem
          have hk_e := ((mem_elemG_iff hpw).mp he).2
          rw [elemA_of_lt hpw hk_e, elemB_of_lt hpw hk_e] at hu_oo
          rcases lt_trichotomy r e.2 with hlt | rfl | hgt
          · linarith [elemPts_strict hpw e.1 hr (by omega) hlt, hu_oo.1]
          · linarith [hu_oo.1]
          · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hgt) with rfl | hgt'
            · linarith [hu_oo.2]
            · linarith [elemPts_strict hpw e.1 hk_e hr hgt', hu_oo.2]
        · rw [hDπ2, F.invπ_toSet] at hπ2'; obtain ⟨u, hu, hu_eq⟩ := hπ2'
          have hzu : u = (elemArc S curve hpw e).gamma s' := by
            simpa [e_inv, PlanarCurve.invert_gamma] using hu_eq
          rw [PlanarCurve.toSet_eq] at hu; obtain ⟨r, hr, rfl⟩ := hu
          rcases eq_or_lt_of_le hr.1 with rfl | hr0
          · rw [F.hπ0 (F.eOrd b)] at hzu
            have hne_e : e ≠ dirElemIdx S curve hpw (F.fOf (F.eOrd b)).1 (F.fOf (F.eOrd b)).2 :=
              fun h ↦ hsame_curve ((congrArg Prod.fst h).trans
                ((dirElemIdx_fst S curve hpw _ _).trans (congrArg Prod.fst hαeq).symm))
            have heb : dirElemIdx S curve hpw (F.fOf (F.eOrd b)).1 (F.fOf (F.eOrd b)).2 ∈
                elemG S curve hpw := by
              have hmb := F.hfOf_mem (F.eOrd b); rw [mem_elemG_iff]
              cases hb : (F.fOf (F.eOrd b)).1.2 <;> simp [dirElemIdx_eq, hb, hmb.1] <;> omega
            exact Set.disjoint_left.mp (isArcArrangement_iff.mp harr e he _ heb hne_e)
              ((elemArc S curve hpw e).mem_openInterior hs')
              ((elemArc S curve hpw _).openInterior_subset_toSet
                (hzu ▸ F.hpt_in_open (F.eOrd b)))
          · rcases eq_or_lt_of_le hr.2 with rfl | hr1
            · rw [F.hπ1 (F.eOrd b)] at hzu
              exact F.hcb_sub (circleMap_mem_closedBall F.z₀ F.hε_pos.le _)
                (subset_filledHull (hzu ▸ hse_K))
            · exact (F.hπ_oo (F.eOrd b) r ⟨hr0, hr1⟩).1 (subset_filledHull (hzu ▸ hse_K))
        · exact circleMap_notMem_ball 0 D.R θ (hcirc'.symm ▸ (by
            rw [hDR, show e_inv.gamma s' = ((elemArc S curve hpw e).gamma s' - F.z₀)⁻¹
              from PlanarCurve.invert_gamma _ _ _ s',
              show F.R = 1 / F.ε from rfl,
              invert_mem_ball_iff (z₀ := F.z₀) (z := (elemArc S curve hpw e).gamma s')
                F.hε_pos (fun h ↦ F.hz₀_not_K (h ▸ hse_K))]
            exact fun h ↦ F.hcb_sub h (subset_filledHull hse_K)))
      have hp_je_in_open : (F.invπ j_e).gamma 0 ∈ e_inv.openInterior := by
        rw [e_inv.mem_openInterior_iff]
        obtain ⟨s₀, hs₀, hs₀_eq⟩ :=
          ((elemArc S curve hpw e).mem_openInterior_iff (F.pF j_e)).mp (hje_eq ▸ F.hpt_in_open j_e)
        exact ⟨s₀, hs₀, by simp [e_inv, F.invπ_gamma, PlanarCurve.invert_gamma, F.hπ0 j_e,
          F.pF_eq, hs₀_eq]⟩
      have hje_in_P : (F.invπ j_e).gamma 0 ∈ TauCeti.filledHull D.rightTrace := by
        have hconn := e_inv.isConnected_openInterior.isPreconnected.subset_connectedComponentIn
          (e_inv.mem_openInterior ht_oo_mem) he_open_disj hp_je_in_open
        exact (mem_filledHull_iff_of_mem_connectedComponentIn hconn).mpr ht_oo_P.1
      have hdisj_je := F.feeler_disj_crosscut hαeq hje_i hDα hDπ1 hDπ2
      have hne_a : j_e ≠ F.eOrd a := fun h ↦ hje_i (by subst h; rfl)
      have hne_b : j_e ≠ F.eOrd b := fun h ↦ hje_i (by subst h; exact congrArg Prod.fst hαeq.symm)
      let ψ := if D.φ₁ < F.φF j_e then F.φF j_e else F.φF j_e + 2 * Real.pi
      have hψ_circle : (F.invπ j_e).gamma 1 = circleMap 0 D.R ψ := by
        rw [F.hinvπ_1 j_e, hDR]; dsimp only [ψ]; split_ifs with h
        · rfl
        · rw [periodic_circleMap]
      have hψ_in_span : ψ ∈ Set.Ioo D.φ₁ (D.φ₁ + 2 * Real.pi) := by
        dsimp only [ψ]; rw [hDφ1]; split_ifs with h
        · exact ⟨h, by linarith [(F.hφ_mem (F.eOrd a)).1, (F.hφ_mem j_e).2]⟩
        · have := lt_of_le_of_ne (le_of_not_gt h) fun heq ↦ hne_a (F.hφ_inj heq)
          exact ⟨by linarith [(F.hφ_mem (F.eOrd a)).2, (F.hφ_mem j_e).1], by linarith⟩
      have hψ_ne_φ2 : ψ ≠ D.φ₂ := fun h ↦ by
        have h1 : (F.invπ j_e).gamma 1 = (F.invπ (F.eOrd b)).gamma 1 :=
          hψ_circle.trans (by rw [h, hDφ2, hDR]; exact (F.hinvπ_1 (F.eOrd b)).symm)
        exact Set.disjoint_left.mp (F.hinvπ_disj hne_b)
          (PlanarCurve.end_mem_toSet _) (h1 ▸ PlanarCurve.end_mem_toSet _)
      have hψ_lt_φ2 : ψ < D.φ₂ := by
        by_contra hge
        have hgt : D.φ₂ < ψ := lt_of_le_of_ne (le_of_not_gt hge) hψ_ne_φ2.symm
        exact D.feeler_notMem_filledHull_of_angle_mem ⟨hgt, hψ_in_span.2⟩ hψ_circle
          (fun t ht ↦ hDR ▸ F.hinvπ_ball j_e ht) hdisj_je 0 ⟨le_rfl, zero_lt_one⟩ hje_in_P
      have hφ_between : F.φF (F.eOrd a) < F.φF j_e ∧ F.φF j_e < F.φF (F.eOrd b) := by
        dsimp only [ψ] at hψ_lt_φ2 hψ_in_span
        rw [hDφ1] at hψ_lt_φ2 hψ_in_span; rw [hDφ2] at hψ_lt_φ2
        split_ifs at hψ_lt_φ2 hψ_in_span with h
        · exact ⟨h, hψ_lt_φ2⟩
        · linarith [(F.hφ_mem (F.eOrd b)).2, (F.hφ_mem j_e).1]
      let r_e : Fin F.N := F.eOrd.symm j_e
      have hre_eq : F.eOrd r_e = j_e := Equiv.apply_symm_apply F.eOrd j_e
      have ha_lt_re : a.1 < r_e.1 := by
        by_contra hle; push Not at hle
        rcases eq_or_lt_of_le hle with heq | hgt
        · have heq' : r_e = a := Fin.ext heq; rw [heq'] at hre_eq; rw [hre_eq] at hφ_between
          linarith
        · have hlt' : F.φF (F.eOrd r_e) < F.φF (F.eOrd a) := F.hφ_ord_inc r_e a hgt
          rw [hre_eq] at hlt'; linarith
      have hre_lt_b : r_e.1 < b.1 := by
        by_contra hle; push Not at hle
        rcases eq_or_lt_of_le hle with heq | hgt
        · have heq' : r_e = b := Fin.ext heq.symm; rw [heq'] at hre_eq; rw [hre_eq] at hφ_between
          linarith
        · have hlt' : F.φF (F.eOrd b) < F.φF (F.eOrd r_e) := F.hφ_ord_inc b r_e hgt
          rw [hre_eq] at hlt'; linarith
      simp only [b] at hre_lt_b; omega
  -- Locally constant pulled-back winding sum `F_pb` on `D.rightPocket`!
  let E_B : Finset (ι × ℕ) := (elemG S curve hpw).filter fun e ↦ F.c_elem e ≠ 0
  let arc_B (e : ι × ℕ) : PlanarCurve :=
    if 0 < F.c_elem e then elemArc S curve hpw e else (elemArc S curve hpw e).reverse
  have hc_B_pm : ∀ e ∈ E_B, F.c_elem e = 1 ∨ F.c_elem e = -1 := by
    intro e he; have hne := (Finset.mem_filter.mp he).2
    rw [F.c_elem_eq] at hne ⊢
    by_cases hL : F.leftF e = F.F_out <;> by_cases hR : F.rightF e = F.F_out
    · rw [hL, hR, F.χ_outerFace] at hne; omega
    · rw [hL, F.χ_outerFace, F.χ_of_ne_outerFace hR]; omega
    · rw [hR, F.χ_outerFace, F.χ_of_ne_outerFace hL]; omega
    · rw [F.χ_of_ne_outerFace hL, F.χ_of_ne_outerFace hR] at hne; omega
  have hdiv_B : ∀ v : ℂ, ∑ e ∈ E_B,
      ((if (arc_B e).gamma 0 = v then (1 : ℤ) else 0) -
       (if (arc_B e).gamma 1 = v then 1 else 0)) = 0 := by
    intro v
    have h1 := F.hdiv_elem v
    change ∑ e ∈ elemG S curve hpw,
      ((if (elemArc S curve hpw e).gamma 0 = v then F.c_elem e else 0) -
       (if (elemArc S curve hpw e).gamma 1 = v then F.c_elem e else 0)) = 0 at h1
    rw [← Finset.sum_filter_add_sum_filter_not (elemG S curve hpw) (fun e ↦ F.c_elem e ≠ 0)] at h1
    have hzero : ∑ e ∈ (elemG S curve hpw).filter (fun e ↦ ¬ F.c_elem e ≠ 0),
        ((if (elemArc S curve hpw e).gamma 0 = v then F.c_elem e else 0) -
         (if (elemArc S curve hpw e).gamma 1 = v then F.c_elem e else 0)) = 0 :=
      Finset.sum_eq_zero fun e he ↦ by
        have hc0 : F.c_elem e = 0 := not_not.mp (Finset.mem_filter.mp he).2; simp [hc0]
    rw [hzero, add_zero] at h1
    refine (Finset.sum_congr rfl fun e he ↦ ?_).trans h1
    rcases hc_B_pm e he with hc1 | hcm1
    · simp only [arc_B, hc1, show (0 : ℤ) < 1 by omega, ↓reduceIte]
    · simp only [arc_B, hcm1, show ¬ (0 : ℤ) < -1 by omega, ↓reduceIte, PlanarCurve.reverse_gamma,
        sub_zero, sub_self]
      split_ifs <;> ring
  have hW_B_eq : ∀ z : ℂ, (hz : z ∈ F.K_elemᶜ) →
      ∑ e ∈ E_B, windingNumber (arc_B e).gamma 0 1 z =
        (F.χ (ConnectedComponents.mk ⟨z, hz⟩) : ℂ) := by
    intro z hz
    have h1 := F.hwind_elem z hz
    change ∑ e ∈ elemG S curve hpw,
      (F.c_elem e : ℂ) * windingNumber (elemArc S curve hpw e).gamma 0 1 z =
        (F.χ (ConnectedComponents.mk ⟨z, hz⟩) : ℂ) at h1
    rw [← Finset.sum_filter_add_sum_filter_not (elemG S curve hpw) (fun e ↦ F.c_elem e ≠ 0)] at h1
    have hzero : ∑ e ∈ (elemG S curve hpw).filter (fun e ↦ ¬ F.c_elem e ≠ 0),
        (F.c_elem e : ℂ) * windingNumber (elemArc S curve hpw e).gamma 0 1 z = 0 :=
      Finset.sum_eq_zero fun e he ↦ by
        have hc0 : F.c_elem e = 0 := not_not.mp (Finset.mem_filter.mp he).2; simp [hc0]
    rw [hzero, add_zero] at h1; rw [← h1]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    have hz_e : z ∉ (elemArc S curve hpw e).toSet := fun h ↦
      hz (mem_unionObjects_iff.mpr ⟨e, (Finset.mem_filter.mp he).1, h⟩)
    rcases hc_B_pm e he with hc1 | hcm1
    · simp [arc_B, hc1]
    · simp [arc_B, hcm1, PlanarCurve.windingNumber_reverse _ hz_e]
  let W_B (z : ℂ) : ℂ := ∑ e ∈ E_B, windingNumber (arc_B e).gamma 0 1 z
  let F_pb (w : ℂ) : ℂ := if w = 0 then 0 else W_B (F.z₀ + w⁻¹)
  have hK_B_comp : IsCompact (unionObjects (fun e ↦ (arc_B e).toSet) E_B) :=
    isCompact_unionObjects fun e _ ↦ (arc_B e).isCompact_toSet
  have hF_loc : IsLocallyConstant (fun w : ↥D.rightPocket ↦ F_pb w.1) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    rintro ⟨w, hwP⟩
    by_cases hw0 : w = 0
    · have hbd := TauCeti.isBounded_filledHull.mpr (isCompact_curveUnion S curve).isBounded
      obtain ⟨M, hM⟩ := hbd.subset_closedBall F.z₀
      let ρ := 1 / (max M 0 + 1)
      have hρ_pos : 0 < ρ := by positivity
      have hnhds : Subtype.val ⁻¹' Metric.ball (0 : ℂ) ρ ∈ 𝓝 (⟨w, hwP⟩ : ↥D.rightPocket) := by
        have h := continuous_subtype_val.continuousAt (x := (⟨w, hwP⟩ : ↥D.rightPocket))
          (by simpa [hw0] using Metric.ball_mem_nhds (0 : ℂ) hρ_pos)
        exact h
      filter_upwards [hnhds] with ⟨u, huP⟩ hu_ball
      change F_pb u = F_pb w
      rw [hw0]; simp only [F_pb, ↓reduceIte]
      split_ifs with hu0
      · rfl
      · have hnorm_u : ‖u‖ < ρ := by simpa [Metric.mem_ball, dist_zero_right] using hu_ball
        have hnorm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
        have hpos_M : 0 < max M 0 + 1 := by positivity
        have hinv_gt : max M 0 + 1 < ‖u⁻¹‖ := by
          rw [norm_inv, lt_inv_comm₀ hpos_M hnorm_pos]
          simpa [ρ] using hnorm_u
        have hz_not_hull : F.z₀ + u⁻¹ ∉ TauCeti.filledHull F.K := fun hmem ↦ by
          have hd := Metric.mem_closedBall.mp (hM hmem)
          rw [dist_eq_norm, add_sub_cancel_left] at hd
          linarith [le_max_left M 0]
        have hz_not_Ke : F.z₀ + u⁻¹ ∈ F.K_elemᶜ := fun h ↦
          hz_not_hull (subset_filledHull (F.K_elem_eq_K ▸ h))
        have hface_out : ConnectedComponents.mk (⟨F.z₀ + u⁻¹, hz_not_Ke⟩ : ↥F.K_elemᶜ) = F.F_out :=
          (mem_faceSet_iff.mp (by
            rw [F.F_out_eq, faceSet_outerFace F.K_elem (isCompact_elemUnion S curve hpw),
              F.K_elem_eq_K]
            exact hz_not_hull)).2
        dsimp only [W_B]
        rw [hW_B_eq (F.z₀ + u⁻¹) hz_not_Ke, hface_out, F.χ_outerFace, Int.cast_zero]
    · let z := F.z₀ + w⁻¹
      have hz_not_KB : z ∉ unionObjects (fun e ↦ (arc_B e).toSet) E_B := by
        intro hmem; obtain ⟨e, he, hze⟩ := mem_unionObjects_iff.mp hmem
        have hze' : z ∈ (elemArc S curve hpw e).toSet := by
          dsimp only [arc_B] at hze; split_ifs at hze <;> simpa using hze
        exact Set.disjoint_left.mp (hB_disj_pocket e (Finset.mem_filter.mp he).1
          (Finset.mem_filter.mp he).2) ⟨z, hze', by simp [z]⟩ hwP
      obtain ⟨r, hr_pos, hr_sub⟩ :=
        Metric.isOpen_iff.mp hK_B_comp.isClosed.isOpen_compl z hz_not_KB
      have hcont_inv : ContinuousAt (fun u : ℂ ↦ F.z₀ + u⁻¹) w :=
        continuousAt_const.add (continuousAt_inv₀ hw0)
      have hnhds : Subtype.val ⁻¹'
          (((fun u : ℂ ↦ F.z₀ + u⁻¹) ⁻¹' Metric.ball z r) ∩ {(0 : ℂ)}ᶜ) ∈
          𝓝 (⟨w, hwP⟩ : ↥D.rightPocket) :=
        continuous_subtype_val.continuousAt
          (Filter.inter_mem (hcont_inv (Metric.ball_mem_nhds z hr_pos))
            (isOpen_compl_singleton.mem_nhds hw0))
      filter_upwards [hnhds] with ⟨u, huP⟩ ⟨hu_ball, hu0⟩
      have hu0' : u ≠ 0 := hu0
      change F_pb u = F_pb w
      simp only [F_pb, hw0, hu0', ↓reduceIte]
      have hconn_uz : F.z₀ + u⁻¹ ∈
          connectedComponentIn (unionObjects (fun e ↦ (arc_B e).toSet) E_B)ᶜ z :=
        (convex_ball z r).isPreconnected.subset_connectedComponentIn
          (Metric.mem_ball_self hr_pos) hr_sub hu_ball
      exact (windingSum_constant_on_component_of_div_zero E_B.card E_B rfl arc_B hdiv_B
        hz_not_KB hconn_uz).symm
  -- Evaluate `F_pb` at `w_out := circleMap 0 (D.R - h_out) ((D.φ₁ + D.φ₂) / 2)` where `F_pb = 0`.
  have hmid_mem : (D.φ₁ + D.φ₂) / 2 ∈ Set.Ioo D.φ₁ D.φ₂ :=
    ⟨by linarith [D.hφ₁₂], by linarith [D.hφ₁₂]⟩
  have hev_hout : ∀ᶠ h : ℝ in 𝓝[>] 0, h ∈ Set.Ioo (0 : ℝ) (D.R / 2) ∧
      circleMap 0 (D.R - h) ((D.φ₁ + D.φ₂) / 2) ∈ D.rightPocket :=
    Filter.inter_mem (Ioo_mem_nhdsGT (half_pos D.hR))
      (D.inward_circle_eventually_mem_rightPocket hmid_mem)
  obtain ⟨h_out, ⟨hh_pos, hh_lt⟩, hw_out_P⟩ := hev_hout.exists
  let w_out : ℂ := circleMap 0 (D.R - h_out) ((D.φ₁ + D.φ₂) / 2)
  have hw_out_ne : w_out ≠ 0 := by
    simp only [w_out, circleMap, zero_add]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (by linarith)) (Complex.exp_ne_zero _)
  have hz_out_in_U : F.z₀ + w_out⁻¹ ∈ (TauCeti.filledHull F.K)ᶜ := by
    refine F.hr₀_sub ?_
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_inv]
    have hnorm : ‖w_out‖ = D.R - h_out := by
      simp only [w_out, circleMap, zero_add, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by linarith : 0 ≤ D.R - h_out),
        Complex.norm_exp_ofReal_mul_I, mul_one]
    rw [hnorm, inv_lt_comm₀ (by linarith) F.hr₀_pos]
    have hR_eq : D.R = 2 * F.r₀⁻¹ := by simp [hDR, R_eq, ε_eq]; ring
    rw [hR_eq] at hh_lt ⊢
    linarith
  have hz_out_not_Ke : F.z₀ + w_out⁻¹ ∈ F.K_elemᶜ := fun h ↦
    hz_out_in_U (subset_filledHull (F.K_elem_eq_K ▸ h))
  have hF_out_zero : F_pb w_out = 0 := by
    simp only [F_pb, hw_out_ne, ↓reduceIte]
    have hface : ConnectedComponents.mk (⟨F.z₀ + w_out⁻¹, hz_out_not_Ke⟩ : ↥F.K_elemᶜ) = F.F_out :=
      (mem_faceSet_iff.mp (by
        rw [F.F_out_eq, faceSet_outerFace F.K_elem (isCompact_elemUnion S curve hpw), F.K_elem_eq_K]
        exact hz_out_in_U)).2
    dsimp only [W_B]
    rw [hW_B_eq _ hz_out_not_Ke, hface, F.χ_outerFace, Int.cast_zero]
  -- Pick a regular point `t_m` on elementary side `m` of `α` and evaluate `F_pb` near `t_m`!
  let α := (F.fOf (F.eOrd a)).1
  have hma := F.hfOf_mem (F.eOrd a); have hmb := F.hfOf_mem (F.eOrd b)
  have hm2' : m < (F.fOf (F.eOrd b)).2 := hm2
  have hm_lt : m + 1 < (elemPts S curve hpw α.1).length := by
    have hi_eq : α.1 = (F.fOf (F.eOrd b)).1.1 := congrArg Prod.fst hαeq
    have hmb2 := hmb.2.1
    rw [← hi_eq] at hmb2; omega
  let em := dirElemIdx S curve hpw α m
  have hem : em ∈ elemG S curve hpw := by
    have hma1 : α.1 ∈ S := hma.1
    rw [mem_elemG_iff]; cases hb : α.2 <;> simp [em, dirElemIdx_eq, hb, hma1] <;> omega
  have hvm := elem_valid hpw hem
  obtain ⟨u_m, v_orig_m, hu_m, hv_orig_m, hd_orig_m⟩ :=
    (curve α.1).exists_regular_pt_on_Ioo hvm.1 hvm.2.1 hvm.2.2
  let t_m : ℝ := if α.2 then u_m else 1 - u_m
  let v_m : ℂ := if α.2 then v_orig_m else -v_orig_m
  have htm_oo : t_m ∈ Set.Ioo (0 : ℝ) 1 := by
    dsimp only [t_m]; split_ifs
    · exact ⟨hvm.1.trans_lt hu_m.1, hu_m.2.trans_le hvm.2.2⟩
    · exact ⟨by linarith [hu_m.2, hvm.2.2], by linarith [hu_m.1, hvm.1]⟩
  have htm_between : t_m ∈ Set.Ioo D.t₁ D.t₂ := by
    rw [hDt1, hDt2]
    have hsa := F.hside_half (F.eOrd a); have hsb := F.hside_half (F.eOrd b)
    have hi_eq : (F.fOf (F.eOrd a)).1.1 = (F.fOf (F.eOrd b)).1.1 := congrArg Prod.fst hαeq
    have hb_eq : (F.fOf (F.eOrd a)).1.2 = (F.fOf (F.eOrd b)).1.2 := congrArg Prod.snd hαeq
    have hma2 : (F.fOf (F.eOrd a)).2 + 1 < (elemPts S curve hpw α.1).length := hma.2.1
    have hmb2 : (F.fOf (F.eOrd b)).2 + 1 < (elemPts S curve hpw α.1).length := by
      have := hmb.2.1; rwa [← hi_eq] at this
    cases hb : α.2
    · have hba : (F.fOf (F.eOrd a)).1.2 = false := hb
      have hbb : (F.fOf (F.eOrd b)).1.2 = false := hb_eq.symm.trans hb
      simp only [hba, Bool.false_eq_true, ↓reduceIte] at hsa
      simp only [hbb, Bool.false_eq_true, ↓reduceIte] at hsb
      have hea : dirElemIdx S curve hpw (F.fOf (F.eOrd a)).1 (F.fOf (F.eOrd a)).2 ∈
          elemG S curve hpw :=
        (mem_elemG_iff hpw).mpr ⟨by simp [dirElemIdx_eq, hba, hma.1],
          by simp [dirElemIdx_eq, hba]; omega⟩
      have h1 : elemA S curve hpw
            (dirElemIdx S curve hpw (F.fOf (F.eOrd a)).1 (F.fOf (F.eOrd a)).2) <
          1 - F.tF (F.eOrd a) := by linarith [hsa.1, (elem_valid hpw hea).2.1]
      have h2 : 1 - F.tF (F.eOrd b) <
          elemB S curve hpw (dirElemIdx S curve hpw (F.fOf (F.eOrd b)).1 (F.fOf (F.eOrd b)).2) :=
        hsb.2
      have hle1 : elemB S curve hpw em ≤
          elemA S curve hpw (dirElemIdx S curve hpw (F.fOf (F.eOrd a)).1 (F.fOf (F.eOrd a)).2) := by
        have hk1 : (elemPts S curve hpw α.1).length - 2 - m + 1 <
            (elemPts S curve hpw α.1).length := by omega
        have hk2 : (elemPts S curve hpw (F.fOf (F.eOrd a)).1.1).length - 2 -
            (F.fOf (F.eOrd a)).2 + 1 < (elemPts S curve hpw (F.fOf (F.eOrd a)).1.1).length := by
          have := hma.2.1; omega
        simp only [em, dirElemIdx_eq, hb, hba, Bool.false_eq_true, ↓reduceIte,
          elemB_pair_of_lt hpw hk1, elemA_pair_of_lt hpw hk2]
        rcases eq_or_lt_of_le (show (elemPts S curve hpw α.1).length - 2 - m + 1 ≤
            (elemPts S curve hpw α.1).length - 2 - (F.fOf (F.eOrd a)).2 by omega) with heq | hlt'
        · exact le_of_eq (by congr 1)
        · exact (elemPts_strict hpw α.1 hk1 (by omega) hlt').le
      have hle2 : elemB S curve hpw
            (dirElemIdx S curve hpw (F.fOf (F.eOrd b)).1 (F.fOf (F.eOrd b)).2) ≤
          elemA S curve hpw em := by
        have hk1 : (elemPts S curve hpw α.1).length - 2 - (F.fOf (F.eOrd b)).2 + 1 <
            (elemPts S curve hpw α.1).length := by omega
        have hk2 : (elemPts S curve hpw α.1).length - 2 - m + 1 <
            (elemPts S curve hpw α.1).length := by omega
        have hk1' : (elemPts S curve hpw (F.fOf (F.eOrd b)).1.1).length - 2 -
            (F.fOf (F.eOrd b)).2 + 1 < (elemPts S curve hpw (F.fOf (F.eOrd b)).1.1).length := by
          rw [← hi_eq]; exact hk1
        simp only [em, dirElemIdx_eq, hb, hbb, Bool.false_eq_true, ↓reduceIte,
          elemB_pair_of_lt hpw hk1', elemA_pair_of_lt hpw hk2]
        simp only [← hi_eq]
        rcases eq_or_lt_of_le (show (elemPts S curve hpw α.1).length - 2 -
            (F.fOf (F.eOrd b)).2 + 1 ≤
            (elemPts S curve hpw α.1).length - 2 - m by omega) with heq | hlt'
        · exact le_of_eq (by congr 1)
        · exact (elemPts_strict hpw α.1 hk1 (by omega) hlt').le
      simp only [t_m, hb, Bool.false_eq_true, ↓reduceIte]
      exact ⟨by linarith [hu_m.2], by linarith [hu_m.1]⟩
    · have hba : (F.fOf (F.eOrd a)).1.2 = true := hb
      have hbb : (F.fOf (F.eOrd b)).1.2 = true := hb_eq.symm.trans hb
      simp only [hba, ↓reduceIte] at hsa; simp only [hbb, ↓reduceIte] at hsb
      have hea : dirElemIdx S curve hpw (F.fOf (F.eOrd a)).1 (F.fOf (F.eOrd a)).2 ∈
          elemG S curve hpw :=
        (mem_elemG_iff hpw).mpr ⟨by simp [dirElemIdx_eq, hba, hma.1],
          by simp [dirElemIdx_eq, hba]; omega⟩
      have h1 : F.tF (F.eOrd a) <
          elemB S curve hpw (dirElemIdx S curve hpw (F.fOf (F.eOrd a)).1 (F.fOf (F.eOrd a)).2) := by
        linarith [hsa.2, (elem_valid hpw hea).2.1]
      have h2 : elemA S curve hpw
            (dirElemIdx S curve hpw (F.fOf (F.eOrd b)).1 (F.fOf (F.eOrd b)).2) <
          F.tF (F.eOrd b) := hsb.1
      have hle1 : elemB S curve hpw
            (dirElemIdx S curve hpw (F.fOf (F.eOrd a)).1 (F.fOf (F.eOrd a)).2) ≤
          elemA S curve hpw em := by
        simp only [em, dirElemIdx_eq, hb, hba, ↓reduceIte,
          elemB_pair_of_lt hpw hma.2.1, elemA_pair_of_lt hpw hm_lt]
        rcases eq_or_lt_of_le (show (F.fOf (F.eOrd a)).2 + 1 ≤ m by omega) with heq | hlt'
        · exact le_of_eq (by congr 1)
        · exact (elemPts_strict hpw α.1 hma2 (by omega) hlt').le
      have hle2 : elemB S curve hpw em ≤
          elemA S curve hpw (dirElemIdx S curve hpw (F.fOf (F.eOrd b)).1 (F.fOf (F.eOrd b)).2) := by
        simp only [em, dirElemIdx_eq, hb, hbb, ↓reduceIte,
          elemB_pair_of_lt hpw hm_lt, elemA_pair_of_lt hpw hmb.2.1]
        simp only [← hi_eq]
        rcases eq_or_lt_of_le (show m + 1 ≤ (F.fOf (F.eOrd b)).2 by omega) with heq | hlt'
        · exact le_of_eq (by congr 1)
        · exact (elemPts_strict hpw α.1 hm_lt (by omega) hlt').le
      simp only [t_m, hb, ↓reduceIte]
      exact ⟨by linarith [hu_m.1], by linarith [hu_m.2]⟩
  have hd_dir_m : HasDerivAt (dirCurve curve α).gamma v_m t_m := by
    cases hb : α.2
    · simp only [t_m, v_m, hb, Bool.false_eq_true, ↓reduceIte]
      have hlin : HasDerivAt (fun x : ℝ ↦ (1 : ℝ) - x) (-1 : ℝ) (1 - u_m) := by
        have h := (hasDerivAt_const (1 - u_m) (1 : ℝ)).sub (hasDerivAt_id (1 - u_m))
        norm_num at h; exact h
      have hcomp := (show HasDerivAt (curve α.1).gamma v_orig_m (1 - (1 - u_m)) by
        simpa using hd_orig_m).scomp (1 - u_m) hlin
      have heq : ((curve α.1).gamma ∘ fun x : ℝ ↦ (1 : ℝ) - x) = (dirCurve curve α).gamma := by
        ext x; simp [dirCurve_eq, hb]
      simpa [heq, neg_one_smul] using hcomp
    · simpa [t_m, v_m, dirCurve_eq, hb] using hd_orig_m
  have hv_m_ne : v_m ≠ 0 := by cases hb : α.2 <;> simp [v_m, hb, hv_orig_m]
  have hev_face_m : ∀ᶠ r : ℝ in 𝓝[>] 0,
      (dirCurve curve α).gamma t_m - r • (Complex.I * v_m) ∈ faceSet (F.dirRightF α m) := by
    let am := elemA S curve hpw em; let bm := elemB S curve hpw em
    let s_e : ℝ := (u_m - am) / (bm - am)
    have hs_e : s_e ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨div_pos (by linarith [hu_m.1]) (by linarith [hvm.2.1]),
        (div_lt_one (by linarith [hvm.2.1])).mpr (by linarith [hu_m.2])⟩
    have hem1 : em.1 = α.1 := dirElemIdx_fst S curve hpw α m
    have hd_e : HasDerivAt (elemArc S curve hpw em).gamma ((bm - am) • v_orig_m) s_e := by
      have heq_e : (elemArc S curve hpw em).gamma =
          fun s' ↦ (curve α.1).gamma (AffineMap.lineMap am bm s') := by
        ext s'; rw [elemArc_gamma hpw hem, hem1]
      have hlin : HasDerivAt (AffineMap.lineMap am bm) (bm - am) s_e := by
        have h1 : (AffineMap.lineMap am bm : ℝ → ℝ) = fun x ↦ am + (bm - am) * x := by
          ext x; simp only [AffineMap.lineMap_apply_ring']; ring
        rw [h1]; simpa using ((hasDerivAt_id s_e).const_mul (bm - am)).const_add am
      have hval : AffineMap.lineMap am bm s_e = u_m := by
        simp only [s_e, AffineMap.lineMap_apply_ring']
        rw [div_mul_cancel₀ _ (by linarith [hvm.2.1])]; ring
      rw [heq_e]; exact (hval ▸ hd_orig_m).scomp s_e hlin
    have hreg_e := F.hreg em hem s_e hs_e ((bm - am) • v_orig_m)
      (smul_ne_zero (by linarith [hvm.2.1]) hv_orig_m) hd_e
    have htend : Tendsto (fun r : ℝ ↦ r / (bm - am)) (𝓝[>] 0) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      have hc : ContinuousAt (fun r : ℝ ↦ r / (bm - am)) 0 := by fun_prop
      refine ⟨by simpa using hc.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with r hr; exact div_pos hr (by linarith [hvm.2.1])
    filter_upwards [htend.eventually hreg_e] with r ⟨hL, hR⟩
    have hval_e : (elemArc S curve hpw em).gamma s_e = (curve α.1).gamma u_m := by
      rw [elemArc_gamma hpw hem, hem1]; congr 1
      simp only [s_e, AffineMap.lineMap_apply_ring']
      rw [div_mul_cancel₀ _ (by linarith [hvm.2.1])]; ring
    have hsmul : (r / (bm - am)) • (Complex.I * ((bm - am) • v_orig_m)) =
        r • (Complex.I * v_orig_m) := by
      rw [mul_smul_comm, smul_smul, div_mul_cancel₀ _ (by linarith [hvm.2.1])]
    rw [hval_e, hsmul] at hL hR
    cases hb : α.2
    · rw [F.dirRightF_eq]; simp only [hb, Bool.false_eq_true, ↓reduceIte, dirCurve_eq, t_m, v_m,
        PlanarCurve.reverse_gamma, sub_sub_cancel, mul_neg, smul_neg, sub_neg_eq_add]
      exact hL
    · rw [F.dirRightF_eq]; simp only [hb, ↓reduceIte, dirCurve_eq, t_m, v_m]
      exact hR
  let pm := (dirCurve curve α).gamma t_m
  have hpm_ne_z₀ : pm - F.z₀ ≠ 0 := sub_ne_zero.mpr fun h ↦
    F.hz₀_not_dir hma.1 ((dirCurve curve α).toSet_eq ▸ ⟨t_m, ⟨htm_oo.1.le, htm_oo.2.le⟩, h⟩)
  let v_inv_m : ℂ := -((pm - F.z₀) ^ 2)⁻¹ * v_m
  have hv_inv_m_ne : v_inv_m ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero 2 hpm_ne_z₀))) hv_m_ne
  have hd_Dα_m : HasDerivAt D.α.gamma v_inv_m t_m := by
    rw [hDα]
    exact (dirCurve curve α).hasDerivAt_invert (F.hz₀_not_dir hma.1)
      ⟨htm_oo.1.le, htm_oo.2.le⟩ hd_dir_m
  let ray_inv (r : ℝ) : ℂ := (pm - r • (Complex.I * v_m) - F.z₀)⁻¹
  have hd_ray_m : HasDerivWithinAt ray_inv (-(Complex.I * v_inv_m)) (Set.Ici 0) 0 := by
    have hlin : HasDerivAt (fun r : ℝ ↦ pm - r • (Complex.I * v_m) - F.z₀)
        (-(Complex.I * v_m)) 0 := by
      have h1 : HasDerivAt (fun r : ℝ ↦ r • (Complex.I * v_m)) (Complex.I * v_m) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const (Complex.I * v_m)
      simpa using ((hasDerivAt_const (0 : ℝ) pm).sub h1).sub_const F.z₀
    have hcomp :=
      ((hasDerivAt_inv (by simpa using hpm_ne_z₀)).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt
        0 hlin
    have hcomp' : HasDerivAt ray_inv (-(Complex.I * v_inv_m)) 0 := by
      refine hcomp.congr_deriv ?_
      change (-(Complex.I * v_m)) * -((pm - (0 : ℝ) • (Complex.I * v_m) - F.z₀) ^ 2)⁻¹ =
        -(Complex.I * v_inv_m)
      simp only [zero_smul, sub_zero, v_inv_m]
      ring
    exact hcomp'.hasDerivWithinAt
  have hw_im_m : (conj v_inv_m * (-(Complex.I * v_inv_m))).im < 0 := by
    rw [mul_neg, Complex.neg_im, ← mul_assoc,
      show conj v_inv_m * Complex.I * v_inv_m = Complex.I * (conj v_inv_m * v_inv_m) by ring,
      Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add,
      Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    linarith [sq_pos_of_pos (norm_pos_iff.mpr hv_inv_m_ne)]
  have hev_pocket_m : ∀ᶠ r : ℝ in 𝓝[>] 0, ray_inv r ∈ D.rightPocket :=
    D.transverse_mem_rightPocket htm_between hd_Dα_m
      (by simp [ray_inv, hDα, PlanarCurve.invert_gamma, pm, α]) hd_ray_m hw_im_m
  have hev_ne_z₀ : ∀ᶠ r : ℝ in 𝓝[>] 0, pm - r • (Complex.I * v_m) - F.z₀ ≠ 0 := by
    have hc : ContinuousAt (fun r : ℝ ↦ pm - r • (Complex.I * v_m) - F.z₀) 0 := by fun_prop
    exact (hc.tendsto.mono_left nhdsWithin_le_nhds).eventually
      (isOpen_ne.mem_nhds (by simpa using hpm_ne_z₀))
  obtain ⟨r_in, hr_face, hr_P, hr_ne⟩ := (hev_face_m.and (hev_pocket_m.and hev_ne_z₀)).exists
  let z_in : ℂ := pm - r_in • (Complex.I * v_m)
  let w_in : ℂ := ray_inv r_in
  have hw_in_ne : w_in ≠ 0 := inv_ne_zero hr_ne
  have hz_in_eq : F.z₀ + w_in⁻¹ = z_in := by simp [w_in, ray_inv, z_in]
  have : PreconnectedSpace ↥D.rightPocket :=
    isPreconnected_iff_preconnectedSpace.mp D.isConnected_rightPocket.isPreconnected
  have hF_eq : F_pb w_in = F_pb w_out :=
    hF_loc.apply_eq_of_isPreconnected (s := Set.univ) isPreconnected_univ
      (Set.mem_univ ⟨w_in, hr_P⟩) (Set.mem_univ ⟨w_out, hw_out_P⟩)
  rw [hF_out_zero] at hF_eq
  simp only [F_pb, hw_in_ne, ↓reduceIte, hz_in_eq] at hF_eq
  have hz_in_not_Ke : z_in ∈ F.K_elemᶜ := (mem_faceSet_iff.mp hr_face).1
  dsimp only [W_B] at hF_eq
  rw [hW_B_eq z_in hz_in_not_Ke, (mem_faceSet_iff.mp hr_face).2] at hF_eq
  have hχ_zero : F.χ (F.dirRightF α m) = 0 := Int.cast_eq_zero.mp hF_eq
  exact F.χ_eq_zero_iff.mp hχ_zero

/-- Every letter appearing in `F.W4` lies in the `4|S|`-element alphabet `(S × Bool) × Bool`. -/
theorem mem_W4_mem_A4 {x : (ι × Bool) × Bool} (hx : x ∈ F.W4) :
    x ∈ (S ×ˢ (Finset.univ : Finset Bool)) ×ˢ (Finset.univ : Finset Bool) := by
  obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hx
  rw [F.W4_getElem r hr, F.letter4_eq]
  exact Finset.mem_product.mpr
    ⟨Finset.mem_product.mpr ⟨(F.hfOf_mem _).1, Finset.mem_univ _⟩, Finset.mem_univ _⟩

/-- **Davenport–Schinzel bound on `dedupAdj F.W4`**: for `1 ≤ s`,
`F.W4` avoids alternating subsequences of length `s + 4`, so
`(dedupAdj F.W4).length ≤ dsMax (s + 2) (4 * S.card)`. -/
theorem dedup_W4_length_le_dsMax [DecidableEq ι] (hs : 1 ≤ s) :
    (dedupAdj F.W4).length ≤ dsMax (s + 2) (4 * S.card) := by
  classical
  have hW4_len : F.W4.length = F.N := F.W4_length
  have hW4_get : ∀ r : Fin F.W4.length, F.W4[r.1]'r.2 = F.letter4 ⟨r.1, hW4_len ▸ r.2⟩ := fun r ↦
    F.W4_getElem r.1 r.2
  have hW4_avoids : AvoidsAlt (s + 4) F.W4 := by
    rw [avoidsAlt_iff]
    intro X Y hXY hsub
    obtain ⟨idx', hidx_inc, hidx_val⟩ := exists_alt_indices hsub
    let idx (k : Fin (s + 4)) : Fin F.N := ⟨(idx' k).1, hW4_len ▸ (idx' k).2⟩
    have hinc : ∀ a b : Fin (s + 4), a.1 < b.1 → (idx a).1 < (idx b).1 := fun a b hab ↦
      hidx_inc a b hab
    have hval : ∀ k : Fin (s + 4), F.letter4 (idx k) = if k.1 % 2 = 0 then X else Y := fun k ↦ by
      have hv := hidx_val k; rwa [hW4_get (idx' k)] at hv
    by_cases hα_eq : X.1 = Y.1
    · -- Case 1: same oriented curve, different half — impossible at length 3!
      have h0 := hval ⟨0, by omega⟩; have h1 := hval ⟨1, by omega⟩; have h2 := hval ⟨2, by omega⟩
      simp only [↓reduceIte, Nat.one_mod, Nat.reduceEqDiff,
        show 2 % 2 = 0 by norm_num] at h0 h1 h2
      have hφ01 : F.φF (F.eOrd (idx ⟨0, by omega⟩)) < F.φF (F.eOrd (idx ⟨1, by omega⟩)) :=
        F.hφ_ord_inc _ _ (hinc ⟨0, by omega⟩ ⟨1, by omega⟩ (by norm_num))
      have hφ12 : F.φF (F.eOrd (idx ⟨1, by omega⟩)) < F.φF (F.eOrd (idx ⟨2, by omega⟩)) :=
        F.hφ_ord_inc _ _ (hinc ⟨1, by omega⟩ ⟨2, by omega⟩ (by norm_num))
      have hα0 : (F.fOf (F.eOrd (idx ⟨0, by omega⟩))).1 = X.1 := by
        simpa [letter4_fst] using congrArg Prod.fst h0
      have hα1 : (F.fOf (F.eOrd (idx ⟨1, by omega⟩))).1 = X.1 :=
        (show (F.fOf (F.eOrd (idx ⟨1, by omega⟩))).1 = Y.1 by
          simpa [letter4_fst] using congrArg Prod.fst h1).trans hα_eq.symm
      have hα2 : (F.fOf (F.eOrd (idx ⟨2, by omega⟩))).1 = X.1 := by
        simpa [letter4_fst] using congrArg Prod.fst h2
      have hh0 : decide (F.φMin X.1 ≤ F.φF (F.eOrd (idx ⟨0, by omega⟩))) = X.2 := by
        rw [← hα0]; exact congrArg Prod.snd h0
      have hh1 : decide (F.φMin X.1 ≤ F.φF (F.eOrd (idx ⟨1, by omega⟩))) = Y.2 := by
        rw [← hα1]; exact congrArg Prod.snd h1
      have hh2 : decide (F.φMin X.1 ≤ F.φF (F.eOrd (idx ⟨2, by omega⟩))) = X.2 := by
        rw [← hα2]; exact congrArg Prod.snd h2
      have hne_b : X.2 ≠ Y.2 := fun h ↦ hXY (Prod.ext hα_eq h)
      cases hX2 : X.2 <;> cases hY2 : Y.2
      · exact hne_b (hX2.trans hY2.symm)
      · rw [hX2] at hh0 hh2; rw [hY2] at hh1
        have := of_decide_eq_true hh1; have := of_decide_eq_false hh2; linarith
      · rw [hX2] at hh0 hh2; rw [hY2] at hh1
        have := of_decide_eq_true hh0; have := of_decide_eq_false hh1; linarith
      · exact hne_b (hX2.trans hY2.symm)
    · by_cases hi_eq : X.1.1 = Y.1.1
      · -- Case 2: same underlying curve, opposite orientations — ruled out at length 3!
        have h0 := hval ⟨0, by omega⟩; have h1 := hval ⟨1, by omega⟩; have h2 := hval ⟨2, by omega⟩
        simp only [↓reduceIte, Nat.one_mod, Nat.reduceEqDiff,
          show 2 % 2 = 0 by norm_num] at h0 h1 h2
        let a := idx ⟨0, by omega⟩; let c := idx ⟨1, by omega⟩; let b := idx ⟨2, by omega⟩
        have hlet_ab : F.letter4 a = F.letter4 b := h0.trans h2.symm
        have hab_lt : a.1 < b.1 := hinc ⟨0, by omega⟩ ⟨2, by omega⟩ (by norm_num)
        have hac_lt : a.1 < c.1 := hinc ⟨0, by omega⟩ ⟨1, by omega⟩ (by norm_num)
        have hcb_lt : c.1 < b.1 := hinc ⟨1, by omega⟩ ⟨2, by omega⟩ (by norm_num)
        have hαeq_ab : (F.fOf (F.eOrd a)).1 = (F.fOf (F.eOrd b)).1 := by
          simpa [letter4_fst] using congrArg Prod.fst hlet_ab
        have ht_ab : F.tF (F.eOrd a) < F.tF (F.eOrd b) := F.t_strictMono_same hab_lt hlet_ab
        have hφ_ac : F.φF (F.eOrd a) < F.φF (F.eOrd c) := F.hφ_ord_inc a c hac_lt
        have hφ_cb : F.φF (F.eOrd c) < F.φF (F.eOrd b) := F.hφ_ord_inc c b hcb_lt
        have hφ_span : F.φF (F.eOrd b) < F.φF (F.eOrd a) + 2 * Real.pi := by
          linarith [(F.hφ_mem (F.eOrd a)).1, (F.hφ_mem (F.eOrd b)).2]
        obtain ⟨D, hDR, hDα, hDt1, hDt2, hDφ1, hDφ2, hDπ1, hDπ2⟩ :=
          F.mk_crosscut hαeq_ab ht_ab (hφ_ac.trans hφ_cb) hφ_span rfl
        have hne_ca : F.eOrd c ≠ F.eOrd a :=
          fun h ↦ hac_lt.ne' (congrArg Fin.val (F.eOrd.injective h))
        have hne_cb : F.eOrd c ≠ F.eOrd b :=
          fun h ↦ hcb_lt.ne (congrArg Fin.val (F.eOrd.injective h))
        have hdir_opp : (F.fOf (F.eOrd c)).1.1 = (F.fOf (F.eOrd a)).1.1 ∧
            (F.fOf (F.eOrd c)).1.2 = !(F.fOf (F.eOrd a)).1.2 := by
          have ha_X : (F.fOf (F.eOrd a)).1 = X.1 := congrArg Prod.fst h0
          have hc_Y : (F.fOf (F.eOrd c)).1 = Y.1 := congrArg Prod.fst h1
          have hdir_ne : X.1.2 ≠ Y.1.2 := fun h ↦ hα_eq (Prod.ext hi_eq h)
          rw [ha_X, hc_Y]
          exact ⟨hi_eq.symm, by cases h1' : X.1.2 <;> cases h2' : Y.1.2 <;> simp_all⟩
        let t' : ℝ := 1 - F.tF (F.eOrd c)
        have ht'_oo : t' ∈ Set.Ioo (0 : ℝ) 1 :=
          ⟨by linarith [(F.htF_oo (F.eOrd c)).2], by linarith [(F.htF_oo (F.eOrd c)).1]⟩
        have hpc_eq : F.pF (F.eOrd c) = (dirCurve curve (F.fOf (F.eOrd a)).1).gamma t' := by
          simp only [pF_eq, t', dirCurve_eq, hdir_opp.1, hdir_opp.2]
          cases hb : (F.fOf (F.eOrd a)).1.2 <;> simp
        have ht'_ne1 : t' ≠ D.t₁ := fun h ↦ hne_ca (F.hpF_inj (by rw [hpc_eq, h, hDt1]; rfl))
        have ht'_ne2 : t' ≠ D.t₂ := fun h ↦
          hne_cb (F.hpF_inj (by rw [hpc_eq, h, hDt2, hαeq_ab]; rfl))
        by_cases hmid : D.t₁ < t' ∧ t' < D.t₂
        · obtain ⟨hv_c, hd_c, f'_c, -, -, hf'0_c, hπ_d0_c⟩ := F.invπ_smooth (F.eOrd c)
          let v_inv_c := -((F.pF (F.eOrd c) - F.z₀) ^ 2)⁻¹ * F.vF (F.eOrd c)
          have hd_Dα_c : HasDerivAt D.α.gamma (-v_inv_c) t' := by
            have hlin : HasDerivAt (fun x : ℝ ↦ (1 : ℝ) - x) (-1 : ℝ) t' := by
              have h := (hasDerivAt_const t' (1 : ℝ)).sub (hasDerivAt_id t')
              norm_num at h; exact h
            have hcomp := (show HasDerivAt ((dirCurve curve (F.fOf (F.eOrd c)).1).invert F.z₀
                (F.hz₀_not_dir (F.hfOf_mem (F.eOrd c)).1)).gamma v_inv_c (1 - t') by
                simpa [t', v_inv_c] using hd_c).scomp t' hlin
            have heq : (((dirCurve curve (F.fOf (F.eOrd c)).1).invert F.z₀
                (F.hz₀_not_dir (F.hfOf_mem (F.eOrd c)).1)).gamma ∘
                fun x : ℝ ↦ (1 : ℝ) - x) = D.α.gamma := by
              ext x; simp only [Function.comp_apply, PlanarCurve.invert_gamma, hDα, dirCurve_eq,
                hdir_opp.1, hdir_opp.2]
              cases hb : (F.fOf (F.eOrd a)).1.2 <;> simp
            simpa [heq, neg_one_smul] using hcomp
          have hw_im_pos : 0 < (conj (-v_inv_c) * f'_c 0).im := by
            rw [hf'0_c, map_neg, neg_mul, mul_neg, neg_neg, mul_smul_comm, Complex.real_smul,
              Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, ← mul_assoc,
              show conj v_inv_c * Complex.I * v_inv_c =
                Complex.I * (conj v_inv_c * v_inv_c) by ring,
              Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add,
              Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
            nlinarith [sq_pos_of_pos (norm_pos_iff.mpr hv_c), F.hδ_pos (F.eOrd c)]
          have hout := D.transverse_notMem_rightPocket hmid hd_Dα_c
            (by simp [F.hinvπ_0 (F.eOrd c), hpc_eq, hDα]) hπ_d0_c hw_im_pos
          have hev_s1 : ∀ᶠ s' : ℝ in 𝓝[>] 0, s' ∈ Set.Ioo (0 : ℝ) 1 ∧
              (F.invπ (F.eOrd c)).gamma s' ∉ TauCeti.filledHull D.rightTrace :=
            Filter.inter_mem (Ioo_mem_nhdsGT zero_lt_one) hout
          obtain ⟨s₁, ⟨hs1_pos, hs1_lt⟩, hs1_out⟩ := hev_s1.exists
          let sub_π := (F.invπ (F.eOrd c)).subarc hs1_pos.le hs1_lt le_rfl
          have hsub_disj : Disjoint sub_π.toSet (D.crosscut '' Set.Icc 0 3) := by
            rw [D.image_crosscut, PlanarCurve.subarc_toSet, Set.disjoint_left]
            rintro _ ⟨s', hs', rfl⟩ hmem
            have hs_mem : (F.invπ (F.eOrd c)).gamma s' ∈ (F.invπ (F.eOrd c)).toSet :=
              (F.invπ (F.eOrd c)).toSet_eq ▸ ⟨s', ⟨hs1_pos.le.trans hs'.1, hs'.2⟩, rfl⟩
            rcases hmem with (h1 | h2) | h3
            · exact Set.disjoint_left.mp (F.hinvπ_disj hne_ca) hs_mem (hDπ1 ▸ h1)
            · obtain ⟨t, ht, hteq⟩ := h2
              have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 :=
                ⟨D.ht₁_pos.le.trans ht.1, ht.2.trans D.ht₂_lt.le⟩
              have hzK : (F.πF (F.eOrd c)).gamma s' ∈ F.K := by
                have h1 : (F.πF (F.eOrd c)).gamma s' =
                  (dirCurve curve (F.fOf (F.eOrd a)).1).gamma t := by
                  simpa [F.invπ_gamma, hDα] using hteq.symm
                rw [h1]
                exact mem_unionObjects_iff.mpr ⟨(F.fOf (F.eOrd a)).1.1, (F.hfOf_mem (F.eOrd a)).1,
                  by cases hb : (F.fOf (F.eOrd a)).1.2 <;> [
                    (rw [PlanarCurve.toSet_eq]; exact ⟨1 - t,
                      ⟨by linarith [ht_icc.2], by linarith [ht_icc.1]⟩,
                      by simp [dirCurve_eq, hb]⟩);
                    (rw [PlanarCurve.toSet_eq]; exact ⟨t, ht_icc, by simp [dirCurve_eq, hb]⟩)]⟩
              rcases eq_or_lt_of_le hs'.2 with rfl | hslt
              · rw [F.hπ1 (F.eOrd c)] at hzK
                exact F.hcb_sub (circleMap_mem_closedBall F.z₀ F.hε_pos.le _)
                  (subset_filledHull hzK)
              · exact (F.hπ_oo (F.eOrd c) s' ⟨hs1_pos.trans_le hs'.1,
                hslt⟩).1 (subset_filledHull hzK)
            · exact Set.disjoint_left.mp (F.hinvπ_disj hne_cb) hs_mem (hDπ2 ▸ h3)
          have hin := D.feeler_mem_rightPocket_of_angle_mem
            (by rw [hDφ1, hDφ2]; exact ⟨hφ_ac, hφ_cb⟩)
            (by simp [sub_π, F.hinvπ_1 (F.eOrd c), hDR])
            (fun s' hs' ↦ by
              simp only [sub_π, PlanarCurve.subarc_gamma]
              rw [hDR]; refine F.hinvπ_ball (F.eOrd c) ?_
              simp only [AffineMap.lineMap_apply_ring']
              exact ⟨by nlinarith [hs'.1, hs1_pos, hs1_lt], by nlinarith [hs'.2, hs1_lt]⟩)
            hsub_disj 0 ⟨le_rfl, zero_lt_one⟩
          simp only [sub_π, PlanarCurve.subarc_gamma, AffineMap.lineMap_apply_zero] at hin
          exact hs1_out hin.1
        · obtain ⟨hv1, hd1, f₁', hf1_c, hπ1_d, hf1_0, -⟩ := F.invπ_smooth (F.eOrd a)
          obtain ⟨hv2, hd2, f₂', hf2_c, hπ2_d, hf2_0, -⟩ := F.invπ_smooth (F.eOrd b)
          have hself := D.self_curve_disjoint_rightPocket hv1 (by simpa [hDα, hDt1] using hd1)
            hv2 (by simpa [hDα, hDt2, hαeq_ab] using hd2)
            (mul_pos zero_lt_two (F.hδ_pos (F.eOrd a))) (mul_pos zero_lt_two (F.hδ_pos (F.eOrd b)))
            hf1_c (by simpa [hDπ1] using hπ1_d) hf1_0
            hf2_c (by simpa [hDπ2] using hπ2_d) hf2_0
          have ht'_out : D.α.gamma t' ∉ TauCeti.filledHull D.rightTrace := by
            by_cases hlt1 : t' < D.t₁
            · exact hself.1 t' ⟨ht'_oo.1.le, hlt1⟩
            · have hge1 : D.t₁ < t' := lt_of_le_of_ne (le_of_not_gt hlt1) ht'_ne1.symm
              have hgt2 : D.t₂ < t' := lt_of_le_of_ne
                (by by_contra hlt2; exact hmid ⟨hge1, lt_of_not_ge hlt2⟩) ht'_ne2.symm
              exact hself.2.1 t' ⟨hgt2, ht'_oo.2.le⟩
          have hc_disj : Disjoint (F.invπ (F.eOrd c)).toSet (D.crosscut '' Set.Icc 0 3) := by
            rw [D.image_crosscut, Set.disjoint_left]
            rintro w hw hcc
            rcases hcc with (h1 | h2) | h3
            · exact Set.disjoint_left.mp (F.hinvπ_disj hne_ca) hw (hDπ1 ▸ h1)
            · obtain ⟨t, ht, hteq⟩ := h2
              have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 :=
                ⟨D.ht₁_pos.le.trans ht.1, ht.2.trans D.ht₂_lt.le⟩
              rw [PlanarCurve.toSet_eq] at hw; obtain ⟨s', hs', hseq⟩ := hw
              rcases eq_or_lt_of_le hs'.1 with rfl | hs0
              · have h1 : D.α.gamma t' = D.α.gamma t := calc
                  D.α.gamma t' = ((dirCurve curve (F.fOf (F.eOrd a)).1).gamma t' - F.z₀)⁻¹ := by
                    rw [hDα, PlanarCurve.invert_gamma]
                  _ = (F.invπ (F.eOrd c)).gamma 0 := by
                    rw [← hpc_eq, F.hinvπ_0 (F.eOrd c)]
                  _ = D.α.gamma t := hseq.trans hteq.symm
                have hteq' := D.α.inj ⟨ht'_oo.1.le, ht'_oo.2.le⟩ ht_icc h1
                subst hteq'
                exact hmid ⟨lt_of_le_of_ne ht.1 ht'_ne1.symm, lt_of_le_of_ne ht.2 ht'_ne2⟩
              · have hzK : (F.πF (F.eOrd c)).gamma s' ∈ F.K := by
                  have h1 : (F.πF (F.eOrd c)).gamma s' =
                      (dirCurve curve (F.fOf (F.eOrd a)).1).gamma t := by
                    simpa [F.invπ_gamma, hDα] using hseq.trans hteq.symm
                  rw [h1]
                  exact mem_unionObjects_iff.mpr ⟨(F.fOf (F.eOrd a)).1.1, (F.hfOf_mem (F.eOrd a)).1,
                    by cases hb : (F.fOf (F.eOrd a)).1.2 <;> [
                      (rw [PlanarCurve.toSet_eq]; exact ⟨1 - t,
                        ⟨by linarith [ht_icc.2], by linarith [ht_icc.1]⟩,
                        by simp [dirCurve_eq, hb]⟩);
                      (rw [PlanarCurve.toSet_eq]; exact ⟨t, ht_icc, by simp [dirCurve_eq, hb]⟩)]⟩
                rcases eq_or_lt_of_le hs'.2 with rfl | hslt
                · rw [F.hπ1 (F.eOrd c)] at hzK
                  exact F.hcb_sub (circleMap_mem_closedBall F.z₀ F.hε_pos.le _)
                    (subset_filledHull hzK)
                · exact (F.hπ_oo (F.eOrd c) s' ⟨hs0, hslt⟩).1 (subset_filledHull hzK)
            · exact Set.disjoint_left.mp (F.hinvπ_disj hne_cb) hw (hDπ2 ▸ h3)
          have hin := D.feeler_mem_rightPocket_of_angle_mem
            (by rw [hDφ1, hDφ2]; exact ⟨hφ_ac, hφ_cb⟩)
            (by rw [F.hinvπ_1 (F.eOrd c), hDR])
            (fun t ht ↦ hDR ▸ F.hinvπ_ball (F.eOrd c) ht) hc_disj 0 ⟨le_rfl, zero_lt_one⟩
          rw [F.hinvπ_0 (F.eOrd c), hpc_eq] at hin
          exact ht'_out (by simpa [hDα] using hin.1)
      · -- Case 3: distinct curves `X.1.1 ≠ Y.1.1` — extract `s + 1` distinct intersections!
        have hbox_inter : ∀ (a c b d : Fin F.N),
            a.1 < c.1 → c.1 < b.1 → b.1 < d.1 →
            F.letter4 a = F.letter4 b → F.letter4 c = F.letter4 d →
            (F.fOf (F.eOrd a)).1.1 ≠ (F.fOf (F.eOrd c)).1.1 →
            ∃ t ∈ Set.Ioo (F.tF (F.eOrd a)) (F.tF (F.eOrd b)),
              ∃ u ∈ Set.Ioo (F.tF (F.eOrd c)) (F.tF (F.eOrd d)),
                (dirCurve curve (F.fOf (F.eOrd a)).1).gamma t =
                  (dirCurve curve (F.fOf (F.eOrd c)).1).gamma u := by
          intro a c b d hac hcb hbd hlab hlcd hi_ne
          have hαeq_ab : (F.fOf (F.eOrd a)).1 = (F.fOf (F.eOrd b)).1 := by
            simpa [letter4_fst] using congrArg Prod.fst hlab
          have hαeq_cd : (F.fOf (F.eOrd c)).1 = (F.fOf (F.eOrd d)).1 := by
            simpa [letter4_fst] using congrArg Prod.fst hlcd
          have ht_ab : F.tF (F.eOrd a) < F.tF (F.eOrd b) := F.t_strictMono_same (hac.trans hcb) hlab
          have hu_cd : F.tF (F.eOrd c) < F.tF (F.eOrd d) := F.t_strictMono_same (hcb.trans hbd) hlcd
          have hφ_ac : F.φF (F.eOrd a) < F.φF (F.eOrd c) := F.hφ_ord_inc a c hac
          have hφ_cb : F.φF (F.eOrd c) < F.φF (F.eOrd b) := F.hφ_ord_inc c b hcb
          have hφ_bd : F.φF (F.eOrd b) < F.φF (F.eOrd d) := F.hφ_ord_inc b d hbd
          have hφ_span : F.φF (F.eOrd b) < F.φF (F.eOrd a) + 2 * Real.pi := by
            linarith [(F.hφ_mem (F.eOrd a)).1, (F.hφ_mem (F.eOrd b)).2]
          obtain ⟨D, hDR, hDα, hDt1, hDt2, hDφ1, hDφ2, hDπ1, hDπ2⟩ :=
            F.mk_crosscut hαeq_ab ht_ab (hφ_ac.trans hφ_cb) hφ_span rfl
          have hc_disj := F.feeler_disj_crosscut hαeq_ab hi_ne.symm hDα hDπ1 hDπ2
          have hd_disj := F.feeler_disj_crosscut hαeq_ab
            (by rw [← congrArg Prod.fst hαeq_cd]; exact hi_ne.symm) hDα hDπ1 hDπ2
          have hc_in := D.feeler_mem_rightPocket_of_angle_mem
            (by rw [hDφ1, hDφ2]; exact ⟨hφ_ac, hφ_cb⟩)
            (by rw [F.hinvπ_1 (F.eOrd c), hDR])
            (fun t ht ↦ hDR ▸ F.hinvπ_ball (F.eOrd c) ht) hc_disj 0 ⟨le_rfl, zero_lt_one⟩
          have hd_out := D.feeler_notMem_filledHull_of_angle_mem
            (by rw [hDφ1, hDφ2]
                exact ⟨hφ_bd, by linarith [(F.hφ_mem (F.eOrd a)).1, (F.hφ_mem (F.eOrd d)).2]⟩)
            (by rw [F.hinvπ_1 (F.eOrd d), hDR])
            (fun t ht ↦ hDR ▸ F.hinvπ_ball (F.eOrd d) ht) hd_disj 0 ⟨le_rfl, zero_lt_one⟩
          let β_inv := (dirCurve curve (F.fOf (F.eOrd c)).1).invert F.z₀
            (F.hz₀_not_dir (F.hfOf_mem (F.eOrd c)).1)
          have hβ_cont : ContinuousOn β_inv.gamma (Set.Icc (F.tF (F.eOrd c)) (F.tF (F.eOrd d)))
            := by
            have h := β_inv.ac.continuousOn; rw [Set.uIcc_of_le (zero_le_one' ℝ)] at h
            exact h.mono (Set.Icc_subset_Icc (F.htF_oo (F.eOrd c)).1.le (F.htF_oo (F.eOrd d)).2.le)
          have hcross : ¬ (β_inv.gamma '' Set.Icc (F.tF (F.eOrd c)) (F.tF (F.eOrd d)) ⊆
              D.rightTraceᶜ) := by
            intro hsub_c
            have hconn := (isPreconnected_Icc.image β_inv.gamma hβ_cont).subset_connectedComponentIn
              ⟨F.tF (F.eOrd c), ⟨le_rfl, hu_cd.le⟩, rfl⟩ hsub_c
              ⟨F.tF (F.eOrd d), ⟨hu_cd.le, le_rfl⟩, rfl⟩
            have hc_hull : β_inv.gamma (F.tF (F.eOrd c)) ∈ TauCeti.filledHull D.rightTrace := by
              simpa [β_inv, F.hinvπ_0 (F.eOrd c), pF_eq] using hc_in.1
            have hd_hull := (mem_filledHull_iff_of_mem_connectedComponentIn hconn).mpr hc_hull
            exact hd_out (by simpa [β_inv, F.hinvπ_0 (F.eOrd d), pF_eq, hαeq_cd] using hd_hull)
          rw [Set.not_subset] at hcross; obtain ⟨w, ⟨u, hu, rfl⟩, hnot_c⟩ := hcross
          have hw_rt : β_inv.gamma u ∈ D.rightTrace := not_not.mp hnot_c
          have hu_icc : u ∈ Set.Icc (0 : ℝ) 1 :=
            ⟨(F.htF_oo (F.eOrd c)).1.le.trans hu.1, hu.2.trans (F.htF_oo (F.eOrd d)).2.le⟩
          have hz_on_c : (dirCurve curve (F.fOf (F.eOrd c)).1).gamma u ∈
              (curve (F.fOf (F.eOrd c)).1.1).toSet := by
            cases hb : (F.fOf (F.eOrd c)).1.2
            · exact (curve _).toSet_eq ▸
                ⟨1 - u, ⟨by linarith [hu_icc.2], by linarith [hu_icc.1]⟩,
                  by simp [dirCurve_eq, hb]⟩
            · exact (curve _).toSet_eq ▸ ⟨u, hu_icc, by simp [dirCurve_eq, hb]⟩
          have hz_K : (dirCurve curve (F.fOf (F.eOrd c)).1).gamma u ∈ F.K :=
            mem_unionObjects_iff.mpr ⟨(F.fOf (F.eOrd c)).1.1, (F.hfOf_mem (F.eOrd c)).1, hz_on_c⟩
          have hw_rt_orig : β_inv.gamma u ∈ D.rightTrace := hw_rt
          rw [D.rightTrace_eq, D.image_crosscut] at hw_rt
          have hnot_π : ∀ j : Fin F.N, (F.fOf j).1.1 = (F.fOf (F.eOrd a)).1.1 →
              β_inv.gamma u ∉ (F.invπ j).toSet := fun j hji hmem ↦ by
            rw [F.invπ_toSet] at hmem; obtain ⟨z', hz', hzeq⟩ := hmem
            have h1 : z' = (dirCurve curve (F.fOf (F.eOrd c)).1).gamma u := by
              simpa [β_inv, PlanarCurve.invert_gamma] using hzeq
            rw [PlanarCurve.toSet_eq] at hz'; obtain ⟨s', hs', rfl⟩ := hz'
            rcases eq_or_lt_of_le hs'.1 with rfl | hs0
            · rw [F.hπ0 j] at h1
              have hne_ic : (F.fOf j).1.1 ≠ (F.fOf (F.eOrd c)).1.1 := by rw [hji]; exact hi_ne
              have hmj := F.hfOf_mem j
              have hej : dirElemIdx S curve hpw (F.fOf j).1 (F.fOf j).2 ∈ elemG S curve hpw := by
                rw [mem_elemG_iff]; cases hb : (F.fOf j).1.2 <;> simp [dirElemIdx_eq, hb,
                  hmj.1] <;> omega
              have hz_V : F.pF j ∈ curveArrVerts S curve hpw :=
                (mem_curveArrVerts_iff hpw).mpr (Or.inr
                ⟨(F.fOf j).1.1, hmj.1, (F.fOf (F.eOrd c)).1.1, (F.hfOf_mem (F.eOrd c)).1,
                  hne_ic, by
                    have := (elemArc S curve hpw _).openInterior_subset_toSet (F.hpt_in_open j)
                    rw [elemArc_toSet hpw hej] at this; obtain ⟨r, hr, hreq⟩ := this
                    have hej1 : (dirElemIdx S curve hpw (F.fOf j).1 (F.fOf j).2).1 =
                      (F.fOf j).1.1 := dirElemIdx_fst S curve hpw _ _
                    rw [hej1] at hreq
                    exact (curve _).toSet_eq ▸ ⟨r, ⟨(elem_valid hpw hej).1.trans hr.1,
                      hr.2.trans (elem_valid hpw hej).2.2⟩, hreq⟩,
                  show (dirCurve curve (F.fOf j).1).gamma (F.tF j) ∈ _ by rw [h1]; exact hz_on_c⟩)
              obtain ⟨r, hr, hreq⟩ := (elemArc_openInterior hpw hej ▸ F.hpt_in_open j)
              have hr_mem : r ∈ elemPts S curve hpw
                  (dirElemIdx S curve hpw (F.fOf j).1 (F.fOf j).2).1 :=
                (mem_elemPts_iff hpw _).mpr ⟨⟨(elem_valid hpw hej).1.trans hr.1.le,
                  hr.2.le.trans (elem_valid hpw hej).2.2⟩, by rwa [hreq]⟩
              obtain ⟨k', hk', hk'eq⟩ := List.mem_iff_getElem.mp hr_mem
              have hkj := ((mem_elemG_iff hpw).mp hej).2
              rw [elemA_of_lt hpw hkj, elemB_of_lt hpw hkj] at hr
              rcases lt_trichotomy k' (dirElemIdx S curve hpw (F.fOf j).1 (F.fOf j).2).2 with
                hlt | rfl | hgt
              · linarith [elemPts_strict hpw _ hk' (by omega) hlt, hr.1]
              · linarith [hr.1]
              · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hgt) with rfl | hgt'
                · linarith [hr.2]
                · linarith [elemPts_strict hpw _ hkj hk' hgt', hr.2]
            · rcases eq_or_lt_of_le hs'.2 with rfl | hs1
              · rw [F.hπ1 j] at h1
                exact F.hcb_sub (circleMap_mem_closedBall F.z₀ F.hε_pos.le _)
                  (subset_filledHull (h1 ▸ hz_K))
              · exact (F.hπ_oo j s' ⟨hs0, hs1⟩).1 (subset_filledHull (h1 ▸ hz_K))
          rcases hw_rt with ((hπ1' | ⟨t, ht, hteq⟩) | hπ2') | ⟨θ, -, hcirc'⟩
          · exact (hnot_π (F.eOrd a) rfl (hDπ1 ▸ hπ1')).elim
          · have hteq_orig : (dirCurve curve (F.fOf (F.eOrd a)).1).gamma t =
                (dirCurve curve (F.fOf (F.eOrd c)).1).gamma u := by
              simpa [hDα, β_inv] using hteq
            have ht_ne1 : t ≠ D.t₁ := fun h ↦ hnot_π (F.eOrd a) rfl (by
              rw [← hteq, h, ← D.hπ₁_0, hDπ1]; exact PlanarCurve.start_mem_toSet _)
            have ht_ne2 : t ≠ D.t₂ := fun h ↦ hnot_π (F.eOrd b) (congrArg Prod.fst hαeq_ab.symm) (by
              rw [← hteq, h, ← D.hπ₂_0, hDπ2]; exact PlanarCurve.start_mem_toSet _)
            have hu_ne1 : u ≠ F.tF (F.eOrd c) := fun h ↦ hc_in.2 (by
              rw [F.hinvπ_0 (F.eOrd c)]
              simpa [β_inv, PlanarCurve.invert_gamma, pF_eq, h] using hw_rt_orig)
            have hu_ne2 : u ≠ F.tF (F.eOrd d) := fun h ↦ hd_out (subset_filledHull (by
              rw [F.hinvπ_0 (F.eOrd d)]
              simpa [β_inv, PlanarCurve.invert_gamma, pF_eq, hαeq_cd, h] using hw_rt_orig))
            rw [hDt1] at ht ht_ne1
            rw [hDt2] at ht ht_ne2
            exact ⟨t, ⟨lt_of_le_of_ne ht.1 ht_ne1.symm, lt_of_le_of_ne ht.2 ht_ne2⟩,
              u, ⟨lt_of_le_of_ne hu.1 hu_ne1.symm, lt_of_le_of_ne hu.2 hu_ne2⟩, hteq_orig⟩
          · exact (hnot_π (F.eOrd b) (congrArg Prod.fst hαeq_ab.symm) (hDπ2 ▸ hπ2')).elim
          · exact (circleMap_notMem_ball 0 D.R θ (hcirc'.symm ▸ (by
              rw [hDR, show β_inv.gamma u = ((dirCurve curve (F.fOf (F.eOrd c)).1).gamma u - F.z₀)⁻¹
                from PlanarCurve.invert_gamma _ _ _ u, show F.R = 1 / F.ε from rfl,
                invert_mem_ball_iff (z₀ := F.z₀)
                  (z := (dirCurve curve (F.fOf (F.eOrd c)).1).gamma u) F.hε_pos
                  (fun h ↦ F.hz₀_not_K (h ▸ hz_K))]
              exact fun h ↦ F.hcb_sub h (subset_filledHull hz_K)))).elim
        have hex_pt : ∀ r : Fin (s + 1),
            ∃ (t u : ℝ),
              let kx : ℕ := 2 * ((r.1 + 1) / 2)
              let ky : ℕ := 2 * (r.1 / 2) + 1
              t ∈ Set.Ioo (F.tF (F.eOrd (idx ⟨kx, by omega⟩)))
                (F.tF (F.eOrd (idx ⟨kx + 2, by omega⟩))) ∧
              u ∈ Set.Ioo (F.tF (F.eOrd (idx ⟨ky, by omega⟩)))
                (F.tF (F.eOrd (idx ⟨ky + 2, by omega⟩))) ∧
              (dirCurve curve X.1).gamma t = (dirCurve curve Y.1).gamma u := by
          intro r
          by_cases hev : r.1 % 2 = 0
          · have hkx : 2 * ((r.1 + 1) / 2) = r.1 := by omega
            have hky : 2 * (r.1 / 2) + 1 = r.1 + 1 := by omega
            have hv0 := hval ⟨r.1, by omega⟩; have hv1 := hval ⟨r.1 + 1, by omega⟩
            have hv2 := hval ⟨r.1 + 2, by omega⟩; have hv3 := hval ⟨r.1 + 3, by omega⟩
            have hm0 : r.1 % 2 = 0 := hev
            have hm1 : (r.1 + 1) % 2 ≠ 0 := by omega
            have hm2 : (r.1 + 2) % 2 = 0 := by omega
            have hm3 : (r.1 + 3) % 2 ≠ 0 := by omega
            simp only [hm0, hm1, hm2, hm3, ↓reduceIte] at hv0 hv1 hv2 hv3
            have hα0 : (F.fOf (F.eOrd (idx ⟨r.1, by omega⟩))).1 = X.1 := by
              simpa [letter4_fst] using congrArg Prod.fst hv0
            have hα1 : (F.fOf (F.eOrd (idx ⟨r.1 + 1, by omega⟩))).1 = Y.1 := by
              simpa [letter4_fst] using congrArg Prod.fst hv1
            obtain ⟨t, ht, u, hu, heq⟩ := hbox_inter
              (idx ⟨r.1, by omega⟩) (idx ⟨r.1 + 1, by omega⟩)
              (idx ⟨r.1 + 2, by omega⟩) (idx ⟨r.1 + 3, by omega⟩)
              (hinc _ _ (show r.1 < r.1 + 1 by omega))
              (hinc _ _ (show r.1 + 1 < r.1 + 2 by omega))
              (hinc _ _ (show r.1 + 2 < r.1 + 3 by omega))
              (hv0.trans hv2.symm) (hv1.trans hv3.symm)
              (by rw [hα0, hα1]; exact hi_eq)
            exact ⟨t, u, by simpa [hkx] using ht, by simpa [hky] using hu,
              by simpa [hα0, hα1] using heq⟩
          · have hkx : 2 * ((r.1 + 1) / 2) = r.1 + 1 := by omega
            have hky : 2 * (r.1 / 2) + 1 = r.1 := by omega
            have hv0 := hval ⟨r.1, by omega⟩; have hv1 := hval ⟨r.1 + 1, by omega⟩
            have hv2 := hval ⟨r.1 + 2, by omega⟩; have hv3 := hval ⟨r.1 + 3, by omega⟩
            have hm0 : r.1 % 2 ≠ 0 := hev
            have hm1 : (r.1 + 1) % 2 = 0 := by omega
            have hm2 : (r.1 + 2) % 2 ≠ 0 := by omega
            have hm3 : (r.1 + 3) % 2 = 0 := by omega
            simp only [hm0, hm1, hm2, hm3, ↓reduceIte] at hv0 hv1 hv2 hv3
            have hα0 : (F.fOf (F.eOrd (idx ⟨r.1, by omega⟩))).1 = Y.1 := by
              simpa [letter4_fst] using congrArg Prod.fst hv0
            have hα1 : (F.fOf (F.eOrd (idx ⟨r.1 + 1, by omega⟩))).1 = X.1 := by
              simpa [letter4_fst] using congrArg Prod.fst hv1
            obtain ⟨u, hu, t, ht, heq⟩ := hbox_inter
              (idx ⟨r.1, by omega⟩) (idx ⟨r.1 + 1, by omega⟩)
              (idx ⟨r.1 + 2, by omega⟩) (idx ⟨r.1 + 3, by omega⟩)
              (hinc _ _ (show r.1 < r.1 + 1 by omega))
              (hinc _ _ (show r.1 + 1 < r.1 + 2 by omega))
              (hinc _ _ (show r.1 + 2 < r.1 + 3 by omega))
              (hv0.trans hv2.symm) (hv1.trans hv3.symm)
              (by rw [hα0, hα1]; exact Ne.symm hi_eq)
            exact ⟨t, u, by simpa [hkx] using ht, by simpa [hky] using hu,
              by simpa [hα0, hα1] using heq.symm⟩
        let tP (r : Fin (s + 1)) : ℝ := Classical.choose (hex_pt r)
        let uP (r : Fin (s + 1)) : ℝ := Classical.choose (Classical.choose_spec (hex_pt r))
        have hP (r : Fin (s + 1)) := Classical.choose_spec (Classical.choose_spec (hex_pt r))
        let pt (r : Fin (s + 1)) : ℂ := (dirCurve curve X.1).gamma (tP r)
        have hpt_inj : Function.Injective pt := by
          have hlt_false : ∀ r₁ r₂ : Fin (s + 1), pt r₁ = pt r₂ → r₁.1 < r₂.1 → False := by
            intro r₁ r₂ heq hlt
            have ht1 := (hP r₁).1; have ht2 := (hP r₂).1
            have hu1 := (hP r₁).2.1; have hu2 := (hP r₂).2.1
            have ht_icc : ∀ r, tP r ∈ Set.Icc (0 : ℝ) 1 := fun r ↦
              ⟨(F.htF_oo _).1.le.trans (hP r).1.1.le, (hP r).1.2.le.trans (F.htF_oo _).2.le⟩
            have hu_icc : ∀ r, uP r ∈ Set.Icc (0 : ℝ) 1 := fun r ↦
              ⟨(F.htF_oo _).1.le.trans (hP r).2.1.1.le, (hP r).2.1.2.le.trans (F.htF_oo _).2.le⟩
            have ht_eq : tP r₁ = tP r₂ := (dirCurve curve X.1).inj (ht_icc r₁) (ht_icc r₂) heq
            have hu_eq : uP r₁ = uP r₂ := (dirCurve curve Y.1).inj (hu_icc r₁) (hu_icc r₂)
              ((hP r₁).2.2.symm.trans (heq.trans (hP r₂).2.2))
            have hsep_idx : 2 * ((r₁.1 + 1) / 2) + 2 ≤ 2 * ((r₂.1 + 1) / 2) ∨
                2 * (r₁.1 / 2) + 3 ≤ 2 * (r₂.1 / 2) + 1 := by omega
            rcases hsep_idx with hx_le | hy_le
            · have hle_t : F.tF (F.eOrd (idx ⟨2 * ((r₁.1 + 1) / 2) + 2, by omega⟩)) ≤
                  F.tF (F.eOrd (idx ⟨2 * ((r₂.1 + 1) / 2), by omega⟩)) := by
                rcases eq_or_lt_of_le hx_le with heq' | hlt'
                · have : (⟨2 * ((r₁.1 + 1) / 2) + 2, by omega⟩ : Fin (s + 4)) =
                      ⟨2 * ((r₂.1 + 1) / 2), by omega⟩ := Fin.ext heq'
                  rw [this]
                · exact (F.t_strictMono_same (hinc _ _ hlt') (by rw [hval, hval]; simp)).le
              linarith [ht1.2, ht2.1]
            · have hle_u : F.tF (F.eOrd (idx ⟨2 * (r₁.1 / 2) + 3, by omega⟩)) ≤
                  F.tF (F.eOrd (idx ⟨2 * (r₂.1 / 2) + 1, by omega⟩)) := by
                rcases eq_or_lt_of_le hy_le with heq' | hlt'
                · have : (⟨2 * (r₁.1 / 2) + 3, by omega⟩ : Fin (s + 4)) =
                      ⟨2 * (r₂.1 / 2) + 1, by omega⟩ := Fin.ext heq'
                  rw [this]
                · exact (F.t_strictMono_same (hinc _ _ hlt') (by rw [hval, hval]; simp)).le
              linarith [hu1.2, hu2.1]
          intro r₁ r₂ heq; by_contra hne
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
          · exact hlt_false r₁ r₂ heq hlt
          · exact hlt_false r₂ r₁ heq.symm hgt
        have hX_mem : X.1.1 ∈ S := by
          have hv0 := hval ⟨0, by omega⟩; simp only [↓reduceIte] at hv0
          have hα0 : (F.fOf (F.eOrd (idx ⟨0, by omega⟩))).1 = X.1 := by
            simpa [letter4_fst] using congrArg Prod.fst hv0
          have := (F.hfOf_mem (F.eOrd (idx ⟨0, by omega⟩))).1
          rwa [hα0] at this
        have hY_mem : Y.1.1 ∈ S := by
          have hv1 := hval ⟨1, by omega⟩; simp only [Nat.one_mod, Nat.reduceEqDiff,
            ↓reduceIte] at hv1
          have hα1 : (F.fOf (F.eOrd (idx ⟨1, by omega⟩))).1 = Y.1 := by
            simpa [letter4_fst] using congrArg Prod.fst hv1
          have := (F.hfOf_mem (F.eOrd (idx ⟨1, by omega⟩))).1
          rwa [hα1] at this
        have hpw_XY := pairwiseInterBound_iff.mp hpw X.1.1 hX_mem Y.1.1 hY_mem hi_eq
        have hpt_sub : Set.range pt ⊆ (curve X.1.1).toSet ∩ (curve Y.1.1).toSet := by
          rintro _ ⟨r, rfl⟩
          have ht_icc : tP r ∈ Set.Icc (0 : ℝ) 1 :=
            ⟨(F.htF_oo _).1.le.trans (hP r).1.1.le, (hP r).1.2.le.trans (F.htF_oo _).2.le⟩
          have hu_icc : uP r ∈ Set.Icc (0 : ℝ) 1 :=
            ⟨(F.htF_oo _).1.le.trans (hP r).2.1.1.le, (hP r).2.1.2.le.trans (F.htF_oo _).2.le⟩
          refine ⟨?_, ?_⟩
          · cases hb : X.1.2
            · exact (curve X.1.1).toSet_eq ▸
                ⟨1 - tP r, ⟨by linarith [ht_icc.2], by linarith [ht_icc.1]⟩,
                  by simp [pt, dirCurve_eq, hb]⟩
            · exact (curve X.1.1).toSet_eq ▸ ⟨tP r, ht_icc, by simp [pt, dirCurve_eq, hb]⟩
          · rw [show pt r = (dirCurve curve Y.1).gamma (uP r) from (hP r).2.2]
            cases hb : Y.1.2
            · exact (curve Y.1.1).toSet_eq ▸
                ⟨1 - uP r, ⟨by linarith [hu_icc.2], by linarith [hu_icc.1]⟩,
                  by simp [dirCurve_eq, hb]⟩
            · exact (curve Y.1.1).toSet_eq ▸ ⟨uP r, hu_icc, by simp [dirCurve_eq, hb]⟩
        have hcard_range : (Set.range pt).ncard = s + 1 := by
          rw [Set.ncard_range_of_injective hpt_inj, Nat.card_eq_fintype_card, Fintype.card_fin]
        have hle := Set.ncard_le_ncard hpt_sub hpw_XY.1
        rw [hcard_range] at hle; omega
  let A_4 : Finset ((ι × Bool) × Bool) :=
    (S ×ˢ (Finset.univ : Finset Bool)) ×ˢ (Finset.univ : Finset Bool)
  have hA4_card : A_4.card = 4 * S.card := by
    simp only [A_4, Finset.card_product, Finset.card_univ, Fintype.card_bool]; ring
  have hdedup_ds : IsDSSequence (s + 2) (dedupAdj F.W4) := isDSSequence_dedupAdj hW4_avoids
  let eA4 : ↥A_4 ≃ Fin (4 * S.card) :=
    (Fintype.equivFin ↥A_4).trans (finCongr (by rw [Fintype.card_coe, hA4_card]))
  let W_fin : List (Fin (4 * S.card)) :=
    (dedupAdj F.W4).attach.map fun ⟨x, hx⟩ ↦
      eA4 ⟨x, F.mem_W4_mem_A4 ((dedupAdj_sublist F.W4).subset hx)⟩
  have hmap_back : W_fin.map (fun y ↦ (eA4.symm y).1) = dedupAdj F.W4 := by
    simp only [W_fin, List.map_map]
    have hcomp : ((fun y ↦ (eA4.symm y).1) ∘ fun ⟨x, hx⟩ ↦
        eA4 ⟨x, F.mem_W4_mem_A4 ((dedupAdj_sublist F.W4).subset hx)⟩) =
        fun x : { x // x ∈ dedupAdj F.W4 } ↦ id x.1 := by
      funext ⟨x, hx⟩; simp
    rw [hcomp]
    simpa using (List.attach_map_val (l := dedupAdj F.W4) (f := id))
  have hinj_back : Function.Injective (fun y : Fin (4 * S.card) ↦ (eA4.symm y).1) :=
    fun a b h ↦ eA4.symm.injective (Subtype.ext h)
  have hW_fin_ds : IsDSSequence (s + 2) W_fin := by
    rw [isDSSequence_iff]
    refine ⟨?_, ?_⟩
    · have hch := hdedup_ds.isChain
      rw [← hmap_back, List.isChain_map] at hch
      exact hch.imp fun a b h heq ↦ h (by subst heq; rfl)
    · exact (avoidsAlt_map_iff hinj_back (by omega)).mp (hmap_back.symm ▸ hdedup_ds.avoidsAlt)
  simpa [W_fin] using length_le_dsMax hW_fin_ds

end OuterFaceFeelerSystem

end Papers.arxiv_2402_17322
