module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Annika Bonerath, Martin Nöllenburg, Soeren
   Terziadis, Markus Wallinger, Jules Wulms, "Boundary Labeling in a Circular Orbit",
   arXiv:2403.19052, https://arxiv.org/abs/2403.19052. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_19052.FreeCandidates
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Section 4.2.1 Structural Lemmas: Cutting Ray & `≤ n²` Candidate Ports

Formalization of Lemma 4.5 (existence of a crossing-free splitting ray from the disk center to
the boundary) and Lemma 4.6 (existence of an optimal crossing-free labeling whose innermost port
belongs to an explicit `≤ n²`-element candidate set) of *Boundary Labeling in a Circular Orbit*
(`arXiv:2403.19052`, Section 4.2.1), together with a 3-feature flat-slope witness clarifying the
existential vs. universal wording of Lemma 4.6.

## Main definitions

* `Papers.arxiv_2403_19052.candidateInnermostPorts`: the explicit `≤ n²`-element candidate set
  of aligned ports for the innermost feature in `C^free O^free S_≡ A_≡`.

## Main results

* `Papers.arxiv_2403_19052.lemma_4_5`: every crossing-free labeling admits a boundary point
  `b ∈ B` whose radial segment `segment ℝ d b` is disjoint from every leader.
* `Papers.arxiv_2403_19052.lemma_4_6`: every `C^free O^free S_≡ A_≡` instance with distinct
  radii admits an optimal crossing-free labeling whose innermost port lies in the `≤ n²`-element
  set `candidateInnermostPorts`.
* `Papers.arxiv_2403_19052.lemma_4_6_continuum_counterexample`: concrete 3-feature witness with
  flat slope showing an optimal labeling need not itself have an aligned port (though an equally
  optimal aligned labeling always exists).
-/

public section

namespace Papers.arxiv_2403_19052

/-! ### Lemma 4.5: Existence of a Crossing-Free Splitting Ray from Center `d` to Boundary `B` -/

/-- Points on a closed radial segment from `center` to `polarPoint center R ψ` either equal
`center` or have polar representation `(r, ψ)` with `0 < r ≤ R`. -/
theorem mem_radial_ray_iff {center : Plane} {R : ℝ} (hR : 0 < R) {ψ : ℝ} {x : Plane} :
    x ∈ segment ℝ center (polarPoint center R ψ) ↔
      x = center ∨ ∃ r ∈ Set.Ioc (0 : ℝ) R, x = polarPoint center r ψ := by
  rw [segment_eq_image]
  constructor
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    by_cases h0 : t = 0
    · left; subst h0; simp only [polarPoint_eq, sub_zero, one_smul, zero_smul, add_zero]
    · right
      have htpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm h0)
      refine ⟨t * R, ⟨mul_pos htpos hR, by nlinarith⟩, ?_⟩
      rw [polarPoint_eq, polarPoint_eq]
      ext i
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
  · rintro (rfl | ⟨r, ⟨hr0, hr1⟩, rfl⟩)
    · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by
        simp only [polarPoint_eq, sub_zero, one_smul, zero_smul, add_zero]⟩
    · refine ⟨r / R, ⟨div_nonneg hr0.le hR.le, (div_le_one hR).mpr hr1⟩, ?_⟩
      rw [polarPoint_eq, polarPoint_eq]
      ext i
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp [hR.ne']
      ring

/-- **Lemma 4.5 (`paper.md:143`)**:
In any crossing-free labeling `L` of an instance `inst`, there exists a point `b ∈ B` such that
the closed radial segment `segment ℝ d b` from the center `d` of `D` to `b` does not intersect any
leader of `L`. -/
theorem lemma_4_5 {n : ℕ} {inst : OrbitalInstance n}
    (L : RawLabeling inst) (hcf : L.IsCrossingFree) :
    ∃ b ∈ inst.disk.boundary,
      ∀ j : Fin n, Disjoint (segment ℝ inst.disk.center b) (L.leader j).trace := by
  rw [RawLabeling.isCrossingFree_iff] at hcf
  by_cases hn : n = 0
  · subst hn
    exact ⟨polarPoint inst.disk.center inst.disk.radius 0,
      inst.disk.polarPoint_mem_boundary 0, fun j => Fin.elim0 j⟩
  · have : NeZero n := ⟨hn⟩
    obtain ⟨i₀, _, hmin_r⟩ := Finset.exists_min_image Finset.univ
      (fun i : Fin n => (inst.features i).radius) Finset.univ_nonempty
    set ψ₀ := L.portAngle i₀
    have hdisj_of_cut : ∀ ψ_cut : ℝ,
        (∀ j : Fin n, wrapAngle ψ_cut ≠ wrapAngle (L.portAngle j)) →
        (∀ j : Fin n, ¬ onArc (L.dirs j) (inst.features j).angle (L.leader j).orbitalAngle ψ_cut) →
        ∀ j : Fin n, Disjoint
          (segment ℝ inst.disk.center (polarPoint inst.disk.center inst.disk.radius ψ_cut))
          (L.leader j).trace := by
      intro ψ_cut hports harcs j
      rw [Set.disjoint_left]
      intro x hx_ray hx_lead
      obtain ⟨r, θ, hr, rfl⟩ := Leader.exists_polar_of_mem_trace hx_lead
      rw [mem_radial_ray_iff inst.disk.radius_pos] at hx_ray
      rcases hx_ray with hcen | ⟨r', ⟨hr'0, _⟩, hpt⟩
      · have hd := congrArg (fun p => dist p inst.disk.center) hcen
        rw [dist_polarPoint_center _ hr.le, dist_self] at hd
        linarith
      · obtain ⟨rfl, hθ⟩ := (polarPoint_eq_iff hr hr'0).mp hpt
        rw [(L.leader j).mem_trace_iff_polar hr] at hx_lead
        rcases hx_lead with ⟨_, hon⟩ | ⟨_, hport⟩
        · rw [RawLabeling.leader_dir] at hon
          exact harcs j (onArc_of_wrapAngle_eq hθ hon)
        · rw [RawLabeling.leader_portAngle] at hport
          exact hports j (hθ.symm.trans hport)
    have hother : ∀ j : Fin n, j ≠ i₀ →
        wrapAngle (L.portAngle j) ≠ wrapAngle ψ₀ ∧
        wrapAngle (inst.features j).angle ≠ wrapAngle ψ₀ ∧
        ¬ onArc (L.dirs j) (inst.features j).angle (L.leader j).orbitalAngle ψ₀ := by
      intro j hj
      have hdisj := hcf i₀ j hj.symm
      have hrle : (inst.features i₀).radius ≤ (inst.features j).radius :=
        hmin_r j (Finset.mem_univ j)
      have hne_p : wrapAngle (L.portAngle j) ≠ wrapAngle ψ₀ := by
        intro heq
        apply Set.disjoint_left.mp hdisj (L.leader i₀).port_mem_trace
        rw [Leader.portPoint_eq, RawLabeling.leader_portAngle,
          (L.leader j).mem_trace_iff_polar inst.disk.radius_pos, RawLabeling.leader_portAngle]
        exact Or.inr ⟨⟨(inst.features j).radius_le, le_rfl⟩, heq.symm⟩
      have hnot_arc : ¬ onArc (L.dirs j) (inst.features j).angle (L.leader j).orbitalAngle ψ₀ := by
        intro hon
        have hmem₁ :
            polarPoint inst.disk.center (inst.features j).radius ψ₀ ∈ (L.leader i₀).trace := by
          rw [(L.leader i₀).mem_trace_iff_polar (inst.features j).radius_pos,
            RawLabeling.leader_portAngle]
          exact Or.inr ⟨⟨hrle, (inst.features j).radius_le⟩, rfl⟩
        apply Set.disjoint_left.mp hdisj hmem₁
        rw [(L.leader j).mem_trace_iff_polar (inst.features j).radius_pos, RawLabeling.leader_dir]
        exact Or.inl ⟨rfl, hon⟩
      have hne_φ : wrapAngle (inst.features j).angle ≠ wrapAngle ψ₀ := by
        intro heq
        exact hnot_arc (onArc_of_wrapAngle_eq heq (onArc_start (L.leader j).orbitalAngle_nonneg))
      exact ⟨hne_p, hne_φ, hnot_arc⟩
    cases hdir₀ : L.dirs i₀
    · -- `i₀` goes CCW: rotate `ψ₀` slightly CCW by `x / 2`.
      let S : Finset ℝ :=
        insert twoPi
          ((Finset.univ.image fun j : Fin n => ccwDist ψ₀ (inst.features j).angle) ∪
           (Finset.univ.image fun j : Fin n => ccwDist ψ₀ (L.portAngle j)))
      let Spos : Finset ℝ := S.filter fun t => 0 < t
      have hSpos_ne : Spos.Nonempty :=
        ⟨twoPi, Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, twoPi_pos⟩⟩
      obtain ⟨x, hx_mem, hx_min⟩ := Finset.exists_min_image Spos id hSpos_ne
      have hx_pos : 0 < x := (Finset.mem_filter.mp hx_mem).2
      have hx_le_twoPi : x ≤ twoPi :=
        hx_min twoPi (Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, twoPi_pos⟩)
      set ψ_cut := ψ₀ + x / 2
      have hccw_cut : ccwDist ψ₀ ψ_cut = x / 2 := by
        rw [ccwDist_eq_wrapAngle]
        have hsub : ψ_cut - ψ₀ = x / 2 := by ring
        rw [hsub, wrapAngle_eq_self (by linarith) (by linarith [twoPi_pos])]
      have hx_le_φ : ∀ j : Fin n, 0 < ccwDist ψ₀ (inst.features j).angle →
          x ≤ ccwDist ψ₀ (inst.features j).angle := by
        intro j hpos
        exact hx_min _ (Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem
          (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))), hpos⟩)
      have hx_le_p : ∀ j : Fin n, 0 < ccwDist ψ₀ (L.portAngle j) →
          x ≤ ccwDist ψ₀ (L.portAngle j) := by
        intro j hpos
        exact hx_min _ (Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem
          (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))), hpos⟩)
      refine ⟨polarPoint inst.disk.center inst.disk.radius ψ_cut,
        inst.disk.polarPoint_mem_boundary ψ_cut, hdisj_of_cut ψ_cut ?_ ?_⟩
      · intro j heq
        have hccw_j : ccwDist ψ₀ (L.portAngle j) = x / 2 := by
          rw [ccwDist_eq_wrapAngle, ← wrapAngle_sub_wrapAngle_left, ← heq,
            wrapAngle_sub_wrapAngle_left, ← ccwDist_eq_wrapAngle]
          exact hccw_cut
        have hle := hx_le_p j (by linarith)
        linarith
      · intro j hon
        by_cases hj : j = i₀
        · subst hj
          rw [onArc_iff, Leader.orbitalAngle_eq, RawLabeling.leader_portAngle,
            RawLabeling.leader_dir, hdir₀, directedAngle_ccw, directedAngle_ccw] at hon
          by_cases hφ0 : wrapAngle (inst.features j).angle = wrapAngle ψ₀
          · have hzero : ccwDist (inst.features j).angle ψ₀ = 0 :=
              (ccwDist_eq_zero_iff _ _).mpr hφ0
            rw [hzero] at hon
            have hcut0 : ccwDist (inst.features j).angle ψ_cut = 0 :=
              le_antisymm hon (ccwDist_nonneg _ _)
            have heq := (ccwDist_eq_zero_iff _ _).mp hcut0
            have : ccwDist ψ₀ ψ_cut = 0 := (ccwDist_eq_zero_iff _ _).mpr (hφ0.symm.trans heq)
            linarith
          · have hφ_pos : 0 < ccwDist ψ₀ (inst.features j).angle := lt_of_le_of_ne
              (ccwDist_nonneg _ _) (Ne.symm fun h => hφ0 ((ccwDist_eq_zero_iff _ _).mp h).symm)
            have hle_x := hx_le_φ j hφ_pos
            have hccw_0 : ccwDist (inst.features j).angle ψ₀ =
                twoPi - ccwDist ψ₀ (inst.features j).angle := by
              have hs := ccwDist_add_cwDist (Ne.symm hφ0)
              rw [cwDist_eq_ccwDist_swap] at hs; linarith
            have hccw_c : ccwDist (inst.features j).angle ψ_cut =
                twoPi - ccwDist ψ₀ (inst.features j).angle + x / 2 := by
              have hwrap : ccwDist (inst.features j).angle ψ_cut =
                  wrapAngle (twoPi - ccwDist ψ₀ (inst.features j).angle + x / 2) := by
                rw [ccwDist_eq_wrapAngle, ccwDist_eq_wrapAngle,
                  show twoPi - wrapAngle ((inst.features j).angle - ψ₀) + x / 2 =
                    (ψ_cut - ψ₀ - wrapAngle ((inst.features j).angle - ψ₀)) + twoPi by
                      simp only [ψ_cut]; ring,
                  wrapAngle_add_twoPi, wrapAngle_sub_wrapAngle_right]
                ring_nf
              rw [hwrap, wrapAngle_eq_self
                (by linarith [ccwDist_lt_twoPi ψ₀ (inst.features j).angle]) (by linarith)]
            linarith
        · obtain ⟨hne_p, hne_φ, hnot_arc⟩ := hother j hj
          have hφ_pos : 0 < ccwDist ψ₀ (inst.features j).angle := lt_of_le_of_ne
            (ccwDist_nonneg _ _) (Ne.symm fun h => hne_φ ((ccwDist_eq_zero_iff _ _).mp h).symm)
          have hp_pos : 0 < ccwDist ψ₀ (L.portAngle j) := lt_of_le_of_ne
            (ccwDist_nonneg _ _) (Ne.symm fun h => hne_p ((ccwDist_eq_zero_iff _ _).mp h).symm)
          have hle_φ := hx_le_φ j hφ_pos
          have hle_p := hx_le_p j hp_pos
          have hnot_arc' : ¬ onArc (L.dirs j) (inst.features j).angle
              (directedAngle (L.dirs j) (inst.features j).angle (L.portAngle j)) ψ₀ := by
            simpa only [Leader.orbitalAngle_eq, RawLabeling.leader_portAngle,
              RawLabeling.leader_dir] using hnot_arc
          have hdir_char := (not_onArc_cut_iff hne_φ hne_p).mp hnot_arc'
          rcases hdir_char with ⟨hdj, hφp⟩ | ⟨hdj, hpφ⟩
          · have hcut_eq : ccwDist (inst.features j).angle ψ_cut =
                twoPi - ccwDist ψ₀ (inst.features j).angle + x / 2 := by
              have hwrap : ccwDist (inst.features j).angle ψ_cut =
                  wrapAngle (twoPi - ccwDist ψ₀ (inst.features j).angle + x / 2) := by
                rw [ccwDist_eq_wrapAngle, ccwDist_eq_wrapAngle,
                  show twoPi - wrapAngle ((inst.features j).angle - ψ₀) + x / 2 =
                    (ψ_cut - ψ₀ - wrapAngle ((inst.features j).angle - ψ₀)) + twoPi by
                      simp only [ψ_cut]; ring,
                  wrapAngle_add_twoPi, wrapAngle_sub_wrapAngle_right]
                ring_nf
              rw [hwrap, wrapAngle_eq_self
                (by linarith [ccwDist_lt_twoPi ψ₀ (inst.features j).angle]) (by linarith)]
            have hj_orb : ccwDist (inst.features j).angle (L.portAngle j) =
                ccwDist ψ₀ (L.portAngle j) - ccwDist ψ₀ (inst.features j).angle := by
              have hwrap : ccwDist (inst.features j).angle (L.portAngle j) =
                  wrapAngle (ccwDist ψ₀ (L.portAngle j) - ccwDist ψ₀ (inst.features j).angle) := by
                rw [ccwDist_eq_wrapAngle, ccwDist_eq_wrapAngle, ccwDist_eq_wrapAngle,
                  wrapAngle_sub_wrapAngle_left, wrapAngle_sub_wrapAngle_right]; ring_nf
              rw [hwrap, wrapAngle_eq_self (by linarith)
                (by linarith [ccwDist_lt_twoPi ψ₀ (L.portAngle j)])]
            rw [onArc_iff, Leader.orbitalAngle_eq, RawLabeling.leader_portAngle,
              RawLabeling.leader_dir, hdj, directedAngle_ccw, directedAngle_ccw] at hon
            linarith [ccwDist_lt_twoPi ψ₀ (L.portAngle j)]
          · have hcut_eq : cwDist (inst.features j).angle ψ_cut =
                ccwDist ψ₀ (inst.features j).angle - x / 2 := by
              have hwrap : cwDist (inst.features j).angle ψ_cut =
                  wrapAngle (ccwDist ψ₀ (inst.features j).angle - x / 2) := by
                rw [cwDist_eq_wrapAngle, ccwDist_eq_wrapAngle, wrapAngle_sub_wrapAngle_left]
                have : (inst.features j).angle - ψ₀ - x / 2 =
                    (inst.features j).angle - ψ_cut := by simp only [ψ_cut]; ring
                rw [this]
              rw [hwrap, wrapAngle_eq_self (by linarith)
                (by linarith [ccwDist_lt_twoPi ψ₀ (inst.features j).angle])]
            have hj_orb : cwDist (inst.features j).angle (L.portAngle j) =
                ccwDist ψ₀ (inst.features j).angle - ccwDist ψ₀ (L.portAngle j) := by
              have hwrap : cwDist (inst.features j).angle (L.portAngle j) =
                  wrapAngle (ccwDist ψ₀ (inst.features j).angle - ccwDist ψ₀ (L.portAngle j)) := by
                rw [cwDist_eq_wrapAngle, ccwDist_eq_wrapAngle, ccwDist_eq_wrapAngle,
                  wrapAngle_sub_wrapAngle_left, wrapAngle_sub_wrapAngle_right]; ring_nf
              rw [hwrap, wrapAngle_eq_self (by linarith)
                (by linarith [ccwDist_lt_twoPi ψ₀ (inst.features j).angle])]
            rw [onArc_iff, Leader.orbitalAngle_eq, RawLabeling.leader_portAngle,
              RawLabeling.leader_dir, hdj, directedAngle_cw, directedAngle_cw] at hon
            linarith
    · -- `i₀` goes CW: rotate `ψ₀` slightly CW by `x / 2`.
      let S : Finset ℝ :=
        insert twoPi
          ((Finset.univ.image fun j : Fin n => cwDist ψ₀ (inst.features j).angle) ∪
           (Finset.univ.image fun j : Fin n => cwDist ψ₀ (L.portAngle j)))
      let Spos : Finset ℝ := S.filter fun t => 0 < t
      have hSpos_ne : Spos.Nonempty :=
        ⟨twoPi, Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, twoPi_pos⟩⟩
      obtain ⟨x, hx_mem, hx_min⟩ := Finset.exists_min_image Spos id hSpos_ne
      have hx_pos : 0 < x := (Finset.mem_filter.mp hx_mem).2
      have hx_le_twoPi : x ≤ twoPi :=
        hx_min twoPi (Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, twoPi_pos⟩)
      set ψ_cut := ψ₀ - x / 2
      have hcw_cut : cwDist ψ₀ ψ_cut = x / 2 := by
        rw [cwDist_eq_wrapAngle]
        have hsub : ψ₀ - ψ_cut = x / 2 := by ring
        rw [hsub, wrapAngle_eq_self (by linarith) (by linarith [twoPi_pos])]
      have hx_le_φ : ∀ j : Fin n, 0 < cwDist ψ₀ (inst.features j).angle →
          x ≤ cwDist ψ₀ (inst.features j).angle := by
        intro j hpos
        exact hx_min _ (Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem
          (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))), hpos⟩)
      have hx_le_p : ∀ j : Fin n, 0 < cwDist ψ₀ (L.portAngle j) →
          x ≤ cwDist ψ₀ (L.portAngle j) := by
        intro j hpos
        exact hx_min _ (Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem
          (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))), hpos⟩)
      refine ⟨polarPoint inst.disk.center inst.disk.radius ψ_cut,
        inst.disk.polarPoint_mem_boundary ψ_cut, hdisj_of_cut ψ_cut ?_ ?_⟩
      · intro j heq
        have hcw_j : cwDist ψ₀ (L.portAngle j) = x / 2 := by
          rw [cwDist_eq_wrapAngle, ← wrapAngle_sub_wrapAngle_right, ← heq,
            wrapAngle_sub_wrapAngle_right, ← cwDist_eq_wrapAngle]
          exact hcw_cut
        have hle := hx_le_p j (by linarith)
        linarith
      · intro j hon
        by_cases hj : j = i₀
        · subst hj
          rw [onArc_iff, Leader.orbitalAngle_eq, RawLabeling.leader_portAngle,
            RawLabeling.leader_dir, hdir₀, directedAngle_cw, directedAngle_cw] at hon
          by_cases hφ0 : wrapAngle (inst.features j).angle = wrapAngle ψ₀
          · have hzero : cwDist (inst.features j).angle ψ₀ = 0 :=
              (cwDist_eq_zero_iff _ _).mpr hφ0
            rw [hzero] at hon
            have hcut0 : cwDist (inst.features j).angle ψ_cut = 0 :=
              le_antisymm hon (cwDist_nonneg _ _)
            have heq := (cwDist_eq_zero_iff _ _).mp hcut0
            have : cwDist ψ₀ ψ_cut = 0 := (cwDist_eq_zero_iff _ _).mpr (hφ0.symm.trans heq)
            linarith
          · have hφ_pos : 0 < cwDist ψ₀ (inst.features j).angle := lt_of_le_of_ne
              (cwDist_nonneg _ _) (Ne.symm fun h => hφ0 ((cwDist_eq_zero_iff _ _).mp h).symm)
            have hle_x := hx_le_φ j hφ_pos
            have hcw_0 : cwDist (inst.features j).angle ψ₀ =
                twoPi - cwDist ψ₀ (inst.features j).angle := by
              have hs := ccwDist_add_cwDist (Ne.symm hφ0)
              rw [← cwDist_eq_ccwDist_swap] at hs; linarith
            have hcw_c : cwDist (inst.features j).angle ψ_cut =
                twoPi - cwDist ψ₀ (inst.features j).angle + x / 2 := by
              have hwrap : cwDist (inst.features j).angle ψ_cut =
                  wrapAngle (twoPi - cwDist ψ₀ (inst.features j).angle + x / 2) := by
                rw [cwDist_eq_wrapAngle, cwDist_eq_wrapAngle,
                  show twoPi - wrapAngle (ψ₀ - (inst.features j).angle) + x / 2 =
                    (x / 2 - wrapAngle (ψ₀ - (inst.features j).angle)) + twoPi by ring,
                  wrapAngle_add_twoPi, wrapAngle_sub_wrapAngle_right]
                simp only [ψ_cut]; ring_nf
              rw [hwrap, wrapAngle_eq_self
                (by linarith [cwDist_lt_twoPi ψ₀ (inst.features j).angle]) (by linarith)]
            linarith
        · obtain ⟨hne_p, hne_φ, hnot_arc⟩ := hother j hj
          have hφ_cw_pos : 0 < cwDist ψ₀ (inst.features j).angle := lt_of_le_of_ne
            (cwDist_nonneg _ _) (Ne.symm fun h => hne_φ ((cwDist_eq_zero_iff _ _).mp h).symm)
          have hp_cw_pos : 0 < cwDist ψ₀ (L.portAngle j) := lt_of_le_of_ne
            (cwDist_nonneg _ _) (Ne.symm fun h => hne_p ((cwDist_eq_zero_iff _ _).mp h).symm)
          have hle_φ_cw := hx_le_φ j hφ_cw_pos
          have hle_p_cw := hx_le_p j hp_cw_pos
          have hφ_ccw : ccwDist ψ₀ (inst.features j).angle =
              twoPi - cwDist ψ₀ (inst.features j).angle := by
            linarith [ccwDist_add_cwDist hne_φ.symm]
          have hp_ccw : ccwDist ψ₀ (L.portAngle j) =
              twoPi - cwDist ψ₀ (L.portAngle j) := by
            linarith [ccwDist_add_cwDist hne_p.symm]
          have hnot_arc' : ¬ onArc (L.dirs j) (inst.features j).angle
              (directedAngle (L.dirs j) (inst.features j).angle (L.portAngle j)) ψ₀ := by
            simpa only [Leader.orbitalAngle_eq, RawLabeling.leader_portAngle,
              RawLabeling.leader_dir] using hnot_arc
          have hdir_char := (not_onArc_cut_iff hne_φ hne_p).mp hnot_arc'
          rcases hdir_char with ⟨hdj, hφp⟩ | ⟨hdj, hpφ⟩
          · have hcut_eq : ccwDist (inst.features j).angle ψ_cut =
                twoPi - ccwDist ψ₀ (inst.features j).angle - x / 2 := by
              have hwrap : ccwDist (inst.features j).angle ψ_cut =
                  wrapAngle (cwDist ψ₀ (inst.features j).angle - x / 2) := by
                rw [ccwDist_eq_wrapAngle, cwDist_eq_wrapAngle, wrapAngle_sub_wrapAngle_left]
                simp only [ψ_cut]; ring_nf
              rw [hwrap, wrapAngle_eq_self (by linarith)
                (by linarith [cwDist_lt_twoPi ψ₀ (inst.features j).angle])]
              linarith
            have hj_orb : ccwDist (inst.features j).angle (L.portAngle j) =
                ccwDist ψ₀ (L.portAngle j) - ccwDist ψ₀ (inst.features j).angle := by
              have hwrap : ccwDist (inst.features j).angle (L.portAngle j) =
                  wrapAngle (ccwDist ψ₀ (L.portAngle j) - ccwDist ψ₀ (inst.features j).angle) := by
                rw [ccwDist_eq_wrapAngle, ccwDist_eq_wrapAngle, ccwDist_eq_wrapAngle,
                  wrapAngle_sub_wrapAngle_left, wrapAngle_sub_wrapAngle_right]; ring_nf
              rw [hwrap, wrapAngle_eq_self (by linarith)
                (by linarith [ccwDist_lt_twoPi ψ₀ (L.portAngle j),
                  ccwDist_nonneg ψ₀ (inst.features j).angle])]
            rw [onArc_iff, Leader.orbitalAngle_eq, RawLabeling.leader_portAngle,
              RawLabeling.leader_dir, hdj, directedAngle_ccw, directedAngle_ccw] at hon
            linarith
          · have hcut_eq : cwDist (inst.features j).angle ψ_cut =
                ccwDist ψ₀ (inst.features j).angle + x / 2 := by
              have hwrap : cwDist (inst.features j).angle ψ_cut =
                  wrapAngle (ccwDist ψ₀ (inst.features j).angle + x / 2) := by
                rw [cwDist_eq_wrapAngle, ccwDist_eq_wrapAngle, wrapAngle_add_wrapAngle_left]
                simp only [ψ_cut]; ring_nf
              rw [hwrap, wrapAngle_eq_self (by linarith [ccwDist_nonneg ψ₀ (inst.features j).angle])
                (by linarith)]
            have hj_orb : cwDist (inst.features j).angle (L.portAngle j) =
                ccwDist ψ₀ (inst.features j).angle - ccwDist ψ₀ (L.portAngle j) := by
              have hwrap : cwDist (inst.features j).angle (L.portAngle j) =
                  wrapAngle (ccwDist ψ₀ (inst.features j).angle - ccwDist ψ₀ (L.portAngle j)) := by
                rw [cwDist_eq_wrapAngle, ccwDist_eq_wrapAngle, ccwDist_eq_wrapAngle,
                  wrapAngle_sub_wrapAngle_left, wrapAngle_sub_wrapAngle_right]; ring_nf
              rw [hwrap, wrapAngle_eq_self (by linarith)
                (by linarith [ccwDist_lt_twoPi ψ₀ (inst.features j).angle,
                  ccwDist_nonneg ψ₀ (L.portAngle j)])]
            rw [onArc_iff, Leader.orbitalAngle_eq, RawLabeling.leader_portAngle,
              RawLabeling.leader_dir, hdj, directedAngle_cw, directedAngle_cw] at hon
            linarith [ccwDist_nonneg ψ₀ (L.portAngle j)]

/-! ### Lemma 4.6: `≤ n²` Candidate Ports for the Innermost Feature in `C^free O^free S_≡ A_≡` -/

/-- The explicit finite set of at most `n²` candidate port angles for the innermost feature `i₀`
in `C^free O^free S_≡ A_≡`: every angle obtained by aligning some feature `p_j` with its port
and shifting by an integer multiple of `2π / n` (Lemma 4.6). -/
noncomputable def candidateInnermostPorts {n : ℕ} (inst : OrbitalInstance n) : Finset ℝ :=
  (Finset.univ ×ˢ Finset.univ).image fun p : Fin n × Fin n =>
    wrapAngle ((inst.features p.1).angle + (p.2.val : ℝ) * (twoPi / (n : ℝ)))

/-- Membership characterization of `candidateInnermostPorts`. -/
theorem mem_candidateInnermostPorts_iff {n : ℕ} (inst : OrbitalInstance n) (ψ : ℝ) :
    ψ ∈ candidateInnermostPorts inst ↔
      ∃ (j m : Fin n),
        wrapAngle ((inst.features j).angle + (m.val : ℝ) * (twoPi / (n : ℝ))) = ψ := by
  simp only [candidateInnermostPorts, Finset.mem_image, Finset.mem_product, Finset.mem_univ,
    true_and, Prod.exists]

/-- Cardinality bound: `candidateInnermostPorts inst` contains at most `n²` candidate angles. -/
theorem card_candidateInnermostPorts_le {n : ℕ} (inst : OrbitalInstance n) :
    (candidateInnermostPorts inst).card ≤ n ^ 2 := by
  calc
    (candidateInnermostPorts inst).card
      ≤ (Finset.univ ×ˢ Finset.univ : Finset (Fin n × Fin n)).card := Finset.card_image_le
    _ = n ^ 2 := by simp [sq]

/-- Continuity of `arcDist c` on `ℝ` (1-Lipschitz on the circle). -/
theorem continuous_arcDist (c : ℝ) : Continuous fun b : ℝ => arcDist c b := by
  rw [Metric.continuous_iff]
  intro b ε hε
  refine ⟨ε, hε, fun x hx => ?_⟩
  rw [Real.dist_eq] at hx ⊢
  have hbx : arcDist b x ≤ |x - b| := by
    by_cases hle : b ≤ x
    · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
      exact arcDist_le_of_add (sub_nonneg.mpr hle) (Or.inl (by ring_nf))
    · push Not at hle
      rw [abs_of_neg (sub_neg.mpr hle), neg_sub]
      exact arcDist_le_of_add (sub_nonneg.mpr hle.le) (Or.inr (by ring_nf))
  have h1 : arcDist c x ≤ arcDist c b + arcDist b x := arcDist_triangle c b x
  have h2 : arcDist c b ≤ arcDist c x + arcDist x b := arcDist_triangle c x b
  rw [arcDist_comm x b] at h2
  rw [abs_lt]
  constructor <;> linarith

/-- Concavity of `arcDist c` on any arc `[a, a + D]` whose open interior avoids `c (mod 2π)`. -/
private lemma arcDist_concave_on_avoiding_arc {c a D t : ℝ}
    (hD0 : 0 ≤ D) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (havoid : ∀ s ∈ Set.Ioo (0 : ℝ) D, wrapAngle (a + s) ≠ wrapAngle c) :
    (1 - t) * arcDist c a + t * arcDist c (a + D) ≤ arcDist c (a + t * D) := by
  set α := ccwDist c a
  have hα0 : 0 ≤ α := ccwDist_nonneg c a
  have hα1 : α < twoPi := ccwDist_lt_twoPi c a
  have hαD : α + D ≤ twoPi := by
    by_contra hgt
    push Not at hgt
    have hs_mem : twoPi - α ∈ Set.Ioo (0 : ℝ) D := ⟨by linarith, by linarith⟩
    apply havoid (twoPi - α) hs_mem
    dsimp only [α]
    rw [ccwDist_eq_wrapAngle,
      show a + (twoPi - wrapAngle (a - c)) = (a - wrapAngle (a - c)) + twoPi by ring,
      wrapAngle_add_twoPi, wrapAngle_sub_wrapAngle_right]
    ring_nf
  have hval : ∀ s ∈ Set.Icc (0 : ℝ) D,
      arcDist c (a + s) = min (α + s) (twoPi - (α + s)) := by
    intro s ⟨hs0, hsD⟩
    by_cases htop : α + s = twoPi
    · have heq : wrapAngle (a + s) = wrapAngle c := by
        have hs' : s = twoPi - α := by linarith
        rw [hs']
        dsimp only [α]
        rw [ccwDist_eq_wrapAngle,
          show a + (twoPi - wrapAngle (a - c)) = (a - wrapAngle (a - c)) + twoPi by ring,
          wrapAngle_add_twoPi, wrapAngle_sub_wrapAngle_right]
        ring_nf
      rw [(arcDist_eq_zero_iff c (a + s)).mpr heq.symm, htop, sub_self,
        min_eq_right twoPi_pos.le]
    · have hlt : α + s < twoPi := lt_of_le_of_ne (by linarith) htop
      have hccw : ccwDist c (a + s) = α + s := by
        have hwrap : ccwDist c (a + s) = wrapAngle (α + s) := by
          dsimp only [α]
          rw [ccwDist_eq_wrapAngle, ccwDist_eq_wrapAngle, wrapAngle_add_wrapAngle_left]
          ring_nf
        rw [hwrap, wrapAngle_eq_self (by linarith) hlt]
      by_cases hbot : α + s = 0
      · have h0 : ccwDist c (a + s) = 0 := by rw [hccw, hbot]
        have heq := (ccwDist_eq_zero_iff c (a + s)).mp h0
        rw [(arcDist_eq_zero_iff c (a + s)).mpr heq, hbot, sub_zero, min_eq_left twoPi_pos.le]
      · have hne : wrapAngle c ≠ wrapAngle (a + s) := by
          intro h
          have := (ccwDist_eq_zero_iff c (a + s)).mpr h
          rw [hccw] at this
          exact hbot this
        have hcw : cwDist c (a + s) = twoPi - (α + s) := by
          linarith [ccwDist_add_cwDist hne]
        rw [arcDist_eq_min, hccw, hcw]
  have hval0 : arcDist c a = min α (twoPi - α) := by
    simpa only [add_zero] using hval 0 ⟨le_rfl, hD0⟩
  rw [hval0, hval D ⟨hD0, le_rfl⟩, hval (t * D) ⟨mul_nonneg ht0 hD0, by nlinarith⟩]
  have h1 : (1 - t) * min α (twoPi - α) + t * min (α + D) (twoPi - (α + D)) ≤ α + t * D := by
    have ha := min_le_left α (twoPi - α)
    have hb := min_le_left (α + D) (twoPi - (α + D))
    nlinarith
  have h2 : (1 - t) * min α (twoPi - α) + t * min (α + D) (twoPi - (α + D)) ≤
      twoPi - (α + t * D) := by
    have ha := min_le_right α (twoPi - α)
    have hb := min_le_right (α + D) (twoPi - (α + D))
    nlinarith
  exact le_min h1 h2

/-- **Concavity minimum-at-node lemma on the circle**:
For any `n ≥ 1`, nonnegative weights `w : Fin n → ℝ`, and target angles `c : Fin n → ℝ`, the
weighted geodesic sum `b ↦ ∑ i, w i * arcDist (c i) b` attains its global minimum on `ℝ` at one of
the nodes `b = c j`. -/
theorem exists_min_arcDist_sum_at_node {n : ℕ} [NeZero n]
    (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) (c : Fin n → ℝ) :
    ∃ j : Fin n, ∀ b : ℝ,
      ∑ i : Fin n, w i * arcDist (c i) (c j) ≤ ∑ i : Fin n, w i * arcDist (c i) b := by
  let f : ℝ → ℝ := fun b => ∑ i : Fin n, w i * arcDist (c i) b
  have hf_cont : Continuous f := by
    have hsum : ∀ s : Finset (Fin n), Continuous fun b : ℝ => ∑ i ∈ s, w i * arcDist (c i) b := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simpa only [Finset.sum_empty] using continuous_const
      | cons a s ha ih =>
        have hstep : Continuous fun b : ℝ => w a * arcDist (c a) b :=
          continuous_const.mul (continuous_arcDist (c a))
        have hadd : Continuous fun b : ℝ =>
            w a * arcDist (c a) b + ∑ i ∈ s, w i * arcDist (c i) b :=
          hstep.add ih
        simpa only [Finset.sum_cons] using hadd
    exact hsum Finset.univ
  have hf_wrap : ∀ b : ℝ, f (wrapAngle b) = f b := by
    intro b
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    rw [arcDist_eq_min, arcDist_eq_min, ccwDist_eq_wrapAngle, ccwDist_eq_wrapAngle,
      cwDist_eq_wrapAngle, cwDist_eq_wrapAngle, wrapAngle_sub_wrapAngle_left,
      wrapAngle_sub_wrapAngle_right]
  obtain ⟨b₀, _, hb₀_min⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr twoPi_pos.le) hf_cont.continuousOn
  have hb₀_global : ∀ b : ℝ, f b₀ ≤ f b := by
    intro b
    rw [← hf_wrap b]
    exact hb₀_min ⟨wrapAngle_nonneg b, (wrapAngle_lt_twoPi b).le⟩
  by_cases hhit : ∃ j : Fin n, wrapAngle b₀ = wrapAngle (c j)
  · rcases hhit with ⟨j, hj⟩
    refine ⟨j, fun b => ?_⟩
    have hEq : f (c j) = f b₀ := by rw [← hf_wrap (c j), ← hj, hf_wrap]
    change f (c j) ≤ f b
    rw [hEq]
    exact hb₀_global b
  · push Not at hhit
    obtain ⟨jL, _, hjL_min⟩ := Finset.exists_min_image Finset.univ
      (fun j : Fin n => cwDist b₀ (c j)) Finset.univ_nonempty
    obtain ⟨jR, _, hjR_min⟩ := Finset.exists_min_image Finset.univ
      (fun j : Fin n => ccwDist b₀ (c j)) Finset.univ_nonempty
    set dL := cwDist b₀ (c jL)
    set dR := ccwDist b₀ (c jR)
    have hdL_pos : 0 < dL := lt_of_le_of_ne (cwDist_nonneg _ _)
      (Ne.symm fun h => hhit jL ((cwDist_eq_zero_iff _ _).mp h))
    have hdR_pos : 0 < dR := lt_of_le_of_ne (ccwDist_nonneg _ _)
      (Ne.symm fun h => hhit jR ((ccwDist_eq_zero_iff _ _).mp h))
    have hD_le : dL + dR ≤ twoPi := by
      have h1 : dL ≤ cwDist b₀ (c jR) := hjL_min jR (Finset.mem_univ jR)
      have hsum := ccwDist_add_cwDist (hhit jR)
      linarith
    have havoid : ∀ i : Fin n, ∀ s ∈ Set.Ioo (0 : ℝ) (dL + dR),
        wrapAngle ((b₀ - dL) + s) ≠ wrapAngle (c i) := by
      intro i s ⟨hs0, hsD⟩ heq
      by_cases hle : s ≤ dL
      · have hcw : cwDist b₀ (c i) = dL - s := by
          rw [cwDist_eq_wrapAngle, ← wrapAngle_sub_wrapAngle_right, ← heq,
            wrapAngle_sub_wrapAngle_right]
          have hsub : b₀ - (b₀ - dL + s) = dL - s := by ring
          rw [hsub, wrapAngle_eq_self (by linarith) (by linarith [cwDist_lt_twoPi b₀ (c jL)])]
        have hmin := hjL_min i (Finset.mem_univ i)
        linarith
      · push Not at hle
        have hccw : ccwDist b₀ (c i) = s - dL := by
          rw [ccwDist_eq_wrapAngle, ← wrapAngle_sub_wrapAngle_left, ← heq,
            wrapAngle_sub_wrapAngle_left]
          have hsub : b₀ - dL + s - b₀ = s - dL := by ring
          rw [hsub, wrapAngle_eq_self (by linarith) (by linarith [ccwDist_lt_twoPi b₀ (c jR)])]
        have hmin := hjR_min i (Finset.mem_univ i)
        linarith
    set t := dL / (dL + dR)
    have ht0 : 0 < t := div_pos hdL_pos (by linarith)
    have ht1 : t < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    have htD : (b₀ - dL) + t * (dL + dR) = b₀ := by
      dsimp only [t]
      rw [div_mul_cancel₀ _ (by linarith)]
      ring
    have hconc0 :
        (1 - t) * f (b₀ - dL) + t * f (b₀ - dL + (dL + dR)) ≤
          f (b₀ - dL + t * (dL + dR)) := by
      simp only [f, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      have hi := arcDist_concave_on_avoiding_arc (c := c i) (a := b₀ - dL) (D := dL + dR)
        (t := t) (by linarith) ht0.le ht1.le (havoid i)
      have hwi := hw i
      have hmul := mul_le_mul_of_nonneg_left hi hwi
      linarith
    have hconc : (1 - t) * f (b₀ - dL) + t * f (b₀ - dL + (dL + dR)) ≤ f b₀ := by
      simpa only [htD] using hconc0
    have hgeL : f b₀ ≤ f (b₀ - dL) := hb₀_global (b₀ - dL)
    have hgeR : f b₀ ≤ f (b₀ - dL + (dL + dR)) := hb₀_global _
    have heqL : f (b₀ - dL) = f b₀ := by nlinarith
    have hwrapL : wrapAngle (b₀ - dL) = wrapAngle (c jL) := by
      dsimp only [dL]
      rw [cwDist_eq_wrapAngle, wrapAngle_sub_wrapAngle_right]
      ring_nf
    refine ⟨jL, fun b => ?_⟩
    have hf_jL : f (c jL) = f b₀ := by
      rw [← hf_wrap (c jL), ← hwrapL, hf_wrap, heqL]
    change f (c jL) ≤ f b
    rw [hf_jL]
    exact hb₀_global b

/-- **Lemma 4.6 (`paper.md:154`)**:
For any instance `inst` of `C^free O^free S_≡ A_≡` (`n ≥ 1`) with pairwise distinct feature radii
and innermost feature `i₀`, there exists an optimal strictly crossing-free labeling `L*` whose
innermost feature port lies in the `≤ n²`-element candidate set `candidateInnermostPorts inst`. -/
theorem lemma_4_6 {n : ℕ} [NeZero n] {inst : OrbitalInstance n}
    (hcand : inst.candMode = .free)
    (hord : inst.orderMode = .free)
    (hsz : inst.sizeMode = .uniform)
    (hanc : (∃ k hk0 hk1, inst.anchorMode = .uniformLocked k hk0 hk1) ∨
      inst.anchorMode = .uniformFree)
    (hdr : DistinctRadii inst)
    (i₀ : Fin n) :
    ∃ Lstar : RawLabeling inst,
      IsOptimalLabeling inst Lstar ∧
      wrapAngle (Lstar.portAngle i₀) ∈ candidateInnermostPorts inst := by
  have hk₀_exists : ∃ k₀ : ℝ, 0 ≤ k₀ ∧ k₀ ≤ 1 ∧
      (match inst.anchorMode with
        | .uniformLocked k _ _ => k₀ = k
        | .uniformFree => True
        | _ => False) := by
    rcases hanc with ⟨k, hk0, hk1, h⟩ | h
    · exact ⟨k, hk0, hk1, by rw [h]⟩
    · exact ⟨0, le_rfl, zero_le_one, by rw [h]; trivial⟩
  rcases hk₀_exists with ⟨k₀, hk₀0, hk₀1, hk₀_match⟩
  let mkLab : Equiv.Perm (Fin n) → ℝ → RawLabeling inst := fun ord b =>
    { baseAngle := b
      order := ord
      ratios := fun _ => k₀
      ratios_nonneg := fun _ => hk₀0
      ratios_le_one := fun _ => hk₀1
      dirs := fun i =>
        shortestDir (inst.features i).angle
          (b + (((ord.symm i).val : ℝ) + k₀) * (twoPi / (n : ℝ))) }
  have hmkLab_port : ∀ ord b i,
      (mkLab ord b).portAngle i = b + (((ord.symm i).val : ℝ) + k₀) * (twoPi / (n : ℝ)) := by
    intro ord b i
    have h := (mkLab ord b).portAngle_uniform hsz (ρ := k₀) (fun _ => rfl) (ord.symm i)
    simpa only [mkLab, Equiv.apply_symm_apply] using h
  have hmkLab_len : ∀ ord b,
      (mkLab ord b).totalLength =
        ∑ i : Fin n, leaderLengthFn (inst.features i)
          (arcDist ((inst.features i).angle -
            (((ord.symm i).val : ℝ) + k₀) * (twoPi / (n : ℝ))) b) := by
    intro ord b
    rw [RawLabeling.totalLength_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Leader.length_eq, Leader.orbitalAngle_eq, RawLabeling.leader_portAngle,
      RawLabeling.leader_dir, hmkLab_port ord b i]
    dsimp only [mkLab]
    rw [directedAngle_shortestDir]
    congr 1
    rw [arcDist_eq_min, arcDist_eq_min, ccwDist_eq_wrapAngle, ccwDist_eq_wrapAngle,
      cwDist_eq_wrapAngle, cwDist_eq_wrapAngle]
    congr 1 <;> congr 1 <;> ring
  have hmkLab_cosa : ∀ ord b, (mkLab ord b).SatisfiesCOSA := by
    intro ord b
    rw [RawLabeling.satisfiesCOSA_iff]
    refine ⟨by rw [hcand]; trivial, by rw [hord]; trivial, ?_⟩
    rcases hanc with ⟨k, _, _, h⟩ | h
    · rw [h] at hk₀_match ⊢; intro _; exact hk₀_match
    · rw [h]; exact ⟨k₀, hk₀0, hk₀1, fun _ => rfl⟩
  let alignedBase : Equiv.Perm (Fin n) → Fin n → ℝ := fun ord j =>
    (inst.features j).angle - (((ord.symm j).val : ℝ) + k₀) * (twoPi / (n : ℝ))
  obtain ⟨⟨ordOpt, jOpt⟩, _, hbest⟩ := Finset.exists_min_image
    (Finset.univ : Finset (Equiv.Perm (Fin n) × Fin n))
    (fun p => (mkLab p.1 (alignedBase p.1 p.2)).totalLength)
    ⟨(Equiv.refl _, i₀), Finset.mem_univ _⟩
  let Lstar := mkLab ordOpt (alignedBase ordOpt jOpt)
  have hmin_raw : IsMinRawLabeling inst Lstar := by
    rw [isMinRawLabeling_iff]
    refine ⟨hmkLab_cosa ordOpt (alignedBase ordOpt jOpt), ?_⟩
    intro L hcosa
    have hcosa' := (RawLabeling.satisfiesCOSA_iff L).mp hcosa
    have hρ_ex : ∃ ρ, ∀ i, L.ratios i = ρ := by
      rcases hanc with ⟨k, _, _, h⟩ | h
      · rw [h] at hcosa'; exact ⟨k, hcosa'.2.2⟩
      · rw [h] at hcosa'; rcases hcosa'.2.2 with ⟨ρ, _, _, hρ⟩; exact ⟨ρ, hρ⟩
    rcases hρ_ex with ⟨ρ, hρ⟩
    let b' := L.baseAngle + (ρ - k₀) * (twoPi / (n : ℝ))
    have hle_b' : (mkLab L.order b').totalLength ≤ L.totalLength := by
      rw [RawLabeling.totalLength_eq, RawLabeling.totalLength_eq]
      refine Finset.sum_le_sum fun i _ => ?_
      have hport_L : L.portAngle i =
          b' + (((L.order.symm i).val : ℝ) + k₀) * (twoPi / (n : ℝ)) := by
        have h := L.portAngle_uniform hsz hρ (L.order.symm i)
        rw [Equiv.apply_symm_apply] at h
        rw [h]; simp only [b']; ring
      rw [Leader.length_eq, Leader.length_eq, leaderLengthFn_eq, leaderLengthFn_eq,
        Leader.orbitalAngle_eq, Leader.orbitalAngle_eq, RawLabeling.leader_portAngle,
        RawLabeling.leader_portAngle, RawLabeling.leader_dir, RawLabeling.leader_dir,
        hmkLab_port L.order b' i]
      dsimp only [mkLab]
      rw [directedAngle_shortestDir, ← hport_L]
      have hle := arcDist_le_directedAngle (L.dirs i) (inst.features i).angle (L.portAngle i)
      nlinarith [(inst.features i).radius_pos]
    obtain ⟨j_opt, hj_opt⟩ := exists_min_arcDist_sum_at_node
      (fun i : Fin n => (inst.features i).radius)
      (fun i => (inst.features i).radius_pos.le)
      (fun i => alignedBase L.order i)
    have hle_node : (mkLab L.order (alignedBase L.order j_opt)).totalLength ≤
        (mkLab L.order b').totalLength := by
      rw [hmkLab_len, hmkLab_len]
      simp only [leaderLengthFn_eq, Finset.sum_add_distrib]
      linarith [hj_opt b']
    have hle_best : Lstar.totalLength ≤ (mkLab L.order (alignedBase L.order j_opt)).totalLength :=
      hbest (L.order, j_opt) (Finset.mem_univ _)
    linarith
  have hcf_star : Lstar.IsCrossingFree := lemma_3_2 hord hsz hanc hdr hmin_raw
  have hmin_raw' := (isMinRawLabeling_iff inst Lstar).mp hmin_raw
  refine ⟨Lstar, (isOptimalLabeling_iff _ _).mpr
    ⟨(isValidLabeling_iff _ _).mpr ⟨hmin_raw'.1, hcf_star⟩,
      fun L' hval' => hmin_raw'.2 L' ((isValidLabeling_iff _ _).mp hval').1⟩, ?_⟩
  unfold candidateInnermostPorts
  rw [Finset.mem_image]
  have hn_pos : 0 < n := Fin.pos i₀
  let m : Fin n := ⟨((ordOpt.symm i₀).val + n - (ordOpt.symm jOpt).val) % n, Nat.mod_lt _ hn_pos⟩
  refine ⟨(jOpt, m), Finset.mem_univ _, ?_⟩
  rw [hmkLab_port ordOpt (alignedBase ordOpt jOpt) i₀]
  dsimp only [alignedBase]
  rw [wrapAngle_eq_iff]
  have hmod :
      ∃ q : ℤ, ((m.val : ℝ) - ((ordOpt.symm i₀).val : ℝ) + ((ordOpt.symm jOpt).val : ℝ)) =
        (q : ℝ) * (n : ℝ) := by
    have hlt1 := (ordOpt.symm i₀).isLt
    have hlt2 := (ordOpt.symm jOpt).isLt
    by_cases hge : (ordOpt.symm jOpt).val ≤ (ordOpt.symm i₀).val
    · refine ⟨0, ?_⟩
      have hm_eq : m.val = (ordOpt.symm i₀).val - (ordOpt.symm jOpt).val := by
        simp only [m]
        have : (ordOpt.symm i₀).val + n - (ordOpt.symm jOpt).val =
            ((ordOpt.symm i₀).val - (ordOpt.symm jOpt).val) + n := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hm_eq, Nat.cast_sub hge]
      simp
    · refine ⟨1, ?_⟩
      have hm_eq : m.val = (ordOpt.symm i₀).val + n - (ordOpt.symm jOpt).val := by
        simp only [m]
        exact Nat.mod_eq_of_lt (by omega)
      rw [hm_eq, Nat.cast_sub (by omega), Nat.cast_add]
      push_cast; ring
  rcases hmod with ⟨q, hq⟩
  refine ⟨q, ?_⟩
  have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast hn_pos.ne'
  calc
    (inst.features jOpt).angle + (m.val : ℝ) * (twoPi / (n : ℝ)) -
        ((inst.features jOpt).angle - (((ordOpt.symm jOpt).val : ℝ) + k₀) * (twoPi / (n : ℝ)) +
          (((ordOpt.symm i₀).val : ℝ) + k₀) * (twoPi / (n : ℝ)))
      = ((m.val : ℝ) - ((ordOpt.symm i₀).val : ℝ) + ((ordOpt.symm jOpt).val : ℝ)) *
          (twoPi / (n : ℝ)) := by ring
    _ = ((q : ℝ) * (n : ℝ)) * (twoPi / (n : ℝ)) := by rw [hq]
    _ = (q : ℝ) * twoPi := by field_simp

/-! ### Formalization Note Counterexample: Flat-Slope Continuum of Optimal Labelings (Lemma 4.6) -/

/-- A 3-feature uniform instance (`C = 3`, `k = 0`) with distinct radii `1/10 < 2/10 < 3/10`
satisfying `r_0 + r_1 = r_2`, creating a flat-slope interval of optimal labelings. -/
noncomputable def flatSlopeCounterexampleInstance : OrbitalInstance 3 where
  disk := ⟨0, 3, by norm_num⟩
  features := fun i =>
    match i with
    | ⟨0, _⟩ => ⟨1 / 10, 0, 1, by norm_num, by
        rw [Disk.radius_eq, show twoPi = 2 * Real.pi from rfl, le_div_iff₀ (by positivity)]
        linarith [Real.pi_lt_four], by norm_num⟩
    | ⟨1, _⟩ => ⟨2 / 10, twoPi / 3, 1, by norm_num, by
        rw [Disk.radius_eq, show twoPi = 2 * Real.pi from rfl, le_div_iff₀ (by positivity)]
        linarith [Real.pi_lt_four], by norm_num⟩
    | ⟨2, _⟩ => ⟨3 / 10, 2 * twoPi / 3 + twoPi / 12, 1, by norm_num, by
        rw [Disk.radius_eq, show twoPi = 2 * Real.pi from rfl, le_div_iff₀ (by positivity)]
        linarith [Real.pi_lt_four], by norm_num⟩
  sum_labelLen := by norm_num [Fin.sum_univ_three]
  candMode := .free
  orderMode := .free
  sizeMode := .uniform
  size_compat := fun _ i => by fin_cases i <;> rfl
  anchorMode := .uniformLocked 0 le_rfl zero_le_one

private lemma arcDist_small_pos {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ Real.pi) :
    arcDist 0 x = x := by
  have hlt : x < twoPi := by rw [show twoPi = 2 * Real.pi from rfl]; linarith [Real.pi_pos]
  have hccw : ccwDist 0 x = x := by
    rw [ccwDist_eq_wrapAngle, sub_zero, wrapAngle_eq_self h0 hlt]
  by_cases hx0 : x = 0
  · subst hx0; simp
  · have hne : wrapAngle 0 ≠ wrapAngle x := by
      rw [wrapAngle_zero, wrapAngle_eq_self h0 hlt]; exact Ne.symm hx0
    have hcw : cwDist 0 x = twoPi - x := by linarith [ccwDist_add_cwDist hne]
    rw [arcDist_eq_min, hccw, hcw, min_eq_left]
    rw [show twoPi = 2 * Real.pi from rfl]; linarith

private lemma arcDist_sub_eq (a b : ℝ) : arcDist a b = arcDist 0 (b - a) := by
  rw [arcDist_eq_min, arcDist_eq_min, ccwDist_eq_wrapAngle, ccwDist_eq_wrapAngle,
    cwDist_eq_wrapAngle, cwDist_eq_wrapAngle]
  simp only [sub_zero, zero_sub]
  congr 1; congr 1; ring

private lemma arcDist_neg (x : ℝ) : arcDist 0 (-x) = arcDist 0 x := by
  rw [arcDist_eq_min, arcDist_eq_min, ccwDist_eq_wrapAngle, ccwDist_eq_wrapAngle,
    cwDist_eq_wrapAngle, cwDist_eq_wrapAngle, min_comm]
  simp only [sub_neg_eq_add, zero_add, sub_zero, zero_sub]

private lemma not_int_mul_24 (m : ℤ) (hm : ¬ (24 : ℤ) ∣ m) (k : ℤ)
    (h : (m : ℝ) / 24 * twoPi = (k : ℝ) * twoPi) : False := by
  have h1 : (m : ℝ) / 24 = (k : ℝ) := mul_right_cancel₀ twoPi_ne_zero h
  have h2 : (m : ℝ) = (24 * k : ℤ) := by push_cast; linarith
  have h3 : m = 24 * k := by exact_mod_cast h2
  exact hm ⟨k, h3⟩

/-- **Formalization Note counterexample for the "any optimal labeling" wording in Lemma 4.6
(`paper.md:160`)**:
In `flatSlopeCounterexampleInstance` (`r_0 = 1/10, r_1 = 2/10, r_2 = 3/10`, `r_0 + r_1 = r_2`),
there exists an optimal crossing-free labeling `L_mid` (at base angle `2π / 24`) in which NO port
coincides with ANY feature's radial projection. By Lemma 4.6, an equally optimal aligned labeling
also exists. -/
theorem lemma_4_6_continuum_counterexample :
    DistinctRadii flatSlopeCounterexampleInstance ∧
    ∃ L_mid : RawLabeling flatSlopeCounterexampleInstance,
      IsOptimalLabeling flatSlopeCounterexampleInstance L_mid ∧
      ∀ i j : Fin 3,
        wrapAngle (L_mid.portAngle i) ≠
          wrapAngle (flatSlopeCounterexampleInstance.features j).angle := by
  let inst := flatSlopeCounterexampleInstance
  have hdr : DistinctRadii inst := by
    rw [distinctRadii_iff]
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [inst, flatSlopeCounterexampleInstance] at hij ⊢ <;>
      norm_num at hij
  let L_mid : RawLabeling inst :=
    ⟨twoPi / 24, Equiv.refl _, fun _ => 0, fun _ => le_rfl, fun _ => zero_le_one,
      fun i => if i = 2 then .cw else .ccw⟩
  have hports : L_mid.portAngle 0 = twoPi / 24 ∧
      L_mid.portAngle 1 = twoPi / 3 + twoPi / 24 ∧
      L_mid.portAngle 2 = 2 * twoPi / 3 + twoPi / 24 := by
    have h0 := L_mid.portAngle_uniform rfl (ρ := 0) (fun _ => rfl) 0
    have h1 := L_mid.portAngle_uniform rfl (ρ := 0) (fun _ => rfl) 1
    have h2 := L_mid.portAngle_uniform rfl (ρ := 0) (fun _ => rfl) 2
    dsimp only [L_mid] at h0 h1 h2
    simp only [Equiv.refl_apply, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero,
      Nat.cast_one, Nat.cast_ofNat] at h0 h1 h2
    refine ⟨by linarith, by linarith, by linarith⟩
  have hlen_mid : L_mid.totalLength =
      3 * inst.disk.radius - 6 / 10 + (3 / 10) * (twoPi / 12) := by
    have horb0 : (L_mid.leader 0).orbitalAngle = twoPi / 24 := by
      rw [Leader.orbitalAngle_eq, RawLabeling.leader_portAngle, RawLabeling.leader_dir]
      simp only [L_mid, show (0 : Fin 3) ≠ 2 by decide, ↓reduceIte, directedAngle_ccw]
      rw [hports.1, ccwDist_eq_wrapAngle]
      have hsub : twoPi / 24 - (inst.features 0).angle = twoPi / 24 := by
        simp [inst, flatSlopeCounterexampleInstance]
      rw [hsub, wrapAngle_eq_self (by positivity) (by linarith [twoPi_pos])]
    have horb1 : (L_mid.leader 1).orbitalAngle = twoPi / 24 := by
      rw [Leader.orbitalAngle_eq, RawLabeling.leader_portAngle, RawLabeling.leader_dir]
      simp only [L_mid, show (1 : Fin 3) ≠ 2 by decide, ↓reduceIte, directedAngle_ccw]
      rw [hports.2.1, ccwDist_eq_wrapAngle]
      have hsub : twoPi / 3 + twoPi / 24 - (inst.features 1).angle = twoPi / 24 := by
        simp only [inst, flatSlopeCounterexampleInstance]; ring
      rw [hsub, wrapAngle_eq_self (by positivity) (by linarith [twoPi_pos])]
    have horb2 : (L_mid.leader 2).orbitalAngle = twoPi / 24 := by
      rw [Leader.orbitalAngle_eq, RawLabeling.leader_portAngle, RawLabeling.leader_dir]
      simp only [L_mid, ↓reduceIte, directedAngle_cw]
      rw [hports.2.2, cwDist_eq_wrapAngle]
      have hsub : (inst.features 2).angle - (2 * twoPi / 3 + twoPi / 24) = twoPi / 24 := by
        simp only [inst, flatSlopeCounterexampleInstance]; ring
      rw [hsub, wrapAngle_eq_self (by positivity) (by linarith [twoPi_pos])]
    rw [RawLabeling.totalLength_eq, Fin.sum_univ_three,
      Leader.length_eq, Leader.length_eq, Leader.length_eq,
      leaderLengthFn_eq, leaderLengthFn_eq, leaderLengthFn_eq, horb0, horb1, horb2]
    change (inst.disk.radius - 1 / 10 + 1 / 10 * (twoPi / 24)) +
      (inst.disk.radius - 2 / 10 + 2 / 10 * (twoPi / 24)) +
      (inst.disk.radius - 3 / 10 + 3 / 10 * (twoPi / 24)) = _
    ring
  have hmin_raw : IsMinRawLabeling inst L_mid := by
    rw [isMinRawLabeling_iff]
    refine ⟨(RawLabeling.satisfiesCOSA_iff _).mpr ⟨trivial, trivial, fun _ => rfl⟩, ?_⟩
    intro L hcosa
    have hρ : ∀ i, L.ratios i = 0 := ((RawLabeling.satisfiesCOSA_iff L).mp hcosa).2.2
    have hL_p : ∀ i : Fin 3, L.portAngle i =
        L.baseAngle + ((L.order.symm i).val : ℝ) * (twoPi / 3) := by
      intro i
      have h := L.portAngle_uniform rfl hρ (L.order.symm i)
      rw [Equiv.apply_symm_apply] at h; rw [h]; ring
    have hport_dist : ∀ i j : Fin 3, i ≠ j →
        arcDist (L.portAngle i) (L.portAngle j) = twoPi / 3 := by
      intro i j hij
      rw [hL_p i, hL_p j, arcDist_sub_eq]
      have hne : L.order.symm i ≠ L.order.symm j := fun h => hij (L.order.symm.injective h)
      set a := L.order.symm i
      set b := L.order.symm j
      have hsub : L.baseAngle + (b.val : ℝ) * (twoPi / 3) -
          (L.baseAngle + (a.val : ℝ) * (twoPi / 3)) =
          ((b.val : ℝ) - (a.val : ℝ)) * (twoPi / 3) := by ring
      rw [hsub]
      have hthird : arcDist 0 (twoPi / 3) = twoPi / 3 :=
        arcDist_small_pos (by positivity)
          (by rw [show twoPi = 2 * Real.pi from rfl]; linarith [Real.pi_pos])
      have htwothirds : arcDist 0 (2 * (twoPi / 3)) = twoPi / 3 := by
        have : arcDist 0 (2 * (twoPi / 3)) = arcDist 0 (-(twoPi / 3)) := by
          rw [arcDist_eq_min, arcDist_eq_min, ccwDist_eq_wrapAngle, ccwDist_eq_wrapAngle,
            cwDist_eq_wrapAngle, cwDist_eq_wrapAngle]
          simp only [sub_zero, zero_sub]
          rw [show 2 * (twoPi / 3) = -(twoPi / 3) + twoPi by ring, wrapAngle_add_twoPi,
            show -(-(twoPi / 3) + twoPi) = twoPi / 3 - twoPi by ring, wrapAngle_sub_twoPi,
            neg_neg]
        rw [this, arcDist_neg, hthird]
      clear_value a b
      fin_cases a <;> fin_cases b <;> dsimp only <;>
        simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
      · exact (hne rfl).elim
      · norm_num; exact hthird
      · norm_num; exact htwothirds
      · rw [show ((0 : ℝ) - 1) * (twoPi / 3) = -(twoPi / 3) by ring, arcDist_neg, hthird]
      · exact (hne rfl).elim
      · norm_num; exact hthird
      · rw [show ((0 : ℝ) - 2) * (twoPi / 3) = -(2 * (twoPi / 3)) by ring, arcDist_neg, htwothirds]
      · rw [show ((1 : ℝ) - 2) * (twoPi / 3) = -(twoPi / 3) by ring, arcDist_neg, hthird]
      · exact (hne rfl).elim
    have hd02 : arcDist (inst.features 0).angle (inst.features 2).angle =
        twoPi / 3 - twoPi / 12 := by
      change arcDist 0 (2 * twoPi / 3 + twoPi / 12) = twoPi / 3 - twoPi / 12
      have : arcDist 0 (2 * twoPi / 3 + twoPi / 12) = arcDist 0 (twoPi / 3 - twoPi / 12) := by
        rw [arcDist_eq_min, arcDist_eq_min, ccwDist_eq_wrapAngle, ccwDist_eq_wrapAngle,
          cwDist_eq_wrapAngle, cwDist_eq_wrapAngle]
        simp only [sub_zero, zero_sub]
        rw [show 2 * twoPi / 3 + twoPi / 12 = -(twoPi / 3 - twoPi / 12) + twoPi by ring,
          wrapAngle_add_twoPi,
          show -(-(twoPi / 3 - twoPi / 12) + twoPi) = (twoPi / 3 - twoPi / 12) - twoPi by ring,
          wrapAngle_sub_twoPi, min_comm]
      rw [this]
      exact arcDist_small_pos (by linarith [twoPi_pos])
        (by rw [show twoPi = 2 * Real.pi from rfl]; linarith [Real.pi_pos])
    have hd12 : arcDist (inst.features 1).angle (inst.features 2).angle =
        twoPi / 3 + twoPi / 12 := by
      change arcDist (twoPi / 3) (2 * twoPi / 3 + twoPi / 12) = twoPi / 3 + twoPi / 12
      rw [arcDist_sub_eq,
        show 2 * twoPi / 3 + twoPi / 12 - twoPi / 3 = twoPi / 3 + twoPi / 12 by ring]
      exact arcDist_small_pos (by positivity)
        (by rw [show twoPi = 2 * Real.pi from rfl]; linarith [Real.pi_pos])
    have hθ0 : arcDist (inst.features 0).angle (L.portAngle 0) ≤ (L.leader 0).orbitalAngle := by
      rw [Leader.orbitalAngle_eq, RawLabeling.leader_portAngle, RawLabeling.leader_dir]
      exact arcDist_le_directedAngle _ _ _
    have hθ1 : arcDist (inst.features 1).angle (L.portAngle 1) ≤ (L.leader 1).orbitalAngle := by
      rw [Leader.orbitalAngle_eq, RawLabeling.leader_portAngle, RawLabeling.leader_dir]
      exact arcDist_le_directedAngle _ _ _
    have hθ2 : arcDist (inst.features 2).angle (L.portAngle 2) ≤ (L.leader 2).orbitalAngle := by
      rw [Leader.orbitalAngle_eq, RawLabeling.leader_portAngle, RawLabeling.leader_dir]
      exact arcDist_le_directedAngle _ _ _
    have h02 : twoPi / 12 ≤ (L.leader 0).orbitalAngle + (L.leader 2).orbitalAngle := by
      have ht1 := arcDist_triangle (L.portAngle 0) (inst.features 0).angle (L.portAngle 2)
      have ht2 := arcDist_triangle (inst.features 0).angle (inst.features 2).angle (L.portAngle 2)
      rw [hport_dist 0 2 (by decide), arcDist_comm (L.portAngle 0)] at ht1
      rw [hd02] at ht2
      linarith
    have h12 : twoPi / 12 ≤ (L.leader 1).orbitalAngle + (L.leader 2).orbitalAngle := by
      have ht1 := arcDist_triangle (inst.features 1).angle (L.portAngle 1) (inst.features 2).angle
      have ht2 := arcDist_triangle (L.portAngle 1) (L.portAngle 2) (inst.features 2).angle
      rw [hd12] at ht1
      rw [hport_dist 1 2 (by decide), arcDist_comm (L.portAngle 2)] at ht2
      linarith
    rw [hlen_mid, RawLabeling.totalLength_eq, Fin.sum_univ_three,
      Leader.length_eq, Leader.length_eq, Leader.length_eq,
      leaderLengthFn_eq, leaderLengthFn_eq, leaderLengthFn_eq]
    change 3 * inst.disk.radius - 6 / 10 + 3 / 10 * (twoPi / 12) ≤
      (inst.disk.radius - 1 / 10 + 1 / 10 * (L.leader 0).orbitalAngle) +
      (inst.disk.radius - 2 / 10 + 2 / 10 * (L.leader 1).orbitalAngle) +
      (inst.disk.radius - 3 / 10 + 3 / 10 * (L.leader 2).orbitalAngle)
    linarith
  have hcf_mid : L_mid.IsCrossingFree :=
    lemma_3_2 rfl rfl (Or.inl ⟨0, le_rfl, zero_le_one, rfl⟩) hdr hmin_raw
  have hmin_raw' := (isMinRawLabeling_iff inst L_mid).mp hmin_raw
  refine ⟨hdr, L_mid, (isOptimalLabeling_iff _ _).mpr
    ⟨(isValidLabeling_iff _ _).mpr ⟨hmin_raw'.1, hcf_mid⟩,
      fun L' hval' => hmin_raw'.2 L' ((isValidLabeling_iff _ _).mp hval').1⟩, ?_⟩
  intro i j heq
  rw [wrapAngle_eq_iff] at heq
  rcases heq with ⟨k, hk⟩
  fin_cases i <;> fin_cases j <;> dsimp only at hk
  · exact not_int_mul_24 1 (by omega) k (by
      change L_mid.portAngle 0 - 0 = _ at hk; rw [hports.1] at hk; push_cast; linarith)
  · exact not_int_mul_24 (-7) (by omega) k (by
      change L_mid.portAngle 0 - twoPi / 3 = _ at hk; rw [hports.1] at hk; push_cast; linarith)
  · exact not_int_mul_24 (-17) (by omega) k (by
      change L_mid.portAngle 0 - (2 * twoPi / 3 + twoPi / 12) = _ at hk
      rw [hports.1] at hk; push_cast; linarith)
  · exact not_int_mul_24 9 (by omega) k (by
      change L_mid.portAngle 1 - 0 = _ at hk; rw [hports.2.1] at hk; push_cast; linarith)
  · exact not_int_mul_24 1 (by omega) k (by
      change L_mid.portAngle 1 - twoPi / 3 = _ at hk
      rw [hports.2.1] at hk; push_cast; linarith)
  · exact not_int_mul_24 (-9) (by omega) k (by
      change L_mid.portAngle 1 - (2 * twoPi / 3 + twoPi / 12) = _ at hk
      rw [hports.2.1] at hk; push_cast; linarith)
  · exact not_int_mul_24 17 (by omega) k (by
      change L_mid.portAngle 2 - 0 = _ at hk; rw [hports.2.2] at hk; push_cast; linarith)
  · exact not_int_mul_24 9 (by omega) k (by
      change L_mid.portAngle 2 - twoPi / 3 = _ at hk
      rw [hports.2.2] at hk; push_cast; linarith)
  · exact not_int_mul_24 (-1) (by omega) k (by
      change L_mid.portAngle 2 - (2 * twoPi / 3 + twoPi / 12) = _ at hk
      rw [hports.2.2] at hk; push_cast; linarith)

end Papers.arxiv_2403_19052
