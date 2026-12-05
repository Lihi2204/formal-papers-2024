module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Aronov, Mark de Berg, Leonidas
   Theocharous, "A Clique-Based Separator for Intersection Graphs of Geodesic Disks in
   $\mathbb{R}^2$", arXiv:2403.04905, https://arxiv.org/abs/2403.04905. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_04905.ChordUncrossing
public import Papers.arxiv_2403_04905.UniqueShortestPaths
import Mathlib.Tactic

/-!
# Lemma 2.7: Perturbing Shortest Paths to a Proper Path Set

Completes the formalization of Lemma 2.7 of `arXiv:2403.04905`:

- `walkCurve`: explicit piecewise-linear/offset-lane `_root_.Path` assembly for each simple path
  `πE e` under an uncrossed lane assignment `ρstar` (`ChordUncrossing.lean`);
- `lemma_2_7_perturb_of_single_component`: proves `IsProperPathSet G ν γ` (in fact at most one
  crossing per non-incident edge pair and zero crossings per incident pair) with every crossing
  witnessing a shared host vertex in `G₀`;
- `isOptimalShortestPath_between_mem_edges`: edge-level single-subpath intersection property for
  `UniqueShortestPaths.optPath`;
- `lemma_2_7_perturb`: full Lemma 2.7 for any `WellBehavedShortestPathSystem M P`.
-/

open scoped unitInterval

namespace Papers.arxiv_2403_04905

public section

namespace ProperPathSet

open PolylineTubes

/-! ### 1. Path Concatenation Helpers -/

private lemma path_range_trans' {X : Type*} [TopologicalSpace X] {a b c : X}
    (p : _root_.Path a b) (q : _root_.Path b c) :
    Set.range (p.trans q) = Set.range p ∪ Set.range q := by
  ext x
  simp only [Set.mem_range, Set.mem_union]
  constructor
  · rintro ⟨t, rfl⟩
    rw [Path.trans_apply]; split_ifs
    · exact Or.inl ⟨_, rfl⟩
    · exact Or.inr ⟨_, rfl⟩
  · rintro (⟨t, rfl⟩ | ⟨t, rfl⟩)
    · refine ⟨⟨t.1 / 2, by linarith [t.2.1], by linarith [t.2.2]⟩, ?_⟩
      rw [Path.trans_apply]
      simp only [show (t.1 / 2 : ℝ) ≤ 1 / 2 by linarith [t.2.2], ↓reduceDIte]
      congr 1; apply Subtype.ext; dsimp; ring
    · by_cases ht0 : t = 0
      · subst ht0
        refine ⟨⟨1 / 2, by norm_num, by norm_num⟩, ?_⟩
        rw [Path.trans_apply]
        simp only [show (1 / 2 : ℝ) ≤ 1 / 2 from le_refl _, ↓reduceDIte]
        have h1 : (⟨2 * (1 / 2 : ℝ), by norm_num, by norm_num⟩ : I) = 1 :=
          Subtype.ext (by norm_num)
        rw [h1, p.target, q.source]
      · have ht_pos : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (fun h ↦ ht0 (Subtype.ext h.symm))
        refine ⟨⟨(1 + t.1) / 2, by linarith [t.2.1], by linarith [t.2.2]⟩, ?_⟩
        rw [Path.trans_apply]
        simp only [show ¬ ((1 + t.1) / 2 ≤ 1 / 2) by linarith, ↓reduceDIte]
        congr 1; apply Subtype.ext; dsimp; ring

private lemma path_trans_injective {X : Type*} [TopologicalSpace X] {a b c : X}
    {p : _root_.Path a b} {q : _root_.Path b c}
    (hp : Function.Injective p) (hq : Function.Injective q)
    (hmeet : ∀ x, x ∈ Set.range p → x ∈ Set.range q → x = b) :
    Function.Injective (p.trans q) := by
  intro s t hst
  simp only [Path.trans_apply] at hst
  split_ifs at hst with hs ht ht
  · have heq := hp hst
    apply Subtype.ext; have := congrArg Subtype.val heq; dsimp at this; linarith
  · have hxb : p ⟨2 * s, ⟨by linarith [s.2.1], by linarith⟩⟩ = b :=
      hmeet _ ⟨_, rfl⟩ ⟨_, hst.symm⟩
    have hs1 : (⟨2 * s, ⟨by linarith [s.2.1], by linarith⟩⟩ : I) = 1 :=
      hp (hxb.trans p.target.symm)
    have ht0 : (⟨2 * t - 1, ⟨by linarith, by linarith [t.2.2]⟩⟩ : I) = 0 :=
      hq (hst.symm.trans (hxb.trans q.source.symm))
    apply Subtype.ext
    have h1 := congrArg Subtype.val hs1
    have h2 := congrArg Subtype.val ht0
    dsimp at h1 h2; linarith
  · have hxb : p ⟨2 * t, ⟨by linarith [t.2.1], by linarith⟩⟩ = b :=
      hmeet _ ⟨_, rfl⟩ ⟨_, hst⟩
    have ht1 : (⟨2 * t, ⟨by linarith [t.2.1], by linarith⟩⟩ : I) = 1 :=
      hp (hxb.trans p.target.symm)
    have hs0 : (⟨2 * s - 1, ⟨by linarith, by linarith [s.2.2]⟩⟩ : I) = 0 :=
      hq (hst.trans (hxb.trans q.source.symm))
    apply Subtype.ext
    have h1 := congrArg Subtype.val ht1
    have h2 := congrArg Subtype.val hs0
    dsimp at h1 h2; linarith
  · have heq := hq hst
    apply Subtype.ext; have := congrArg Subtype.val heq; dsimp at this; linarith

private lemma path_image_Ioo_of_injective {X : Type*} [TopologicalSpace X] {a b : X}
    {p : _root_.Path a b} (hp : Function.Injective p) :
    p '' Set.Ioo (0 : I) 1 = Set.range p \ {a, b} := by
  ext x
  simp only [Set.mem_image, Set.mem_Ioo, Set.mem_sdiff, Set.mem_range, Set.mem_insert_iff,
    Set.mem_singleton_iff, not_or]
  constructor
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    refine ⟨⟨t, rfl⟩, fun h ↦ (ne_of_gt ht0) (hp (h.trans p.source.symm)),
      fun h ↦ (ne_of_lt ht1) (hp (h.trans p.target.symm))⟩
  · rintro ⟨⟨t, rfl⟩, hna, hnb⟩
    refine ⟨t, ⟨lt_of_le_of_ne t.2.1 (fun h ↦ hna (by rw [← h, p.source])),
      lt_of_le_of_ne t.2.2 (fun h ↦ hnb (by rw [h, p.target]))⟩, rfl⟩

private lemma path_range_symm {X : Type*} [TopologicalSpace X] {a b : X}
    (p : _root_.Path a b) :
    Set.range p.symm = Set.range p := by
  ext x
  simp only [Set.mem_range, Path.symm_apply]
  exact ⟨fun ⟨t, h⟩ ↦ ⟨unitInterval.symm t, h⟩,
    fun ⟨t, h⟩ ↦ ⟨unitInterval.symm t, by simpa using h⟩⟩

private lemma path_symm_image_Ioo {X : Type*} [TopologicalSpace X] {a b : X}
    (p : _root_.Path a b) :
    p.symm '' Set.Ioo (0 : I) 1 = p '' Set.Ioo (0 : I) 1 := by
  ext x
  simp only [Set.mem_image, Set.mem_Ioo, Path.symm_apply]
  constructor
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    refine ⟨unitInterval.symm t, ⟨?_, ?_⟩, rfl⟩
    · change (0 : ℝ) < 1 - (t : ℝ); linarith [show (t : ℝ) < 1 from ht1]
    · change 1 - (t : ℝ) < 1; linarith [show (0 : ℝ) < (t : ℝ) from ht0]
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    refine ⟨unitInterval.symm t, ⟨?_, ?_⟩, by simp⟩
    · change (0 : ℝ) < 1 - (t : ℝ); linarith [show (t : ℝ) < 1 from ht1]
    · change 1 - (t : ℝ) < 1; linarith [show (0 : ℝ) < (t : ℝ) from ht0]

/-! ### 2. Oriented Edge Lanes & Walk-to-Curve Assembly -/

section Assembly

variable {V₀ ι : Type*} [Fintype V₀] [DecidableEq V₀] [Fintype ι] [DecidableEq ι]
variable {G₀ : SimpleGraph V₀} [DecidableRel G₀.Adj] {z₀ : V₀ → ℂ}
variable {S : PlaneGraphRadialSkeleton G₀ z₀} {center : ι → V₀}
variable {G : SimpleGraph ι} [DecidableRel G.Adj]
variable {π : ∀ ⦃i j : ι⦄, G.Adj i j → G₀.Path (center i) (center j)}

/-- Oriented offset lane along a host edge `(u, v)` matching `L.edgeEndPt ρ d ⟨e, hd⟩`. -/
private noncomputable def orientedLanePath (L : LaneSetup S center G π) (ρ : L.Assign)
    (e : { e : Sym2 ι // e ∈ G.edgeSet }) (u v : V₀) (h : G₀.Adj u v)
    (hd : s(u, v) ∈ (L.πE e).1.edges) :
    _root_.Path (L.edgeEndPt ρ ⟨s(u, v), h⟩ ⟨e, hd⟩ u)
                (L.edgeEndPt ρ ⟨s(u, v), h⟩ ⟨e, hd⟩ v) :=
  let d : { e : Sym2 V₀ // e ∈ G₀.edgeSet } := ⟨s(u, v), h⟩
  let s := L.laneOff ρ d ⟨e, hd⟩
  if hu : u = S.src d then
    have hv : v ≠ S.src d := fun hv ↦ h.ne (hu.trans hv.symm)
    (offsetLanePath (S.poly d) s).cast
      (L.edgeEndPt_of_eq_src ρ d ⟨e, hd⟩ hu)
      (L.edgeEndPt_of_ne_src ρ d ⟨e, hd⟩ hv)
  else
    have hv : v = S.src d := by
      have hmem : S.src d ∈ s(u, v) := by
        have := S.edge_eq d; change s(S.src d, S.dst d) = s(u, v) at this
        rw [← this]; exact Sym2.mem_mk_left _ _
      rw [Sym2.mem_iff] at hmem
      exact (hmem.resolve_left (Ne.symm hu)).symm
    (offsetLanePath (S.poly d) s).symm.cast
      (L.edgeEndPt_of_ne_src ρ d ⟨e, hd⟩ hu)
      (L.edgeEndPt_of_eq_src ρ d ⟨e, hd⟩ hv)

private lemma orientedLanePath_range (L : LaneSetup S center G π) (ρ : L.Assign)
    (e : { e : Sym2 ι // e ∈ G.edgeSet }) (u v : V₀) (h : G₀.Adj u v)
    (hd : s(u, v) ∈ (L.πE e).1.edges) :
    Set.range (orientedLanePath L ρ e u v h hd) =
      Set.range (offsetLanePath (S.poly ⟨s(u, v), h⟩) (L.laneOff ρ ⟨s(u, v), h⟩ ⟨e, hd⟩)) := by
  dsimp only [orientedLanePath]
  split_ifs
  · rfl
  · exact path_range_symm _

private lemma orientedLanePath_injective (L : LaneSetup S center G π) (ρ : L.Assign)
    (e : { e : Sym2 ι // e ∈ G.edgeSet }) (u v : V₀) (h : G₀.Adj u v)
    (hd : s(u, v) ∈ (L.πE e).1.edges) :
    Function.Injective (orientedLanePath L ρ e u v h hd) := by
  dsimp only [orientedLanePath]
  split_ifs
  · exact L.lane_inj _ _ (L.slot_le _ _)
  · intro t₁ t₂ ht
    have h1 : (offsetLanePath (S.poly ⟨s(u, v), h⟩) (L.laneOff ρ ⟨s(u, v), h⟩ ⟨e, hd⟩))
        (unitInterval.symm t₁) =
        (offsetLanePath (S.poly ⟨s(u, v), h⟩) (L.laneOff ρ ⟨s(u, v), h⟩ ⟨e, hd⟩))
        (unitInterval.symm t₂) := by simpa using ht
    exact unitInterval.symm_involutive.injective (L.lane_inj _ _ (L.slot_le _ _) h1)

private lemma lane_range_closedBall_inter (L : LaneSetup S center G π) (ρ : L.Assign)
    (d : { e : Sym2 V₀ // e ∈ G₀.edgeSet }) (u : L.Users d) (w : V₀) {x : ℂ}
    (hx_lane : x ∈ Set.range (offsetLanePath (S.poly d) (L.laneOff ρ d u)))
    (hx_ball : ‖x - z₀ w‖ ≤ S.r) :
    w ∈ d.1 ∧ x = L.edgeEndPt ρ d u w := by
  rcases hx_lane with ⟨t, rfl⟩
  have hle : |L.laneOff ρ d u| ≤ S.r := (L.slot_le d _).trans (by linarith [L.ε_le, S.r_pos])
  by_cases ht0 : t = 0
  · subst ht0
    rw [(offsetLanePath (S.poly d) (L.laneOff ρ d u)).source] at hx_ball ⊢
    have hsph := startCirclePt_on_sphere S.r_pos (S.poly d) hle
    have hw_eq : w = S.src d := by
      by_contra hne
      have hsep := S.vtx_sep w (S.src d) hne
      have htri := dist_triangle (z₀ w) (startCirclePt (S.poly d) (L.laneOff ρ d u)) (z₀ (S.src d))
      rw [dist_comm (z₀ w) (startCirclePt _ _), dist_eq_norm (startCirclePt _ _) (z₀ w),
        dist_eq_norm (startCirclePt _ _) (z₀ (S.src d))] at htri
      linarith [S.r_pos]
    subst hw_eq
    refine ⟨S.edge_eq d ▸ Sym2.mem_mk_left _ _, ?_⟩
    exact (L.edgeEndPt_of_eq_src ρ d u rfl).symm
  · by_cases ht1 : t = 1
    · subst ht1
      rw [(offsetLanePath (S.poly d) (L.laneOff ρ d u)).target] at hx_ball ⊢
      have hsph := endCirclePt_on_sphere S.r_pos (S.poly d) hle
      have hw_eq : w = S.dst d := by
        by_contra hne
        have hsep := S.vtx_sep w (S.dst d) hne
        have htri := dist_triangle (z₀ w) (endCirclePt (S.poly d) (L.laneOff ρ d u)) (z₀ (S.dst d))
        rw [dist_comm (z₀ w) (endCirclePt _ _), dist_eq_norm (endCirclePt _ _) (z₀ w),
          dist_eq_norm (endCirclePt _ _) (z₀ (S.dst d))] at htri
        linarith [S.r_pos]
      subst hw_eq
      refine ⟨S.edge_eq d ▸ Sym2.mem_mk_right _ _, ?_⟩
      exact (L.edgeEndPt_of_ne_src ρ d u (S.adj d).ne.symm).symm
    · have ht_ioo : t ∈ Set.Ioo (0 : I) 1 :=
        ⟨lt_of_le_of_ne t.2.1 (Ne.symm ht0), lt_of_le_of_ne t.2.2 ht1⟩
      have hgt := L.lane_outside d (L.laneOff ρ d u) (L.slot_le d _) t ht_ioo w
      linarith

/-- Assemble the piecewise-linear/offset-lane curve for a walk `p` in `G₀` from entry circle point
`x₀` to exit circle point `x₁`. -/
private noncomputable def walkCurve (L : LaneSetup S center G π) (ρ : L.Assign)
    (e : { e : Sym2 ι // e ∈ G.edgeSet }) :
    ∀ {a b : V₀} (p : G₀.Walk a b),
      (∀ s ∈ p.edges, s ∈ (L.πE e).1.edges) →
      (x₀ : ℂ) → (x₁ : ℂ) → _root_.Path x₀ x₁
  | _, _, .nil, _, x₀, x₁ => segPath x₀ x₁
  | u, _, .cons (v := v) h rest, hsub, x₀, x₁ =>
    let d : { e : Sym2 V₀ // e ∈ G₀.edgeSet } := ⟨s(u, v), h⟩
    let hd : d.1 ∈ (L.πE e).1.edges := hsub s(u, v) (by simp)
    let p_u := L.edgeEndPt ρ d ⟨e, hd⟩ u
    let p_v := L.edgeEndPt ρ d ⟨e, hd⟩ v
    let lane := orientedLanePath L ρ e u v h hd
    ((segPath x₀ p_u).trans lane).trans
      (walkCurve L ρ e rest (fun s hs ↦ hsub s (by simp [hs])) p_v x₁)

/-- Exact description of `Set.range (walkCurve ...)`: union of closed chords at vertices in
`p.support` and offset lanes along edges in `p.edges`, plus exact injectivity and chord-matching! -/
private lemma walkCurve_props (L : LaneSetup S center G π) (ρ : L.Assign)
    (e : { e : Sym2 ι // e ∈ G.edgeSet }) :
    ∀ {a b : V₀} (p : G₀.Walk a b), p.IsPath →
      ∀ (hsub : ∀ s ∈ p.edges, s ∈ (L.πE e).1.edges),
      (∀ w ∈ p.support, w ∈ (L.πE e).1.support) →
      ∀ (x₀ x₁ : ℂ),
      ‖x₀ - z₀ a‖ = S.r → ‖x₁ - z₀ b‖ = S.r →
      x₀ ∈ L.chordEndSet ρ a e → x₁ ∈ L.chordEndSet ρ b e →
      (∀ s (hsp : s ∈ p.edges) (hs : s ∈ (L.πE e).1.edges),
        a ∈ s → x₀ ≠ L.edgeEndPt ρ ⟨s, p.edges_subset_edgeSet hsp⟩ ⟨e, hs⟩ a) →
      (∀ s (hsp : s ∈ p.edges) (hs : s ∈ (L.πE e).1.edges),
        b ∈ s → x₁ ≠ L.edgeEndPt ρ ⟨s, p.edges_subset_edgeSet hsp⟩ ⟨e, hs⟩ b) →
      (a = b → x₀ ≠ x₁) →
      Function.Injective (walkCurve L ρ e p hsub x₀ x₁) ∧
      (Set.range (walkCurve L ρ e p hsub x₀ x₁) ⊆
        (⋃ w ∈ p.support, Metric.closedBall (z₀ w) S.r) ∪
        (⋃ (d : { e : Sym2 V₀ // e ∈ G₀.edgeSet }) (hd : d.1 ∈ p.edges),
          Set.range (offsetLanePath (S.poly d) (L.laneOff ρ d ⟨e, hsub d.1 hd⟩)))) ∧
      (∀ x ∈ Set.range (walkCurve L ρ e p hsub x₀ x₁),
        x = x₀ ∨ x = x₁ ∨
        (∃ w ∈ p.support, x ∈ L.openChord ρ w e) ∨
        (∃ (d : { e : Sym2 V₀ // e ∈ G₀.edgeSet }) (hd : d.1 ∈ p.edges),
          x ∈ Set.range (offsetLanePath (S.poly d) (L.laneOff ρ d ⟨e, hsub d.1 hd⟩)))) ∧
      (∀ w ∈ p.support, L.openChord ρ w e ⊆ Set.range (walkCurve L ρ e p hsub x₀ x₁)) := by
  intro a b p
  induction p with
  | nil =>
    rename_i a
    intro _ hsub hsupp_sub x₀ x₁ hx₀_sph hx₁_sph hx₀_mem hx₁_mem _ _ hne_end
    have hne : x₀ ≠ x₁ := hne_end rfl
    have ha_supp : a ∈ (L.πE e).1.support := hsupp_sub a (by simp)
    have hce_eq : L.chordEndSet ρ a e = {x₀, x₁} := by
      have hsub_fin : ({x₀, x₁} : Finset ℂ) ⊆ L.chordEndSet ρ a e := by
        intro q hq; rw [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl <;> assumption
      exact (Finset.eq_of_subset_of_card_le hsub_fin
        (by rw [Finset.card_pair hne, L.chordEndSet_card ρ a e ha_supp])).symm
    have hoc_eq : L.openChord ρ a e = openSegSet x₀ x₁ := L.openChord_eq ρ a e hne hce_eq
    refine ⟨segPath_injective hne, ?_, ?_, ?_⟩
    · intro x hx
      rw [walkCurve, segPath_range] at hx
      left; refine Set.mem_iUnion₂.mpr ⟨a, by simp, ?_⟩
      rw [Metric.mem_closedBall, dist_eq_norm]
      rcases hx with ⟨t, ⟨ht0, ht1⟩, rfl⟩
      rcases eq_or_lt_of_le ht0 with rfl | h0
      · rw [seg_zero, hx₀_sph]
      · rcases eq_or_lt_of_le ht1 with rfl | h1
        · rw [seg_one, hx₁_sph]
        · exact le_of_lt (by simpa [Metric.mem_ball, dist_eq_norm] using
            openSeg_subset_ball S.r_pos hx₀_sph hx₁_sph hne ⟨t, ⟨h0, h1⟩, rfl⟩)
    · intro x hx
      rw [walkCurve, segPath_range] at hx
      rcases hx with ⟨t, ⟨ht0, ht1⟩, rfl⟩
      rcases eq_or_lt_of_le ht0 with rfl | h0
      · exact Or.inl (seg_zero _ _)
      · rcases eq_or_lt_of_le ht1 with rfl | h1
        · exact Or.inr (Or.inl (seg_one _ _))
        · exact Or.inr (Or.inr (Or.inl ⟨a, by simp, by rw [hoc_eq]; exact ⟨t, ⟨h0, h1⟩, rfl⟩⟩))
    · intro w hw
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw; subst hw
      rw [walkCurve, segPath_range, hoc_eq]
      rintro x ⟨t, ⟨h0, h1⟩, rfl⟩
      exact ⟨t, ⟨le_of_lt h0, le_of_lt h1⟩, rfl⟩
  | @cons u v c h rest ih =>
    intro hp hsub hsupp_sub x₀ x₁ hx₀_sph hx₁_sph hx₀_mem hx₁_mem hx₀_not hx₁_not _
    have hrest_path : rest.IsPath := hp.of_cons
    have hu_not_rest : u ∉ rest.support := by
      have hnd := hp.support_nodup
      rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
      exact hnd.1
    have hd_not_rest : s(u, v) ∉ rest.edges := fun hm ↦
      hu_not_rest (walk_mem_edges_mem_support rest hm (Sym2.mem_mk_left u v))
    let d : { e : Sym2 V₀ // e ∈ G₀.edgeSet } := ⟨s(u, v), h⟩
    have hd_mem : d.1 ∈ (L.πE e).1.edges := hsub s(u, v) (by simp)
    set p_u := L.edgeEndPt ρ d ⟨e, hd_mem⟩ u
    set p_v := L.edgeEndPt ρ d ⟨e, hd_mem⟩ v
    have hpu_sph : ‖p_u - z₀ u‖ = S.r := L.edgeEndPt_sph ρ d ⟨e, hd_mem⟩ (Sym2.mem_mk_left u v)
    have hpv_sph : ‖p_v - z₀ v‖ = S.r := L.edgeEndPt_sph ρ d ⟨e, hd_mem⟩ (Sym2.mem_mk_right u v)
    have hpu_mem : p_u ∈ L.chordEndSet ρ u e :=
      (L.mem_chordEndSet ρ u e p_u).mpr (Or.inr (Or.inr ⟨d, hd_mem, Sym2.mem_mk_left u v, rfl⟩))
    have hpv_mem : p_v ∈ L.chordEndSet ρ v e :=
      (L.mem_chordEndSet ρ v e p_v).mpr (Or.inr (Or.inr ⟨d, hd_mem, Sym2.mem_mk_right u v, rfl⟩))
    have hx₀_ne_pu : x₀ ≠ p_u := hx₀_not s(u, v) (by simp) hd_mem (Sym2.mem_mk_left u v)
    have hu_supp : u ∈ (L.πE e).1.support := hsupp_sub u (by simp)
    have hce_u : L.chordEndSet ρ u e = {x₀, p_u} := by
      have hsub_fin : ({x₀, p_u} : Finset ℂ) ⊆ L.chordEndSet ρ u e := by
        intro q hq; rw [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl <;> assumption
      exact (Finset.eq_of_subset_of_card_le hsub_fin
        (by rw [Finset.card_pair hx₀_ne_pu, L.chordEndSet_card ρ u e hu_supp])).symm
    have hoc_u : L.openChord ρ u e = openSegSet x₀ p_u := L.openChord_eq ρ u e hx₀_ne_pu hce_u
    have hsub_rest : ∀ s ∈ rest.edges, s ∈ (L.πE e).1.edges := fun s hs ↦ hsub s (by simp [hs])
    have hsupp_rest : ∀ w ∈ rest.support, w ∈ (L.πE e).1.support := fun w hw ↦
      hsupp_sub w (by simp [hw])
    have hpv_not_rest : ∀ s (hs_rest : s ∈ rest.edges) (hs : s ∈ (L.πE e).1.edges),
        v ∈ s → p_v ≠ L.edgeEndPt ρ ⟨s, rest.edges_subset_edgeSet hs_rest⟩ ⟨e, hs⟩ v := by
      intro s hs_rest hs_e hvs heq
      have hdeq := (L.edgeEndPt_inj ρ (Sym2.mem_mk_right u v) hvs heq).1
      have hs_eq : s = s(u, v) := (congrArg Subtype.val hdeq).symm
      exact hd_not_rest (hs_eq ▸ hs_rest)
    have hx₁_not_rest : ∀ s (hs_rest : s ∈ rest.edges) (hs : s ∈ (L.πE e).1.edges),
        c ∈ s → x₁ ≠ L.edgeEndPt ρ ⟨s, rest.edges_subset_edgeSet hs_rest⟩ ⟨e, hs⟩ c := by
      intro s hs_rest hs_e hcs
      exact hx₁_not s (by simp [hs_rest]) hs_e hcs
    have hne_vc : v = c → p_v ≠ x₁ := by
      intro hvc; subst hvc
      exact (hx₁_not s(u, v) (by simp) hd_mem (Sym2.mem_mk_right u v)).symm
    obtain ⟨hrec_inj, hrec_ball, hrec_cov, hrec_oc⟩ :=
      ih hrest_path hsub_rest hsupp_rest p_v x₁ hpv_sph hx₁_sph hpv_mem hx₁_mem
        hpv_not_rest hx₁_not_rest hne_vc
    set lane := orientedLanePath L ρ e u v h hd_mem
    have hlane_rng : Set.range lane =
        Set.range (offsetLanePath (S.poly d) (L.laneOff ρ d ⟨e, hd_mem⟩)) :=
      orientedLanePath_range L ρ e u v h hd_mem
    have hseg_in_ball : ∀ x ∈ Set.range (segPath x₀ p_u), ‖x - z₀ u‖ ≤ S.r := by
      intro x hx; rw [segPath_range] at hx
      rcases hx with ⟨t, ⟨ht0, ht1⟩, rfl⟩
      rcases eq_or_lt_of_le ht0 with rfl | h0
      · rw [seg_zero, hx₀_sph]
      · rcases eq_or_lt_of_le ht1 with rfl | h1
        · rw [seg_one, hpu_sph]
        · exact le_of_lt (by simpa [Metric.mem_ball, dist_eq_norm] using
            openSeg_subset_ball S.r_pos hx₀_sph hpu_sph hx₀_ne_pu ⟨t, ⟨h0, h1⟩, rfl⟩)
    -- Disjointness of `closedBall (z₀ w₁) S.r` and `closedBall (z₀ w₂) S.r` for `w₁ ≠ w₂`
    have hballs_disj : ∀ w₁ w₂ : V₀, w₁ ≠ w₂ →
        ∀ x : ℂ, ‖x - z₀ w₁‖ ≤ S.r → ‖x - z₀ w₂‖ ≤ S.r → False := by
      intro w₁ w₂ hne x hx1 hx2
      have hsep := S.vtx_sep w₁ w₂ hne
      have htri := dist_triangle (z₀ w₁) x (z₀ w₂)
      rw [dist_comm (z₀ w₁) x, dist_eq_norm x (z₀ w₁), dist_eq_norm x (z₀ w₂)] at htri
      linarith [S.r_pos]
    have hmeet1 : ∀ x, x ∈ Set.range (segPath x₀ p_u) → x ∈ Set.range lane → x = p_u := by
      intro x hx1 hx2
      rw [hlane_rng] at hx2
      exact (lane_range_closedBall_inter L ρ d ⟨e, hd_mem⟩ u hx2 (hseg_in_ball x hx1)).2
    have hpref_inj : Function.Injective ((segPath x₀ p_u).trans lane) :=
      path_trans_injective (segPath_injective hx₀_ne_pu)
        (orientedLanePath_injective L ρ e u v h hd_mem) hmeet1
    have hmeet2 : ∀ x, x ∈ Set.range ((segPath x₀ p_u).trans lane) →
        x ∈ Set.range (walkCurve L ρ e rest hsub_rest p_v x₁) → x = p_v := by
      intro x hx1 hx2
      rw [path_range_trans'] at hx1
      have hx2_in := hrec_ball hx2
      rcases hx1 with hx_seg | hx_lane
      · exfalso
        have hxu := hseg_in_ball x hx_seg
        rcases hx2_in with hballs | hlanes
        · rcases Set.mem_iUnion₂.mp hballs with ⟨w, hw_rest, hxw⟩
          rw [Metric.mem_closedBall, dist_eq_norm] at hxw
          exact hballs_disj u w (fun heq ↦ hu_not_rest (heq ▸ hw_rest)) x hxu hxw
        · rcases Set.mem_iUnion₂.mp hlanes with ⟨d', hd'_rest, hxd'⟩
          have hu_in_d' := (lane_range_closedBall_inter L ρ d' _ u hxd' hxu).1
          exact hu_not_rest (walk_mem_edges_mem_support rest hd'_rest hu_in_d')
      · rw [hlane_rng] at hx_lane
        rcases hx2_in with hballs | hlanes
        · rcases Set.mem_iUnion₂.mp hballs with ⟨w, hw_rest, hxw⟩
          rw [Metric.mem_closedBall, dist_eq_norm] at hxw
          obtain ⟨hw_d, hxeq⟩ := lane_range_closedBall_inter L ρ d ⟨e, hd_mem⟩ w hx_lane hxw
          have hwv : w = v := by
            rw [Sym2.mem_iff] at hw_d
            exact hw_d.resolve_left (fun hwu ↦ hu_not_rest (hwu ▸ hw_rest))
          subst hwv; exact hxeq
        · exfalso
          rcases Set.mem_iUnion₂.mp hlanes with ⟨d', hd'_rest, hxd'⟩
          have hne_d : d ≠ d' := fun heq ↦
            hd_not_rest (by rw [show s(u, v) = d.1 from rfl, heq]; exact hd'_rest)
          exact Set.disjoint_left.mp
            (L.lane_disj d d' _ _ (L.slot_le d _) (L.slot_le d' _) (Or.inl hne_d)) hx_lane hxd'
    have hcurve_inj : Function.Injective (walkCurve L ρ e (.cons h rest) hsub x₀ x₁) :=
      path_trans_injective hpref_inj hrec_inj hmeet2
    have hrng_eq : Set.range (walkCurve L ρ e (.cons h rest) hsub x₀ x₁) =
        Set.range (segPath x₀ p_u) ∪ Set.range lane ∪
          Set.range (walkCurve L ρ e rest hsub_rest p_v x₁) := by
      change Set.range (((segPath x₀ p_u).trans lane).trans _) = _
      rw [path_range_trans', path_range_trans']
    refine ⟨hcurve_inj, ?_, ?_, ?_⟩
    · intro x hx
      rw [hrng_eq] at hx
      rcases hx with (hx_seg | hx_lane) | hx_rec
      · left; exact Set.mem_iUnion₂.mpr ⟨u, by simp,
          by rw [Metric.mem_closedBall, dist_eq_norm]; exact hseg_in_ball x hx_seg⟩
      · right; rw [hlane_rng] at hx_lane
        exact Set.mem_iUnion₂.mpr ⟨d, by simp [d], hx_lane⟩
      · rcases hrec_ball hx_rec with hb | hl
        · left; rcases Set.mem_iUnion₂.mp hb with ⟨w, hw, hxw⟩
          exact Set.mem_iUnion₂.mpr ⟨w, by simp [hw], hxw⟩
        · right; rcases Set.mem_iUnion₂.mp hl with ⟨d', hd', hxd'⟩
          exact Set.mem_iUnion₂.mpr ⟨d', by simp [hd'], hxd'⟩
    · intro x hx
      rw [hrng_eq] at hx
      rcases hx with (hx_seg | hx_lane) | hx_rec
      · rw [segPath_range] at hx_seg
        rcases hx_seg with ⟨t, ⟨ht0, ht1⟩, rfl⟩
        rcases eq_or_lt_of_le ht0 with rfl | h0
        · exact Or.inl (seg_zero _ _)
        · rcases eq_or_lt_of_le ht1 with rfl | h1
          · rw [seg_one]
            exact Or.inr (Or.inr (Or.inr ⟨d, by simp [d],
              L.edgeEndPt_mem_range ρ d ⟨e, hd_mem⟩ (Sym2.mem_mk_left u v)⟩))
          · exact Or.inr (Or.inr (Or.inl ⟨u, by simp,
              by rw [hoc_u]; exact ⟨t, ⟨h0, h1⟩, rfl⟩⟩))
      · rw [hlane_rng] at hx_lane
        exact Or.inr (Or.inr (Or.inr ⟨d, by simp [d], hx_lane⟩))
      · rcases hrec_cov x hx_rec with rfl | rfl | ⟨w, hw, hxw⟩ | ⟨d', hd', hxd'⟩
        · exact Or.inr (Or.inr (Or.inr ⟨d, by simp [d],
            L.edgeEndPt_mem_range ρ d ⟨e, hd_mem⟩ (Sym2.mem_mk_right u v)⟩))
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl ⟨w, by simp [hw], hxw⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨d', by simp [hd'], hxd'⟩))
    · intro w hw
      rw [hrng_eq]
      simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hw
      rcases hw with rfl | hw_rest
      · intro x hx; left; left; rw [segPath_range]
        rw [hoc_u] at hx; rcases hx with ⟨t, ⟨h0, h1⟩, rfl⟩
        exact ⟨t, ⟨le_of_lt h0, le_of_lt h1⟩, rfl⟩
      · intro x hx; right; exact hrec_oc w hw_rest hx

/-- Canonical curve for an undirected edge `e` of `G` under lane assignment `ρ`. -/
private noncomputable def canonCurve (L : LaneSetup S center G π) (ρ : L.Assign)
    (e : { e : Sym2 ι // e ∈ G.edgeSet }) : _root_.Path (L.ν (L.gSrc e)) (L.ν (L.gDst e)) :=
  walkCurve L ρ e (L.πE e).1 (fun _ hs ↦ hs) (L.ν (L.gSrc e)) (L.ν (L.gDst e))

private lemma canonCurve_props (L : LaneSetup S center G π) (ρ : L.Assign)
    (e : { e : Sym2 ι // e ∈ G.edgeSet }) :
    Function.Injective (canonCurve L ρ e) ∧
    (∀ x ∈ canonCurve L ρ e '' Set.Ioo (0 : I) 1,
      (∃ w ∈ (L.πE e).1.support, x ∈ L.openChord ρ w e) ∨
      (∃ (d : { e : Sym2 V₀ // e ∈ G₀.edgeSet }) (hd : d.1 ∈ (L.πE e).1.edges),
        x ∈ Set.range (offsetLanePath (S.poly d) (L.laneOff ρ d ⟨e, hd⟩)))) ∧
    (∀ w ∈ (L.πE e).1.support, L.openChord ρ w e ⊆ canonCurve L ρ e '' Set.Ioo (0 : I) 1) := by
  have hmem_s : L.ν (L.gSrc e) ∈ L.chordEndSet ρ (center (L.gSrc e)) e :=
    (L.mem_chordEndSet _ _ _ _).mpr (Or.inl ⟨rfl, rfl⟩)
  have hmem_d : L.ν (L.gDst e) ∈ L.chordEndSet ρ (center (L.gDst e)) e :=
    (L.mem_chordEndSet _ _ _ _).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  obtain ⟨hinj, _, hcov, hoc⟩ :=
    walkCurve_props L ρ e (L.πE e).1 (L.πE e).2 (fun _ hs ↦ hs) (fun _ hw ↦ hw)
      (L.ν (L.gSrc e)) (L.ν (L.gDst e)) (L.ν_sph _) (L.ν_sph _) hmem_s hmem_d
      (fun s _ hs hcs ↦ (L.edgeEndPt_ne_ν ρ ⟨s, _⟩ ⟨e, hs⟩ hcs _).symm)
      (fun s _ hs hcd ↦ (L.edgeEndPt_ne_ν ρ ⟨s, _⟩ ⟨e, hs⟩ hcd _).symm)
      (fun _ ↦ L.ν_inj.ne (L.gAdj e).ne)
  refine ⟨hinj, ?_, ?_⟩
  · intro x hx
    dsimp only [canonCurve] at hx
    rw [path_image_Ioo_of_injective hinj] at hx
    rcases hcov x hx.1 with rfl | rfl | h | h
    · exact (hx.2 (Or.inl rfl)).elim
    · exact (hx.2 (Or.inr rfl)).elim
    · exact Or.inl h
    · exact Or.inr h
  · intro w hw x hx
    dsimp only [canonCurve]
    rw [path_image_Ioo_of_injective hinj]
    refine ⟨hoc w hw hx, ?_⟩
    obtain ⟨a, b, hab, hce⟩ := L.exists_chord_pair ρ w e hw
    have ha_sph := (L.Spts_gp w).1 a (L.chordEndSet_subset_Spts ρ w e (by rw [hce]; simp))
    have hb_sph := (L.Spts_gp w).1 b (L.chordEndSet_subset_Spts ρ w e (by rw [hce]; simp))
    rw [L.openChord_eq ρ w e hab hce] at hx
    have hx_lt : ‖x - z₀ w‖ < S.r := by
      simpa [Metric.mem_ball, dist_eq_norm] using openSeg_subset_ball S.r_pos ha_sph hb_sph hab hx
    have hnot_nu : ∀ i : ι, x ≠ L.ν i := by
      intro i heq; subst heq
      by_cases hwi : w = center i
      · subst hwi; linarith [L.ν_sph i]
      · have hsep := S.vtx_sep w (center i) hwi
        have htri := dist_triangle (z₀ w) (L.ν i) (z₀ (center i))
        rw [dist_comm (z₀ w) (L.ν i), dist_eq_norm (L.ν i) (z₀ w),
          dist_eq_norm (L.ν i) (z₀ (center i))] at htri
        linarith [L.ν_sph i, S.r_pos]
    rintro (rfl | rfl)
    · exact hnot_nu _ rfl
    · exact hnot_nu _ rfl

private lemma chordEndSet_ne_of_ne (L : LaneSetup S center G π) (ρ : L.Assign) (w : V₀)
    {e₁ e₂ : { e : Sym2 ι // e ∈ G.edgeSet }} (he12 : e₁ ≠ e₂)
    (hw₁ : w ∈ (L.πE e₁).1.support) :
    L.chordEndSet ρ w e₁ ≠ L.chordEndSet ρ w e₂ := by
  intro heq
  obtain ⟨a, b, hab, hce₁⟩ := L.exists_chord_pair ρ w e₁ hw₁
  have hce₂ : L.chordEndSet ρ w e₂ = {a, b} := heq.symm.trans hce₁
  have hmem_both : ∀ p, p ∈ ({a, b} : Finset ℂ) → ∃ i : ι, p = L.ν i ∧ i ∈ e₁.1 ∧ i ∈ e₂.1 := by
    intro p hp
    have h1 : p ∈ L.chordEndSet ρ w e₁ := by rw [hce₁]; exact hp
    have h2 : p ∈ L.chordEndSet ρ w e₂ := by rw [hce₂]; exact hp
    rw [L.mem_chordEndSet] at h1 h2
    rcases h1 with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨d₁, _, hwd₁, rfl⟩
    · rcases h2 with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨d₂, _, hwd₂, h2⟩
      · exact ⟨L.gSrc e₁, rfl, L.gEq e₁ ▸ Sym2.mem_mk_left _ _,
          L.gEq e₂ ▸ L.ν_inj h2 ▸ Sym2.mem_mk_left _ _⟩
      · exact ⟨L.gSrc e₁, rfl, L.gEq e₁ ▸ Sym2.mem_mk_left _ _,
          L.gEq e₂ ▸ L.ν_inj h2 ▸ Sym2.mem_mk_right _ _⟩
      · exact (L.edgeEndPt_ne_ν ρ d₂ _ hwd₂ _ h2.symm).elim
    · rcases h2 with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨d₂, _, hwd₂, h2⟩
      · exact ⟨L.gDst e₁, rfl, L.gEq e₁ ▸ Sym2.mem_mk_right _ _,
          L.gEq e₂ ▸ L.ν_inj h2 ▸ Sym2.mem_mk_left _ _⟩
      · exact ⟨L.gDst e₁, rfl, L.gEq e₁ ▸ Sym2.mem_mk_right _ _,
          L.gEq e₂ ▸ L.ν_inj h2 ▸ Sym2.mem_mk_right _ _⟩
      · exact (L.edgeEndPt_ne_ν ρ d₂ _ hwd₂ _ h2.symm).elim
    · rcases h2 with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨d₂, _, hwd₂, h2⟩
      · exact (L.edgeEndPt_ne_ν ρ d₁ _ hwd₁ _ h2).elim
      · exact (L.edgeEndPt_ne_ν ρ d₁ _ hwd₁ _ h2).elim
      · obtain ⟨rfl, hu⟩ := L.edgeEndPt_inj ρ hwd₁ hwd₂ h2
        exact (he12 (congrArg Subtype.val (eq_of_heq hu))).elim
  obtain ⟨i, rfl, hi1, hi2⟩ := hmem_both a (by simp)
  obtain ⟨j, rfl, hj1, hj2⟩ := hmem_both b (by simp)
  have hij : i ≠ j := fun h ↦ hab (congrArg L.ν h)
  apply he12; apply Subtype.ext
  rw [← L.gEq e₁, ← L.gEq e₂]
  rw [← L.gEq e₁, Sym2.mem_iff] at hi1 hj1
  rw [← L.gEq e₂, Sym2.mem_iff] at hi2 hj2
  rcases hi1 with h1 | h1 <;> rcases hj1 with h2 | h2 <;>
    rcases hi2 with h3 | h3 <;> rcases hj2 with h4 | h4
  all_goals first
    | exact (hij (h1.trans h2.symm)).elim
    | exact (hij (h3.trans h4.symm)).elim
    | (rw [← h1, ← h2, ← h3, ← h4]; done)
    | (rw [← h1, ← h2, ← h3, ← h4]; exact Sym2.eq_swap)

/-- Exact crossing characterization: for `e₁ ≠ e₂`, every interior crossing lies in
`L.openChord ρ w e₁ ∩ L.openChord ρ w e₂` for a common vertex `w`! -/
private lemma canonCurve_inter_Ioo (L : LaneSetup S center G π) (ρ : L.Assign)
    {e₁ e₂ : { e : Sym2 ι // e ∈ G.edgeSet }} (he12 : e₁ ≠ e₂) (x : ℂ) :
    (x ∈ canonCurve L ρ e₁ '' Set.Ioo (0 : I) 1 ∧ x ∈ canonCurve L ρ e₂ '' Set.Ioo (0 : I) 1) ↔
    ∃ w : V₀, w ∈ (L.πE e₁).1.support ∧ w ∈ (L.πE e₂).1.support ∧
      x ∈ L.openChord ρ w e₁ ∧ x ∈ L.openChord ρ w e₂ := by
  obtain ⟨_, hcov1, hoc1⟩ := canonCurve_props L ρ e₁
  obtain ⟨_, hcov2, hoc2⟩ := canonCurve_props L ρ e₂
  have hoc_lt : ∀ w e, w ∈ (L.πE e).1.support → x ∈ L.openChord ρ w e → ‖x - z₀ w‖ < S.r := by
    intro w e hw hx
    obtain ⟨a, b, hab, hce⟩ := L.exists_chord_pair ρ w e hw
    have ha := (L.Spts_gp w).1 a (L.chordEndSet_subset_Spts ρ w e (by rw [hce]; simp))
    have hb := (L.Spts_gp w).1 b (L.chordEndSet_subset_Spts ρ w e (by rw [hce]; simp))
    rw [L.openChord_eq ρ w e hab hce] at hx
    simpa [Metric.mem_ball, dist_eq_norm] using openSeg_subset_ball S.r_pos ha hb hab hx
  have hlane_ge : ∀ d u w, x ∈ Set.range (offsetLanePath (S.poly d) (L.laneOff ρ d u)) →
      S.r ≤ ‖x - z₀ w‖ := by
    intro d u w hx
    by_contra hlt; push Not at hlt
    obtain ⟨hwd, hxeq⟩ := lane_range_closedBall_inter L ρ d u w hx (le_of_lt hlt)
    rw [hxeq, L.edgeEndPt_sph ρ d u hwd] at hlt
    exact lt_irrefl _ hlt
  constructor
  · rintro ⟨hx1, hx2⟩
    rcases hcov1 x hx1 with ⟨w₁, hw₁, hx_oc1⟩ | ⟨d₁, hd₁, hx_l1⟩
    · rcases hcov2 x hx2 with ⟨w₂, hw₂, hx_oc2⟩ | ⟨d₂, hd₂, hx_l2⟩
      · have hw_eq : w₁ = w₂ := by
          by_contra hne
          have hsep := S.vtx_sep w₁ w₂ hne
          have htri := dist_triangle (z₀ w₁) x (z₀ w₂)
          rw [dist_comm (z₀ w₁) x, dist_eq_norm x (z₀ w₁), dist_eq_norm x (z₀ w₂)] at htri
          linarith [hoc_lt w₁ e₁ hw₁ hx_oc1, hoc_lt w₂ e₂ hw₂ hx_oc2, S.r_pos]
        subst hw_eq
        exact ⟨w₁, hw₁, hw₂, hx_oc1, hx_oc2⟩
      · exfalso; linarith [hoc_lt w₁ e₁ hw₁ hx_oc1, hlane_ge d₂ ⟨e₂, hd₂⟩ w₁ hx_l2]
    · rcases hcov2 x hx2 with ⟨w₂, hw₂, hx_oc2⟩ | ⟨d₂, hd₂, hx_l2⟩
      · exfalso; linarith [hoc_lt w₂ e₂ hw₂ hx_oc2, hlane_ge d₁ ⟨e₁, hd₁⟩ w₂ hx_l1]
      · exfalso
        by_cases hd : d₁ = d₂
        · subst hd
          have hsne : L.laneOff ρ d₁ ⟨e₁, hd₁⟩ ≠ L.laneOff ρ d₁ ⟨e₂, hd₂⟩ := fun hs ↦ by
            have hu := (ρ d₁).injective (L.slot_inj d₁ hs)
            exact he12 (congrArg Subtype.val hu)
          exact Set.disjoint_left.mp
            (L.lane_disj d₁ d₁ _ _ (L.slot_le d₁ _) (L.slot_le d₁ _) (Or.inr hsne)) hx_l1 hx_l2
        · exact Set.disjoint_left.mp
            (L.lane_disj d₁ d₂ _ _ (L.slot_le d₁ _) (L.slot_le d₂ _) (Or.inl hd)) hx_l1 hx_l2
  · rintro ⟨w, hw₁, hw₂, hx₁, hx₂⟩
    exact ⟨hoc1 w hw₁ hx₁, hoc2 w hw₂ hx₂⟩

end Assembly

/-! ### 3. Step 2 Theorem & Full Lemma 2.7 -/

/-- **Step 2 of Lemma 2.7**: given a finite plane graph drawing
`G₀.IsPlanarDrawing z₀ c₀`, a finite simple graph `G` on `ι` with vertex map `center : ι → V₀`,
and a reversal-symmetric family of simple paths `π` in `G₀` whose pairwise intersections satisfy
the single-subpath edge property, there exists a proper path set `(ν, γ)` for `G` in `ℂ` (in fact
with at most ONE crossing per non-incident edge pair and ZERO crossings per incident pair) such
that any two crossing curves correspond to paths sharing a vertex in `G₀`. -/
theorem lemma_2_7_perturb_of_single_component {V₀ ι : Type*} [Finite V₀] [DecidableEq V₀]
    [Finite ι] {G₀ : SimpleGraph V₀} {z₀ : V₀ → ℂ}
    {c₀ : ∀ ⦃u v : V₀⦄, G₀.Adj u v → _root_.Path (z₀ u) (z₀ v)}
    (hPlan : G₀.IsPlanarDrawing z₀ c₀) (center : ι → V₀) (G : SimpleGraph ι)
    (π : ∀ ⦃i j : ι⦄, G.Adj i j → G₀.Path (center i) (center j))
    (hπ_symm : ∀ ⦃i j : ι⦄ (h : G.Adj i j), (π h).reverse = π h.symm)
    (hπ_single : ∀ ⦃i₁ j₁ i₂ j₂ : ι⦄ (h₁ : G.Adj i₁ j₁) (h₂ : G.Adj i₂ j₂)
      (w₁ w₂ : V₀) (hw₁ : w₁ ∈ (π h₁).1.support) (hw₂ : w₂ ∈ ((π h₁).1.dropUntil w₁ hw₁).support),
      w₁ ∈ (π h₂).1.support → w₂ ∈ (π h₂).1.support →
      ∀ e ∈ (((π h₁).1.dropUntil w₁ hw₁).takeUntil w₂ hw₂).edges, e ∈ (π h₂).1.edges) :
    ∃ (ν : ι → ℂ) (γ : ∀ ⦃i j : ι⦄, G.Adj i j → _root_.Path (ν i) (ν j)),
      IsProperPathSet G ν γ ∧
      ∀ ⦃i₁ j₁ i₂ j₂ : ι⦄ (h₁ : G.Adj i₁ j₁) (h₂ : G.Adj i₂ j₂),
        s(i₁, j₁) ≠ s(i₂, j₂) →
        ((γ h₁ '' Set.Ioo (0 : I) 1) ∩ (γ h₂ '' Set.Ioo (0 : I) 1)).Nonempty →
        ∃ w : V₀, w ∈ (π h₁).1.support ∧ w ∈ (π h₂).1.support := by
  classical
  let _ : Fintype V₀ := Fintype.ofFinite V₀
  let _ : Fintype ι := Fintype.ofFinite ι
  obtain ⟨S⟩ := exists_planeGraphRadialSkeleton hPlan
  obtain ⟨L⟩ := exists_laneSetup S center G π
  obtain ⟨ρstar, hat_most_one, hno_inc⟩ := L.exists_uncrossed_assign hπ_single
  -- Orient `canonCurve L ρstar ⟨s(i, j), h⟩` for any directed adjacency `h : G.Adj i j`
  let γ : ∀ ⦃i j : ι⦄, G.Adj i j → _root_.Path (L.ν i) (L.ν j) := fun {i j} h ↦
    let e : { e : Sym2 ι // e ∈ G.edgeSet } := ⟨s(i, j), h⟩
    if hi : i = L.gSrc e then
      have hj : j = L.gDst e := by
        have hpair : s(i, j) = s(L.gSrc e, L.gDst e) := (L.gEq e).symm
        rw [hi, Sym2.eq_iff] at hpair
        rcases hpair with ⟨_, hj⟩ | ⟨h1, _⟩
        · exact hj
        · exact ((L.gAdj e).ne h1).elim
      (canonCurve L ρstar e).cast (congrArg L.ν hi) (congrArg L.ν hj)
    else
      have hi' : i = L.gDst e := by
        have hmem : i ∈ s(L.gSrc e, L.gDst e) := by
          rw [L.gEq e]; exact Sym2.mem_mk_left i j
        rw [Sym2.mem_iff] at hmem; exact hmem.resolve_left hi
      have hj' : j = L.gSrc e := by
        have hpair : s(i, j) = s(L.gSrc e, L.gDst e) := (L.gEq e).symm
        rw [hi', Sym2.eq_iff] at hpair
        rcases hpair with ⟨h1, _⟩ | ⟨_, hj⟩
        · exact ((L.gAdj e).ne.symm h1).elim
        · exact hj
      (canonCurve L ρstar e).symm.cast (congrArg L.ν hi') (congrArg L.ν hj')
  have hγ_range : ∀ ⦃i j : ι⦄ (h : G.Adj i j),
      Set.range (γ h) = Set.range (canonCurve L ρstar ⟨s(i, j), h⟩) := by
    intro i j h; dsimp only [γ]; split_ifs
    · rfl
    · exact path_range_symm _
  have hγ_ioo : ∀ ⦃i j : ι⦄ (h : G.Adj i j),
      γ h '' Set.Ioo (0 : I) 1 = canonCurve L ρstar ⟨s(i, j), h⟩ '' Set.Ioo (0 : I) 1 := by
    intro i j h; dsimp only [γ]; split_ifs
    · rfl
    · exact path_symm_image_Ioo _
  have hγ_inj : ∀ ⦃i j : ι⦄ (h : G.Adj i j), Function.Injective (γ h) := by
    intro i j h; dsimp only [γ]; split_ifs
    · exact (canonCurve_props L ρstar ⟨s(i, j), h⟩).1
    · intro t₁ t₂ ht
      have h1 := (canonCurve_props L ρstar ⟨s(i, j), h⟩).1 (by simpa using ht)
      exact unitInterval.symm_involutive.injective h1
  have hsupp_eq : ∀ ⦃i j : ι⦄ (h : G.Adj i j) (w : V₀),
      w ∈ (L.πE ⟨s(i, j), h⟩).1.support ↔ w ∈ (π h).1.support := by
    intro i j h w
    have hgen : ∀ (a b : ι) (hab : G.Adj a b), s(a, b) = s(i, j) →
        (w ∈ (π hab).1.support ↔ w ∈ (π h).1.support) := by
      intro a b hab hpair
      rw [Sym2.eq_iff] at hpair
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · have hrev := congrArg (fun p : G₀.Path _ _ ↦ w ∈ p.1.support) (hπ_symm h)
        rw [← hrev]
        simp [SimpleGraph.Walk.support_reverse]
    exact hgen (L.gSrc ⟨s(i, j), h⟩) (L.gDst ⟨s(i, j), h⟩)
      (L.gAdj ⟨s(i, j), h⟩) (L.gEq ⟨s(i, j), h⟩)
  refine ⟨L.ν, γ, ⟨⟨L.ν_inj, hγ_inj, ?_, ?_, ?_⟩, ?_, ?_⟩, ?_⟩
  · -- Reversal-symmetric range
    intro i j h
    rw [hγ_range h.symm, hγ_range h]
    have hse : (⟨s(j, i), h.symm⟩ : { e : Sym2 ι // e ∈ G.edgeSet }) = ⟨s(i, j), h⟩ :=
      Subtype.ext (Sym2.eq_swap)
    rw [hse]
  · -- Interiors avoid all vertices `L.ν k`
    intro i j h k hk
    rw [hγ_ioo h] at hk
    rcases (canonCurve_props L ρstar ⟨s(i, j), h⟩).2.1 (L.ν k) hk with ⟨w, hw, hxk⟩ | ⟨d, hd, hxk⟩
    · obtain ⟨a, b, hab, hce⟩ := L.exists_chord_pair ρstar w ⟨s(i, j), h⟩ hw
      have ha := (L.Spts_gp w).1 a (L.chordEndSet_subset_Spts ρstar w _ (by rw [hce]; simp))
      have hb := (L.Spts_gp w).1 b (L.chordEndSet_subset_Spts ρstar w _ (by rw [hce]; simp))
      rw [L.openChord_eq ρstar w _ hab hce] at hxk
      have hlt : ‖L.ν k - z₀ w‖ < S.r := by
        simpa [Metric.mem_ball, dist_eq_norm] using openSeg_subset_ball S.r_pos ha hb hab hxk
      by_cases hwk : w = center k
      · subst hwk; linarith [L.ν_sph k]
      · have hsep := S.vtx_sep w (center k) hwk
        have htri := dist_triangle (z₀ w) (L.ν k) (z₀ (center k))
        rw [dist_comm (z₀ w) (L.ν k), dist_eq_norm (L.ν k) (z₀ w),
          dist_eq_norm (L.ν k) (z₀ (center k))] at htri
        linarith [L.ν_sph k, S.r_pos]
    · exact L.lane_avoid_ν d _ (L.slot_le d _) k hxk
  · -- Incident edges have disjoint open interiors
    intro u v u' v' h h' hne ⟨w, hw1, hw2⟩
    rw [hγ_ioo h, hγ_ioo h', Set.disjoint_left]
    intro x hx1 hx2
    let e₁ : { e : Sym2 ι // e ∈ G.edgeSet } := ⟨s(u, v), h⟩
    let e₂ : { e : Sym2 ι // e ∈ G.edgeSet } := ⟨s(u', v'), h'⟩
    have he12 : e₁ ≠ e₂ := fun heq ↦ hne (congrArg Subtype.val heq)
    obtain ⟨w₀, hw₀1, hw₀2, hxo1, hxo2⟩ := (canonCurve_inter_Ioo L ρstar he12 x).mp ⟨hx1, hx2⟩
    exact hno_inc e₁ e₂ w he12 hw1 hw2 w₀ ⟨he12, hw₀1, hw₀2, ⟨x, hxo1, hxo2⟩⟩
  · -- At most 1 (hence `≤ 2`) crossing per distinct edge pair
    intro u₁ v₁ u₂ v₂ h₁ h₂ hne
    rw [hγ_ioo h₁, hγ_ioo h₂]
    let e₁ : { e : Sym2 ι // e ∈ G.edgeSet } := ⟨s(u₁, v₁), h₁⟩
    let e₂ : { e : Sym2 ι // e ∈ G.edgeSet } := ⟨s(u₂, v₂), h₂⟩
    have he12 : e₁ ≠ e₂ := fun heq ↦ hne (congrArg Subtype.val heq)
    have hsub : ((canonCurve L ρstar e₁ '' Set.Ioo (0 : I) 1) ∩
        (canonCurve L ρstar e₂ '' Set.Ioo (0 : I) 1)).Subsingleton := by
      intro x hx y hy
      obtain ⟨w₁, hw1_1, hw1_2, hx1, hx2⟩ := (canonCurve_inter_Ioo L ρstar he12 x).mp hx
      obtain ⟨w₂, hw2_1, hw2_2, hy1, hy2⟩ := (canonCurve_inter_Ioo L ρstar he12 y).mp hy
      have hw_eq : w₁ = w₂ := hat_most_one e₁ e₂ w₁ w₂
        ⟨he12, hw1_1, hw1_2, ⟨x, hx1, hx2⟩⟩ ⟨he12, hw2_1, hw2_2, ⟨y, hy1, hy2⟩⟩
      subst hw_eq
      obtain ⟨a₁, b₁, hab₁, hce₁⟩ := L.exists_chord_pair ρstar w₁ e₁ hw1_1
      obtain ⟨a₂, b₂, hab₂, hce₂⟩ := L.exists_chord_pair ρstar w₁ e₂ hw1_2
      have hpair_ne : ({a₁, b₁} : Set ℂ) ≠ {a₂, b₂} := fun hset ↦ by
        apply chordEndSet_ne_of_ne L ρstar w₁ he12 hw1_1
        rw [hce₁, hce₂]; ext z
        simpa [Finset.mem_insert, Finset.mem_singleton] using Set.ext_iff.mp hset z
      have hss := openSeg_inter_subsingleton
        ((L.Spts_gp w₁).1 a₁ (L.chordEndSet_subset_Spts ρstar w₁ e₁ (by rw [hce₁]; simp)))
        ((L.Spts_gp w₁).1 b₁ (L.chordEndSet_subset_Spts ρstar w₁ e₁ (by rw [hce₁]; simp)))
        ((L.Spts_gp w₁).1 a₂ (L.chordEndSet_subset_Spts ρstar w₁ e₂ (by rw [hce₂]; simp)))
        ((L.Spts_gp w₁).1 b₂ (L.chordEndSet_subset_Spts ρstar w₁ e₂ (by rw [hce₂]; simp)))
        hab₁ hab₂ hpair_ne
      rw [L.openChord_eq ρstar w₁ e₁ hab₁ hce₁] at hx1 hy1
      rw [L.openChord_eq ρstar w₁ e₂ hab₂ hce₂] at hx2 hy2
      exact hss ⟨hx1, hx2⟩ ⟨hy1, hy2⟩
    change (canonCurve L ρstar e₁ '' Set.Ioo (0 : I) 1 ∩
      canonCurve L ρstar e₂ '' Set.Ioo (0 : I) 1).ncard ≤ 2
    rcases hsub.eq_empty_or_singleton with h0 | ⟨z, hz⟩
    · simp [h0]
    · simp [hz]
  · -- Zero triple crossings
    intro u₁ v₁ u₂ v₂ u₃ v₃ h₁ h₂ h₃ h12 h13 h23
    rw [hγ_ioo h₁, hγ_ioo h₂, hγ_ioo h₃, Set.eq_empty_iff_forall_notMem]
    rintro x ⟨⟨hx1, hx2⟩, hx3⟩
    let e₁ : { e : Sym2 ι // e ∈ G.edgeSet } := ⟨s(u₁, v₁), h₁⟩
    let e₂ : { e : Sym2 ι // e ∈ G.edgeSet } := ⟨s(u₂, v₂), h₂⟩
    let e₃ : { e : Sym2 ι // e ∈ G.edgeSet } := ⟨s(u₃, v₃), h₃⟩
    have he12 : e₁ ≠ e₂ := fun heq ↦ h12 (congrArg Subtype.val heq)
    have he13 : e₁ ≠ e₃ := fun heq ↦ h13 (congrArg Subtype.val heq)
    have he23 : e₂ ≠ e₃ := fun heq ↦ h23 (congrArg Subtype.val heq)
    obtain ⟨w, hw1, hw2, hxo1, hxo2⟩ := (canonCurve_inter_Ioo L ρstar he12 x).mp ⟨hx1, hx2⟩
    obtain ⟨w', hw1', hw3', hxo1', hxo3'⟩ := (canonCurve_inter_Ioo L ρstar he13 x).mp ⟨hx1, hx3⟩
    have hww' : w = w' := by
      by_contra hne
      obtain ⟨a₁, b₁, hab₁, hce₁⟩ := L.exists_chord_pair ρstar w e₁ hw1
      obtain ⟨a₁', b₁', hab₁', hce₁'⟩ := L.exists_chord_pair ρstar w' e₁ hw1'
      rw [L.openChord_eq ρstar w e₁ hab₁ hce₁] at hxo1
      rw [L.openChord_eq ρstar w' e₁ hab₁' hce₁'] at hxo1'
      have hx_w : ‖x - z₀ w‖ < S.r := by
        simpa [Metric.mem_ball, dist_eq_norm] using openSeg_subset_ball S.r_pos
          ((L.Spts_gp w).1 a₁ (L.chordEndSet_subset_Spts ρstar w e₁ (by rw [hce₁]; simp)))
          ((L.Spts_gp w).1 b₁ (L.chordEndSet_subset_Spts ρstar w e₁ (by rw [hce₁]; simp)))
          hab₁ hxo1
      have hx_w' : ‖x - z₀ w'‖ < S.r := by
        simpa [Metric.mem_ball, dist_eq_norm] using openSeg_subset_ball S.r_pos
          ((L.Spts_gp w').1 a₁' (L.chordEndSet_subset_Spts ρstar w' e₁ (by rw [hce₁']; simp)))
          ((L.Spts_gp w').1 b₁' (L.chordEndSet_subset_Spts ρstar w' e₁ (by rw [hce₁']; simp)))
          hab₁' hxo1'
      have hsep := S.vtx_sep w w' hne
      have htri := dist_triangle (z₀ w) x (z₀ w')
      rw [dist_comm (z₀ w) x, dist_eq_norm x (z₀ w), dist_eq_norm x (z₀ w')] at htri
      linarith [S.r_pos]
    subst hww'
    obtain ⟨a₁, b₁, hab₁, hce₁⟩ := L.exists_chord_pair ρstar w e₁ hw1
    obtain ⟨a₂, b₂, hab₂, hce₂⟩ := L.exists_chord_pair ρstar w e₂ hw2
    obtain ⟨a₃, b₃, hab₃, hce₃⟩ := L.exists_chord_pair ρstar w e₃ hw3'
    have hpair_ne : ∀ {eA eB : { e : Sym2 ι // e ∈ G.edgeSet }} {pA qA pB qB : ℂ},
        eA ≠ eB → w ∈ (L.πE eA).1.support →
        L.chordEndSet ρstar w eA = {pA, qA} → L.chordEndSet ρstar w eB = {pB, qB} →
        ({pA, qA} : Set ℂ) ≠ {pB, qB} := fun hne hwA hcA hcB hset ↦ by
      apply chordEndSet_ne_of_ne L ρstar w hne hwA
      rw [hcA, hcB]; ext z
      simpa [Finset.mem_insert, Finset.mem_singleton] using Set.ext_iff.mp hset z
    rw [L.openChord_eq ρstar w e₁ hab₁ hce₁] at hxo1
    rw [L.openChord_eq ρstar w e₂ hab₂ hce₂] at hxo2
    rw [L.openChord_eq ρstar w e₃ hab₃ hce₃] at hxo3'
    have hemp := (L.Spts_gp w).2
      a₁ (L.chordEndSet_subset_Spts ρstar w e₁ (by rw [hce₁]; simp))
      b₁ (L.chordEndSet_subset_Spts ρstar w e₁ (by rw [hce₁]; simp))
      a₂ (L.chordEndSet_subset_Spts ρstar w e₂ (by rw [hce₂]; simp))
      b₂ (L.chordEndSet_subset_Spts ρstar w e₂ (by rw [hce₂]; simp))
      a₃ (L.chordEndSet_subset_Spts ρstar w e₃ (by rw [hce₃]; simp))
      b₃ (L.chordEndSet_subset_Spts ρstar w e₃ (by rw [hce₃]; simp))
      hab₁ hab₂ hab₃
      (hpair_ne he12 hw1 hce₁ hce₂)
      (hpair_ne he13 hw1 hce₁ hce₃)
      (hpair_ne he23 hw2 hce₂ hce₃)
    exact Set.eq_empty_iff_forall_notMem.mp hemp x ⟨⟨hxo1, hxo2⟩, hxo3'⟩
  · -- Crossing implies shared host vertex in `G₀`
    intro i₁ j₁ i₂ j₂ h₁ h₂ hne ⟨x, hx1, hx2⟩
    rw [hγ_ioo h₁] at hx1; rw [hγ_ioo h₂] at hx2
    let e₁ : { e : Sym2 ι // e ∈ G.edgeSet } := ⟨s(i₁, j₁), h₁⟩
    let e₂ : { e : Sym2 ι // e ∈ G.edgeSet } := ⟨s(i₂, j₂), h₂⟩
    have he12 : e₁ ≠ e₂ := fun heq ↦ hne (congrArg Subtype.val heq)
    obtain ⟨w, hw1, hw2, _, _⟩ := (canonCurve_inter_Ioo L ρstar he12 x).mp ⟨hx1, hx2⟩
    exact ⟨w, (hsupp_eq h₁ w).mp hw1, (hsupp_eq h₂ w).mp hw2⟩

/-! ### 4. Edge-Level Single-Subpath Property for `optPath` and Full Lemma 2.7 -/

/-- Edge-level single-subpath intersection property for optimal shortest paths: if two optimal
shortest paths `p` and `q` share vertices `x` and `y`, then every edge on the subpath of `p`
between `x` and `y` also appears in `q.edges`. -/
theorem isOptimalShortestPath_between_mem_edges {F : Set Plane} {M : ShortestPathMetric F}
    {P : Finset F} {W : WellBehavedShortestPathSystem M P} {u₁ v₁ u₂ v₂ x y : W.V}
    {p : W.graph.Path u₁ v₁} {q : W.graph.Path u₂ v₂}
    (hp : IsOptimalShortestPath W p) (hq : IsOptimalShortestPath W q)
    (hx_p : x ∈ p.1.support) (hy_p : y ∈ (p.1.dropUntil x hx_p).support)
    (hx_q : x ∈ q.1.support) (hy_q : y ∈ q.1.support) :
    ∀ e ∈ ((p.1.dropUntil x hx_p).takeUntil y hy_p).edges, e ∈ q.1.edges := by
  classical
  let pxy : W.graph.Path x y :=
    ⟨(p.1.dropUntil x hx_p).takeUntil y hy_p, (p.2.dropUntil hx_p).takeUntil hy_p⟩
  have hpxy_opt : IsOptimalShortestPath W pxy :=
    isOptimalShortestPath_takeUntil (isOptimalShortestPath_dropUntil hp hx_p) hy_p
  by_cases hy_after : y ∈ (q.1.dropUntil x hx_q).support
  · let qxy : W.graph.Path x y :=
      ⟨(q.1.dropUntil x hx_q).takeUntil y hy_after, (q.2.dropUntil hx_q).takeUntil hy_after⟩
    have hqxy_opt : IsOptimalShortestPath W qxy :=
      isOptimalShortestPath_takeUntil (isOptimalShortestPath_dropUntil hq hx_q) hy_after
    have heq : pxy = qxy := hpxy_opt.unique hqxy_opt
    intro e he
    have he' : e ∈ qxy.1.edges := by rw [← heq]; exact he
    exact q.1.edges_dropUntil_subset_edges hx_q
      ((q.1.dropUntil x hx_q).edges_takeUntil_subset_edges hy_after he')
  · by_cases hxy : x = y
    · subst hxy
      intro e he
      have htake_nil : ∀ {a b : W.V} (w : W.graph.Walk a b) (ha : a ∈ w.support),
          w.takeUntil a ha = .nil := by
        intro a b w ha
        cases w with
        | nil => rfl
        | cons h rest => simp [SimpleGraph.Walk.takeUntil]
      rw [htake_nil (p.1.dropUntil x hx_p) hy_p] at he
      simp at he
    · have hx_in_drop_y : x ∈ (q.1.dropUntil y hy_q).support :=
        isPath_dropUntil_of_not_dropUntil q.1 q.2 hx_q hy_q hxy hy_after
      let qyx : W.graph.Path y x :=
        ⟨(q.1.dropUntil y hy_q).takeUntil x hx_in_drop_y,
          (q.2.dropUntil hy_q).takeUntil hx_in_drop_y⟩
      have hqyx_opt : IsOptimalShortestPath W qyx :=
        isOptimalShortestPath_takeUntil (isOptimalShortestPath_dropUntil hq hy_q) hx_in_drop_y
      have heq : pxy = qyx.reverse := hpxy_opt.unique hqyx_opt.reverse
      intro e he
      have he_rev : e ∈ qyx.1.reverse.edges := by
        change e ∈ qyx.reverse.1.edges; rw [← heq]; exact he
      rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse] at he_rev
      exact q.1.edges_dropUntil_subset_edges hy_q
        ((q.1.dropUntil y hy_q).edges_takeUntil_subset_edges hx_in_drop_y he_rev)

/-- **Lemma 2.7**: Given a finite family of geodesic disks
`D : ι → GeodesicDisk M` and a well-behaved shortest-path system `W` on the disk centers `P`,
there exists a proper path set `(ν, γ)` for `diskIntersectionGraph D` in `ℂ ≃ ℝ²` such that
whenever two distinct edges `(i₁, j₁)` and `(i₂, j₂)` cross in `(ν, γ)`, their canonical optimal
shortest paths `optPath W (center i₁) (center j₁)` and `optPath W (center i₂) (center j₂)` in
`W.graph` share a vertex `w : W.V` (and hence lie on the exact shortest paths between those disk
centers). -/
theorem lemma_2_7_perturb {F : Set Plane} {M : ShortestPathMetric F} {ι : Type*}
    [Finite ι] (D : ι → GeodesicDisk M)
    (P : Finset F) (hP : ∀ i : ι, (D i).center ∈ P)
    (W : WellBehavedShortestPathSystem M P) :
    let G := diskIntersectionGraph D
    let ctr : ι → W.V := fun i ↦ ⟨(D i).center, W.subset_V (hP i)⟩
    let π : ∀ ⦃i j : ι⦄, G.Adj i j → W.graph.Path (ctr i) (ctr j) :=
      fun {i j} _ ↦ optPath W ⟨(D i).center, hP i⟩ ⟨(D j).center, hP j⟩
    ∃ (ν : ι → ℂ) (γ : ∀ ⦃i j : ι⦄, G.Adj i j → _root_.Path (ν i) (ν j)),
      IsProperPathSet G ν γ ∧
      ∀ ⦃i₁ j₁ i₂ j₂ : ι⦄ (h₁ : G.Adj i₁ j₁) (h₂ : G.Adj i₂ j₂),
        s(i₁, j₁) ≠ s(i₂, j₂) →
        ((γ h₁ '' Set.Ioo (0 : I) 1) ∩ (γ h₂ '' Set.Ioo (0 : I) 1)).Nonempty →
        ∃ w : W.V, w ∈ (π h₁).1.support ∧ w ∈ (π h₂).1.support := by
  classical
  exact lemma_2_7_perturb_of_single_component W.isPlanarDrawing
    (fun i ↦ ⟨(D i).center, W.subset_V (hP i)⟩) (diskIntersectionGraph D)
    (fun {i j} _ ↦ optPath W ⟨(D i).center, hP i⟩ ⟨(D j).center, hP j⟩)
    (fun {i j} _ ↦ optPath_reverse W ⟨(D i).center, hP i⟩ ⟨(D j).center, hP j⟩)
    (fun {i₁ j₁ i₂ j₂} _ _ w₁ w₂ hw₁ hw₂ hw₁' hw₂' ↦
      isOptimalShortestPath_between_mem_edges
        (optPath_isOptimal W ⟨(D i₁).center, hP i₁⟩ ⟨(D j₁).center, hP j₁⟩)
        (optPath_isOptimal W ⟨(D i₂).center, hP i₂⟩ ⟨(D j₂).center, hP j₂⟩)
        hw₁ hw₂ hw₁' hw₂')

end ProperPathSet

end

end Papers.arxiv_2403_04905
