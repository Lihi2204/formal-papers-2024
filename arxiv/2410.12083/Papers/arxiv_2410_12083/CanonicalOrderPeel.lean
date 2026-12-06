module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, Michael T. Goodrich,
   Abraham M. Illickan, "Drawing Planar Graphs and 1-Planar Graphs Using Cubic Bézier Curves
   with Bounded Curvature", arXiv:2410.12083, https://arxiv.org/abs/2410.12083. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.StructuralDecomposition.NearTriangulation

/-!
# Chordless Outer Vertex Peeling for Planar Near-Triangulations

Proves that every `2`-connected planar near-triangulation on `n ≥ 4` vertices has a chordless
outer vertex distinct from the two endpoints of a prescribed outer edge, and that deleting such a
vertex preserves `2`-connectivity and interior triangulation while updating the outer contour in
place.
-/

public section

open SimpleGraph Equiv Equiv.Perm

namespace Papers.arxiv_2410_12083

/-! ### 1. Chordless Outer Vertex Existence via `PlanarMap.splitAlongChord` -/

section ChordlessOuter

variable {V : Type*}

/-- A vertex `w` on the outer face of `(M, d_out)` is **chordless** if every dart leaving `w`
toward another outer-face vertex lies (in one of its two directions) on the outer face. -/
def IsChordlessOuter {G : SimpleGraph V} (M : PlanarMap G) (d_out : G.Dart) (w : V) : Prop :=
  onOuter M d_out w ∧
    ∀ e : G.Dart, e.fst = w → onOuter M d_out e.snd →
      M.SameFace d_out e ∨ M.SameFace d_out e.symm

private lemma chordSplit_outer_dart_eq_or_sameFace₁ [Finite V] {G : SimpleGraph V}
    {M : PlanarMap G} {b_u b_w e : G.Dart}
    (hu : b_u.fst = e.fst) (cs : M.ChordSplit b_u b_w e) :
    let e₁ : (G.induce cs.V₁).Dart :=
      ⟨(⟨e.snd, cs.e_snd_mem₁⟩, ⟨e.fst, cs.e_fst_mem₁⟩), e.adj.symm⟩
    ∀ d : (G.induce cs.V₁).Dart, cs.M₁.SameFace e₁ d →
      d = e₁ ∨ M.SameFace (dartIncl G cs.V₁ d) b_u := by
  let _ : Finite (G.induce cs.V₁).Dart := cs.M₁.finite_dart
  intro e₁ d hsf
  have hbu_lift : ∃ d_bu : (G.induce cs.V₁).Dart,
      dartIncl G cs.V₁ d_bu = b_u ∧ cs.M₁.SameFace d_bu e₁ := by
    rcases cs.outer_mem_or b_u (M.sameFace_refl b_u) with h1 | ⟨d₂, hd₂, _⟩
    · exact h1
    · exfalso
      have hsnd : b_u.snd = d₂.snd.1 := congrArg (fun x : G.Dart ↦ x.snd) hd₂.symm
      exact cs.bu_snd_mem.2 (hsnd ▸ d₂.snd.2)
  obtain ⟨d_bu, hd_bu_eq, hd_bu_sf⟩ := hbu_lift
  have hd_bu_fst : d_bu.fst = ⟨e.fst, cs.e_fst_mem₁⟩ := by
    apply Subtype.ext; change (dartIncl G cs.V₁ d_bu).fst = e.fst; rw [hd_bu_eq, hu]
  obtain ⟨n, rfl⟩ := hsf.exists_nat_pow_eq
  induction n with
  | zero => left; simp
  | succ k ih =>
    set dk := (cs.M₁.facePerm ^ k) e₁
    have hdk_sf : cs.M₁.SameFace e₁ dk := ⟨(k : ℤ), by rw [zpow_natCast]⟩
    set dk1 := cs.M₁.facePerm dk
    have hdk1_sf : cs.M₁.SameFace e₁ dk1 :=
      ⟨((k + 1 : ℕ) : ℤ), by rw [zpow_natCast, pow_succ', Perm.mul_apply]⟩
    rw [pow_succ', Perm.mul_apply]
    change dk1 = e₁ ∨ M.SameFace (dartIncl G cs.V₁ dk1) b_u
    rcases ih hdk_sf with hEq | hsf_k
    · right
      have hfst_eq : dk1.fst = d_bu.fst := by
        rw [hd_bu_fst]; change (cs.M₁.facePerm dk).fst = _; rw [cs.M₁.facePerm_fst, hEq]
      have hdk1_eq : dk1 = d_bu :=
        cs.M₁.eq_of_sameFace_of_fst_eq cs.conn₁ (hdk1_sf.symm.trans hd_bu_sf.symm) hfst_eq
      rw [hdk1_eq, hd_bu_eq]; exact M.sameFace_refl b_u
    · set d₀ := dartIncl G cs.V₁ dk
      set d₀' := M.facePerm d₀
      have hd₀'_sf : M.SameFace d₀' b_u := (M.sameFace_symm ⟨1, by simp [d₀']⟩).trans hsf_k
      have hfst_d₀' : d₀'.fst = dk1.fst.1 := by
        dsimp only [d₀', d₀, dk1]; rw [M.facePerm_fst, cs.M₁.facePerm_fst]; rfl
      rcases cs.outer_mem_or d₀' hd₀'_sf with ⟨d₁', hd₁'_eq, hd₁'_sf⟩ | ⟨d₂', hd₂'_eq, _⟩
      · right
        have hfst_eq : dk1.fst = d₁'.fst := by
          apply Subtype.ext; rw [← hfst_d₀', ← hd₁'_eq]; rfl
        have hdk1_eq : dk1 = d₁' := cs.M₁.eq_of_sameFace_of_fst_eq cs.conn₁
          (hdk1_sf.symm.trans hd₁'_sf.symm) hfst_eq
        rw [hdk1_eq, hd₁'_eq]; exact hd₀'_sf
      · have hmem₂ : dk1.fst.1 ∈ cs.V₂ := by rw [← hfst_d₀', ← hd₂'_eq]; exact d₂'.fst.2
        have hinter : dk1.fst.1 ∈ cs.V₁ ∩ cs.V₂ := ⟨dk1.fst.2, hmem₂⟩
        rw [cs.inter_eq] at hinter
        rcases hinter with hfst_ef | hfst_es
        · right
          have hfst_eq : dk1.fst = d_bu.fst := by rw [hd_bu_fst]; exact Subtype.ext hfst_ef
          have hdk1_eq : dk1 = d_bu := cs.M₁.eq_of_sameFace_of_fst_eq cs.conn₁
            (hdk1_sf.symm.trans hd_bu_sf.symm) hfst_eq
          rw [hdk1_eq, hd_bu_eq]; exact M.sameFace_refl b_u
        · left
          exact cs.M₁.eq_of_sameFace_of_fst_eq cs.conn₁ hdk1_sf.symm (Subtype.ext hfst_es)

private lemma chordSplit_outer_dart_eq_or_sameFace₂ [Finite V] {G : SimpleGraph V}
    {M : PlanarMap G} {b_u b_w e : G.Dart}
    (hface : M.SameFace b_u b_w) (hw : b_w.fst = e.snd) (cs : M.ChordSplit b_u b_w e) :
    let e₂ : (G.induce cs.V₂).Dart :=
      ⟨(⟨e.fst, cs.e_fst_mem₂⟩, ⟨e.snd, cs.e_snd_mem₂⟩), e.adj⟩
    ∀ d : (G.induce cs.V₂).Dart, cs.M₂.SameFace e₂ d →
      d = e₂ ∨ M.SameFace (dartIncl G cs.V₂ d) b_u := by
  let _ : Finite (G.induce cs.V₂).Dart := cs.M₂.finite_dart
  intro e₂ d hsf
  have hbw_lift : ∃ d_bw : (G.induce cs.V₂).Dart,
      dartIncl G cs.V₂ d_bw = b_w ∧ cs.M₂.SameFace d_bw e₂ := by
    rcases cs.outer_mem_or b_w hface.symm with ⟨d₁, hd₁, _⟩ | h2
    · exfalso
      have hsnd : b_w.snd = d₁.snd.1 := congrArg (fun x : G.Dart ↦ x.snd) hd₁.symm
      exact cs.bw_snd_mem.2 (hsnd ▸ d₁.snd.2)
    · exact h2
  obtain ⟨d_bw, hd_bw_eq, hd_bw_sf⟩ := hbw_lift
  have hd_bw_fst : d_bw.fst = ⟨e.snd, cs.e_snd_mem₂⟩ := by
    apply Subtype.ext; change (dartIncl G cs.V₂ d_bw).fst = e.snd; rw [hd_bw_eq, hw]
  obtain ⟨n, rfl⟩ := hsf.exists_nat_pow_eq
  induction n with
  | zero => left; simp
  | succ k ih =>
    set dk := (cs.M₂.facePerm ^ k) e₂
    have hdk_sf : cs.M₂.SameFace e₂ dk := ⟨(k : ℤ), by rw [zpow_natCast]⟩
    set dk1 := cs.M₂.facePerm dk
    have hdk1_sf : cs.M₂.SameFace e₂ dk1 :=
      ⟨((k + 1 : ℕ) : ℤ), by rw [zpow_natCast, pow_succ', Perm.mul_apply]⟩
    rw [pow_succ', Perm.mul_apply]
    change dk1 = e₂ ∨ M.SameFace (dartIncl G cs.V₂ dk1) b_u
    rcases ih hdk_sf with hEq | hsf_k
    · right
      have hfst_eq : dk1.fst = d_bw.fst := by
        rw [hd_bw_fst]; change (cs.M₂.facePerm dk).fst = _; rw [cs.M₂.facePerm_fst, hEq]
      have hdk1_eq : dk1 = d_bw :=
        cs.M₂.eq_of_sameFace_of_fst_eq cs.conn₂ (hdk1_sf.symm.trans hd_bw_sf.symm) hfst_eq
      rw [hdk1_eq, hd_bw_eq]; exact hface.symm
    · set d₀ := dartIncl G cs.V₂ dk
      set d₀' := M.facePerm d₀
      have hd₀'_sf : M.SameFace d₀' b_u := (M.sameFace_symm ⟨1, by simp [d₀']⟩).trans hsf_k
      have hfst_d₀' : d₀'.fst = dk1.fst.1 := by
        dsimp only [d₀', d₀, dk1]; rw [M.facePerm_fst, cs.M₂.facePerm_fst]; rfl
      rcases cs.outer_mem_or d₀' hd₀'_sf with ⟨d₁', hd₁'_eq, _⟩ | ⟨d₂', hd₂'_eq, hd₂'_sf⟩
      · have hmem₁ : dk1.fst.1 ∈ cs.V₁ := by rw [← hfst_d₀', ← hd₁'_eq]; exact d₁'.fst.2
        have hinter : dk1.fst.1 ∈ cs.V₁ ∩ cs.V₂ := ⟨hmem₁, dk1.fst.2⟩
        rw [cs.inter_eq] at hinter
        rcases hinter with hfst_ef | hfst_es
        · left
          exact cs.M₂.eq_of_sameFace_of_fst_eq cs.conn₂ hdk1_sf.symm (Subtype.ext hfst_ef)
        · right
          have hfst_eq : dk1.fst = d_bw.fst := by rw [hd_bw_fst]; exact Subtype.ext hfst_es
          have hdk1_eq : dk1 = d_bw := cs.M₂.eq_of_sameFace_of_fst_eq cs.conn₂
            (hdk1_sf.symm.trans hd_bw_sf.symm) hfst_eq
          rw [hdk1_eq, hd_bw_eq]; exact hface.symm
      · right
        have hfst_eq : dk1.fst = d₂'.fst := by
          apply Subtype.ext; rw [← hfst_d₀', ← hd₂'_eq]; rfl
        have hdk1_eq : dk1 = d₂' := cs.M₂.eq_of_sameFace_of_fst_eq cs.conn₂
          (hdk1_sf.symm.trans hd₂'_sf.symm) hfst_eq
        rw [hdk1_eq, hd₂'_eq]; exact hd₀'_sf

/-- Helper for 3-vertex 2-connected planar maps: the unique vertex off `e` is chordless outer. -/
private lemma chordless_of_card_three [Finite V] {G : SimpleGraph V}
    (h2 : G.IsVertexConnected 2) (hcard : Nat.card V = 3) (M : PlanarMap G) (e : G.Dart)
    (w : V) (hw1 : w ≠ e.fst) (hw2 : w ≠ e.snd) (hw_out : onOuter M e w) :
    IsChordlessOuter M e w := by
  classical
  let _ := Fintype.ofFinite V
  let _ : Finite G.Dart := M.finite_dart
  refine ⟨hw_out, fun f hf_fst _ ↦ ?_⟩
  obtain ⟨m, hm3, hper, _, hc_inj, _, _⟩ := M.exists_faceCycle_enum h2 e
  have hm_eq3 : m = 3 := by
    have hle : m ≤ Fintype.card V := by simpa using Fintype.card_le_of_injective _ hc_inj
    rw [← Nat.card_eq_fintype_card, hcard] at hle; omega
  have hv1 : ((M.facePerm ^ 1) e).fst = e.snd := by simpa using M.facePerm_fst e
  have hv2 : ((M.facePerm ^ 2) e).fst = w := by
    set z := ((M.facePerm ^ 2) e).fst
    have hz0 : z ≠ e.fst := fun h ↦ by
      have := hc_inj (a₁ := ⟨2, by omega⟩) (a₂ := ⟨0, by omega⟩) (by simpa [z] using h)
      simp at this
    have hz1 : z ≠ e.snd := fun h ↦ by
      have h' : ((M.facePerm ^ 2) e).fst = ((M.facePerm ^ 1) e).fst := by rw [hv1]; exact h
      have := hc_inj (a₁ := ⟨2, by omega⟩) (a₂ := ⟨1, by omega⟩) h'
      simp at this
    by_contra hzw
    have h4 : 4 ≤ Fintype.card V := by
      have hc4 : ({e.fst, e.snd, w, z} : Finset V).card = 4 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [Ne.symm hzw]
        · simp [hw2.symm, Ne.symm hz1]
        · simp [e.adj.ne, hw1.symm, Ne.symm hz0]
      exact hc4 ▸ (Finset.card_le_card (Finset.subset_univ _)).trans (by rw [Finset.card_univ])
    rw [← Nat.card_eq_fintype_card, hcard] at h4; omega
  have hf_snd_ne : f.snd ≠ w := fun h ↦ f.adj.ne' (h.trans hf_fst.symm)
  have hf_cases : f.snd = e.fst ∨ f.snd = e.snd := by
    by_contra hneither; push Not at hneither
    have h4 : 4 ≤ Fintype.card V := by
      have hc4 : ({e.fst, e.snd, w, f.snd} : Finset V).card = 4 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [Ne.symm hf_snd_ne]
        · simp [hw2.symm, Ne.symm hneither.2]
        · simp [e.adj.ne, hw1.symm, Ne.symm hneither.1]
      exact hc4 ▸ (Finset.card_le_card (Finset.subset_univ _)).trans (by rw [Finset.card_univ])
    rw [← Nat.card_eq_fintype_card, hcard] at h4; omega
  rcases hf_cases with hsnd0 | hsnd1
  · left
    have hfeq : f = (M.facePerm ^ 2) e := by
      apply Dart.ext; apply Prod.ext
      · rw [hf_fst, hv2]
      · rw [hsnd0, ← M.facePerm_fst, ← Perm.mul_apply, ← pow_succ',
          show (2 + 1 : ℕ) = m by omega, hper]
    rw [hfeq]; exact ⟨2, rfl⟩
  · right
    have hfeq : f.symm = (M.facePerm ^ 1) e := by
      apply Dart.ext; apply Prod.ext
      · change f.snd = ((M.facePerm ^ 1) e).fst; rw [hsnd1, hv1]
      · change f.fst = ((M.facePerm ^ 1) e).snd
        rw [hf_fst, ← M.facePerm_fst, ← Perm.mul_apply, ← pow_succ', hv2]
    rw [hfeq]; exact ⟨1, rfl⟩

/-- Every `2`-connected near-triangulation with `≥ 4` vertices has a chordless outer vertex
distinct from both endpoints of the prescribed outer edge `d_out`. -/
theorem exists_chordless_outer_vertex.{u} :
    ∀ (n : ℕ) {V : Type u} [Finite V] {G : SimpleGraph V},
      Nat.card V = n → 4 ≤ n → G.IsVertexConnected 2 →
      ∀ (M : PlanarMap G) (d_out : G.Dart),
      (∀ d : G.Dart, ¬ M.SameFace d d_out → (M.facePerm ^ 3) d = d) →
      ∃ w : V, w ≠ d_out.fst ∧ w ≠ d_out.snd ∧ IsChordlessOuter M d_out w := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ G hcard hn4 h2 M d_out htri
    classical
    let _ := Fintype.ofFinite V
    let _ : Finite G.Dart := M.finite_dart
    by_cases hchord : ∃ e : G.Dart, onOuter M d_out e.fst ∧ onOuter M d_out e.snd ∧
        ¬ M.SameFace d_out e ∧ ¬ M.SameFace d_out e.symm
    · obtain ⟨e, ⟨b_u, hbu_sf, hbu_fst⟩, ⟨b_w, hbw_sf, hbw_fst⟩, hne1, hne2⟩ := hchord
      have hface_uw : M.SameFace b_u b_w := hbu_sf.symm.trans hbw_sf
      have hnot_e : ¬ M.SameFace b_u e := fun h ↦ hne1 (hbu_sf.trans h)
      have hnot_es : ¬ M.SameFace b_u e.symm := fun h ↦ hne2 (hbu_sf.trans h)
      obtain ⟨cs⟩ := M.splitAlongChord h2 hface_uw hbu_fst hbw_fst hnot_e hnot_es
      rcases cs.outer_mem_or d_out hbu_sf with ⟨d₁, hd₁_eq, _⟩ | ⟨d₂, hd₂_eq, _⟩
      · -- d_out lies in V₁ ⇒ recurse on V₂ with outer edge e₂
        let e₂ : (G.induce cs.V₂).Dart :=
          ⟨(⟨e.fst, cs.e_fst_mem₂⟩, ⟨e.snd, cs.e_snd_mem₂⟩), e.adj⟩
        have hd_out_V₁ : d_out.fst ∈ cs.V₁ ∧ d_out.snd ∈ cs.V₁ := by
          have h1 : d_out.fst = d₁.fst.1 := by rw [← hd₁_eq]; rfl
          have h2' : d_out.snd = d₁.snd.1 := by rw [← hd₁_eq]; rfl
          exact ⟨h1 ▸ d₁.fst.2, h2' ▸ d₁.snd.2⟩
        have hlt_V₂ : Nat.card cs.V₂ < n := by
          rw [← hcard, Nat.card_coe_set_eq, ← Set.ncard_univ]
          refine Set.ncard_lt_ncard (Set.ssubset_iff_subset_ne.mpr ⟨Set.subset_univ _, fun h ↦ ?_⟩)
            (Set.toFinite _)
          exact cs.bu_snd_mem.2 (h ▸ Set.mem_univ _)
        have htri₂ : ∀ d : (G.induce cs.V₂).Dart,
            ¬ cs.M₂.SameFace d e₂ → (cs.M₂.facePerm ^ 3) d = d := by
          intro d hnot
          obtain ⟨hnotM, hpow⟩ := cs.inner₂_pow_eq d hnot
          apply dartIncl_injective G cs.V₂
          rw [hpow 3]
          exact htri (dartIncl G cs.V₂ d) (fun h ↦ hnotM (h.trans hbu_sf))
        have hcard₂_ge3 : 3 ≤ Nat.card cs.V₂ := by
          have h3 := ((isVertexConnected_two_iff_card (G.induce cs.V₂)).mp cs.conn₂).1
          rwa [← Nat.card_eq_fintype_card] at h3
        have hlift₂ : ∀ w₂ : cs.V₂, w₂.1 ≠ e.fst → w₂.1 ≠ e.snd →
            IsChordlessOuter cs.M₂ e₂ w₂ →
            ∃ w : V, w ≠ d_out.fst ∧ w ≠ d_out.snd ∧ IsChordlessOuter M d_out w := by
          intro w₂ hw_fst hw_snd ⟨hw_out₂, hw_nc₂⟩
          have hw_notV₁ : w₂.1 ∉ cs.V₁ := fun h1 ↦ by
            have hmem : w₂.1 ∈ cs.V₁ ∩ cs.V₂ := ⟨h1, w₂.2⟩
            rw [cs.inter_eq] at hmem
            rcases hmem with h | h <;> [exact hw_fst h; exact hw_snd h]
          have hw_outM : onOuter M d_out w₂.1 := by
            rw [onOuter_congr_sameFace hbu_sf]
            exact (chordSplit_onOuter_iff₂ hface_uw hbu_fst hbw_fst cs w₂).mp hw_out₂
          refine ⟨w₂.1, fun h ↦ hw_notV₁ (h ▸ hd_out_V₁.1), fun h ↦ hw_notV₁ (h ▸ hd_out_V₁.2),
            hw_outM, fun f hf_fst hf_snd_out ↦ ?_⟩
          have hf_snd_V₂ : f.snd ∈ cs.V₂ := by
            rcases cs.adj_subset f.adj with ⟨h1, _⟩ | ⟨_, h2'⟩
            · exact absurd (hf_fst ▸ h1) hw_notV₁
            · exact h2'
          let f₂ : (G.induce cs.V₂).Dart :=
            ⟨(w₂, ⟨f.snd, hf_snd_V₂⟩), by simpa [hf_fst] using f.adj⟩
          have hf₂_incl : dartIncl G cs.V₂ f₂ = f := by
            apply Dart.ext; apply Prod.ext
            · exact hf_fst.symm
            · rfl
          have hf_snd_out₂ : onOuter cs.M₂ e₂ ⟨f.snd, hf_snd_V₂⟩ :=
            (chordSplit_onOuter_iff₂ hface_uw hbu_fst hbw_fst cs ⟨f.snd, hf_snd_V₂⟩).mpr
              ((onOuter_congr_sameFace hbu_sf f.snd).mp hf_snd_out)
          rcases hw_nc₂ f₂ rfl hf_snd_out₂ with h1 | h2'
          · left
            have hne_e2 : f₂ ≠ e₂ := fun h ↦ hw_fst (congrArg (fun d ↦ d.fst.1) h)
            have hsf :=
              (chordSplit_outer_dart_eq_or_sameFace₂ hface_uw hbw_fst cs f₂ h1).resolve_left hne_e2
            exact hf₂_incl ▸ hbu_sf.trans hsf.symm
          · right
            have hne_e2 : f₂.symm ≠ e₂ := fun h ↦ hw_snd (congrArg (fun d ↦ d.snd.1) h)
            have hsf := (chordSplit_outer_dart_eq_or_sameFace₂ hface_uw hbw_fst cs f₂.symm
              h2').resolve_left hne_e2
            have hincl_s : dartIncl G cs.V₂ f₂.symm = f.symm := by rw [← hf₂_incl]; rfl
            exact hincl_s ▸ hbu_sf.trans hsf.symm
        by_cases hcard₂_ge4 : 4 ≤ Nat.card cs.V₂
        · obtain ⟨w₂, hw_fst, hw_snd, hw_nc₂⟩ :=
            ih (Nat.card cs.V₂) hlt_V₂ rfl hcard₂_ge4 cs.conn₂ cs.M₂ e₂ htri₂
          exact hlift₂ w₂ (fun h ↦ hw_fst (Subtype.ext h)) (fun h ↦ hw_snd (Subtype.ext h)) hw_nc₂
        · let w₂ : cs.V₂ := ⟨b_w.snd, cs.bw_snd_mem.1⟩
          have hw_fst : w₂.1 ≠ e.fst := fun h ↦
            cs.bw_snd_mem.2
              (show b_w.snd ∈ cs.V₁ by change w₂.1 ∈ cs.V₁; rw [h]; exact cs.e_fst_mem₁)
          have hw_snd : w₂.1 ≠ e.snd := fun h ↦
            cs.bw_snd_mem.2
              (show b_w.snd ∈ cs.V₁ by change w₂.1 ∈ cs.V₁; rw [h]; exact cs.e_snd_mem₁)
          have hw_out₂ : onOuter cs.M₂ e₂ w₂ :=
            (chordSplit_onOuter_iff₂ hface_uw hbu_fst hbw_fst cs w₂).mpr
              ⟨M.facePerm b_w, hface_uw.trans ⟨1, by simp⟩, M.facePerm_fst b_w⟩
          exact hlift₂ w₂ hw_fst hw_snd (chordless_of_card_three cs.conn₂ (by omega) cs.M₂ e₂ w₂
            (fun h ↦ hw_fst (congrArg Subtype.val h))
            (fun h ↦ hw_snd (congrArg Subtype.val h)) hw_out₂)
      · -- d_out lies in V₂ ⇒ recurse on V₁ with outer edge e₁s
        let e₁s : (G.induce cs.V₁).Dart :=
          ⟨(⟨e.snd, cs.e_snd_mem₁⟩, ⟨e.fst, cs.e_fst_mem₁⟩), e.adj.symm⟩
        have hd_out_V₂ : d_out.fst ∈ cs.V₂ ∧ d_out.snd ∈ cs.V₂ := by
          have h1 : d_out.fst = d₂.fst.1 := by rw [← hd₂_eq]; rfl
          have h2' : d_out.snd = d₂.snd.1 := by rw [← hd₂_eq]; rfl
          exact ⟨h1 ▸ d₂.fst.2, h2' ▸ d₂.snd.2⟩
        have hlt_V₁ : Nat.card cs.V₁ < n := by
          rw [← hcard, Nat.card_coe_set_eq, ← Set.ncard_univ]
          refine Set.ncard_lt_ncard (Set.ssubset_iff_subset_ne.mpr ⟨Set.subset_univ _, fun h ↦ ?_⟩)
            (Set.toFinite _)
          exact cs.bw_snd_mem.2 (h ▸ Set.mem_univ _)
        have htri₁ : ∀ d : (G.induce cs.V₁).Dart,
            ¬ cs.M₁.SameFace d e₁s → (cs.M₁.facePerm ^ 3) d = d := by
          intro d hnot
          obtain ⟨hnotM, hpow⟩ := cs.inner₁_pow_eq d hnot
          apply dartIncl_injective G cs.V₁
          rw [hpow 3]
          exact htri (dartIncl G cs.V₁ d) (fun h ↦ hnotM (h.trans hbu_sf))
        have hcard₁_ge3 : 3 ≤ Nat.card cs.V₁ := by
          have h3 := ((isVertexConnected_two_iff_card (G.induce cs.V₁)).mp cs.conn₁).1
          rwa [← Nat.card_eq_fintype_card] at h3
        have hlift₁ : ∀ w₁ : cs.V₁, w₁.1 ≠ e.snd → w₁.1 ≠ e.fst →
            IsChordlessOuter cs.M₁ e₁s w₁ →
            ∃ w : V, w ≠ d_out.fst ∧ w ≠ d_out.snd ∧ IsChordlessOuter M d_out w := by
          intro w₁ hw_snd hw_fst ⟨hw_out₁, hw_nc₁⟩
          have hw_notV₂ : w₁.1 ∉ cs.V₂ := fun h2' ↦ by
            have hmem : w₁.1 ∈ cs.V₁ ∩ cs.V₂ := ⟨w₁.2, h2'⟩
            rw [cs.inter_eq] at hmem
            rcases hmem with h | h <;> [exact hw_fst h; exact hw_snd h]
          have hw_outM : onOuter M d_out w₁.1 := by
            rw [onOuter_congr_sameFace hbu_sf]
            exact (chordSplit_onOuter_iff₁ hface_uw hbu_fst hbw_fst cs w₁).mp hw_out₁
          refine ⟨w₁.1, fun h ↦ hw_notV₂ (h ▸ hd_out_V₂.1), fun h ↦ hw_notV₂ (h ▸ hd_out_V₂.2),
            hw_outM, fun f hf_fst hf_snd_out ↦ ?_⟩
          have hf_snd_V₁ : f.snd ∈ cs.V₁ := by
            rcases cs.adj_subset f.adj with ⟨_, h1⟩ | ⟨h2', _⟩
            · exact h1
            · exact absurd (hf_fst ▸ h2') hw_notV₂
          let f₁ : (G.induce cs.V₁).Dart :=
            ⟨(w₁, ⟨f.snd, hf_snd_V₁⟩), by simpa [hf_fst] using f.adj⟩
          have hf₁_incl : dartIncl G cs.V₁ f₁ = f := by
            apply Dart.ext; apply Prod.ext
            · exact hf_fst.symm
            · rfl
          have hf_snd_out₁ : onOuter cs.M₁ e₁s ⟨f.snd, hf_snd_V₁⟩ :=
            (chordSplit_onOuter_iff₁ hface_uw hbu_fst hbw_fst cs ⟨f.snd, hf_snd_V₁⟩).mpr
              ((onOuter_congr_sameFace hbu_sf f.snd).mp hf_snd_out)
          rcases hw_nc₁ f₁ rfl hf_snd_out₁ with h1 | h2'
          · left
            have hne_e1 : f₁ ≠ e₁s := fun h ↦ hw_snd (congrArg (fun d ↦ d.fst.1) h)
            have hsf := (chordSplit_outer_dart_eq_or_sameFace₁ hbu_fst cs f₁ h1).resolve_left hne_e1
            exact hf₁_incl ▸ hbu_sf.trans hsf.symm
          · right
            have hne_e1 : f₁.symm ≠ e₁s := fun h ↦ hw_fst (congrArg (fun d ↦ d.snd.1) h)
            have hsf := (chordSplit_outer_dart_eq_or_sameFace₁ hbu_fst cs f₁.symm h2').resolve_left
              hne_e1
            have hincl_s : dartIncl G cs.V₁ f₁.symm = f.symm := by rw [← hf₁_incl]; rfl
            exact hincl_s ▸ hbu_sf.trans hsf.symm
        by_cases hcard₁_ge4 : 4 ≤ Nat.card cs.V₁
        · obtain ⟨w₁, hw_snd, hw_fst, hw_nc₁⟩ :=
            ih (Nat.card cs.V₁) hlt_V₁ rfl hcard₁_ge4 cs.conn₁ cs.M₁ e₁s htri₁
          exact hlift₁ w₁ (fun h ↦ hw_snd (Subtype.ext h)) (fun h ↦ hw_fst (Subtype.ext h)) hw_nc₁
        · let w₁ : cs.V₁ := ⟨b_u.snd, cs.bu_snd_mem.1⟩
          have hw_fst : w₁.1 ≠ e.fst := fun h ↦
            cs.bu_snd_mem.2
              (show b_u.snd ∈ cs.V₂ by change w₁.1 ∈ cs.V₂; rw [h]; exact cs.e_fst_mem₂)
          have hw_snd : w₁.1 ≠ e.snd := fun h ↦
            cs.bu_snd_mem.2
              (show b_u.snd ∈ cs.V₂ by change w₁.1 ∈ cs.V₂; rw [h]; exact cs.e_snd_mem₂)
          have hw_out₁ : onOuter cs.M₁ e₁s w₁ :=
            (chordSplit_onOuter_iff₁ hface_uw hbu_fst hbw_fst cs w₁).mpr
              ⟨M.facePerm b_u, ⟨1, by simp⟩, M.facePerm_fst b_u⟩
          exact hlift₁ w₁ hw_snd hw_fst (chordless_of_card_three cs.conn₁ (by omega) cs.M₁ e₁s w₁
            (fun h ↦ hw_snd (congrArg Subtype.val h))
            (fun h ↦ hw_fst (congrArg Subtype.val h)) hw_out₁)
    · push Not at hchord
      obtain ⟨m, hm3, hper, _, hc_inj, _, _⟩ := M.exists_faceCycle_enum h2 d_out
      let d_prev := (M.facePerm ^ (m - 1)) d_out
      refine ⟨d_prev.fst, ?_, ?_, ⟨d_prev, ⟨((m - 1 : ℕ) : ℤ), by rw [zpow_natCast]⟩, rfl⟩,
        fun e he_fst he_snd_out ↦ ?_⟩
      · intro h0
        have := hc_inj (a₁ := ⟨m - 1, by omega⟩) (a₂ := ⟨0, by omega⟩) (by simpa [d_prev] using h0)
        simp at this; omega
      · intro h1
        have hv1 : ((M.facePerm ^ 1) d_out).fst = d_out.snd := by simpa using M.facePerm_fst d_out
        have h1' : ((M.facePerm ^ (m - 1)) d_out).fst = ((M.facePerm ^ 1) d_out).fst := by
          rw [hv1]; exact h1
        have := hc_inj (a₁ := ⟨m - 1, by omega⟩) (a₂ := ⟨1, by omega⟩) h1'
        simp at this; omega
      · by_contra hneither; push Not at hneither
        have hfst_out : onOuter M d_out e.fst := he_fst ▸
          ⟨d_prev, ⟨((m - 1 : ℕ) : ℤ), by rw [zpow_natCast]⟩, rfl⟩
        exact hneither.2 (hchord e hfst_out he_snd_out hneither.1)

end ChordlessOuter

/-! ### 2. Deleting a Chordless Outer Vertex Preserves 2-Connectivity and Updates the Contour -/

section PeelOuterVertex

variable {V : Type*}

/-- Upper outer contour list `[v₁, u_{m-1}, u_{m-2}, ..., u_2, v₂]` of length `m` for a planar
map `(M, d_out)` whose outer face cycle has length `m ≥ 3`. -/
@[expose] def upperContour {G : SimpleGraph V} (M : PlanarMap G) (d_out : G.Dart) (m : ℕ) :
    List V :=
  d_out.fst :: (List.range (m - 1)).map (fun i ↦ ((M.facePerm ^ (m - 1 - i)) d_out).fst)

/-- Explicit cons-list expansion of `upperContour`. -/
theorem upperContour_eq_cons {G : SimpleGraph V} (M : PlanarMap G) (d_out : G.Dart) (m : ℕ) :
    upperContour M d_out m =
      d_out.fst :: (List.range (m - 1)).map (fun i ↦ ((M.facePerm ^ (m - 1 - i)) d_out).fst) := rfl

theorem upperContour_length {G : SimpleGraph V} (M : PlanarMap G) (d_out : G.Dart) {m : ℕ}
    (hm : 1 ≤ m) : (upperContour M d_out m).length = m := by
  simp [upperContour]; omega

theorem upperContour_getElem_zero {G : SimpleGraph V} (M : PlanarMap G) (d_out : G.Dart) {m : ℕ}
    (hm : 1 ≤ m) : (upperContour M d_out m)[0]'(by rw [upperContour_length M d_out hm]; omega) =
      d_out.fst := rfl

theorem upperContour_getElem_succ {G : SimpleGraph V} (M : PlanarMap G) (d_out : G.Dart) {m i : ℕ}
    (hi : i + 1 < m) :
    (upperContour M d_out m)[i + 1]'(by rw [upperContour_length M d_out (by omega)]; exact hi) =
      ((M.facePerm ^ (m - 1 - i)) d_out).fst := by
  simp [upperContour, List.getElem_cons_succ]

/-- Deleting any chordless outer vertex `w` (`w ≠ d_out.fst`, `w ≠ d_out.snd`) from a `2`-connected
near-triangulation leaves a `2`-connected near-triangulation with the same outer edge `d_out'`,
and updates `upperContour` by replacing `[w]` in place with the contiguous list of `w`'s interior
neighbors (bracketed by its two outer neighbors). -/
theorem peel_chordless_outer [Finite V] {G : SimpleGraph V}
    (h2 : G.IsVertexConnected 2) (hcard4 : 4 ≤ Nat.card V)
    (M : PlanarMap G) (d_out : G.Dart)
    (htri : ∀ d : G.Dart, ¬ M.SameFace d d_out → (M.facePerm ^ 3) d = d)
    {m : ℕ} (hm3 : 3 ≤ m) (hper : (M.facePerm ^ m) d_out = d_out)
    (hc_inj : Function.Injective (fun i : Fin m ↦ ((M.facePerm ^ i.1) d_out).fst))
    (hsame : ∀ d : G.Dart, M.SameFace d_out d ↔ ∃ i : Fin m, (M.facePerm ^ i.1) d_out = d)
    {w : V} (hw1 : w ≠ d_out.fst) (hw2 : w ≠ d_out.snd) (hw_nc : IsChordlessOuter M d_out w) :
    let G' := G.induce ({w}ᶜ : Set V)
    let M' := M.deleteVertex h2 w
    let d_out' := dartLiftCompl w d_out hw1.symm hw2.symm
    G'.IsVertexConnected 2 ∧
    (∀ d : G'.Dart, ¬ M'.SameFace d d_out' → (M'.facePerm ^ 3) d = d) ∧
    ∃ (m' p q : ℕ), 3 ≤ m' ∧ (M'.facePerm ^ m') d_out' = d_out' ∧
      Function.Injective (fun i : Fin m' ↦ ((M'.facePerm ^ i.1) d_out').fst) ∧
      (∀ d : G'.Dart, M'.SameFace d_out' d ↔ ∃ i : Fin m', (M'.facePerm ^ i.1) d_out' = d) ∧
      p < q ∧ q < m' ∧
      ((upperContour M' d_out' m').map Subtype.val).take (p + 1) ++ [w] ++
        ((upperContour M' d_out' m').map Subtype.val).drop q = upperContour M d_out m ∧
      (∀ z : ({w}ᶜ : Set V), G.Adj w z.1 ↔
        ∃ r : ℕ, p ≤ r ∧ r ≤ q ∧ (upperContour M' d_out' m')[r]? = some z) := by
  classical
  let _ := Fintype.ofFinite V
  let _ : Finite G.Dart := M.finite_dart
  intro G' M' d_out'
  -- Locate w = ((M.facePerm ^ s) d_out).fst on the outer cycle, with 2 ≤ s < m
  obtain ⟨d_w, hdw_sf, hdw_fst⟩ := hw_nc.1
  obtain ⟨⟨s, hs_lt⟩, hdw_eq⟩ := (hsame d_w).mp hdw_sf
  have hs_ne0 : s ≠ 0 := by
    intro h0; subst h0; simp at hdw_eq
    exact hw1 (hdw_fst.symm.trans (congrArg (fun d : G.Dart ↦ d.fst) hdw_eq.symm))
  have hs_ne1 : s ≠ 1 := by
    intro h1; subst h1
    have hf1 : ((M.facePerm ^ 1) d_out).fst = d_out.snd := by simpa using M.facePerm_fst d_out
    exact hw2 (hdw_fst.symm.trans (by rw [← hdw_eq, hf1]))
  have hs_ge2 : 2 ≤ s := by omega
  let d_prev := (M.facePerm ^ (s - 1)) d_out
  have hfp_prev : M.facePerm d_prev = d_w := by
    rw [← hdw_eq]; dsimp only [d_prev]
    rw [← Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel (by omega)]
  have hd_prev_snd : d_prev.snd = w := by rw [← M.facePerm_fst, hfp_prev, hdw_fst]
  have hrot_dprev_symm : M.rot d_prev.symm = d_w := by
    have : M.facePerm d_prev = M.rot d_prev.symm := rfl
    rw [← this, hfp_prev]
  -- Enumerate darts leaving w in cyclic rotation order starting at d_w
  let deg := Function.minimalPeriod M.rot d_w
  have hper_pt : d_w ∈ Function.periodicPts M.rot := M.rot.injective.mem_periodicPts d_w
  have hdeg_pos : 0 < deg := Function.minimalPeriod_pos_of_mem_periodicPts hper_pt
  have hrot_per : (M.rot ^ deg) d_w = d_w := by
    rw [Perm.coe_pow]; exact Function.iterate_minimalPeriod
  have hrot_inj : ∀ i j : ℕ, i < deg → j < deg → (M.rot ^ i) d_w = (M.rot ^ j) d_w → i = j := by
    intro i j hi hj hEq
    by_contra hne
    wlog hlt : i < j generalizing i j
    · exact this j i hj hi hEq.symm (Ne.symm hne) (by omega)
    have hba : (M.rot ^ (j - i)) d_w = d_w := by
      apply (M.rot ^ i).injective
      rw [← Perm.mul_apply, ← pow_add, Nat.add_sub_of_le hlt.le]; exact hEq.symm
    have hdvd : deg ∣ j - i :=
      Function.IsPeriodicPt.minimalPeriod_dvd
        (by simpa [Function.IsPeriodicPt, Function.IsFixedPt, Perm.coe_pow] using hba)
    have hle : deg ≤ j - i := Nat.le_of_dvd (by omega) hdvd
    omega
  have hrot_fst : ∀ i : ℕ, ((M.rot ^ i) d_w).fst = w := by
    intro i; induction i with
    | zero => simpa using hdw_fst
    | succ i ih => rw [pow_succ', Perm.mul_apply, M.rot_fst, ih]
  have hrot_last : (M.rot ^ (deg - 1)) d_w = d_prev.symm := by
    apply M.rot.injective
    rw [hrot_dprev_symm, ← Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel hdeg_pos, hrot_per]
  have hdeg_ge2 : 2 ≤ deg := by
    by_contra hlt
    have hdeg1 : deg = 1 := by omega
    have hEq : d_w = d_prev.symm := by simpa [hdeg1] using hrot_last
    have hsnd_eq : d_w.snd = d_prev.fst := congrArg (fun d : G.Dart ↦ d.snd) hEq
    -- d_w.snd = ((M.facePerm ^ (s + 1)) d_out).fst and d_prev.fst = ((M.facePerm ^ (s - 1))
    -- d_out).fst
    have h1 : d_w.snd = ((M.facePerm ^ ((s + 1) % m)) d_out).fst := by
      rw [← M.facePerm_fst d_w, ← hdw_eq, ← Perm.mul_apply, ← pow_succ']
      by_cases hsm : s + 1 = m
      · rw [hsm, Nat.mod_self, hper]; rfl
      · rw [Nat.mod_eq_of_lt (by omega)]
    have h2' : ((M.facePerm ^ ((s + 1) % m)) d_out).fst = ((M.facePerm ^ (s - 1)) d_out).fst :=
      h1.symm.trans hsnd_eq
    have hfin := hc_inj (a₁ := ⟨(s + 1) % m, Nat.mod_lt _ (by omega)⟩) (a₂ := ⟨s - 1, by omega⟩)
      h2'
    have hval : (s + 1) % m = s - 1 := congrArg Fin.val hfin
    by_cases hsm : s + 1 = m
    · rw [hsm, Nat.mod_self] at hval; omega
    · rw [Nat.mod_eq_of_lt (by omega)] at hval; omega
  -- Every dart leaving w equals (M.rot ^ i) d_w for a unique i < deg
  have hrot_surj : ∀ e : G.Dart, e.fst = w → ∃ i < deg, (M.rot ^ i) d_w = e := by
    intro e he
    have hsc : M.rot.SameCycle d_w e := M.sameCycle_of_fst_eq d_w e (hdw_fst.trans he.symm)
    obtain ⟨k, hk⟩ := hsc.exists_nat_pow_eq
    refine ⟨k % deg, Nat.mod_lt k hdeg_pos, ?_⟩
    have hmod : ∀ q r : ℕ, (M.rot ^ (deg * q + r)) d_w = (M.rot ^ r) d_w := by
      intro q r; induction q with
      | zero => simp
      | succ q ih =>
        rw [show deg * (q + 1) + r = deg + (deg * q + r) by ring, pow_add, Perm.mul_apply, ih,
          ← Perm.mul_apply, ← pow_add, add_comm, pow_add, Perm.mul_apply, hrot_per]
    have := hmod (k / deg) (k % deg)
    rw [Nat.div_add_mod, hk] at this
    exact this.symm
  -- Interior faces around w: for 0 ≤ i < deg - 1, ((M.rot ^ i) d_w).symm is NOT on the outer face
  have hrot_inner : ∀ i : ℕ, i + 1 < deg → ¬ M.SameFace ((M.rot ^ i) d_w).symm d_out := by
    intro i hi hsf
    have hfp_sf : M.SameFace d_out (M.facePerm ((M.rot ^ i) d_w).symm) :=
      hsf.symm.trans ⟨1, by simp⟩
    have hfp_eq : M.facePerm ((M.rot ^ i) d_w).symm = (M.rot ^ (i + 1)) d_w := by
      rw [PlanarMap.facePerm_def, Perm.mul_apply, pow_succ', Perm.mul_apply]; rfl
    rw [hfp_eq] at hfp_sf
    have hEq := M.eq_of_sameFace_of_fst_eq h2 (hdw_sf.symm.trans hfp_sf)
      (hdw_fst.trans (hrot_fst (i + 1)).symm)
    have := hrot_inj 0 (i + 1) hdeg_pos (by omega) hEq
    omega
  -- Consecutive neighbors of w are adjacent via the opposite triangle edge c_i := M.facePerm
  -- ((M.rot ^ (i+1)) d_w)
  have hrot_tri : ∀ i : ℕ, i + 1 < deg →
      let c := M.facePerm ((M.rot ^ (i + 1)) d_w)
      c.fst = ((M.rot ^ (i + 1)) d_w).snd ∧ c.snd = ((M.rot ^ i) d_w).snd ∧
      M.facePerm c = ((M.rot ^ i) d_w).symm := by
    intro i hi
    have htri_i := htri ((M.rot ^ i) d_w).symm (hrot_inner i hi)
    have hfp1 : M.facePerm ((M.rot ^ i) d_w).symm = (M.rot ^ (i + 1)) d_w := by
      rw [PlanarMap.facePerm_def, Perm.mul_apply, pow_succ', Perm.mul_apply]; rfl
    have hfp3 : M.facePerm (M.facePerm ((M.rot ^ (i + 1)) d_w)) = ((M.rot ^ i) d_w).symm := by
      rw [← hfp1]
      simpa [show (3 : ℕ) = 2 + 1 from rfl, pow_succ', pow_two, Perm.mul_apply] using htri_i
    refine ⟨M.facePerm_fst _, ?_, hfp3⟩
    rw [← M.facePerm_fst, hfp3]; rfl
  -- Interior neighbors (0 < i < deg - 1) are NOT on the outer face (from IsChordlessOuter)
  have hrot_not_outer : ∀ i : ℕ, 0 < i → i + 1 < deg →
      ¬ onOuter M d_out ((M.rot ^ i) d_w).snd := by
    intro i hi0 hi1 hout
    rcases hw_nc.2 ((M.rot ^ i) d_w) (hrot_fst i) hout with hs1 | hs2
    · have hEq := M.eq_of_sameFace_of_fst_eq h2 (hdw_sf.symm.trans hs1)
        (hdw_fst.trans (hrot_fst i).symm)
      have := hrot_inj 0 i hdeg_pos (by omega) hEq; omega
    · exact hrot_inner i hi1 hs2.symm
  -- Distinctness of neighbors of w
  have hrot_snd_inj : ∀ i j : ℕ, i < deg → j < deg →
      ((M.rot ^ i) d_w).snd = ((M.rot ^ j) d_w).snd → i = j := by
    intro i j hi hj hEq
    apply hrot_inj i j hi hj
    apply Dart.ext; apply Prod.ext
    · rw [hrot_fst i, hrot_fst j]
    · exact hEq
  -- Step A: G' = G.induce {w}ᶜ is 2-vertex-connected!
  have hG'_conn2 : G'.IsVertexConnected 2 := by
    rw [isVertexConnected_two_iff_card]
    have hcard_compl : 3 ≤ Fintype.card ({w}ᶜ : Set V) := by
      have h1 : Fintype.card ({w}ᶜ : Set V) = Fintype.card V - 1 := by
        rw [Fintype.card_of_subtype (Finset.univ.erase w) (by simp),
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
      have hV : Fintype.card V = Nat.card V := Nat.card_eq_fintype_card.symm
      omega
    refine ⟨hcard_compl, fun z ↦ ?_⟩
    set S : Set ({w}ᶜ : Set V) := {z}ᶜ
    let liftS : ∀ u : V, u ≠ w → u ≠ z.1 → S := fun u h1 h2 ↦
      ⟨⟨u, h1⟩, fun h ↦ h2 (congrArg Subtype.val h)⟩
    -- Neighbor chain connectivity avoiding z
    have hnbr_reach : ∀ i j : ℕ, i ≤ j → j < deg →
        (∀ t : ℕ, i ≤ t → t ≤ j → ((M.rot ^ t) d_w).snd ≠ z.1) →
        ∀ (hi_w : ((M.rot ^ i) d_w).snd ≠ w) (hi_z : ((M.rot ^ i) d_w).snd ≠ z.1)
          (hj_w : ((M.rot ^ j) d_w).snd ≠ w) (hj_z : ((M.rot ^ j) d_w).snd ≠ z.1),
        (G'.induce S).Reachable (liftS _ hi_w hi_z) (liftS _ hj_w hj_z) := by
      intro i j hij hjg havoid hi_w hi_z hj_w hj_z
      induction j with
      | zero =>
        have : i = 0 := by omega
        subst this; exact .refl _
      | succ j ih =>
        by_cases hEq : i = j + 1
        · subst hEq; exact .refl _
        · have hj_w' : ((M.rot ^ j) d_w).snd ≠ w := by
            have h := ((M.rot ^ j) d_w).adj.ne'; rwa [hrot_fst j] at h
          have hj_z' : ((M.rot ^ j) d_w).snd ≠ z.1 := havoid j (by omega) (by omega)
          have hadj : G.Adj ((M.rot ^ j) d_w).snd ((M.rot ^ (j + 1)) d_w).snd := by
            have ht := hrot_tri j (by omega)
            exact (ht.1 ▸ ht.2.1 ▸ (M.facePerm ((M.rot ^ (j + 1)) d_w)).adj).symm
          exact (ih (by omega) (by omega) (fun t h1 h2 ↦ havoid t h1 (by omega))
            hj_w' hj_z').trans (SimpleGraph.Adj.reachable hadj)
    -- Outer cycle path from nbr 0 = d_w.snd to nbr (deg - 1) = d_prev.fst avoiding w (and z if z
    -- not outer)
    have houter_reach : ¬ onOuter M d_out z.1 →
        ∀ (h0w : ((M.rot ^ 0) d_w).snd ≠ w) (h0z : ((M.rot ^ 0) d_w).snd ≠ z.1)
          (hlw : ((M.rot ^ (deg - 1)) d_w).snd ≠ w) (hlz : ((M.rot ^ (deg - 1)) d_w).snd ≠ z.1),
        (G'.induce S).Reachable (liftS _ h0w h0z) (liftS _ hlw hlz) := by
      intro hz_not_out h0w h0z hlw hlz
      -- Walk along M.facePerm from M.facePerm d_w (step s+1) around to d_prev (step s-1)
      have hwalk : ∀ t : ℕ, t ≤ m - 2 →
          ∀ (htw : ((M.facePerm ^ (t + 1)) d_w).fst ≠ w)
            (htz : ((M.facePerm ^ (t + 1)) d_w).fst ≠ z.1),
          (G'.induce S).Reachable (liftS _ h0w h0z) (liftS _ htw htz) := by
        intro t ht
        induction t with
        | zero =>
          intro htw htz
          have heq : ((M.facePerm ^ 1) d_w).fst = ((M.rot ^ 0) d_w).snd := by
            simpa using M.facePerm_fst d_w
          convert (SimpleGraph.Reachable.refl (liftS _ h0w h0z)) using 1
          exact Subtype.ext (Subtype.ext heq)
        | succ t ih =>
          intro htw htz
          have hprev_out : onOuter M d_out ((M.facePerm ^ (t + 1)) d_w).fst :=
            ⟨(M.facePerm ^ (t + 1)) d_w, hdw_sf.trans ⟨((t +
              1 : ℕ) : ℤ), by rw [zpow_natCast]⟩, rfl⟩
          have hprev_z : ((M.facePerm ^ (t + 1)) d_w).fst ≠ z.1 :=
            fun h ↦ hz_not_out (h ▸ hprev_out)
          have hprev_w : ((M.facePerm ^ (t + 1)) d_w).fst ≠ w := by
            intro heq
            have hmod : (M.facePerm ^ (t + 1)) d_w = (M.facePerm ^ ((s + (t + 1)) % m)) d_out := by
              rw [← hdw_eq, ← Perm.mul_apply, ← pow_add]
              have hdiv : ∀ q r : ℕ, (M.facePerm ^ (m * q + r)) d_out = (M.facePerm ^ r) d_out := by
                intro q r; induction q with
                | zero => simp
                | succ q ihq =>
                  rw [show m * (q + 1) + r = m + (m * q + r) by ring, pow_add, Perm.mul_apply,
                    ihq, ← Perm.mul_apply, ← pow_add, add_comm, pow_add, Perm.mul_apply, hper]
              have h1 := hdiv ((t + 1 + s) / m) ((t + 1 + s) % m)
              rw [Nat.div_add_mod] at h1
              rw [h1, add_comm (t + 1) s]
            have hfin := hc_inj (a₁ := ⟨(s + (t + 1)) % m, Nat.mod_lt _ (by omega)⟩)
              (a₂ := ⟨s, hs_lt⟩) (by dsimp only; rw [← hmod, heq, ← hdw_fst, ← hdw_eq])
            have hval : (s + (t + 1)) % m = s := congrArg Fin.val hfin
            by_cases hlt : s + (t + 1) < m
            · rw [Nat.mod_eq_of_lt hlt] at hval; omega
            · rw [show (s + (t + 1)) % m = s + (t + 1) - m by
                rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]] at hval
              omega
          have hadj : G.Adj ((M.facePerm ^ (t + 1)) d_w).fst ((M.facePerm ^ (t + 2)) d_w).fst := by
            have h1 : ((M.facePerm ^ (t + 2)) d_w).fst = ((M.facePerm ^ (t + 1)) d_w).snd := by
              rw [pow_succ', Perm.mul_apply, M.facePerm_fst]
            rw [h1]; exact ((M.facePerm ^ (t + 1)) d_w).adj
          exact (ih (by omega) hprev_w hprev_z).trans (SimpleGraph.Adj.reachable hadj)
      have hend : ((M.facePerm ^ (m - 1)) d_w).fst = ((M.rot ^ (deg - 1)) d_w).snd := by
        rw [hrot_last]
        have h1 : (M.facePerm ^ (m - 1)) d_w = d_prev := by
          apply M.facePerm.injective
          rw [hfp_prev, ← Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel (by omega),
            ← hdw_eq, ← Perm.mul_apply, ← pow_add, add_comm m s, pow_add, Perm.mul_apply, hper]
        rw [h1]; rfl
      have hres := hwalk (m - 2) le_rfl (by rw [show m - 2 + 1 = m - 1 by omega, hend]; exact hlw)
        (by rw [show m - 2 + 1 = m - 1 by omega, hend]; exact hlz)
      convert hres using 1
      refine Subtype.ext (Subtype.ext ?_)
      change ((M.rot ^ (deg - 1)) d_w).snd = ((M.facePerm ^ (m - 2 + 1)) d_w).fst
      rw [show m - 2 + 1 = m - 1 by omega, hend]
    -- Any two neighbors of w in S are reachable in G'.induce S
    have hall_nbrs : ∀ a b : S, G.Adj w a.1.1 → G.Adj w b.1.1 → (G'.induce S).Reachable a b := by
      intro a b ha hb
      obtain ⟨ia, hia, hia_eq⟩ := hrot_surj ⟨(w, a.1.1), ha⟩ rfl
      obtain ⟨ib, hib, hib_eq⟩ := hrot_surj ⟨(w, b.1.1), hb⟩ rfl
      have hia_snd : ((M.rot ^ ia) d_w).snd = a.1.1 := congrArg (fun d : G.Dart ↦ d.snd) hia_eq
      have hib_snd : ((M.rot ^ ib) d_w).snd = b.1.1 := congrArg (fun d : G.Dart ↦ d.snd) hib_eq
      wlog hle : ia ≤ ib generalizing a b ia ib
      · exact (this b a hb ha ib hib hib_eq ia hia hia_eq hib_snd hia_snd (by omega)).symm
      by_cases hno_z : ∀ t : ℕ, ia ≤ t → t ≤ ib → ((M.rot ^ t) d_w).snd ≠ z.1
      · have hr := hnbr_reach ia ib hle hib hno_z (hia_snd ▸ a.1.2)
          (hia_snd ▸ fun h ↦ a.2 (Subtype.ext h)) (hib_snd ▸ b.1.2)
          (hib_snd ▸ fun h ↦ b.2 (Subtype.ext h))
        convert hr using 1 <;> exact Subtype.ext (Subtype.ext (by symm; assumption))
      · push Not at hno_z
        obtain ⟨tz, htz1, htz2, htz_eq⟩ := hno_z
        have htz_ne_a : tz ≠ ia := fun h ↦ a.2 (Subtype.ext (by rw [← hia_snd, ← h, htz_eq]))
        have htz_ne_b : tz ≠ ib := fun h ↦ b.2 (Subtype.ext (by rw [← hib_snd, ← h, htz_eq]))
        have htz_inner : 0 < tz ∧ tz + 1 < deg := by omega
        have hz_not_out : ¬ onOuter M d_out z.1 :=
          htz_eq ▸ hrot_not_outer tz htz_inner.1 htz_inner.2
        have h0_w : ((M.rot ^ 0) d_w).snd ≠ w := by
          have h := ((M.rot ^ 0) d_w).adj.ne'; rwa [hrot_fst 0] at h
        have h0_z : ((M.rot ^ 0) d_w).snd ≠ z.1 := fun h ↦ by
          have := hrot_snd_inj 0 tz hdeg_pos (by omega) (h.trans htz_eq.symm); omega
        have hl_w : ((M.rot ^ (deg - 1)) d_w).snd ≠ w := by
          have h := ((M.rot ^ (deg - 1)) d_w).adj.ne'; rwa [hrot_fst (deg - 1)] at h
        have hl_z : ((M.rot ^ (deg - 1)) d_w).snd ≠ z.1 := fun h ↦ by
          have := hrot_snd_inj (deg - 1) tz (by omega) (by omega) (h.trans htz_eq.symm); omega
        have h1 := hnbr_reach 0 ia (Nat.zero_le _) hia (fun t _ ht2 heq ↦ by
          have := hrot_snd_inj t tz (by omega) (by omega) (heq.trans htz_eq.symm); omega)
          h0_w h0_z (hia_snd ▸ a.1.2) (hia_snd ▸ fun h ↦ a.2 (Subtype.ext h))
        have h2' := houter_reach hz_not_out h0_w h0_z hl_w hl_z
        have h3 := hnbr_reach ib (deg - 1) (by omega) (by omega) (fun t ht1 _ heq ↦ by
          have := hrot_snd_inj t tz (by omega) (by omega) (heq.trans htz_eq.symm); omega)
          (hib_snd ▸ b.1.2) (hib_snd ▸ fun h ↦ b.2 (Subtype.ext h)) hl_w hl_z
        have hfinal := (h1.symm.trans h2').trans h3.symm
        convert hfinal using 1 <;> exact Subtype.ext (Subtype.ext (by symm; assumption))
    -- Lift connectivity of G - z to (G - w) - z by detouring around w
    have hGz_conn : (G.induce ({z.1}ᶜ : Set V)).Connected :=
      ((isVertexConnected_two_iff_card G).mp h2).2 z.1
    have : Nonempty S := by
      have hcardS : 0 < Fintype.card S := by
        rw [Fintype.card_of_subtype (Finset.univ.erase z) (by simp [S]),
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]; omega
      exact Fintype.card_pos_iff.mp hcardS
    refine ⟨fun a b ↦ ?_⟩
    obtain ⟨p⟩ := hGz_conn ⟨a.1.1, fun h ↦ a.2 (Subtype.ext h)⟩ ⟨b.1.1, fun h ↦ b.2 (Subtype.ext h)⟩
    have hdetour : ∀ (k : ℕ) {u v : ({z.1}ᶜ : Set V)} (q : (G.induce ({z.1}ᶜ : Set V)).Walk u v),
        q.length ≤ k → ∀ (hu : u.1 ≠ w) (hv : v.1 ≠ w),
        (G'.induce S).Reachable (liftS u.1 hu u.2) (liftS v.1 hv v.2) := by
      intro k; induction k with
      | zero =>
        intro u v q hlen _ _; cases q with
        | nil => exact .refl _
        | cons _ _ => simp at hlen
      | succ k ih =>
        intro u v q hlen hu hv; cases q with
        | nil => exact .refl _
        | @cons u x v hux q' =>
          by_cases hxw : x.1 = w
          · cases q' with
            | nil => exact absurd hxw hv
            | @cons x y v hxy q'' =>
              have hyw : y.1 ≠ w := fun h ↦ hxy.ne (Subtype.ext (hxw.trans h.symm))
              have hadj1 : G.Adj w u.1 := Eq.subst (motive := fun t ↦ G.Adj t u.1) hxw hux.symm
              have hadj2 : G.Adj w y.1 := Eq.subst (motive := fun t ↦ G.Adj t y.1) hxw hxy
              have hstep := hall_nbrs (liftS u.1 hu u.2) (liftS y.1 hyw y.2) hadj1 hadj2
              exact hstep.trans (ih q'' (by simp at hlen; omega) hyw hv)
          · have huxS : (G'.induce S).Adj (liftS u.1 hu u.2) (liftS x.1 hxw x.2) := hux
            exact huxS.reachable.trans (ih q' (by simp at hlen; omega) hxw hv)
    exact hdetour p.length p le_rfl a.1.2 b.1.2
  -- Step B: Interior faces of M' remain triangles (using deleteVertex_outer_char on M.facePerm
  -- d_w!)
  have hM'_tri : ∀ d : G'.Dart, ¬ M'.SameFace d d_out' → (M'.facePerm ^ 3) d = d := by
    intro d hnot
    have hchar := deleteVertex_outer_char h2 M (M.facePerm d_w)
      (fun e hne ↦ htri e (fun hsf ↦ hne (hsf.trans (hdw_sf.trans ⟨1, by simp⟩))))
    dsimp only at hchar
    have hdprev_w : M.facePerm⁻¹ (M.facePerm d_w) = d_w := Equiv.symm_apply_apply M.facePerm d_w
    have hw_eq : (M.facePerm⁻¹ (M.facePerm d_w)).fst = w := by rw [hdprev_w, hdw_fst]
    -- Show d_out' is on the same merged face as dartLiftCompl w (M.facePerm d_w)
    have hsf_out_w : M'.SameFace (dartLiftCompl w (M.facePerm d_w)
        (M.facePerm_disjoint_of_fst_eq h2 hdw_fst).1 (M.facePerm_disjoint_of_fst_eq h2 hdw_fst).2)
        d_out' := by
      refine (M.deleteVertex_mem_merged_iff h2 hdw_fst d_out').mpr ⟨d_w, hdw_fst, ?_⟩
      change M.SameFace d_out d_w; exact hdw_sf
    have hnot_merged : ∀ e' : G.Dart, M.SameFace (dartInclCompl w d) e' → e'.fst ≠ w := by
      intro e' hsf he'
      have h1 : M'.SameFace (dartLiftCompl w (M.facePerm d_w)
          (M.facePerm_disjoint_of_fst_eq h2 hdw_fst).1 (M.facePerm_disjoint_of_fst_eq h2 hdw_fst).2)
          d := (M.deleteVertex_mem_merged_iff h2 hdw_fst d).mpr ⟨e', he', hsf⟩
      exact hnot (h1.symm.trans hsf_out_w)
    have hnot_outM : ¬ M.SameFace (dartInclCompl w d) d_out := fun hsf ↦
      hnot_merged d_w (hsf.trans hdw_sf) hdw_fst
    apply dartInclCompl_injective w
    rw [M.deleteVertex_pow_facePerm_of_not_incident h2 hnot_merged 3]
    exact htri (dartInclCompl w d) hnot_outM
  -- Step C: Exact outer-face cycle of (M', d_out') of length m' = m + deg - 3!
  let m' := m + deg - 3
  have hm'2 : 2 ≤ m' := by omega
  -- Define the exact orbit dart sequence f_dart : ℕ → G.Dart (for t < m')
  let f_dart (t : ℕ) : G.Dart :=
    if t < s - 1 then (M.facePerm ^ t) d_out
    else if t < s + deg - 2 then M.facePerm ((M.rot ^ (deg - 1 - (t - (s - 1)))) d_w)
    else (M.facePerm ^ (t - deg + 3)) d_out
  have hf_not_w : ∀ t < m', (f_dart t).fst ≠ w ∧ (f_dart t).snd ≠ w := by
    intro t ht
    dsimp only [f_dart]
    split_ifs with h1 h2'
    · have hne1 : ((M.facePerm ^ t) d_out).fst ≠ w := fun heq ↦ by
        have hfin := hc_inj (a₁ := ⟨t, by omega⟩) (a₂ := ⟨s, hs_lt⟩)
          (by dsimp only; rw [heq, ← hdw_fst, ← hdw_eq])
        simp at hfin; omega
      have hne2 : ((M.facePerm ^ t) d_out).snd ≠ w := fun heq ↦ by
        have hsnd : ((M.facePerm ^ t) d_out).snd = ((M.facePerm ^ (t + 1)) d_out).fst := by
          rw [pow_succ', Perm.mul_apply, M.facePerm_fst]
        rw [hsnd] at heq
        have hfin := hc_inj (a₁ := ⟨t + 1, by omega⟩) (a₂ := ⟨s, hs_lt⟩)
          (by dsimp only; rw [heq, ← hdw_fst, ← hdw_eq])
        simp at hfin; omega
      exact ⟨hne1, hne2⟩
    · set j := deg - 2 - (t - (s - 1))
      have hj_lt : j + 1 < deg := by omega
      have hidx : deg - 1 - (t - (s - 1)) = j + 1 := by omega
      rw [hidx]
      have htr := hrot_tri j hj_lt
      constructor
      · rw [htr.1]; have h := ((M.rot ^ (j + 1)) d_w).adj.ne'; rwa [hrot_fst (j + 1)] at h
      · rw [htr.2.1]; have h := ((M.rot ^ j) d_w).adj.ne'; rwa [hrot_fst j] at h
    · have hidx_lo : s + 1 ≤ t - deg + 3 := by omega
      have hidx_hi : t - deg + 3 < m := by omega
      have hne1 : ((M.facePerm ^ (t - deg + 3)) d_out).fst ≠ w := fun heq ↦ by
        have hfin := hc_inj (a₁ := ⟨t - deg + 3, hidx_hi⟩) (a₂ := ⟨s, hs_lt⟩)
          (by dsimp only; rw [heq, ← hdw_fst, ← hdw_eq])
        simp at hfin; omega
      have hne2 : ((M.facePerm ^ (t - deg + 3)) d_out).snd ≠ w := fun heq ↦ by
        have hsnd : ((M.facePerm ^ (t - deg + 3)) d_out).snd =
            ((M.facePerm ^ ((t - deg + 3 + 1) % m)) d_out).fst := by
          rw [← M.facePerm_fst, ← Perm.mul_apply, ← pow_succ']
          by_cases htop : t - deg + 3 + 1 = m
          · rw [htop, Nat.mod_self, hper]; rfl
          · rw [Nat.mod_eq_of_lt (by omega)]
        rw [hsnd] at heq
        have hfin := hc_inj (a₁ := ⟨(t - deg + 3 + 1) % m, Nat.mod_lt _ (by omega)⟩)
          (a₂ := ⟨s, hs_lt⟩) (by dsimp only; rw [heq, ← hdw_fst, ← hdw_eq])
        have hval : (t - deg + 3 + 1) % m = s := congrArg Fin.val hfin
        by_cases htop : t - deg + 3 + 1 = m
        · rw [htop, Nat.mod_self] at hval; omega
        · rw [Nat.mod_eq_of_lt (by omega)] at hval; omega
      exact ⟨hne1, hne2⟩
  -- Prove the orbit formula by induction on t ≤ m'
  have horbit : ∀ t (ht : t ≤ m'),
      dartInclCompl w ((M'.facePerm ^ t) d_out') =
        if h : t < m' then f_dart t else d_out := by
    intro t
    induction t with
    | zero =>
      intro _
      simp [f_dart, show 0 < m' by omega, show 0 < s - 1 by omega, d_out']
    | succ t ih =>
      intro htm'
      have ht_lt : t < m' := by omega
      have ih_t := ih (by omega)
      simp only [ht_lt, ↓reduceDIte] at ih_t
      rw [pow_succ', Perm.mul_apply]
      set cur := (M'.facePerm ^ t) d_out'
      have hcur_eq : dartInclCompl w cur = f_dart t := ih_t
      -- Case split on the regime of t
      by_cases h1 : t + 1 < s - 1
      · -- Both t and t + 1 in left outer arc
        have hnotw : (M.facePerm (dartInclCompl w cur)).snd ≠ w := by
          rw [hcur_eq]; dsimp only [f_dart]
          simp only [show t < s - 1 by omega, ↓reduceIte]
          rw [← Perm.mul_apply, ← pow_succ']
          have h := (hf_not_w (t + 1) (by omega)).2
          dsimp only [f_dart] at h; simpa only [h1, ↓reduceIte] using h
        rw [M.deleteVertex_facePerm_of_snd_ne h2 hnotw, hcur_eq]
        simp only [show t + 1 < m' by omega, ↓reduceDIte]
        dsimp only [f_dart]
        simp only [show t < s - 1 by omega, h1, ↓reduceIte, ← Perm.mul_apply, ← pow_succ']
      · by_cases h2' : t + 1 = s - 1
        · -- Transition from (s - 2)-th dart into the first triangle opposite edge!
          have hsnd_w : (M.facePerm (dartInclCompl w cur)).snd = w := by
            rw [hcur_eq]; dsimp only [f_dart]
            simp only [show t < s - 1 by omega, ↓reduceIte]
            rw [← Perm.mul_apply, ← pow_succ', show t + 1 = s - 1 from h2']
            exact hd_prev_snd
          rw [M.deleteVertex_facePerm_of_snd_eq h2 hsnd_w, hcur_eq]
          simp only [show t + 1 < m' by omega, ↓reduceDIte]
          dsimp only [f_dart]
          rw [show t + 1 = s - 1 from h2']
          simp only [show t < s - 1 by omega, lt_irrefl, show s - 1 < s + deg - 2 by omega,
            ↓reduceIte, Nat.sub_self, Nat.sub_zero]
          rw [hrot_last, ← Perm.mul_apply, ← pow_succ', show t + 1 = s - 1 from h2']
        · by_cases h3 : t + 1 < s + deg - 2
          · -- Step along the triangle fan around w
            set j := deg - 2 - (t - (s - 1))
            have hj_lt : j + 1 < deg := by omega
            have hidx : deg - 1 - (t - (s - 1)) = j + 1 := by omega
            have hfp_cur : M.facePerm (dartInclCompl w cur) = ((M.rot ^ j) d_w).symm := by
              rw [hcur_eq]; dsimp only [f_dart]
              simp only [show ¬ (t < s - 1) by omega, show t < s + deg - 2 by omega, ↓reduceIte,
                hidx]
              exact (hrot_tri j hj_lt).2.2
            have hsnd_w : (M.facePerm (dartInclCompl w cur)).snd = w := by
              rw [hfp_cur]; exact hrot_fst j
            rw [M.deleteVertex_facePerm_of_snd_eq h2 hsnd_w, hfp_cur]
            simp only [show t + 1 < m' by omega, ↓reduceDIte]
            dsimp only [f_dart]
            simp only [show ¬ (t + 1 < s - 1) by omega, h3, ↓reduceIte]
            have hidx' : deg - 1 - (t + 1 - (s - 1)) = j := by omega
            rw [hidx']; rfl
          · by_cases h4 : t + 1 = s + deg - 2
            · -- Exit the triangle fan back onto the right outer arc!
              have hidx : deg - 1 - (t - (s - 1)) = 1 := by omega
              have hfp_cur : M.facePerm (dartInclCompl w cur) = d_w.symm := by
                rw [hcur_eq]; dsimp only [f_dart]
                simp only [show ¬ (t < s - 1) by omega, show t < s + deg - 2 by omega, ↓reduceIte,
                  hidx]
                simpa using (hrot_tri 0 (by omega)).2.2
              have hsnd_w : (M.facePerm (dartInclCompl w cur)).snd = w := by
                rw [hfp_cur]; exact hdw_fst
              rw [M.deleteVertex_facePerm_of_snd_eq h2 hsnd_w, hfp_cur]
              change M.facePerm d_w = if h : t + 1 < m' then f_dart (t + 1) else d_out
              by_cases htm_lt : t + 1 < m'
              · simp only [htm_lt, ↓reduceDIte]
                dsimp only [f_dart]
                simp only [show ¬ (t + 1 < s - 1) by omega, show ¬ (t + 1 < s + deg - 2) by omega,
                  ↓reduceIte]
                have hidx2 : t + 1 - deg + 3 = s + 1 := by omega
                rw [hidx2, pow_succ', Perm.mul_apply, hdw_eq]
              · simp only [htm_lt, ↓reduceDIte]
                have hsm : s + 1 = m := by omega
                rw [← hdw_eq, ← Perm.mul_apply, ← pow_succ', hsm, hper]
            · -- Continue along the right outer arc back to d_out
              have ht_ge : s + deg - 2 ≤ t := by omega
              have hcur_f : dartInclCompl w cur = (M.facePerm ^ (t - deg + 3)) d_out := by
                rw [hcur_eq]; dsimp only [f_dart]
                simp only [show ¬ (t < s - 1) by omega, show ¬ (t < s + deg - 2) by omega,
                  ↓reduceIte]
              have hfp_eq : M.facePerm (dartInclCompl w cur) =
                  (M.facePerm ^ (t - deg + 3 + 1)) d_out := by
                rw [hcur_f, ← Perm.mul_apply, ← pow_succ']
              by_cases htm_lt : t + 1 < m'
              · have hnotw : (M.facePerm (dartInclCompl w cur)).snd ≠ w := by
                  rw [hfp_eq]
                  have h := (hf_not_w (t + 1) htm_lt).2
                  dsimp only [f_dart] at h
                  simp only [show ¬ (t + 1 < s - 1) by omega,
                    show ¬ (t + 1 < s + deg - 2) by omega, ↓reduceIte,
                    show t + 1 - deg + 3 = t - deg + 3 + 1 by omega] at h
                  exact h
                rw [M.deleteVertex_facePerm_of_snd_ne h2 hnotw, hfp_eq]
                simp only [htm_lt, ↓reduceDIte]
                dsimp only [f_dart]
                simp only [show ¬ (t + 1 < s - 1) by omega, show ¬ (t + 1 < s + deg - 2) by omega,
                  ↓reduceIte, show t + 1 - deg + 3 = t - deg + 3 + 1 by omega]
              · have hm_eq : t - deg + 3 + 1 = m := by omega
                have hnotw : (M.facePerm (dartInclCompl w cur)).snd ≠ w := by
                  rw [hfp_eq, hm_eq, hper]; exact hw2.symm
                rw [M.deleteVertex_facePerm_of_snd_ne h2 hnotw, hfp_eq, hm_eq, hper]
                simp only [htm_lt, ↓reduceDIte]
  have hper' : (M'.facePerm ^ m') d_out' = d_out' := by
    apply dartInclCompl_injective w
    have h := horbit m' le_rfl
    simp only [lt_irrefl m', ↓reduceDIte] at h
    simpa [d_out'] using h
  have hm'3 : 3 ≤ m' := by
    obtain ⟨k, hk3, _, hkinj, _, _, _⟩ := M'.exists_faceCycle_enum hG'_conn2 d_out'
    by_contra hm'
    have hm'eq : m' = 2 := by omega
    have h02 := hkinj 0 2 (by omega) (by omega) (by simpa [hm'eq] using hper'.symm)
    omega
  -- Compute vertex coordinates of ((M'.facePerm ^ t) d_out').fst.1 for t < m'
  have horbit_fst : ∀ t (ht : t < m'), (((M'.facePerm ^ t) d_out').fst).1 = (f_dart t).fst := by
    intro t ht
    have h := horbit t ht.le
    simp only [ht, ↓reduceDIte] at h
    exact congrArg (fun d : G.Dart ↦ d.fst) h
  -- Injectivity of the m' vertices around the new outer cycle
  have hc_inj' : Function.Injective (fun i : Fin m' ↦ ((M'.facePerm ^ i.1) d_out').fst) := by
    intro ⟨a, ha⟩ ⟨b, hb⟩ hEq
    have hval : (f_dart a).fst = (f_dart b).fst := by
      rw [← horbit_fst a ha, ← horbit_fst b hb]; exact congrArg Subtype.val hEq
    -- Classify each vertex into either an old outer vertex or an interior neighbor of w!
    have hclass : ∀ t (ht : t < m'),
        (∃ k < m, (f_dart t).fst = ((M.facePerm ^ k) d_out).fst ∧
          ((t < s - 1 ∧ k = t) ∨ (t = s - 1 ∧ k = s - 1) ∨
            (s + deg - 2 ≤ t ∧ k = t - deg + 3))) ∨
        (s ≤ t ∧ t < s + deg - 2 ∧
          (f_dart t).fst = ((M.rot ^ (deg - 1 - (t - (s - 1)))) d_w).snd ∧
          ¬ onOuter M d_out (f_dart t).fst) := by
      intro t ht; dsimp only [f_dart]; split_ifs with h1 h2'
      · exact Or.inl ⟨t, by omega, rfl, Or.inl ⟨h1, rfl⟩⟩
      · by_cases ht_eq : t = s - 1
        · exact Or.inl ⟨s - 1, by omega, by
            rw [ht_eq, Nat.sub_self, Nat.sub_zero, hrot_last, M.facePerm_fst]; rfl,
            Or.inr (Or.inl ⟨ht_eq, rfl⟩)⟩
        · exact Or.inr ⟨by omega, h2', M.facePerm_fst _, by
            rw [M.facePerm_fst]; exact hrot_not_outer _ (by omega) (by omega)⟩
      · exact Or.inl ⟨t - deg + 3, by omega, rfl, Or.inr (Or.inr ⟨by omega, rfl⟩)⟩
    have hout_of : ∀ k < m, onOuter M d_out ((M.facePerm ^ k) d_out).fst := fun k _ ↦
      ⟨(M.facePerm ^ k) d_out, ⟨(k : ℤ), by rw [zpow_natCast]⟩, rfl⟩
    rcases hclass a ha with ⟨ka, hka, hfa, hta⟩ | ⟨ha1, ha2, hfa, hnot_a⟩ <;>
      rcases hclass b hb with ⟨kb, hkb, hfb, htb⟩ | ⟨hb1, hb2, hfb, hnot_b⟩
    · have hk_eq : ka = kb := congrArg Fin.val (hc_inj (a₁ := ⟨ka, hka⟩) (a₂ := ⟨kb, hkb⟩)
        (by dsimp only; rw [← hfa, ← hfb, hval]))
      rcases hta with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> rcases htb with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;>
        exact Fin.ext (by dsimp; omega)
    · exact absurd (hval ▸ hfa ▸ hout_of ka hka) hnot_b
    · exact absurd (hval.symm ▸ hfb ▸ hout_of kb hkb) hnot_a
    · have heq := hrot_snd_inj (deg - 1 - (a - (s - 1))) (deg - 1 - (b - (s - 1)))
        (by omega) (by omega) (by rw [← hfa, ← hfb, hval])
      exact Fin.ext (by dsimp; omega)
  have hsame' : ∀ d : G'.Dart, M'.SameFace d_out' d ↔
    ∃ i : Fin m', (M'.facePerm ^ i.1) d_out' = d := by
    intro d
    constructor
    · intro hsf
      obtain ⟨k, hk⟩ := hsf.exists_nat_pow_eq
      refine ⟨⟨k % m', Nat.mod_lt k (by omega)⟩, ?_⟩
      have hmod : ∀ q r : ℕ, (M'.facePerm ^ (m' * q + r)) d_out' = (M'.facePerm ^ r) d_out' := by
        intro q r; induction q with
        | zero => simp
        | succ q ihq =>
          rw [show m' * (q + 1) + r = m' + (m' * q + r) by ring, pow_add, Perm.mul_apply,
            ihq, ← Perm.mul_apply, ← pow_add, add_comm, pow_add, Perm.mul_apply, hper']
      have := hmod (k / m') (k % m')
      rw [Nat.div_add_mod, hk] at this
      exact this.symm
    · rintro ⟨i, rfl⟩; exact ⟨(i.1 : ℤ), by rw [zpow_natCast]⟩
  -- Step D: Exact upperContour splice identity and neighborhood slice characterization!
  let p := m - 1 - s
  let q := m - 1 - s + (deg - 1)
  have hm'_def : m' = m + deg - 3 := rfl
  have hp_def : p = m - 1 - s := rfl
  have hq_def : q = m - 1 - s + (deg - 1) := rfl
  refine ⟨hG'_conn2, hM'_tri, m', p, q, hm'3, hper', hc_inj', hsame', by omega, by omega, ?_, ?_⟩
  · apply List.ext_getElem
    · have h1 := upperContour_length M' d_out' (m := m') (by omega)
      have h2 := upperContour_length M d_out (m := m) (by omega)
      simp only [List.length_append, List.length_take, List.length_map, List.length_singleton,
        List.length_drop, h1, h2]
      omega
    · intro i hi1 hi2
      have hi_lt : i < m := by rwa [upperContour_length M d_out (m := m) (by omega)] at hi2
      have hlen_uc' : ((upperContour M' d_out' m').map Subtype.val).length = m' := by
        rw [List.length_map, upperContour_length M' d_out' (m := m') (by omega)]
      have hlen_take : (((upperContour M' d_out' m').map Subtype.val).take (p + 1)).length =
          p + 1 := by
        rw [List.length_take, hlen_uc']; omega
      have hlen_pre : (((upperContour M' d_out' m').map Subtype.val).take (p + 1) ++ [w]).length =
          p + 2 := by
        rw [List.length_append, List.length_singleton, hlen_take]
      by_cases hi0 : i = 0
      · subst hi0
        rw [List.getElem_append_left (by rw [hlen_pre]; omega),
          List.getElem_append_left (by rw [hlen_take]; omega), List.getElem_take,
          List.getElem_map, upperContour_getElem_zero M' d_out' (by omega),
          upperContour_getElem_zero M d_out (by omega)]
        rfl
      · by_cases hi_left : i ≤ p
        · rw [List.getElem_append_left (by rw [hlen_pre]; omega),
            List.getElem_append_left (by rw [hlen_take]; omega), List.getElem_take,
            List.getElem_map]
          obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
          rw [upperContour_getElem_succ M' d_out' (by omega),
            upperContour_getElem_succ M d_out (by omega),
            horbit_fst (m' - 1 - j) (by omega)]
          dsimp only [f_dart]
          simp only [show ¬ (m' - 1 - j < s - 1) by omega,
            show ¬ (m' - 1 - j < s + deg - 2) by omega, ↓reduceIte,
            show m' - 1 - j - deg + 3 = m - 1 - j by omega]
        · by_cases hi_mid : i = p + 1
          · subst hi_mid
            rw [List.getElem_append_left (by rw [hlen_pre]; omega),
              List.getElem_append_right (by rw [hlen_take])]
            simp only [hlen_take, Nat.sub_self, List.getElem_singleton]
            rw [upperContour_getElem_succ M d_out (by omega),
              show m - 1 - p = s by omega, hdw_eq, hdw_fst]
          · rw [List.getElem_append_right (by rw [hlen_pre]; omega),
              List.getElem_drop, List.getElem_map]
            simp only [hlen_pre]
            obtain ⟨t, rfl⟩ : ∃ t, i = t + 1 := ⟨i - 1, by omega⟩
            have hlen_raw' : (upperContour M' d_out' m').length = m' :=
              upperContour_length M' d_out' (m := m') (by omega)
            have hgl : (upperContour M' d_out' m')[q + (t + 1 - (p + 2))]'(by omega) =
                (upperContour M' d_out' m')[(t + deg - 3) + 1]'(by omega) := by congr 1; omega
            rw [hgl, upperContour_getElem_succ M' d_out' (by omega),
              upperContour_getElem_succ M d_out (by omega),
              horbit_fst (m' - 1 - (t + deg - 3)) (by omega)]
            dsimp only [f_dart]
            have hidx_eq : m' - 1 - (t + deg - 3) = m - 1 - t := by omega
            rw [hidx_eq]
            by_cases hlast : m - 1 - t < s - 1
            · simp only [hlast, ↓reduceIte]
            · have heq_s1 : m - 1 - t = s - 1 := by omega
              rw [heq_s1]
              simp only [lt_irrefl, show s - 1 < s + deg - 2 by omega, ↓reduceIte,
                Nat.sub_self, Nat.sub_zero, hrot_last, M.facePerm_fst]; rfl
  · -- Prove neighborhood characterization: G.Adj w z.1 ↔ ∃ r ∈ [p, q], upperContour'[r]? = some z
    intro z
    have hlen' : (upperContour M' d_out' m').length = m' :=
      upperContour_length M' d_out' (by omega)
    have hget_match : ∀ r (hr1 : p ≤ r) (hr2 : r ≤ q),
        ((upperContour M' d_out' m')[r]'(by omega)).1 = ((M.rot ^ (r - p)) d_w).snd := by
      intro r hr1 hr2
      cases r with
      | zero =>
        have hj0 : 0 - p = 0 := by omega
        rw [upperContour_getElem_zero M' d_out' (by omega), hj0, pow_zero, Perm.one_apply]
        change d_out.fst = d_w.snd
        rw [← M.facePerm_fst d_w, ← hdw_eq, ← Perm.mul_apply, ← pow_succ',
          show s + 1 = m by omega, hper]
      | succ t =>
        set j := t + 1 - p
        rw [upperContour_getElem_succ M' d_out' (by omega),
          horbit_fst (m' - 1 - t) (by omega)]
        dsimp only [f_dart]
        by_cases hj0 : j = 0
        · simp only [show ¬ (m' - 1 - t < s - 1) by omega,
            show ¬ (m' - 1 - t < s + deg - 2) by omega, ↓reduceIte]
          rw [show m' - 1 - t - deg + 3 = s + 1 by omega, hj0, pow_zero, Perm.one_apply,
            ← M.facePerm_fst d_w, ← hdw_eq, ← Perm.mul_apply, ← pow_succ']
        · simp only [show ¬ (m' - 1 - t < s - 1) by omega,
            show m' - 1 - t < s + deg - 2 by omega, ↓reduceIte, M.facePerm_fst,
            show deg - 1 - (m' - 1 - t - (s - 1)) = j by omega]
    constructor
    · intro hadj
      obtain ⟨j, hj, hj_eq⟩ := hrot_surj ⟨(w, z.1), hadj⟩ rfl
      have hjsnd : ((M.rot ^ j) d_w).snd = z.1 := congrArg (fun d : G.Dart ↦ d.snd) hj_eq
      refine ⟨p + j, by omega, by omega, ?_⟩
      rw [List.getElem?_eq_getElem (by omega)]
      congr 1; apply Subtype.ext
      rw [hget_match (p + j) (by omega) (by omega), Nat.add_sub_cancel_left, hjsnd]
    · rintro ⟨r, hr1, hr2, hget⟩
      rw [List.getElem?_eq_getElem (by omega)] at hget
      have hz_eq : z.1 = ((upperContour M' d_out' m')[r]'(by omega)).1 :=
        congrArg Subtype.val (Option.some.inj hget).symm
      rw [hz_eq, hget_match r hr1 hr2]
      have hadj := ((M.rot ^ (r - p)) d_w).adj
      rwa [hrot_fst (r - p)] at hadj

end PeelOuterVertex

end Papers.arxiv_2410_12083
