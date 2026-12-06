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

public import Papers.arxiv_2410_12083.OnePlanarBekos

import PaperLib.Combinatorics.StructuralDecomposition.PlanarMapChord
import PaperLib.Combinatorics.StructuralDecomposition.PlanarMapSurgery
import PaperLib.Combinatorics.StructuralDecomposition.PlanarMapSplit

/-!
# Augmentation and Chord-Split Decomposition for 1-Planar Maps

Develops the exhaustive 5-case inductive decomposition (`onePlanarMap_cases`) on a `2`-connected
1-planar map `K : OnePlanarMap V X` with a distinguished real outer edge `(u_out, v_out)` and
`3 ≤ Nat.card V`, used to construct recursive collared RAC cubic Bézier drawings:

1. **Base case (`|V| = 3`)**: `X` is empty (`K` is a subgraph of `K₃`).
2. **Duplicate crossed edge**: deletes one crossing `x₀ : X`, inserts the other crossed diagonal
   across the merged face if needed, and re-augments via `augment_to_two_connected_onePlanar`
   (strictly decreasing `Nat.card X`).
3. **Added real chord**: inserts a missing real edge across a non-triangular crossing face or a
   `2`-separator face via `PlanarMap.addChord` (strictly decreasing `missingRealEdges K`).
4. **Chord split**: splits `K` along an existing real chord `(a, b)` via
   `PlanarMap.splitAlongChord` into two strictly smaller `OnePlanarMap`s intersecting on `{a, b}`,
   preserving `M.rot` at every crossing vertex and placing `(u_out, v_out)` in the first half.
5. **Clean `3`-connected**: `K` satisfies every hypothesis of Bekos's Lemma 7
   (`bekos_lemma7_delete_crossings`).
-/

public section

open SimpleGraph Equiv Equiv.Perm Finset Set

namespace Papers.arxiv_2410_12083

section OnePlanarAugment

universe u
variable {V X : Type u}

/-- Number of ordered pairs of distinct non-adjacent real vertices in `K.G`. -/
noncomputable def missingRealEdges (K : OnePlanarMap V X) : ℕ :=
  ({p : V × V | p.1 ≠ p.2 ∧ ¬ K.G.Adj (Sum.inl p.1) (Sum.inl p.2)} : Set (V × V)).ncard

/-- Adding a real chord `(Sum.inl a, Sum.inl b)` across a face of `K.M` preserves `OnePlanarMap`,
all crossing rotations, `K.realGraph`, and all existing uncrossed real edges, while strictly
decreasing `missingRealEdges K`. -/
private lemma addRealChord [Finite V] [Finite X] (K : OnePlanarMap V X)
    {d₁ d₂ : K.G.Dart} (hsf : K.M.SameFace d₁ d₂) {a b : V}
    (h1 : d₁.fst = Sum.inl a) (h2 : d₂.fst = Sum.inl b)
    (hne : a ≠ b) (hnadj : ¬ K.G.Adj (Sum.inl a) (Sum.inl b)) :
    ∃ K' : OnePlanarMap V X,
      K'.G.Adj (Sum.inl a) (Sum.inl b) ∧
      missingRealEdges K' < missingRealEdges K ∧
      (∀ u v : V, K.G.Adj (Sum.inl u) (Sum.inl v) → K'.G.Adj (Sum.inl u) (Sum.inl v)) ∧
      K.realGraph ≤ K'.realGraph := by
  have hne_d : d₁.fst ≠ d₂.fst := by rw [h1, h2]; exact fun h ↦ hne (Sum.inl.inj h)
  have hnadj_d : ¬ K.G.Adj d₁.fst d₂.fst := by rw [h1, h2]; exact hnadj
  let G' := addEdgeGraph K.G d₁.fst d₂.fst
  let M' : PlanarMap G' := K.M.addChord hsf hne_d hnadj_d
  have hle : K.G ≤ G' := le_addEdgeGraph K.G d₁.fst d₂.fst
  have hno_xx' : ∀ x₁ x₂ : X, ¬ G'.Adj (Sum.inr x₁) (Sum.inr x₂) := fun x₁ x₂ h ↦ by
    rw [addEdgeGraph_adj] at h
    rcases h with hG | ⟨_, ⟨h1', _⟩ | ⟨h1', _⟩⟩
    · exact K.no_xx x₁ x₂ hG
    · rw [h1] at h1'; cases h1'
    · rw [h2] at h1'; cases h1'
  have hadj_x' : ∀ (x : X) (v : V),
      G'.Adj (Sum.inr x) (Sum.inl v) ↔ K.G.Adj (Sum.inr x) (Sum.inl v) := fun x v ↦ by
    rw [addEdgeGraph_adj]; constructor
    · rintro (hG | ⟨_, ⟨h1', _⟩ | ⟨h1', _⟩⟩)
      · exact hG
      · rw [h1] at h1'; cases h1'
      · rw [h2] at h1'; cases h1'
    · exact Or.inl
  have hdeg4' : ∀ x : X, (G'.neighborSet (Sum.inr x)).ncard = 4 := fun x ↦ by
    have hEq : G'.neighborSet (Sum.inr x) = K.G.neighborSet (Sum.inr x) := by
      ext z; cases z with
      | inl v => exact hadj_x' x v
      | inr y => simp [mem_neighborSet, hno_xx' x y, K.no_xx x y]
    rw [hEq, K.deg4 x]
  let K' : OnePlanarMap V X :=
    { G := G', M := M', conn := K.conn.mono hle, no_xx := hno_xx', deg4 := hdeg4' }
  have hrot_inr : ∀ (x : X) (d : K.G.Dart), d.fst = Sum.inr x →
      (K'.M.rot ⟨d.toProd, hle d.adj⟩).toProd = (K.M.rot d).toProd := fun x d hd ↦
    addChord_rot_inr_eq K.M hsf h1 h2 hne_d hnadj_d x d hd
  have hrot2_inr : ∀ (x : X) (d : K.G.Dart), d.fst = Sum.inr x →
      ((K'.M.rot ^ 2) ⟨d.toProd, hle d.adj⟩).toProd = ((K.M.rot ^ 2) d).toProd := fun x d hd ↦ by
    have h1r := hrot_inr x d hd
    have h1d : K'.M.rot ⟨d.toProd, hle d.adj⟩ = ⟨(K.M.rot d).toProd, hle (K.M.rot d).adj⟩ :=
      Dart.ext _ _ h1r
    have h2r := hrot_inr x (K.M.rot d) (by rw [K.M.rot_fst, hd])
    rw [pow_two, pow_two, Perm.mul_apply, Perm.mul_apply, h1d]; exact h2r
  have hab' : K'.G.Adj (Sum.inl a) (Sum.inl b) := by
    change (addEdgeGraph K.G d₁.fst d₂.fst).Adj (Sum.inl a) (Sum.inl b)
    rw [← h1, ← h2]; exact addEdgeGraph_adj_of_ne K.G hne_d
  have hmiss_lt : missingRealEdges K' < missingRealEdges K := by
    apply Set.ncard_lt_ncard
    · rw [Set.ssubset_iff_subset_ne]
      refine ⟨fun p hp ↦ ⟨hp.1, fun hadj ↦ hp.2 (hle hadj)⟩, fun hEq ↦ ?_⟩
      have hmem : (a, b) ∈ {p : V × V | p.1 ≠ p.2 ∧ ¬ K.G.Adj (Sum.inl p.1) (Sum.inl p.2)} :=
        ⟨hne, hnadj⟩
      rw [← hEq] at hmem; exact hmem.2 hab'
    · exact Set.toFinite _
  have hreal_le : K.realGraph ≤ K'.realGraph := by
    intro u v huv
    rw [OnePlanarMap.realGraph_adj] at huv ⊢
    rcases huv with hunc | ⟨x, d, hd_f, hd_s, hd_r⟩
    · exact Or.inl (hle hunc)
    · right
      refine ⟨x, ⟨d.toProd, hle d.adj⟩, hd_f, hd_s, ?_⟩
      have h2 := congrArg Prod.snd (hrot2_inr x d hd_f)
      exact h2.trans hd_r
  exact ⟨K', hab', hmiss_lt, fun u v h ↦ hle h, hreal_le⟩

/-- Any `OnePlanarMap V X` on `3 ≤ Nat.card V` vertices can be augmented (by adding at most one
real chord if no real edge exists yet) to a `OnePlanarMap V X` having a real edge `(u_out, v_out)`
and covering `K.realGraph`. -/
theorem exists_onePlanarMap_with_realEdge [Finite V] [Finite X]
    (K : OnePlanarMap V X) (hcard3 : 3 ≤ Nat.card V) :
    ∃ (K' : OnePlanarMap V X) (u_out v_out : V),
      K'.G.Adj (Sum.inl u_out) (Sum.inl v_out) ∧
      K.realGraph ≤ K'.realGraph := by
  classical
  by_cases hex : ∃ u v : V, K.G.Adj (Sum.inl u) (Sum.inl v)
  · obtain ⟨u, v, huv⟩ := hex; exact ⟨K, u, v, huv, le_rfl⟩
  · push Not at hex
    by_cases hXe : IsEmpty X
    · have hVne : Nonempty V := (Nat.card_pos_iff.mp (by omega)).1
      obtain ⟨v⟩ := hVne
      obtain ⟨w, _, hvw⟩ := K.conn.exists_adj_compl_of_two (Sum.inl v) (Sum.inl v)
      cases w with
      | inl u => exact (hex v u hvw).elim
      | inr x => exact (hXe.false x).elim
    · rw [not_isEmpty_iff] at hXe; obtain ⟨x⟩ := hXe
      obtain ⟨d, hd_f⟩ := K.exists_dart_inr x
      obtain ⟨a, ha⟩ := K.snd_isLeft hd_f
      obtain ⟨b, hb⟩ := K.snd_isLeft (d := K.M.rot d) (by rw [K.M.rot_fst, hd_f])
      have hab_ne : a ≠ b := fun hEq ↦ by
        subst hEq
        exact K.rot_pow_snd_ne hd_f (i := 0) (j := 1) (by omega) (by omega) (by omega)
          (by simpa [pow_zero, pow_one] using ha.trans hb.symm)
      let d₂ := K.M.facePerm (K.M.rot d)
      have hsf : K.M.SameFace d.symm d₂ :=
        ⟨2, by
          change (K.M.facePerm ^ (2 : ℕ)) d.symm = d₂
          rw [pow_two, Perm.mul_apply]; dsimp only [d₂]
          congr 1⟩
      have hd2_fst : d₂.fst = Sum.inl b := by
        dsimp only [d₂]; rw [K.M.facePerm_fst, hb]
      obtain ⟨K', hab', -, -, hreal⟩ :=
        addRealChord K hsf (a := a) (b := b) ha hd2_fst hab_ne (hex a b)
      exact ⟨K', a, b, hab', hreal⟩

/-- **Chord-Split Conversion to Two Strictly Smaller `OnePlanarMap`s**: given a `ChordSplit` of
`K.M` along a real edge `e = (Sum.inl a → Sum.inl b)`, builds two `OnePlanarMap`s `(V₁, X₁, K₁)`
and `(V₂, X₂, K₂)` on `S.V₁` and `S.V₂` (swapped if needed so `(u_out, v_out)` lies in `K₁`),
preserving `K.M.rot` at every crossing vertex via the 3-of-4 bijection argument. -/
private lemma onePlanarMap_of_chordSplit [Finite V] [Finite X]
    (K : OnePlanarMap V X) (u_out v_out : V) (hout : K.G.Adj (Sum.inl u_out) (Sum.inl v_out))
    {a b : V} {b_u b_w e : K.G.Dart}
    (he_f : e.fst = Sum.inl a) (he_s : e.snd = Sum.inl b)
    (S : K.M.ChordSplit b_u b_w e) :
    ∃ (V₁ X₁ V₂ X₂ : Type u) (_ : Finite V₁) (_ : Finite X₁) (_ : Finite V₂) (_ : Finite X₂)
      (ι₁ : V₁ → V) (ι₂ : V₂ → V) (K₁ : OnePlanarMap V₁ X₁) (K₂ : OnePlanarMap V₂ X₂),
      Function.Injective ι₁ ∧ Function.Injective ι₂ ∧
      3 ≤ Nat.card V₁ ∧ 3 ≤ Nat.card V₂ ∧
      Nat.card V₁ < Nat.card V ∧ Nat.card V₂ < Nat.card V ∧
      Nat.card X₁ ≤ Nat.card X ∧ Nat.card X₂ ≤ Nat.card X ∧
      Set.range ι₁ ∪ Set.range ι₂ = Set.univ ∧
      Set.range ι₁ ∩ Set.range ι₂ = {a, b} ∧
      (∃ u₁ v₁ : V₁, ι₁ u₁ = u_out ∧ ι₁ v₁ = v_out ∧ K₁.G.Adj (Sum.inl u₁) (Sum.inl v₁)) ∧
      (∃ a₁ b₁ : V₁, ι₁ a₁ = a ∧ ι₁ b₁ = b ∧ K₁.G.Adj (Sum.inl a₁) (Sum.inl b₁)) ∧
      (∃ a₂ b₂ : V₂, ι₂ a₂ = a ∧ ι₂ b₂ = b ∧ K₂.G.Adj (Sum.inl a₂) (Sum.inl b₂)) ∧
      (∀ u v : V, K.G.Adj (Sum.inl u) (Sum.inl v) →
        (∃ u' v' : V₁, ι₁ u' = u ∧ ι₁ v' = v ∧ K₁.G.Adj (Sum.inl u') (Sum.inl v')) ∨
        (∃ u' v' : V₂, ι₂ u' = u ∧ ι₂ v' = v ∧ K₂.G.Adj (Sum.inl u') (Sum.inl v'))) ∧
      (∀ u v : V, K.realGraph.Adj u v →
        (∃ u' v' : V₁, ι₁ u' = u ∧ ι₁ v' = v ∧ K₁.realGraph.Adj u' v') ∨
        (∃ u' v' : V₂, ι₂ u' = u ∧ ι₂ v' = v ∧ K₂.realGraph.Adj u' v')) := by
  classical
  -- Abstract side builder for either side `W ∈ {S.V₁, S.V₂}`!
  have build_side : ∀ (W W_other : Set (V ⊕ X)) (MW : PlanarMap (K.G.induce W))
      (hconnW : (K.G.induce W).IsVertexConnected 2)
      (hinterW : W ∩ W_other = {Sum.inl a, Sum.inl b})
      (hadjW : ∀ ⦃z₁ z₂ : V ⊕ X⦄, K.G.Adj z₁ z₂ → (z₁ ∈ W ∧ z₂ ∈ W) ∨ (z₁ ∈ W_other ∧ z₂ ∈ W_other))
      (haW : Sum.inl a ∈ W) (hbW : Sum.inl b ∈ W)
      (hstrictW : ∃ z, z ∈ W ∧ z ∉ W_other)
      (hstrictO : ∃ z, z ∈ W_other ∧ z ∉ W)
      (e_out : (K.G.induce W).Dart)
      (hinnerW : ∀ d : (K.G.induce W).Dart, ¬ MW.SameFace d e_out →
        ∀ n : ℕ, dartIncl K.G W ((MW.facePerm ^ n) d) = (K.M.facePerm ^ n) (dartIncl K.G W d)),
      ∃ (VW XW : Type u) (_ : Finite VW) (_ : Finite XW) (ιW : VW → V) (KW : OnePlanarMap VW XW),
        Function.Injective ιW ∧
        Set.range ιW = {v : V | Sum.inl v ∈ W} ∧
        3 ≤ Nat.card VW ∧ Nat.card VW < Nat.card V ∧ Nat.card XW ≤ Nat.card X ∧
        (∀ u v : VW, KW.G.Adj (Sum.inl u) (Sum.inl v) ↔
          K.G.Adj (Sum.inl (ιW u)) (Sum.inl (ιW v))) ∧
        (∀ (x : X), Sum.inr x ∈ W → ∀ u v : V,
          (∃ d : K.G.Dart, d.fst = Sum.inr x ∧ d.snd = Sum.inl u ∧
            ((K.M.rot ^ 2) d).snd = Sum.inl v) →
          ∃ u' v' : VW, ιW u' = u ∧ ιW v' = v ∧ KW.realGraph.Adj u' v') := by
    intro W W_other MW hconnW hinterW hadjW haW hbW hstrictW hstrictO e_out hinnerW
    let VW : Type u := {v : V // Sum.inl v ∈ W}
    let XW : Type u := {x : X // Sum.inr x ∈ W}
    let eW : ↑W ≃ VW ⊕ XW :=
      { toFun := fun ⟨z, hz⟩ ↦ match z, hz with
          | Sum.inl v, hv => Sum.inl ⟨v, hv⟩
          | Sum.inr x, hx => Sum.inr ⟨x, hx⟩
        invFun := Sum.elim (fun v ↦ ⟨Sum.inl v.1, v.2⟩) (fun x ↦ ⟨Sum.inr x.1, x.2⟩)
        left_inv := by rintro ⟨v | x, hz⟩ <;> rfl
        right_inv := by rintro (⟨v, hv⟩ | ⟨x, hx⟩) <;> rfl }
    let GW : SimpleGraph (VW ⊕ XW) := (K.G.induce W).comap eW.symm
    let isoW : K.G.induce W ≃g GW :=
      { toEquiv := eW
        map_rel_iff' := fun {z₁ z₂} ↦ by
          change K.G.Adj (eW.symm (eW z₁)).1 (eW.symm (eW z₂)).1 ↔ K.G.Adj z₁.1 z₂.1
          rw [eW.symm_apply_apply, eW.symm_apply_apply] }
    let MW' : PlanarMap GW := MW.ofIso isoW
    -- Every `x : XW` lies strictly inside `W \ W_other`, so all 4 neighbors of `inr x` lie in `W`.
    have hx_not_other : ∀ x : XW, Sum.inr x.1 ∉ W_other := fun x hxO ↦ by
      have hmem : Sum.inr x.1 ∈ ({Sum.inl a, Sum.inl b} : Set (V ⊕ X)) :=
        hinterW ▸ ⟨x.2, hxO⟩
      rcases hmem with h | h <;> cases h
    have hx_nbr_W : ∀ (x : XW) (z : V ⊕ X), K.G.Adj (Sum.inr x.1) z → z ∈ W := fun x z hadj ↦ by
      rcases hadjW hadj with ⟨_, hz⟩ | ⟨hxO, _⟩
      · exact hz
      · exact (hx_not_other x hxO).elim
    have hdeg4W : ∀ x : XW, (GW.neighborSet (Sum.inr x)).ncard = 4 := fun x ↦ by
      have himg : Subtype.val '' (eW.symm '' GW.neighborSet (Sum.inr x)) =
          K.G.neighborSet (Sum.inr x.1) := by
        ext z; constructor
        · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩; exact hw
        · intro hz
          have hzW : z ∈ W := hx_nbr_W x z hz
          refine ⟨⟨z, hzW⟩, ⟨eW ⟨z, hzW⟩, ?_, eW.symm_apply_apply _⟩, rfl⟩
          change K.G.Adj (Sum.inr x.1) (eW.symm (eW ⟨z, hzW⟩)).1
          rw [eW.symm_apply_apply]; exact hz
      rw [← K.deg4 x.1, ← himg, Set.ncard_image_of_injective _ Subtype.val_injective,
        Set.ncard_image_of_injective _ eW.symm.injective]
    let KW : OnePlanarMap VW XW :=
      { G := GW
        M := MW'
        conn := isoW.isVertexConnected_iff.mpr hconnW
        no_xx := fun x₁ x₂ h ↦ K.no_xx x₁.1 x₂.1 h
        deg4 := hdeg4W }
    -- Extract a strict real vertex in `W \ W_other` and in `W_other \ W`!
    have hex_real_strict : ∀ (A_set B_set : Set (V ⊕ X)),
        A_set ∩ B_set = {Sum.inl a, Sum.inl b} →
        (∀ ⦃z₁ z₂ : V ⊕ X⦄, K.G.Adj z₁ z₂ →
          (z₁ ∈ A_set ∧ z₂ ∈ A_set) ∨ (z₁ ∈ B_set ∧ z₂ ∈ B_set)) →
        (∃ z, z ∈ A_set ∧ z ∉ B_set) →
        ∃ v : V, Sum.inl v ∈ A_set ∧ Sum.inl v ∉ B_set := by
      intro A_set B_set hinterAB hadjAB ⟨z, hzA, hzB⟩
      cases z with
      | inl v => exact ⟨v, hzA, hzB⟩
      | inr x =>
        have hsub : K.G.neighborSet (Sum.inr x) ⊆ A_set := fun w hw ↦ by
          rcases hadjAB hw with ⟨_, hwA⟩ | ⟨hxB, _⟩
          · exact hwA
          · exact (hzB hxB).elim
        have hnot_sub : ¬ K.G.neighborSet (Sum.inr x) ⊆ ({Sum.inl a, Sum.inl b} : Set (V ⊕ X)) := by
          intro hle
          have hcard := Set.ncard_le_ncard hle (Set.toFinite _)
          rw [K.deg4 x] at hcard
          have hle2 : ({Sum.inl a, Sum.inl b} : Set (V ⊕ X)).ncard ≤ 2 :=
            (Set.ncard_insert_le _ _).trans (by simp)
          omega
        rw [Set.not_subset] at hnot_sub
        obtain ⟨w, hw_nbr, hw_not_ab⟩ := hnot_sub
        cases w with
        | inr y => exact (K.no_xx x y hw_nbr).elim
        | inl v =>
          refine ⟨v, hsub hw_nbr, fun hvB ↦ hw_not_ab ?_⟩
          rw [← hinterAB]; exact ⟨hsub hw_nbr, hvB⟩
    obtain ⟨vW, hvW_in, hvW_out⟩ := hex_real_strict W W_other hinterW hadjW hstrictW
    obtain ⟨vO, hvO_in, hvO_out⟩ :=
      hex_real_strict W_other W (by rw [Set.inter_comm]; exact hinterW)
        (fun z₁ z₂ h ↦ (hadjW h).symm) hstrictO
    have hab_ne : a ≠ b := fun h ↦ e.adj.ne (he_f.trans (by rw [h, he_s]))
    have hvW_ne_a : vW ≠ a := fun h ↦ hvW_out (by
      have hm : Sum.inl a ∈ W ∩ W_other := hinterW.symm ▸ Or.inl rfl
      rw [h]; exact hm.2)
    have hvW_ne_b : vW ≠ b := fun h ↦ hvW_out (by
      have hm : Sum.inl b ∈ W ∩ W_other := hinterW.symm ▸ Or.inr rfl
      rw [h]; exact hm.2)
    have hcard_ge3 : 3 ≤ Nat.card VW := by
      have h3 : ({⟨a, haW⟩, ⟨b, hbW⟩, ⟨vW, hvW_in⟩} : Set VW).ncard = 3 := by
        rw [Set.ncard_insert_of_notMem, Set.ncard_pair]
        · exact fun h ↦ hvW_ne_b (congrArg Subtype.val h).symm
        · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
          exact ⟨fun h ↦ hab_ne (congrArg Subtype.val h),
            fun h ↦ hvW_ne_a (congrArg Subtype.val h).symm⟩
      have hle := Set.ncard_le_ncard (Set.subset_univ ({⟨a, haW⟩, ⟨b, hbW⟩, ⟨vW, hvW_in⟩} : Set VW))
        (Set.toFinite _)
      rw [h3, Set.ncard_univ] at hle; exact hle
    have hcard_lt : Nat.card VW < Nat.card V := by
      have hsub : Subtype.val '' (Set.univ : Set VW) ⊂ (Set.univ : Set V) := by
        rw [Set.ssubset_iff_subset_ne]
        refine ⟨Set.subset_univ _, fun hEq ↦ ?_⟩
        have hm : vO ∈ Subtype.val '' (Set.univ : Set VW) := by rw [hEq]; trivial
        obtain ⟨⟨v, hv⟩, -, hvv⟩ := hm
        exact hvO_out (hvv ▸ hv)
      have hlt := Set.ncard_lt_ncard hsub (Set.toFinite _)
      rwa [Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_univ,
        Set.ncard_univ] at hlt
    have hcardX_le : Nat.card XW ≤ Nat.card X := by
      have hle := Set.ncard_le_ncard (Set.subset_univ (Subtype.val '' (Set.univ : Set XW)))
        (Set.toFinite _)
      rwa [Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_univ,
        Set.ncard_univ] at hle
    -- **3-of-4 bijection trick**: `MW.rot` agrees with `K.M.rot` on all 4 darts leaving `x : XW`!
    have hrot_MW_eq : ∀ (x : XW) (d : (K.G.induce W).Dart), d.fst.1 = Sum.inr x.1 →
        dartIncl K.G W (MW.rot d) = K.M.rot (dartIncl K.G W d) := by
      intro x
      let D_x := {d : (K.G.induce W).Dart // d.fst.1 = Sum.inr x.1}
      let f : D_x → D_x := fun d ↦ ⟨MW.rot d.1, by rw [MW.rot_fst]; exact d.2⟩
      let liftK (d : K.G.Dart) (hd : d.fst = Sum.inr x.1) : D_x :=
        ⟨⟨(⟨d.fst, hd.symm ▸ x.2⟩, ⟨d.snd, hx_nbr_W x d.snd (hd ▸ d.adj)⟩), d.adj⟩, hd⟩
      let g : D_x → D_x := fun d ↦
        liftK (K.M.rot (dartIncl K.G W d.1)) (by rw [K.M.rot_fst]; exact d.2)
      have hf_inj : Function.Injective f := fun d₁ d₂ hEq ↦
        Subtype.ext (MW.rot.injective (congrArg Subtype.val hEq))
      have hg_inj : Function.Injective g := fun d₁ d₂ hEq ↦ by
        have hval := congrArg (fun y : D_x ↦ dartIncl K.G W y.1) hEq
        exact Subtype.ext (dartIncl_injective K.G W (K.M.rot.injective hval))
      have : Finite D_x := by
        have : Finite (K.G.induce W).Dart := MW.finite_dart
        infer_instance
      have hg_surj : Function.Surjective g := Finite.injective_iff_surjective.mp hg_inj
      have hagree_nonouter : ∀ d : D_x, ¬ MW.SameFace d.1.symm e_out → f d = g d := fun d hnot ↦ by
        apply Subtype.ext; apply dartIncl_injective K.G W
        have h1 := hinnerW d.1.symm hnot 1
        rw [pow_one, pow_one, MW.facePerm_apply, Dart.symm_symm,
          ← dartIncl_symm, K.M.facePerm_apply, Dart.symm_symm] at h1
        exact h1
      have huniq_outer : ∀ d₁ d₂ : D_x, MW.SameFace d₁.1.symm e_out →
          MW.SameFace d₂.1.symm e_out → d₁ = d₂ := fun d₁ d₂ h1 h2 ↦ by
        have hsf : MW.SameFace d₁.1.symm d₂.1.symm := MW.sameFace_trans h1 h2.symm
        have hsf_rot : MW.SameFace (MW.rot d₁.1) (MW.rot d₂.1) := by
          have h1' : MW.SameFace d₁.1.symm (MW.rot d₁.1) :=
            ⟨1, by rw [zpow_one, MW.facePerm_apply, Dart.symm_symm]⟩
          have h2' : MW.SameFace d₂.1.symm (MW.rot d₂.1) :=
            ⟨1, by rw [zpow_one, MW.facePerm_apply, Dart.symm_symm]⟩
          exact MW.sameFace_trans (MW.sameFace_trans h1'.symm hsf) h2'
        have hfst_eq : (MW.rot d₁.1).fst = (MW.rot d₂.1).fst := by
          apply Subtype.ext; rw [MW.rot_fst, MW.rot_fst]; exact d₁.2.trans d₂.2.symm
        exact Subtype.ext (MW.rot.injective (MW.eq_of_sameFace_of_fst_eq hconnW hsf_rot hfst_eq))
      intro d hd
      have hfg : f ⟨d, hd⟩ = g ⟨d, hd⟩ := by
        by_cases hnot : ¬ MW.SameFace d.symm e_out
        · exact hagree_nonouter ⟨d, hd⟩ hnot
        · push Not at hnot
          by_contra hne
          obtain ⟨d', hd'⟩ := hg_surj (f ⟨d, hd⟩)
          have hd'_ne : d' ≠ ⟨d, hd⟩ := fun hEq ↦ hne (hd'.symm.trans (congrArg g hEq))
          have hnot' : ¬ MW.SameFace d'.1.symm e_out := fun hsf' ↦
            hd'_ne (huniq_outer d' ⟨d, hd⟩ hsf' hnot)
          have hEq' : f d' = f ⟨d, hd⟩ := (hagree_nonouter d' hnot').trans hd'
          exact hd'_ne (hf_inj hEq')
      exact congrArg (fun y : D_x ↦ dartIncl K.G W y.1) hfg
    refine ⟨VW, XW, inferInstance, inferInstance, Subtype.val, KW, Subtype.val_injective,
      by ext v; simp [VW], hcard_ge3, hcard_lt, hcardX_le, fun _ _ ↦ Iff.rfl, ?_⟩
    intro x hxW u v ⟨d, hd_f, hd_s, hd_r⟩
    have huW : Sum.inl u ∈ W := hx_nbr_W ⟨x, hxW⟩ (Sum.inl u) (hd_f ▸ hd_s ▸ d.adj)
    have hrot2_fst : ((K.M.rot ^ 2) d).fst = Sum.inr x := by
      rw [pow_two, Perm.mul_apply, K.M.rot_fst, K.M.rot_fst, hd_f]
    have hvW : Sum.inl v ∈ W :=
      hx_nbr_W ⟨x, hxW⟩ (Sum.inl v) (hrot2_fst ▸ hd_r ▸ ((K.M.rot ^ 2) d).adj)
    refine ⟨⟨u, huW⟩, ⟨v, hvW⟩, rfl, rfl, (KW.realGraph_adj _ _).mpr (Or.inr ?_)⟩
    let dW : (K.G.induce W).Dart := ⟨(⟨Sum.inr x, hxW⟩, ⟨Sum.inl u, huW⟩), by
      change K.G.Adj (Sum.inr x) (Sum.inl u); rw [← hd_f, ← hd_s]; exact d.adj⟩
    let dEqW := PlanarMap.dartEquivOfIso isoW
    have hdW_incl : dartIncl K.G W dW = d := Dart.ext _ _ (Prod.ext hd_f.symm hd_s.symm)
    have hrot1 := hrot_MW_eq ⟨x, hxW⟩ dW rfl
    have hrot2 := hrot_MW_eq ⟨x, hxW⟩ (MW.rot dW) (by rw [MW.rot_fst])
    have hrot2_eq : dartIncl K.G W ((MW.rot ^ 2) dW) = (K.M.rot ^ 2) d := by
      rw [pow_two, pow_two, Perm.mul_apply, Perm.mul_apply, hrot2, hrot1, hdW_incl]
    refine ⟨⟨x, hxW⟩, dEqW dW, rfl, rfl, ?_⟩
    have hpow2 : (KW.M.rot ^ 2) (dEqW dW) = dEqW ((MW.rot ^ 2) dW) := by
      rw [pow_two, pow_two, Perm.mul_apply, Perm.mul_apply,
        ofIso_rot_dartEquiv isoW MW dW, ofIso_rot_dartEquiv isoW MW (MW.rot dW)]
    rw [hpow2]
    have hsnd_val : ((MW.rot ^ 2) dW).snd.1 = Sum.inl v := by
      change (dartIncl K.G W ((MW.rot ^ 2) dW)).snd = Sum.inl v
      rw [hrot2_eq]; exact hd_r
    change eW ((MW.rot ^ 2) dW).snd = Sum.inl ⟨v, hvW⟩
    apply eW.symm.injective; rw [eW.symm_apply_apply]
    exact Subtype.ext hsnd_val
  -- Apply `build_side` to BOTH `S.V₁` and `S.V₂`!
  have ha1 : Sum.inl a ∈ S.V₁ := he_f ▸ S.e_fst_mem₁
  have hb1 : Sum.inl b ∈ S.V₁ := he_s ▸ S.e_snd_mem₁
  have ha2 : Sum.inl a ∈ S.V₂ := he_f ▸ S.e_fst_mem₂
  have hb2 : Sum.inl b ∈ S.V₂ := he_s ▸ S.e_snd_mem₂
  have hinter12 : S.V₁ ∩ S.V₂ = {Sum.inl a, Sum.inl b} := by rw [← he_f, ← he_s]; exact S.inter_eq
  obtain ⟨V1, X1, hfinV1, hfinX1, ι1, K1, hinj1, hrng1, h31, hlt1, hX1, hadj1, hcross1⟩ :=
    build_side S.V₁ S.V₂ S.M₁ S.conn₁ hinter12 S.adj_subset ha1 hb1
      ⟨b_u.snd, S.bu_snd_mem⟩ ⟨b_w.snd, S.bw_snd_mem⟩
      ⟨(⟨e.snd, S.e_snd_mem₁⟩, ⟨e.fst, S.e_fst_mem₁⟩), e.adj.symm⟩
      (fun d hnot ↦ (S.inner₁_pow_eq d hnot).2)
  obtain ⟨V2, X2, hfinV2, hfinX2, ι2, K2, hinj2, hrng2, h32, hlt2, hX2, hadj2, hcross2⟩ :=
    build_side S.V₂ S.V₁ S.M₂ S.conn₂ (by rw [Set.inter_comm]; exact hinter12)
      (fun z₁ z₂ h ↦ (S.adj_subset h).symm) ha2 hb2
      ⟨b_w.snd, S.bw_snd_mem⟩ ⟨b_u.snd, S.bu_snd_mem⟩
      ⟨(⟨e.fst, S.e_fst_mem₂⟩, ⟨e.snd, S.e_snd_mem₂⟩), e.adj⟩
      (fun d hnot ↦ (S.inner₂_pow_eq d hnot).2)
  have hunionV : Set.range ι1 ∪ Set.range ι2 = Set.univ := by
    rw [hrng1, hrng2]; ext v; simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    have : Sum.inl v ∈ S.V₁ ∪ S.V₂ := by rw [S.union_eq]; trivial
    exact this
  have hinterV : Set.range ι1 ∩ Set.range ι2 = {a, b} := by
    rw [hrng1, hrng2]; ext v
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro h
      have hm : Sum.inl v ∈ ({Sum.inl a, Sum.inl b} : Set (V ⊕ X)) := hinter12 ▸ h
      rcases hm with hm | hm
      · exact Or.inl (Sum.inl.inj hm)
      · exact Or.inr (Sum.inl.inj hm)
    · rintro (rfl | rfl)
      · exact ⟨ha1, ha2⟩
      · exact ⟨hb1, hb2⟩
  have hab_real : K.G.Adj (Sum.inl a) (Sum.inl b) := he_f ▸ he_s ▸ e.adj
  have ha1_r : ∃ a₁ : V1, ι1 a₁ = a := by rw [← Set.mem_range, hrng1]; exact ha1
  have hb1_r : ∃ b₁ : V1, ι1 b₁ = b := by rw [← Set.mem_range, hrng1]; exact hb1
  have ha2_r : ∃ a₂ : V2, ι2 a₂ = a := by rw [← Set.mem_range, hrng2]; exact ha2
  have hb2_r : ∃ b₂ : V2, ι2 b₂ = b := by rw [← Set.mem_range, hrng2]; exact hb2
  have hcov_unc : ∀ u v : V, K.G.Adj (Sum.inl u) (Sum.inl v) →
      (∃ u' v' : V1, ι1 u' = u ∧ ι1 v' = v ∧ K1.G.Adj (Sum.inl u') (Sum.inl v')) ∨
      (∃ u' v' : V2, ι2 u' = u ∧ ι2 v' = v ∧ K2.G.Adj (Sum.inl u') (Sum.inl v')) := by
    intro u v huv
    rcases S.adj_subset huv with ⟨hu1, hv1⟩ | ⟨hu2, hv2⟩
    · left
      obtain ⟨u', hu'⟩ : ∃ u' : V1, ι1 u' = u := by rw [← Set.mem_range, hrng1]; exact hu1
      obtain ⟨v', hv'⟩ : ∃ v' : V1, ι1 v' = v := by rw [← Set.mem_range, hrng1]; exact hv1
      exact ⟨u', v', hu', hv', (hadj1 u' v').mpr (by rw [hu', hv']; exact huv)⟩
    · right
      obtain ⟨u', hu'⟩ : ∃ u' : V2, ι2 u' = u := by rw [← Set.mem_range, hrng2]; exact hu2
      obtain ⟨v', hv'⟩ : ∃ v' : V2, ι2 v' = v := by rw [← Set.mem_range, hrng2]; exact hv2
      exact ⟨u', v', hu', hv', (hadj2 u' v').mpr (by rw [hu', hv']; exact huv)⟩
  have hcov_real : ∀ u v : V, K.realGraph.Adj u v →
      (∃ u' v' : V1, ι1 u' = u ∧ ι1 v' = v ∧ K1.realGraph.Adj u' v') ∨
      (∃ u' v' : V2, ι2 u' = u ∧ ι2 v' = v ∧ K2.realGraph.Adj u' v') := by
    intro u v huv
    rw [OnePlanarMap.realGraph_adj] at huv
    rcases huv with hunc | ⟨x, d, hd_f, hd_s, hd_r⟩
    · rcases hcov_unc u v hunc with ⟨u', v', h1, h2, hadj⟩ | ⟨u', v', h1, h2, hadj⟩
      · exact Or.inl ⟨u', v', h1, h2, (K1.realGraph_adj _ _).mpr (Or.inl hadj)⟩
      · exact Or.inr ⟨u', v', h1, h2, (K2.realGraph_adj _ _).mpr (Or.inl hadj)⟩
    · have hxU : Sum.inr x ∈ S.V₁ ∪ S.V₂ := by rw [S.union_eq]; trivial
      rcases hxU with hx1 | hx2
      · exact Or.inl (hcross1 x hx1 u v ⟨d, hd_f, hd_s, hd_r⟩)
      · exact Or.inr (hcross2 x hx2 u v ⟨d, hd_f, hd_s, hd_r⟩)
  -- Place `(u_out, v_out)` in the first half by swapping `(1 ↔ 2)` if needed!
  rcases hcov_unc u_out v_out hout with ⟨u₁, v₁, hu1, hv1, hout1⟩ | ⟨u₂, v₂, hu2, hv2, hout2⟩
  · obtain ⟨a₁, ha₁⟩ := ha1_r; obtain ⟨b₁, hb₁⟩ := hb1_r
    obtain ⟨a₂, ha₂⟩ := ha2_r; obtain ⟨b₂, hb₂⟩ := hb2_r
    exact ⟨V1, X1, V2, X2, hfinV1, hfinX1, hfinV2, hfinX2, ι1, ι2, K1, K2,
      hinj1, hinj2, h31, h32, hlt1, hlt2, hX1, hX2, hunionV, hinterV,
      ⟨u₁, v₁, hu1, hv1, hout1⟩,
      ⟨a₁, b₁, ha₁, hb₁, (hadj1 a₁ b₁).mpr (by rw [ha₁, hb₁]; exact hab_real)⟩,
      ⟨a₂, b₂, ha₂, hb₂, (hadj2 a₂ b₂).mpr (by rw [ha₂, hb₂]; exact hab_real)⟩,
      hcov_unc, hcov_real⟩
  · obtain ⟨a₁, ha₁⟩ := ha1_r; obtain ⟨b₁, hb₁⟩ := hb1_r
    obtain ⟨a₂, ha₂⟩ := ha2_r; obtain ⟨b₂, hb₂⟩ := hb2_r
    exact ⟨V2, X2, V1, X1, hfinV2, hfinX2, hfinV1, hfinX1, ι2, ι1, K2, K1,
      hinj2, hinj1, h32, h31, hlt2, hlt1, hX2, hX1,
      by rw [Set.union_comm]; exact hunionV, by rw [Set.inter_comm]; exact hinterV,
      ⟨u₂, v₂, hu2, hv2, hout2⟩,
      ⟨a₂, b₂, ha₂, hb₂, (hadj2 a₂ b₂).mpr (by rw [ha₂, hb₂]; exact hab_real)⟩,
      ⟨a₁, b₁, ha₁, hb₁, (hadj1 a₁ b₁).mpr (by rw [ha₁, hb₁]; exact hab_real)⟩,
      fun u v h ↦ (hcov_unc u v h).symm, fun u v h ↦ (hcov_real u v h).symm⟩

/-- **Deleting a Redundant Crossing (Case 2)**: if one of the two crossed edges at `x₀ : X` is
already covered (either uncrossed in `K.G` or crossed at another `x₂ ≠ x₀`), deleting `x₀`,
inserting the other crossed diagonal across the merged face if needed, and augmenting to
`2`-connectivity yields a `OnePlanarMap` with strictly fewer crossings covering `K.realGraph`. -/
private lemma delete_redundant_crossing [Finite V] [Finite X]
    (K : OnePlanarMap V X) (hcard3 : 3 ≤ Nat.card V)
    (x₀ : X) (d₀ : K.G.Dart) (hd₀ : d₀.fst = Sum.inr x₀)
    (hcov_dup : K.G.Adj d₀.snd ((K.M.rot ^ 2) d₀).snd ∨
      ∃ (x₂ : X) (d₂ : K.G.Dart), x₂ ≠ x₀ ∧ d₂.fst = Sum.inr x₂ ∧
        s(d₂.snd, ((K.M.rot ^ 2) d₂).snd) = s(d₀.snd, ((K.M.rot ^ 2) d₀).snd)) :
    ∃ (X' : Type u) (_ : Finite X') (K' : OnePlanarMap V X'),
      Nat.card X' < Nat.card X ∧
      (∀ u v : V, K.G.Adj (Sum.inl u) (Sum.inl v) → K'.G.Adj (Sum.inl u) (Sum.inl v)) ∧
      K.realGraph ≤ K'.realGraph := by
  classical
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite X
  let v₀ : V ⊕ X := Sum.inr x₀
  let G_del : SimpleGraph ↑({v₀}ᶜ : Set (V ⊕ X)) := K.G.induce ({v₀}ᶜ : Set (V ⊕ X))
  let M_del : PlanarMap G_del := K.M.deleteVertex K.conn v₀
  have hconn_del : G_del.Connected := by
    have hpre : G_del.Preconnected := by
      apply (isVertexConnected_iff.mp K.conn).2
      rw [← (Set.finite_singleton v₀).cast_ncard_eq, Set.ncard_singleton]; norm_num
    have hne : Nonempty ↑({v₀}ᶜ : Set (V ⊕ X)) := by
      have : Nonempty V := (Nat.card_pos_iff.mp (by omega)).1
      obtain ⟨v⟩ := this
      exact ⟨⟨Sum.inl v, by simp [v₀]⟩⟩
    exact ⟨hpre⟩
  -- Find the other crossed pair `(b, d_v)` at `x₀` via `e_b := K.M.rot d₀` and `e_d := rot^3 d₀`.
  let e_b : K.G.Dart := K.M.rot d₀
  let e_d : K.G.Dart := (K.M.rot ^ 3) d₀
  have heb_f : e_b.fst = v₀ := by dsimp only [e_b, v₀]; rw [K.M.rot_fst, hd₀]
  have hed_f : e_d.fst = v₀ := by
    dsimp only [e_d, v₀]
    rw [show (3 : ℕ) = 1 + 1 + 1 from rfl, pow_add, pow_add, pow_one,
      Perm.mul_apply, Perm.mul_apply, K.M.rot_fst, K.M.rot_fst, K.M.rot_fst, hd₀]
  obtain ⟨b, hb⟩ := K.snd_isLeft heb_f
  obtain ⟨d_v, hd_v⟩ := K.snd_isLeft hed_f
  have hbd_ne : b ≠ d_v := fun hEq ↦ by
    subst hEq
    exact K.rot_pow_snd_ne hd₀ (i := 1) (j := 3) (by omega) (by omega) (by omega)
      (by simpa [pow_one] using hb.trans hd_v.symm)
  have hdisj_b := K.M.facePerm_disjoint_of_fst_eq K.conn heb_f
  have hdisj_d := K.M.facePerm_disjoint_of_fst_eq K.conn hed_f
  let δ_b : G_del.Dart := dartLiftCompl v₀ (K.M.facePerm e_b) hdisj_b.1 hdisj_b.2
  let δ_d : G_del.Dart := dartLiftCompl v₀ (K.M.facePerm e_d) hdisj_d.1 hdisj_d.2
  have hδb_fst : δ_b.fst.1 = Sum.inl b := by
    change (K.M.facePerm e_b).fst = Sum.inl b; rw [K.M.facePerm_fst, hb]
  have hδd_fst : δ_d.fst.1 = Sum.inl d_v := by
    change (K.M.facePerm e_d).fst = Sum.inl d_v; rw [K.M.facePerm_fst, hd_v]
  have hsf_bd : M_del.SameFace δ_b δ_d :=
    (K.M.deleteVertex_mem_merged_iff K.conn heb_f δ_d).mpr
      ⟨e_d, hed_f, by
        rw [dartInclCompl_dartLiftCompl]; exact K.M.sameFace_symm ⟨1, by rw [zpow_one]⟩⟩
  -- Build `(G_mid, M_mid)` on `{v₀}ᶜ` with edge `s(inl b, inl d_v)` preserving `rot` at `x ≠ x₀`.
  have hmid : ∃ (G_mid : SimpleGraph ↑({v₀}ᶜ : Set (V ⊕ X))) (M_mid : PlanarMap G_mid)
      (hdel_le : G_del ≤ G_mid),
      G_mid.Connected ∧
      G_mid.Adj δ_b.fst δ_d.fst ∧
      (∀ z₁ z₂ : ↑({v₀}ᶜ : Set (V ⊕ X)), (∃ x₁ : X, z₁.1 = Sum.inr x₁) →
        (∃ x₂ : X, z₂.1 = Sum.inr x₂) → ¬ G_mid.Adj z₁ z₂) ∧
      (∀ (x : X) (hx : Sum.inr x ∈ ({v₀}ᶜ : Set (V ⊕ X))) (w : ↑({v₀}ᶜ : Set (V ⊕ X))),
        G_mid.Adj ⟨Sum.inr x, hx⟩ w ↔ G_del.Adj ⟨Sum.inr x, hx⟩ w) ∧
      (∀ (x : X) (d : G_del.Dart), d.fst.1 = Sum.inr x →
        (M_mid.rot ⟨d.toProd, hdel_le d.adj⟩).toProd = (M_del.rot d).toProd) := by
    by_cases hbd_adj : G_del.Adj δ_b.fst δ_d.fst
    · exact ⟨G_del, M_del, le_rfl, hconn_del, hbd_adj,
        fun z₁ z₂ ⟨x₁, h1⟩ ⟨x₂, h2⟩ hadj ↦ K.no_xx x₁ x₂ (h1 ▸ h2 ▸ hadj),
        fun _ _ _ ↦ Iff.rfl, fun _ _ _ ↦ rfl⟩
    · have hne_δ : δ_b.fst ≠ δ_d.fst := fun hEq ↦
        hbd_ne (Sum.inl.inj (hδb_fst.symm.trans ((congrArg Subtype.val hEq).trans hδd_fst)))
      let G_mid := addEdgeGraph G_del δ_b.fst δ_d.fst
      let M_mid := M_del.addChord hsf_bd hne_δ hbd_adj
      have hle : G_del ≤ G_mid := le_addEdgeGraph G_del δ_b.fst δ_d.fst
      refine ⟨G_mid, M_mid, hle, hconn_del.mono hle, addEdgeGraph_adj_of_ne G_del hne_δ, ?_, ?_, ?_⟩
      · intro z₁ z₂ ⟨x₁, h1⟩ ⟨x₂, h2⟩ hadj
        rw [addEdgeGraph_adj] at hadj
        rcases hadj with hG | ⟨_, ⟨ha, _⟩ | ⟨ha, _⟩⟩
        · exact K.no_xx x₁ x₂ (h1 ▸ h2 ▸ hG)
        · have := congrArg Subtype.val ha; rw [h1, hδb_fst] at this; cases this
        · have := congrArg Subtype.val ha; rw [h1, hδd_fst] at this; cases this
      · intro x hx w
        rw [addEdgeGraph_adj]; constructor
        · rintro (hG | ⟨_, ⟨ha, _⟩ | ⟨ha, _⟩⟩)
          · exact hG
          · have := congrArg Subtype.val ha; rw [hδb_fst] at this; cases this
          · have := congrArg Subtype.val ha; rw [hδd_fst] at this; cases this
        · exact Or.inl
      · intro x d hd
        let _ := Classical.decEq G_del.Dart
        have hstep : M_mid.rot (dartEquivAddEdge G_del hne_δ hbd_adj (Sum.inl d)) =
            dartEquivAddEdge G_del hne_δ hbd_adj (addChordSumRot M_del δ_b δ_d (Sum.inl d)) := by
          change ((dartEquivAddEdge G_del hne_δ hbd_adj).permCongr
            (addChordSumRot M_del δ_b δ_d))
            (dartEquivAddEdge G_del hne_δ hbd_adj (Sum.inl d)) = _
          rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
        have hne1 : M_del.rot d ≠ δ_b := fun h ↦ by
          have := congrArg Subtype.val (M_del.rot_fst d)
          rw [h, hδb_fst, hd] at this; cases this
        have hne2 : M_del.rot d ≠ δ_d := fun h ↦ by
          have := congrArg Subtype.val (M_del.rot_fst d)
          rw [h, hδd_fst, hd] at this; cases this
        have hrot_inl : addChordSumRot M_del δ_b δ_d (Sum.inl d) = Sum.inl (M_del.rot d) := by
          change Equiv.swap (Sum.inr false) (Sum.inl δ_b)
            (Equiv.swap (Sum.inr true) (Sum.inl δ_d) (Sum.inl (M_del.rot d))) =
            Sum.inl (M_del.rot d)
          rw [Equiv.swap_apply_of_ne_of_ne Sum.inl_ne_inr (fun h ↦ hne2 (Sum.inl.inj h)),
            Equiv.swap_apply_of_ne_of_ne Sum.inl_ne_inr (fun h ↦ hne1 (Sum.inl.inj h))]
        rw [hrot_inl] at hstep
        exact congrArg Dart.toProd hstep
  obtain ⟨G_mid, M_mid, hdel_le, hconn_mid, hbd_mid, hnoxx_mid, hadj_x_mid, hrot_mid⟩ := hmid
  -- Reindex `({v₀}ᶜ) ≃ V ⊕ X'` where `X' := {x : X // x ≠ x₀}`!
  let X' : Type u := {x : X // x ≠ x₀}
  let e_del : ↑({v₀}ᶜ : Set (V ⊕ X)) ≃ V ⊕ X' :=
    { toFun := fun ⟨z, hz⟩ ↦ match z, hz with
        | Sum.inl v, _ => Sum.inl v
        | Sum.inr x, hx => Sum.inr ⟨x, fun hEq ↦ hx (by simp [v₀, hEq])⟩
      invFun := Sum.elim (fun v ↦ ⟨Sum.inl v, by simp [v₀]⟩)
        (fun x ↦ ⟨Sum.inr x.1, fun hEq ↦ x.2 (Sum.inr.inj hEq)⟩)
      left_inv := by rintro ⟨v | x, hz⟩ <;> rfl
      right_inv := by rintro (v | ⟨x, hx⟩) <;> rfl }
  let G0 : SimpleGraph (V ⊕ X') := G_mid.comap e_del.symm
  let iso0 : G_mid ≃g G0 :=
    { toEquiv := e_del
      map_rel_iff' := fun {z₁ z₂} ↦ by
        change G_mid.Adj (e_del.symm (e_del z₁)) (e_del.symm (e_del z₂)) ↔ G_mid.Adj z₁ z₂
        rw [e_del.symm_apply_apply, e_del.symm_apply_apply] }
  let M0 : PlanarMap G0 := M_mid.ofIso iso0
  have hno_xx0 : ∀ x₁ x₂ : X', ¬ G0.Adj (Sum.inr x₁) (Sum.inr x₂) := fun x₁ x₂ hadj ↦
    hnoxx_mid _ _ ⟨x₁.1, rfl⟩ ⟨x₂.1, rfl⟩ hadj
  have hdeg40 : ∀ x : X', (G0.neighborSet (Sum.inr x)).ncard = 4 := fun x ↦ by
    have himg : Subtype.val '' (e_del.symm '' G0.neighborSet (Sum.inr x)) =
        K.G.neighborSet (Sum.inr x.1) := by
      ext z; constructor
      · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
        exact (hadj_x_mid x.1 (fun hEq ↦ x.2 (Sum.inr.inj hEq)) (e_del.symm w)).mp hw
      · intro hz
        have hzv0 : z ≠ v₀ := fun hEq ↦
          K.no_xx x.1 x₀ (by rw [← show z = Sum.inr x₀ from hEq]; exact hz)
        refine ⟨⟨z, hzv0⟩, ⟨e_del ⟨z, hzv0⟩, ?_, e_del.symm_apply_apply _⟩, rfl⟩
        change G_mid.Adj (e_del.symm (Sum.inr x)) (e_del.symm (e_del ⟨z, hzv0⟩))
        rw [e_del.symm_apply_apply]
        exact (hadj_x_mid x.1 (fun hEq ↦ x.2 (Sum.inr.inj hEq)) ⟨z, hzv0⟩).mpr hz
    rw [← K.deg4 x.1, ← himg, Set.ncard_image_of_injective _ Subtype.val_injective,
      Set.ncard_image_of_injective _ e_del.symm.injective]
  have hcardV3 : 3 ≤ Fintype.card V := by rwa [← Nat.card_eq_fintype_card]
  obtain ⟨G', M', hG0G', h2', hno_xx', hadj_x', hrot_x'⟩ :=
    augment_to_two_connected_onePlanar M0 (iso0.connected_iff.mp hconn_mid) hno_xx0 hdeg40 hcardV3
  have hdeg4' : ∀ x : X', (G'.neighborSet (Sum.inr x)).ncard = 4 := fun x ↦ by
    have hEq : G'.neighborSet (Sum.inr x) = G0.neighborSet (Sum.inr x) := by
      ext z; cases z with
      | inl v => exact hadj_x' x v
      | inr y => simp [mem_neighborSet, hno_xx' x y, hno_xx0 x y]
    rw [hEq, hdeg40 x]
  let K' : OnePlanarMap V X' :=
    { G := G', M := M', conn := h2', no_xx := hno_xx', deg4 := hdeg4' }
  have hcardX_lt : Nat.card X' < Nat.card X := by
    have hsub : Subtype.val '' (Set.univ : Set X') ⊂ (Set.univ : Set X) := by
      rw [Set.ssubset_iff_subset_ne]
      refine ⟨Set.subset_univ _, fun hEq ↦ ?_⟩
      have hm : x₀ ∈ Subtype.val '' (Set.univ : Set X') := by rw [hEq]; trivial
      obtain ⟨⟨x, hx⟩, -, hxx⟩ := hm; exact hx hxx
    have hlt := Set.ncard_lt_ncard hsub (Set.toFinite _)
    rwa [Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_univ,
      Set.ncard_univ] at hlt
  have hunc_le : ∀ u v : V, K.G.Adj (Sum.inl u) (Sum.inl v) → K'.G.Adj (Sum.inl u) (Sum.inl v) :=
    fun u v huv ↦ hG0G' (hdel_le huv)
  -- For any `x ≠ x₀`, `K'.M.rot` matches `K.M.rot` on all outgoing darts of `Sum.inr x`!
  have hrot_pres : ∀ (x : X') (d : K.G.Dart), d.fst = Sum.inr x.1 →
      ∀ u v : V, d.snd = Sum.inl u → ((K.M.rot ^ 2) d).snd = Sum.inl v →
      K'.realGraph.Adj u v := by
    intro x d hd u v hu hv
    have hx_ne_v0 : Sum.inr x.1 ≠ v₀ := fun h ↦ x.2 (Sum.inr.inj h)
    have hstep1 : ∀ (d_k : K.G.Dart) (hdk : d_k.fst = Sum.inr x.1),
        let d_del : G_del.Dart := ⟨(⟨d_k.fst, hdk.symm ▸ hx_ne_v0⟩,
          ⟨d_k.snd, fun hEq ↦ K.no_xx x.1 x₀
            (by rw [← hdk, ← show d_k.snd = Sum.inr x₀ from hEq]; exact d_k.adj)⟩), d_k.adj⟩
        let d_0 : G0.Dart := PlanarMap.dartEquivOfIso iso0 ⟨d_del.toProd, hdel_le d_del.adj⟩
        (K'.M.rot ⟨d_0.toProd, hG0G' d_0.adj⟩).snd =
          Sum.inl (K.snd_isLeft (d := K.M.rot d_k) (by rw [K.M.rot_fst, hdk])).choose := by
      intro d_k hdk d_del d_0
      have hd0_f : d_0.fst = Sum.inr x := by
        apply e_del.symm.injective
        dsimp only [d_0]
        change e_del.symm (e_del ⟨d_k.fst, _⟩) = e_del.symm (Sum.inr x)
        rw [e_del.symm_apply_apply]; exact Subtype.ext hdk
      have h1 := congrArg Prod.snd (hrot_x' x d_0 hd0_f)
      have h2 : (M0.rot d_0).snd = e_del (M_mid.rot ⟨d_del.toProd, hdel_le d_del.adj⟩).snd := by
        dsimp only [M0, d_0]; rw [ofIso_rot_dartEquiv iso0 M_mid]; rfl
      have h3 : (M_mid.rot ⟨d_del.toProd, hdel_le d_del.adj⟩).snd = (M_del.rot d_del).snd :=
        congrArg Prod.snd (hrot_mid x.1 d_del hdk)
      have h4 : dartInclCompl v₀ (M_del.rot d_del) = K.M.rot d_k := by
        have hns : (K.M.rot (dartInclCompl v₀ d_del)).snd ≠ v₀ := fun hEq ↦ by
          have hfst : (K.M.rot (dartInclCompl v₀ d_del)).fst = Sum.inr x.1 := by
            rw [K.M.rot_fst]; exact hdk
          exact K.no_xx x.1 x₀ (by
            rw [← hfst, ← show (K.M.rot (dartInclCompl v₀ d_del)).snd = Sum.inr x₀ from hEq]
            exact (K.M.rot (dartInclCompl v₀ d_del)).adj)
        exact dartInclCompl_deleteVertexRot_of_snd_ne K.M (d := d_del) hns
      have h4s : (M_del.rot d_del).snd.1 = (K.M.rot d_k).snd :=
        congrArg (fun a : K.G.Dart ↦ a.snd) h4
      rw [h1, h2, h3]
      have hw := (K.snd_isLeft (d := K.M.rot d_k) (by rw [K.M.rot_fst, hdk])).choose_spec
      apply e_del.symm.injective; rw [e_del.symm_apply_apply]
      apply Subtype.ext; exact h4s.trans hw
    have hadj_xu : K'.G.Adj (Sum.inr x) (Sum.inl u) := hG0G' (hdel_le (by
      change K.G.Adj (Sum.inr x.1) (Sum.inl u); rw [← hd, ← hu]; exact d.adj))
    let d' : K'.G.Dart := ⟨(Sum.inr x, Sum.inl u), hadj_xu⟩
    have hd_r1 := hstep1 d hd
    have h1_w := (K.snd_isLeft (d := K.M.rot d) (by rw [K.M.rot_fst, hd])).choose_spec
    let d_del_0 : G_del.Dart := ⟨(⟨d.fst, hd.symm ▸ hx_ne_v0⟩,
      ⟨d.snd, fun hEq ↦ K.no_xx x.1 x₀
        (by rw [← hd, ← show d.snd = Sum.inr x₀ from hEq]; exact d.adj)⟩), d.adj⟩
    let d_0_0 : G0.Dart := PlanarMap.dartEquivOfIso iso0 ⟨d_del_0.toProd, hdel_le d_del_0.adj⟩
    have hd'_eq : d' = ⟨d_0_0.toProd, hG0G' d_0_0.adj⟩ := by
      apply Dart.ext; apply Prod.ext
      · change Sum.inr x = e_del ⟨d.fst, _⟩
        apply e_del.symm.injective; rw [e_del.symm_apply_apply]; exact Subtype.ext hd.symm
      · change Sum.inl u = e_del ⟨d.snd, _⟩
        apply e_del.symm.injective; rw [e_del.symm_apply_apply]; exact Subtype.ext hu.symm
    have hrot1_s : (K'.M.rot d').snd =
        Sum.inl (K.snd_isLeft (d := K.M.rot d) (by rw [K.M.rot_fst, hd])).choose := by
      rw [hd'_eq]; exact hd_r1
    have hrot_d_f : (K.M.rot d).fst = Sum.inr x.1 := by rw [K.M.rot_fst, hd]
    have hd_r2 := hstep1 (K.M.rot d) hrot_d_f
    let d_del_1 : G_del.Dart := ⟨(⟨(K.M.rot d).fst, hrot_d_f.symm ▸ hx_ne_v0⟩,
      ⟨(K.M.rot d).snd, fun hEq ↦ K.no_xx x.1 x₀
        (by rw [← hrot_d_f, ← show (K.M.rot d).snd = Sum.inr x₀ from hEq]
            exact (K.M.rot d).adj)⟩), (K.M.rot d).adj⟩
    let d_0_1 : G0.Dart := PlanarMap.dartEquivOfIso iso0 ⟨d_del_1.toProd, hdel_le d_del_1.adj⟩
    have hd'1_eq : K'.M.rot d' = ⟨d_0_1.toProd, hG0G' d_0_1.adj⟩ := by
      apply Dart.ext; apply Prod.ext
      · rw [K'.M.rot_fst]; change Sum.inr x = e_del ⟨(K.M.rot d).fst, _⟩
        apply e_del.symm.injective; rw [e_del.symm_apply_apply]
        exact Subtype.ext hrot_d_f.symm
      · rw [hrot1_s]; change Sum.inl _ = e_del ⟨(K.M.rot d).snd, _⟩
        apply e_del.symm.injective; rw [e_del.symm_apply_apply]; exact Subtype.ext h1_w.symm
    have hrot2_s : ((K'.M.rot ^ 2) d').snd = Sum.inl v := by
      rw [pow_two, Perm.mul_apply, hd'1_eq, hd_r2]
      have hw2 := (K.snd_isLeft (d := K.M.rot (K.M.rot d))
        (by rw [K.M.rot_fst, K.M.rot_fst, hd])).choose_spec
      exact congrArg Sum.inl (Sum.inl.inj
        (hw2.symm.trans (by simpa [pow_two, Perm.mul_apply] using hv)))
    exact (K'.realGraph_adj _ _).mpr (Or.inr ⟨x, d', rfl, rfl, hrot2_s⟩)
  have hreal_le : K.realGraph ≤ K'.realGraph := by
    intro u v huv
    rw [OnePlanarMap.realGraph_adj] at huv
    rcases huv with hunc | ⟨x, d, hd_f, hd_s, hd_r⟩
    · exact (K'.realGraph_adj _ _).mpr (Or.inl (hunc_le u v hunc))
    · by_cases hx0 : x = x₀
      · subst hx0
        obtain ⟨k, hk4, hk⟩ := K.exists_rot_pow_lt_four (d := d₀) (d' := d) hd₀ hd_f
        have hcases : k = 0 ∨ k = 2 ∨ k = 1 ∨ k = 3 := by omega
        rcases hcases with rfl | rfl | rfl | rfl
        · -- `d = d₀`: covered by `hcov_dup`!
          rw [pow_zero, Perm.one_apply] at hk; subst hk
          rcases hcov_dup with hunc_d | ⟨x₂, d₂, hx2_ne, hd2_f, hs_eq⟩
          · exact (K'.realGraph_adj _ _).mpr (Or.inl (hunc_le u v (hd_s ▸ hd_r ▸ hunc_d)))
          · obtain ⟨u₂, hu₂⟩ := K.snd_isLeft hd2_f
            obtain ⟨v₂, hv₂⟩ := K.snd_isLeft (d := (K.M.rot ^ 2) d₂)
              (by rw [pow_two, Perm.mul_apply, K.M.rot_fst, K.M.rot_fst, hd2_f])
            have h2 := hrot_pres ⟨x₂, hx2_ne⟩ d₂ hd2_f u₂ v₂ hu₂ hv₂
            rw [hu₂, hv₂, hd_s, hd_r] at hs_eq
            rcases Sym2.eq_iff.mp hs_eq with ⟨h1, h2'⟩ | ⟨h1, h2'⟩
            · rw [← Sum.inl.inj h1, ← Sum.inl.inj h2']; exact h2
            · rw [← Sum.inl.inj h1, ← Sum.inl.inj h2']; exact h2.symm
        · -- `d = (K.M.rot ^ 2) d₀`: reversed duplicate pair, also covered by `hcov_dup`!
          have hr2 : (K.M.rot ^ 2) d = d₀ := by
            rw [← hk, ← Perm.mul_apply, ← pow_add]; exact K.rot_pow_four hd₀
          rw [hr2] at hd_r; rw [← hk] at hd_s
          rcases hcov_dup with hunc_d | ⟨x₂, d₂, hx2_ne, hd2_f, hs_eq⟩
          · exact (K'.realGraph_adj _ _).mpr (Or.inl (hunc_le u v (hd_s ▸ hd_r ▸ hunc_d.symm)))
          · obtain ⟨u₂, hu₂⟩ := K.snd_isLeft hd2_f
            obtain ⟨v₂, hv₂⟩ := K.snd_isLeft (d := (K.M.rot ^ 2) d₂)
              (by rw [pow_two, Perm.mul_apply, K.M.rot_fst, K.M.rot_fst, hd2_f])
            have h2 := hrot_pres ⟨x₂, hx2_ne⟩ d₂ hd2_f u₂ v₂ hu₂ hv₂
            rw [hu₂, hv₂, hd_s, hd_r] at hs_eq
            rcases Sym2.eq_iff.mp hs_eq with ⟨h1, h2'⟩ | ⟨h1, h2'⟩
            · rw [← Sum.inl.inj h1, ← Sum.inl.inj h2']; exact h2.symm
            · rw [← Sum.inl.inj h1, ← Sum.inl.inj h2']; exact h2
        · -- `d = e_b`: covered by the new chord `s(b, d_v)`!
          rw [pow_one] at hk
          have hu_eq : u = b := Sum.inl.inj (hd_s.symm.trans (hk ▸ hb))
          have hv_eq : v = d_v := by
            have h3 : (K.M.rot ^ 2) d = e_d := by
              rw [← hk, ← Perm.mul_apply, ← pow_succ]
            exact Sum.inl.inj (hd_r.symm.trans (h3 ▸ hd_v))
          rw [hu_eq, hv_eq]
          have hbd_G0 : G0.Adj (Sum.inl b) (Sum.inl d_v) := by
            have h1 : e_del.symm (Sum.inl b) = δ_b.fst := Subtype.ext hδb_fst.symm
            have h2 : e_del.symm (Sum.inl d_v) = δ_d.fst := Subtype.ext hδd_fst.symm
            change G_mid.Adj (e_del.symm (Sum.inl b)) (e_del.symm (Sum.inl d_v))
            rw [h1, h2]; exact hbd_mid
          exact (K'.realGraph_adj _ _).mpr (Or.inl (hG0G' hbd_G0))
        · -- `d = e_d`: reversed new chord `s(d_v, b)`!
          have hu_eq : u = d_v := Sum.inl.inj (hd_s.symm.trans (hk ▸ hd_v))
          have hv_eq : v = b := by
            have h5 : (K.M.rot ^ 2) d = e_b := by
              rw [← hk, ← Perm.mul_apply, ← pow_add, show 2 + 3 = 1 + 4 by omega,
                pow_add, Perm.mul_apply, K.rot_pow_four hd₀, pow_one]
            exact Sum.inl.inj (hd_r.symm.trans (h5 ▸ hb))
          rw [hu_eq, hv_eq]
          have hbd_G0 : G0.Adj (Sum.inl b) (Sum.inl d_v) := by
            have h1 : e_del.symm (Sum.inl b) = δ_b.fst := Subtype.ext hδb_fst.symm
            have h2 : e_del.symm (Sum.inl d_v) = δ_d.fst := Subtype.ext hδd_fst.symm
            change G_mid.Adj (e_del.symm (Sum.inl b)) (e_del.symm (Sum.inl d_v))
            rw [h1, h2]; exact hbd_mid
          exact (K'.realGraph_adj _ _).mpr (Or.inl (hG0G' hbd_G0).symm)
      · exact hrot_pres ⟨x, hx0⟩ d hd_f u v hd_s hd_r
  exact ⟨X', inferInstance, K', hcardX_lt, hunc_le, hreal_le⟩

/-- **Exhaustive 5-Case Decomposition for `OnePlanarMap`**: given a `OnePlanarMap V X` with real
outer edge `(u_out, v_out)` and `3 ≤ Nat.card V`, either:
1. `Nat.card V = 3 ∧ IsEmpty X` (base triangle);
2. a redundant crossing is deleted, strictly reducing `Nat.card X`;
3. a real chord is added across a face, strictly reducing `missingRealEdges K`;
4. `K` splits along a real chord `(a, b)` into two strictly smaller `OnePlanarMap`s; or
5. `K` is `3`-connected, all crossing faces are triangles, and no crossed edge is duplicated
   (ready for Bekos's Lemma 7, `bekos_lemma7_delete_crossings`). -/
theorem onePlanarMap_cases [Finite V] [Finite X]
    (K : OnePlanarMap V X) (u_out v_out : V) (hout : K.G.Adj (Sum.inl u_out) (Sum.inl v_out))
    (hcard3 : 3 ≤ Nat.card V) :
    (Nat.card V = 3 ∧ IsEmpty X) ∨
    (∃ (X' : Type u) (_ : Finite X') (K' : OnePlanarMap V X'),
      Nat.card X' < Nat.card X ∧
      (∀ u v : V, K.G.Adj (Sum.inl u) (Sum.inl v) → K'.G.Adj (Sum.inl u) (Sum.inl v)) ∧
      K.realGraph ≤ K'.realGraph) ∨
    (∃ K' : OnePlanarMap V X,
      missingRealEdges K' < missingRealEdges K ∧
      (∀ u v : V, K.G.Adj (Sum.inl u) (Sum.inl v) → K'.G.Adj (Sum.inl u) (Sum.inl v)) ∧
      K.realGraph ≤ K'.realGraph) ∨
    (∃ (V₁ X₁ V₂ X₂ : Type u) (_ : Finite V₁) (_ : Finite X₁) (_ : Finite V₂) (_ : Finite X₂)
      (ι₁ : V₁ → V) (ι₂ : V₂ → V) (K₁ : OnePlanarMap V₁ X₁) (K₂ : OnePlanarMap V₂ X₂)
      (a b : V),
      Function.Injective ι₁ ∧ Function.Injective ι₂ ∧
      3 ≤ Nat.card V₁ ∧ 3 ≤ Nat.card V₂ ∧
      Nat.card V₁ < Nat.card V ∧ Nat.card V₂ < Nat.card V ∧
      Nat.card X₁ ≤ Nat.card X ∧ Nat.card X₂ ≤ Nat.card X ∧
      Set.range ι₁ ∪ Set.range ι₂ = Set.univ ∧
      Set.range ι₁ ∩ Set.range ι₂ = {a, b} ∧
      (∃ u₁ v₁ : V₁, ι₁ u₁ = u_out ∧ ι₁ v₁ = v_out ∧ K₁.G.Adj (Sum.inl u₁) (Sum.inl v₁)) ∧
      (∃ a₁ b₁ : V₁, ι₁ a₁ = a ∧ ι₁ b₁ = b ∧ K₁.G.Adj (Sum.inl a₁) (Sum.inl b₁)) ∧
      (∃ a₂ b₂ : V₂, ι₂ a₂ = a ∧ ι₂ b₂ = b ∧ K₂.G.Adj (Sum.inl a₂) (Sum.inl b₂)) ∧
      (∀ u v : V, K.G.Adj (Sum.inl u) (Sum.inl v) →
        (∃ u' v' : V₁, ι₁ u' = u ∧ ι₁ v' = v ∧ K₁.G.Adj (Sum.inl u') (Sum.inl v')) ∨
        (∃ u' v' : V₂, ι₂ u' = u ∧ ι₂ v' = v ∧ K₂.G.Adj (Sum.inl u') (Sum.inl v'))) ∧
      (∀ u v : V, K.realGraph.Adj u v →
        (∃ u' v' : V₁, ι₁ u' = u ∧ ι₁ v' = v ∧ K₁.realGraph.Adj u' v') ∨
        (∃ u' v' : V₂, ι₂ u' = u ∧ ι₂ v' = v ∧ K₂.realGraph.Adj u' v'))) ∨
    (K.G.IsVertexConnected 3 ∧
      (∀ (x : X) (d : K.G.Dart), d.fst = Sum.inr x → faceLen K.M d = 3) ∧
      (∀ (x : X) (d : K.G.Dart), d.fst = Sum.inr x → ¬ K.G.Adj d.snd ((K.M.rot ^ 2) d).snd) ∧
      (∀ (x₁ x₂ : X) (d₁ d₂ : K.G.Dart),
        d₁.fst = Sum.inr x₁ → d₂.fst = Sum.inr x₂ →
        s(d₁.snd, ((K.M.rot ^ 2) d₁).snd) = s(d₂.snd, ((K.M.rot ^ 2) d₂).snd) → x₁ = x₂)) := by
  classical
  -- Case 1: `Nat.card V = 3`.
  by_cases hV3 : Nat.card V = 3
  · left; refine ⟨hV3, ⟨fun x ↦ ?_⟩⟩
    have hsub : K.G.neighborSet (Sum.inr x) ⊆ Sum.inl '' (Set.univ : Set V) := by
      intro z hz; cases z with
      | inl v => exact ⟨v, Set.mem_univ v, rfl⟩
      | inr y => exact (K.no_xx x y hz).elim
    have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [K.deg4 x, Set.ncard_image_of_injective _ Sum.inl_injective, Set.ncard_univ] at hle
    omega
  have hV4 : 4 ≤ Nat.card V := by omega
  -- Case 2a: some crossed edge already exists as an uncrossed edge.
  by_cases hdup1 : ∃ (x : X) (d : K.G.Dart),
      d.fst = Sum.inr x ∧ K.G.Adj d.snd ((K.M.rot ^ 2) d).snd
  · obtain ⟨x₀, d₀, hd₀, hadj⟩ := hdup1
    exact Or.inr (Or.inl (delete_redundant_crossing K hcard3 x₀ d₀ hd₀ (Or.inl hadj)))
  push Not at hdup1
  -- Case 2b: two distinct crossings share a crossed edge.
  by_cases hdup2 : ∃ (x₁ x₂ : X) (d₁ d₂ : K.G.Dart),
      x₁ ≠ x₂ ∧ d₁.fst = Sum.inr x₁ ∧ d₂.fst = Sum.inr x₂ ∧
      s(d₁.snd, ((K.M.rot ^ 2) d₁).snd) = s(d₂.snd, ((K.M.rot ^ 2) d₂).snd)
  · obtain ⟨x₁, x₂, d₁, d₂, hne, hd1, hd2, hEq⟩ := hdup2
    exact Or.inr (Or.inl (delete_redundant_crossing K hcard3 x₁ d₁ hd1
      (Or.inr ⟨x₂, d₂, hne.symm, hd2, hEq.symm⟩)))
  push Not at hdup2
  -- Case 3: some crossing face has length `≠ 3` (hence `≥ 4`).
  by_cases hkite3 : ∀ (x : X) (d : K.G.Dart), d.fst = Sum.inr x → faceLen K.M d = 3
  · -- Case 5: already 3-connected!
    by_cases h3 : K.G.IsVertexConnected 3
    · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨h3, hkite3, hdup1, ?_⟩)))
      intro x₁ x₂ d₁ d₂ h1 h2 hEq
      by_contra hne; exact hdup2 x₁ x₂ d₁ d₂ hne h1 h2 hEq
    -- Case 4: `¬ K.G.IsVertexConnected 3`, with all crossing faces triangles!
    let _ := Fintype.ofFinite V
    let _ := Fintype.ofFinite X
    have hcard_enat : (3 : ENat) + 1 ≤ ENat.card (V ⊕ X) := by
      rw [ENat.card_eq_coe_fintype_card, Fintype.card_sum]
      have : 4 ≤ Fintype.card V := by rwa [← Nat.card_eq_fintype_card]
      exact_mod_cast (show 3 + 1 ≤ Fintype.card V + Fintype.card X by omega)
    rw [isVertexConnected_iff] at h3; push Not at h3
    obtain ⟨s, hs_lt, hdisc⟩ := h3 hcard_enat
    have hs_ge2 : (2 : ENat) ≤ s.encard := by
      by_contra hlt2; push Not at hlt2
      exact hdisc ((isVertexConnected_iff.mp K.conn).2 hlt2)
    have hs_eq2 : s.encard = 2 := by
      have hfin := Set.toFinite s
      rw [← hfin.cast_ncard_eq] at hs_lt hs_ge2 ⊢
      have h1 : s.ncard < 3 := by exact_mod_cast hs_lt
      have h2' : 2 ≤ s.ncard := by exact_mod_cast hs_ge2
      exact_mod_cast (show s.ncard = 2 by omega)
    obtain ⟨s₁, s₂, hs12_ne, rfl⟩ := Set.encard_eq_two.mp hs_eq2
    -- Every crossing `x` has all 4 kite edges (`K.G.Adj d.snd (K.M.rot d).snd`), so neither `s₁`
    -- nor `s₂` can be `Sum.inr x`!
    have hkite_edge : ∀ (x : X) (d : K.G.Dart), d.fst = Sum.inr x →
        K.G.Adj d.snd (K.M.rot d).snd := by
      intro x d hd
      have hsf : K.M.SameFace d.symm (K.M.rot d) :=
        ⟨1, by rw [zpow_one, K.M.facePerm_apply, Dart.symm_symm]⟩
      have hlen3 : faceLen K.M d.symm = 3 :=
        (faceLen_of_sameFace K.M hsf).trans (hkite3 x (K.M.rot d) (by rw [K.M.rot_fst, hd]))
      have hper3 : (K.M.facePerm ^ 3) d.symm = d.symm := by
        simpa [hlen3] using facePerm_pow_faceLen K.M d.symm
      have h1 : K.M.facePerm d.symm = K.M.rot d := by
        rw [K.M.facePerm_apply, Dart.symm_symm]
      let d2 := K.M.facePerm (K.M.rot d)
      have h2_fst : d2.fst = (K.M.rot d).snd := K.M.facePerm_fst _
      have h2_snd : d2.snd = d.snd := by
        have h3eq : K.M.facePerm d2 = d.symm := by
          dsimp only [d2]; rw [← h1]
          rw [show (3 : ℕ) = 1 + 1 + 1 from rfl, pow_add, pow_add, pow_one,
            Perm.mul_apply, Perm.mul_apply] at hper3
          exact hper3
        have := K.M.facePerm_fst d2; rw [h3eq] at this; exact this.symm
      exact (h2_fst ▸ h2_snd ▸ d2.adj).symm
    have hnot_sep_inr : ∀ (x : X) (w : V ⊕ X),
        (K.G.induce ({Sum.inr x, w}ᶜ : Set (V ⊕ X))).Preconnected := by
      intro x w
      have hGw_conn : (K.G.induce ({w}ᶜ : Set (V ⊕ X))).Preconnected := by
        apply (isVertexConnected_iff.mp K.conn).2
        rw [← (Set.finite_singleton w).cast_ncard_eq, Set.ncard_singleton]; norm_num
      have hbypass : ∀ (a b : V ⊕ X) (ha : a ∈ ({Sum.inr x, w}ᶜ : Set (V ⊕ X)))
          (hb : b ∈ ({Sum.inr x, w}ᶜ : Set (V ⊕ X))),
          K.G.Adj (Sum.inr x) a → K.G.Adj (Sum.inr x) b →
          (K.G.induce ({Sum.inr x, w}ᶜ : Set (V ⊕ X))).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
        intro a b ha hb hxa hxb
        let da : K.G.Dart := ⟨(Sum.inr x, a), hxa⟩
        let db : K.G.Dart := ⟨(Sum.inr x, b), hxb⟩
        obtain ⟨k, hk4, hk⟩ := K.exists_rot_pow_lt_four (d := da) (d' := db) rfl rfl
        let p_in (i : ℕ) : V ⊕ X := ((K.M.rot ^ i) da).snd
        have hp_fst : ∀ i : ℕ, ((K.M.rot ^ i) da).fst = Sum.inr x := fun i ↦ by
          induction i with
          | zero => rfl
          | succ i ih => rw [pow_succ', Perm.mul_apply, K.M.rot_fst, ih]
        have hp_ne_x : ∀ i : ℕ, p_in i ≠ Sum.inr x := fun i hEq ↦
          ((K.M.rot ^ i) da).adj.ne ((hp_fst i).trans hEq.symm)
        have hp_adj : ∀ i : ℕ, K.G.Adj (p_in i) (p_in (i + 1)) := fun i ↦ by
          simpa [p_in, pow_succ', Perm.mul_apply] using hkite_edge x ((K.M.rot ^ i) da) (hp_fst i)
        have hwalk_arc : ∀ (m n : ℕ), m ≤ n → (∀ i, m ≤ i → i ≤ n → p_in i ≠ w) →
            ∀ (hm : p_in m ∈ ({Sum.inr x, w}ᶜ : Set (V ⊕ X)))
              (hn : p_in n ∈ ({Sum.inr x, w}ᶜ : Set (V ⊕ X))),
            (K.G.induce ({Sum.inr x, w}ᶜ : Set (V ⊕ X))).Reachable ⟨p_in m, hm⟩ ⟨p_in n, hn⟩ := by
          intro m n hmn
          induction n with
          | zero =>
            intro _ hm hn
            have hm0 : m = 0 := by omega
            subst hm0; exact Reachable.refl _
          | succ n ihn =>
            intro hav hm hn
            by_cases hEq : m = n + 1
            · subst hEq; exact Reachable.refl _
            · have hn_mem : p_in n ∈ ({Sum.inr x, w}ᶜ : Set (V ⊕ X)) := by
                rintro (h | h)
                · exact hp_ne_x n h
                · exact hav n (by omega) (by omega) h
              exact (ihn (by omega) (fun i h1 h2 ↦ hav i h1 (by omega)) hm hn_mem).trans
                (Adj.reachable (hp_adj n))
        have hp0 : p_in 0 = a := rfl
        have hpk : p_in k = b := by dsimp only [p_in]; rw [hk]
        have hp4 : p_in 4 = a := by dsimp only [p_in]; rw [K.rot_pow_four rfl]
        by_cases hfwd : ∀ i, 0 ≤ i → i ≤ k → p_in i ≠ w
        · have h := hwalk_arc 0 k (by omega) hfwd (hp0.symm ▸ ha) (hpk.symm ▸ hb)
          convert h using 1
          · apply Subtype.ext; exact hp0.symm
          · apply Subtype.ext; exact hpk.symm
        · push Not at hfwd
          obtain ⟨i₀, -, hi₀k, hi₀w⟩ := hfwd
          have hi₀_pos : 0 < i₀ := by
            by_contra h0; have : i₀ = 0 := by omega
            rw [this, hp0] at hi₀w; exact ha (Or.inr hi₀w)
          have hi₀_lt : i₀ < k := by
            by_contra hge; have : i₀ = k := by omega
            rw [this, hpk] at hi₀w; exact hb (Or.inr hi₀w)
          have hbwd : ∀ j, k ≤ j → j ≤ 4 → p_in j ≠ w := fun j hkj hj4 hjw ↦ by
            have heq : p_in j = p_in i₀ := hjw.trans hi₀w.symm
            by_cases hj4' : j = 4
            · subst hj4'; rw [hp4] at heq
              exact K.rot_pow_snd_ne (d := da) rfl (i := 0) (j := i₀)
                (by omega) (by omega) (by omega) heq
            · exact K.rot_pow_snd_ne (d := da) rfl (i := j) (j := i₀)
                (by omega) (by omega) (by omega) heq
          have h := (hwalk_arc k 4 (by omega) hbwd (hpk.symm ▸ hb) (hp4.symm ▸ ha)).symm
          convert h using 1
          · apply Subtype.ext; exact hp4.symm
          · apply Subtype.ext; exact hpk.symm
      rintro ⟨a, ha⟩ ⟨b, hb⟩
      obtain ⟨p⟩ := hGw_conn ⟨a, fun h ↦ ha (Or.inr h)⟩ ⟨b, fun h ↦ hb (Or.inr h)⟩
      have hlift : ∀ (L : ℕ) {z₁ z₂ : ↑({w}ᶜ : Set (V ⊕ X))}
          (q : (K.G.induce ({w}ᶜ : Set (V ⊕ X))).Walk z₁ z₂), q.length ≤ L →
          ∀ (h1 : z₁.1 ∈ ({Sum.inr x, w}ᶜ : Set (V ⊕ X)))
            (h2 : z₂.1 ∈ ({Sum.inr x, w}ᶜ : Set (V ⊕ X))),
          (K.G.induce ({Sum.inr x, w}ᶜ : Set (V ⊕ X))).Reachable ⟨z₁.1, h1⟩ ⟨z₂.1, h2⟩ := by
        intro L; induction L with
        | zero =>
          intro z₁ z₂ q hq0 h1 h2; cases q with
          | nil => exact Reachable.refl _
          | cons _ _ => simp at hq0
        | succ L ihL =>
          intro z₁ z₂ q hqL h1 h2; cases q with
          | nil => exact Reachable.refl _
          | @cons _ d _ hzd tail =>
            by_cases hdx : d.1 = Sum.inr x
            · cases tail with
              | nil => exact (h2 (Or.inl hdx)).elim
              | @cons _ f _ hdf tail' =>
                have hf_ne_x : f.1 ≠ Sum.inr x := fun hEq ↦
                  hdf.ne (Subtype.ext (hdx.trans hEq.symm))
                have hf_mem : f.1 ∈ ({Sum.inr x, w}ᶜ : Set (V ⊕ X)) := by
                  rintro (h | h)
                  · exact hf_ne_x h
                  · exact f.2 h
                exact (hbypass z₁.1 f.1 h1 hf_mem (hdx ▸ hzd.symm) (hdx ▸ hdf)).trans
                  (ihL tail' (by simp at hqL; omega) hf_mem h2)
            · have hd_mem : d.1 ∈ ({Sum.inr x, w}ᶜ : Set (V ⊕ X)) := by
                rintro (h | h)
                · exact hdx h
                · exact d.2 h
              exact (Adj.reachable (show (K.G.induce ({Sum.inr x, w}ᶜ : Set (V ⊕ X))).Adj
                ⟨z₁.1, h1⟩ ⟨d.1, hd_mem⟩ from hzd)).trans
                (ihL tail (by simp at hqL; omega) hd_mem h2)
      exact hlift p.length p le_rfl ha hb
    -- Therefore `s₁ = Sum.inl u` and `s₂ = Sum.inl v`!
    obtain ⟨u, rfl⟩ : ∃ u : V, s₁ = Sum.inl u := by
      cases s₁ with
      | inl u => exact ⟨u, rfl⟩
      | inr x => exact (hdisc (hnot_sep_inr x s₂)).elim
    obtain ⟨v, rfl⟩ : ∃ v : V, s₂ = Sum.inl v := by
      cases s₂ with
      | inl v => exact ⟨v, rfl⟩
      | inr x =>
        rw [Set.pair_comm] at hdisc
        exact (hdisc (hnot_sep_inr x (Sum.inl u))).elim
    have huv_ne : u ≠ v := fun h ↦ hs12_ne (congrArg Sum.inl h)
    -- Partition `{inl u, inl v}ᶜ` into nonempty `A` and `B` with no `K.G`-edge between `A` and `B`!
    have hne_c : ({Sum.inl u, Sum.inl v}ᶜ : Set (V ⊕ X)).Nonempty := by
      have hlt : ({Sum.inl u, Sum.inl v} : Set (V ⊕ X)).ncard < (Set.univ : Set (V ⊕ X)).ncard := by
        rw [Set.ncard_pair hs12_ne, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_sum]
        have : 4 ≤ Fintype.card V := by rwa [← Nat.card_eq_fintype_card]
        omega
      have hss : ({Sum.inl u, Sum.inl v} : Set (V ⊕ X)) ⊂ Set.univ :=
        Set.ssubset_iff_subset_ne.mpr ⟨Set.subset_univ _, fun hEq ↦ by
          rw [hEq] at hlt; exact lt_irrefl _ hlt⟩
      obtain ⟨z, _, hz⟩ := Set.exists_of_ssubset hss; exact ⟨z, hz⟩
    obtain ⟨a₀, ha₀⟩ := hne_c
    let G_uv := K.G.induce ({Sum.inl u, Sum.inl v}ᶜ : Set (V ⊕ X))
    let A : Set (V ⊕ X) :=
      {z | ∃ hz : z ∈ ({Sum.inl u, Sum.inl v}ᶜ : Set (V ⊕ X)), G_uv.Reachable ⟨a₀, ha₀⟩ ⟨z, hz⟩}
    let B : Set (V ⊕ X) := {z | z ∈ ({Sum.inl u, Sum.inl v}ᶜ : Set (V ⊕ X)) ∧ z ∉ A}
    have hAne : A.Nonempty := ⟨a₀, ha₀, Reachable.refl _⟩
    have hBne : B.Nonempty := by
      by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
      apply hdisc; intro x y
      have hx : x.1 ∈ A := by
        by_contra hnx; exact Set.eq_empty_iff_forall_notMem.mp hemp x.1 ⟨x.2, hnx⟩
      have hy : y.1 ∈ A := by
        by_contra hny; exact Set.eq_empty_iff_forall_notMem.mp hemp y.1 ⟨y.2, hny⟩
      exact hx.choose_spec.symm.trans hy.choose_spec
    have hno_AB : ∀ ⦃x y : V ⊕ X⦄, x ∈ A → y ∈ B → ¬ K.G.Adj x y := fun x y hx hy hadj ↦
      hy.2 ⟨hy.1, hx.choose_spec.trans (Adj.reachable hadj)⟩
    have hdisj_AB : Disjoint A B := Set.disjoint_left.mpr fun _ hA hB ↦ hB.2 hA
    -- `Sum.inl u` has neighbors in BOTH `A` and `B`!
    have hu_adj_side : ∀ (S_side : Set (V ⊕ X)), S_side.Nonempty →
        (∀ z ∈ S_side, z ∈ ({Sum.inl u, Sum.inl v}ᶜ : Set (V ⊕ X))) →
        (∀ z₁ z₂, z₁ ∈ S_side → z₂ ∈ ({Sum.inl u, Sum.inl v}ᶜ : Set (V ⊕ X)) →
          K.G.Adj z₁ z₂ → z₂ ∈ S_side) →
        ∃ z ∈ S_side, K.G.Adj (Sum.inl u) z := by
      intro S_side ⟨z₀, hz₀⟩ hsub_c hclosed
      have hGv_conn : (K.G.induce ({Sum.inl v}ᶜ : Set (V ⊕ X))).Preconnected := by
        apply (isVertexConnected_iff.mp K.conn).2
        rw [← (Set.finite_singleton (Sum.inl v : V ⊕ X)).cast_ncard_eq, Set.ncard_singleton]
        norm_num
      have hz₀v : z₀ ≠ Sum.inl v := fun h ↦ hsub_c z₀ hz₀ (Or.inr h)
      obtain ⟨p⟩ := hGv_conn ⟨z₀, hz₀v⟩ ⟨Sum.inl u, hs12_ne⟩
      have hback : ∀ {w₁ w₂ : ↑({Sum.inl v}ᶜ : Set (V ⊕ X))}
          (q : (K.G.induce ({Sum.inl v}ᶜ : Set (V ⊕ X))).Walk w₁ w₂),
          w₂.1 = Sum.inl u → w₁.1 ∈ S_side → ∃ z ∈ S_side, K.G.Adj (Sum.inl u) z := by
        intro w₁ w₂ q; induction q with
        | nil => intro hu1 hw1; exact (hsub_c _ hw1 (Or.inl hu1)).elim
        | @cons c d e hcd tail ih =>
          intro heu hcS
          by_cases hdu : d.1 = Sum.inl u
          · exact ⟨c.1, hcS, hdu ▸ hcd.symm⟩
          · have hdc : d.1 ∈ ({Sum.inl u, Sum.inl v}ᶜ : Set (V ⊕ X)) := by
              rintro (h | h)
              · exact hdu h
              · exact d.2 h
            exact ih heu (hclosed c.1 d.1 hcS hdc hcd)
      exact hback p rfl hz₀
    obtain ⟨a_u, ha_uA, hua⟩ := hu_adj_side A hAne (fun _ h ↦ h.choose)
      (fun _ _ h1 hc hadj ↦ ⟨hc, h1.choose_spec.trans (Adj.reachable hadj)⟩)
    obtain ⟨b_u', hb_uB, hub⟩ := hu_adj_side B hBne (fun _ h ↦ h.1)
      (fun _ _ h1 hc hadj ↦ ⟨hc, fun h2A ↦ hno_AB h2A h1 hadj.symm⟩)
    -- Helper: given an `A ↔ B` transition `d₁ → d₂ = K.M.rot d₁` at `Sum.inl u`, find `b_w` on
    -- `d₂`'s face with `b_w.fst = Sum.inl v`!
    have hex_bw : ∀ (d₁ d₂ : K.G.Dart), d₁.fst = Sum.inl u → d₂.fst = Sum.inl u →
        K.M.rot d₁ = d₂ →
        ((d₁.snd ∈ A ∧ d₂.snd ∈ B) ∨ (d₁.snd ∈ B ∧ d₂.snd ∈ A)) →
        ∃ b_w : K.G.Dart, K.M.SameFace d₂ b_w ∧ b_w.fst = Sum.inl v := by
      intro d₁ d₂ hf1 hf2 hrot12 hside
      have hwalk_v : ∀ (S₁ S₂ : Set (V ⊕ X)),
          (∀ z : V ⊕ X, z ≠ Sum.inl u → z ≠ Sum.inl v → z ∈ S₁ ∨ z ∈ S₂) →
          Disjoint S₁ S₂ → (∀ ⦃x y⦄, x ∈ S₁ → y ∈ S₂ → ¬ K.G.Adj x y) →
          d₁.snd ∈ S₁ → d₂.snd ∈ S₂ →
          ∃ b_w : K.G.Dart, K.M.SameFace d₂ b_w ∧ b_w.fst = Sum.inl v := by
        intro S₁ S₂ hcov_S hdisj_S hno_S hs1 hs2
        let L := faceLen K.M d₂
        have hL3 : 3 ≤ L := three_le_faceLen K.conn K.M d₂
        have hlast : (K.M.facePerm ^ (L - 1)) d₂ = d₁.symm := by
          apply K.M.facePerm.injective
          rw [← Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel (by omega),
            facePerm_pow_faceLen K.M d₂, K.M.facePerm_apply, Dart.symm_symm, hrot12]
        let T := (Finset.range L).filter fun i ↦ 1 ≤ i ∧ ((K.M.facePerm ^ i) d₂).fst ∉ S₂
        have hTne : T.Nonempty := by
          refine ⟨L - 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, ?_⟩⟩
          rw [hlast]; exact fun h2 ↦ Set.disjoint_left.mp hdisj_S hs1 h2
        set j := T.min' hTne
        have hj_mem : j ∈ T := Finset.min'_mem T hTne
        rw [Finset.mem_filter] at hj_mem
        have hj_lt : j < L := Finset.mem_range.mp hj_mem.1
        have hj_ge2 : 2 ≤ j := by
          by_contra hlt; have hj1 : j = 1 := by omega
          have h1 : ((K.M.facePerm ^ 1) d₂).fst = d₂.snd := by
            rw [pow_one, K.M.facePerm_fst]
          exact hj_mem.2.2 (by rw [hj1, h1]; exact hs2)
        have hprev_S2 : ((K.M.facePerm ^ (j - 1)) d₂).fst ∈ S₂ := by
          by_contra hnot2
          have hm : j - 1 ∈ T := Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (by omega), by omega, hnot2⟩
          have := Finset.min'_le T (j - 1) hm; omega
        have hadj_j : K.G.Adj ((K.M.facePerm ^ (j - 1)) d₂).fst ((K.M.facePerm ^ j) d₂).fst := by
          have hstep : ((K.M.facePerm ^ j) d₂).fst = ((K.M.facePerm ^ (j - 1)) d₂).snd := by
            rw [show j = (j - 1) + 1 by omega]; exact facePerm_pow_fst_succ K.M d₂ (j - 1)
          rw [hstep]; exact ((K.M.facePerm ^ (j - 1)) d₂).adj
        have hw_ne_u : ((K.M.facePerm ^ j) d₂).fst ≠ Sum.inl u := fun hEq ↦ by
          have hsf : K.M.SameFace d₂ ((K.M.facePerm ^ j) d₂) := ⟨(j : ℤ), by rw [zpow_natCast]⟩
          have hdeq := K.M.eq_of_sameFace_of_fst_eq K.conn hsf (hf2.trans hEq.symm)
          have := facePerm_pow_injOn K.M d₂ (i := 0) (j := j) (by omega) hj_lt
            (by simpa [pow_zero] using hdeq)
          omega
        have hw_eq_v : ((K.M.facePerm ^ j) d₂).fst = Sum.inl v := by
          by_contra hnev
          rcases hcov_S _ hw_ne_u hnev with h1 | h2
          · exact hno_S h1 hprev_S2 hadj_j.symm
          · exact hj_mem.2.2 h2
        exact ⟨(K.M.facePerm ^ j) d₂, ⟨(j : ℤ), by rw [zpow_natCast]⟩, hw_eq_v⟩
      have hcov_AB : ∀ z : V ⊕ X, z ≠ Sum.inl u → z ≠ Sum.inl v → z ∈ A ∨ z ∈ B := fun z h1 h2 ↦ by
        have hzc : z ∈ ({Sum.inl u, Sum.inl v}ᶜ : Set (V ⊕ X)) := by
          rintro (h | h)
          · exact h1 h
          · exact h2 h
        by_cases hzA : z ∈ A
        · exact Or.inl hzA
        · exact Or.inr ⟨hzc, hzA⟩
      rcases hside with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hwalk_v A B hcov_AB hdisj_AB hno_AB h1 h2
      · exact hwalk_v B A (fun z h1' h2' ↦ (hcov_AB z h1' h2').symm) hdisj_AB.symm
          (fun _ _ hB hA hadj ↦ hno_AB hA hB hadj.symm) h1 h2
    -- Subcase 4a (`¬ K.G.Adj (Sum.inl u) (Sum.inl v)`): add real chord `s(u, v)`!
    by_cases huv_adj : K.G.Adj (Sum.inl u) (Sum.inl v)
    · -- Subcase 4b (`K.G.Adj (Sum.inl u) (Sum.inl v)`): split along chord `e = (inl u → inl v)`!
      let e : K.G.Dart := ⟨(Sum.inl u, Sum.inl v), huv_adj⟩
      let dA : K.G.Dart := ⟨(Sum.inl u, a_u), hua⟩
      let dB : K.G.Dart := ⟨(Sum.inl u, b_u'), hub⟩
      have : Finite K.G.Dart := K.M.finite_dart
      let deg := Function.minimalPeriod K.M.rot e
      have hdeg_pos : 0 < deg :=
        Function.minimalPeriod_pos_of_mem_periodicPts (mem_periodicPts_perm_of_finite K.M.rot e)
      have hpow_fst : ∀ r : ℕ, ((K.M.rot ^ r) e).fst = Sum.inl u := fun r ↦ by
        induction r with
        | zero => rfl
        | succ r ih => rw [pow_succ', Perm.mul_apply, K.M.rot_fst, ih]
      have hpow_ne_e : ∀ r : ℕ, 1 ≤ r → r < deg → (K.M.rot ^ r) e ≠ e := fun r hr1 hrlt hEq ↦ by
        have hper : Function.IsPeriodicPt K.M.rot r e := hEq
        have := hper.minimalPeriod_le (by omega); omega
      have hpow_side : ∀ r : ℕ, 1 ≤ r → r < deg →
          ((K.M.rot ^ r) e).snd ∈ A ∨ ((K.M.rot ^ r) e).snd ∈ B := fun r hr1 hrlt ↦ by
        have hne_u : ((K.M.rot ^ r) e).snd ≠ Sum.inl u := fun h ↦
          ((K.M.rot ^ r) e).adj.ne ((hpow_fst r).trans h.symm)
        have hne_v : ((K.M.rot ^ r) e).snd ≠ Sum.inl v := fun h ↦
          hpow_ne_e r hr1 hrlt (Dart.ext _ _ (Prod.ext (hpow_fst r) h))
        have hzc : ((K.M.rot ^ r) e).snd ∈ ({Sum.inl u, Sum.inl v}ᶜ : Set (V ⊕ X)) := by
          rintro (h | h)
          · exact hne_u h
          · exact hne_v h
        by_cases hA : ((K.M.rot ^ r) e).snd ∈ A
        · exact Or.inl hA
        · exact Or.inr ⟨hzc, hA⟩
      have hex_idx : ∀ d : K.G.Dart, d.fst = Sum.inl u →
          ∃ r < deg, (K.M.rot ^ r) e = d := fun d hd ↦ by
        obtain ⟨k, hk⟩ := (sameCycle_iff_exists_nat_pow_of_finite K.M.rot e d).mp
          (K.M.sameCycle_of_fst_eq e d hd.symm)
        refine ⟨k % deg, Nat.mod_lt k hdeg_pos, ?_⟩
        have hmod : (K.M.rot ^ (k % deg)) e = (K.M.rot ^ k) e :=
          Function.iterate_mod_minimalPeriod_eq (f := K.M.rot) (x := e) (n := k)
        exact hmod.trans hk
      obtain ⟨rA, hrA_lt, hrA⟩ := hex_idx dA rfl
      obtain ⟨rB, hrB_lt, hrB⟩ := hex_idx dB rfl
      have hrA_pos : 1 ≤ rA := by
        by_contra h0; have h0' : rA = 0 := by omega
        rw [h0', pow_zero, Perm.one_apply] at hrA
        have : (Sum.inl v : V ⊕ X) = a_u := congrArg (fun d : K.G.Dart ↦ d.snd) hrA
        exact ha_uA.choose (Or.inr this.symm)
      have hrB_pos : 1 ≤ rB := by
        by_contra h0; have h0' : rB = 0 := by omega
        rw [h0', pow_zero, Perm.one_apply] at hrB
        have : (Sum.inl v : V ⊕ X) = b_u' := congrArg (fun d : K.G.Dart ↦ d.snd) hrB
        exact hb_uB.1 (Or.inr this.symm)
      have hrA_ne_rB : rA ≠ rB := fun hEq ↦ by
        rw [hEq] at hrA
        have : b_u' = a_u := congrArg (fun d : K.G.Dart ↦ d.snd) (hrB.symm.trans hrA)
        exact hb_uB.2 (this ▸ ha_uA)
      -- Find adjacent transition `d₁ → d₂ = K.M.rot d₁` strictly inside `{1, ..., deg - 1}`!
      have hex_trans_avoid : ∃ (d₁ d₂ : K.G.Dart),
          d₁.fst = Sum.inl u ∧ d₂.fst = Sum.inl u ∧ K.M.rot d₁ = d₂ ∧
          d₁ ≠ e ∧ d₂ ≠ e ∧
          ((d₁.snd ∈ A ∧ d₂.snd ∈ B) ∨ (d₁.snd ∈ B ∧ d₂.snd ∈ A)) := by
        have hfind : ∀ (r₁ r₂ : ℕ) (S₁ S₂ : Set (V ⊕ X)),
            1 ≤ r₁ → r₁ < r₂ → r₂ < deg → Disjoint S₁ S₂ →
            (∀ r, 1 ≤ r → r < deg → ((K.M.rot ^ r) e).snd ∈ S₁ ∨ ((K.M.rot ^ r) e).snd ∈ S₂) →
            ((K.M.rot ^ r₁) e).snd ∈ S₁ → ((K.M.rot ^ r₂) e).snd ∈ S₂ →
            ∃ (d₁ d₂ : K.G.Dart), d₁.fst = Sum.inl u ∧ d₂.fst = Sum.inl u ∧ K.M.rot d₁ = d₂ ∧
              d₁ ≠ e ∧ d₂ ≠ e ∧ d₁.snd ∈ S₁ ∧ d₂.snd ∈ S₂ := by
          intro r₁ r₂ S₁ S₂ hr1 h12 hr2 hdisj hcov hS1 hS2
          let T := (Finset.range (r₂ + 1)).filter fun r ↦ r₁ ≤ r ∧ ((K.M.rot ^ r) e).snd ∈ S₂
          have hTne : T.Nonempty :=
            ⟨r₂, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, hS2⟩⟩
          set j := T.min' hTne
          have hj_mem : j ∈ T := Finset.min'_mem T hTne
          rw [Finset.mem_filter] at hj_mem
          have hj_lt : j < deg := by have := Finset.mem_range.mp hj_mem.1; omega
          have hj_gt : r₁ < j := by
            by_contra hle; have hEq : j = r₁ := by omega
            have h2 := hj_mem.2.2; rw [hEq] at h2
            exact Set.disjoint_left.mp hdisj hS1 h2
          have hjm1_not2 : ((K.M.rot ^ (j - 1)) e).snd ∉ S₂ := fun h2 ↦ by
            have hm : j - 1 ∈ T := Finset.mem_filter.mpr
              ⟨Finset.mem_range.mpr (by have := Finset.mem_range.mp hj_mem.1; omega),
                by omega, h2⟩
            have := Finset.min'_le T (j - 1) hm; omega
          have hjm1_in1 : ((K.M.rot ^ (j - 1)) e).snd ∈ S₁ :=
            (hcov (j - 1) (by omega) (by omega)).resolve_right hjm1_not2
          exact ⟨(K.M.rot ^ (j - 1)) e, (K.M.rot ^ j) e, hpow_fst (j - 1), hpow_fst j,
            by rw [← Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel (by omega)],
            hpow_ne_e (j - 1) (by omega) (by omega), hpow_ne_e j (by omega) hj_lt,
            hjm1_in1, hj_mem.2.2⟩
        by_cases hlt : rA < rB
        · obtain ⟨d₁, d₂, hf1, hf2, hrot, hne1, hne2, hs1, hs2⟩ :=
            hfind rA rB A B hrA_pos hlt hrB_lt hdisj_AB hpow_side
              (by rw [hrA]; exact ha_uA) (by rw [hrB]; exact hb_uB)
          exact ⟨d₁, d₂, hf1, hf2, hrot, hne1, hne2, Or.inl ⟨hs1, hs2⟩⟩
        · obtain ⟨d₁, d₂, hf1, hf2, hrot, hne1, hne2, hs1, hs2⟩ :=
            hfind rB rA B A hrB_pos (by omega) hrA_lt hdisj_AB.symm
              (fun r h1 h2 ↦ (hpow_side r h1 h2).symm)
              (by rw [hrB]; exact hb_uB) (by rw [hrA]; exact ha_uA)
          exact ⟨d₁, d₂, hf1, hf2, hrot, hne1, hne2, Or.inr ⟨hs1, hs2⟩⟩
      obtain ⟨d₁, d₂, hf1, hf2, hrot12, hd1_ne, hd2_ne, hside⟩ := hex_trans_avoid
      obtain ⟨b_w, hsf_w, hbw_fst⟩ := hex_bw d₁ d₂ hf1 hf2 hrot12 hside
      have hnot_e : ¬ K.M.SameFace d₂ e := fun hsf ↦
        hd2_ne (K.M.eq_of_sameFace_of_fst_eq K.conn hsf hf2)
      have hnot_es : ¬ K.M.SameFace d₂ e.symm := fun hsf ↦ by
        have hsf_rot : K.M.SameFace d₂ (K.M.rot e) :=
          K.M.sameFace_trans hsf ⟨1, by rw [zpow_one, K.M.facePerm_apply, Dart.symm_symm]⟩
        have hdeq := K.M.eq_of_sameFace_of_fst_eq K.conn hsf_rot
          (hf2.trans (by rw [K.M.rot_fst]))
        exact hd1_ne (K.M.rot.injective (hrot12.trans hdeq))
      obtain ⟨S_split⟩ := K.M.splitAlongChord K.conn hsf_w hf2 hbw_fst hnot_e hnot_es
      obtain ⟨V₁, X₁, V₂, X₂, h1, h2, h3, h4, ι₁, ι₂, K₁, K₂, hrest⟩ :=
        onePlanarMap_of_chordSplit K u_out v_out hout rfl rfl S_split
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨V₁, X₁, V₂, X₂, h1, h2, h3, h4, ι₁, ι₂, K₁, K₂,
        u, v, hrest⟩)))
    · -- Subcase 4a (`¬ K.G.Adj (Sum.inl u) (Sum.inl v)`): find any `A → B` transition around `u`!
      let dA : K.G.Dart := ⟨(Sum.inl u, a_u), hua⟩
      let dB : K.G.Dart := ⟨(Sum.inl u, b_u'), hub⟩
      have : Finite K.G.Dart := K.M.finite_dart
      obtain ⟨k, hk⟩ := (sameCycle_iff_exists_nat_pow_of_finite K.M.rot dA dB).mp
        (K.M.sameCycle_of_fst_eq dA dB rfl)
      have hpow_fst : ∀ r : ℕ, ((K.M.rot ^ r) dA).fst = Sum.inl u := fun r ↦ by
        induction r with
        | zero => rfl
        | succ r ih => rw [pow_succ', Perm.mul_apply, K.M.rot_fst, ih]
      let T := (Finset.range (k + 1)).filter fun r ↦ ((K.M.rot ^ r) dA).snd ∈ B
      have hTne : T.Nonempty :=
        ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by rw [hk]; exact hb_uB⟩⟩
      set j := T.min' hTne
      have hj_mem : j ∈ T := Finset.min'_mem T hTne
      rw [Finset.mem_filter] at hj_mem
      have hj_pos : 1 ≤ j := by
        by_contra h0; have hj0 : j = 0 := by omega
        have hB := hj_mem.2; rw [hj0, pow_zero, Perm.one_apply] at hB
        exact Set.disjoint_left.mp hdisj_AB ha_uA hB
      let d₁ := (K.M.rot ^ (j - 1)) dA
      let d₂ := (K.M.rot ^ j) dA
      have hd1_notB : d₁.snd ∉ B := fun hB ↦ by
        have hm : j - 1 ∈ T := Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by have := Finset.mem_range.mp hj_mem.1; omega), hB⟩
        have := Finset.min'_le T (j - 1) hm; omega
      have hd1_inA : d₁.snd ∈ A := by
        have hzc : d₁.snd ∈ ({Sum.inl u, Sum.inl v}ᶜ : Set (V ⊕ X)) := by
          rintro (h | h)
          · exact d₁.adj.ne ((hpow_fst (j - 1)).trans h.symm)
          · exact huv_adj ((hpow_fst (j - 1)) ▸ h ▸ d₁.adj)
        by_contra hnotA; exact hd1_notB ⟨hzc, hnotA⟩
      have hrot12 : K.M.rot d₁ = d₂ := by
        dsimp only [d₁, d₂]; rw [← Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel hj_pos]
      obtain ⟨b_w, hsf_w, hbw_fst⟩ :=
        hex_bw d₁ d₂ (hpow_fst (j - 1)) (hpow_fst j) hrot12 (Or.inl ⟨hd1_inA, hj_mem.2⟩)
      obtain ⟨K', -, hmiss_lt, hunc_le, hreal_le⟩ :=
        addRealChord K hsf_w (hpow_fst j) hbw_fst huv_ne huv_adj
      exact Or.inr (Or.inr (Or.inl ⟨K', hmiss_lt, hunc_le, hreal_le⟩))
  · -- Case 3: some crossing `x₀` has a face of length `≥ 4`!
    push Not at hkite3
    obtain ⟨x₀, d, hd_f, hne3⟩ := hkite3
    have hge4 : 4 ≤ faceLen K.M d := by
      have h3 := three_le_faceLen K.conn K.M d; omega
    let d₀ : K.G.Dart := K.M.rot⁻¹ d
    have hrot_d₀ : K.M.rot d₀ = d := Equiv.apply_symm_apply K.M.rot d
    have hd₀_f : d₀.fst = Sum.inr x₀ := by
      have := K.M.rot_fst d₀; rw [hrot_d₀] at this
      exact this.symm.trans hd_f
    obtain ⟨a, ha⟩ := K.snd_isLeft hd₀_f
    obtain ⟨b, hb⟩ := K.snd_isLeft hd_f
    have hab_ne : a ≠ b := fun hEq ↦ by
      subst hEq
      exact K.rot_pow_snd_ne hd₀_f (i := 0) (j := 1) (by omega) (by omega) (by omega)
        (by simpa [pow_zero, pow_one, hrot_d₀] using ha.trans hb.symm)
    let b_u : K.G.Dart := d₀.symm
    let b_w : K.G.Dart := K.M.facePerm d
    have hbu_fst : b_u.fst = Sum.inl a := ha
    have hbw_fst : b_w.fst = Sum.inl b := by dsimp only [b_w]; rw [K.M.facePerm_fst, hb]
    have hfp_bu : K.M.facePerm b_u = d := by
      dsimp only [b_u]; rw [K.M.facePerm_apply, Dart.symm_symm, hrot_d₀]
    have hsf_uw : K.M.SameFace b_u b_w :=
      ⟨2, by
        change (K.M.facePerm ^ (2 : ℕ)) b_u = b_w
        rw [pow_two, Perm.mul_apply, hfp_bu]⟩
    by_cases hab_adj : K.G.Adj (Sum.inl a) (Sum.inl b)
    · -- Subcase 3b: `s(a, b)` already exists → split along chord `e = (inl a → inl b)`!
      let e : K.G.Dart := ⟨(Sum.inl a, Sum.inl b), hab_adj⟩
      have hnot_e : ¬ K.M.SameFace b_u e := fun hsf ↦ by
        have hdeq := K.M.eq_of_sameFace_of_fst_eq K.conn hsf hbu_fst
        have hsnd : b_u.snd = Sum.inl b := congrArg (fun z : K.G.Dart ↦ z.snd) hdeq
        change d₀.fst = Sum.inl b at hsnd; rw [hd₀_f] at hsnd; cases hsnd
      have hnot_es : ¬ K.M.SameFace b_u e.symm := fun hsf ↦ by
        have hsf_w : K.M.SameFace b_w e.symm := K.M.sameFace_trans hsf_uw.symm hsf
        have hbw_eq : b_w = e.symm := K.M.eq_of_sameFace_of_fst_eq K.conn hsf_w hbw_fst
        have hfp_bw_fst : (K.M.facePerm b_w).fst = b_u.fst := by
          rw [K.M.facePerm_fst, hbw_eq]; exact hbu_fst.symm
        have hsf_3 : K.M.SameFace b_u (K.M.facePerm b_w) :=
          K.M.sameFace_trans hsf_uw ⟨1, by rw [zpow_one]⟩
        have h3eq : K.M.facePerm b_w = b_u :=
          (K.M.eq_of_sameFace_of_fst_eq K.conn hsf_3 hfp_bw_fst.symm).symm
        have hper3 : Function.IsPeriodicPt K.M.facePerm 3 b_u := by
          change (K.M.facePerm ^ 3) b_u = b_u
          rw [show (3 : ℕ) = 1 + 1 + 1 from rfl, pow_add, pow_add, pow_one,
            Perm.mul_apply, Perm.mul_apply, hfp_bu]
          exact h3eq
        have hle3 : faceLen K.M b_u ≤ 3 := hper3.minimalPeriod_le (by omega)
        have hlen_eq : faceLen K.M b_u = faceLen K.M d :=
          faceLen_of_sameFace K.M ⟨1, by rw [zpow_one, hfp_bu]⟩
        omega
      obtain ⟨S_split⟩ := K.M.splitAlongChord K.conn hsf_uw hbu_fst hbw_fst hnot_e hnot_es
      obtain ⟨V₁, X₁, V₂, X₂, h1, h2, h3, h4, ι₁, ι₂, K₁, K₂, hrest⟩ :=
        onePlanarMap_of_chordSplit K u_out v_out hout rfl rfl S_split
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨V₁, X₁, V₂, X₂, h1, h2, h3, h4, ι₁, ι₂, K₁, K₂,
        a, b, hrest⟩)))
    · -- Subcase 3a: `s(a, b)` is missing → add real chord `s(a, b)`!
      obtain ⟨K', -, hmiss_lt, hunc_le, hreal_le⟩ :=
        addRealChord K hsf_uw hbu_fst hbw_fst hab_ne hab_adj
      exact Or.inr (Or.inr (Or.inl ⟨K', hmiss_lt, hunc_le, hreal_le⟩))

end OnePlanarAugment

end Papers.arxiv_2410_12083
