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

public import Papers.arxiv_2410_12083.OnePlanarMap

import PaperLib.Combinatorics.StructuralDecomposition.PlanarMapSurgery

/-!
# `OnePlanarMap`, Un-crossing Non-Alternating Crossings, and Face Stellation

Develops the combinatorial 1-planar map structure `OnePlanarMap` and the un-crossing and face
stellation machinery used for the 1-planar RAC Bézier theorem (`arXiv:2410.12083`, Section 3):

* `OnePlanarMap`, `OnePlanarMap.realGraph`, `OnePlanarMap.rot_pow_four`: `2`-connected planarized
  1-planar maps on `V ⊕ X` whose crossed pairs are opposite darts under `M.rot ^ 2`.
* `planarized_to_onePlanarMap_or_fewer_crossings`: given a connected `Planarized1Planar G` on
  `≥ 3` real vertices, either un-crosses a non-alternating crossing vertex (strictly reducing `|X|`)
  or augments via `augment_to_two_connected_onePlanar` to a `OnePlanarMap` covering `G`.
* `stellate_all_long_faces`: stellates every face of length `≥ 4` of a `3`-connected `OnePlanarMap`
  whose crossing faces are already triangles, preserving `3`-connectivity, `X`, and all crossing
  rotations while triangulating every face.
-/

public section

open SimpleGraph Equiv Equiv.Perm Finset Set

namespace Papers.arxiv_2410_12083

/-! ### 0. Auxiliary `faceLen` and `PlanarMap.ofIso` Transport Lemmas -/

section FaceLenIso

variable {V W : Type*}

/-- Any two darts on the same face of a planar map have the same `faceLen`. -/
lemma faceLen_of_sameFace {G : SimpleGraph V} (M : PlanarMap G) {d₁ d₂ : G.Dart}
    (hsf : M.SameFace d₁ d₂) : faceLen M d₁ = faceLen M d₂ := by
  obtain ⟨k, rfl⟩ := hsf
  have hper_iff : ∀ n : ℕ, Function.IsPeriodicPt M.facePerm n d₁ ↔
      Function.IsPeriodicPt M.facePerm n ((M.facePerm ^ k) d₁) := fun n ↦ by
    change (M.facePerm ^ n) d₁ = d₁ ↔ (M.facePerm ^ n) ((M.facePerm ^ k) d₁) = (M.facePerm ^ k) d₁
    rw [← Perm.mul_apply, ← zpow_natCast, ← zpow_add, add_comm, zpow_add, Perm.mul_apply,
      zpow_natCast]
    exact ⟨fun h ↦ by rw [h], fun h ↦ (M.facePerm ^ k).injective h⟩
  rw [faceLen_eq_minimalPeriod, faceLen_eq_minimalPeriod]
  by_cases hpos : 0 < Function.minimalPeriod M.facePerm d₁
  · have h1 : Function.minimalPeriod M.facePerm ((M.facePerm ^ k) d₁) ≤
        Function.minimalPeriod M.facePerm d₁ :=
      ((hper_iff _).mp Function.iterate_minimalPeriod).minimalPeriod_le hpos
    have hpos2 : 0 < Function.minimalPeriod M.facePerm ((M.facePerm ^ k) d₁) :=
      Function.minimalPeriod_pos_of_mem_periodicPts
        ⟨_, hpos, (hper_iff _).mp Function.iterate_minimalPeriod⟩
    have h2 : Function.minimalPeriod M.facePerm d₁ ≤
        Function.minimalPeriod M.facePerm ((M.facePerm ^ k) d₁) :=
      ((hper_iff _).mpr Function.iterate_minimalPeriod).minimalPeriod_le hpos2
    omega
  · have h0 : Function.minimalPeriod M.facePerm d₁ = 0 := Nat.eq_zero_of_not_pos hpos
    rw [h0]; symm
    by_contra hne
    have hpos2 : 0 < Function.minimalPeriod M.facePerm ((M.facePerm ^ k) d₁) := by omega
    have hle := ((hper_iff _).mpr Function.iterate_minimalPeriod).minimalPeriod_le hpos2
    have hpos1 : 0 < Function.minimalPeriod M.facePerm d₁ :=
      Function.minimalPeriod_pos_of_mem_periodicPts
        ⟨_, hpos2, (hper_iff _).mpr Function.iterate_minimalPeriod⟩
    omega

/-- Rotation under `PlanarMap.ofIso` commutes with `PlanarMap.dartEquivOfIso`. -/
lemma ofIso_rot_dartEquiv {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (M : PlanarMap G) (d : G.Dart) :
    (M.ofIso e).rot (PlanarMap.dartEquivOfIso e d) = PlanarMap.dartEquivOfIso e (M.rot d) := by
  change (Equiv.permCongr (PlanarMap.dartEquivOfIso e) M.rot)
    (PlanarMap.dartEquivOfIso e d) = PlanarMap.dartEquivOfIso e (M.rot d)
  rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]

/-- Face permutation under `PlanarMap.ofIso` commutes with `PlanarMap.dartEquivOfIso`. -/
lemma ofIso_facePerm_dartEquiv {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (M : PlanarMap G) (d : G.Dart) :
    (M.ofIso e).facePerm (PlanarMap.dartEquivOfIso e d) =
      PlanarMap.dartEquivOfIso e (M.facePerm d) := by
  rw [PlanarMap.facePerm_apply, PlanarMap.facePerm_apply, PlanarMap.dartEquivOfIso_symm,
    ofIso_rot_dartEquiv]

/-- Iterated face permutation under `PlanarMap.ofIso` commutes with `PlanarMap.dartEquivOfIso`. -/
lemma ofIso_pow_facePerm_dartEquiv {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (M : PlanarMap G) (d : G.Dart) (n : ℕ) :
    ((M.ofIso e).facePerm ^ n) (PlanarMap.dartEquivOfIso e d) =
      PlanarMap.dartEquivOfIso e ((M.facePerm ^ n) d) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply, ih, ofIso_facePerm_dartEquiv]

/-- `PlanarMap.ofIso` preserves `faceLen`. -/
lemma ofIso_faceLen [Finite V] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (M : PlanarMap G) (d : G.Dart) :
    faceLen (M.ofIso e) (PlanarMap.dartEquivOfIso e d) = faceLen M d := by
  have : Finite W := Finite.of_equiv V e.toEquiv
  have hper_iff : ∀ k : ℕ,
      Function.IsPeriodicPt (M.ofIso e).facePerm k (PlanarMap.dartEquivOfIso e d) ↔
      Function.IsPeriodicPt M.facePerm k d := fun k ↦ by
    change ((M.ofIso e).facePerm ^ k) (PlanarMap.dartEquivOfIso e d) =
        PlanarMap.dartEquivOfIso e d ↔ (M.facePerm ^ k) d = d
    rw [ofIso_pow_facePerm_dartEquiv]
    exact (PlanarMap.dartEquivOfIso e).injective.eq_iff
  apply le_antisymm
  · exact ((hper_iff _).mpr (facePerm_pow_faceLen M d)).minimalPeriod_le (faceLen_pos M d)
  · exact ((hper_iff _).mp (facePerm_pow_faceLen (M.ofIso e) _)).minimalPeriod_le
      (faceLen_pos (M.ofIso e) _)

end FaceLenIso

/-! ### 1. Combinatorial 1-Planar Maps and Crossing 4-Cycles -/

section OnePlanarMapDef

universe u

/-- A `2`-vertex-connected combinatorial planar map on `V ⊕ X` representing a 1-planar graph, where
`X` is an independent set of degree-`4` crossing vertices whose crossing edge pairs are opposite
darts under `M.rot ^ 2`. -/
structure OnePlanarMap (V : Type u) (X : Type u) where
  /-- Underlying planarized simple graph on real vertices `V` and crossing vertices `X`. -/
  G : SimpleGraph (V ⊕ X)
  /-- Combinatorial planar map of `G`. -/
  M : PlanarMap G
  /-- `G` is `2`-vertex-connected. -/
  conn : G.IsVertexConnected 2
  /-- No two crossing vertices are adjacent. -/
  no_xx : ∀ x₁ x₂ : X, ¬ G.Adj (Sum.inr x₁) (Sum.inr x₂)
  /-- Every crossing vertex has exact degree `4`. -/
  deg4 : ∀ x : X, (G.neighborSet (Sum.inr x)).ncard = 4

variable {V X : Type u}

/-- Every outgoing dart of a crossing vertex `Sum.inr x` has a real target `Sum.inl v`. -/
lemma OnePlanarMap.snd_isLeft (K : OnePlanarMap V X) {x : X} {d : K.G.Dart}
    (hd : d.fst = Sum.inr x) : ∃ v : V, d.snd = Sum.inl v := by
  cases hs : d.snd with
  | inl v => exact ⟨v, rfl⟩
  | inr y => exact (K.no_xx x y (hd ▸ hs ▸ d.adj)).elim

/-- Every crossing vertex `x : X` has at least one outgoing dart. -/
lemma OnePlanarMap.exists_dart_inr (K : OnePlanarMap V X) (x : X) :
    ∃ d : K.G.Dart, d.fst = Sum.inr x := by
  have hne : (K.G.neighborSet (Sum.inr x)).Nonempty :=
    Set.nonempty_of_ncard_ne_zero (by rw [K.deg4 x]; omega)
  obtain ⟨w, hw⟩ := hne
  exact ⟨⟨(Sum.inr x, w), hw⟩, rfl⟩

/-- For any vertex `v` of a finite planar map `M`, `M.rot` acts on the outgoing darts of `v` with
minimal period equal to `(G.neighborSet v).ncard`. -/
lemma rot_minimalPeriod_eq_ncard [Finite V] {G : SimpleGraph V}
    (M : PlanarMap G) {v : V} {d : G.Dart} (hd : d.fst = v) :
    Function.minimalPeriod M.rot d = (G.neighborSet v).ncard := by
  classical
  have : Finite G.Dart := M.finite_dart
  let m := Function.minimalPeriod M.rot d
  have hm_pos : 0 < m :=
    Function.minimalPeriod_pos_of_mem_periodicPts (mem_periodicPts_perm_of_finite M.rot d)
  have hpow_fst : ∀ k : ℕ, ((M.rot ^ k) d).fst = v := fun k ↦ by
    induction k with
    | zero => exact hd
    | succ k ih => rw [pow_succ', Perm.mul_apply, M.rot_fst, ih]
  let f : Fin m → G.neighborSet v := fun i ↦
    ⟨((M.rot ^ i.val) d).snd, hpow_fst i.val ▸ ((M.rot ^ i.val) d).adj⟩
  have hf_inj : Function.Injective f := by
    intro i j h
    have hdeq : (M.rot ^ i.val) d = (M.rot ^ j.val) d := by
      ext
      · exact (hpow_fst i.val).trans (hpow_fst j.val).symm
      · exact congrArg Subtype.val h
    apply Fin.ext; by_contra hne
    wlog hlt : i.val < j.val generalizing i j
    · exact this h.symm hdeq.symm (Ne.symm hne) (by omega)
    have hper : Function.IsPeriodicPt M.rot (j.val - i.val) d := by
      change (M.rot ^ (j.val - i.val)) d = d
      have h1 : (M.rot ^ i.val) ((M.rot ^ (j.val - i.val)) d) = (M.rot ^ i.val) d := by
        rw [← Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hlt.le, hdeq]
      exact (M.rot ^ i.val).injective h1
    have hle : m ≤ j.val - i.val := hper.minimalPeriod_le (by omega)
    omega
  have hf_surj : Function.Surjective f := by
    rintro ⟨w, hw⟩
    obtain ⟨k, hk⟩ := (sameCycle_iff_exists_nat_pow_of_finite M.rot d ⟨(v, w), hw⟩).mp
      (M.sameCycle_of_fst_eq d ⟨(v, w), hw⟩ hd)
    refine ⟨⟨k % m, Nat.mod_lt k hm_pos⟩, Subtype.ext ?_⟩
    have hmod : (M.rot ^ (k % m)) d = (M.rot ^ k) d := Function.iterate_mod_minimalPeriod_eq
    dsimp only [f]; rw [hmod, hk]
  have hcard := Nat.card_congr (Equiv.ofBijective f ⟨hf_inj, hf_surj⟩)
  rw [Nat.card_fin, Nat.card_coe_set_eq] at hcard; exact hcard

/-- `K.M.rot` acts as a `4`-cycle on the outgoing darts of any crossing vertex `Sum.inr x`. -/
theorem OnePlanarMap.rot_minimalPeriod_eq_four [Finite V] [Finite X]
    (K : OnePlanarMap V X) {x : X} {d : K.G.Dart} (hd : d.fst = Sum.inr x) :
    Function.minimalPeriod K.M.rot d = 4 :=
  (rot_minimalPeriod_eq_ncard K.M hd).trans (K.deg4 x)

/-- Fourth power of `K.M.rot` fixes every dart leaving `Sum.inr x`. -/
theorem OnePlanarMap.rot_pow_four [Finite V] [Finite X]
    (K : OnePlanarMap V X) {x : X} {d : K.G.Dart} (hd : d.fst = Sum.inr x) :
    (K.M.rot ^ 4) d = d := by
  have hm := K.rot_minimalPeriod_eq_four hd
  change K.M.rot^[4] d = d
  rw [← hm]; exact Function.iterate_minimalPeriod

/-- Distinct indices `0 ≤ i < j < 4` give distinct targets `((K.M.rot ^ i) d).snd` around `x`. -/
lemma OnePlanarMap.rot_pow_snd_ne [Finite V] [Finite X]
    (K : OnePlanarMap V X) {x : X} {d : K.G.Dart} (hd : d.fst = Sum.inr x)
    {i j : ℕ} (hi : i < 4) (hj : j < 4) (hne : i ≠ j) :
    ((K.M.rot ^ i) d).snd ≠ ((K.M.rot ^ j) d).snd := by
  have hpow_fst : ∀ k : ℕ, ((K.M.rot ^ k) d).fst = Sum.inr x := fun k ↦ by
    induction k with
    | zero => exact hd
    | succ k ih => rw [pow_succ', Perm.mul_apply, K.M.rot_fst, ih]
  intro hsnd
  have hdeq : (K.M.rot ^ i) d = (K.M.rot ^ j) d := by
    ext
    · exact (hpow_fst i).trans (hpow_fst j).symm
    · exact hsnd
  wlog hlt : i < j generalizing i j
  · exact this hj hi (Ne.symm hne) hsnd.symm hdeq.symm (by omega)
  have hper : Function.IsPeriodicPt K.M.rot (j - i) d := by
    change (K.M.rot ^ (j - i)) d = d
    have h1 : (K.M.rot ^ i) ((K.M.rot ^ (j - i)) d) = (K.M.rot ^ i) d := by
      rw [← Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hlt.le, hdeq]
    exact (K.M.rot ^ i).injective h1
  have hle := hper.minimalPeriod_le (by omega)
  rw [K.rot_minimalPeriod_eq_four hd] at hle; omega

/-- Every neighbor of `Sum.inr x` appears as `((K.M.rot ^ i) d).snd` for some `i < 4`. -/
lemma OnePlanarMap.exists_rot_pow_lt_four [Finite V] [Finite X]
    (K : OnePlanarMap V X) {x : X} {d d' : K.G.Dart} (hd : d.fst = Sum.inr x)
    (hd' : d'.fst = Sum.inr x) :
    ∃ i < 4, (K.M.rot ^ i) d = d' := by
  have : Finite K.G.Dart := K.M.finite_dart
  obtain ⟨k, hk⟩ := (sameCycle_iff_exists_nat_pow_of_finite K.M.rot d d').mp
    (K.M.sameCycle_of_fst_eq d d' (hd.trans hd'.symm))
  have hm := K.rot_minimalPeriod_eq_four hd
  refine ⟨k % 4, Nat.mod_lt k (by omega), ?_⟩
  have hmod : (K.M.rot ^ (k % Function.minimalPeriod K.M.rot d)) d = (K.M.rot ^ k) d :=
    Function.iterate_mod_minimalPeriod_eq
  rw [hm] at hmod; exact hmod.trans hk

/-- The realized 1-planar simple graph on `V` represented by `K : OnePlanarMap V X`: uncrossed
real edges of `K.G` together with the two opposite-dart crossed edges at each `x : X`. -/
def OnePlanarMap.realGraph [Finite V] [Finite X] (K : OnePlanarMap V X) : SimpleGraph V where
  Adj u v :=
    K.G.Adj (Sum.inl u) (Sum.inl v) ∨
      ∃ (x : X) (d : K.G.Dart), d.fst = Sum.inr x ∧
        d.snd = Sum.inl u ∧ ((K.M.rot ^ 2) d).snd = Sum.inl v
  symm := ⟨fun u v h ↦ by
    rcases h with huv | ⟨x, d, hfst, hu, hv⟩
    · exact Or.inl huv.symm
    · right
      have hfst2 : ((K.M.rot ^ 2) d).fst = Sum.inr x := by
        rw [pow_two, Perm.mul_apply, K.M.rot_fst, K.M.rot_fst, hfst]
      refine ⟨x, (K.M.rot ^ 2) d, hfst2, hv, ?_⟩
      rw [← Perm.mul_apply, ← pow_add, show 2 + 2 = 4 from rfl, K.rot_pow_four hfst, hu]⟩
  loopless := ⟨fun u h ↦ by
    rcases h with huu | ⟨x, d, hfst, hu, hv⟩
    · exact huu.ne rfl
    · have hne := K.rot_pow_snd_ne hfst (i := 0) (j := 2) (by omega) (by omega) (by omega)
      rw [pow_zero, Perm.one_apply, hu, hv] at hne
      exact hne rfl⟩

/-- Adjacency characterization for `OnePlanarMap.realGraph`. -/
theorem OnePlanarMap.realGraph_adj [Finite V] [Finite X] (K : OnePlanarMap V X) (u v : V) :
    K.realGraph.Adj u v ↔
      K.G.Adj (Sum.inl u) (Sum.inl v) ∨
        ∃ (x : X) (d : K.G.Dart), d.fst = Sum.inr x ∧
          d.snd = Sum.inl u ∧ ((K.M.rot ^ 2) d).snd = Sum.inl v :=
  Iff.rfl

/-- Transporting a `OnePlanarMap` along vertex equivalences `eV : V ≃ V'` and `eX : X ≃ X'`. -/
noncomputable def OnePlanarMap.reindex {V' X' : Type u} (K : OnePlanarMap V X)
    (eV : V ≃ V') (eX : X ≃ X') : OnePlanarMap V' X' :=
  let e : V ⊕ X ≃ V' ⊕ X' := eV.sumCongr eX
  let G' : SimpleGraph (V' ⊕ X') := K.G.map e.toEmbedding
  let iso : K.G ≃g G' :=
    { toEquiv := e
      map_rel_iff' := fun {a b} ↦ by
        rw [SimpleGraph.map_adj]
        exact ⟨fun ⟨x, y, h, hx, hy⟩ ↦ by rwa [← e.injective hx, ← e.injective hy],
               fun h ↦ ⟨a, b, h, rfl, rfl⟩⟩ }
  { G := G'
    M := K.M.ofIso iso
    conn := iso.isVertexConnected_iff.mpr K.conn
    no_xx := fun x₁ x₂ h ↦ by
      have h' : K.G.Adj (e.symm (Sum.inr x₁)) (e.symm (Sum.inr x₂)) :=
        iso.symm.map_adj_iff.mpr h
      exact K.no_xx (eX.symm x₁) (eX.symm x₂) h'
    deg4 := fun x ↦ by
      have hbij : K.G.neighborSet (Sum.inr (eX.symm x)) ≃ G'.neighborSet (Sum.inr x) :=
        { toFun := fun ⟨w, hw⟩ ↦ ⟨e w, by
            have := iso.map_adj_iff.mpr hw
            simpa [iso, e] using this⟩
          invFun := fun ⟨w, hw⟩ ↦ ⟨e.symm w, by
            have := iso.symm.map_adj_iff.mpr hw
            simpa [iso, e] using this⟩
          left_inv := fun ⟨w, _⟩ ↦ Subtype.ext (e.symm_apply_apply w)
          right_inv := fun ⟨w, _⟩ ↦ Subtype.ext (e.apply_symm_apply w) }
      rw [← Nat.card_coe_set_eq, ← Nat.card_congr hbij, Nat.card_coe_set_eq, K.deg4] }

end OnePlanarMapDef

/-! ### 2. Un-crossing Non-Alternating Crossings to `OnePlanarMap` -/

section Uncross

universe u
variable {V : Type u}

/-- Adding a real-to-real chord to a planar map on `V ⊕ X` preserves `M.rot` on every dart leaving
a crossing vertex `Sum.inr x`. -/
lemma addChord_rot_inr_eq [Finite V] {X : Type u} [Finite X]
    {G : SimpleGraph (V ⊕ X)} (M : PlanarMap G) {d₁ d₂ : G.Dart}
    (hsf : M.SameFace d₁ d₂) {u₁ u₂ : V} (h1 : d₁.fst = Sum.inl u₁) (h2 : d₂.fst = Sum.inl u₂)
    (hne : d₁.fst ≠ d₂.fst) (hnadj : ¬ G.Adj d₁.fst d₂.fst)
    (x : X) (d : G.Dart) (hd : d.fst = Sum.inr x) :
    ((M.addChord hsf hne hnadj).rot
      ⟨d.toProd, le_addEdgeGraph G d₁.fst d₂.fst d.adj⟩).toProd = (M.rot d).toProd := by
  classical
  let _ := Classical.decEq G.Dart
  have hstep : (M.addChord hsf hne hnadj).rot (dartEquivAddEdge G hne hnadj (Sum.inl d)) =
      dartEquivAddEdge G hne hnadj (addChordSumRot M d₁ d₂ (Sum.inl d)) := by
    change ((dartEquivAddEdge G hne hnadj).permCongr (addChordSumRot M d₁ d₂))
      (dartEquivAddEdge G hne hnadj (Sum.inl d)) = _
    rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
  have hne1 : M.rot d ≠ d₁ := fun h ↦ by
    have := M.rot_fst d; rw [h, h1, hd] at this; cases this
  have hne2 : M.rot d ≠ d₂ := fun h ↦ by
    have := M.rot_fst d; rw [h, h2, hd] at this; cases this
  have hrot_inl : addChordSumRot M d₁ d₂ (Sum.inl d) = Sum.inl (M.rot d) := by
    change Equiv.swap (Sum.inr false) (Sum.inl d₁)
      (Equiv.swap (Sum.inr true) (Sum.inl d₂) (Sum.inl (M.rot d))) = Sum.inl (M.rot d)
    rw [Equiv.swap_apply_of_ne_of_ne Sum.inl_ne_inr (fun h ↦ hne2 (Sum.inl.inj h)),
      Equiv.swap_apply_of_ne_of_ne Sum.inl_ne_inr (fun h ↦ hne1 (Sum.inl.inj h))]
  rw [hrot_inl] at hstep
  exact congrArg Dart.toProd hstep

/-- **Un-crossing Dichotomy**: given a connected `Planarized1Planar G` on `3 ≤ |V|` vertices,
either every crossing vertex is alternating in a combinatorial planar map—yielding a `2`-connected
`OnePlanarMap V P.X` with `G ≤ K.realGraph`—or some non-alternating crossing can be un-crossed,
yielding a `Planarized1Planar G` with strictly fewer crossing vertices. -/
theorem planarized_to_onePlanarMap_or_fewer_crossings [Fintype V] {G : SimpleGraph V}
    (P : Planarized1Planar G) (hconn : P.G_x.Connected) (hcard3 : 3 ≤ Fintype.card V) :
    (∃ K : OnePlanarMap V P.X, G ≤ K.realGraph) ∨
      (∃ P' : Planarized1Planar G, Fintype.card P'.X < Fintype.card P.X) := by
  classical
  have hcard_sum : 3 ≤ Fintype.card (V ⊕ P.X) := by rw [Fintype.card_sum]; omega
  obtain ⟨M⟩ := exists_planarMap_of_isTopologicallyPlanar_connected hconn P.planar hcard_sum
  have hdeg4 : ∀ x : P.X, (P.G_x.neighborSet (Sum.inr x)).ncard = 4 := fun x ↦ by
    have hset : P.G_x.neighborSet (Sum.inr x) =
        {Sum.inl (P.pair x).1.1, Sum.inl (P.pair x).1.2,
         Sum.inl (P.pair x).2.1, Sum.inl (P.pair x).2.2} := by
      ext z; cases z with
      | inl v =>
        simp only [mem_neighborSet, P.adj_inr_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
          Sum.inl.injEq]
      | inr y =>
        simp only [mem_neighborSet, P.no_xx x y, Set.mem_insert_iff, Set.mem_singleton_iff,
          reduceCtorEq, or_self]
    rw [hset]
    obtain ⟨h12, h13, h14, h23, h24, h34⟩ := P.pair_distinct x
    rw [Set.ncard_insert_of_notMem (by simp [h12, h13, h14]),
      Set.ncard_insert_of_notMem (by simp [h23, h24]),
      Set.ncard_insert_of_notMem (by simp [h34]), Set.ncard_singleton]
  -- Helper: alternating check at a crossing vertex `x : P.X`.
  let d_a (x : P.X) : P.G_x.Dart :=
    ⟨(Sum.inr x, Sum.inl (P.pair x).1.1), (P.adj_inr_iff x _).mpr (Or.inl rfl)⟩
  let d_c (x : P.X) : P.G_x.Dart :=
    ⟨(Sum.inr x, Sum.inl (P.pair x).1.2), (P.adj_inr_iff x _).mpr (Or.inr (Or.inl rfl))⟩
  let d_b (x : P.X) : P.G_x.Dart :=
    ⟨(Sum.inr x, Sum.inl (P.pair x).2.1), (P.adj_inr_iff x _).mpr (Or.inr (Or.inr (Or.inl rfl)))⟩
  let d_d (x : P.X) : P.G_x.Dart :=
    ⟨(Sum.inr x, Sum.inl (P.pair x).2.2), (P.adj_inr_iff x _).mpr (Or.inr (Or.inr (Or.inr rfl)))⟩
  by_cases halt : ∀ x : P.X, (M.rot ^ 2) (d_a x) = d_c x
  · -- All crossings alternate: augment to 2-connected preserving `M.rot` at `X`!
    left
    obtain ⟨G', M', hle, h2', hno_xx', hadj_x', hrot_x'⟩ :=
      augment_to_two_connected_onePlanar M hconn P.no_xx hdeg4 hcard3
    have hdeg4' : ∀ x : P.X, (G'.neighborSet (Sum.inr x)).ncard = 4 := fun x ↦ by
      have heq : G'.neighborSet (Sum.inr x) = P.G_x.neighborSet (Sum.inr x) := by
        ext z; cases z with
        | inl v => exact hadj_x' x v
        | inr y => simp [mem_neighborSet, hno_xx' x y, P.no_xx x y]
      rw [heq, hdeg4 x]
    let K : OnePlanarMap V P.X :=
      { G := G', M := M', conn := h2', no_xx := hno_xx', deg4 := hdeg4' }
    have hrot2_eq : ∀ (x : P.X) (d : P.G_x.Dart) (hd : d.fst = Sum.inr x),
        ((M'.rot ^ 2) ⟨d.toProd, hle d.adj⟩).toProd = ((M.rot ^ 2) d).toProd := fun x d hd ↦ by
      rw [pow_two, pow_two, Perm.mul_apply, Perm.mul_apply]
      have h1 : M'.rot ⟨d.toProd, hle d.adj⟩ = ⟨(M.rot d).toProd, hle (M.rot d).adj⟩ :=
        Dart.ext _ _ (hrot_x' x d hd)
      rw [h1]
      exact hrot_x' x (M.rot d) (by rw [M.rot_fst, hd])
    refine ⟨K, fun u v huv ↦ ?_⟩
    rcases P.covers huv with hunc | ⟨x, h1 | h2⟩
    · exact Or.inl (hle hunc)
    · right
      have hda_opp : ((K.M.rot ^ 2) ⟨(d_a x).toProd, hle (d_a x).adj⟩).snd =
          Sum.inl (P.pair x).1.2 := by
        have h := congrArg Prod.snd (hrot2_eq x (d_a x) rfl)
        rw [halt x] at h; exact h
      rcases Sym2.eq_iff.mp h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨x, ⟨(d_a x).toProd, hle (d_a x).adj⟩, rfl, rfl, hda_opp⟩
      · have hfst2 : ((K.M.rot ^ 2) ⟨(d_a x).toProd, hle (d_a x).adj⟩).fst = Sum.inr x := by
          rw [pow_two, Perm.mul_apply, K.M.rot_fst, K.M.rot_fst]
        refine ⟨x, (K.M.rot ^ 2) ⟨(d_a x).toProd, hle (d_a x).adj⟩, hfst2, hda_opp, ?_⟩
        rw [← Perm.mul_apply, ← pow_add, show 2 + 2 = 4 from rfl, K.rot_pow_four rfl]
    · right
      -- Since `(M.rot ^ 2) (d_a x) = d_c x` and `M.rot` is a 4-cycle on `{d_a, d_c, d_b, d_d}`,
      -- `(M.rot ^ 2) (d_b x) = d_d x` as well!
      have hdb_opp_M : (M.rot ^ 2) (d_b x) = d_d x := by
        let db' : K.G.Dart := ⟨(d_b x).toProd, hle (d_b x).adj⟩
        let da' : K.G.Dart := ⟨(d_a x).toProd, hle (d_a x).adj⟩
        let dc' : K.G.Dart := ⟨(d_c x).toProd, hle (d_c x).adj⟩
        let dd' : K.G.Dart := ⟨(d_d x).toProd, hle (d_d x).adj⟩
        have hda'_opp : (K.M.rot ^ 2) da' = dc' := Dart.ext _ _ (by
          rw [hrot2_eq x (d_a x) rfl, halt x])
        obtain ⟨k, hk4, hk⟩ := K.exists_rot_pow_lt_four (x := x) (d := da') (d' := db') rfl rfl
        have hk_odd : k = 1 ∨ k = 3 := by
          obtain ⟨h12, h13, h14, h23, h24, h34⟩ := P.pair_distinct x
          by_cases h0 : k = 0
          · subst h0; rw [pow_zero, Perm.one_apply] at hk
            exact (h13 (Sum.inl.inj (congrArg (fun e : K.G.Dart ↦ e.snd) hk))).elim
          · by_cases h2k : k = 2
            · subst h2k; rw [hda'_opp] at hk
              exact (h23 (Sum.inl.inj (congrArg (fun e : K.G.Dart ↦ e.snd) hk))).elim
            · omega
        have htarget : ((K.M.rot ^ 2) db').snd = Sum.inl (P.pair x).2.2 := by
          have hmem : ((K.M.rot ^ 2) db').snd ∈ K.G.neighborSet (Sum.inr x) := by
            have hfst2 : ((K.M.rot ^ 2) db').fst = Sum.inr x := by
              rw [pow_two, Perm.mul_apply, K.M.rot_fst, K.M.rot_fst]
            exact hfst2 ▸ ((K.M.rot ^ 2) db').adj
          have hreal : ∃ w : V, ((K.M.rot ^ 2) db').snd = Sum.inl w := K.snd_isLeft (by
            rw [pow_two, Perm.mul_apply, K.M.rot_fst, K.M.rot_fst])
          obtain ⟨w, hw⟩ := hreal
          have hwf : w = (P.pair x).1.1 ∨ w = (P.pair x).1.2 ∨
              w = (P.pair x).2.1 ∨ w = (P.pair x).2.2 :=
            (P.adj_inr_iff x w).mp ((hadj_x' x w).mp (hw ▸ hmem))
          have hne_db : ((K.M.rot ^ 2) db').snd ≠ db'.snd :=
            K.rot_pow_snd_ne (d := db') rfl (i := 2) (j := 0) (by omega) (by omega) (by omega)
          have hne_da : ((K.M.rot ^ 2) db').snd ≠ da'.snd := by
            rw [← hk, ← Perm.mul_apply, ← pow_add]
            rcases hk_odd with rfl | rfl
            · exact K.rot_pow_snd_ne (d := da') rfl (i := 3) (j := 0)
                (by omega) (by omega) (by omega)
            · rw [show 2 + 3 = 1 + 4 from rfl, pow_add, Perm.mul_apply, K.rot_pow_four rfl]
              exact K.rot_pow_snd_ne (d := da') rfl (i := 1) (j := 0)
                (by omega) (by omega) (by omega)
          have hne_dc : ((K.M.rot ^ 2) db').snd ≠ dc'.snd := by
            rw [← hk, ← hda'_opp, ← Perm.mul_apply, ← pow_add]
            rcases hk_odd with rfl | rfl
            · exact K.rot_pow_snd_ne (d := da') rfl (i := 3) (j := 2)
                (by omega) (by omega) (by omega)
            · rw [show 2 + 3 = 1 + 4 from rfl, pow_add, Perm.mul_apply, K.rot_pow_four rfl]
              exact K.rot_pow_snd_ne (d := da') rfl (i := 1) (j := 2)
                (by omega) (by omega) (by omega)
          rcases hwf with rfl | rfl | rfl | rfl
          · exact (hne_da hw).elim
          · exact (hne_dc hw).elim
          · exact (hne_db hw).elim
          · exact hw
        have hEq_prod := hrot2_eq x (d_b x) rfl
        have hEq_snd : ((M.rot ^ 2) (d_b x)).snd = Sum.inl (P.pair x).2.2 :=
          (congrArg Prod.snd hEq_prod).symm.trans htarget
        ext
        · rw [pow_two, Perm.mul_apply, M.rot_fst, M.rot_fst]
        · exact hEq_snd
      have hdb_opp : ((K.M.rot ^ 2) ⟨(d_b x).toProd, hle (d_b x).adj⟩).snd =
          Sum.inl (P.pair x).2.2 := by
        have h := congrArg Prod.snd (hrot2_eq x (d_b x) rfl)
        rw [hdb_opp_M] at h; exact h
      rcases Sym2.eq_iff.mp h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨x, ⟨(d_b x).toProd, hle (d_b x).adj⟩, rfl, rfl, hdb_opp⟩
      · have hfst2 : ((K.M.rot ^ 2) ⟨(d_b x).toProd, hle (d_b x).adj⟩).fst = Sum.inr x := by
          rw [pow_two, Perm.mul_apply, K.M.rot_fst, K.M.rot_fst]
        refine ⟨x, (K.M.rot ^ 2) ⟨(d_b x).toProd, hle (d_b x).adj⟩, hfst2, hdb_opp, ?_⟩
        rw [← Perm.mul_apply, ← pow_add, show 2 + 2 = 4 from rfl, K.rot_pow_four rfl]
  · -- Some crossing `x₀ : P.X` is non-alternating: un-cross it by adding chords `(a, c), (b, d)`!
    right
    push Not at halt
    obtain ⟨x₀, hx₀⟩ := halt
    obtain ⟨h12, h13, h14, h23, h24, h34⟩ := P.pair_distinct x₀
    let a := (P.pair x₀).1.1; let c := (P.pair x₀).1.2
    let b := (P.pair x₀).2.1; let d := (P.pair x₀).2.2
    -- Check the 4-cycle of `M.rot` at `Sum.inr x₀`.
    have hrot4 : Function.minimalPeriod M.rot (d_a x₀) = 4 :=
      (rot_minimalPeriod_eq_ncard M (d := d_a x₀) rfl).trans (hdeg4 x₀)
    have hpow4 : (M.rot ^ 4) (d_a x₀) = d_a x₀ := by
      change M.rot^[4] (d_a x₀) = d_a x₀; rw [← hrot4]; exact Function.iterate_minimalPeriod
    have hex_lt4 : ∀ e : P.G_x.Dart, e.fst = Sum.inr x₀ → ∃ i < 4, (M.rot ^ i) (d_a x₀) = e := by
      intro e he
      have : Finite P.G_x.Dart := M.finite_dart
      obtain ⟨k, hk⟩ := (sameCycle_iff_exists_nat_pow_of_finite M.rot (d_a x₀) e).mp
        (M.sameCycle_of_fst_eq (d_a x₀) e he.symm)
      refine ⟨k % 4, Nat.mod_lt k (by omega), ?_⟩
      have hmod : (M.rot ^ (k % Function.minimalPeriod M.rot (d_a x₀))) (d_a x₀) =
          (M.rot ^ k) (d_a x₀) := Function.iterate_mod_minimalPeriod_eq
      rw [hrot4] at hmod; exact hmod.trans hk
    -- Both pairs `{d_a, d_c}` and `{d_b, d_d}` are consecutive in `M.rot`!
    have hac_adj : M.rot (d_a x₀) = d_c x₀ ∨ M.rot (d_c x₀) = d_a x₀ := by
      obtain ⟨i, hi4, hi⟩ := hex_lt4 (d_c x₀) rfl
      have hi0 : i ≠ 0 := fun h ↦ by
        subst h; rw [pow_zero, Perm.one_apply] at hi
        exact h12 (Sum.inl.inj (congrArg (fun e : P.G_x.Dart ↦ e.snd) hi))
      have hi2 : i ≠ 2 := fun h ↦ hx₀ (h ▸ hi)
      have h13_cases : i = 1 ∨ i = 3 := by omega
      rcases h13_cases with rfl | rfl
      · left; simpa using hi
      · right
        calc M.rot (d_c x₀) = M.rot ((M.rot ^ 3) (d_a x₀)) := by rw [hi]
          _ = (M.rot ^ 4) (d_a x₀) := by rw [← Perm.mul_apply, ← pow_succ']
          _ = d_a x₀ := hpow4
    have hbd_adj : M.rot (d_b x₀) = d_d x₀ ∨ M.rot (d_d x₀) = d_b x₀ := by
      obtain ⟨ib, hib4, hib⟩ := hex_lt4 (d_b x₀) rfl
      obtain ⟨id_, hid4, hid⟩ := hex_lt4 (d_d x₀) rfl
      have hne_0 : ∀ k, (M.rot ^ k) (d_a x₀) ≠ d_a x₀ → k % 4 ≠ 0 := fun k hk h0 ↦ by
        have hmod : (M.rot ^ (k % Function.minimalPeriod M.rot (d_a x₀))) (d_a x₀) =
            (M.rot ^ k) (d_a x₀) := Function.iterate_mod_minimalPeriod_eq
        rw [hrot4, h0, pow_zero, Perm.one_apply] at hmod; exact hk hmod.symm
      have hib0 : ib ≠ 0 := fun h ↦ by
        subst h; rw [pow_zero, Perm.one_apply] at hib
        exact h13 (Sum.inl.inj (congrArg (fun e : P.G_x.Dart ↦ e.snd) hib))
      have hid0 : id_ ≠ 0 := fun h ↦ by
        subst h; rw [pow_zero, Perm.one_apply] at hid
        exact h14 (Sum.inl.inj (congrArg (fun e : P.G_x.Dart ↦ e.snd) hid))
      have hbd_ne : ib ≠ id_ := fun h ↦ by
        subst h
        exact h34 (Sum.inl.inj (congrArg (fun e : P.G_x.Dart ↦ e.snd) (hib.symm.trans hid)))
      rcases hac_adj with hac | hca
      · -- `d_c = M.rot d_a` (index 1), so `{ib, id_} = {2, 3}`!
        have hib1 : ib ≠ 1 := fun h ↦ by
          subst h; rw [pow_one, hac] at hib
          exact h23 (Sum.inl.inj (congrArg (fun e : P.G_x.Dart ↦ e.snd) hib))
        have hid1 : id_ ≠ 1 := fun h ↦ by
          subst h; rw [pow_one, hac] at hid
          exact h24 (Sum.inl.inj (congrArg (fun e : P.G_x.Dart ↦ e.snd) hid))
        have hcases : (ib = 2 ∧ id_ = 3) ∨ (ib = 3 ∧ id_ = 2) := by omega
        rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · left; rw [← hib, ← hid, ← Perm.mul_apply, ← pow_succ']
        · right; rw [← hib, ← hid, ← Perm.mul_apply, ← pow_succ']
      · -- `d_c = (M.rot ^ 3) d_a` (index 3), so `{ib, id_} = {1, 2}`!
        have hc3 : (M.rot ^ 3) (d_a x₀) = d_c x₀ := by
          apply M.rot.injective
          rw [← Perm.mul_apply, ← pow_succ', hpow4, hca]
        have hib3 : ib ≠ 3 := fun h ↦ by
          subst h; rw [hc3] at hib
          exact h23 (Sum.inl.inj (congrArg (fun e : P.G_x.Dart ↦ e.snd) hib))
        have hid3 : id_ ≠ 3 := fun h ↦ by
          subst h; rw [hc3] at hid
          exact h24 (Sum.inl.inj (congrArg (fun e : P.G_x.Dart ↦ e.snd) hid))
        have hcases : (ib = 1 ∧ id_ = 2) ∨ (ib = 2 ∧ id_ = 1) := by omega
        rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · left; rw [← hib, ← hid, ← Perm.mul_apply, ← pow_succ']
        · right; rw [← hib, ← hid, ← Perm.mul_apply, ← pow_succ']
    -- Helper: if `M.rot e₁ = e₂` at `Sum.inr x₀` (`e₁.snd = inl u`, `e₂.snd = inl v`), we can add
    -- real edge `s(inl u, inl v)` (if absent) preserving `M.rot` at `Sum.inr x₀`!
    have hadd_real_pair : ∀ (H : SimpleGraph (V ⊕ P.X)) (MH : PlanarMap H) (u v : V),
        u ≠ v → ∀ (e₁ e₂ : H.Dart),
          e₁.fst = Sum.inr x₀ → e₂.fst = Sum.inr x₀ →
          e₁.snd = Sum.inl u → e₂.snd = Sum.inl v → MH.rot e₁ = e₂ →
        ∃ (H' : SimpleGraph (V ⊕ P.X)) (MH' : PlanarMap H') (hle : H ≤ H'),
          H'.Adj (Sum.inl u) (Sum.inl v) ∧
          (∀ x₁ x₂ : P.X, ¬ H'.Adj (Sum.inr x₁) (Sum.inr x₂) ↔
            ¬ H.Adj (Sum.inr x₁) (Sum.inr x₂)) ∧
          (∀ x : P.X, ∀ w : V, H'.Adj (Sum.inr x) (Sum.inl w) ↔
            H.Adj (Sum.inr x) (Sum.inl w)) ∧
          (∀ (d : H.Dart), d.fst = Sum.inr x₀ →
            (MH'.rot ⟨d.toProd, hle d.adj⟩).toProd = (MH.rot d).toProd) := by
      intro H MH u v huv e₁ e₂ hf1 hf2 hs1 hs2 hrot12
      by_cases hadj : H.Adj (Sum.inl u) (Sum.inl v)
      · exact ⟨H, MH, le_rfl, hadj, fun _ _ ↦ Iff.rfl, fun _ _ ↦ Iff.rfl, fun _ _ ↦ rfl⟩
      · have hstep1 : MH.facePerm e₁.symm = e₂ := by
          rw [MH.facePerm_apply, Dart.symm_symm, hrot12]
        have hsf : MH.SameFace e₁.symm (MH.facePerm e₂) :=
          ⟨2, by
            rw [show (2 : ℤ) = (2 : ℕ) from rfl, zpow_natCast, pow_two, Perm.mul_apply, hstep1]⟩
        have hf_e1s : e₁.symm.fst = Sum.inl u := hs1
        have hf_fe2 : (MH.facePerm e₂).fst = Sum.inl v := by rw [MH.facePerm_fst, hs2]
        have hne_d : e₁.symm.fst ≠ (MH.facePerm e₂).fst := by
          rw [hf_e1s, hf_fe2]; exact fun h ↦ huv (Sum.inl.inj h)
        have hnadj_d : ¬ H.Adj e₁.symm.fst (MH.facePerm e₂).fst := by
          rw [hf_e1s, hf_fe2]; exact hadj
        let H' := addEdgeGraph H e₁.symm.fst (MH.facePerm e₂).fst
        let MH' := MH.addChord hsf hne_d hnadj_d
        refine ⟨H', MH', le_addEdgeGraph H _ _, ?_, ?_, ?_, ?_⟩
        · dsimp only [H']
          rw [← hf_e1s, ← hf_fe2]
          exact addEdgeGraph_adj_of_ne H hne_d
        · intro x₁ x₂; constructor
          · intro h hH; exact h (le_addEdgeGraph H _ _ hH)
          · intro h hH'
            rw [addEdgeGraph_adj] at hH'
            rcases hH' with hH | ⟨_, ⟨h1, _⟩ | ⟨h1, _⟩⟩
            · exact h hH
            · rw [hf_e1s] at h1; cases h1
            · rw [hf_fe2] at h1; cases h1
        · intro x w; rw [addEdgeGraph_adj]; constructor
          · rintro (hH | ⟨_, ⟨h1, _⟩ | ⟨h1, _⟩⟩)
            · exact hH
            · rw [hf_e1s] at h1; cases h1
            · rw [hf_fe2] at h1; cases h1
          · exact Or.inl
        · exact fun d hd ↦ addChord_rot_inr_eq MH hsf hf_e1s hf_fe2 hne_d hnadj_d x₀ d hd
    -- Step 1: add real edge `s(inl a, inl c)`.
    obtain ⟨G₁, M₁, hle1, hac_G1, hno_xx1, hadj_x1, hrot1⟩ :
        ∃ (G₁ : SimpleGraph (V ⊕ P.X)) (M₁ : PlanarMap G₁) (hle1 : P.G_x ≤ G₁),
          G₁.Adj (Sum.inl a) (Sum.inl c) ∧
          (∀ x₁ x₂ : P.X, ¬ G₁.Adj (Sum.inr x₁) (Sum.inr x₂)) ∧
          (∀ x : P.X, ∀ w : V, G₁.Adj (Sum.inr x) (Sum.inl w) ↔ P.G_x.Adj (Sum.inr x) (Sum.inl w)) ∧
          (∀ d : P.G_x.Dart, d.fst = Sum.inr x₀ →
            (M₁.rot ⟨d.toProd, hle1 d.adj⟩).toProd = (M.rot d).toProd) := by
      rcases hac_adj with hac | hca
      · obtain ⟨G₁, M₁, hle1, hadj1, hnx1, hax1, hr1⟩ :=
          hadd_real_pair P.G_x M a c h12 (d_a x₀) (d_c x₀) rfl rfl rfl rfl hac
        exact ⟨G₁, M₁, hle1, hadj1, fun x₁ x₂ ↦ (hnx1 x₁ x₂).mpr (P.no_xx x₁ x₂), hax1, hr1⟩
      · obtain ⟨G₁, M₁, hle1, hadj1, hnx1, hax1, hr1⟩ :=
          hadd_real_pair P.G_x M c a h12.symm (d_c x₀) (d_a x₀) rfl rfl rfl rfl hca
        exact ⟨G₁, M₁, hle1, hadj1.symm, fun x₁ x₂ ↦ (hnx1 x₁ x₂).mpr (P.no_xx x₁ x₂), hax1, hr1⟩
    -- Step 2: add real edge `s(inl b, inl d)`.
    let db1 : G₁.Dart := ⟨(d_b x₀).toProd, hle1 (d_b x₀).adj⟩
    let dd1 : G₁.Dart := ⟨(d_d x₀).toProd, hle1 (d_d x₀).adj⟩
    have hbd_adj1 : M₁.rot db1 = dd1 ∨ M₁.rot dd1 = db1 := by
      rcases hbd_adj with hbd | hdb
      · left; apply Dart.ext; rw [hrot1 (d_b x₀) rfl, hbd]
      · right; apply Dart.ext; rw [hrot1 (d_d x₀) rfl, hdb]
    obtain ⟨G₂, M₂, hle2, hbd_G2, hno_xx2, hadj_x2⟩ :
        ∃ (G₂ : SimpleGraph (V ⊕ P.X)) (M₂ : PlanarMap G₂) (_ : G₁ ≤ G₂),
          G₂.Adj (Sum.inl b) (Sum.inl d) ∧
          (∀ x₁ x₂ : P.X, ¬ G₂.Adj (Sum.inr x₁) (Sum.inr x₂)) ∧
          (∀ x : P.X, ∀ w : V, G₂.Adj (Sum.inr x) (Sum.inl w) ↔
            P.G_x.Adj (Sum.inr x) (Sum.inl w)) := by
      rcases hbd_adj1 with hbd | hdb
      · obtain ⟨G₂, M₂, hle2, hadj2, hnx2, hax2, _⟩ :=
          hadd_real_pair G₁ M₁ b d h34 db1 dd1 rfl rfl rfl rfl hbd
        exact ⟨G₂, M₂, hle2, hadj2, fun x₁ x₂ ↦ (hnx2 x₁ x₂).mpr (hno_xx1 x₁ x₂),
          fun x w ↦ (hax2 x w).trans (hadj_x1 x w)⟩
      · obtain ⟨G₂, M₂, hle2, hadj2, hnx2, hax2, _⟩ :=
          hadd_real_pair G₁ M₁ d b h34.symm dd1 db1 rfl rfl rfl rfl hdb
        exact ⟨G₂, M₂, hle2, hadj2.symm, fun x₁ x₂ ↦ (hnx2 x₁ x₂).mpr (hno_xx1 x₁ x₂),
          fun x w ↦ (hax2 x w).trans (hadj_x1 x w)⟩
    -- Step 3: `G₂` is topologically planar (`M₂.isTopologicallyPlanar`), so delete `Sum.inr x₀`!
    have hG2_plan : G₂.IsTopologicallyPlanar :=
      M₂.isTopologicallyPlanar (hconn.mono (hle1.trans hle2)).preconnected
    let X' := {x : P.X // x ≠ x₀}
    let eEmb : V ⊕ X' ↪ V ⊕ P.X :=
      ⟨Sum.elim Sum.inl (fun y ↦ Sum.inr y.1), by
        rintro (u | ⟨x, _⟩) (v | ⟨y, _⟩) h <;> simp only [Sum.elim_inl, Sum.elim_inr] at h
        · exact congrArg Sum.inl (Sum.inl.inj h)
        · cases h
        · cases h
        · exact congrArg Sum.inr (Subtype.ext (Sum.inr.inj h))⟩
    let G_x' : SimpleGraph (V ⊕ X') := G₂.comap eEmb
    have hGx'_plan : G_x'.IsTopologicallyPlanar := by
      have hcopy : Copy G_x' G₂ :=
        { toHom := { toFun := eEmb, map_rel' := fun h ↦ h }
          injective' := eEmb.injective }
      obtain ⟨ν, γ, hD⟩ := isTopologicallyPlanar_iff.mp hG2_plan
      exact isTopologicallyPlanar_iff.mpr ⟨_, _, hD.comap_copy hcopy⟩
    refine ⟨{
      X := X'
      instFintypeX := inferInstance
      G_x := G_x'
      planar := hGx'_plan
      no_xx := fun y₁ y₂ h ↦ hno_xx2 y₁.1 y₂.1 h
      pair := fun y ↦ P.pair y.1
      pair_distinct := fun y ↦ P.pair_distinct y.1
      adj_inr_iff := fun y v ↦ (hadj_x2 y.1 v).trans (P.adj_inr_iff y.1 v)
      covers := fun u v huv ↦ by
        rcases P.covers huv with hunc | ⟨x, h1 | h2⟩
        · exact Or.inl (hle2 (hle1 hunc))
        · by_cases hx : x = x₀
          · subst hx
            left
            rcases Sym2.eq_iff.mp h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hle2 hac_G1
            · exact (hle2 hac_G1).symm
          · exact Or.inr ⟨⟨x, hx⟩, Or.inl h1⟩
        · by_cases hx : x = x₀
          · subst hx
            left
            rcases Sym2.eq_iff.mp h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hbd_G2
            · exact hbd_G2.symm
          · exact Or.inr ⟨⟨x, hx⟩, Or.inr h2⟩ }, ?_⟩
    exact Fintype.card_subtype_lt (fun h ↦ h rfl)

end Uncross

/-! ### 3. Stellation of Faces of Length `≥ 4` Preserving `3`-Connectivity -/

section Stellation

universe u
variable {W : Type u}

/-- Adding a new vertex `none : Option W` connected to `≥ 3` distinct vertices of a `3`-connected
graph `G` on `W` yields a `3`-vertex-connected graph on `Option W`. -/
private lemma isVertexConnected_three_option [Finite W] {G : SimpleGraph W}
    (h3 : G.IsVertexConnected 3) {H : SimpleGraph (Option W)}
    (hsub : ∀ a b : W, H.Adj (some a) (some b) ↔ G.Adj a b)
    (hdeg : 3 ≤ (H.neighborSet none).ncard) :
    H.IsVertexConnected 3 := by
  classical
  let _ := Fintype.ofFinite W
  rw [isVertexConnected_iff]
  constructor
  · have h4 : 4 ≤ Nat.card W := h3.add_one_le_natCard
    rw [ENat.card_eq_coe_fintype_card, Fintype.card_option]
    rw [Nat.card_eq_fintype_card] at h4
    exact_mod_cast (show 4 ≤ Fintype.card W + 1 by omega)
  · intro s hs_lt
    have hs_fin : s.Finite := Set.toFinite s
    have hs_lt3 : s.ncard < 3 := by
      rw [← hs_fin.cast_ncard_eq] at hs_lt; exact_mod_cast hs_lt
    let sW : Set W := {w : W | some w ∈ s}
    have hsW_card : sW.ncard ≤ s.ncard := by
      have himg : some '' sW ⊆ s := by rintro _ ⟨w, hw, rfl⟩; exact hw
      calc sW.ncard = (some '' sW).ncard :=
            (Set.ncard_image_of_injective sW (Option.some_injective W)).symm
        _ ≤ s.ncard := Set.ncard_le_ncard himg hs_fin
    have hG_conn : (G.induce sWᶜ).Preconnected := by
      apply (isVertexConnected_iff.mp h3).2
      rw [← (Set.toFinite sW).cast_ncard_eq]
      exact_mod_cast (show sW.ncard < 3 by omega)
    -- Every `some a, some b ∉ s` are reachable in `H.induce sᶜ` via `hG_conn`.
    have hreach_some : ∀ (a b : W) (ha : some a ∉ s) (hb : some b ∉ s),
        (H.induce sᶜ).Reachable ⟨some a, ha⟩ ⟨some b, hb⟩ := by
      intro a b ha hb
      obtain ⟨p⟩ := hG_conn ⟨a, ha⟩ ⟨b, hb⟩
      have hlift : ∀ {u v : ↑sWᶜ}, (G.induce sWᶜ).Walk u v →
          (H.induce sᶜ).Reachable ⟨some u.1, u.2⟩ ⟨some v.1, v.2⟩ := by
        intro u v q; induction q with
        | nil => exact Reachable.refl _
        | @cons x y z hxy tail ih =>
          have hadj : (H.induce sᶜ).Adj ⟨some x.1, x.2⟩ ⟨some y.1, y.2⟩ := (hsub x.1 y.1).mpr hxy
          exact (Adj.reachable hadj).trans ih
      exact hlift p
    -- If `none ∉ s`, `none` has a neighbor `some w₀ ∉ s` since `deg(none) ≥ 3 > |s|`.
    have hnone_adj : ∀ (hnone : none ∉ s), ∃ (w₀ : W) (hw₀ : some w₀ ∉ s),
        (H.induce sᶜ).Adj ⟨none, hnone⟩ ⟨some w₀, hw₀⟩ := by
      intro hnone
      have hdiff_ne : (H.neighborSet none \ s).Nonempty := by
        by_contra hemp; rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
        have hle := Set.ncard_le_ncard hemp hs_fin; omega
      obtain ⟨z, hzH, hzs⟩ := hdiff_ne
      cases z with
      | none => exact (hzH.ne rfl).elim
      | some w₀ => exact ⟨w₀, hzs, hzH⟩
    rintro ⟨a | a, ha⟩ ⟨b | b, hb⟩
    · exact Reachable.refl _
    · obtain ⟨w₀, hw₀, hadj⟩ := hnone_adj ha
      exact (Adj.reachable hadj).trans (hreach_some w₀ b hw₀ hb)
    · obtain ⟨w₀, hw₀, hadj⟩ := hnone_adj hb
      exact (hreach_some a w₀ ha hw₀).trans (Adj.reachable hadj).symm
    · exact hreach_some a b ha hb

/-- **Single-Face Stellation**: given a `3`-connected planar map `M` on `W` and a dart `d₀` on a
face `F` of length `m ≥ 4`, inserts a new vertex `none : Option W` inside `F` and joins it to all
`m` boundary vertices of `F`. Returns a `3`-connected planar map `M'` on `Option W` where:
- `G'.Adj (some a) (some b) ↔ G.Adj a b`,
- `G'.Adj none (some w) ↔ ∃ i < m, ((M.facePerm ^ i) d₀).fst = w`,
- every face outside `F` is preserved identically (same `facePerm`, same `faceLen`),
- every dart outside `F` has `M'.rot (some d) = some (M.rot d)` when `d.fst` is not on `F`,
- every dart on `F` or incident to `none` now lies in a triangular face of length `3`. -/
private theorem stellate_one_long_face [Finite W] {G : SimpleGraph W}
    (h3 : G.IsVertexConnected 3) (M : PlanarMap G) (d₀ : G.Dart) (h4 : 4 ≤ faceLen M d₀) :
    ∃ (G' : SimpleGraph (Option W)) (M' : PlanarMap G'),
      G'.IsVertexConnected 3 ∧
      (∀ a b : W, G'.Adj (some a) (some b) ↔ G.Adj a b) ∧
      (∀ w : W, G'.Adj none (some w) ↔ ∃ i < faceLen M d₀, ((M.facePerm ^ i) d₀).fst = w) ∧
      (∀ (d : G.Dart) (hd : G'.Adj (some d.fst) (some d.snd)),
        ¬ M.SameFace d d₀ →
        (∀ n : ℕ, ((M'.facePerm ^ n) ⟨(some d.fst, some d.snd), hd⟩).toProd =
          (some ((M.facePerm ^ n) d).fst, some ((M.facePerm ^ n) d).snd))) ∧
      (∀ (d : G.Dart) (hd : G'.Adj (some d.fst) (some d.snd)),
        (∀ e : G.Dart, M.SameFace e d₀ → e.fst ≠ d.fst) →
        (M'.rot ⟨(some d.fst, some d.snd), hd⟩).toProd = (some (M.rot d).fst, some (M.rot d).snd)) ∧
      (∀ d : G'.Dart,
        (∃ e : G.Dart, d.toProd = (some e.fst, some e.snd) ∧ ¬ M.SameFace e d₀) ∨
        faceLen M' d = 3) := by
  classical
  let _ := Fintype.ofFinite W
  have h2 : G.IsVertexConnected 2 := by
    rw [isVertexConnected_iff] at h3 ⊢
    exact ⟨le_trans (by decide : (2 : ENat) + 1 ≤ 3 + 1) h3.1,
      fun s hs ↦ h3.2 (lt_trans hs (by decide : (2 : ENat) < 3))⟩
  set m := faceLen M d₀
  have hper : (M.facePerm ^ m) d₀ = d₀ := facePerm_pow_faceLen M d₀
  -- Vertices `v_i = ((M.facePerm ^ i) d₀).fst` for `i < m` are pairwise distinct!
  have hv_inj : ∀ i j : ℕ, i < m → j < m →
      ((M.facePerm ^ i) d₀).fst = ((M.facePerm ^ j) d₀).fst → i = j := fun i j hi hj hEq ↦ by
    have h1 : M.SameFace d₀ ((M.facePerm ^ i) d₀) := ⟨(i : ℤ), by simp⟩
    have h2' : M.SameFace d₀ ((M.facePerm ^ j) d₀) := ⟨(j : ℤ), by simp⟩
    exact facePerm_pow_injOn M d₀ hi hj (M.eq_of_sameFace_of_fst_eq h2
      (M.sameFace_trans (M.sameFace_symm h1) h2') hEq)
  let d_arc (i : ℕ) : G.Dart := (M.facePerm ^ i) d₀
  let v_arc (i : ℕ) : W := (d_arc i).fst
  -- Step 0: attach leaf `none` at `v_arc 0 = d₀.fst` via `M.addLeaf d₀`.
  let G₀ : SimpleGraph (Option W) := addLeafGraph G d₀.fst
  let M₀ : PlanarMap G₀ := M.addLeaf d₀
  let lift0 (d : G.Dart) : G₀.Dart := dartEquivAddLeaf G d₀.fst (Sum.inl d)
  let e_false0 : G₀.Dart := dartEquivAddLeaf G d₀.fst (Sum.inr false)
  let e_true0 : G₀.Dart := dartEquivAddLeaf G d₀.fst (Sum.inr true)
  -- Inductive invariant for adding chords `(none, some (v_arc 1)), ..., (none, some (v_arc k))`
  -- for `k = 0, ..., m - 1`.
  have hstep : ∀ k : ℕ, k < m →
      ∃ (Gk : SimpleGraph (Option W)) (Mk : PlanarMap Gk) (ck ef : Gk.Dart),
        (∀ a b : W, Gk.Adj (some a) (some b) ↔ G.Adj a b) ∧
        (∀ w : W, Gk.Adj none (some w) ↔ ∃ i ≤ k, v_arc i = w) ∧
        ck.toProd = (none, some (v_arc k)) ∧
        ef.toProd = (some (v_arc 0), none) ∧
        (∀ (d : G.Dart) (hd : Gk.Adj (some d.fst) (some d.snd)), ¬ M.SameFace d d₀ →
          (Mk.facePerm ⟨(some d.fst, some d.snd), hd⟩).toProd =
            (some (M.facePerm d).fst, some (M.facePerm d).snd)) ∧
        (∀ (d : G.Dart) (hd : Gk.Adj (some d.fst) (some d.snd)),
          (∀ e : G.Dart, M.SameFace e d₀ → e.fst ≠ d.fst) →
          (Mk.rot ⟨(some d.fst, some d.snd), hd⟩).toProd =
            (some (M.rot d).fst, some (M.rot d).snd)) ∧
        (∀ j : ℕ, j < m - k →
          ((Mk.facePerm ^ (j + 1)) ck).toProd =
            (some (d_arc (k + j)).fst, some (d_arc (k + j)).snd)) ∧
        ((Mk.facePerm ^ (m - k + 1)) ck = ef) ∧
        (Mk.facePerm ef = ck) ∧
        (∀ d : Gk.Dart,
          (∃ e : G.Dart, d.toProd = (some e.fst, some e.snd) ∧ ¬ M.SameFace e d₀) ∨
          Mk.SameFace d ck ∨ faceLen Mk d = 3) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨G₀, M₀, e_true0, e_false0, fun _ _ ↦ Iff.rfl, ?_, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro w
        change w = d₀.fst ↔ _
        simp [v_arc, d_arc, eq_comm]
      · intro d hd hnot
        have hEq : (⟨(some d.fst, some d.snd), hd⟩ : G₀.Dart) = lift0 d := rfl
        have hne : M.facePerm d ≠ d₀ := fun h ↦ hnot ⟨1, by simpa using h⟩
        rw [hEq, M.addLeaf_facePerm_inl_of_ne hne]; rfl
      · intro d hd hnotv
        let _ := Classical.decEq G.Dart
        have hEq : (⟨(some d.fst, some d.snd), hd⟩ : G₀.Dart) = lift0 d := rfl
        rw [hEq]
        have hstep_rot : M₀.rot (lift0 d) =
            dartEquivAddLeaf G d₀.fst (addLeafSumRot M d₀ (Sum.inl d)) := by
          change ((dartEquivAddLeaf G d₀.fst).permCongr (addLeafSumRot M d₀))
            (dartEquivAddLeaf G d₀.fst (Sum.inl d)) = _
          rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
        have hne_d0 : M.rot d ≠ d₀ := fun h ↦
          hnotv d₀ (M.sameFace_refl d₀) (by rw [← h, M.rot_fst])
        have hsum : addLeafSumRot M d₀ (Sum.inl d) = Sum.inl (M.rot d) := by
          change Equiv.swap (Sum.inr false) (Sum.inl d₀) (Sum.inl (M.rot d)) = Sum.inl (M.rot d)
          rw [Equiv.swap_apply_of_ne_of_ne Sum.inl_ne_inr (fun h ↦ hne_d0 (Sum.inl.inj h))]
        rw [hstep_rot, hsum]; rfl
      · intro j hj
        have havoid : ∀ i, 0 < i → i ≤ m - 1 → (M.facePerm ^ i) d₀ ≠ d₀ := fun i hi0 him hEq ↦ by
          have := facePerm_pow_injOn M d₀ (i := i) (j := 0) (by omega) (by omega)
            (by simpa using hEq)
          omega
        have hpow := M.addLeaf_pow_facePerm_arc (d₁ := d₀) (m := m - 1) havoid j (by omega)
        rw [hpow]; simp [d_arc]
      · have havoid : ∀ i, 0 < i → i ≤ m - 1 → (M.facePerm ^ i) d₀ ≠ d₀ := fun i hi0 him hEq ↦ by
          have := facePerm_pow_injOn M d₀ (i := i) (j := 0) (by omega) (by omega)
            (by simpa using hEq)
          omega
        have hlast := M.addLeaf_pow_facePerm_arc (d₁ := d₀) (m := m - 1) havoid (m - 1) le_rfl
        have hprev : M.facePerm ((M.facePerm ^ (m - 1)) d₀) = d₀ := by
          rw [← Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel (by omega)]; exact hper
        rw [show m - 0 + 1 = (m - 1 + 1) + 1 by omega, pow_succ', Perm.mul_apply, hlast]
        exact M.addLeaf_facePerm_prev_eq_false hprev
      · exact M.addLeaf_facePerm_false d₀
      · intro d
        obtain ⟨x, rfl⟩ := (dartEquivAddLeaf G d₀.fst).surjective d
        rcases x with e | b
        · by_cases hsf : M.SameFace e d₀
          · right; left; exact M₀.sameFace_symm (M.addLeaf_sameFace_of_sameFace d₀ e hsf.symm)
          · left; exact ⟨e, rfl, hsf⟩
        · cases b
          · right; left; exact ⟨1, by rw [zpow_one]; exact M.addLeaf_facePerm_false d₀⟩
          · right; left; exact M₀.sameFace_refl e_true0
    | succ k ih =>
      intro hkm
      obtain ⟨Gk, Mk, ck, ef, hsubk, hadjk, hck_prod, hef_prod, hface_out, hrot_out,
        harc, hlast, hef_next, hdarts⟩ := ih (by omega)
      -- Add chord between `d₁ := ck` (tail `none`) and `d₂ := (Mk.facePerm ^ 2) ck`.
      let d₂ : Gk.Dart := (Mk.facePerm ^ 2) ck
      have hd₂_prod : d₂.toProd = (some (d_arc (k + 1)).fst, some (d_arc (k + 1)).snd) := by
        simpa [d₂] using harc 1 (by omega)
      have hd₂_fst : d₂.fst = some (v_arc (k + 1)) := congrArg Prod.fst hd₂_prod
      have hck_fst : ck.fst = none := congrArg Prod.fst hck_prod
      have hne_d : ck.fst ≠ d₂.fst := by rw [hck_fst, hd₂_fst]; simp
      have hnadj_d : ¬ Gk.Adj ck.fst d₂.fst := by
        rw [hck_fst, hd₂_fst, hadjk]
        rintro ⟨i, hik, hiEq⟩
        have := hv_inj i (k + 1) (by omega) hkm hiEq; omega
      have hsf_12 : Mk.SameFace ck d₂ := ⟨2, by simp [d₂]⟩
      let G' := addEdgeGraph Gk ck.fst d₂.fst
      let M' := Mk.addChord hsf_12 hne_d hnadj_d
      let e_new := dartEquivAddEdge Gk hne_d hnadj_d
      let ck' : G'.Dart := e_new (Sum.inr false)
      let ef' : G'.Dart := e_new (Sum.inl ef)
      let d_tr : G'.Dart := e_new (Sum.inr true)
      have hsub' : ∀ a b : W, G'.Adj (some a) (some b) ↔ G.Adj a b := fun a b ↦ by
        rw [addEdgeGraph_adj, hsubk]; constructor
        · rintro (h | ⟨_, ⟨h1, _⟩ | ⟨_, h2⟩⟩)
          · exact h
          · rw [hck_fst] at h1; cases h1
          · rw [hck_fst] at h2; cases h2
        · exact Or.inl
      have hadj' : ∀ w : W, G'.Adj none (some w) ↔ ∃ i ≤ k + 1, v_arc i = w := fun w ↦ by
        rw [addEdgeGraph_adj, hadjk, hck_fst, hd₂_fst]; constructor
        · rintro (⟨i, hi, rfl⟩ | ⟨_, ⟨_, hw⟩ | ⟨h1, _⟩⟩)
          · exact ⟨i, by omega, rfl⟩
          · exact ⟨k + 1, le_rfl, (Option.some.inj hw).symm⟩
          · cases h1
        · rintro ⟨i, hi, rfl⟩
          by_cases hik : i ≤ k
          · exact Or.inl ⟨i, hik, rfl⟩
          · have heqi : i = k + 1 := by omega
            subst heqi; exact Or.inr ⟨by simp, Or.inl ⟨rfl, rfl⟩⟩
      have hck_per : (Mk.facePerm ^ (m - k + 2)) ck = ck := by
        rw [pow_succ', Perm.mul_apply, hlast, hef_next]
      have hck_arc_ne : ∀ j : ℕ, 1 ≤ j → j ≤ m - k + 1 → (Mk.facePerm ^ j) ck ≠ ck :=
        fun j hj1 hjm hEq ↦ by
        have hfst := congrArg (fun x : Gk.Dart ↦ x.fst) hEq
        rw [hck_fst] at hfst
        by_cases hjm' : j ≤ m - k
        · have hp := harc (j - 1) (by omega)
          rw [Nat.sub_add_cancel hj1] at hp
          have := congrArg Prod.fst hp; rw [this] at hfst; cases hfst
        · have hjEq : j = m - k + 1 := by omega
          subst hjEq; rw [hlast] at hfst
          have := congrArg Prod.fst hef_prod; rw [this] at hfst; cases hfst
      have hd₂_avoid : ∀ i : ℕ, 0 < i → i ≤ m - (k + 1) - 1 →
          (Mk.facePerm ^ i) d₂ ≠ ck ∧ (Mk.facePerm ^ i) d₂ ≠ d₂ := fun i hi0 him ↦ by
        have hpow_d2 : (Mk.facePerm ^ i) d₂ = (Mk.facePerm ^ (i + 2)) ck := by
          dsimp only [d₂]; rw [← Perm.mul_apply, ← pow_add]
        constructor
        · rw [hpow_d2]; exact hck_arc_ne (i + 2) (by omega) (by omega)
        · intro hEq
          have hfst := congrArg (fun x : Gk.Dart ↦ x.fst) hEq
          rw [hpow_d2] at hfst
          have hp := harc (i + 1) (by omega)
          have hf1 := congrArg Prod.fst hp
          rw [show i + 1 + 1 = i + 2 from rfl] at hf1
          rw [hf1, hd₂_fst] at hfst
          have := hv_inj (k + (i + 1)) (k + 1) (by omega) hkm (Option.some.inj hfst)
          omega
      have hd₂_avoid_ef : ∀ i : ℕ, 0 < i → i ≤ m - (k + 1) →
          (Mk.facePerm ^ i) d₂ ≠ ck ∧ (Mk.facePerm ^ i) d₂ ≠ d₂ := fun i hi0 him ↦ by
        by_cases hilt : i ≤ m - (k + 1) - 1
        · exact hd₂_avoid i hi0 hilt
        · have hiEq : i = m - (k + 1) := by omega
          subst hiEq
          have hEq_ef : (Mk.facePerm ^ (m - (k + 1))) d₂ = ef := by
            dsimp only [d₂]; rw [← Perm.mul_apply, ← pow_add,
              show m - (k + 1) + 2 = m - k + 1 by omega, hlast]
          rw [hEq_ef]
          refine ⟨?_, ?_⟩
          · intro h
            have h1 := congrArg (fun x : Gk.Dart ↦ x.fst) h
            rw [hck_fst, congrArg Prod.fst hef_prod] at h1; cases h1
          · intro h
            have h1 := congrArg (fun x : Gk.Dart ↦ x.fst) h
            rw [hd₂_fst, congrArg Prod.fst hef_prod] at h1
            have := hv_inj 0 (k + 1) (by omega) hkm (Option.some.inj h1); omega
      -- Split-off triangle `d_tr → e_new (inl ck) → e_new (inl (Mk.facePerm ck)) → d_tr`.
      have hM'_fp : let _ := Classical.decEq Gk.Dart
          M'.facePerm = e_new.permCongr (addChordSumRot Mk ck d₂ * addEdgeSumSymm Gk) := by
        let _ := Classical.decEq Gk.Dart
        rw [PlanarMap.facePerm_def]
        change e_new.permCongr (addChordSumRot Mk ck d₂) * G'.dartSymmPerm = _
        rw [← addEdgeSumSymm_permCongr (G := Gk) hne_d hnadj_d, ← Equiv.permCongr_mul]
      have htr_1 : M'.facePerm d_tr = e_new (Sum.inl ck) :=
        Mk.addChord_facePerm_true hsf_12 hne_d hnadj_d
      have htr_2 : M'.facePerm (e_new (Sum.inl ck)) = e_new (Sum.inl (Mk.facePerm ck)) := by
        let _ := Classical.decEq Gk.Dart
        rw [hM'_fp, Equiv.permCongr_apply, Equiv.symm_apply_apply]
        have hne1 : Mk.facePerm ck ≠ ck := hck_arc_ne 1 (by omega) (by omega)
        have hne2 : Mk.facePerm ck ≠ d₂ := fun h ↦ by
          have hf1 := congrArg Prod.fst (harc 0 (by omega))
          have hfst := congrArg (fun x : Gk.Dart ↦ x.fst) h
          rw [show (Mk.facePerm ^ (0 + 1)) ck = Mk.facePerm ck by simp] at hf1
          rw [hf1, hd₂_fst] at hfst
          have := hv_inj (k + 0) (k + 1) (by omega) hkm (Option.some.inj hfst); omega
        exact congrArg e_new (addChordSumFace_inl_of_ne Mk hne1 hne2)
      have htr_3 : M'.facePerm (e_new (Sum.inl (Mk.facePerm ck))) = d_tr := by
        let _ := Classical.decEq Gk.Dart
        rw [hM'_fp, Equiv.permCongr_apply, Equiv.symm_apply_apply]
        have hprev2 : Mk.facePerm (Mk.facePerm ck) = d₂ := by
          dsimp only [d₂]; rw [pow_two, Perm.mul_apply]
        exact congrArg e_new (addChordSumFace_inl_eq_second Mk hprev2)
      have htr_len : faceLen M' d_tr = 3 := by
        have hper3 : (M'.facePerm ^ 3) d_tr = d_tr := by
          rw [show (3 : ℕ) = 1 + 1 + 1 from rfl, pow_add, pow_add, pow_one,
            Perm.mul_apply, Perm.mul_apply, htr_1, htr_2, htr_3]
        have hne1 : M'.facePerm d_tr ≠ d_tr := by
          rw [htr_1]; exact fun h ↦ Sum.inl_ne_inr (e_new.injective h)
        have hne2 : (M'.facePerm ^ 2) d_tr ≠ d_tr := by
          rw [pow_two, Perm.mul_apply, htr_1, htr_2]
          exact fun h ↦ Sum.inl_ne_inr (e_new.injective h)
        have hle3 : faceLen M' d_tr ≤ 3 :=
          (show Function.IsPeriodicPt M'.facePerm 3 d_tr from hper3).minimalPeriod_le (by omega)
        have hge3 : 3 ≤ faceLen M' d_tr := by
          have hpos := faceLen_pos M' d_tr
          by_contra hlt; have hc : faceLen M' d_tr = 1 ∨ faceLen M' d_tr = 2 := by omega
          rcases hc with h1 | h2
          · exact hne1 (by simpa [h1] using facePerm_pow_faceLen M' d_tr)
          · exact hne2 (by simpa [h2] using facePerm_pow_faceLen M' d_tr)
        omega
      refine ⟨G', M', ck', ef', hsub', hadj', by simp [ck', e_new, hck_fst, hd₂_fst],
        by simp [ef', e_new, hef_prod], ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro d hd hnot
        have hd_k : Gk.Adj (some d.fst) (some d.snd) := (hsubk d.fst d.snd).mpr d.adj
        let dk : Gk.Dart := ⟨(some d.fst, some d.snd), hd_k⟩
        have hnot_ck : ¬ Mk.SameFace dk ck := by
          intro hsf
          obtain ⟨j, hj⟩ := (sameCycle_iff_exists_nat_pow_of_finite Mk.facePerm ck dk).mp hsf.symm
          have hmod : (Mk.facePerm ^ (j % (m - k + 2))) ck = dk := by
            have hq : ∀ q r, (Mk.facePerm ^ ((m - k + 2) * q + r)) ck = (Mk.facePerm ^ r) ck :=
              fun q r ↦ by
              rw [Nat.add_comm, pow_add, Perm.mul_apply]
              have hq0 : (Mk.facePerm ^ ((m - k + 2) * q)) ck = ck := by
                induction q with
                | zero => simp
                | succ q ihq => rw [Nat.mul_succ, pow_add, Perm.mul_apply, hck_per, ihq]
              rw [hq0]
            have hdiv := Nat.div_add_mod j (m - k + 2)
            rw [← hdiv, hq] at hj; exact hj
          set r := j % (m - k + 2)
          have hr_lt : r < m - k + 2 := Nat.mod_lt j (by omega)
          by_cases hr0 : r = 0
          · rw [hr0, pow_zero, Perm.one_apply] at hmod
            have h1 := congrArg (fun x : Gk.Dart ↦ x.fst) hmod; rw [hck_fst] at h1; cases h1
          · by_cases hrlast : r = m - k + 1
            · rw [hrlast, hlast] at hmod
              have h1 := congrArg (fun x : Gk.Dart ↦ x.snd) hmod
              rw [congrArg Prod.snd hef_prod] at h1; cases h1
            · have hp := harc (r - 1) (by omega)
              rw [Nat.sub_add_cancel (by omega), hmod] at hp
              have hd_eq : d = d_arc (k + (r - 1)) := by
                ext
                · exact Option.some.inj (congrArg Prod.fst hp)
                · exact Option.some.inj (congrArg Prod.snd hp)
              have hsf_d : M.SameFace d₀ (d_arc (k + (r - 1))) :=
                ⟨((k + (r - 1) : ℕ) : ℤ), by rw [zpow_natCast]⟩
              exact hnot (hd_eq ▸ M.sameFace_symm hsf_d)
        have hpow1 := Mk.addChord_pow_facePerm_of_not_sameFace hsf_12 hne_d hnadj_d hnot_ck 1
        rw [pow_one, pow_one] at hpow1
        have heq1 : (⟨(some d.fst, some d.snd), hd⟩ : G'.Dart) = e_new (Sum.inl dk) := rfl
        rw [heq1, hpow1]
        exact hface_out d hd_k hnot
      · intro d hd hnotv
        let _ := Classical.decEq Gk.Dart
        have hd_k : Gk.Adj (some d.fst) (some d.snd) := (hsubk d.fst d.snd).mpr d.adj
        let dk : Gk.Dart := ⟨(some d.fst, some d.snd), hd_k⟩
        have hstep_rot : M'.rot (e_new (Sum.inl dk)) =
            e_new (addChordSumRot Mk ck d₂ (Sum.inl dk)) := by
          change (e_new.permCongr (addChordSumRot Mk ck d₂)) (e_new (Sum.inl dk)) = _
          rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
        have hne1 : Mk.rot dk ≠ ck := fun h ↦ by
          have := Mk.rot_fst dk; rw [h, hck_fst] at this; cases this
        have hne2 : Mk.rot dk ≠ d₂ := fun h ↦ by
          have h1 := Mk.rot_fst dk; rw [h, hd₂_fst] at h1
          have hsf_k1 : M.SameFace d₀ (d_arc (k + 1)) := ⟨((k + 1 : ℕ) : ℤ), by rw [zpow_natCast]⟩
          exact hnotv (d_arc (k + 1)) (M.sameFace_symm hsf_k1) (Option.some.inj h1)
        have hrot_inl : addChordSumRot Mk ck d₂ (Sum.inl dk) = Sum.inl (Mk.rot dk) := by
          change Equiv.swap (Sum.inr false) (Sum.inl ck)
            (Equiv.swap (Sum.inr true) (Sum.inl d₂) (Sum.inl (Mk.rot dk))) = Sum.inl (Mk.rot dk)
          rw [Equiv.swap_apply_of_ne_of_ne Sum.inl_ne_inr (fun h ↦ hne2 (Sum.inl.inj h)),
            Equiv.swap_apply_of_ne_of_ne Sum.inl_ne_inr (fun h ↦ hne1 (Sum.inl.inj h))]
        have heq1 : (⟨(some d.fst, some d.snd), hd⟩ : G'.Dart) = e_new (Sum.inl dk) := rfl
        rw [heq1, hstep_rot, hrot_inl]
        exact hrot_out d hd_k hnotv
      · -- New open face arc `ck' → d_arc (k+1) → ... → d_arc (m-1)`.
        intro j hj
        have hpow := Mk.addChord_pow_facePerm_false_arc hsf_12 hne_d hnadj_d
          (m := m - (k + 1)) hd₂_avoid_ef j (by omega)
        rw [show ((M'.facePerm ^ (j + 1)) ck') = e_new (Sum.inl ((Mk.facePerm ^ j) d₂)) from hpow]
        dsimp only [d₂, e_new]; rw [← Perm.mul_apply, ← pow_add]
        have h := harc (j + 1) (by omega)
        have heq_idx : k + (j + 1) = k + 1 + j := by omega
        rw [heq_idx] at h
        exact h
      · -- `(M'.facePerm ^ (m - (k + 1) + 1)) ck' = ef'`!
        have hpow := Mk.addChord_pow_facePerm_false_arc hsf_12 hne_d hnadj_d
          (m := m - (k + 1)) hd₂_avoid_ef (m - (k + 1)) le_rfl
        rw [show (M'.facePerm ^ (m - (k + 1) + 1)) ck' =
          e_new (Sum.inl ((Mk.facePerm ^ (m - (k + 1))) d₂)) from hpow]
        congr 1; congr 1
        dsimp only [d₂]; rw [← Perm.mul_apply, ← pow_add,
          show m - (k + 1) + 2 = m - k + 1 by omega, hlast]
      · -- `M'.facePerm ef' = ck'`!
        exact Mk.addChord_facePerm_prev_eq_false hsf_12 hne_d hnadj_d hef_next
      · -- Exhaustive classification of all darts of `G'`!
        intro d
        obtain ⟨x, rfl⟩ := e_new.surjective d
        rcases x with dk | b
        · rcases hdarts dk with ⟨e, he_prod, he_not⟩ | hsf_ck | hlen3
          · left; exact ⟨e, he_prod, he_not⟩
          · have : Finite Gk.Dart := Mk.finite_dart
            obtain ⟨j, hj⟩ :=
              (sameCycle_iff_exists_nat_pow_of_finite Mk.facePerm ck dk).mp hsf_ck.symm
            have hmod : (Mk.facePerm ^ (j % (m - k + 2))) ck = dk := by
              have hq : ∀ q r, (Mk.facePerm ^ ((m - k + 2) * q + r)) ck = (Mk.facePerm ^ r) ck :=
                fun q r ↦ by
                rw [Nat.add_comm, pow_add, Perm.mul_apply]
                have hq0 : (Mk.facePerm ^ ((m - k + 2) * q)) ck = ck := by
                  induction q with
                  | zero => simp
                  | succ q ihq => rw [Nat.mul_succ, pow_add, Perm.mul_apply, hck_per, ihq]
                rw [hq0]
              have hdiv := Nat.div_add_mod j (m - k + 2)
              rw [← hdiv, hq] at hj; exact hj
            set r := j % (m - k + 2)
            have hr_lt : r < m - k + 2 := Nat.mod_lt j (by omega)
            by_cases hr0 : r = 0
            · rw [hr0, pow_zero, Perm.one_apply] at hmod; subst hmod
              right; right
              have hsf_tr : M'.SameFace (e_new (Sum.inl ck)) d_tr :=
                M'.sameFace_symm ⟨1, by rw [zpow_one]; exact htr_1⟩
              rw [faceLen_of_sameFace M' hsf_tr, htr_len]
            · by_cases hr1 : r = 1
              · rw [hr1, pow_one] at hmod; subst hmod
                right; right
                have hsf_tr : M'.SameFace (e_new (Sum.inl (Mk.facePerm ck))) d_tr :=
                  ⟨1, by rw [zpow_one]; exact htr_3⟩
                rw [faceLen_of_sameFace M' hsf_tr, htr_len]
              · right; left
                have hpow := Mk.addChord_pow_facePerm_false_arc hsf_12 hne_d hnadj_d
                  (m := m - (k + 1)) hd₂_avoid_ef (r - 2) (by omega)
                have hEq : (Mk.facePerm ^ (r - 2)) d₂ = dk := by
                  dsimp only [d₂]; rw [← Perm.mul_apply, ← pow_add, Nat.sub_add_cancel (by omega),
                    hmod]
                rw [hEq] at hpow
                have hsf_c : M'.SameFace ck' (e_new (Sum.inl dk)) :=
                  ⟨((r - 2 + 1 : ℕ) : ℤ), by rw [zpow_natCast]; exact hpow⟩
                exact M'.sameFace_symm hsf_c
          · by_cases hsf_ck : Mk.SameFace dk ck
            · exfalso
              have hlen_ck : faceLen Mk ck = 3 := by
                rw [← faceLen_of_sameFace Mk hsf_ck]; exact hlen3
              exact hck_arc_ne 3 (by omega) (by omega) (by
                simpa [hlen_ck] using facePerm_pow_faceLen Mk ck)
            · right; right
              have hpow_eq : ∀ n : ℕ, ((M'.facePerm ^ n) (e_new (Sum.inl dk))) =
                  e_new (Sum.inl ((Mk.facePerm ^ n) dk)) :=
                Mk.addChord_pow_facePerm_of_not_sameFace hsf_12 hne_d hnadj_d hsf_ck
              have hper3 : Function.IsPeriodicPt M'.facePerm 3 (e_new (Sum.inl dk)) := by
                change (M'.facePerm ^ 3) _ = _
                rw [hpow_eq 3, show (Mk.facePerm ^ 3) dk = dk by
                  simpa [hlen3] using facePerm_pow_faceLen Mk dk]
              have hle3 : faceLen M' (e_new (Sum.inl dk)) ≤ 3 := hper3.minimalPeriod_le (by omega)
              have hge3 : 3 ≤ faceLen M' (e_new (Sum.inl dk)) := by
                have hpos := faceLen_pos M' (e_new (Sum.inl dk))
                by_contra hlt
                have hper_k : Function.IsPeriodicPt Mk.facePerm
                    (faceLen M' (e_new (Sum.inl dk))) dk := by
                  change (Mk.facePerm ^ _) dk = dk
                  have := facePerm_pow_faceLen M' (e_new (Sum.inl dk))
                  rw [hpow_eq] at this; exact Sum.inl.inj (e_new.injective this)
                have := hper_k.minimalPeriod_le hpos
                change faceLen Mk dk ≤ _ at this; omega
              omega
        · cases b
          · right; left; exact M'.sameFace_refl ck'
          · right; right; exact htr_len
  obtain ⟨Gf, Mf, ckf, eff, hsubf, hadjf, _, _, hface_out, hrot_out,
    _, hlastf, heff_next, hdartsf⟩ := hstep (m - 1) (by omega)
  have hdeg_none : 3 ≤ (Gf.neighborSet none).ncard := by
    have hsub_img : (fun i : Fin m ↦ some (v_arc i.val)) '' Set.univ ⊆ Gf.neighborSet none := by
      rintro _ ⟨i, -, rfl⟩
      exact (hadjf (v_arc i.val)).mpr ⟨i.val, by omega, rfl⟩
    have hinj_img : Function.Injective (fun i : Fin m ↦ some (v_arc i.val)) := fun i j h ↦
      Fin.ext (hv_inj i.val j.val i.isLt j.isLt (Option.some.inj h))
    have hcard_img : ((fun i : Fin m ↦ some (v_arc i.val)) '' Set.univ).ncard = m := by
      rw [Set.ncard_image_of_injective _ hinj_img, Set.ncard_univ, Nat.card_fin]
    have hle := Set.ncard_le_ncard hsub_img (Set.toFinite _)
    omega
  have h3f : Gf.IsVertexConnected 3 := isVertexConnected_three_option h3 hsubf hdeg_none
  have h2f : Gf.IsVertexConnected 2 := by
    rw [isVertexConnected_iff] at h3f ⊢
    exact ⟨le_trans (by decide : (2 : ENat) + 1 ≤ 3 + 1) h3f.1,
      fun s hs ↦ h3f.2 (lt_trans hs (by decide : (2 : ENat) < 3))⟩
  have hckf_len3 : faceLen Mf ckf = 3 := by
    have hper3 : Function.IsPeriodicPt Mf.facePerm 3 ckf := by
      change (Mf.facePerm ^ 3) ckf = ckf
      rw [show (3 : ℕ) = (m - (m - 1) + 1) + 1 by omega, pow_succ', Perm.mul_apply, hlastf,
        heff_next]
    have hle3 : faceLen Mf ckf ≤ 3 := hper3.minimalPeriod_le (by omega)
    have hge3 := three_le_faceLen h2f Mf ckf
    omega
  refine ⟨Gf, Mf, h3f, hsubf, fun w ↦ (hadjf w).trans ⟨fun ⟨i, hi, h⟩ ↦ ⟨i, by omega, h⟩,
    fun ⟨i, hi, h⟩ ↦ ⟨i, by omega, h⟩⟩, ?_, hrot_out, ?_⟩
  · intro d hd hnot n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply]
      have hnot_n : ¬ M.SameFace ((M.facePerm ^ n) d) d₀ := fun h ↦
        hnot (M.sameFace_trans ⟨(n : ℤ), by simp⟩ h)
      have hstep_n : ((Mf.facePerm ^ n) ⟨(some d.fst, some d.snd), hd⟩) =
          ⟨(some ((M.facePerm ^ n) d).fst, some ((M.facePerm ^ n) d).snd),
            (hsubf _ _).mpr ((M.facePerm ^ n) d).adj⟩ := Dart.ext _ _ ih
      rw [hstep_n]
      exact hface_out _ _ hnot_n
  · intro d
    rcases hdartsf d with h1 | hsf | h3'
    · exact Or.inl h1
    · right; rw [faceLen_of_sameFace Mf hsf, hckf_len3]
    · exact Or.inr h3'

/-- **Full Stellation of a Clean `3`-Connected `OnePlanarMap`**: given a `3`-connected
`OnePlanarMap V X` whose crossing faces all have length `3` and which has no duplicate crossed
edges, stellates every face of length `≥ 4` by adding dummy real vertices, producing a `3`-connected
triangulated `OnePlanarMap V' X` with an injection `ι : V → V'` preserving real adjacencies,
crossing neighborhoods, crossing rotations, and no-duplicate-crossed-edges. -/
theorem stellate_all_long_faces {V X : Type u} [Finite V] [Finite X]
    (K : OnePlanarMap V X) (h3 : K.G.IsVertexConnected 3)
    (hkite3 : ∀ (x : X) (d : K.G.Dart), d.fst = Sum.inr x → faceLen K.M d = 3) :
    ∃ (V' : Type u) (_ : Finite V') (ι : V → V') (K' : OnePlanarMap V' X),
      Function.Injective ι ∧
      K'.G.IsVertexConnected 3 ∧
      (∀ u v : V, K'.G.Adj (Sum.inl (ι u)) (Sum.inl (ι v)) ↔ K.G.Adj (Sum.inl u) (Sum.inl v)) ∧
      (∀ (x : X) (w : V'), K'.G.Adj (Sum.inr x) (Sum.inl w) ↔
        ∃ v : V, w = ι v ∧ K.G.Adj (Sum.inr x) (Sum.inl v)) ∧
      (∀ (x : X) (d : K.G.Dart), d.fst = Sum.inr x →
        ∃ (d' : K'.G.Dart), d'.fst = Sum.inr x ∧
          (∀ v : V, d.snd = Sum.inl v → d'.snd = Sum.inl (ι v)) ∧
          (∀ v : V, (K.M.rot d).snd = Sum.inl v → (K'.M.rot d').snd = Sum.inl (ι v))) ∧
      (∀ d : K'.G.Dart, faceLen K'.M d = 3) := by
  classical
  -- Count darts lying on faces of length `≥ 4` and induct on this count `n`!
  let longCount : ∀ {W : Type u} [Finite W] (K0 : OnePlanarMap W X), ℕ :=
    fun {_ _} K0 ↦ ({d : K0.G.Dart | 4 ≤ faceLen K0.M d} : Set K0.G.Dart).ncard
  suffices hrec : ∀ n : ℕ, ∀ {W : Type u} [Finite W] (K0 : OnePlanarMap W X),
      K0.G.IsVertexConnected 3 →
      (∀ (x : X) (d : K0.G.Dart), d.fst = Sum.inr x → faceLen K0.M d = 3) →
      longCount K0 ≤ n →
      ∃ (V' : Type u) (_ : Finite V') (ι : W → V') (K' : OnePlanarMap V' X),
        Function.Injective ι ∧
        K'.G.IsVertexConnected 3 ∧
        (∀ u v : W, K'.G.Adj (Sum.inl (ι u)) (Sum.inl (ι v)) ↔
          K0.G.Adj (Sum.inl u) (Sum.inl v)) ∧
        (∀ (x : X) (w : V'), K'.G.Adj (Sum.inr x) (Sum.inl w) ↔
          ∃ v : W, w = ι v ∧ K0.G.Adj (Sum.inr x) (Sum.inl v)) ∧
        (∀ (x : X) (d : K0.G.Dart) (hd : d.fst = Sum.inr x),
          ∃ (d' : K'.G.Dart), d'.fst = Sum.inr x ∧
            (∀ v : W, d.snd = Sum.inl v → d'.snd = Sum.inl (ι v)) ∧
            (∀ v : W, (K0.M.rot d).snd = Sum.inl v → (K'.M.rot d').snd = Sum.inl (ι v))) ∧
        (∀ d : K'.G.Dart, faceLen K'.M d = 3) from
    hrec (longCount K) K h3 hkite3 le_rfl
  intro n
  induction n with
  | zero =>
    intro W _ K0 h30 hk0 hlen0
    have : Finite K0.G.Dart := K0.M.finite_dart
    have hall3 : ∀ d : K0.G.Dart, faceLen K0.M d = 3 := fun d ↦ by
      have hge3 := three_le_faceLen K0.conn K0.M d
      by_contra hne3
      have hge4 : 4 ≤ faceLen K0.M d := by omega
      have hpos : 0 < longCount K0 :=
        (Set.ncard_pos (Set.toFinite _)).mpr ⟨d, hge4⟩
      omega
    refine ⟨W, ‹_›, id, K0, Function.injective_id, h30, fun _ _ ↦ Iff.rfl,
      fun x w ↦ ⟨fun h ↦ ⟨w, rfl, h⟩, fun ⟨_, rfl, h⟩ ↦ h⟩,
      fun x d hd ↦ ⟨d, hd, fun _ h ↦ h, fun _ h ↦ h⟩, hall3⟩
  | succ n ih =>
    intro W _ K0 h30 hk0 hlen_n
    by_cases hall : ∀ d : K0.G.Dart, faceLen K0.M d = 3
    · refine ⟨W, ‹_›, id, K0, Function.injective_id, h30, fun _ _ ↦ Iff.rfl,
        fun x w ↦ ⟨fun h ↦ ⟨w, rfl, h⟩, fun ⟨_, rfl, h⟩ ↦ h⟩,
        fun x d hd ↦ ⟨d, hd, fun _ h ↦ h, fun _ h ↦ h⟩, hall⟩
    · push Not at hall
      obtain ⟨d₀, hd₀_ne3⟩ := hall
      have hge4 : 4 ≤ faceLen K0.M d₀ := by
        have := three_le_faceLen K0.conn K0.M d₀; omega
      -- Since `hk0` says every crossing face has length `3`, `d₀`'s face avoids all `X`.
      have hd₀_noX : ∀ (e : K0.G.Dart), K0.M.SameFace e d₀ → ∀ x : X, e.fst ≠ Sum.inr x := by
        intro e hsf x he
        have hlen := faceLen_of_sameFace K0.M hsf
        rw [hk0 x e he] at hlen; omega
      obtain ⟨G₁, M₁, h3₁, hsub₁, hadj_none, hface_out, hrot_out, hdarts₁⟩ :=
        stellate_one_long_face h30 K0.M d₀ hge4
      -- Transport `Option (W ⊕ X)` along `eOpt : Option (W ⊕ X) ≃ (Option W) ⊕ X`!
      let eOpt : Option (W ⊕ X) ≃ (Option W) ⊕ X :=
        { toFun := fun z ↦ match z with
            | none => Sum.inl none
            | some (Sum.inl w) => Sum.inl (some w)
            | some (Sum.inr x) => Sum.inr x
          invFun := fun z ↦ match z with
            | Sum.inl none => none
            | Sum.inl (some w) => some (Sum.inl w)
            | Sum.inr x => some (Sum.inr x)
          left_inv := by rintro (_ | (w | x)) <;> rfl
          right_inv := by rintro ((_ | w) | x) <;> rfl }
      let G₁' : SimpleGraph ((Option W) ⊕ X) := G₁.map eOpt.toEmbedding
      let iso₁ : G₁ ≃g G₁' :=
        { toEquiv := eOpt
          map_rel_iff' := fun {a b} ↦ by
            rw [SimpleGraph.map_adj]
            exact ⟨fun ⟨x, y, h, hx, hy⟩ ↦ by rwa [← eOpt.injective hx, ← eOpt.injective hy],
                   fun h ↦ ⟨a, b, h, rfl, rfl⟩⟩ }
      let M₁' : PlanarMap G₁' := M₁.ofIso iso₁
      have h3₁' : G₁'.IsVertexConnected 3 := iso₁.isVertexConnected_iff.mpr h3₁
      have h2₁' : G₁'.IsVertexConnected 2 := by
        rw [isVertexConnected_iff] at h3₁' ⊢
        exact ⟨le_trans (by decide : (2 : ENat) + 1 ≤ 3 + 1) h3₁'.1,
          fun s hs ↦ h3₁'.2 (lt_trans hs (by decide : (2 : ENat) < 3))⟩
      have hno_xx₁ : ∀ x₁ x₂ : X, ¬ G₁'.Adj (Sum.inr x₁) (Sum.inr x₂) := fun x₁ x₂ h ↦ by
        have h' : G₁.Adj (some (Sum.inr x₁)) (some (Sum.inr x₂)) :=
          iso₁.symm.map_adj_iff.mpr h
        exact K0.no_xx x₁ x₂ ((hsub₁ _ _).mp h')
      have hadj_x₁ : ∀ (x : X) (w : Option W), G₁'.Adj (Sum.inr x) (Sum.inl w) ↔
          ∃ v : W, w = some v ∧ K0.G.Adj (Sum.inr x) (Sum.inl v) := fun x w ↦ by
        cases w with
        | none =>
          constructor
          · intro h
            have h' : G₁.Adj none (some (Sum.inr x)) := (iso₁.symm.map_adj_iff.mpr h).symm
            obtain ⟨i, hi, heq⟩ := (hadj_none (Sum.inr x)).mp h'
            have hsf_i : K0.M.SameFace d₀ ((K0.M.facePerm ^ i) d₀) := ⟨(i : ℤ), by simp⟩
            exact (hd₀_noX ((K0.M.facePerm ^ i) d₀) (K0.M.sameFace_symm hsf_i) x heq).elim
          · rintro ⟨_, h, _⟩; cases h
        | some v =>
          constructor
          · intro h
            have h' : G₁.Adj (some (Sum.inr x)) (some (Sum.inl v)) := iso₁.symm.map_adj_iff.mpr h
            exact ⟨v, rfl, (hsub₁ _ _).mp h'⟩
          · rintro ⟨_, hEq, hadj⟩
            cases hEq
            exact iso₁.map_adj_iff.mpr ((hsub₁ _ _).mpr hadj)
      have hdeg4₁ : ∀ x : X, (G₁'.neighborSet (Sum.inr x)).ncard = 4 := fun x ↦ by
        let f : K0.G.neighborSet (Sum.inr x) → G₁'.neighborSet (Sum.inr x) := fun ⟨z, hz⟩ ↦
          ⟨eOpt (some z), by
            have := iso₁.map_adj_iff.mpr ((hsub₁ (Sum.inr x) z).mpr hz)
            simpa [iso₁, eOpt] using this⟩
        have hf_bij : Function.Bijective f := by
          constructor
          · rintro ⟨z₁, _⟩ ⟨z₂, _⟩ h
            exact Subtype.ext (Option.some.inj (eOpt.injective (congrArg Subtype.val h)))
          · rintro ⟨z, hz⟩
            cases z with
            | inr y => exact (hno_xx₁ x y hz).elim
            | inl w =>
              obtain ⟨v, rfl, hv⟩ := (hadj_x₁ x w).mp hz
              exact ⟨⟨Sum.inl v, hv⟩, rfl⟩
        rw [← Nat.card_coe_set_eq, ← Nat.card_congr (Equiv.ofBijective f hf_bij),
          Nat.card_coe_set_eq, K0.deg4 x]
      let K₁ : OnePlanarMap (Option W) X :=
        { G := G₁', M := M₁', conn := h2₁', no_xx := hno_xx₁, deg4 := hdeg4₁ }
      have hfaceLen_iso : ∀ d : G₁.Dart,
          faceLen M₁' (PlanarMap.dartEquivOfIso iso₁ d) = faceLen M₁ d :=
        fun d ↦ ofIso_faceLen iso₁ M₁ d
      have hfaceLen_out : ∀ (e : K0.G.Dart) (he : G₁.Adj (some e.fst) (some e.snd)),
          ¬ K0.M.SameFace e d₀ →
          faceLen M₁ ⟨(some e.fst, some e.snd), he⟩ = faceLen K0.M e := fun e he hnot ↦ by
        have hpow := hface_out e he hnot
        have hper_iff : ∀ k : ℕ,
            Function.IsPeriodicPt M₁.facePerm k ⟨(some e.fst, some e.snd), he⟩ ↔
            Function.IsPeriodicPt K0.M.facePerm k e := fun k ↦ by
          change (M₁.facePerm ^ k) ⟨(some e.fst, some e.snd), he⟩ =
              ⟨(some e.fst, some e.snd), he⟩ ↔ (K0.M.facePerm ^ k) e = e
          constructor
          · intro h
            have hp := hpow k; rw [h] at hp
            exact Dart.ext _ _ (Prod.ext (Option.some.inj (congrArg Prod.fst hp).symm)
              (Option.some.inj (congrArg Prod.snd hp).symm))
          · intro h; apply Dart.ext; rw [hpow k, h]
        apply le_antisymm
        · exact ((hper_iff _).mpr (facePerm_pow_faceLen K0.M e)).minimalPeriod_le
            (faceLen_pos K0.M e)
        · exact ((hper_iff _).mp (facePerm_pow_faceLen M₁ _)).minimalPeriod_le (faceLen_pos M₁ _)
      have hk₁ : ∀ (x : X) (d : K₁.G.Dart), d.fst = Sum.inr x → faceLen K₁.M d = 3 := by
        intro x d hd
        let d₁ : G₁.Dart := (PlanarMap.dartEquivOfIso iso₁).symm d
        have hd_eq : d = PlanarMap.dartEquivOfIso iso₁ d₁ :=
          ((PlanarMap.dartEquivOfIso iso₁).apply_symm_apply d).symm
        rw [hd_eq, hfaceLen_iso]
        rcases hdarts₁ d₁ with ⟨e, he_prod, hnot⟩ | h3'
        · have he_fst : e.fst = Sum.inr x := by
            have h1 : d₁.fst = some (Sum.inr x) := by
              change eOpt.symm d.fst = _; rw [hd]; rfl
            have h2 := congrArg Prod.fst he_prod; rw [h1] at h2
            exact (Option.some.inj h2).symm
          have hd₁_eq : d₁ = ⟨(some e.fst, some e.snd), (hsub₁ _ _).mpr e.adj⟩ :=
            Dart.ext _ _ he_prod
          rw [hd₁_eq, hfaceLen_out e _ hnot, hk0 x e he_fst]
        · exact h3'
      have hlong_lt : longCount K₁ < longCount K0 := by
        have : Finite K0.G.Dart := K0.M.finite_dart
        have : Finite K₁.G.Dart := K₁.M.finite_dart
        let S₁ : Set K₁.G.Dart := {d | 4 ≤ faceLen K₁.M d}
        let S₀ : Set K0.G.Dart := {e | 4 ≤ faceLen K0.M e}
        have hlift_ex : ∀ d ∈ S₁, ∃ e ∈ S₀, e ≠ d₀ ∧
            ((PlanarMap.dartEquivOfIso iso₁).symm d).toProd = (some e.fst, some e.snd) := by
          intro d hdS
          let d₁ := (PlanarMap.dartEquivOfIso iso₁).symm d
          have hd_eq : d = PlanarMap.dartEquivOfIso iso₁ d₁ :=
            ((PlanarMap.dartEquivOfIso iso₁).apply_symm_apply d).symm
          have hlen4 : 4 ≤ faceLen M₁ d₁ := by
            have : 4 ≤ faceLen M₁' d := hdS; rwa [hd_eq, hfaceLen_iso] at this
          rcases hdarts₁ d₁ with ⟨e, he_prod, hnot⟩ | h3'
          · have hd₁_eq : d₁ = ⟨(some e.fst, some e.snd), (hsub₁ _ _).mpr e.adj⟩ :=
              Dart.ext _ _ he_prod
            rw [hd₁_eq, hfaceLen_out e _ hnot] at hlen4
            exact ⟨e, hlen4, fun h ↦ hnot (h ▸ K0.M.sameFace_refl d₀), he_prod⟩
          · omega
        let g : S₁ → S₀ := fun ⟨d, hd⟩ ↦ ⟨(hlift_ex d hd).choose, (hlift_ex d hd).choose_spec.1⟩
        have hg_inj : Function.Injective g := by
          rintro ⟨d₁, h₁⟩ ⟨d₂, h₂⟩ hEq
          have heq_e : (hlift_ex d₁ h₁).choose = (hlift_ex d₂ h₂).choose := congrArg Subtype.val hEq
          have hp1 := (hlift_ex d₁ h₁).choose_spec.2.2
          have hp2 := (hlift_ex d₂ h₂).choose_spec.2.2
          rw [heq_e] at hp1
          have hd12 : (PlanarMap.dartEquivOfIso iso₁).symm d₁ =
              (PlanarMap.dartEquivOfIso iso₁).symm d₂ := Dart.ext _ _ (hp1.trans hp2.symm)
          exact Subtype.ext ((PlanarMap.dartEquivOfIso iso₁).symm.injective hd12)
        have hsub : (Subtype.val ∘ g) '' Set.univ ⊆ S₀ \ {d₀} := by
          rintro _ ⟨⟨d, hd⟩, -, rfl⟩
          exact ⟨(hlift_ex d hd).choose_spec.1, (hlift_ex d hd).choose_spec.2.1⟩
        have hcard_le : S₁.ncard ≤ (S₀ \ {d₀}).ncard := by
          calc S₁.ncard = Nat.card S₁ := (Nat.card_coe_set_eq S₁).symm
            _ = (Set.univ : Set S₁).ncard := by rw [Set.ncard_univ]
            _ = ((Subtype.val ∘ g) '' Set.univ).ncard :=
              (Set.ncard_image_of_injective _ (Subtype.val_injective.comp hg_inj)).symm
            _ ≤ (S₀ \ {d₀}).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
        have hd₀_in : d₀ ∈ S₀ := hge4
        have hss : S₀ \ {d₀} ⊂ S₀ :=
          Set.ssubset_iff_subset_ne.mpr ⟨Set.sdiff_subset, fun hEq ↦ (hEq.symm ▸ hd₀_in).2 rfl⟩
        exact lt_of_le_of_lt hcard_le (Set.ncard_lt_ncard hss (Set.toFinite _))
      obtain ⟨V', hfinV', ι₁, K', hι₁_inj, h3', hsub', hadj_x', hrot', hall3'⟩ :=
        ih K₁ h3₁' hk₁ (by omega)
      refine ⟨V', hfinV', ι₁ ∘ some, K', hι₁_inj.comp (Option.some_injective W), h3', ?_, ?_, ?_,
        hall3'⟩
      · intro u v
        rw [Function.comp_apply, Function.comp_apply, hsub']
        exact (iso₁.map_adj_iff (v := some (Sum.inl u)) (w := some (Sum.inl v))).trans
          (hsub₁ (Sum.inl u) (Sum.inl v))
      · intro x w
        rw [hadj_x']; constructor
        · rintro ⟨w₁, rfl, hw₁⟩
          obtain ⟨v, rfl, hv⟩ := (hadj_x₁ x w₁).mp hw₁
          exact ⟨v, rfl, hv⟩
        · rintro ⟨v, rfl, hv⟩
          exact ⟨some v, rfl, (hadj_x₁ x (some v)).mpr ⟨v, rfl, hv⟩⟩
      · intro x d hd
        have hd_G1 : G₁.Adj (some d.fst) (some d.snd) := (hsub₁ d.fst d.snd).mpr d.adj
        let d₁ : K₁.G.Dart := PlanarMap.dartEquivOfIso iso₁ ⟨(some d.fst, some d.snd), hd_G1⟩
        have hd₁_fst : d₁.fst = Sum.inr x := by change eOpt (some d.fst) = _; rw [hd]; rfl
        obtain ⟨d', hd'_fst, hd'_snd, hd'_rot⟩ := hrot' x d₁ hd₁_fst
        refine ⟨d', hd'_fst, ?_, ?_⟩
        · intro v hv
          apply hd'_snd (some v)
          change eOpt (some d.snd) = _; rw [hv]; rfl
        · intro v hv
          apply hd'_rot (some v)
          have hrot_d₁ : (K₁.M.rot d₁).snd =
              eOpt (M₁.rot ⟨(some d.fst, some d.snd), hd_G1⟩).snd := by
            dsimp only [K₁, M₁', d₁]
            rw [ofIso_rot_dartEquiv]; rfl
          have hrot_eq := hrot_out d hd_G1 (fun e hsf hEq ↦ hd₀_noX e hsf x (hEq.trans hd))
          rw [hrot_d₁, congrArg Prod.snd hrot_eq, hv]; rfl

end Stellation


end Papers.arxiv_2410_12083
