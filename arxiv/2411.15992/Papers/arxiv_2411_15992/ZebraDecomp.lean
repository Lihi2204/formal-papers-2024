module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. Yu. Lerner, "The Heawood approach to
   Tait colorings and defining vertex sets", arXiv:2411.15992, https://arxiv.org/abs/2411.15992v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_15992.ZebraDefs

/-!
# Acyclic Component Zebra Construction and Planar Cubic Subgraph Helpers

This module develops the planar cubic graph and degree-bounded subgraph infrastructure used in
E. Yu. Lerner's characterization of supports of the main SLE (`arXiv:2411.15992v1`, Section 2.2),
including cycle and path decompositions of subgraphs of maximum degree at most `2`, disjoint cycle
domain dichotomies, and the construction of a `ZebraStruct` from an acyclic dual-connected active
face component, formalized under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2411_15992.cFull`
- `Papers.arxiv_2411_15992.DualAdj`
- `Papers.arxiv_2411_15992.DualAdjActive`
- `Papers.arxiv_2411_15992.signChangeEdges`
- `Papers.arxiv_2411_15992.exists_zebraStruct_of_acyclic_dualConnected`

## Source correspondence

- Section 2.2 (`main.tex`, lines 209–231): boundary cycles of a
  dual-connected colored face domain, sign-change paths, parity of `W ∩ V(C_i)`, and four-category
  support verification.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_15992

open Finset Function SimpleGraph

/-! ### 1. Planar Cubic Helpers, Dual Reachability, and Disjoint Cycle Domains -/

section PlanarHelpers
variable {V : Type*}

/-- Extension of an internal-face coefficient vector `c` to all faces of `R`, assigning `0` to the
outer face `f_out`. -/
noncomputable def cFull {G : SimpleGraph V} {R : G.RotationScheme} (f_out : Face R)
    (c : InternalFace R f_out → ZMod 3) (f : Face R) : ZMod 3 := by
  classical exact if hf : f ≠ f_out then c ⟨f, hf⟩ else 0

@[simp] lemma cFull_fout {G : SimpleGraph V} {R : G.RotationScheme} (f_out : Face R)
    (c : InternalFace R f_out → ZMod 3) : cFull f_out c f_out = 0 := by classical simp [cFull]

@[simp] lemma cFull_coe {G : SimpleGraph V} {R : G.RotationScheme} (f_out : Face R)
    (c : InternalFace R f_out → ZMod 3) (f : InternalFace R f_out) :
    cFull f_out c f.val = c f := by
  classical unfold cFull; rw [dite_eq_left_of_eq_true (eq_true f.prop)]; rfl

lemma cFull_ne_zero_iff {G : SimpleGraph V} {R : G.RotationScheme} (f_out : Face R)
    (c : InternalFace R f_out → ZMod 3) (f : Face R) :
    cFull f_out c f ≠ 0 ↔ ∃ hf : f ≠ f_out, c ⟨f, hf⟩ ≠ 0 := by
  classical
  by_cases hf : f ≠ f_out
  · exact ⟨fun h ↦ ⟨hf, by simpa [cFull, hf] using h⟩, fun ⟨_, h⟩ ↦ by simpa [cFull, hf] using h⟩
  · push Not at hf; subst hf; simp

lemma faceOf_rot_eq_symm {G : SimpleGraph V} (R : G.RotationScheme) (d : G.Dart) :
    faceOf R (R.rot d) = faceOf R d.symm := by simpa using faceOf_rot_symm R d.symm

lemma mainSLEComb_three_faces [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (h2 : G.IsVertexConnected 2) (hcub : G.IsRegularOfDegree 3) {R : G.RotationScheme}
    (hR : G.IsPlanarMap R) (f_out : Face R) (c : InternalFace R f_out → ZMod 3)
    {d : G.Dart} {v : V} (hv : d.fst = v) :
    mainSLEComb R f_out c v = cFull f_out c (faceOf R d) +
      cFull f_out c (faceOf R (R.rot d)) + cFull f_out c (faceOf R (R.rot (R.rot d))) := by
  classical
  let _ : Fintype (Face R) := Fintype.ofFinite (Face R)
  let _ : Fintype (InternalFace R f_out) := Fintype.ofFinite (InternalFace R f_out)
  rw [mainSLEComb_eq_sum R f_out c v]
  obtain ⟨h12, h13, h23⟩ := three_faces_at_dart_distinct h2 hcub hR d
  let T : Finset (Face R) := {faceOf R d, faceOf R (R.rot d), faceOf R (R.rot (R.rot d))}
  have hT_eq : (Finset.univ.filter fun f : Face R ↦ v ∈ faceVertSet R f) = T := by
    ext f; simp only [mem_filter, mem_univ, true_and, T, mem_insert, mem_singleton]
    exact mem_faceVertSet_iff_three_faces hcub R hv f
  rw [show cFull f_out c (faceOf R d) + cFull f_out c (faceOf R (R.rot d)) +
        cFull f_out c (faceOf R (R.rot (R.rot d))) = T.sum (cFull f_out c) by
      dsimp only [T]; rw [sum_insert (by simp [h12, h13]), sum_insert (by simp [h23]),
        sum_singleton, add_assoc], ← hT_eq,
    show (Finset.univ.filter fun f : Face R ↦ v ∈ faceVertSet R f).sum (cFull f_out c) =
      (Finset.univ.filter fun f : Face R ↦ v ∈ faceVertSet R f ∧ f ≠ f_out).sum (cFull f_out c) from
      (Finset.sum_subset (fun f hf ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hf).2.1⟩)
        fun f hf hnot ↦ by
          rw [show f = f_out by by_contra h; exact hnot (mem_filter.mpr ⟨mem_univ _,
            (mem_filter.mp hf).2, h⟩), cFull_fout]).symm]
  exact Finset.sum_bij (fun (g : InternalFace R f_out) _ ↦ g.val)
    (fun g hg ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hg).2, g.prop⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun f hf ↦ ⟨⟨f, (mem_filter.mp hf).2.2⟩, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hf).2.1⟩,
      rfl⟩) (fun g _ ↦ (cFull_coe f_out c g).symm)

private lemma predMod_add_one' {n i : ℕ} (hn : 0 < n) (hi : i < n) :
    ((i + n - 1) % n + 1) % n = i := by
  by_cases h0 : i = 0
  · subst h0; rw [zero_add, Nat.mod_eq_of_lt (by omega : n - 1 < n), Nat.sub_add_cancel hn,
      Nat.mod_self]
  · rw [show i + n - 1 = (i - 1) + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega : i - 1 < n), Nat.sub_add_cancel (by omega : 1 ≤ i),
      Nat.mod_eq_of_lt hi]

lemma exists_fwd_bwd_dart_of_simpleCycle {G : SimpleGraph V} {C : List V}
    (hC : IsSimpleCycle G C) {v : V} (hv : v ∈ C) :
    ∃ d_fwd d_bwd : G.Dart, d_fwd.fst = v ∧ d_bwd.fst = v ∧
      d_fwd.toProd ∈ SimpleGraph.cycleOrderedPairs C ∧
      d_bwd.symm.toProd ∈ SimpleGraph.cycleOrderedPairs C ∧ d_fwd ≠ d_bwd := by
  obtain ⟨hcl, hnd, hlen⟩ := hC; obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
  have hpos : 0 < C.length := by omega
  let j := (i + 1) % C.length; let k := (i + C.length - 1) % C.length
  have hk1 : (k + 1) % C.length = i := predMod_add_one' hpos hi
  have hfwd : (C[i], C[j]'(Nat.mod_lt _ hpos)) ∈ SimpleGraph.cycleOrderedPairs C := ⟨i, hi, rfl⟩
  have hbwd : (C[k]'(Nat.mod_lt _ hpos), C[i]) ∈ SimpleGraph.cycleOrderedPairs C :=
    ⟨k, Nat.mod_lt _ hpos, Prod.ext rfl (by simp only [hk1])⟩
  refine ⟨⟨(C[i], C[j]'(Nat.mod_lt _ hpos)),
    SimpleGraph.cycleEdgeSet_subset_edgeSet hcl hnd hlen ⟨_, hfwd, rfl⟩⟩,
    ⟨(C[i], C[k]'(Nat.mod_lt _ hpos)),
      (SimpleGraph.cycleEdgeSet_subset_edgeSet hcl hnd hlen ⟨_, hbwd, rfl⟩).symm⟩,
    rfl, rfl, hfwd, hbwd, fun heq ↦ ?_⟩
  have hjk : C[j]'(Nat.mod_lt _ hpos) = C[k]'(Nat.mod_lt _ hpos) :=
    congrArg (fun d : G.Dart ↦ d.snd) heq
  exact SimpleGraph.not_mem_cycleOrderedPairs_swap hnd hlen hfwd (hjk ▸ hbwd)

private lemma dart_const_of_fst_of_symm' {G : SimpleGraph V} (hconn : G.Connected) {α : Type*}
    (f : G.Dart → α) (hfst : ∀ d₁ d₂ : G.Dart, d₁.fst = d₂.fst → f d₁ = f d₂)
    (hsymm : ∀ d : G.Dart, f d.symm = f d) (d₁ d₂ : G.Dart) : f d₁ = f d₂ := by
  have hwalk : ∀ {u w : V} (p : G.Walk u w) (e₁ e₂ : G.Dart),
      e₁.fst = u → e₂.fst = w → f e₁ = f e₂ := by
    intro u w p; induction p with
    | nil => intro e₁ e₂ h1 h2; exact hfst e₁ e₂ (h1.trans h2.symm)
    | @cons a b _ hab _ ih =>
      intro e₁ e₂ h1 h2; let e : G.Dart := ⟨(a, b), hab⟩
      exact (hfst e₁ e h1).trans ((hsymm e).symm.trans (ih e.symm e₂ rfl h2))
  obtain ⟨p⟩ := hconn.preconnected d₁.fst d₂.fst; exact hwalk p d₁ d₂ rfl rfl

private lemma face_const_of_symm [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hcub : G.IsRegularOfDegree 3) (R : G.RotationScheme) {α : Type*}
    (g : Face R → α) (hsymm : ∀ d : G.Dart, g (faceOf R d.symm) = g (faceOf R d))
    (f₁ f₂ : Face R) : g f₁ = g f₂ := by
  obtain ⟨d₁, rfl⟩ := faceOf_surjective R f₁; obtain ⟨d₂, rfl⟩ := faceOf_surjective R f₂
  refine dart_const_of_fst_of_symm' hconn (fun d ↦ g (faceOf R d)) (fun e₁ e₂ hf ↦ ?_) hsymm d₁ d₂
  have hrot : ∀ e : G.Dart, g (faceOf R (R.rot e)) = g (faceOf R e) :=
    fun e ↦ by rw [faceOf_rot_eq_symm]; exact hsymm e
  have he₂ : e₂ ∈ ({e₁, R.rot e₁, R.rot (R.rot e₁)} : Set G.Dart) := by
    rw [← outgoingDarts_eq_of_cubic hcub R (d := e₁) rfl]; exact hf.symm
  rcases he₂ with rfl | rfl | rfl
  · rfl
  · exact (hrot e₁).symm
  · exact ((hrot (R.rot e₁)).trans (hrot e₁)).symm

/-- Two faces of a rotation scheme `R` are dual-adjacent if they share a primal edge. -/
def DualAdj {G : SimpleGraph V} (R : G.RotationScheme) (f₁ f₂ : Face R) : Prop :=
  ∃ d : G.Dart, faceOf R d = f₁ ∧ faceOf R d.symm = f₂

lemma dualAdj_iff {G : SimpleGraph V} (R : G.RotationScheme) (f₁ f₂ : Face R) :
    DualAdj R f₁ f₂ ↔ ∃ d : G.Dart, faceOf R d = f₁ ∧ faceOf R d.symm = f₂ := Iff.rfl

private lemma dual_connected_to_face [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hcub : G.IsRegularOfDegree 3) (R : G.RotationScheme)
    (f₁ f₂ : Face R) : Relation.ReflTransGen (DualAdj R) f₁ f₂ := by
  refine Eq.mp (face_const_of_symm hconn hcub R
    (fun f ↦ Relation.ReflTransGen (DualAdj R) f f₂) (fun d ↦ propext
      ⟨fun h ↦ Relation.ReflTransGen.head ⟨d, rfl, rfl⟩ h,
       fun h ↦ Relation.ReflTransGen.head ⟨d.symm, rfl, by simp⟩ h⟩) f₁ f₂).symm
    Relation.ReflTransGen.refl

lemma mem_cycleInternalFaces_iff {G : SimpleGraph V} (R : G.RotationScheme) (f_out : Face R)
    (C : List V) (f : Face R) :
    f ∈ cycleInternalFaces R f_out C ↔ cycleFaceSide R C f ≠ cycleFaceSide R C f_out :=
  Iff.rfl

lemma disjoint_cycles_dichotomy [Finite V] {G : SimpleGraph V} {R : G.RotationScheme}
    (hR : G.IsPlanarMap R) (f_out : Face R) {C₁ C₂ : List V} (hC₁ : IsSimpleCycle G C₁)
    (hC₂ : IsSimpleCycle G C₂) (hdisj : Disjoint {v : V | v ∈ C₁} {v : V | v ∈ C₂}) :
    {v : V | v ∈ C₁} ⊆ cycleInternalVerts R f_out C₂ ∨
      Disjoint {v : V | v ∈ C₁} ({v : V | v ∈ C₂} ∪ cycleInternalVerts R f_out C₂) := by
  have hχ₂ := isCycleSide_cycleDartSide hR hC₂
  obtain ⟨d₀, _, hd₀_fst, _, _, _, _⟩ :=
    exists_fwd_bwd_dart_of_simpleCycle hC₁ (List.getElem_mem (n := 0) (by have := hC₁.2.2; omega))
  have hconst : ∀ (i : ℕ) (hi : i < C₁.length) (d : G.Dart),
      d.fst = C₁[i]'hi → cycleDartSide R C₂ d = cycleDartSide R C₂ d₀ := by
    intro i; induction i with
    | zero =>
      intro hi d hd; exact hχ₂.eq_of_fst_eq_of_not_mem (hd.trans hd₀_fst.symm)
        (hd ▸ Set.disjoint_left.mp hdisj (List.getElem_mem hi))
    | succ i ih =>
      intro hi d hd; have hi' : i < C₁.length := by omega
      have hp : (C₁[i]'hi', C₁[i + 1]'hi) ∈ SimpleGraph.cycleOrderedPairs C₁ :=
        ⟨i, hi', Prod.ext rfl (by simp only [Nat.mod_eq_of_lt hi])⟩
      let e : G.Dart := ⟨(C₁[i]'hi', C₁[i + 1]'hi),
        SimpleGraph.cycleEdgeSet_subset_edgeSet hC₁.1 hC₁.2.1 hC₁.2.2 ⟨_, hp, rfl⟩⟩
      exact (hχ₂.eq_of_fst_eq_of_not_mem hd
        (hd ▸ Set.disjoint_left.mp hdisj (List.getElem_mem hi))).trans
        ((hχ₂.2.1 e fun hm ↦ Set.disjoint_left.mp hdisj (List.getElem_mem hi')
          (SimpleGraph.mem_of_mem_cycleEdgeSet hm).1).trans (ih hi' e rfl))
  by_cases hside : cycleDartSide R C₂ d₀ ≠ cycleFaceSide R C₂ f_out
  · left; intro v hv; obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
    obtain ⟨d, _, hd_fst, _, _, _, _⟩ := exists_fwd_bwd_dart_of_simpleCycle hC₁ hv
    exact (mem_cycleInternalVerts_iff_faceOf_mem hR f_out hC₂ (Set.disjoint_left.mp hdisj hv)
      hd_fst).mpr (by
        rw [mem_cycleInternalFaces_iff, cycleFaceSide_faceOf, hconst i hi d hd_fst]; exact hside)
  · push Not at hside; right; rw [Set.disjoint_left]; rintro v hv₁ (hv₂ | hv_in₂)
    · exact Set.disjoint_left.mp hdisj hv₁ hv₂
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv₁
      obtain ⟨d, _, hd_fst, _, _, _, _⟩ := exists_fwd_bwd_dart_of_simpleCycle hC₁ hv₁
      exact ((mem_cycleInternalVerts_iff_faceOf_mem hR f_out hC₂ hv_in₂.2 hd_fst).mp hv_in₂)
        (by rw [cycleFaceSide_faceOf, hconst i hi d hd_fst]; exact hside)

lemma disjoint_domains_of_mutually_external [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hcub : G.IsRegularOfDegree 3)
    {R : G.RotationScheme} (hR : G.IsPlanarMap R) (f_out : Face R) {C₁ C₂ : List V}
    (hC₁ : IsSimpleCycle G C₁) (hC₂ : IsSimpleCycle G C₂)
    (hext₁ : Disjoint {v : V | v ∈ C₁} ({v : V | v ∈ C₂} ∪ cycleInternalVerts R f_out C₂))
    (hext₂ : Disjoint {v : V | v ∈ C₂} ({v : V | v ∈ C₁} ∪ cycleInternalVerts R f_out C₁)) :
    Disjoint (cycleInternalFaces R f_out C₁) (cycleInternalFaces R f_out C₂) ∧
      Disjoint ({v : V | v ∈ C₁} ∪ cycleInternalVerts R f_out C₁)
        ({v : V | v ∈ C₂} ∪ cycleInternalVerts R f_out C₂) := by
  have hχ₁ := isCycleSide_cycleDartSide hR hC₁; have hχ₂ := isCycleSide_cycleDartSide hR hC₂
  have hF : Disjoint (cycleInternalFaces R f_out C₁) (cycleInternalFaces R f_out C₂) := by
    rw [Set.disjoint_left]; intro f hf₁ hf₂
    have hstay : ∀ {g : Face R}, Relation.ReflTransGen (DualAdj R) f g →
        g ∈ cycleInternalFaces R f_out C₁ ∧ g ∈ cycleInternalFaces R f_out C₂ := by
      intro g hp; induction hp with
      | refl => exact ⟨hf₁, hf₂⟩
      | @tail a b _ hab ih =>
        obtain ⟨ha₁, ha₂⟩ := ih; obtain ⟨d, rfl, rfl⟩ := hab
        constructor
        · by_contra h1
          have hd_cyc : d.edge ∈ SimpleGraph.cycleEdgeSet C₁ := by
            by_contra hn; rw [mem_cycleInternalFaces_iff, cycleFaceSide_faceOf,
              hχ₁.2.1 d hn] at h1; exact h1 ha₁
          exact Set.disjoint_left.mp hext₁ (SimpleGraph.mem_of_mem_cycleEdgeSet hd_cyc).1
            ((cycle_union_cycleInternalVerts_eq_biUnion hR f_out hC₂).symm ▸
              Set.mem_biUnion ha₂ ⟨d, rfl, rfl⟩)
        · by_contra h2
          have hd_cyc : d.edge ∈ SimpleGraph.cycleEdgeSet C₂ := by
            by_contra hn; rw [mem_cycleInternalFaces_iff, cycleFaceSide_faceOf,
              hχ₂.2.1 d hn] at h2; exact h2 ha₂
          exact Set.disjoint_left.mp hext₂ (SimpleGraph.mem_of_mem_cycleEdgeSet hd_cyc).1
            ((cycle_union_cycleInternalVerts_eq_biUnion hR f_out hC₁).symm ▸
              Set.mem_biUnion ha₁ ⟨d, rfl, rfl⟩)
    exact notMem_cycleInternalFaces_self R f_out C₁
      (hstay (dual_connected_to_face hconn hcub R f f_out)).1
  refine ⟨hF, Set.disjoint_left.mpr ?_⟩
  rintro v (hv₁ | hv_in₁) hdom₂
  · exact Set.disjoint_left.mp hext₁ hv₁ hdom₂
  · rcases hdom₂ with hv₂ | hv_in₂
    · exact Set.disjoint_left.mp hext₂ hv₂ (Or.inr hv_in₁)
    · obtain ⟨w, hvw⟩ := (G.degree_pos_iff_exists_adj v).mp (by rw [hcub.degree_eq v]; decide)
      exact Set.disjoint_left.mp hF
        ((mem_cycleInternalVerts_iff_faceOf_mem hR f_out hC₁ hv_in₁.2
          (d := ⟨(v, w), hvw⟩) rfl).mp hv_in₁)
        ((mem_cycleInternalVerts_iff_faceOf_mem hR f_out hC₂ hv_in₂.2
          (d := ⟨(v, w), hvw⟩) rfl).mp hv_in₂)

end PlanarHelpers

/-! ### 2. Subgraphs of Maximum Degree at Most Two -/

section MaxDegTwo
variable {V : Type*}

private def edgeSubgraph (G : SimpleGraph V) (E : Set (Sym2 V)) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ s(x, y) ∈ E
  symm := { symm := fun _ _ h ↦ ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩ }
  loopless := ⟨fun x h ↦ G.loopless.irrefl x h.1⟩

private noncomputable def edgeSetDeg [Fintype V] (G : SimpleGraph V) (E : Set (Sym2 V))
    (v : V) : ℕ := by
  classical exact (Finset.univ.filter fun w : V ↦ G.Adj v w ∧ s(v, w) ∈ E).card

private lemma edgeSubgraph_degree_eq [Fintype V] (G : SimpleGraph V) (E : Set (Sym2 V)) (v : V)
    [DecidableRel (edgeSubgraph G E).Adj] : (edgeSubgraph G E).degree v = edgeSetDeg G E v := by
  classical
  rw [← (edgeSubgraph G E).card_neighborFinset_eq_degree]; unfold edgeSetDeg
  apply congrArg Finset.card; ext w
  rw [(edgeSubgraph G E).mem_neighborFinset, mem_filter]; simp [edgeSubgraph]

private lemma edgeSetDeg_pos_iff [Fintype V] (G : SimpleGraph V) (E : Set (Sym2 V)) (v : V) :
    0 < edgeSetDeg G E v ↔ ∃ w, G.Adj v w ∧ s(v, w) ∈ E := by
  classical
  unfold edgeSetDeg; rw [card_pos, Finset.Nonempty]
  exact ⟨fun ⟨w, hw⟩ ↦ ⟨w, (mem_filter.mp hw).2⟩,
    fun ⟨w, hw⟩ ↦ ⟨w, mem_filter.mpr ⟨mem_univ _, hw⟩⟩⟩

private lemma edgeSubgraph_le (G : SimpleGraph V) (E : Set (Sym2 V)) : edgeSubgraph G E ≤ G :=
  fun _ _ h ↦ h.1

private lemma edgeSubgraph_edgeSet (G : SimpleGraph V) {E : Set (Sym2 V)} (hE : E ⊆ G.edgeSet) :
    (edgeSubgraph G E).edgeSet = E := by
  ext e; induction e using Sym2.ind with | _ x y => exact ⟨fun h ↦ h.2, fun h ↦ ⟨hE h, h⟩⟩

private lemma isSimpleCycle_edgeSubgraph_iff {G : SimpleGraph V} {E : Set (Sym2 V)}
    (hE : E ⊆ G.edgeSet) {C : List V} :
    IsSimpleCycle (edgeSubgraph G E) C ↔ IsSimpleCycle G C ∧ SimpleGraph.cycleEdgeSet C ⊆ E := by
  refine ⟨fun ⟨hcl, hnd, hlen⟩ ↦ ⟨⟨⟨hcl.1, hcl.2.1.imp (fun _ _ h ↦ h.imp id (·.1)),
      hcl.2.2.imp id (·.1)⟩, hnd, hlen⟩,
      (SimpleGraph.cycleEdgeSet_subset_edgeSet hcl hnd hlen).trans
        (by rw [edgeSubgraph_edgeSet G hE])⟩, fun ⟨⟨hcl, hnd, hlen⟩, hsub⟩ ↦ ?_⟩
  refine ⟨⟨hcl.1, List.isChain_iff_getElem.mpr fun i hi ↦ Or.inr ?_, Or.inr ?_⟩, hnd, hlen⟩
  · have hp : (C[i]'(by omega), C[i + 1]'hi) ∈ SimpleGraph.cycleOrderedPairs C :=
      ⟨i, by omega, Prod.ext rfl (by simp only [Nat.mod_eq_of_lt hi])⟩
    have he : s(C[i]'(by omega), C[i + 1]'hi) ∈ E := hsub ⟨_, hp, rfl⟩
    exact ⟨hE he, he⟩
  · have hpos : 0 < C.length := by omega
    rw [List.getLast_eq_getElem hcl.1, (List.getElem_zero hpos).symm]
    have hp : (C[C.length - 1]'(by omega), C[0]'hpos) ∈ SimpleGraph.cycleOrderedPairs C :=
      ⟨C.length - 1, by omega, Prod.ext rfl (by simp only [Nat.sub_add_cancel hpos, Nat.mod_self])⟩
    have he : s(C[C.length - 1]'(by omega), C[0]'hpos) ∈ E := hsub ⟨_, hp, rfl⟩
    exact ⟨(hE he).symm, by rwa [Sym2.eq_swap]⟩

private lemma walk_isChain_adj {H : SimpleGraph V} {x y : V} (r : H.Walk x y) :
    r.support.IsChain H.Adj := by
  induction r with
  | nil => exact List.isChain_singleton _
  | @cons _ w _ hxw s ih =>
    rw [Walk.support_cons]; cases hss : s.support with
    | nil => exact (Walk.support_ne_nil s hss).elim
    | cons w' ws =>
      have hw' : w' = w := by have hh := Walk.head_support s; simpa [hss] using hh
      subst hw'; rw [hss] at ih; exact List.isChain_cons_cons.mpr ⟨hxw, ih⟩

private lemma walk_mem_support_of_mem_edges {G : SimpleGraph V} :
    ∀ {u w : V} (r : G.Walk u w) {x y : V}, s(x, y) ∈ r.edges → x ∈ r.support
  | _, _, .nil, _, _, h => by simp at h
  | _, _, .cons _ s, _, _, h => by
    rw [Walk.edges_cons, List.mem_cons] at h; rcases h with heq | hs
    · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp
      · exact List.mem_cons_of_mem _ (Walk.start_mem_support s)
    · exact List.mem_cons_of_mem _ (walk_mem_support_of_mem_edges s hs)

private lemma walk_length_pos_of_ne' {G : SimpleGraph V} :
    ∀ {u w : V} (r : G.Walk u w), u ≠ w → 0 < r.length
  | _, _, .nil, hne => (hne rfl).elim
  | _, _, .cons _ _, _ => by simp

private lemma walk_mem_support_exists_edge {G : SimpleGraph V} :
    ∀ {u w : V} (r : G.Walk u w), 0 < r.length → ∀ {q : V}, q ∈ r.support → ∃ z, s(q, z) ∈ r.edges
  | _, _, .nil, hlen, _, _ => by simp at hlen
  | u', _, .cons (v := x') _ .nil, _, q, hq => by
    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> [exact ⟨x', by simp⟩; exact ⟨u', by simp [Sym2.eq_swap]⟩]
  | _, _, .cons (v := x') _ (.cons hxy' s'), _, q, hq => by
    rw [Walk.support_cons, List.mem_cons] at hq; rcases hq with rfl | hqr
    · exact ⟨x', by simp⟩
    · obtain ⟨z, hz⟩ := walk_mem_support_exists_edge (Walk.cons hxy' s') (by simp) hqr
      exact ⟨z, List.mem_cons_of_mem _ hz⟩

private lemma max_path_start_cycle_or_deg_one [Fintype V] {H : SimpleGraph V} [DecidableRel H.Adj]
    {k_max : ℕ} (hmax : ∀ {x y : V} (q : H.Walk x y), q.IsPath → q.length ≤ k_max)
    {a b : V} (p : H.Walk a b) (hp : p.IsPath) (hlen : p.length = k_max) (hk : 1 ≤ k_max) :
    H.degree a = 1 ∨ ∃ C : List V, IsSimpleCycle H C := by
  classical
  cases p with
  | nil => simp at hlen; omega
  | @cons _ a₁ _ ha₁ p_tail =>
    have hdeg_pos : 1 ≤ H.degree a := by
      rw [← H.card_neighborFinset_eq_degree]
      exact card_pos.mpr ⟨a₁, (H.mem_neighborFinset a a₁).mpr ha₁⟩
    by_cases hdeg1 : H.degree a = 1
    · exact Or.inl hdeg1
    · right
      obtain ⟨z, hz_er⟩ := (card_pos (s := (H.neighborFinset a).erase a₁)).mp (by
        rw [card_erase_of_mem ((H.mem_neighborFinset a a₁).mpr ha₁),
          H.card_neighborFinset_eq_degree]; omega)
      obtain ⟨hz_ne_a₁, hz_nb⟩ := mem_erase.mp hz_er
      have haz : H.Adj a z := (H.mem_neighborFinset a z).mp hz_nb
      have hz_mem : z ∈ (Walk.cons ha₁ p_tail).support := by
        by_contra hz_not
        have hle := hmax (Walk.cons haz.symm (Walk.cons ha₁ p_tail)) (by
          rw [Walk.isPath_def, Walk.support_cons]
          exact List.nodup_cons.mpr ⟨hz_not, hp.support_nodup⟩)
        simp [hlen] at hle
      let q : H.Walk a z := (Walk.cons ha₁ p_tail).takeUntil z hz_mem
      have hlen_q : 3 ≤ q.support.length := by
        have haux : ∀ (r : H.Walk a z) (s_rem : H.Walk z b),
            r.append s_rem = Walk.cons ha₁ p_tail → 3 ≤ r.support.length := by
          intro r s_rem hr; rcases r with _ | ⟨_, _ | ⟨_, _⟩⟩
          · exact (haz.ne rfl).elim
          · exfalso
            have hs_eq : s_rem.support = p_tail.support :=
              (List.cons.inj (congrArg Walk.support hr)).2
            have hhd := congrArg (fun L : List V ↦ L.head?) hs_eq
            rw [List.head?_eq_some_head (Walk.support_ne_nil s_rem),
              List.head?_eq_some_head (Walk.support_ne_nil p_tail),
              Walk.head_support, Walk.head_support, Option.some.injEq] at hhd
            exact hz_ne_a₁ hhd
          · simp
        exact haux q _ (Walk.take_spec (Walk.cons ha₁ p_tail) hz_mem)
      exact ⟨q.support, ⟨Walk.support_ne_nil q, (walk_isChain_adj q).imp (fun _ _ h ↦ Or.inr h),
        by rw [Walk.head_support, Walk.getLast_support]; exact Or.inr haz⟩,
        (hp.takeUntil hz_mem).support_nodup, hlen_q⟩

private lemma exists_max_path_of_adj [Finite V] {H : SimpleGraph V} {u₀ u₁ : V}
    (hadj₀ : H.Adj u₀ u₁) :
    ∃ (k_max : ℕ) (a b : V) (p : H.Walk a b), 1 ≤ k_max ∧ p.IsPath ∧ p.length = k_max ∧
      ∀ {x y : V} (q : H.Walk x y), q.IsPath → q.length ≤ k_max := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let S_len : Finset ℕ := (Finset.range (Fintype.card V)).filter fun k ↦
    ∃ (a b : V) (p : H.Walk a b), p.IsPath ∧ p.length = k
  have h1_mem : 1 ∈ S_len := mem_filter.mpr ⟨mem_range.mpr (by
    have := Fintype.one_lt_card_iff.mpr ⟨u₀, u₁, hadj₀.ne⟩; omega),
    u₀, u₁, Walk.cons hadj₀ Walk.nil, by rw [Walk.isPath_def]; simp [hadj₀.ne], rfl⟩
  let k_max := S_len.max' ⟨1, h1_mem⟩
  obtain ⟨_, a, b, p, hp, hlen_p⟩ := mem_filter.mp (Finset.max'_mem S_len ⟨1, h1_mem⟩)
  refine ⟨k_max, a, b, p, Finset.le_max' S_len 1 h1_mem, hp, hlen_p, fun q hq ↦
    Finset.le_max' S_len q.length (mem_filter.mpr ⟨mem_range.mpr (by
      have := hq.support_nodup.length_le_card; rw [Walk.length_support] at this; omega),
      _, _, q, hq, rfl⟩)⟩

private lemma exists_disjoint_cycles_of_deg_zero_or_two [Fintype V] {G : SimpleGraph V}
    {E : Set (Sym2 V)} (hE : E ⊆ G.edgeSet)
    (hdeg : ∀ v : V, edgeSetDeg G E v = 0 ∨ edgeSetDeg G E v = 2) :
    ∃ (t : ℕ) (B : Fin t → List V), (∀ s, IsSimpleCycle G (B s)) ∧
      Pairwise (fun s₁ s₂ ↦ Disjoint {v : V | v ∈ B s₁} {v : V | v ∈ B s₂}) ∧
      E = ⋃ s, SimpleGraph.cycleEdgeSet (B s) := by
  classical
  suffices ∀ (n : ℕ) (E' : Set (Sym2 V)), E' ⊆ G.edgeSet →
      (∀ v : V, edgeSetDeg G E' v = 0 ∨ edgeSetDeg G E' v = 2) →
      {e : G.edgeSet | e.1 ∈ E'}.ncard = n →
      ∃ (t : ℕ) (B : Fin t → List V), (∀ s, IsSimpleCycle G (B s)) ∧
        Pairwise (fun s₁ s₂ ↦ Disjoint {v : V | v ∈ B s₁} {v : V | v ∈ B s₂}) ∧
        E' = ⋃ s, SimpleGraph.cycleEdgeSet (B s) by exact this _ E hE hdeg rfl
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro E' hE' hdeg' hcard; by_cases hn : n = 0
    · subst hn; refine ⟨0, Fin.elim0, fun s ↦ s.elim0, fun s ↦ s.elim0, ?_⟩
      ext e; simp only [Set.iUnion_of_empty, Set.mem_empty_iff_false, iff_false]; intro he
      have := (Set.ncard_pos (Set.toFinite _)).mpr
        (⟨⟨e, hE' he⟩, he⟩ : {e : G.edgeSet | e.1 ∈ E'}.Nonempty); omega
    · obtain ⟨⟨e₀, he₀_G⟩, he₀_E⟩ :=
        (Set.ncard_pos (s := {e : G.edgeSet | e.1 ∈ E'}) (Set.toFinite _)).mp (by omega)
      induction e₀ using Sym2.ind with
      | _ u₀ u₁ =>
        let H := edgeSubgraph G E'
        have hH_deg : ∀ v : V, H.degree v = 0 ∨ H.degree v = 2 := fun v ↦ by
          rw [edgeSubgraph_degree_eq G E' v]; exact hdeg' v
        obtain ⟨k_max, a, b, p, hk1, hp, hlen_p, hmax⟩ :=
          exists_max_path_of_adj (H := H) ⟨he₀_G, he₀_E⟩
        obtain ⟨Q, hQ_H⟩ : ∃ C : List V, IsSimpleCycle H C :=
          (max_path_start_cycle_or_deg_one hmax p hp hlen_p hk1).resolve_left
            fun h1 ↦ by rcases hH_deg a with h | h <;> omega
        obtain ⟨hQ_G, hQ_sub⟩ := (isSimpleCycle_edgeSubgraph_iff hE').mp hQ_H
        let E_rem := E' \ SimpleGraph.cycleEdgeSet Q
        have hE_rem : E_rem ⊆ G.edgeSet := Set.sdiff_subset.trans hE'
        let H' := edgeSubgraph G E_rem
        have hnb_rem : ∀ v : V, (v ∈ Q → H'.neighborFinset v = ∅) ∧
            (v ∉ Q → H'.neighborFinset v = H.neighborFinset v) := fun v ↦ by
          refine ⟨fun hvQ ↦ eq_empty_iff_forall_notMem.mpr fun w hw ↦ ?_,
            fun hv_notQ ↦ by ext w; rw [H'.mem_neighborFinset, H.mem_neighborFinset]; exact
              ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2,
                fun hm ↦ hv_notQ (SimpleGraph.mem_of_mem_cycleEdgeSet hm).1⟩⟩⟩
          have hw_H := (H'.mem_neighborFinset v w).mp hw
          obtain ⟨df, db, hff, hfb, hfwd, hbwd, hne⟩ := exists_fwd_bwd_dart_of_simpleCycle hQ_H hvQ
          have hs_ne : df.snd ≠ db.snd :=
            fun h ↦ hne (Dart.ext _ _ (Prod.ext (hff.trans hfb.symm) h))
          have hsub : ({df.snd, db.snd} : Finset V) ⊆ H.neighborFinset v := fun z hz ↦ by
            rcases mem_insert.mp hz with rfl | hz2
            · exact (H.mem_neighborFinset v df.snd).mpr (hff ▸ df.adj)
            · rw [mem_singleton.mp hz2]; exact (H.mem_neighborFinset v db.snd).mpr (hfb ▸ db.adj)
          have hnb_eq : ({df.snd, db.snd} : Finset V) = H.neighborFinset v :=
            eq_of_subset_of_card_le hsub (by
              rw [H.card_neighborFinset_eq_degree, card_pair hs_ne]
              rcases hH_deg v with h | h <;> omega)
          have hw_m : w ∈ ({df.snd, db.snd} : Finset V) :=
            hnb_eq.symm ▸ (H.mem_neighborFinset v w).mpr ⟨hw_H.1, hw_H.2.1⟩
          rcases mem_insert.mp hw_m with rfl | hw2
          · exact hw_H.2.2 (hff ▸ ⟨_, hfwd, rfl⟩)
          · rw [mem_singleton.mp hw2] at hw_H
            exact hw_H.2.2 (hfb ▸ (SimpleGraph.dart_edge_mem_cycleEdgeSet_iff db).mpr (Or.inr hbwd))
        have hdeg_rem : ∀ v : V, edgeSetDeg G E_rem v = 0 ∨ edgeSetDeg G E_rem v = 2 := fun v ↦ by
          rw [← edgeSubgraph_degree_eq G E_rem v, ← H'.card_neighborFinset_eq_degree]
          by_cases hv : v ∈ Q
          · rw [(hnb_rem v).1 hv, card_empty]; exact Or.inl rfl
          · rw [(hnb_rem v).2 hv, H.card_neighborFinset_eq_degree]; exact hH_deg v
        have hcard_lt : {e : G.edgeSet | e.1 ∈ E_rem}.ncard < n := by
          rw [← hcard]; refine Set.ncard_lt_ncard ⟨fun e he ↦ he.1, ?_⟩ (Set.toFinite _)
          have hlen := hQ_G.2.2
          have hp_c : (Q[0]'(by omega), Q[1]'(by omega)) ∈ SimpleGraph.cycleOrderedPairs Q :=
            ⟨0, by omega, Prod.ext rfl (by simp [Nat.mod_eq_of_lt (by omega : 1 < Q.length)])⟩
          have he_c : s(Q[0]'(by omega), Q[1]'(by omega)) ∈ SimpleGraph.cycleEdgeSet Q :=
            ⟨_, hp_c, rfl⟩
          exact fun hall ↦ (hall (hQ_sub he_c :
            (⟨_, hE' (hQ_sub he_c)⟩ : G.edgeSet) ∈ {e : G.edgeSet | e.1 ∈ E'})).2 he_c
        obtain ⟨t', B', hB'_cyc, hB'_disj, hE_rem_eq⟩ := ih _ hcard_lt E_rem hE_rem hdeg_rem rfl
        have hQ_disj : ∀ s : Fin t', Disjoint {v : V | v ∈ Q} {v : V | v ∈ B' s} := fun s ↦ by
          rw [Set.disjoint_left]; intro v hvQ hvBs
          obtain ⟨df, _, hff, _, _, _, _⟩ := exists_fwd_bwd_dart_of_simpleCycle
            ((isSimpleCycle_edgeSubgraph_iff hE_rem).mpr ⟨hB'_cyc s,
              hE_rem_eq ▸ Set.subset_iUnion (fun i ↦ SimpleGraph.cycleEdgeSet (B' i)) s⟩) hvBs
          have hm := (H'.mem_neighborFinset v df.snd).mpr (hff ▸ df.adj)
          rw [(hnb_rem v).1 hvQ] at hm; simp at hm
        refine ⟨t' + 1, Fin.cons Q B', fun s ↦ Fin.cases hQ_G hB'_cyc s, ?_, ?_⟩
        · intro s₁ s₂ hne; by_cases hs₁ : s₁ = 0
          · subst hs₁; obtain ⟨i₂, rfl⟩ := Fin.eq_succ_of_ne_zero hne.symm
            simpa using hQ_disj i₂
          · obtain ⟨i₁, rfl⟩ := Fin.eq_succ_of_ne_zero hs₁; by_cases hs₂ : s₂ = 0
            · subst hs₂; simpa using (hQ_disj i₁).symm
            · obtain ⟨i₂, rfl⟩ := Fin.eq_succ_of_ne_zero hs₂
              simpa using hB'_disj (fun h ↦ hne (congrArg Fin.succ h))
        · ext e; rw [show E' = SimpleGraph.cycleEdgeSet Q ∪ E_rem from
            ((Set.union_comm _ _).trans (Set.sdiff_union_of_subset hQ_sub)).symm, hE_rem_eq]
          simp only [Set.mem_union, Set.mem_iUnion]
          exact ⟨by rintro (h0 | ⟨s, hs⟩); exacts [⟨0, h0⟩, ⟨s.succ, hs⟩],
            fun ⟨s, hs⟩ ↦ Fin.cases Or.inl (fun j hj ↦ Or.inr ⟨j, hj⟩) s hs⟩

private lemma path_internal_deg_and_edges [Fintype V] {H : SimpleGraph V} [DecidableRel H.Adj]
    (hdeg : ∀ v : V, H.degree v ≤ 2) : ∀ {a b : V} (p : H.Walk a b), p.IsPath →
      ∀ q ∈ p.support.tail.dropLast, H.degree q = 2 ∧ ∀ z, H.Adj q z → s(q, z) ∈ p.edges
  | _, _, .nil, _, _, hq => by simp at hq
  | _, _, .cons _ .nil, _, _, hq => by simp at hq
  | a₀, _, .cons (v := x) hux (.cons (v := y) hxy r'), hp, q, hq => by
    classical
    rw [Walk.support_cons, List.tail_cons, Walk.support_cons,
      List.dropLast_cons_of_ne_nil (Walk.support_ne_nil r'), List.mem_cons] at hq
    rcases hq with hqx | hq_tl
    · subst q
      have huy : a₀ ≠ y := fun h ↦ (List.nodup_cons.mp hp.support_nodup).1
        (by rw [Walk.support_cons, h]; simp)
      have hsub : ({a₀, y} : Finset V) ⊆ H.neighborFinset x := fun w hw ↦ by
        rcases mem_insert.mp hw with hwa | hw2
        · rw [hwa]; exact (H.mem_neighborFinset x a₀).mpr hux.symm
        · rw [mem_singleton.mp hw2]; exact (H.mem_neighborFinset x y).mpr hxy
      have hnb_eq : ({a₀, y} : Finset V) = H.neighborFinset x :=
        eq_of_subset_of_card_le hsub (by
          rw [H.card_neighborFinset_eq_degree, card_pair huy]; exact hdeg x)
      refine ⟨by rw [← H.card_neighborFinset_eq_degree, ← hnb_eq, card_pair huy], fun z hxz ↦ ?_⟩
      rcases mem_insert.mp (hnb_eq.symm ▸ (H.mem_neighborFinset x z).mpr hxz) with rfl | hz2
      · simp [Sym2.eq_swap]
      · rw [mem_singleton.mp hz2]; simp
    · obtain ⟨hd2, hall⟩ := path_internal_deg_and_edges hdeg (Walk.cons hxy r') hp.of_cons q
        (by simpa [Walk.support_cons] using hq_tl)
      exact ⟨hd2, fun z hqz ↦ List.mem_cons_of_mem _ (hall z hqz)⟩

private lemma exists_disjoint_paths_of_acyclic_deg_le_two [Fintype V] {G : SimpleGraph V}
    {E : Set (Sym2 V)} (hE : E ⊆ G.edgeSet) (hdeg : ∀ v : V, edgeSetDeg G E v ≤ 2)
    (hacyc : ∀ C : List V, IsSimpleCycle G C → ¬ SimpleGraph.cycleEdgeSet C ⊆ E) :
    ∃ (m : ℕ) (pStart pEnd : Fin m → V) (pWalk : ∀ j, G.Walk (pStart j) (pEnd j)),
      (∀ j, (pWalk j).IsPath) ∧ (∀ j, pStart j ≠ pEnd j) ∧
      ({v : V | edgeSetDeg G E v = 1} = ⋃ j, ({pStart j, pEnd j} : Set V)) ∧
      Pairwise (fun j₁ j₂ ↦ Disjoint {v : V | v ∈ (pWalk j₁).support}
        {v : V | v ∈ (pWalk j₂).support}) ∧
      (∀ j, ∀ v ∈ (pWalk j).support.tail.dropLast, edgeSetDeg G E v = 2) ∧
      E = ⋃ j, {e : Sym2 V | e ∈ (pWalk j).edges} := by
  classical
  suffices ∀ (n : ℕ) (E' : Set (Sym2 V)), E' ⊆ G.edgeSet → (∀ v : V, edgeSetDeg G E' v ≤ 2) →
      (∀ C : List V, IsSimpleCycle G C → ¬ SimpleGraph.cycleEdgeSet C ⊆ E') →
      {e : G.edgeSet | e.1 ∈ E'}.ncard = n →
      ∃ (m : ℕ) (pStart pEnd : Fin m → V) (pWalk : ∀ j, G.Walk (pStart j) (pEnd j)),
        (∀ j, (pWalk j).IsPath) ∧ (∀ j, pStart j ≠ pEnd j) ∧
        ({v : V | edgeSetDeg G E' v = 1} = ⋃ j, ({pStart j, pEnd j} : Set V)) ∧
        Pairwise (fun j₁ j₂ ↦ Disjoint {v : V | v ∈ (pWalk j₁).support}
          {v : V | v ∈ (pWalk j₂).support}) ∧
        (∀ j, ∀ v ∈ (pWalk j).support.tail.dropLast, edgeSetDeg G E' v = 2) ∧
        E' = ⋃ j, {e : Sym2 V | e ∈ (pWalk j).edges} by exact this _ E hE hdeg hacyc rfl
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro E' hE' hdeg' hacyc' hcard; by_cases hn : n = 0
    · subst hn
      have hE'_empty : E' = ∅ := by
        ext e; simp only [Set.mem_empty_iff_false, iff_false]; intro he
        have := (Set.ncard_pos (Set.toFinite _)).mpr
          (⟨⟨e, hE' he⟩, he⟩ : {e : G.edgeSet | e.1 ∈ E'}.Nonempty); omega
      subst hE'_empty
      refine ⟨0, Fin.elim0, Fin.elim0, fun j ↦ j.elim0, fun j ↦ j.elim0, fun j ↦ j.elim0, ?_,
        fun j ↦ j.elim0, fun j ↦ j.elim0, by ext; simp⟩
      ext v; simp only [Set.mem_ofPred_eq, Set.iUnion_of_empty, Set.mem_empty_iff_false, iff_false]
      rw [← edgeSubgraph_degree_eq G ∅ v, ← (edgeSubgraph G ∅).card_neighborFinset_eq_degree,
        show (edgeSubgraph G ∅).neighborFinset v = ∅ by
          ext w; rw [(edgeSubgraph G ∅).mem_neighborFinset]; simp [edgeSubgraph], card_empty]
      decide
    · obtain ⟨⟨e₀, he₀_G⟩, he₀_E⟩ :=
        (Set.ncard_pos (s := {e : G.edgeSet | e.1 ∈ E'}) (Set.toFinite _)).mp (by omega)
      induction e₀ using Sym2.ind with
      | _ u₀ u₁ =>
        let H := edgeSubgraph G E'
        have hH_deg : ∀ v : V, H.degree v ≤ 2 := fun v ↦
          (edgeSubgraph_degree_eq G E' v).trans_le (hdeg' v)
        have hno_H : ∀ C : List V, ¬ IsSimpleCycle H C := fun C hC ↦
          let ⟨hCG, hCs⟩ := (isSimpleCycle_edgeSubgraph_iff hE').mp hC; hacyc' C hCG hCs
        obtain ⟨k_max, a, b, p, hk1, hp, hlen_p, hmax⟩ :=
          exists_max_path_of_adj (H := H) ⟨he₀_G, he₀_E⟩
        have hdeg_a : H.degree a = 1 :=
          (max_path_start_cycle_or_deg_one hmax p hp hlen_p hk1).resolve_right
            fun ⟨C, hC⟩ ↦ hno_H C hC
        have hdeg_b : H.degree b = 1 :=
          (max_path_start_cycle_or_deg_one hmax p.reverse hp.reverse
            (by rw [Walk.length_reverse, hlen_p]) hk1).resolve_right fun ⟨C, hC⟩ ↦ hno_H C hC
        have hab : a ≠ b := by
          rintro rfl; cases p with
          | nil => simp at hlen_p; omega
          | cons _ _ => exact absurd hp.support_nodup (by simp)
        have hend_e : ∀ {x y : V} (r : H.Walk x y), 1 ≤ r.length → H.degree x = 1 →
            ∀ z, H.Adj x z → s(x, z) ∈ r.edges := by
          intro x y r hr hdx z hxz; cases r with
          | nil => simp at hr
          | @cons _ w _ hxw _ =>
            obtain ⟨c, hc⟩ := card_eq_one.mp (by rwa [H.card_neighborFinset_eq_degree])
            have hw : w = c := mem_singleton.mp (hc ▸ (H.mem_neighborFinset x w).mpr hxw)
            have hz : z = c := mem_singleton.mp (hc ▸ (H.mem_neighborFinset x z).mpr hxz)
            rw [hz, ← hw]; simp
        have hall_inc : ∀ v ∈ p.support, ∀ z, H.Adj v z → s(v, z) ∈ p.edges := by
          intro v hv z hvz; cases p with
          | nil => exact (hab rfl).elim
          | @cons _ x _ hax r =>
            have hcases : v = a ∨ v = b ∨ v ∈ (Walk.cons hax r).support.tail.dropLast := by
              rw [Walk.support_cons] at hv ⊢; rcases List.mem_cons.mp hv with rfl | hvr
              · exact Or.inl rfl
              · rw [← List.dropLast_append_getLast (Walk.support_ne_nil r),
                  Walk.getLast_support] at hvr
                exact (List.mem_append.mp hvr).elim (fun h ↦ Or.inr (Or.inr h))
                  (fun h ↦ Or.inr (Or.inl (by simpa using h)))
            rcases hcases with rfl | rfl | hv_int
            · exact hend_e (Walk.cons hax r) (by simp) hdeg_a z hvz
            · have hrev := hend_e (Walk.cons hax r).reverse
                (by rw [Walk.length_reverse]; simp) hdeg_b z hvz
              rwa [Walk.edges_reverse, List.mem_reverse] at hrev
            · exact (path_internal_deg_and_edges hH_deg (Walk.cons hax r) hp v hv_int).2 z hvz
        have hp_sub : {e : Sym2 V | e ∈ p.edges} ⊆ E' := fun e he ↦ by
          have hm := Walk.edges_subset_edgeSet p he; rwa [edgeSubgraph_edgeSet G hE'] at hm
        let E_rem := E' \ {e : Sym2 V | e ∈ p.edges}
        have hE_rem : E_rem ⊆ G.edgeSet := Set.sdiff_subset.trans hE'
        let H' := edgeSubgraph G E_rem
        have hnb_rem : ∀ v : V, (v ∈ p.support → H'.neighborFinset v = ∅) ∧
            (v ∉ p.support → H'.neighborFinset v = H.neighborFinset v) := fun v ↦
          ⟨fun hv ↦ eq_empty_iff_forall_notMem.mpr fun w hw ↦
              let h := (H'.mem_neighborFinset v w).mp hw; h.2.2 (hall_inc v hv w ⟨h.1, h.2.1⟩),
            fun hv_not ↦ by ext w; rw [H'.mem_neighborFinset, H.mem_neighborFinset]; exact
              ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2,
                fun hm ↦ hv_not (walk_mem_support_of_mem_edges p hm)⟩⟩⟩
        have hdeg_rem : ∀ v : V, edgeSetDeg G E_rem v ≤ 2 := fun v ↦ by
          rw [← edgeSubgraph_degree_eq G E_rem v, ← H'.card_neighborFinset_eq_degree]
          by_cases hv : v ∈ p.support
          · rw [(hnb_rem v).1 hv, card_empty]; omega
          · rw [(hnb_rem v).2 hv, H.card_neighborFinset_eq_degree]; exact hH_deg v
        have hcard_lt : {e : G.edgeSet | e.1 ∈ E_rem}.ncard < n := by
          rw [← hcard]; refine Set.ncard_lt_ncard ⟨fun e he ↦ he.1, ?_⟩ (Set.toFinite _)
          cases p with | nil => exact (hab rfl).elim | @cons _ x _ hax r =>
            have he_p : s(a, x) ∈ (Walk.cons hax r).edges := by simp
            exact fun hall ↦ (hall (hp_sub he_p :
              (⟨_, hE' (hp_sub he_p)⟩ : G.edgeSet) ∈ {e : G.edgeSet | e.1 ∈ E'})).2 he_p
        obtain ⟨m', pS', pE', pW', hp'_path, hp'_ne, hp'_W, hp'_disj, hp'_int, hE_rem_eq⟩ :=
          ih _ hcard_lt E_rem hE_rem hdeg_rem
            (fun C hC hsub ↦ hacyc' C hC (hsub.trans Set.sdiff_subset)) rfl
        let pG : G.Walk a b := p.map (SimpleGraph.Hom.ofLE (edgeSubgraph_le G E'))
        have hpG_sup : pG.support = p.support := by simp [pG, Walk.support_map]
        have hpG_edges : pG.edges = p.edges := by simp [pG, Walk.edges_map]
        have hpG_path : pG.IsPath := by rw [Walk.isPath_def, hpG_sup]; exact hp.support_nodup
        have hp_disj : ∀ j : Fin m', Disjoint {v : V | v ∈ pG.support}
            {v : V | v ∈ (pW' j).support} := fun j ↦ by
          rw [hpG_sup, Set.disjoint_left]; intro v hvp hvj
          obtain ⟨z, hz_e⟩ :=
            walk_mem_support_exists_edge (pW' j) (walk_length_pos_of_ne' (pW' j) (hp'_ne j)) hvj
          have hz_rem : s(v, z) ∈ E_rem := hE_rem_eq ▸ Set.mem_iUnion.mpr ⟨j, hz_e⟩
          have hz_nb := (H'.mem_neighborFinset v z).mpr ⟨hE_rem hz_rem, hz_rem⟩
          rw [(hnb_rem v).1 hvp] at hz_nb; simp at hz_nb
        refine ⟨m' + 1, Fin.cons a pS', Fin.cons b pE', fun j ↦ Fin.cases pG pW' j,
          fun j ↦ Fin.cases hpG_path hp'_path j, fun j ↦ Fin.cases hab hp'_ne j, ?_, ?_, ?_, ?_⟩
        · ext v; constructor
          · intro hv1; change edgeSetDeg G E' v = 1 at hv1
            rw [← edgeSubgraph_degree_eq G E' v] at hv1
            by_cases hvp : v ∈ p.support
            · cases hp_eq : p with | nil => exact (hab rfl).elim | @cons _ x _ hax r =>
                rw [hp_eq] at hvp
                have hcases : v = a ∨ v = b ∨ v ∈ (Walk.cons hax r).support.tail.dropLast := by
                  rw [Walk.support_cons] at hvp ⊢; rcases List.mem_cons.mp hvp with rfl | hvr
                  · exact Or.inl rfl
                  · rw [← List.dropLast_append_getLast (Walk.support_ne_nil r),
                      Walk.getLast_support] at hvr
                    exact (List.mem_append.mp hvr).elim (fun h ↦ Or.inr (Or.inr h))
                      (fun h ↦ Or.inr (Or.inl (by simpa using h)))
                rcases hcases with rfl | rfl | hv_int
                · exact Set.mem_iUnion.mpr ⟨0, by simp⟩
                · exact Set.mem_iUnion.mpr ⟨0, by simp⟩
                · have :=
                    (path_internal_deg_and_edges hH_deg (Walk.cons hax r) (hp_eq ▸ hp) v hv_int).1
                  change H.degree v = 1 at hv1; omega
            · have hv1' : v ∈ {u | edgeSetDeg G E_rem u = 1} := by
                change edgeSetDeg G E_rem v = 1
                rw [← edgeSubgraph_degree_eq G E_rem v, ← H'.card_neighborFinset_eq_degree,
                  (hnb_rem v).2 hvp, H.card_neighborFinset_eq_degree]; exact hv1
              rw [hp'_W, Set.mem_iUnion] at hv1'; obtain ⟨j, hj⟩ := hv1'
              exact Set.mem_iUnion.mpr ⟨j.succ, hj⟩
          · intro hvU; rw [Set.mem_iUnion] at hvU; obtain ⟨j, hj⟩ := hvU
            change edgeSetDeg G E' v = 1; rw [← edgeSubgraph_degree_eq G E' v]
            refine Fin.cases (fun h0 ↦ ?_) (fun i hi ↦ ?_) j hj
            · rcases h0 with rfl | hb_eq
              · exact hdeg_a
              · rw [Set.mem_singleton_iff.mp hb_eq]; exact hdeg_b
            · have hv1' : H'.degree v = 1 := by
                rw [edgeSubgraph_degree_eq G E_rem v]
                exact (hp'_W.symm ▸ Set.mem_iUnion.mpr ⟨i, hi⟩ : v ∈ {u | edgeSetDeg G E_rem u = 1})
              have hnot_p : v ∉ p.support := fun hvp ↦ by
                rw [← H'.card_neighborFinset_eq_degree, (hnb_rem v).1 hvp, card_empty] at hv1'
                omega
              rw [← H.card_neighborFinset_eq_degree, ← (hnb_rem v).2 hnot_p,
                H'.card_neighborFinset_eq_degree]; exact hv1'
        · intro j₁ j₂ hne; by_cases hj₁ : j₁ = 0
          · subst hj₁; obtain ⟨i₂, rfl⟩ := Fin.eq_succ_of_ne_zero hne.symm; exact hp_disj i₂
          · obtain ⟨i₁, rfl⟩ := Fin.eq_succ_of_ne_zero hj₁; by_cases hj₂ : j₂ = 0
            · subst hj₂; exact (hp_disj i₁).symm
            · obtain ⟨i₂, rfl⟩ := Fin.eq_succ_of_ne_zero hj₂
              exact hp'_disj (fun h ↦ hne (congrArg Fin.succ h))
        · intro j; refine Fin.cases (fun v hv ↦ ?_) (fun i v hv ↦ ?_) j
          · change v ∈ pG.support.tail.dropLast at hv; rw [hpG_sup] at hv
            rw [← edgeSubgraph_degree_eq G E' v]
            exact (path_internal_deg_and_edges hH_deg p hp v hv).1
          · change v ∈ (pW' i).support.tail.dropLast at hv
            have hd2' : H'.degree v = 2 := by
              rw [edgeSubgraph_degree_eq G E_rem v]; exact hp'_int i v hv
            have hnot_p : v ∉ p.support := fun hvp ↦ by
              rw [← H'.card_neighborFinset_eq_degree, (hnb_rem v).1 hvp, card_empty] at hd2'; omega
            rw [← edgeSubgraph_degree_eq G E' v, ← H.card_neighborFinset_eq_degree,
              ← (hnb_rem v).2 hnot_p, H'.card_neighborFinset_eq_degree]; exact hd2'
        · ext e; rw [show E' = {e | e ∈ p.edges} ∪ E_rem from
            ((Set.union_comm _ _).trans (Set.sdiff_union_of_subset hp_sub)).symm, hE_rem_eq]
          simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq]
          exact ⟨by rintro (h0 | ⟨i, hi⟩); exacts [⟨0, hpG_edges ▸ h0⟩, ⟨i.succ, hi⟩],
            fun ⟨j, hj⟩ ↦ Fin.cases (fun h0 ↦ Or.inl (hpG_edges ▸ h0))
              (fun i hi ↦ Or.inr ⟨i, hi⟩) j hj⟩

end MaxDegTwo

/-! ### 3. Edge Sets, Cubic Degrees, and Single Acyclic Component to Zebra -/

section AcyclicComponentToZebra
variable {V : Type*}

/-- Boolean test for whether two `ZMod 3` face coefficients are opposite nonzero values (`1` and
`2`). -/
def isSignChange (x y : ZMod 3) : Bool := (x == 1 && y == 2) || (x == 2 && y == 1)

lemma isSignChange_eq_true_iff (x y : ZMod 3) :
    isSignChange x y = true ↔ (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1) := by
  simp [isSignChange]

private def scDeg3 (x₀ x₁ x₂ : ZMod 3) : ℕ :=
  (if isSignChange x₀ x₁ then 1 else 0) + (if isSignChange x₁ x₂ then 1 else 0) +
    (if isSignChange x₂ x₀ then 1 else 0)

private def bdDeg3 (x₀ x₁ x₂ : ZMod 3) : ℕ :=
  (if (x₀ == 0) != (x₁ == 0) then 1 else 0) + (if (x₁ == 0) != (x₂ == 0) then 1 else 0) +
    (if (x₂ == 0) != (x₀ == 0) then 1 else 0)

lemma zmod3_cases (x : ZMod 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  have hval : x.val = 0 ∨ x.val = 1 ∨ x.val = 2 := by have := x.val_lt; omega
  rcases hval with h | h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Or.inl (Fin.ext h))
  · exact Or.inr (Or.inr (Fin.ext h))

private lemma cubic_zmod3_props :
    (∀ x₀ x₁ x₂ : ZMod 3, scDeg3 x₀ x₁ x₂ ≤ 2) ∧
    (∀ x₀ x₁ x₂ : ZMod 3, bdDeg3 x₀ x₁ x₂ = 0 ∨ bdDeg3 x₀ x₁ x₂ = 2) ∧
    (∀ x₀ x₁ x₂ : ZMod 3, bdDeg3 x₀ x₁ x₂ = 0 ↔
      ((x₀ = 0 ∧ x₁ = 0 ∧ x₂ = 0) ∨ (x₀ ≠ 0 ∧ x₁ ≠ 0 ∧ x₂ ≠ 0))) ∧
    (∀ x₀ x₁ x₂ : ZMod 3, scDeg3 x₀ x₁ x₂ = 2 →
      x₀ ≠ 0 ∧ x₁ ≠ 0 ∧ x₂ ≠ 0 ∧ x₀ + x₁ + x₂ ≠ 0) ∧
    (∀ x₀ x₁ x₂ : ZMod 3, isSignChange x₀ x₁ = true → isSignChange x₁ x₂ = true →
      x₂ = x₀ ∧ x₁ = -x₀) ∧
    (∀ x₀ x₁ x₂ : ZMod 3, isSignChange x₀ x₁ = true → isSignChange x₂ x₀ = true →
      x₁ = x₂ ∧ x₀ = -x₁) ∧
    (∀ x₀ x₁ x₂ : ZMod 3, x₀ ≠ 0 → x₁ ≠ 0 → x₂ ≠ 0 →
      (scDeg3 x₀ x₁ x₂ = 0 ∨ scDeg3 x₀ x₁ x₂ = 2) ∧
        (x₀ + x₁ + x₂ ≠ 0 ↔ scDeg3 x₀ x₁ x₂ = 2)) ∧
    (∀ x₀ x₁ x₂ : ZMod 3, bdDeg3 x₀ x₁ x₂ = 2 →
      scDeg3 x₀ x₁ x₂ ≤ 1 ∧ (x₀ + x₁ + x₂ ≠ 0 ↔ scDeg3 x₀ x₁ x₂ = 0)) ∧
    (∀ x₀ x₁ x₂ : ZMod 3, ((x₀ == 0) != (x₁ == 0)) = true →
      ((x₁ == 0) != (x₂ == 0)) = true →
      (if x₀ = 1 ∨ x₁ = 1 then (1 : ZMod 2) else 0) +
        (if x₁ = 1 ∨ x₂ = 1 then 1 else 0) = (if scDeg3 x₀ x₁ x₂ = 1 then 1 else 0)) ∧
    (∀ x₀ x₁ x₂ : ZMod 3, ((x₀ == 0) != (x₁ == 0)) = true →
      ((x₂ == 0) != (x₀ == 0)) = true →
      (if x₀ = 1 ∨ x₁ = 1 then (1 : ZMod 2) else 0) +
        (if x₂ = 1 ∨ x₀ = 1 then 1 else 0) = (if scDeg3 x₀ x₁ x₂ = 1 then 1 else 0)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (intro x₀ x₁ x₂;
     rcases zmod3_cases x₀ with rfl | rfl | rfl <;>
       rcases zmod3_cases x₁ with rfl | rfl | rfl <;>
         rcases zmod3_cases x₂ with rfl | rfl | rfl <;> decide)

lemma dart_eq_or_symm_of_edge_eq {G : SimpleGraph V} {d₁ d₂ : G.Dart}
    (h : d₁.edge = d₂.edge) : d₁ = d₂ ∨ d₁ = d₂.symm := by
  rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    [exact Or.inl (Dart.ext _ _ (Prod.ext h1 h2)); exact Or.inr (Dart.ext _ _ (Prod.ext h1 h2))]

private def bdryEdges {G : SimpleGraph V} (R : G.RotationScheme) (𝒟 : Set (Face R)) :
    Set (Sym2 V) :=
  {e ∈ G.edgeSet | ∃ d : G.Dart, d.edge = e ∧ faceOf R d ∈ 𝒟 ∧ faceOf R d.symm ∉ 𝒟}

/-- The set of primal edges separating a face of coefficient `1` from a face of coefficient `2`
under the internal-face coefficient vector `c`. -/
def signChangeEdges {G : SimpleGraph V} (R : G.RotationScheme) (f_out : Face R)
    (c : InternalFace R f_out → ZMod 3) : Set (Sym2 V) :=
  {e ∈ G.edgeSet | ∃ d : G.Dart, d.edge = e ∧
    cFull f_out c (faceOf R d) = 1 ∧ cFull f_out c (faceOf R d.symm) = 2}

lemma mem_signChangeEdges_iff {G : SimpleGraph V} (R : G.RotationScheme) (f_out : Face R)
    (c : InternalFace R f_out → ZMod 3) (e : Sym2 V) :
    e ∈ signChangeEdges R f_out c ↔ e ∈ G.edgeSet ∧ ∃ d : G.Dart, d.edge = e ∧
      cFull f_out c (faceOf R d) = 1 ∧ cFull f_out c (faceOf R d.symm) = 2 := Iff.rfl

private lemma dart_mem_bdryEdges_iff {G : SimpleGraph V} (R : G.RotationScheme) (𝒟 : Set (Face R))
    (d : G.Dart) : d.edge ∈ bdryEdges R 𝒟 ↔ (faceOf R d ∈ 𝒟 ↔ faceOf R d.symm ∉ 𝒟) := by
  refine ⟨fun ⟨_, d', hd', h1, h2⟩ ↦ ?_, fun h ↦ ⟨d.edge_mem, ?_⟩⟩
  · rcases dart_eq_or_symm_of_edge_eq hd' with rfl | rfl
    · exact ⟨fun _ ↦ h2, fun _ ↦ h1⟩
    · simp only [Dart.symm_symm] at h2; exact ⟨fun hd ↦ (h2 hd).elim, fun hs ↦ (hs h1).elim⟩
  · by_cases hd : faceOf R d ∈ 𝒟
    · exact ⟨d, rfl, hd, h.mp hd⟩
    · exact ⟨d.symm, d.edge_symm, by by_contra hs; exact hd (h.mpr hs), by simpa using hd⟩

lemma dart_mem_signChangeEdges_iff {G : SimpleGraph V} (R : G.RotationScheme)
    (f_out : Face R) (c : InternalFace R f_out → ZMod 3) (d : G.Dart) :
    d.edge ∈ signChangeEdges R f_out c ↔
      isSignChange (cFull f_out c (faceOf R d)) (cFull f_out c (faceOf R d.symm)) = true := by
  refine ⟨fun ⟨_, d', hd', h1, h2⟩ ↦ ?_, fun hsc ↦ ⟨d.edge_mem, ?_⟩⟩
  · rcases dart_eq_or_symm_of_edge_eq hd' with rfl | rfl
    · simp [isSignChange, h1, h2]
    · simp only [Dart.symm_symm] at h2; simp [isSignChange, h1, h2]
  · simp only [isSignChange, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hsc
    rcases hsc with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨d, rfl, h1, h2⟩
    · exact ⟨d.symm, d.edge_symm, h2, by simpa using h1⟩

private lemma edgeSetDeg_cubic_eq [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcub : G.IsRegularOfDegree 3) (R : G.RotationScheme) (E : Set (Sym2 V))
    [DecidablePred (· ∈ E)] {d₀ : G.Dart} {v : V} (hv : d₀.fst = v) :
    edgeSetDeg G E v = (if d₀.edge ∈ E then 1 else 0) +
      (if (R.rot d₀).edge ∈ E then 1 else 0) +
      (if (R.rot (R.rot d₀)).edge ∈ E then 1 else 0) := by
  classical
  subst hv; obtain ⟨hne12, hne13, hne23, _, hout⟩ := outgoingDarts_cubic_orbit hcub R d₀
  let d₁ := R.rot d₀; let d₂ := R.rot (R.rot d₀)
  have hf1 : d₁.fst = d₀.fst := R.fst_rot d₀
  have hf2 : d₂.fst = d₀.fst := (R.fst_rot d₁).trans hf1
  have hs12 : d₀.snd ≠ d₁.snd := fun h ↦ hne12 (Dart.ext _ _ (Prod.ext hf1.symm h))
  have hs13 : d₀.snd ≠ d₂.snd := fun h ↦ hne13 (Dart.ext _ _ (Prod.ext hf2.symm h))
  have hs23 : d₁.snd ≠ d₂.snd := fun h ↦ hne23 (Dart.ext _ _ (Prod.ext (hf1.trans hf2.symm) h))
  have hcard : edgeSetDeg G E d₀.fst =
      (({d₀.snd, d₁.snd, d₂.snd} : Finset V).filter fun w ↦ s(d₀.fst, w) ∈ E).card := by
    rw [← edgeSubgraph_degree_eq G E d₀.fst, ← (edgeSubgraph G E).card_neighborFinset_eq_degree]
    apply congrArg Finset.card; ext w
    rw [(edgeSubgraph G E).mem_neighborFinset, mem_filter]
    simp only [mem_insert, mem_singleton, edgeSubgraph]
    refine ⟨fun ⟨hadj, he⟩ ↦ ⟨?_, he⟩, fun ⟨hw, he⟩ ↦ ⟨?_, he⟩⟩
    · have hd : (⟨(d₀.fst, w), hadj⟩ : G.Dart) ∈ ({d | d.fst = d₀.fst} : Set G.Dart) := rfl
      rw [hout] at hd; rcases hd with h | h | h
      · exact Or.inl (congrArg (fun d : G.Dart ↦ d.snd) h)
      · exact Or.inr (Or.inl (congrArg (fun d : G.Dart ↦ d.snd) h))
      · exact Or.inr (Or.inr (congrArg (fun d : G.Dart ↦ d.snd) h))
    · rcases hw with rfl | rfl | rfl
      · exact d₀.adj
      · exact hf1 ▸ d₁.adj
      · exact hf2 ▸ d₂.adj
  rw [hcard, filter_insert, filter_insert, filter_singleton]
  have h1 : s(d₀.fst, d₀.snd) = d₀.edge := rfl
  have h2 : s(d₀.fst, d₁.snd) = d₁.edge := by rw [← hf1]; rfl
  have h3 : s(d₀.fst, d₂.snd) = d₂.edge := by rw [← hf2]; rfl
  change _ = (if d₀.edge ∈ E then 1 else 0) + (if d₁.edge ∈ E then 1 else 0) +
    (if d₂.edge ∈ E then 1 else 0)
  simp only [h1, h2, h3]
  by_cases c0 : d₀.edge ∈ E <;> by_cases c1 : d₁.edge ∈ E <;> by_cases c2 : d₂.edge ∈ E <;>
    simp [c0, c1, c2, hs12, hs13, hs23]

private lemma bdryEdges_deg_cubic [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcub : G.IsRegularOfDegree 3) (R : G.RotationScheme) (f_out : Face R)
    (c : InternalFace R f_out → ZMod 3) {d₀ : G.Dart} {v : V} (hv : d₀.fst = v) :
    edgeSetDeg G (bdryEdges R {f : Face R | cFull f_out c f ≠ 0}) v =
      bdDeg3 (cFull f_out c (faceOf R d₀)) (cFull f_out c (faceOf R (R.rot d₀)))
        (cFull f_out c (faceOf R (R.rot (R.rot d₀)))) := by
  classical
  have hrot3 : R.rot (R.rot (R.rot d₀)) = d₀ := by
    simpa [pow_succ', Equiv.Perm.mul_apply] using (outgoingDarts_cubic_orbit hcub R d₀).2.2.2.1
  have hd2_s : faceOf R (R.rot (R.rot d₀)).symm = faceOf R d₀ := by
    rw [← faceOf_rot_eq_symm, hrot3]
  have hiff : ∀ x y : ZMod 3, ((x ≠ 0) ↔ ¬(y ≠ 0)) ↔ ((x == 0) != (y == 0)) = true := by decide
  rw [edgeSetDeg_cubic_eq hcub R _ hv]; dsimp only [bdDeg3]
  simp only [dart_mem_bdryEdges_iff, Set.mem_ofPred_eq, ← faceOf_rot_eq_symm R d₀,
    ← faceOf_rot_eq_symm R (R.rot d₀), hd2_s, hiff]

private lemma signChangeEdges_deg_cubic [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcub : G.IsRegularOfDegree 3) (R : G.RotationScheme) (f_out : Face R)
    (c : InternalFace R f_out → ZMod 3) {d₀ : G.Dart} {v : V} (hv : d₀.fst = v) :
    edgeSetDeg G (signChangeEdges R f_out c) v =
      scDeg3 (cFull f_out c (faceOf R d₀)) (cFull f_out c (faceOf R (R.rot d₀)))
        (cFull f_out c (faceOf R (R.rot (R.rot d₀)))) := by
  classical
  have hrot3 : R.rot (R.rot (R.rot d₀)) = d₀ := by
    simpa [pow_succ', Equiv.Perm.mul_apply] using (outgoingDarts_cubic_orbit hcub R d₀).2.2.2.1
  have hd2_s : faceOf R (R.rot (R.rot d₀)).symm = faceOf R d₀ := by
    rw [← faceOf_rot_eq_symm, hrot3]
  rw [edgeSetDeg_cubic_eq hcub R _ hv]; dsimp only [scDeg3]
  simp only [dart_mem_signChangeEdges_iff, ← faceOf_rot_eq_symm R d₀,
    ← faceOf_rot_eq_symm R (R.rot d₀), hd2_s]

/-- Two faces are dual-adjacent within the active face set `{f | cFull f_out c f ≠ 0}`. -/
def DualAdjActive {G : SimpleGraph V} (R : G.RotationScheme) (f_out : Face R)
    (c : InternalFace R f_out → ZMod 3) (f₁ f₂ : Face R) : Prop :=
  cFull f_out c f₁ ≠ 0 ∧ cFull f_out c f₂ ≠ 0 ∧ DualAdj R f₁ f₂

lemma dualAdjActive_iff {G : SimpleGraph V} (R : G.RotationScheme) (f_out : Face R)
    (c : InternalFace R f_out → ZMod 3) (f₁ f₂ : Face R) :
    DualAdjActive R f_out c f₁ f₂ ↔
      cFull f_out c f₁ ≠ 0 ∧ cFull f_out c f₂ ≠ 0 ∧ DualAdj R f₁ f₂ := Iff.rfl

private lemma zmod2_sum_ite_unique' {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P]
    (huniq : ∀ i j, P i → P j → i = j) :
    (∑ i : α, if P i then (1 : ZMod 2) else 0) = if ∃ i, P i then 1 else 0 := by
  by_cases hex : ∃ i, P i
  · obtain ⟨i₀, hi₀⟩ := hex; rw [ite_eq_left_iff.mpr fun h ↦ (h ⟨i₀, hi₀⟩).elim]
    rw [Finset.sum_eq_single i₀
      (fun j _ hj ↦ ite_eq_right_iff.mpr fun hPj ↦ (hj (huniq j i₀ hPj hi₀)).elim)
      (fun h ↦ (h (mem_univ i₀)).elim), ite_eq_left_iff.mpr fun h ↦ (h hi₀).elim]
  · rw [ite_eq_right_iff.mpr fun h ↦ (hex h).elim]
    exact Finset.sum_eq_zero fun i _ ↦ ite_eq_right_iff.mpr fun hi ↦ (hex ⟨i, hi⟩).elim

/-- If the active face set `{f | cFull f_out c f ≠ 0}` is nonempty and dual-connected, and its
sign-change edge subgraph contains no simple cycle, then it is the face body of a `ZebraStruct`
whose zebra set equals `mainSLECombSupport R f_out c`. -/
theorem exists_zebraStruct_of_acyclic_dualConnected [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h2 : G.IsVertexConnected 2) (hcub : G.IsRegularOfDegree 3)
    {R : G.RotationScheme} (hR : G.IsPlanarMap R) {f_out : Face R}
    (c : InternalFace R f_out → ZMod 3) (f₁ : InternalFace R f_out) (hf₁ : c f₁ ≠ 0)
    (hacyc : ∀ C : List V, IsSimpleCycle G C →
      ¬ SimpleGraph.cycleEdgeSet C ⊆ signChangeEdges R f_out c)
    (hconn_D : ∀ g : InternalFace R f_out, c g ≠ 0 →
      Relation.ReflTransGen (DualAdjActive R f_out c) f₁.val g.val) :
    ∃ Z : ZebraStruct R f_out,
      Z.zebraFaceBody = {f : Face R | cFull f_out c f ≠ 0} ∧
      Z.zebraSet = mainSLECombSupport R f_out c := by
  classical
  have hconn := connected_of_twoConnected h2
  let 𝒟 : Set (Face R) := {f : Face R | cFull f_out c f ≠ 0}
  have hf₁_D : f₁.val ∈ 𝒟 := by simp [𝒟, hf₁]
  have hfout_notD : f_out ∉ 𝒟 := by simp [𝒟]
  have hD_conn : ∀ g ∈ 𝒟, Relation.ReflTransGen (DualAdjActive R f_out c) f₁.val g := fun g hg ↦
    let ⟨hg_ne, hg_c⟩ := (cFull_ne_zero_iff f_out c g).mp hg; hconn_D ⟨g, hg_ne⟩ hg_c
  have hbd_deg02 : ∀ v : V, edgeSetDeg G (bdryEdges R 𝒟) v = 0 ∨
      edgeSetDeg G (bdryEdges R 𝒟) v = 2 := fun v ↦ by
    obtain ⟨w, hvw⟩ := (G.degree_pos_iff_exists_adj v).mp (by rw [hcub.degree_eq v]; decide)
    rw [bdryEdges_deg_cubic hcub R f_out c (d₀ := ⟨(v, w), hvw⟩) rfl]
    exact cubic_zmod3_props.2.1 _ _ _
  have hbd_sub : bdryEdges R 𝒟 ⊆ G.edgeSet := fun _ h ↦ h.1
  obtain ⟨t, B, hB_cyc, hB_disj, hbd_iUnion⟩ :=
    exists_disjoint_cycles_of_deg_zero_or_two hbd_sub hbd_deg02
  have hB_e_disj : Pairwise fun s₁ s₂ ↦
      Disjoint (SimpleGraph.cycleEdgeSet (B s₁)) (SimpleGraph.cycleEdgeSet (B s₂)) := by
    intro s₁ s₂ hne; rw [Set.disjoint_left]; intro e h₁ h₂
    induction e using Sym2.ind with
    | _ _ _ =>
      exact Set.disjoint_left.mp (hB_disj hne)
        (SimpleGraph.mem_of_mem_cycleEdgeSet h₁).1 (SimpleGraph.mem_of_mem_cycleEdgeSet h₂).1
  let δ : Face R → ZMod 2 := fun f ↦ (if f ∈ 𝒟 then 1 else 0) +
    ∑ s : Fin t, if f ∈ cycleInternalFaces R f_out (B s) then 1 else 0
  have hδ_symm : ∀ d : G.Dart, δ (faceOf R d.symm) = δ (faceOf R d) := fun d ↦ by
    have h1 : (if faceOf R d.symm ∈ 𝒟 then (1 : ZMod 2) else 0) +
        (if faceOf R d ∈ 𝒟 then 1 else 0) = if d.edge ∈ bdryEdges R 𝒟 then 1 else 0 := by
      have hiff := dart_mem_bdryEdges_iff R 𝒟 d
      by_cases hds : faceOf R d.symm ∈ 𝒟 <;> by_cases hd : faceOf R d ∈ 𝒟 <;>
        (simp only [hiff, hds, hd, not_true_eq_false, not_false_eq_true, iff_true, iff_false,
          ↓reduceIte]; decide)
    have h2 : ∀ s : Fin t,
        (if faceOf R d.symm ∈ cycleInternalFaces R f_out (B s) then (1 : ZMod 2) else 0) +
          (if faceOf R d ∈ cycleInternalFaces R f_out (B s) then 1 else 0) =
          if d.edge ∈ SimpleGraph.cycleEdgeSet (B s) then 1 else 0 := fun s ↦ by
      have hχ := isCycleSide_cycleDartSide hR (hB_cyc s)
      by_cases he : d.edge ∈ SimpleGraph.cycleEdgeSet (B s)
      · simp only [mem_cycleInternalFaces_iff, cycleFaceSide_faceOf, hχ.2.2.1 d he, he, ↓reduceIte]
        cases cycleDartSide R (B s) d <;> cases cycleFaceSide R (B s) f_out <;> decide
      · simp only [mem_cycleInternalFaces_iff, cycleFaceSide_faceOf, hχ.2.1 d he, he, ↓reduceIte]
        cases cycleDartSide R (B s) d <;> cases cycleFaceSide R (B s) f_out <;> decide
    have hsum : (∑ s : Fin t,
          if faceOf R d.symm ∈ cycleInternalFaces R f_out (B s) then (1 : ZMod 2) else 0) +
        (∑ s : Fin t, if faceOf R d ∈ cycleInternalFaces R f_out (B s) then 1 else 0) =
        if d.edge ∈ bdryEdges R 𝒟 then 1 else 0 := by
      rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun s _ ↦ h2 s,
        zmod2_sum_ite_unique' _ fun _ _ h₁ h₂ ↦ by
          by_contra hne; exact Set.disjoint_left.mp (hB_e_disj hne) h₁ h₂]
      simp [hbd_iUnion]
    have hrearr : ∀ a b c e : ZMod 2, (a + b) + (c + e) = (a + c) + (b + e) := by decide
    have hdiff : δ (faceOf R d.symm) + δ (faceOf R d) = 0 := by
      dsimp only [δ]; rw [hrearr, h1, hsum]; exact (by decide : ∀ x : ZMod 2, x + x = 0) _
    exact (by decide : ∀ a b : ZMod 2, a + b = 0 → a = b) _ _ hdiff
  have hD_parity : ∀ f : Face R, (f ∈ 𝒟) ↔
      (∑ s : Fin t, if f ∈ cycleInternalFaces R f_out (B s) then (1 : ZMod 2) else 0) = 1 :=
    fun f ↦ by
      have h0 : δ f = 0 := (face_const_of_symm hconn hcub R δ hδ_symm f f_out).trans
        (by dsimp only [δ]; simp [hfout_notD])
      dsimp only [δ] at h0
      by_cases hf : f ∈ 𝒟 <;> simp only [hf, ↓reduceIte, zero_add] at h0 ⊢
      · exact ⟨fun _ ↦ (by decide : ∀ x : ZMod 2, 1 + x = 0 → x = 1) _ h0, fun _ ↦ trivial⟩
      · rw [h0]; decide
  have hD_same_side : ∀ (s : Fin t) {g : Face R}, g ∈ 𝒟 →
      (g ∈ cycleInternalFaces R f_out (B s) ↔ f₁.val ∈ cycleInternalFaces R f_out (B s)) := by
    intro s g hg; induction hD_conn g hg with
    | refl => exact Iff.rfl
    | @tail a b _ hab ih =>
      obtain ⟨haD, hbD, d, rfl, rfl⟩ := hab; refine Iff.trans ?_ (ih haD)
      have hnot_Bs : d.edge ∉ SimpleGraph.cycleEdgeSet (B s) := fun hm ↦
        ((dart_mem_bdryEdges_iff R 𝒟 d).mp (hbd_iUnion ▸ Set.mem_iUnion.mpr ⟨s, hm⟩)).mp haD hbD
      simp only [mem_cycleInternalFaces_iff, cycleFaceSide_faceOf,
        (isCycleSide_cycleDartSide hR (hB_cyc s)).2.1 d hnot_Bs]
  have hex_in_edge : ∀ s : Fin t, ∃ d : G.Dart, d.fst ∈ B s ∧
      d.edge ∈ SimpleGraph.cycleEdgeSet (B s) ∧
      faceOf R d ∈ cycleInternalFaces R f_out (B s) ∧
      faceOf R d.symm ∉ cycleInternalFaces R f_out (B s) := fun s ↦ by
    have hv0 : (B s)[0]'(by have := (hB_cyc s).2.2; omega) ∈ B s := List.getElem_mem _
    obtain ⟨df, _, hff, _, hfwd, _, _⟩ := exists_fwd_bwd_dart_of_simpleCycle (hB_cyc s) hv0
    have hdf_e : df.edge ∈ SimpleGraph.cycleEdgeSet (B s) := ⟨_, hfwd, rfl⟩
    have hfl := (isCycleSide_cycleDartSide hR (hB_cyc s)).2.2.1 df hdf_e
    by_cases hin : faceOf R df ∈ cycleInternalFaces R f_out (B s)
    · refine ⟨df, hff ▸ hv0, hdf_e, hin, ?_⟩
      simp only [mem_cycleInternalFaces_iff, cycleFaceSide_faceOf, hfl] at hin ⊢
      exact fun h ↦ by cases h1 : cycleDartSide R (B s) df <;>
        cases h2 : cycleFaceSide R (B s) f_out <;> simp [h1, h2] at hin h
    · refine ⟨df.symm, (SimpleGraph.mem_of_mem_cycleEdgeSet hdf_e).2, df.edge_symm.symm ▸ hdf_e,
        ?_, by simpa using hin⟩
      simp only [mem_cycleInternalFaces_iff, cycleFaceSide_faceOf, hfl] at hin ⊢
      cases h1 : cycleDartSide R (B s) df <;>
        cases h2 : cycleFaceSide R (B s) f_out <;> simp [h1, h2] at hin ⊢
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : Fin t, f₁.val ∈ cycleInternalFaces R f_out (B s₀) := by
    by_contra hnone; push Not at hnone; have h1 := (hD_parity f₁.val).mp hf₁_D; simp [hnone] at h1
  obtain ⟨numH, rfl⟩ : ∃ k, t = k + 1 :=
    ⟨t - 1, (Nat.sub_add_cancel (Nat.pos_of_ne_zero fun h0 ↦ by subst h0; exact Fin.elim0 s₀)).symm⟩
  have hs₀_unique : ∀ s : Fin (numH + 1), f₁.val ∈ cycleInternalFaces R f_out (B s) → s = s₀ := by
    intro s hs; by_contra hne
    have hno_nest : ∀ {a b : Fin (numH + 1)}, f₁.val ∈ cycleInternalFaces R f_out (B a) →
        f₁.val ∈ cycleInternalFaces R f_out (B b) →
        ¬({v : V | v ∈ B a} ⊆ cycleInternalVerts R f_out (B b)) := fun {a b} ha hb hsub ↦ by
      obtain ⟨d_b, hdb_fst, hdb_e, hdb_in, hdb_out⟩ := hex_in_edge b
      have hdb_D : faceOf R d_b ∈ 𝒟 := by
        by_contra hnotD
        exact hdb_out ((hD_same_side b (by
          have hiff := (dart_mem_bdryEdges_iff R 𝒟 d_b).mp
            (hbd_iUnion ▸ Set.mem_iUnion.mpr ⟨b, hdb_e⟩)
          by_contra hs'; exact hnotD (hiff.mpr hs'))).mpr hb)
      exact (union_cycleInternalVerts_subset_of_verts_subset hconn hR f_out (hB_cyc b) (hB_cyc a)
        hsub ((cycle_union_cycleInternalVerts_eq_biUnion hR f_out (hB_cyc a)).symm ▸
          Set.mem_biUnion ((hD_same_side a hdb_D).mpr ha) ⟨d_b, rfl, rfl⟩)).2 hdb_fst
    rcases disjoint_cycles_dichotomy hR f_out (hB_cyc s) (hB_cyc s₀) (hB_disj hne) with h1 | he1
    · exact hno_nest hs hs₀ h1
    · rcases disjoint_cycles_dichotomy hR f_out (hB_cyc s₀) (hB_cyc s) (hB_disj (Ne.symm hne)) with
        h2 | he2
      · exact hno_nest hs₀ hs h2
      · exact Set.disjoint_left.mp (disjoint_domains_of_mutually_external hconn hcub hR f_out
          (hB_cyc s) (hB_cyc s₀) he1 he2).1 hs hs₀
  let holeCyc : Fin numH → List V := fun i ↦ B (s₀.succAbove i)
  have hhole_ne : ∀ i : Fin numH, f₁.val ∉ cycleInternalFaces R f_out (holeCyc i) :=
    fun i h ↦ s₀.succAbove_ne i (hs₀_unique _ h)
  have hhole_ext_D : ∀ i : Fin numH, ∃ d : G.Dart, d.fst ∈ holeCyc i ∧
      faceOf R d ∉ cycleInternalFaces R f_out (holeCyc i) ∧ faceOf R d ∈ 𝒟 := fun i ↦ by
    obtain ⟨d, _, hde, hdin, hdout⟩ := hex_in_edge (s₀.succAbove i)
    have hnotD : faceOf R d ∉ 𝒟 := fun hD ↦ hhole_ne i ((hD_same_side _ hD).mp hdin)
    have hsymmD : faceOf R d.symm ∈ 𝒟 := by
      have hiff := (dart_mem_bdryEdges_iff R 𝒟 d).mp (hbd_iUnion ▸ Set.mem_iUnion.mpr ⟨_, hde⟩)
      by_contra hs; exact hnotD (hiff.mpr hs)
    exact ⟨d.symm, (SimpleGraph.mem_of_mem_cycleEdgeSet hde).2, hdout, hsymmD⟩
  have hhole_sub_outer : ∀ i : Fin numH,
      {v : V | v ∈ holeCyc i} ⊆ cycleInternalVerts R f_out (B s₀) := fun i ↦
    (disjoint_cycles_dichotomy hR f_out (hB_cyc _) (hB_cyc s₀)
      (hB_disj (s₀.succAbove_ne i))).resolve_right fun hext ↦ by
        obtain ⟨d, hdfst, _, hdD⟩ := hhole_ext_D i
        exact Set.disjoint_left.mp hext hdfst
          ((cycle_union_cycleInternalVerts_eq_biUnion hR f_out (hB_cyc s₀)).symm ▸
            Set.mem_biUnion ((hD_same_side s₀ hdD).mpr hs₀) ⟨d, rfl, rfl⟩)
  have hhole_disj : Pairwise fun i₁ i₂ : Fin numH ↦
      Disjoint ({v : V | v ∈ holeCyc i₁} ∪ cycleInternalVerts R f_out (holeCyc i₁))
        ({v : V | v ∈ holeCyc i₂} ∪ cycleInternalVerts R f_out (holeCyc i₂)) := by
    intro i₁ i₂ hne
    have hs_ne : s₀.succAbove i₁ ≠ s₀.succAbove i₂ := fun h ↦ hne (Fin.succAbove_right_inj.mp h)
    have hno : ∀ {a b : Fin numH},
        ¬({v : V | v ∈ holeCyc a} ⊆ cycleInternalVerts R f_out (holeCyc b)) := fun {a b} hsub ↦ by
      obtain ⟨d, hdfst, _, hdD⟩ := hhole_ext_D a
      have hv_in := hsub hdfst
      exact hhole_ne b ((hD_same_side _ hdD).mp
        ((mem_cycleInternalVerts_iff_faceOf_mem hR f_out (hB_cyc _) hv_in.2 rfl).mp hv_in))
    exact (disjoint_domains_of_mutually_external hconn hcub hR f_out (hB_cyc _) (hB_cyc _)
      ((disjoint_cycles_dichotomy hR f_out (hB_cyc _) (hB_cyc _) (hB_disj hs_ne)).resolve_left hno)
      ((disjoint_cycles_dichotomy hR f_out (hB_cyc _) (hB_cyc _)
        (hB_disj hs_ne.symm)).resolve_left hno)).2
  have hD_eq_faceBody : 𝒟 = cycleInternalFaces R f_out (B s₀) \
      ⋃ i : Fin numH, cycleInternalFaces R f_out (holeCyc i) := by
    ext f; rw [hD_parity f, Set.mem_sdiff, Set.mem_iUnion]; push Not
    rw [Fin.sum_univ_succAbove (fun s ↦ if f ∈ cycleInternalFaces R f_out (B s) then (1 : ZMod 2)
      else 0) s₀, zmod2_sum_ite_unique' _ fun _ _ h₁ h₂ ↦ by
        by_contra hne; exact Set.disjoint_left.mp
          (disjoint_cycleInternalFaces_of_disjoint_verts (hhole_disj hne)) h₁ h₂]
    by_cases hf0 : f ∈ cycleInternalFaces R f_out (B s₀)
    · rw [ite_eq_left_iff.mpr (fun hn ↦ (hn hf0).elim)]; split_ifs with hfi
      · obtain ⟨i, hi⟩ := hfi
        exact ⟨fun h ↦ absurd h (by decide), fun ⟨_, hall⟩ ↦ (hall i hi).elim⟩
      · exact ⟨fun _ ↦ ⟨hf0, fun i hi ↦ hfi ⟨i, hi⟩⟩, fun _ ↦ by decide⟩
    · rw [ite_eq_right_iff.mpr (fun h ↦ (hf0 h).elim), zero_add]; split_ifs with hfi
      · obtain ⟨i, hi⟩ := hfi
        exact (hf0 (cycleInternalFaces_subset_of_verts_subset hconn hR f_out (hB_cyc s₀)
          (hB_cyc (s₀.succAbove i)) (hhole_sub_outer i) hi)).elim
      · exact ⟨fun h ↦ absurd h (by decide), fun ⟨h0, _⟩ ↦ (hf0 h0).elim⟩
  have hsc_deg_le2 : ∀ v : V, edgeSetDeg G (signChangeEdges R f_out c) v ≤ 2 := fun v ↦ by
    obtain ⟨w, hvw⟩ := (G.degree_pos_iff_exists_adj v).mp (by rw [hcub.degree_eq v]; decide)
    rw [signChangeEdges_deg_cubic hcub R f_out c (d₀ := ⟨(v, w), hvw⟩) rfl]
    exact cubic_zmod3_props.1 _ _ _
  have hsc_sub : signChangeEdges R f_out c ⊆ G.edgeSet := fun _ h ↦ h.1
  obtain ⟨numP, pS, pE, pW, hp_path, hp_ne, hp_W, hp_disj, hp_int, hsc_iUnion⟩ :=
    exists_disjoint_paths_of_acyclic_deg_le_two hsc_sub hsc_deg_le2 hacyc
  let W : Set V := {v : V | edgeSetDeg G (signChangeEdges R f_out c) v = 1}
  have hbd_verts : ∀ v : V, edgeSetDeg G (bdryEdges R 𝒟) v = 2 ↔
      v ∈ {u : V | u ∈ B s₀} ∪ ⋃ i : Fin numH, {u : V | u ∈ holeCyc i} := fun v ↦ by
    rw [show (edgeSetDeg G (bdryEdges R 𝒟) v = 2) ↔ ∃ w, G.Adj v w ∧ s(v, w) ∈ bdryEdges R 𝒟 by
      rw [← edgeSetDeg_pos_iff]; rcases hbd_deg02 v with h | h <;> omega]
    constructor
    · rintro ⟨w, _, he⟩; rw [hbd_iUnion, Set.mem_iUnion] at he; obtain ⟨s, hs⟩ := he
      have hvs := (SimpleGraph.mem_of_mem_cycleEdgeSet hs).1
      by_cases hss₀ : s = s₀
      · subst hss₀; exact Or.inl hvs
      · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hss₀; exact Or.inr (Set.mem_iUnion.mpr ⟨i, hvs⟩)
    · rintro (hv0 | hvi)
      · obtain ⟨df, _, hff, _, hfwd, _, _⟩ := exists_fwd_bwd_dart_of_simpleCycle (hB_cyc s₀) hv0
        exact ⟨df.snd, hff ▸ df.adj, hbd_iUnion ▸ Set.mem_iUnion.mpr ⟨s₀, hff ▸ ⟨_, hfwd, rfl⟩⟩⟩
      · rw [Set.mem_iUnion] at hvi; obtain ⟨i, hvi⟩ := hvi
        obtain ⟨df, _, hff, _, hfwd, _, _⟩ := exists_fwd_bwd_dart_of_simpleCycle (hB_cyc _) hvi
        exact ⟨df.snd, hff ▸ df.adj,
          hbd_iUnion ▸ Set.mem_iUnion.mpr ⟨s₀.succAbove i, hff ▸ ⟨_, hfwd, rfl⟩⟩⟩
  have hW_sub : W ⊆ {u : V | u ∈ B s₀} ∪ ⋃ i : Fin numH, {u : V | u ∈ holeCyc i} := by
    intro v hvW; rw [← hbd_verts v]
    obtain ⟨w, hvw⟩ := (G.degree_pos_iff_exists_adj v).mp (by rw [hcub.degree_eq v]; decide)
    let d₀ : G.Dart := ⟨(v, w), hvw⟩
    have hsc1 : scDeg3 (cFull f_out c (faceOf R d₀)) (cFull f_out c (faceOf R (R.rot d₀)))
        (cFull f_out c (faceOf R (R.rot (R.rot d₀)))) = 1 :=
      (signChangeEdges_deg_cubic hcub R f_out c (d₀ := d₀) rfl).symm.trans hvW
    rw [bdryEdges_deg_cubic hcub R f_out c (d₀ := d₀) rfl]
    rcases cubic_zmod3_props.2.1 (cFull f_out c (faceOf R d₀))
      (cFull f_out c (faceOf R (R.rot d₀))) (cFull f_out c (faceOf R (R.rot (R.rot d₀)))) with
      hbd0 | hbd2
    · rcases (cubic_zmod3_props.2.2.1 _ _ _).mp hbd0 with ⟨hz0, hz1, hz2⟩ | ⟨hn0, hn1, hn2⟩
      · rw [hz0, hz1, hz2] at hsc1; simp [scDeg3, isSignChange] at hsc1
      · rcases (cubic_zmod3_props.2.2.2.2.2.2.1 _ _ _ hn0 hn1 hn2).1 with h | h <;> omega
    · exact hbd2
  have heven_on_bdry_cycle : ∀ {C : List V}, IsSimpleCycle G C →
      SimpleGraph.cycleEdgeSet C ⊆ bdryEdges R 𝒟 → Even (W ∩ {v : V | v ∈ C}).ncard := by
    intro C hC hC_bd; have hpos : 0 < C.length := by have := hC.2.2; omega
    let eSign : Sym2 V → ZMod 2 := fun e ↦
      if ∃ d : G.Dart, d.edge = e ∧ cFull f_out c (faceOf R d) = 1 then 1 else 0
    have hd_eSign : ∀ d : G.Dart, eSign d.edge =
        if cFull f_out c (faceOf R d) = 1 ∨ cFull f_out c (faceOf R d.symm) = 1 then 1 else 0 :=
      fun d ↦ by
        dsimp only [eSign]; congr 1; apply propext
        refine ⟨fun ⟨d', hd', h1⟩ ↦ (dart_eq_or_symm_of_edge_eq hd').elim
          (fun h ↦ Or.inl (h ▸ h1)) (fun h ↦ Or.inr (h ▸ h1)),
          fun h ↦ h.elim (fun h1 ↦ ⟨d, rfl, h1⟩) (fun h1 ↦ ⟨d.symm, d.edge_symm, h1⟩)⟩
    let fEdge : Fin C.length → Sym2 V := fun k ↦
      s(C[k.val], C[(k.val + 1) % C.length]'(Nat.mod_lt _ hpos))
    let prevEquiv : Fin C.length ≃ Fin C.length :=
      { toFun := fun k ↦ ⟨(k.val + C.length - 1) % C.length, Nat.mod_lt _ hpos⟩
        invFun := fun k ↦ ⟨(k.val + 1) % C.length, Nat.mod_lt _ hpos⟩
        left_inv := fun k ↦ Fin.ext (predMod_add_one' hpos k.isLt)
        right_inv := fun k ↦ Fin.ext <| by
          dsimp only; by_cases hlt : k.val + 1 < C.length
          · rw [Nat.mod_eq_of_lt hlt, show k.val + 1 + C.length - 1 = k.val + C.length by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]
          · rw [show k.val + 1 = C.length by omega, Nat.mod_self, zero_add,
              Nat.mod_eq_of_lt (by omega : C.length - 1 < C.length)]; omega }
    have hvert_step : ∀ k : Fin C.length,
        eSign (fEdge k) + eSign (fEdge (prevEquiv k)) = if C[k.val] ∈ W then 1 else 0 := fun k ↦ by
      let j := (k.val + 1) % C.length; let p := (k.val + C.length - 1) % C.length
      have hp1 : (p + 1) % C.length = k.val := predMod_add_one' hpos k.isLt
      have hfwd : (C[k.val], C[j]'(Nat.mod_lt _ hpos)) ∈ SimpleGraph.cycleOrderedPairs C :=
        ⟨k.val, k.isLt, rfl⟩
      have hbwd : (C[p]'(Nat.mod_lt _ hpos), C[k.val]) ∈ SimpleGraph.cycleOrderedPairs C :=
        ⟨p, Nat.mod_lt _ hpos, Prod.ext rfl (by simp only [hp1])⟩
      let df : G.Dart := ⟨(C[k.val], C[j]'(Nat.mod_lt _ hpos)),
        SimpleGraph.cycleEdgeSet_subset_edgeSet hC.1 hC.2.1 hC.2.2 ⟨_, hfwd, rfl⟩⟩
      let db : G.Dart := ⟨(C[k.val], C[p]'(Nat.mod_lt _ hpos)),
        (SimpleGraph.cycleEdgeSet_subset_edgeSet hC.1 hC.2.1 hC.2.2 ⟨_, hbwd, rfl⟩).symm⟩
      have hdf_ne : df ≠ db := fun heq ↦ by
        have hjp : C[j]'(Nat.mod_lt _ hpos) = C[p]'(Nat.mod_lt _ hpos) :=
          congrArg (fun d : G.Dart ↦ d.snd) heq
        exact SimpleGraph.not_mem_cycleOrderedPairs_swap hC.2.1 hC.2.2 hfwd (hjp ▸ hbwd)
      have hdb_e : fEdge (prevEquiv k) = db.edge := by
        change s(C[p]'(Nat.mod_lt _ hpos), C[(p + 1) % C.length]'(Nat.mod_lt _ hpos)) = _
        simp only [hp1]; exact Sym2.eq_swap
      have hrot3 : R.rot (R.rot (R.rot df)) = df := by
        simpa [pow_succ', Equiv.Perm.mul_apply] using (outgoingDarts_cubic_orbit hcub R df).2.2.2.1
      have hd2_s : faceOf R (R.rot (R.rot df)).symm = faceOf R df := by
        rw [← faceOf_rot_eq_symm, hrot3]
      have hdb_out : db ∈ ({df, R.rot df, R.rot (R.rot df)} : Set G.Dart) := by
        rw [← outgoingDarts_eq_of_cubic hcub R (d := df) rfl]; rfl
      have hiff_bd : ∀ x y : ZMod 3, ((x ≠ 0) ↔ ¬(y ≠ 0)) ↔ ((x == 0) != (y == 0)) = true := by
        decide
      have h01 : ((cFull f_out c (faceOf R df) == 0) !=
          (cFull f_out c (faceOf R (R.rot df)) == 0)) = true := by
        rw [← hiff_bd, faceOf_rot_eq_symm]
        exact (dart_mem_bdryEdges_iff R 𝒟 df).mp (hC_bd ⟨_, hfwd, rfl⟩)
      have hdb_bd : db.edge ∈ bdryEdges R 𝒟 :=
        hC_bd ((SimpleGraph.dart_edge_mem_cycleEdgeSet_iff db).mpr (Or.inr hbwd))
      change eSign (fEdge k) + eSign (fEdge (prevEquiv k)) =
        if edgeSetDeg G (signChangeEdges R f_out c) C[k.val] = 1 then 1 else 0
      rw [show fEdge k = df.edge from rfl, hdb_e,
        signChangeEdges_deg_cubic hcub R f_out c (d₀ := df) rfl,
        hd_eSign df, ← faceOf_rot_eq_symm R df]
      rcases hdb_out with hdb_eq | hdb_eq | hdb_eq
      · exact (hdf_ne hdb_eq.symm).elim
      · rw [hdb_eq, hd_eSign (R.rot df), ← faceOf_rot_eq_symm R (R.rot df)]
        have h12 : ((cFull f_out c (faceOf R (R.rot df)) == 0) !=
            (cFull f_out c (faceOf R (R.rot (R.rot df))) == 0)) = true := by
          rw [← hiff_bd, faceOf_rot_eq_symm R (R.rot df)]
          exact (dart_mem_bdryEdges_iff R 𝒟 (R.rot df)).mp (hdb_eq ▸ hdb_bd)
        exact cubic_zmod3_props.2.2.2.2.2.2.2.2.1 _ _ _ h01 h12
      · rw [hdb_eq, hd_eSign (R.rot (R.rot df)), hd2_s]
        have h20 : ((cFull f_out c (faceOf R (R.rot (R.rot df))) == 0) !=
            (cFull f_out c (faceOf R df) == 0)) = true := by
          rw [← hiff_bd, ← hd2_s]
          exact (dart_mem_bdryEdges_iff R 𝒟 (R.rot (R.rot df))).mp (hdb_eq ▸ hdb_bd)
        exact cubic_zmod3_props.2.2.2.2.2.2.2.2.2 _ _ _ h01 h20
    let S_idx := Finset.univ.filter fun k : Fin C.length ↦ C[k.val] ∈ W
    have hcard_z2 : ((S_idx.card : ℕ) : ZMod 2) = 0 := by
      have hsum : (∑ k : Fin C.length, if C[k.val] ∈ W then (1 : ZMod 2) else 0) = 0 := by
        simp_rw [← hvert_step, Finset.sum_add_distrib]
        rw [Equiv.sum_comp prevEquiv (fun k ↦ eSign (fEdge k))]
        exact (by decide : ∀ x : ZMod 2, x + x = 0) _
      rw [← hsum]; simp [S_idx, Finset.sum_boole]
    have hcard_eq : S_idx.card = (W ∩ {v : V | v ∈ C}).ncard := by
      rw [← Set.ncard_coe_finset S_idx]
      refine Set.ncard_congr (fun (k : Fin C.length) _ ↦ C[k.val])
        (fun k hk ↦ ⟨(mem_filter.mp hk).2, List.getElem_mem k.isLt⟩)
        (fun _ _ _ _ h ↦ Fin.ext (hC.2.1.getElem_inj_iff.mp h)) fun v ⟨hvW, hvC⟩ ↦ ?_
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hvC
      exact ⟨⟨k, hk⟩, mem_filter.mpr ⟨mem_univ _, hvW⟩, rfl⟩
    rw [← hcard_eq]; exact ZMod.natCast_eq_zero_iff_even.mp hcard_z2
  have hp_int_dom : ∀ j : Fin numP, ∀ v ∈ (pW j).support.tail.dropLast,
      v ∈ cycleInternalVerts R f_out (B s₀) \
        ⋃ i : Fin numH, ({u : V | u ∈ holeCyc i} ∪ cycleInternalVerts R f_out (holeCyc i)) := by
    intro j v hv_int
    obtain ⟨w, hvw⟩ := (G.degree_pos_iff_exists_adj v).mp (by rw [hcub.degree_eq v]; decide)
    let d₀ : G.Dart := ⟨(v, w), hvw⟩
    have hsc2 : scDeg3 (cFull f_out c (faceOf R d₀)) (cFull f_out c (faceOf R (R.rot d₀)))
        (cFull f_out c (faceOf R (R.rot (R.rot d₀)))) = 2 :=
      (signChangeEdges_deg_cubic hcub R f_out c (d₀ := d₀) rfl).symm.trans (hp_int j v hv_int)
    obtain ⟨hn0, hn1, hn2, _⟩ := cubic_zmod3_props.2.2.2.1 _ _ _ hsc2
    have hbd0 : edgeSetDeg G (bdryEdges R 𝒟) v = 0 := by
      rw [bdryEdges_deg_cubic hcub R f_out c (d₀ := d₀) rfl, cubic_zmod3_props.2.2.1]
      exact Or.inr ⟨hn0, hn1, hn2⟩
    have hv_not_bd : v ∉ {u : V | u ∈ B s₀} ∪ ⋃ i : Fin numH, {u : V | u ∈ holeCyc i} :=
      fun hm ↦ by have := (hbd_verts v).mpr hm; omega
    have hd₀_D : faceOf R d₀ ∈ 𝒟 := hn0
    rw [hD_eq_faceBody] at hd₀_D; obtain ⟨hd₀_in0, hd₀_noh⟩ := hd₀_D
    refine ⟨(mem_cycleInternalVerts_iff_faceOf_mem hR f_out (hB_cyc s₀)
      (fun h0 ↦ hv_not_bd (Or.inl h0)) (d := d₀) rfl).mpr hd₀_in0, ?_⟩
    rw [Set.mem_iUnion]; rintro ⟨i, hvi | hvi_in⟩
    · exact hv_not_bd (Or.inr (Set.mem_iUnion.mpr ⟨i, hvi⟩))
    · exact hd₀_noh (Set.mem_iUnion.mpr ⟨i,
        (mem_cycleInternalVerts_iff_faceOf_mem hR f_out (hB_cyc _) hvi_in.2
          (d := d₀) rfl).mp hvi_in⟩)
  have hp_dart_D : ∀ (j : Fin numP) (d : G.Dart), d ∈ (pW j).darts →
      faceOf R d ∈ cycleInternalFaces R f_out (B s₀) \
        ⋃ i : Fin numH, cycleInternalFaces R f_out (holeCyc i) ∧
      faceOf R d.symm ∈ cycleInternalFaces R f_out (B s₀) \
        ⋃ i : Fin numH, cycleInternalFaces R f_out (holeCyc i) := by
    intro j d hd
    have hsc_d := (dart_mem_signChangeEdges_iff R f_out c d).mp (hsc_iUnion ▸ Set.mem_iUnion.mpr
      ⟨j, by rw [Walk.edges_eq_map_darts]; exact List.mem_map_of_mem hd⟩)
    rw [← hD_eq_faceBody]
    simp only [isSignChange, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hsc_d
    rcases hsc_d with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      exact ⟨by dsimp [𝒟]; rw [h1]; decide, by dsimp [𝒟]; rw [h2]; decide⟩
  let Z : ZebraStruct R f_out :=
    { outerCycle := B s₀, isSimpleCycle_outer := hB_cyc s₀, numHoles := numH, holeCycle := holeCyc
      isSimpleCycle_hole := fun i ↦ hB_cyc (s₀.succAbove i), hole_subset_internal := hhole_sub_outer
      pairwise_disjoint_holes := hhole_disj, chosenVerts := W, chosenVerts_subset := hW_sub
      even_chosen_outer := heven_on_bdry_cycle (hB_cyc s₀)
        (hbd_iUnion ▸ Set.subset_iUnion (fun s ↦ SimpleGraph.cycleEdgeSet (B s)) s₀)
      even_chosen_hole := fun i ↦ heven_on_bdry_cycle (hB_cyc _)
        (hbd_iUnion ▸ Set.subset_iUnion (fun s ↦ SimpleGraph.cycleEdgeSet (B s)) (s₀.succAbove i))
      numPaths := numP, pathStart := pS, pathEnd := pE, pathWalk := pW, isPath_pathWalk := hp_path
      pathStart_ne_pathEnd := hp_ne, chosenVerts_eq_endpoints := hp_W
      pairwise_disjoint_paths := hp_disj, path_internal_subset := hp_int_dom
      path_dart_mem_faceBody := hp_dart_D }
  refine ⟨Z, hD_eq_faceBody.symm, ?_⟩
  ext v; rw [mem_mainSLECombSupport_iff]
  obtain ⟨w, hvw⟩ := (G.degree_pos_iff_exists_adj v).mp (by rw [hcub.degree_eq v]; decide)
  let d₀ : G.Dart := ⟨(v, w), hvw⟩
  rw [mainSLEComb_three_faces h2 hcub hR f_out c (d := d₀) rfl]
  let x₀ := cFull f_out c (faceOf R d₀); let x₁ := cFull f_out c (faceOf R (R.rot d₀))
  let x₂ := cFull f_out c (faceOf R (R.rot (R.rot d₀)))
  change v ∈ Z.zebraSet ↔ x₀ + x₁ + x₂ ≠ 0
  have hsc_v : edgeSetDeg G (signChangeEdges R f_out c) v = scDeg3 x₀ x₁ x₂ :=
    signChangeEdges_deg_cubic hcub R f_out c (d₀ := d₀) rfl
  have hbd_v : edgeSetDeg G (bdryEdges R 𝒟) v = bdDeg3 x₀ x₁ x₂ :=
    bdryEdges_deg_cubic hcub R f_out c (d₀ := d₀) rfl
  have hv_path : (∃ j : Fin numP, v ∈ (pW j).support) ↔ 0 < scDeg3 x₀ x₁ x₂ := by
    rw [← hsc_v, edgeSetDeg_pos_iff]; constructor
    · rintro ⟨j, hvj⟩
      obtain ⟨z, hz_e⟩ :=
        walk_mem_support_exists_edge (pW j) (walk_length_pos_of_ne' (pW j) (hp_ne j)) hvj
      have hz_sc : s(v, z) ∈ signChangeEdges R f_out c := hsc_iUnion ▸ Set.mem_iUnion.mpr ⟨j, hz_e⟩
      exact ⟨z, hz_sc.1, hz_sc⟩
    · rintro ⟨z, _, hz_sc⟩; rw [hsc_iUnion, Set.mem_iUnion] at hz_sc; obtain ⟨j, hzj⟩ := hz_sc
      exact ⟨j, walk_mem_support_of_mem_edges (pW j) hzj⟩
  rcases cubic_zmod3_props.2.1 x₀ x₁ x₂ with hbd0 | hbd2
  · have hv_not_cyc : v ∉ {u : V | u ∈ B s₀} ∪ ⋃ i : Fin numH, {u : V | u ∈ holeCyc i} := by
      rw [← hbd_verts v, hbd_v]; omega
    rcases (cubic_zmod3_props.2.2.1 x₀ x₁ x₂).mp hbd0 with ⟨hz0, hz1, hz2⟩ | ⟨hn0, hn1, hn2⟩
    · have hsc0 : scDeg3 x₀ x₁ x₂ = 0 := by simp [scDeg3, isSignChange, hz0, hz1, hz2]
      have hv_notZ : v ∉ Z.zebraSet := by
        rintro ⟨hcyc | hp_mem, _⟩
        · exact hv_not_cyc hcyc
        · rw [Set.mem_iUnion] at hp_mem
          have hpos : 0 < scDeg3 x₀ x₁ x₂ := hv_path.mp hp_mem; omega
      simp [hv_notZ, hz0, hz1, hz2]
    · obtain ⟨hsc02, hsum_iff⟩ := cubic_zmod3_props.2.2.2.2.2.2.1 x₀ x₁ x₂ hn0 hn1 hn2
      rw [hsum_iff]; refine ⟨?_, fun hsc2 ↦ ⟨Or.inr ?_,
        by change edgeSetDeg G _ v ≠ 1; rw [hsc_v]; omega⟩⟩
      · rintro ⟨hcyc | hp_mem, _⟩
        · exact (hv_not_cyc hcyc).elim
        · rw [Set.mem_iUnion] at hp_mem
          have hpos : 0 < scDeg3 x₀ x₁ x₂ := hv_path.mp hp_mem; omega
      · obtain ⟨j, hj⟩ := hv_path.mpr (by omega : 0 < scDeg3 x₀ x₁ x₂)
        exact Set.mem_iUnion.mpr ⟨j, hj⟩
  · have hv_cyc : v ∈ {u : V | u ∈ B s₀} ∪ ⋃ i : Fin numH, {u : V | u ∈ holeCyc i} := by
      rw [← hbd_verts v, hbd_v]; exact hbd2
    obtain ⟨hsc_le1, hsum_iff⟩ := cubic_zmod3_props.2.2.2.2.2.2.2.1 x₀ x₁ x₂ hbd2
    rw [hsum_iff]; refine ⟨fun ⟨_, hv_notW⟩ ↦ ?_, fun hsc0 ↦ ⟨Or.inl hv_cyc, ?_⟩⟩
    · change edgeSetDeg G _ v ≠ 1 at hv_notW; rw [hsc_v] at hv_notW; omega
    · change edgeSetDeg G _ v ≠ 1; rw [hsc_v]; omega

/-- In a finite cubic graph, any two simple cycles contained in `signChangeEdges R f_out c` are
either vertex-disjoint or have the same vertex set (and same edge set). -/
lemma signChangeEdges_cycles_disjoint_or_eq [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcub : G.IsRegularOfDegree 3) (R : G.RotationScheme) (f_out : Face R)
    (c : InternalFace R f_out → ZMod 3) {C₁ C₂ : List V} (hC₁ : IsSimpleCycle G C₁)
    (hC₂ : IsSimpleCycle G C₂) (hsub₁ : SimpleGraph.cycleEdgeSet C₁ ⊆ signChangeEdges R f_out c)
    (hsub₂ : SimpleGraph.cycleEdgeSet C₂ ⊆ signChangeEdges R f_out c) :
    Disjoint {v : V | v ∈ C₁} {v : V | v ∈ C₂} ∨
      SimpleGraph.cycleEdgeSet C₁ = SimpleGraph.cycleEdgeSet C₂ := by
  classical
  have hsc_sub : signChangeEdges R f_out c ⊆ G.edgeSet := fun _ h ↦ h.1
  let H := edgeSubgraph G (signChangeEdges R f_out c)
  have hH_deg : ∀ v : V, H.degree v ≤ 2 := fun v ↦ by
    rw [edgeSubgraph_degree_eq G (signChangeEdges R f_out c) v]
    obtain ⟨w, hvw⟩ := (G.degree_pos_iff_exists_adj v).mp (by rw [hcub.degree_eq v]; decide)
    rw [signChangeEdges_deg_cubic hcub R f_out c (d₀ := ⟨(v, w), hvw⟩) rfl]
    exact cubic_zmod3_props.1 _ _ _
  have hC₁_H : IsSimpleCycle H C₁ := (isSimpleCycle_edgeSubgraph_iff hsc_sub).mpr ⟨hC₁, hsub₁⟩
  have hC₂_H : IsSimpleCycle H C₂ := (isSimpleCycle_edgeSubgraph_iff hsc_sub).mpr ⟨hC₂, hsub₂⟩
  have hnb_eq : ∀ {C : List V} (hC : IsSimpleCycle H C) {v : V} (hv : v ∈ C),
      ∀ w, H.Adj v w → s(v, w) ∈ SimpleGraph.cycleEdgeSet C := by
    intro C hC v hv w hvw
    obtain ⟨df, db, hff, hfb, hfwd, hbwd, hne⟩ := exists_fwd_bwd_dart_of_simpleCycle hC hv
    have hs_ne : df.snd ≠ db.snd := fun h ↦ hne (Dart.ext _ _ (Prod.ext (hff.trans hfb.symm) h))
    have hsub : ({df.snd, db.snd} : Finset V) ⊆ H.neighborFinset v := fun z hz ↦ by
      rcases mem_insert.mp hz with rfl | hz2
      · exact (H.mem_neighborFinset v df.snd).mpr (hff ▸ df.adj)
      · rw [mem_singleton.mp hz2]; exact (H.mem_neighborFinset v db.snd).mpr (hfb ▸ db.adj)
    have heq : ({df.snd, db.snd} : Finset V) = H.neighborFinset v :=
      eq_of_subset_of_card_le hsub (by
        rw [H.card_neighborFinset_eq_degree, card_pair hs_ne]; exact hH_deg v)
    rcases mem_insert.mp (heq.symm ▸ (H.mem_neighborFinset v w).mpr hvw) with rfl | hw2
    · exact hff ▸ ⟨_, hfwd, rfl⟩
    · rw [mem_singleton.mp hw2]
      exact hfb ▸ (SimpleGraph.dart_edge_mem_cycleEdgeSet_iff db).mpr (Or.inr hbwd)
  by_cases hdisj : Disjoint {v : V | v ∈ C₁} {v : V | v ∈ C₂}
  · exact Or.inl hdisj
  · right
    rw [Set.not_disjoint_iff] at hdisj; obtain ⟨v₀, hv₀1, hv₀2⟩ := hdisj
    have hsub_of_mem : ∀ {A B : List V}, IsSimpleCycle H A → IsSimpleCycle H B →
        v₀ ∈ A → v₀ ∈ B → ∀ x ∈ A, x ∈ B ∧ ∀ e ∈ SimpleGraph.cycleEdgeSet A,
          e ∈ SimpleGraph.cycleEdgeSet B := by
      intro A B hA hB hvA hvB
      have hreach : ∀ x ∈ A, x ∈ B := by
        intro x hxA
        obtain ⟨i₀, hi₀, hv0_eq⟩ := List.mem_iff_getElem.mp hvA
        obtain ⟨ix, hix, hx_eq⟩ := List.mem_iff_getElem.mp hxA
        have hpos : 0 < A.length := by have := hA.2.2; omega
        have hstep : ∀ (k : ℕ), A[(i₀ + k) % A.length]'(Nat.mod_lt _ hpos) ∈ B := by
          intro k; induction k with
          | zero => simpa [Nat.mod_eq_of_lt hi₀, hv0_eq] using hvB
          | succ k ih =>
            let a := (i₀ + k) % A.length
            have ha : a < A.length := Nat.mod_lt _ hpos
            have ha1 : (a + 1) % A.length = (i₀ + (k + 1)) % A.length := by
              rw [← add_assoc, Nat.mod_add_mod]
            have hp : (A[a]'ha, A[(i₀ + (k + 1)) % A.length]'(Nat.mod_lt _ hpos)) ∈
                SimpleGraph.cycleOrderedPairs A := ⟨a, ha, Prod.ext rfl (by simp only [ha1])⟩
            have hadj : H.Adj (A[a]'ha) (A[(i₀ + (k + 1)) % A.length]'(Nat.mod_lt _ hpos)) :=
              SimpleGraph.cycleEdgeSet_subset_edgeSet hA.1 hA.2.1 hA.2.2 ⟨_, hp, rfl⟩
            exact (SimpleGraph.mem_of_mem_cycleEdgeSet (hnb_eq hB ih _ hadj)).2
        have hmod : (i₀ + (ix + A.length - i₀)) % A.length = ix := by
          rw [show i₀ + (ix + A.length - i₀) = ix + A.length by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt hix]
        have := hstep (ix + A.length - i₀); simp only [hmod, hx_eq] at this; exact this
      intro x hxA; refine ⟨hreach x hxA, fun e he ↦ ?_⟩
      induction e using Sym2.ind with
      | _ u w =>
        have huA := (SimpleGraph.mem_of_mem_cycleEdgeSet he).1
        have hadj : H.Adj u w := SimpleGraph.cycleEdgeSet_subset_edgeSet hA.1 hA.2.1 hA.2.2 he
        exact hnb_eq hB (hreach u huA) w hadj
    exact Set.Subset.antisymm (hsub_of_mem hC₁_H hC₂_H hv₀1 hv₀2 v₀ hv₀1).2
      (hsub_of_mem hC₂_H hC₁_H hv₀2 hv₀1 v₀ hv₀2).2

end AcyclicComponentToZebra

end Papers.arxiv_2411_15992
