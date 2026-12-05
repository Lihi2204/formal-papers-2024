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

public import Papers.arxiv_2411_15992.Defs
public import PaperLib.Combinatorics.GraphMinor.PlanarClosedWalk.PlanarJordan

/-!
# Zebra Structures, Jordan Internal Domains, Support Construction, and Empty-Zebra Bipartiteness

This module formalizes E. Yu. Lerner's notion of zebras, zebra bodies, Jordan internal face and
vertex domains of simple cycles, the realization of every zebra as the support of a nonzero
equation combination of the main SLE, and the empty-zebra bipartiteness criterion
(`arXiv:2411.15992v1`) under standard Lean axioms.

## Main declarations

- Simple cycles and Jordan internal domains: `IsSimpleCycle`, `isCycleSide_unique`,
  `cycleDartSide`, `cycleFaceSide`, `cycleInternalFaces`, `cycleInternalVerts`,
  `cycleInternalFaces_subset_of_verts_subset`, `union_cycleInternalVerts_subset_of_verts_subset`,
  `disjoint_cycleInternalFaces_of_disjoint_verts`.
- Zebra structures and bodies: `ZebraStruct`, `ZebraStruct.zebraSet`, `ZebraStruct.zebraBody`,
  `ZebraStruct.zebraFaceBody`, `IsZebra`, `ZebraStruct.ncard_chosenVerts`,
  `ZebraStruct.zebraSet_subset_zebraBody`, `ZebraStruct.zebraBody_eq_biUnion_faceVertSet`,
  `ZebraStruct.zebraFaceBody_nonempty`.
- Main-SLE support realization and empty-zebra bipartiteness:
  `exists_nonzero_comb_of_zebraStruct`, `isMainSLESupport_of_isZebra`,
  `isBipartite_of_mainSLECombSupport_eq_empty`, `isBipartite_of_isZebra_empty`.

## Source correspondence

- Section 1 (`main.tex`, lines 70–87): `F_in(C)`, `V_in(C)`,
  zebras, zebra bodies, and empty-zebra bipartiteness (`lem:zebra1`).
- Section 2.2 (`main.tex`, lines 210–231): face-body 2-coloring and
  four-category support verification (`lem:zebra_why` converse).
- Section 2.3 (`main.tex`, lines 233–245): proof of empty-zebra
  bipartiteness (`lem:zebra1`) and zero-support dual 3-coloring.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_15992

open Finset Function SimpleGraph

/-! ### 1. Simple Cycles and Jordan Internal Domains -/

section CycleDomains
variable {V : Type*}
/-- A list of vertices `C` is a simple cycle in `G` if it is a duplicate-free closed sequential
walk of length at least `3`. -/
@[expose] def IsSimpleCycle (G : SimpleGraph V) (C : List V) : Prop :=
  G.IsClosedSeqWalk C ∧ C.Nodup ∧ 3 ≤ C.length

/-- Definitional unfolding of `IsSimpleCycle`. -/
lemma isSimpleCycle_def (G : SimpleGraph V) (C : List V) :
    IsSimpleCycle G C ↔ G.IsClosedSeqWalk C ∧ C.Nodup ∧ 3 ≤ C.length := Iff.rfl

@[simp, grind =] theorem isSimpleCycle_iff {G : SimpleGraph V} {C : List V} :
    IsSimpleCycle G C ↔ G.IsClosedSeqWalk C ∧ C.Nodup ∧ 3 ≤ C.length := Iff.rfl
private lemma predMod_add_one {n i : ℕ} (hn : 0 < n) (hi : i < n) :
    ((i + n - 1) % n + 1) % n = i := by
  by_cases h0 : i = 0
  · subst h0; have h1 : (n - 1) % n = n - 1 := Nat.mod_eq_of_lt (by omega)
    rw [zero_add, h1, Nat.sub_add_cancel hn, Nat.mod_self]
  · have h1 : (i + n - 1) % n = i - 1 := by
      rw [show i + n - 1 = (i - 1) + n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega : i - 1 < n)]
    rw [h1, Nat.sub_add_cancel (by omega : 1 ≤ i), Nat.mod_eq_of_lt hi]
private lemma zpow_perm_invariant {α β : Type*} (π : Equiv.Perm α) (f : α → β)
    (hf : ∀ x, f (π x) = f x) (z : ℤ) (x : α) : f ((π ^ z) x) = f x := by
  refine Int.induction_on z (fun _ ↦ by simp)
    (fun _ ih y ↦ by rw [add_comm, zpow_one_add, Equiv.Perm.mul_apply, hf, ih]) (fun n ih y ↦ ?_) x
  rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]
  have h := hf (π⁻¹ ((π ^ (-(n : ℤ))) y))
  rw [Equiv.Perm.inv_def, π.apply_symm_apply] at h; exact h.symm.trans (ih y)
private lemma dart_const_of_fst_of_symm {G : SimpleGraph V} (hconn : G.Connected) {α : Type*}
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
private lemma exists_fwd_bwd_dart_of_mem_simpleCycle {G : SimpleGraph V} {C : List V}
    (hC : IsSimpleCycle G C) {v : V} (hv : v ∈ C) :
    ∃ d_fwd d_bwd : G.Dart, d_fwd.fst = v ∧ d_bwd.fst = v ∧
      d_fwd.toProd ∈ SimpleGraph.cycleOrderedPairs C ∧
      d_bwd.symm.toProd ∈ SimpleGraph.cycleOrderedPairs C ∧ d_fwd ≠ d_bwd := by
  obtain ⟨hcl, hnd, hlen⟩ := hC; obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
  have hpos : 0 < C.length := by omega
  let j := (i + 1) % C.length; let k := (i + C.length - 1) % C.length
  have hj : j < C.length := Nat.mod_lt _ hpos; have hk : k < C.length := Nat.mod_lt _ hpos
  have hk1 : (k + 1) % C.length = i := predMod_add_one hpos hi
  have hfwd : (C[i], C[j]) ∈ SimpleGraph.cycleOrderedPairs C := ⟨i, hi, rfl⟩
  have hbwd : (C[k], C[i]) ∈ SimpleGraph.cycleOrderedPairs C :=
    ⟨k, hk, Prod.ext rfl (by simp only [hk1])⟩
  have hadj_f := SimpleGraph.cycleEdgeSet_subset_edgeSet hcl hnd hlen ⟨_, hfwd, rfl⟩
  have hadj_b := (SimpleGraph.cycleEdgeSet_subset_edgeSet hcl hnd hlen ⟨_, hbwd, rfl⟩).symm
  refine ⟨⟨(C[i], C[j]), hadj_f⟩, ⟨(C[i], C[k]), hadj_b⟩, rfl, rfl, hfwd, hbwd, fun heq ↦ ?_⟩
  have hjk : C[j] = C[k] := congrArg (fun d : G.Dart ↦ d.snd) heq
  exact SimpleGraph.not_mem_cycleOrderedPairs_swap hnd hlen hfwd (hjk ▸ hbwd)

/-- Uniqueness of the Jordan side coloring of a simple cycle `C` on a connected graph `G`. -/
theorem isCycleSide_unique {G : SimpleGraph V} (hconn : G.Connected) {R : G.RotationScheme}
    {C : List V} (hC : IsSimpleCycle G C) {χ₁ χ₂ : G.Dart → Bool}
    (h₁ : SimpleGraph.IsCycleSide R C χ₁) (h₂ : SimpleGraph.IsCycleSide R C χ₂) : χ₁ = χ₂ := by
  let eqSide : G.Dart → Bool := fun d ↦ (χ₁ d == χ₂ d)
  have heq_symm : ∀ d : G.Dart, eqSide d.symm = eqSide d := fun d ↦ by
    dsimp only [eqSide]; by_cases he : d.edge ∈ SimpleGraph.cycleEdgeSet C
    · rw [h₁.2.2.1 d he, h₂.2.2.1 d he]; cases χ₁ d <;> cases χ₂ d <;> rfl
    · rw [h₁.2.1 d he, h₂.2.1 d he]
  have heq_rot : ∀ d : G.Dart, eqSide (R.rot d) = eqSide d := fun d ↦ by
    change (χ₁ (R.facePerm d.symm) == χ₂ (R.facePerm d.symm)) = eqSide d; rw [h₁.1, h₂.1]
    exact heq_symm d
  have heq_fst : ∀ d₁ d₂ : G.Dart, d₁.fst = d₂.fst → eqSide d₁ = eqSide d₂ := fun d₁ d₂ hfst ↦ by
    obtain ⟨z, rfl⟩ := R.sameCycle_of_fst_eq hfst
    exact (zpow_perm_invariant R.rot eqSide heq_rot z d₁).symm
  obtain ⟨d₀, _, _, _, hfwd₀, _, _⟩ := exists_fwd_bwd_dart_of_mem_simpleCycle hC
    (List.getElem_mem (by have := hC.2.2; omega : 0 < C.length))
  have hd₀ : eqSide d₀ = true := by
    dsimp only [eqSide]; rw [h₁.2.2.2 d₀ hfwd₀, h₂.2.2.2 d₀ hfwd₀]; rfl
  funext d
  exact beq_iff_eq.mp ((dart_const_of_fst_of_symm hconn eqSide heq_fst heq_symm d d₀).trans hd₀)

/-- Totalized Jordan side coloring on darts of `(G, R)` associated with a vertex list `C`. -/
noncomputable def cycleDartSide {G : SimpleGraph V} (R : G.RotationScheme) (C : List V) :
    G.Dart → Bool := by
  classical
  exact if h : ∃ χ : G.Dart → Bool, SimpleGraph.IsCycleSide R C χ then Classical.choose h
    else fun _ ↦ false

/-- `cycleDartSide R C` is invariant under `R.facePerm` for every `R` and `C`. -/
theorem cycleDartSide_facePerm {G : SimpleGraph V} (R : G.RotationScheme)
    (C : List V) (d : G.Dart) :
    cycleDartSide R C (R.facePerm d) = cycleDartSide R C d := by
  unfold cycleDartSide; split_ifs with h
  · exact (Classical.choose_spec h).1 d
  · rfl

/-- Jordan side coloring descended to faces `Face R` of `R`. -/
@[expose] noncomputable def cycleFaceSide {G : SimpleGraph V} (R : G.RotationScheme)
    (C : List V) : Face R → Bool :=
  Quotient.lift (cycleDartSide R C) fun d₁ _ ⟨z, hz⟩ ↦ by
    exact hz ▸ (zpow_perm_invariant R.facePerm (cycleDartSide R C)
      (cycleDartSide_facePerm R C) z d₁).symm

@[simp] theorem cycleFaceSide_faceOf {G : SimpleGraph V} (R : G.RotationScheme) (C : List V)
    (d : G.Dart) : cycleFaceSide R C (faceOf R d) = cycleDartSide R C d := by
  unfold cycleFaceSide; rw [faceOf_def]; rfl

/-- On a finite planar map `(G, R)`, `cycleDartSide R C` is a valid Jordan side coloring of any
simple cycle `C`. -/
theorem isCycleSide_cycleDartSide [Finite V] {G : SimpleGraph V} {R : G.RotationScheme}
    (hR : G.IsPlanarMap R) {C : List V} (hC : IsSimpleCycle G C) :
    SimpleGraph.IsCycleSide R C (cycleDartSide R C) := by
  have hex := hR.exists_cycle_side hC.1 hC.2.1 hC.2.2
  unfold cycleDartSide; rw [dite_eq_left_of_eq_true (eq_true hex)]; exact Classical.choose_spec hex

/-- Any Jordan side coloring of a simple cycle `C` on connected `G` equals `cycleDartSide R C`. -/
theorem cycleDartSide_eq_of_isCycleSide {G : SimpleGraph V} (hconn : G.Connected)
    {R : G.RotationScheme} {C : List V} (hC : IsSimpleCycle G C) {χ : G.Dart → Bool}
    (hχ : SimpleGraph.IsCycleSide R C χ) : cycleDartSide R C = χ := by
  have hex : ∃ φ : G.Dart → Bool, SimpleGraph.IsCycleSide R C φ := ⟨χ, hχ⟩
  refine isCycleSide_unique hconn hC ?_ hχ
  unfold cycleDartSide; rw [dite_eq_left_of_eq_true (eq_true hex)]; exact Classical.choose_spec hex

/-- The set `F_in(C)` of faces strictly inside the Jordan domain of `C` opposite to `f_out`. -/
@[expose] def cycleInternalFaces {G : SimpleGraph V} (R : G.RotationScheme) (f_out : Face R)
    (C : List V) : Set (Face R) := {f : Face R | cycleFaceSide R C f ≠ cycleFaceSide R C f_out}

/-- The set `V_in(C)` of vertices strictly inside the Jordan domain of `C` opposite to `f_out`. -/
@[expose] def cycleInternalVerts {G : SimpleGraph V} (R : G.RotationScheme) (f_out : Face R)
    (C : List V) : Set V := (⋃ f ∈ cycleInternalFaces R f_out C, faceVertSet R f) \ {v : V | v ∈ C}

@[simp] theorem notMem_cycleInternalFaces_self {G : SimpleGraph V} (R : G.RotationScheme)
    (f_out : Face R) (C : List V) : f_out ∉ cycleInternalFaces R f_out C := by
  simp [cycleInternalFaces]

/-- Every vertex of a simple cycle `C` in a finite planar map belongs to both an internal face and
an external face of `C` relative to `f_out`. -/
theorem exists_dart_internal_and_external_of_mem_cycle [Finite V] {G : SimpleGraph V}
    {R : G.RotationScheme} (hR : G.IsPlanarMap R) (f_out : Face R) {C : List V}
    (hC : IsSimpleCycle G C) {v : V} (hv : v ∈ C) :
    (∃ d : G.Dart, d.fst = v ∧ faceOf R d ∈ cycleInternalFaces R f_out C) ∧
      (∃ d : G.Dart, d.fst = v ∧ faceOf R d ∉ cycleInternalFaces R f_out C) := by
  have hχ := isCycleSide_cycleDartSide hR hC
  obtain ⟨df, db, hff, hfb, hfwd, hbwd, _⟩ := exists_fwd_bwd_dart_of_mem_simpleCycle hC hv
  have hdf_col := hχ.2.2.2 df hfwd; have hdb_col := hχ.eq_false_of_bwd hbwd
  cases hout : cycleFaceSide R C f_out
  · exact ⟨⟨df, hff, by simp [cycleInternalFaces, hdf_col, hout]⟩,
      ⟨db, hfb, by simp [cycleInternalFaces, hdb_col, hout]⟩⟩
  · exact ⟨⟨db, hfb, by simp [cycleInternalFaces, hdb_col, hout]⟩,
      ⟨df, hff, by simp [cycleInternalFaces, hdf_col, hout]⟩⟩

/-- For any simple cycle `C` in a finite planar map, `{v | v ∈ C} ∪ cycleInternalVerts R f_out C`
equals the union of `faceVertSet R f` over `f ∈ cycleInternalFaces R f_out C`. -/
theorem cycle_union_cycleInternalVerts_eq_biUnion [Finite V] {G : SimpleGraph V}
    {R : G.RotationScheme} (hR : G.IsPlanarMap R) (f_out : Face R) {C : List V}
    (hC : IsSimpleCycle G C) : {v : V | v ∈ C} ∪ cycleInternalVerts R f_out C =
      ⋃ f ∈ cycleInternalFaces R f_out C, faceVertSet R f := by
  refine Set.union_sdiff_cancel fun v hv ↦ ?_
  obtain ⟨⟨d, hfst, hface⟩, _⟩ := exists_dart_internal_and_external_of_mem_cycle hR f_out hC hv
  exact Set.mem_biUnion hface ⟨d, rfl, hfst⟩

/-- For a vertex `v ∉ C` and any outgoing dart `d` with `d.fst = v`, `v` belongs to
`cycleInternalVerts R f_out C` iff `faceOf R d` belongs to `cycleInternalFaces R f_out C`. -/
theorem mem_cycleInternalVerts_iff_faceOf_mem [Finite V] {G : SimpleGraph V} {R : G.RotationScheme}
    (hR : G.IsPlanarMap R) (f_out : Face R) {C : List V} (hC : IsSimpleCycle G C) {v : V}
    (hv : v ∉ C) {d : G.Dart} (hd : d.fst = v) :
    v ∈ cycleInternalVerts R f_out C ↔ faceOf R d ∈ cycleInternalFaces R f_out C := by
  have hχ := isCycleSide_cycleDartSide hR hC
  refine ⟨fun ⟨hU, _⟩ ↦ ?_, fun hface ↦ ⟨Set.mem_biUnion hface ⟨d, rfl, hd⟩, hv⟩⟩
  rw [Set.mem_iUnion₂] at hU; obtain ⟨_, hf_in, d', rfl, hfst'⟩ := hU
  simpa [cycleInternalFaces, hχ.eq_of_fst_eq_of_not_mem (hd.trans hfst'.symm) (hd ▸ hv)] using hf_in
private lemma exists_walk_hitting_set_first {G : SimpleGraph V} (S : Set V) {u z : V}
    (hu : u ∉ S) (hz : z ∈ S) (q : G.Walk u z) :
    ∃ (w : V) (p : G.Walk u w), w ∈ S ∧ ∀ x ∈ p.support.dropLast, x ∉ S := by
  induction q with
  | nil => exact (hu hz).elim
  | @cons u y _ huy r ih =>
    by_cases hy : y ∈ S
    · exact ⟨y, Walk.cons huy Walk.nil, hy, by simp [hu]⟩
    · obtain ⟨w, p', hw, hp'⟩ := ih hy hz; refine ⟨w, Walk.cons huy p', hw, fun x hx ↦ ?_⟩
      rw [Walk.support_cons, List.dropLast_cons_of_ne_nil (Walk.support_ne_nil p')] at hx
      exact (List.mem_cons.mp hx).elim (fun h ↦ h ▸ hu) (hp' x)

/-- Nested simple cycles have nested internal face domains: if `V(C₁) ⊆ V_in(C₀)`, then
`F_in(C₁) ⊆ F_in(C₀)`. -/
theorem cycleInternalFaces_subset_of_verts_subset [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) {R : G.RotationScheme} (hR : G.IsPlanarMap R) (f_out : Face R)
    {C₀ C₁ : List V} (hC₀ : IsSimpleCycle G C₀) (hC₁ : IsSimpleCycle G C₁)
    (hsub : {v : V | v ∈ C₁} ⊆ cycleInternalVerts R f_out C₀) :
    cycleInternalFaces R f_out C₁ ⊆ cycleInternalFaces R f_out C₀ := by
  have hχ₀ := isCycleSide_cycleDartSide hR hC₀; have hχ₁ := isCycleSide_cycleDartSide hR hC₁
  have hdisj : ∀ {v : V}, v ∈ C₀ → v ∉ C₁ := fun hv₀ hv₁ ↦ (hsub hv₁).2 hv₀
  have hv₀_mem : C₀[0]'(by have := hC₀.2.2; omega) ∈ C₀ := List.getElem_mem _
  obtain ⟨d_ref, _, hd_ref_fst, _, _, _, _⟩ := exists_fwd_bwd_dart_of_mem_simpleCycle hC₀ hv₀_mem
  let b₀ : Bool := cycleDartSide R C₁ d_ref
  have hC₀_const : ∀ (i : ℕ) (hi : i < C₀.length) (d : G.Dart),
      d.fst = C₀[i]'hi → cycleDartSide R C₁ d = b₀ := by
    intro i; induction i with
    | zero =>
      intro hi d hd; exact hχ₁.eq_of_fst_eq_of_not_mem (hd.trans hd_ref_fst.symm)
        (hd ▸ hdisj (List.getElem_mem hi))
    | succ i ih =>
      intro hi d hd; have hi' : i < C₀.length := by omega
      have hpair : (C₀[i]'hi', C₀[i + 1]'hi) ∈ SimpleGraph.cycleOrderedPairs C₀ :=
        ⟨i, hi', Prod.ext rfl (by simp only [Nat.mod_eq_of_lt hi])⟩
      let e : G.Dart := ⟨(C₀[i]'hi', C₀[i + 1]'hi),
        SimpleGraph.cycleEdgeSet_subset_edgeSet hC₀.1 hC₀.2.1 hC₀.2.2 ⟨_, hpair, rfl⟩⟩
      have he_notC₁ : e.edge ∉ SimpleGraph.cycleEdgeSet C₁ :=
        fun hm ↦ hdisj (List.getElem_mem hi') (SimpleGraph.mem_of_mem_cycleEdgeSet hm).1
      exact (hχ₁.eq_of_fst_eq_of_not_mem hd (hd ▸ hdisj (List.getElem_mem hi))).trans
        ((hχ₁.2.1 e he_notC₁).trans (ih hi' e rfl))
  have hC₀_dart : ∀ d : G.Dart, d.fst ∈ C₀ → cycleDartSide R C₁ d = b₀ := fun d hd ↦ by
    obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hd; exact hC₀_const i hi d heq.symm
  have hwalk : ∀ {u w' : V} (r : G.Walk u w'), w' ∈ C₀ → (∀ x ∈ r.support.dropLast, x ∉ C₀) →
      ∀ d' : G.Dart, d'.fst = u → u ∉ C₀ → faceOf R d' ∉ cycleInternalFaces R f_out C₀ →
      cycleDartSide R C₁ d' = b₀ := by
    intro u w' r; induction r with
    | nil => intro hw' _ _ _ hu_not _; exact (hu_not hw').elim
    | @cons u y _ huy s ihs =>
      intro hw' hdrop d' hd'_fst hu_not hd'_ext
      have hu_notC₁ : u ∉ C₁ := fun hu₁ ↦ hd'_ext
        ((mem_cycleInternalVerts_iff_faceOf_mem hR f_out hC₀ hu_not hd'_fst).mp (hsub hu₁))
      let e : G.Dart := ⟨(u, y), huy⟩
      have hd'e₁ := (hχ₁.eq_of_fst_eq_of_not_mem hd'_fst (hd'_fst ▸ hu_notC₁)).trans
        (hχ₁.2.1 e fun hm ↦ hu_notC₁ (SimpleGraph.mem_of_mem_cycleEdgeSet hm).1).symm
      have hes_ext : faceOf R e.symm ∉ cycleInternalFaces R f_out C₀ := fun hes_in ↦ hd'_ext (by
          have hd'e₀ := hχ₀.eq_of_fst_eq_of_not_mem (d₁ := e) (d₂ := d') hd'_fst.symm hu_not
          have he_s₀ := hχ₀.2.1 e fun hm ↦ hu_not (SimpleGraph.mem_of_mem_cycleEdgeSet hm).1
          simpa [cycleInternalFaces, he_s₀, hd'e₀] using hes_in)
      by_cases hy : y ∈ C₀
      · exact hd'e₁.trans (hC₀_dart e.symm hy)
      · exact hd'e₁.trans (ihs hw' (fun x hx ↦ hdrop x (by
          rw [Walk.support_cons, List.dropLast_cons_of_ne_nil (Walk.support_ne_nil s)]
          exact List.mem_cons_of_mem _ hx)) e.symm rfl hy hes_ext)
  have hext_const : ∀ f : Face R, f ∉ cycleInternalFaces R f_out C₀ →
      cycleFaceSide R C₁ f = b₀ := fun f hf_out ↦ by
    obtain ⟨d, rfl⟩ := faceOf_surjective R f; by_cases hdfst : d.fst ∈ C₀
    · exact hC₀_dart d hdfst
    · obtain ⟨q₀⟩ := hconn.preconnected d.fst (C₀[0]'(by have := hC₀.2.2; omega))
      obtain ⟨w, p, hw, hp_drop⟩ := exists_walk_hitting_set_first {v | v ∈ C₀} hdfst hv₀_mem q₀
      exact hwalk p hw hp_drop d rfl hdfst hf_out
  intro f hf₁; by_contra hf₀
  exact hf₁ ((hext_const f hf₀).trans
    (hext_const f_out (notMem_cycleInternalFaces_self R f_out C₀)).symm)

/-- Nested simple cycles have nested vertex domains: if `V(C₁) ⊆ V_in(C₀)`, then
`V(C₁) ∪ V_in(C₁) ⊆ V_in(C₀)`. -/
theorem union_cycleInternalVerts_subset_of_verts_subset [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) {R : G.RotationScheme} (hR : G.IsPlanarMap R) (f_out : Face R)
    {C₀ C₁ : List V} (hC₀ : IsSimpleCycle G C₀) (hC₁ : IsSimpleCycle G C₁)
    (hsub : {v : V | v ∈ C₁} ⊆ cycleInternalVerts R f_out C₀) :
    {v : V | v ∈ C₁} ∪ cycleInternalVerts R f_out C₁ ⊆ cycleInternalVerts R f_out C₀ := by
  have hF := cycleInternalFaces_subset_of_verts_subset hconn hR f_out hC₀ hC₁ hsub
  rintro v (hv₁ | hv_in₁)
  · exact hsub hv₁
  · have hv_U : v ∈ ⋃ f ∈ cycleInternalFaces R f_out C₀, faceVertSet R f := by
      have hU₁ := hv_in₁.1; rw [Set.mem_iUnion₂] at hU₁ ⊢; obtain ⟨f, hf, hv⟩ := hU₁
      exact ⟨f, hF hf, hv⟩
    refine ⟨hv_U, fun hv₀ ↦ ?_⟩
    obtain ⟨_, d, hd_fst, hd_ext₀⟩ :=
      exists_dart_internal_and_external_of_mem_cycle hR f_out hC₀ hv₀
    exact hd_ext₀ (hF ((mem_cycleInternalVerts_iff_faceOf_mem hR f_out hC₁ hv_in₁.2 hd_fst).mp
      hv_in₁))

/-- Cycles with disjoint closed vertex domains `V(C) ∪ V_in(C)` have disjoint internal face
domains `F_in(C)`. -/
theorem disjoint_cycleInternalFaces_of_disjoint_verts {G : SimpleGraph V} {R : G.RotationScheme}
    {f_out : Face R} {C₁ C₂ : List V}
    (hdisj : Disjoint ({v : V | v ∈ C₁} ∪ cycleInternalVerts R f_out C₁)
      ({v : V | v ∈ C₂} ∪ cycleInternalVerts R f_out C₂)) :
    Disjoint (cycleInternalFaces R f_out C₁) (cycleInternalFaces R f_out C₂) := by
  rw [Set.disjoint_left]; intro f hf₁ hf₂; obtain ⟨d, rfl⟩ := faceOf_surjective R f
  have hmem : ∀ {C : List V}, faceOf R d ∈ cycleInternalFaces R f_out C →
      d.fst ∈ {v : V | v ∈ C} ∪ cycleInternalVerts R f_out C := fun {C} hf ↦ by
    by_cases hd : d.fst ∈ C
    · exact Or.inl hd
    · exact Or.inr ⟨Set.mem_biUnion hf ⟨d, rfl, rfl⟩, hd⟩
  exact Set.disjoint_left.mp hdisj (hmem hf₁) (hmem hf₂)

end CycleDomains

/-! ### 2. Zebra Structures, Zebra Bodies, and Zebra Face Bodies -/

section ZebraDefinitions
variable {V : Type*}
/-- Geometric-combinatorial datum defining a zebra in `(G, R)` with respect to `f_out`:
an outer simple cycle `outerCycle`, pairwise disjoint hole cycles `holeCycle i` strictly inside
`outerCycle`, an even chosen endpoint set `chosenVerts` on each cycle, and pairwise disjoint paths
`pathWalk j` pairing `chosenVerts` through the zebra body. -/
structure ZebraStruct {G : SimpleGraph V} (R : G.RotationScheme) (f_out : Face R) where
  /-- External bounding simple cycle `C₀` of the zebra body. -/
  outerCycle : List V
  /-- `outerCycle` is a simple cycle in `G`. -/
  isSimpleCycle_outer : IsSimpleCycle G outerCycle
  /-- Number `k` of internal hole cycles. -/
  numHoles : ℕ
  /-- Family `C₁, …, C_k` of internal hole cycles. -/
  holeCycle : Fin numHoles → List V
  /-- Each hole cycle `holeCycle i` is a simple cycle in `G`. -/
  isSimpleCycle_hole : ∀ i, IsSimpleCycle G (holeCycle i)
  /-- Every hole cycle lies strictly inside `V_in(C₀)`. -/
  hole_subset_internal : ∀ i, {v : V | v ∈ holeCycle i} ⊆ cycleInternalVerts R f_out outerCycle
  /-- Closed internal vertex domains of distinct hole cycles are pairwise disjoint. -/
  pairwise_disjoint_holes : Pairwise fun i j ↦
    Disjoint ({v : V | v ∈ holeCycle i} ∪ cycleInternalVerts R f_out (holeCycle i))
      ({v : V | v ∈ holeCycle j} ∪ cycleInternalVerts R f_out (holeCycle j))
  /-- Set `W` of chosen path endpoints on the boundary cycles. -/
  chosenVerts : Set V
  /-- All chosen vertices lie on `C₀` or one of the hole cycles `C_i`. -/
  chosenVerts_subset : chosenVerts ⊆ {v : V | v ∈ outerCycle} ∪ ⋃ i, {v : V | v ∈ holeCycle i}
  /-- `W ∩ V(C₀)` has even cardinality. -/
  even_chosen_outer : Even (chosenVerts ∩ {v : V | v ∈ outerCycle}).ncard
  /-- `W ∩ V(C_i)` has even cardinality for every hole `i`. -/
  even_chosen_hole : ∀ i, Even (chosenVerts ∩ {v : V | v ∈ holeCycle i}).ncard
  /-- Number `m` of dividing paths inside the zebra body. -/
  numPaths : ℕ
  /-- Starting endpoint of the `j`-th path. -/
  pathStart : Fin numPaths → V
  /-- Ending endpoint of the `j`-th path. -/
  pathEnd : Fin numPaths → V
  /-- Simple path `P_j` connecting `pathStart j` to `pathEnd j`. -/
  pathWalk : ∀ j, G.Walk (pathStart j) (pathEnd j)
  /-- Each `pathWalk j` is a simple path. -/
  isPath_pathWalk : ∀ j, (pathWalk j).IsPath
  /-- Each path has distinct endpoints. -/
  pathStart_ne_pathEnd : ∀ j, pathStart j ≠ pathEnd j
  /-- `chosenVerts` is the union of the endpoint pairs `{pathStart j, pathEnd j}`. -/
  chosenVerts_eq_endpoints : chosenVerts = ⋃ j, ({pathStart j, pathEnd j} : Set V)
  /-- Distinct paths `P_{j₁}`, `P_{j₂}` are vertex-disjoint. -/
  pairwise_disjoint_paths : Pairwise fun j₁ j₂ ↦
    Disjoint {v : V | v ∈ (pathWalk j₁).support} {v : V | v ∈ (pathWalk j₂).support}
  /-- Internal vertices of each path lie strictly between `C₀` and the holes `C_i`. -/
  path_internal_subset : ∀ j, ∀ v ∈ (pathWalk j).support.tail.dropLast,
    v ∈ cycleInternalVerts R f_out outerCycle \
      ⋃ i, ({u : V | u ∈ holeCycle i} ∪ cycleInternalVerts R f_out (holeCycle i))
  /-- Every dart of `P_j` and its reversal bound faces in the zebra face body. -/
  path_dart_mem_faceBody : ∀ j, ∀ d ∈ (pathWalk j).darts,
    faceOf R d ∈ cycleInternalFaces R f_out outerCycle \
      ⋃ i, cycleInternalFaces R f_out (holeCycle i) ∧
    faceOf R d.symm ∈ cycleInternalFaces R f_out outerCycle \
      ⋃ i, cycleInternalFaces R f_out (holeCycle i)

/-- The zebra vertex set `((V(C₀) ∪ ⋃_i V(C_i)) ∪ ⋃_j V(P_j)) \ W`. -/
@[expose] def ZebraStruct.zebraSet {G : SimpleGraph V} {R : G.RotationScheme} {f_out : Face R}
    (Z : ZebraStruct R f_out) : Set V :=
  (({v : V | v ∈ Z.outerCycle} ∪ ⋃ i, {v : V | v ∈ Z.holeCycle i}) ∪
    ⋃ j, {v : V | v ∈ (Z.pathWalk j).support}) \ Z.chosenVerts

/-- The zebra vertex body `(V(C₀) ∪ V_in(C₀)) \ ⋃_i V_in(C_i)`. -/
@[expose] def ZebraStruct.zebraBody {G : SimpleGraph V} {R : G.RotationScheme} {f_out : Face R}
    (Z : ZebraStruct R f_out) : Set V :=
  ({v : V | v ∈ Z.outerCycle} ∪ cycleInternalVerts R f_out Z.outerCycle) \
    ⋃ i, cycleInternalVerts R f_out (Z.holeCycle i)

/-- The zebra face body `F_in(C₀) \ ⋃_i F_in(C_i)`. -/
@[expose] def ZebraStruct.zebraFaceBody {G : SimpleGraph V} {R : G.RotationScheme} {f_out : Face R}
    (Z : ZebraStruct R f_out) : Set (Face R) :=
  cycleInternalFaces R f_out Z.outerCycle \ ⋃ i, cycleInternalFaces R f_out (Z.holeCycle i)

/-- A vertex set `S ⊆ V` is a zebra in `(G, R)` relative to `f_out` if `S = Z.zebraSet` for some
`Z : ZebraStruct R f_out`. -/
@[expose] def IsZebra {G : SimpleGraph V} (R : G.RotationScheme) (f_out : Face R)
    (S : Set V) : Prop :=
  ∃ Z : ZebraStruct R f_out, S = Z.zebraSet

/-- Definitional unfolding of `IsZebra`. -/
lemma isZebra_def {G : SimpleGraph V} (R : G.RotationScheme) (f_out : Face R) (S : Set V) :
    IsZebra R f_out S ↔ ∃ Z : ZebraStruct R f_out, S = Z.zebraSet := Iff.rfl

@[simp, grind =] theorem isZebra_iff {G : SimpleGraph V} {R : G.RotationScheme} {f_out : Face R}
    {S : Set V} : IsZebra R f_out S ↔ ∃ Z : ZebraStruct R f_out, S = Z.zebraSet := Iff.rfl
private lemma ZebraStruct.hole_union_subset_outer [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) {R : G.RotationScheme} (hR : G.IsPlanarMap R) {f_out : Face R}
    (Z : ZebraStruct R f_out) (i : Fin Z.numHoles) :
    {v : V | v ∈ Z.holeCycle i} ∪ cycleInternalVerts R f_out (Z.holeCycle i) ⊆
      cycleInternalVerts R f_out Z.outerCycle :=
  union_cycleInternalVerts_subset_of_verts_subset hconn hR f_out
    Z.isSimpleCycle_outer (Z.isSimpleCycle_hole i) (Z.hole_subset_internal i)
private lemma walk_mem_support_cases {G : SimpleGraph V} {a b : V} (p : G.Walk a b)
    (hab : a ≠ b) {v : V} (hv : v ∈ p.support) :
    v = a ∨ v = b ∨ v ∈ p.support.tail.dropLast := by
  cases p with
  | nil => exact (hab rfl).elim
  | @cons _ _ _ _ r =>
    rw [Walk.support_cons] at hv ⊢; rcases List.mem_cons.mp hv with rfl | hvr
    · exact Or.inl rfl
    · rw [← List.dropLast_append_getLast (Walk.support_ne_nil r), Walk.getLast_support] at hvr
      exact (List.mem_append.mp hvr).elim (fun h ↦ Or.inr (Or.inr h))
        (fun h ↦ Or.inr (Or.inl (by simpa using h)))

/-- The cardinality of `W` satisfies `|W| = 2 * Z.numPaths`. -/
theorem ZebraStruct.ncard_chosenVerts {G : SimpleGraph V} {R : G.RotationScheme}
    {f_out : Face R} (Z : ZebraStruct R f_out) : Z.chosenVerts.ncard = 2 * Z.numPaths := by
  let f : Fin Z.numPaths × Bool → Z.chosenVerts := fun ⟨j, b⟩ ↦
    ⟨if b then Z.pathEnd j else Z.pathStart j, by
      rw [Z.chosenVerts_eq_endpoints]; refine Set.mem_iUnion.mpr ⟨j, ?_⟩; cases b <;> simp⟩
  have hmem_sup : ∀ p : Fin Z.numPaths × Bool, (f p).1 ∈ (Z.pathWalk p.1).support := by
    rintro ⟨j, (_ | _)⟩; exacts [Walk.start_mem_support _, Walk.end_mem_support _]
  have hbij : Function.Bijective f := by
    refine ⟨fun ⟨j₁, b₁⟩ ⟨j₂, b₂⟩ heq ↦ ?_, fun ⟨v, hv⟩ ↦ ?_⟩
    · have hval : (f ⟨j₁, b₁⟩).1 = (f ⟨j₂, b₂⟩).1 := congrArg Subtype.val heq
      have hj : j₁ = j₂ := by
        by_contra hne; exact Set.disjoint_left.mp (Z.pairwise_disjoint_paths hne)
          (hmem_sup ⟨j₁, b₁⟩) (hval ▸ hmem_sup ⟨j₂, b₂⟩)
      subst hj; cases b₁ <;> cases b₂ <;>
        first | rfl | exact (Z.pathStart_ne_pathEnd j₁ hval).elim |
          exact (Z.pathStart_ne_pathEnd j₁ hval.symm).elim
    · rw [Z.chosenVerts_eq_endpoints, Set.mem_iUnion] at hv
      obtain ⟨j, rfl | rfl⟩ := hv; exacts [⟨⟨j, false⟩, rfl⟩, ⟨⟨j, true⟩, rfl⟩]
  rw [← Nat.card_coe_set_eq, ← Nat.card_congr (Equiv.ofBijective f hbij), Nat.card_prod,
    Nat.card_eq_fintype_card, Fintype.card_fin, Nat.card_eq_fintype_card, Fintype.card_bool,
    mul_comm]

/-- Every zebra vertex set is contained in its zebra body. -/
theorem ZebraStruct.zebraSet_subset_zebraBody [Finite V] {G : SimpleGraph V} (hconn : G.Connected)
    {R : G.RotationScheme} (hR : G.IsPlanarMap R) {f_out : Face R} (Z : ZebraStruct R f_out) :
    Z.zebraSet ⊆ Z.zebraBody := by
  rintro v ⟨(hv_out | hv_hole) | hv_path, hv_notW⟩
  · refine ⟨Or.inl hv_out, ?_⟩; rw [Set.mem_iUnion]
    rintro ⟨i, hvi⟩; exact (Z.hole_union_subset_outer hconn hR i (Or.inr hvi)).2 hv_out
  · rw [Set.mem_iUnion] at hv_hole; obtain ⟨i, hvi⟩ := hv_hole
    refine ⟨Or.inr (Z.hole_subset_internal i hvi), ?_⟩; rw [Set.mem_iUnion]
    rintro ⟨i', hvi'⟩; by_cases hii' : i = i'
    · subst hii'; exact hvi'.2 hvi
    · exact Set.disjoint_left.mp (Z.pairwise_disjoint_holes hii') (Or.inl hvi) (Or.inr hvi')
  · rw [Set.mem_iUnion] at hv_path; obtain ⟨j, hvj⟩ := hv_path
    have hnot_end : v ≠ Z.pathStart j ∧ v ≠ Z.pathEnd j := by
      refine ⟨fun h ↦ hv_notW ?_, fun h ↦ hv_notW ?_⟩ <;>
        (rw [Z.chosenVerts_eq_endpoints]; exact Set.mem_iUnion.mpr ⟨j, by simp [h]⟩)
    rcases walk_mem_support_cases (Z.pathWalk j) (Z.pathStart_ne_pathEnd j) hvj with
      rfl | rfl | hv_int
    · exact (hnot_end.1 rfl).elim
    · exact (hnot_end.2 rfl).elim
    · obtain ⟨hv_in₀, hv_no_h⟩ := Z.path_internal_subset j v hv_int
      refine ⟨Or.inr hv_in₀, ?_⟩; rw [Set.mem_iUnion]
      rintro ⟨i, hvi⟩; exact hv_no_h (Set.mem_iUnion.mpr ⟨i, Or.inr hvi⟩)

/-- The zebra vertex body equals the union of `faceVertSet R f` over `f ∈ Z.zebraFaceBody`. -/
theorem ZebraStruct.zebraBody_eq_biUnion_faceVertSet [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) {R : G.RotationScheme} (hR : G.IsPlanarMap R) {f_out : Face R}
    (Z : ZebraStruct R f_out) : Z.zebraBody = ⋃ f ∈ Z.zebraFaceBody, faceVertSet R f := by
  ext v; constructor
  · rintro ⟨hv_out | hv_in₀, hv_no_hole⟩
    · obtain ⟨⟨d, hd_fst, hd_in₀⟩, _⟩ :=
        exists_dart_internal_and_external_of_mem_cycle hR f_out Z.isSimpleCycle_outer hv_out
      refine Set.mem_biUnion ⟨hd_in₀, ?_⟩ ⟨d, rfl, hd_fst⟩; rw [Set.mem_iUnion]; rintro ⟨i, hfi⟩
      refine (Z.hole_union_subset_outer hconn hR i ?_).2 hv_out
      rw [cycle_union_cycleInternalVerts_eq_biUnion hR f_out (Z.isSimpleCycle_hole i)]
      exact Set.mem_biUnion hfi ⟨d, rfl, hd_fst⟩
    · by_cases hv_on_hole : ∃ i, v ∈ Z.holeCycle i
      · obtain ⟨i, hvi⟩ := hv_on_hole
        obtain ⟨_, d, hd_fst, hd_ext_i⟩ :=
          exists_dart_internal_and_external_of_mem_cycle hR f_out (Z.isSimpleCycle_hole i) hvi
        have hd_in₀ := (mem_cycleInternalVerts_iff_faceOf_mem hR f_out Z.isSimpleCycle_outer
          hv_in₀.2 hd_fst).mp hv_in₀
        refine Set.mem_biUnion ⟨hd_in₀, ?_⟩ ⟨d, rfl, hd_fst⟩
        rw [Set.mem_iUnion]; rintro ⟨i', hfi'⟩; by_cases hii' : i = i'
        · subst hii'; exact hd_ext_i hfi'
        · refine Set.disjoint_left.mp (Z.pairwise_disjoint_holes hii') (Or.inl hvi) ?_
          rw [cycle_union_cycleInternalVerts_eq_biUnion hR f_out (Z.isSimpleCycle_hole i')]
          exact Set.mem_biUnion hfi' ⟨d, rfl, hd_fst⟩
      · push Not at hv_on_hole; obtain ⟨hU₀, _⟩ := hv_in₀; rw [Set.mem_iUnion₂] at hU₀
        obtain ⟨f, hf₀, d, rfl, hd_fst⟩ := hU₀; refine Set.mem_biUnion ⟨hf₀, ?_⟩ ⟨d, rfl, hd_fst⟩
        rw [Set.mem_iUnion]; rintro ⟨i, hfi⟩
        exact hv_no_hole (Set.mem_iUnion.mpr ⟨i, (mem_cycleInternalVerts_iff_faceOf_mem hR f_out
          (Z.isSimpleCycle_hole i) (hv_on_hole i) hd_fst).mpr hfi⟩)
  · intro hv; rw [Set.mem_iUnion₂] at hv; obtain ⟨_, ⟨hf₀, hf_no_hole⟩, d, rfl, rfl⟩ := hv
    refine ⟨?_, ?_⟩
    · rw [cycle_union_cycleInternalVerts_eq_biUnion hR f_out Z.isSimpleCycle_outer]
      exact Set.mem_biUnion hf₀ ⟨d, rfl, rfl⟩
    · rw [Set.mem_iUnion]; rintro ⟨i, hdi⟩
      exact hf_no_hole (Set.mem_iUnion.mpr ⟨i,
        (mem_cycleInternalVerts_iff_faceOf_mem hR f_out (Z.isSimpleCycle_hole i) hdi.2 rfl).mp hdi⟩)

/-- Every zebra has a nonempty face body `Z.zebraFaceBody`. -/
theorem ZebraStruct.zebraFaceBody_nonempty [Finite V] {G : SimpleGraph V} (hconn : G.Connected)
    {R : G.RotationScheme} (hR : G.IsPlanarMap R) {f_out : Face R} (Z : ZebraStruct R f_out) :
    Z.zebraFaceBody.Nonempty := by
  have hv₀_mem : Z.outerCycle[0]'(by have := Z.isSimpleCycle_outer.2.2; omega) ∈ Z.outerCycle :=
    List.getElem_mem _
  have hv₀_body : Z.outerCycle[0]'(by have := Z.isSimpleCycle_outer.2.2; omega) ∈ Z.zebraBody := by
    refine ⟨Or.inl hv₀_mem, ?_⟩; rw [Set.mem_iUnion]
    rintro ⟨i, hvi⟩; exact (Z.hole_union_subset_outer hconn hR i (Or.inr hvi)).2 hv₀_mem
  rw [Z.zebraBody_eq_biUnion_faceVertSet hconn hR, Set.mem_iUnion₂] at hv₀_body
  obtain ⟨f, hf, _⟩ := hv₀_body; exact ⟨f, hf⟩

end ZebraDefinitions

/-! ### 3. Realization of Every Zebra as a Main-SLE Support -/

section ZebraSupportConverse
variable {V : Type*}
private lemma zmod2_add_self : ∀ a : ZMod 2, a + a = 0 := by decide
private lemma zmod2_ite_decide_eq_one : ∀ a : ZMod 2,
    (if decide (a = 1) then (1 : ZMod 2) else 0) = a := by decide
private lemma zmod2_sum_ite_unique {ι : Type*} [Fintype ι] (P : ι → Prop) [DecidablePred P]
    (huniq : ∀ i j, P i → P j → i = j) :
    (∑ i : ι, if P i then (1 : ZMod 2) else 0) = if ∃ i, P i then 1 else 0 := by
  split_ifs with hex
  · obtain ⟨i₀, hi₀⟩ := hex; rw [Finset.sum_eq_single i₀]
    · simp [hi₀]
    · intro i _ hne; simp [show ¬ P i from fun hi ↦ hne (huniq i i₀ hi hi₀)]
    · intro habs; exact (habs (mem_univ _)).elim
  · rw [Finset.sum_eq_zero]; intro i _; simp [show ¬ P i from fun hi ↦ hex ⟨i, hi⟩]
private lemma zmod3_sum_three_signs (b₀ b₁ b₂ : Bool) :
    ((if b₀ then (1 : ZMod 3) else -1) + (if b₁ then (1 : ZMod 3) else -1) +
      (if b₂ then (1 : ZMod 3) else -1) = 0) ↔ (b₀ = b₁ ∧ b₁ = b₂) := by
  cases b₀ <;> cases b₁ <;> cases b₂ <;> decide
private lemma zmod3_opp_signs (b₀ b₁ : Bool) (h : b₀ ≠ b₁) :
    (if b₀ then (1 : ZMod 3) else -1) + (if b₁ then (1 : ZMod 3) else -1) = 0 := by
  cases b₀ <;> cases b₁ <;> simp_all
private lemma zmod3_same_signs_ne_zero (b : Bool) :
    (if b then (1 : ZMod 3) else -1) + (if b then (1 : ZMod 3) else -1) ≠ 0 := by
  cases b <;> decide
private noncomputable def edgeParity [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Set (Sym2 V)) (v : V) : ZMod 2 := by
  classical
  exact (((Finset.univ.filter fun d : G.Dart ↦ d.fst = v ∧ d.edge ∈ S).card : ℕ) : ZMod 2)
private lemma edgeParity_eq_card_filter [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Set (Sym2 V)) (v : V) [DecidablePred fun d : G.Dart ↦ d.fst = v ∧ d.edge ∈ S] :
    edgeParity G S v =
      (((Finset.univ.filter fun d : G.Dart ↦ d.fst = v ∧ d.edge ∈ S).card : ℕ) : ZMod 2) := by
  unfold edgeParity; congr 1; apply congrArg Finset.card; ext d; simp
private lemma edgeParity_empty [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    edgeParity G ∅ v = 0 := by classical simp [edgeParity]
private lemma edgeParity_union_of_disjoint [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {S₁ S₂ : Set (Sym2 V)} (hdisj : Disjoint S₁ S₂) (v : V) :
    edgeParity G (S₁ ∪ S₂) v = edgeParity G S₁ v + edgeParity G S₂ v := by
  classical
  rw [edgeParity_eq_card_filter, edgeParity_eq_card_filter, edgeParity_eq_card_filter]
  let F₁ := Finset.univ.filter fun d : G.Dart ↦ d.fst = v ∧ d.edge ∈ S₁
  let F₂ := Finset.univ.filter fun d : G.Dart ↦ d.fst = v ∧ d.edge ∈ S₂
  have heq : (Finset.univ.filter fun d : G.Dart ↦ d.fst = v ∧ d.edge ∈ S₁ ∪ S₂) = F₁ ∪ F₂ := by
    ext d; simp [F₁, F₂, and_or_left]
  have hd : Disjoint F₁ F₂ := Finset.disjoint_left.mpr fun d h1 h2 ↦
    Set.disjoint_left.mp hdisj (mem_filter.mp h1).2.2 (mem_filter.mp h2).2.2
  rw [heq, Finset.card_union_of_disjoint hd, Nat.cast_add]
private lemma edgeParity_iUnion_of_pairwise_disjoint [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {m : ℕ} (S : Fin m → Set (Sym2 V))
    (hdisj : Pairwise fun i j ↦ Disjoint (S i) (S j)) (v : V) :
    edgeParity G (⋃ i, S i) v = ∑ i : Fin m, edgeParity G (S i) v := by
  induction m with
  | zero => rw [show (⋃ i : Fin 0, S i) = ∅ by ext; simp, edgeParity_empty, Fin.sum_univ_zero]
  | succ m ih =>
    have hsplit : (⋃ i : Fin (m + 1), S i) = S 0 ∪ ⋃ i : Fin m, S i.succ := by
      ext e; simp only [Set.mem_iUnion, Set.mem_union]
      refine ⟨fun ⟨i, hi⟩ ↦ ?_, by rintro (h0 | ⟨j, hj⟩); exacts [⟨0, h0⟩, ⟨j.succ, hj⟩]⟩
      by_cases hi0 : i = 0
      · exact Or.inl (hi0 ▸ hi)
      · obtain ⟨j, rfl⟩ := Fin.eq_succ_of_ne_zero hi0; exact Or.inr ⟨j, hi⟩
    have hd0 := Set.disjoint_iUnion_right.mpr fun j : Fin m ↦ hdisj (Fin.succ_ne_zero j).symm
    rw [hsplit, edgeParity_union_of_disjoint G hd0,
      ih (fun i ↦ S i.succ) (fun _ _ hne ↦ hdisj fun h ↦ hne (Fin.succ_inj.mp h)),
      Fin.sum_univ_succ]
private lemma edgeParity_singleton [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {x y : V} (hadj : G.Adj x y) (v : V) :
    edgeParity G {s(x, y)} v = (if v = x then 1 else 0) + (if v = y then 1 else 0) := by
  classical
  rw [edgeParity_eq_card_filter]
  let d₁ : G.Dart := ⟨(x, y), hadj⟩; let d₂ : G.Dart := ⟨(y, x), hadj.symm⟩
  let F := Finset.univ.filter fun d : G.Dart ↦ d.fst = v ∧ d.edge ∈ ({s(x, y)} : Set (Sym2 V))
  have hF_mem : ∀ d : G.Dart, d ∈ F ↔ (v = x ∧ d = d₁) ∨ (v = y ∧ d = d₂) := fun d ↦ by
    simp only [F, mem_filter, mem_univ, true_and, Set.mem_singleton_iff]
    change (d.fst = v ∧ s(d.fst, d.snd) = s(x, y)) ↔ _; rw [Sym2.eq_iff]
    refine ⟨fun ⟨hf, h⟩ ↦ h.elim
        (fun ⟨h1, h2⟩ ↦ Or.inl ⟨hf.symm.trans h1, Dart.ext _ _ (Prod.ext h1 h2)⟩)
        (fun ⟨h1, h2⟩ ↦ Or.inr ⟨hf.symm.trans h1, Dart.ext _ _ (Prod.ext h1 h2)⟩),
      fun h ↦ h.elim (by rintro ⟨rfl, rfl⟩; exact ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩)
        (by rintro ⟨rfl, rfl⟩; exact ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩)⟩
  change ((F.card : ℕ) : ZMod 2) = _; by_cases hvx : v = x
  · subst hvx; rw [show F = {d₁} by ext d; simp [hF_mem, hadj.ne], card_singleton]; simp [hadj.ne]
  · by_cases hvy : v = y
    · subst hvy; rw [show F = {d₂} by ext d; simp [hF_mem, hvx], card_singleton]; simp [hvx]
    · rw [show F = ∅ by ext d; simp [hF_mem, hvx, hvy], card_empty]; simp [hvx, hvy]
private lemma edgeParity_path_edges [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ∀ {a b : V} (p : G.Walk a b), p.IsPath → ∀ v : V,
      edgeParity G {e | e ∈ p.edges} v = (if v = a then 1 else 0) + (if v = b then 1 else 0)
  | a, _, .nil, _, _ => by
    rw [show {e : Sym2 V | e ∈ (Walk.nil : G.Walk a a).edges} = ∅ by ext; simp,
      edgeParity_empty, zmod2_add_self]
  | a, _, .cons (v := x) hax r, hp, v => by
    have hnot : s(a, x) ∉ r.edges := (List.nodup_cons.mp hp.edges_nodup).1
    rw [show {e | e ∈ (Walk.cons hax r).edges} = {s(a, x)} ∪ {e | e ∈ r.edges} by ext; simp,
      edgeParity_union_of_disjoint G (Set.disjoint_singleton_left.mpr hnot),
      edgeParity_singleton G hax, edgeParity_path_edges G r hp.of_cons v]
    exact (by decide : ∀ x₁ x₂ x₃ : ZMod 2, (x₁ + x₂) + (x₂ + x₃) = x₁ + x₃) _ _ _
private def cycleEdgeAt (C : List V) (i : Fin C.length) : Sym2 V :=
  s(C[i.val], C[(i.val + 1) % C.length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)))
private lemma cycleEdgeSet_eq_range_cycleEdgeAt (C : List V) :
    SimpleGraph.cycleEdgeSet C = Set.range (cycleEdgeAt C) := by
  ext e; refine ⟨?_, fun ⟨i, hi⟩ ↦ hi ▸ ⟨(_, _), ⟨i.val, i.isLt, rfl⟩, rfl⟩⟩
  rintro ⟨⟨u, w⟩, ⟨i, hi, hp⟩, rfl⟩
  have hu : u = C[i]'hi := congrArg Prod.fst hp
  have hw : w = C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega)) := congrArg Prod.snd hp
  subst hu hw; exact ⟨⟨i, hi⟩, rfl⟩
private lemma injective_cycleEdgeAt {G : SimpleGraph V} {C : List V} (hC : IsSimpleCycle G C) :
    Function.Injective (cycleEdgeAt C) := by
  obtain ⟨_, hnd, hlen⟩ := hC; intro i j heq; rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, h2⟩
  · exact Fin.ext (hnd.getElem_inj_iff.mp h1)
  · exact (SimpleGraph.not_mem_cycleOrderedPairs_swap hnd hlen
      (u := C[i.val]) (v := C[(i.val + 1) % C.length]'(Nat.mod_lt _ (by omega)))
      ⟨i.val, i.isLt, rfl⟩ ⟨j.val, j.isLt, Prod.ext h2 h1⟩).elim
private lemma edgeParity_indexed_subset [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {L : ℕ} (f : Fin L → Sym2 V) (hinj : Function.Injective f) (P : Fin L → Bool) (v : V) :
    edgeParity G {e | ∃ i : Fin L, P i = true ∧ e = f i} v =
      ∑ i : Fin L, (if P i = true then 1 else 0) * edgeParity G {f i} v := by
  let S : Fin L → Set (Sym2 V) := fun i ↦ if P i = true then {f i} else ∅
  have hEq : {e | ∃ i : Fin L, P i = true ∧ e = f i} = ⋃ i : Fin L, S i := by
    ext e; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, S]
    refine ⟨fun ⟨i, hP, he⟩ ↦ ⟨i, by simp [hP, he]⟩, fun ⟨i, hi⟩ ↦ ?_⟩
    by_cases hP : P i = true
    · exact ⟨i, hP, by simpa [hP] using hi⟩
    · simp [hP] at hi
  have hdisj : Pairwise fun i j : Fin L ↦ Disjoint (S i) (S j) := fun i j hij ↦ by
    dsimp only [S]; split_ifs <;>
      first | exact Set.disjoint_singleton.mpr fun h ↦ hij (hinj h) |
        exact Set.disjoint_empty _ | exact Set.empty_disjoint _
  rw [hEq, edgeParity_iUnion_of_pairwise_disjoint G S hdisj]
  refine sum_congr rfl fun i _ ↦ ?_; dsimp only [S]
  by_cases hP : P i = true <;> simp [hP, edgeParity_empty]
private def finSuccModEquiv {L : ℕ} (hL : 0 < L) : Fin L ≃ Fin L where
  toFun i := ⟨(i.val + 1) % L, Nat.mod_lt _ hL⟩
  invFun k := ⟨(k.val + L - 1) % L, Nat.mod_lt _ hL⟩
  left_inv i := by
    apply Fin.ext; dsimp only; by_cases hlt : i.val + 1 < L
    · rw [Nat.mod_eq_of_lt hlt, show i.val + 1 + L - 1 = i.val + L by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
    · rw [show i.val + 1 = L by omega, Nat.mod_self, zero_add,
        Nat.mod_eq_of_lt (by omega : L - 1 < L), show L - 1 = i.val by omega]
  right_inv k := Fin.ext (predMod_add_one hL k.isLt)
@[simp] private lemma val_finSuccModEquiv {L : ℕ} (hL : 0 < L) (i : Fin L) :
    (finSuccModEquiv hL i).val = (i.val + 1) % L := rfl
private lemma edgeParity_cycleEdgeSet [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {C : List V} (hC : IsSimpleCycle G C) (v : V) :
    edgeParity G (SimpleGraph.cycleEdgeSet C) v = 0 := by
  classical
  have hpos : 0 < C.length := by have := hC.2.2; omega
  have hEq : SimpleGraph.cycleEdgeSet C =
      {e | ∃ i : Fin C.length, true = true ∧ e = cycleEdgeAt C i} := by
    rw [cycleEdgeSet_eq_range_cycleEdgeAt]; ext e; simp [eq_comm]
  rw [hEq, edgeParity_indexed_subset G (cycleEdgeAt C) (injective_cycleEdgeAt hC) (fun _ ↦ true) v]
  have hterm : ∀ i : Fin C.length,
      (if true = true then (1 : ZMod 2) else 0) * edgeParity G {cycleEdgeAt C i} v =
        (if v = C[i.val] then 1 else 0) + (if v = C[(finSuccModEquiv hpos i).val] then 1 else 0) :=
    fun i ↦ by
      have hi1 : (i.val + 1) % C.length < C.length := Nat.mod_lt _ hpos
      have hadj : G.Adj C[i.val] (C[(i.val + 1) % C.length]'hi1) :=
        SimpleGraph.cycleEdgeSet_subset_edgeSet hC.1 hC.2.1 hC.2.2 ⟨_, ⟨i.val, i.isLt, rfl⟩, rfl⟩
      change (1 : ZMod 2) * edgeParity G {s(C[i.val], C[(i.val + 1) % C.length]'hi1)} v =
        (if v = C[i.val] then 1 else 0) + (if v = C[(i.val + 1) % C.length]'hi1 then 1 else 0)
      rw [one_mul]; exact edgeParity_singleton G hadj v
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_add_distrib]
  have hshift : (∑ i : Fin C.length, if v = C[(finSuccModEquiv hpos i).val] then (1 : ZMod 2)
      else 0) = ∑ k : Fin C.length, if v = C[k.val] then 1 else 0 :=
    Equiv.sum_comp (finSuccModEquiv hpos) (fun k : Fin C.length ↦ if v = C[k.val] then 1 else 0)
  rw [hshift, zmod2_add_self]
private lemma exists_alternating_cycle_arcs [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {C : List V} (hC : IsSimpleCycle G C) (W : Set V)
    [DecidablePred (· ∈ W)] (heven : Even (W ∩ {v : V | v ∈ C}).ncard) :
    ∃ E_arc : Set (Sym2 V), E_arc ⊆ SimpleGraph.cycleEdgeSet C ∧
      ∀ v : V, edgeParity G E_arc v = if v ∈ W ∧ v ∈ C then 1 else 0 := by
  have hpos : 0 < C.length := by have := hC.2.2; omega
  let w : ℕ → ZMod 2 := fun k ↦ if hk : k < C.length then (if C[k]'hk ∈ W then 1 else 0) else 0
  let b : ℕ → ZMod 2 := fun k ↦ ∑ j ∈ Finset.range k, w j
  have hb0 : b 0 = 0 := Finset.sum_range_zero w
  have hb_succ : ∀ k : ℕ, b (k + 1) = b k + w k := Finset.sum_range_succ w
  have hbL : b C.length = 0 := by
    let S_idx : Finset (Fin C.length) := Finset.univ.filter fun j : Fin C.length ↦ C[j.val] ∈ W
    have hsum_eq : ∑ j ∈ Finset.range C.length, w j = ((S_idx.card : ℕ) : ZMod 2) := by
      rw [← Fin.sum_univ_eq_sum_range]
      simp_rw [show ∀ j : Fin C.length, w j.val = if j ∈ S_idx then 1 else 0 from fun j ↦ by
        simp [w, j.isLt, S_idx], Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
    have hcard_eq : S_idx.card = (W ∩ {v : V | v ∈ C}).ncard := by
      rw [← Set.ncard_coe_finset S_idx]
      refine Set.ncard_congr (fun (j : Fin C.length) _ ↦ C[j.val])
        (fun j hj ↦ ⟨(mem_filter.mp hj).2, List.getElem_mem j.isLt⟩)
        (fun _ _ _ _ h ↦ Fin.ext (hC.2.1.getElem_inj_iff.mp h)) fun v ⟨hvW, hvC⟩ ↦ ?_
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hvC
      exact ⟨⟨k, hk⟩, mem_filter.mpr ⟨mem_univ _, hvW⟩, rfl⟩
    change ∑ j ∈ Finset.range C.length, w j = 0
    rw [hsum_eq, hcard_eq]; exact (ZMod.natCast_eq_zero_iff_even).mpr heven
  let P : Fin C.length → Bool := fun i ↦ decide (b (i.val + 1) = 1)
  refine ⟨{e | ∃ i : Fin C.length, P i = true ∧ e = cycleEdgeAt C i}, ?_, fun v ↦ ?_⟩
  · rintro e ⟨i, _, rfl⟩; rw [cycleEdgeSet_eq_range_cycleEdgeAt]; exact ⟨i, rfl⟩
  · rw [edgeParity_indexed_subset G (cycleEdgeAt C) (injective_cycleEdgeAt hC) P v]
    have hterm : ∀ i : Fin C.length,
        (if P i = true then (1 : ZMod 2) else 0) * edgeParity G {cycleEdgeAt C i} v =
          b (i.val + 1) * (if v = C[i.val] then 1 else 0) + b ((finSuccModEquiv hpos i).val) *
              (if v = C[(finSuccModEquiv hpos i).val] then 1 else 0) := fun i ↦ by
      have hi1 : (i.val + 1) % C.length < C.length := Nat.mod_lt _ hpos
      have hadj : G.Adj C[i.val] (C[(i.val + 1) % C.length]'hi1) :=
        SimpleGraph.cycleEdgeSet_subset_edgeSet hC.1 hC.2.1 hC.2.2 ⟨_, ⟨i.val, i.isLt, rfl⟩, rfl⟩
      have hP_eq : (if P i = true then (1 : ZMod 2) else 0) = b (i.val + 1) := by
        simpa [P] using zmod2_ite_decide_eq_one (b (i.val + 1))
      have hb_mod : b (i.val + 1) = b ((finSuccModEquiv hpos i).val) := by
        rw [val_finSuccModEquiv]; by_cases hlt : i.val + 1 < C.length
        · rw [Nat.mod_eq_of_lt hlt]
        · rw [show i.val + 1 = C.length by omega, Nat.mod_self, hbL, hb0]
      rw [hP_eq, show cycleEdgeAt C i = s(C[i.val], C[(i.val + 1) % C.length]'hi1) from rfl,
        edgeParity_singleton G hadj v, mul_add]
      congr 1; rw [hb_mod]; rfl
    simp_rw [hterm, Finset.sum_add_distrib]
    have hshift : (∑ i : Fin C.length, b ((finSuccModEquiv hpos i).val) *
        (if v = C[(finSuccModEquiv hpos i).val] then (1 : ZMod 2) else 0)) =
        ∑ k : Fin C.length, b k.val * (if v = C[k.val] then 1 else 0) :=
      Equiv.sum_comp (finSuccModEquiv hpos) fun k ↦ b k.val * (if v = C[k.val] then 1 else 0)
    rw [hshift, ← Finset.sum_add_distrib]
    have hstep : ∀ k : Fin C.length, b (k.val + 1) * (if v = C[k.val] then (1 : ZMod 2) else 0) +
          b k.val * (if v = C[k.val] then (1 : ZMod 2) else 0) =
          if C[k.val] ∈ W ∧ v = C[k.val] then 1 else 0 := fun k ↦ by
      rw [← add_mul, hb_succ k.val, (by decide : ∀ x y : ZMod 2, (x + y) + x = y)]
      simp only [w, k.isLt, ↓reduceDIte]
      by_cases hW : C[k.val] ∈ W <;> by_cases hv : v = C[k.val] <;> simp [hW, hv]
    simp_rw [hstep]; rw [zmod2_sum_ite_unique _ fun i j hi hj ↦
      Fin.ext (hC.2.1.getElem_inj_iff.mp (hi.2.symm.trans hj.2))]
    simp [show (∃ i : Fin C.length, C[i.val] ∈ W ∧ v = C[i.val]) ↔ v ∈ W ∧ v ∈ C from
      ⟨fun ⟨i, hW, hv⟩ ↦ ⟨hv ▸ hW, hv ▸ List.getElem_mem i.isLt⟩, fun ⟨hW, hvC⟩ ↦ by
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hvC; exact ⟨⟨k, hk⟩, hW, rfl⟩⟩]
private lemma exists_simpleCycle_of_even_edges [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {E : Set (Sym2 V)} (heven : ∀ v : V, edgeParity G E v = 0) {u₀ u₁ : V}
    (hadj₀ : G.Adj u₀ u₁) (he₀ : s(u₀, u₁) ∈ E) :
    ∃ C : List V, IsSimpleCycle G C ∧ SimpleGraph.cycleEdgeSet C ⊆ E := by
  classical
  let H : SimpleGraph V :=
    { Adj := fun x y ↦ G.Adj x y ∧ s(x, y) ∈ E
      symm := ⟨fun _ _ ⟨h1, h2⟩ ↦ ⟨h1.symm, by rwa [Sym2.eq_swap]⟩⟩
      loopless := ⟨fun x ⟨h1, _⟩ ↦ G.loopless.irrefl x h1⟩ }
  have hH_even : ∀ v : V, Even (H.degree v) := fun v ↦ by
    have hbij : H.degree v =
        (Finset.univ.filter fun d : G.Dart ↦ d.fst = v ∧ d.edge ∈ E).card := by
      rw [← H.card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun w hw ↦ (⟨(v, w), ((H.mem_neighborFinset v w).mp hw).1⟩ : G.Dart))
        (fun w hw ↦ mem_filter.mpr ⟨mem_univ _, rfl, ((H.mem_neighborFinset v w).mp hw).2⟩)
        (fun _ _ _ _ h ↦ congrArg (fun d : G.Dart ↦ d.snd) h)
        (fun d hd ↦ ⟨d.snd, (H.mem_neighborFinset v d.snd).mpr
          ⟨(mem_filter.mp hd).2.1 ▸ d.adj, (mem_filter.mp hd).2.1 ▸ (mem_filter.mp hd).2.2⟩,
          Dart.ext _ _ (Prod.ext (mem_filter.mp hd).2.1.symm rfl)⟩)
    have h0 := heven v; rw [edgeParity_eq_card_filter, ← hbij] at h0
    exact (ZMod.natCast_eq_zero_iff_even).mp h0
  let S_len : Finset ℕ := (Finset.range (Fintype.card V)).filter fun k ↦
    ∃ (a b : V) (p : H.Walk a b), p.IsPath ∧ p.length = k
  have h1_mem : 1 ∈ S_len := by
    have hcard2 : 2 ≤ Fintype.card V := Fintype.one_lt_card_iff.mpr ⟨u₀, u₁, hadj₀.ne⟩
    refine mem_filter.mpr ⟨mem_range.mpr (by omega), u₀, u₁, Walk.cons ⟨hadj₀, he₀⟩ Walk.nil,
      by rw [Walk.isPath_def]; simp [hadj₀.ne], rfl⟩
  let k_max := S_len.max' ⟨1, h1_mem⟩
  have hmax_mem : k_max ∈ S_len := Finset.max'_mem S_len ⟨1, h1_mem⟩
  obtain ⟨_, a, b, p, hp, hlen_p⟩ := mem_filter.mp hmax_mem; cases p with
  | nil => have := Finset.le_max' S_len 1 h1_mem; simp at hlen_p; omega
  | @cons _ a₁ _ ha₁ p_tail =>
    have hdeg2 : 2 ≤ H.degree a := by
      have h1 : 1 ≤ H.degree a := by
        rw [← H.card_neighborFinset_eq_degree]
        exact card_pos.mpr ⟨a₁, (H.mem_neighborFinset a a₁).mpr ha₁⟩
      rcases hH_even a with ⟨m, hm⟩; omega
    obtain ⟨z, hz_er⟩ := (card_pos (s := (H.neighborFinset a).erase a₁)).mp (by
      rw [card_erase_of_mem ((H.mem_neighborFinset a a₁).mpr ha₁),
        H.card_neighborFinset_eq_degree]; omega)
    obtain ⟨hz_ne_a₁, hz_nb⟩ := mem_erase.mp hz_er
    have haz : H.Adj a z := (H.mem_neighborFinset a z).mp hz_nb
    have hz_mem : z ∈ (Walk.cons ha₁ p_tail).support := by
      by_contra hz_not
      let p' : H.Walk z b := Walk.cons haz.symm (Walk.cons ha₁ p_tail)
      have hp' : p'.IsPath := by
        rw [Walk.isPath_def, Walk.support_cons]
        exact List.nodup_cons.mpr ⟨hz_not, hp.support_nodup⟩
      have hlen_lt : p'.length < Fintype.card V := by
        have hnod := hp'.support_nodup.length_le_card; rw [Walk.length_support] at hnod; omega
      have := Finset.le_max' S_len (k_max + 1) (mem_filter.mpr
        ⟨mem_range.mpr (by simpa [p', hlen_p] using hlen_lt), z, b, p', hp', by simp [p', hlen_p]⟩)
      omega
    let q : H.Walk a z := (Walk.cons ha₁ p_tail).takeUntil z hz_mem
    have hq_path : q.IsPath := hp.takeUntil hz_mem
    have htake := Walk.take_spec (Walk.cons ha₁ p_tail) hz_mem
    have hlen_q : 3 ≤ q.support.length := by
      have hq_len : ∀ (r : H.Walk a z) (s_rem : H.Walk z b),
          r.append s_rem = Walk.cons ha₁ p_tail → 3 ≤ r.support.length := by
        intro r s_rem hr_eq; rcases r with _ | ⟨_, _ | ⟨_, _⟩⟩
        · exact (haz.ne rfl).elim
        · exfalso
          have hs_eq : s_rem.support = p_tail.support :=
            (List.cons.inj (congrArg Walk.support hr_eq)).2
          have hhd := congrArg (fun L : List V ↦ L.head?) hs_eq
          rw [List.head?_eq_some_head (Walk.support_ne_nil s_rem),
            List.head?_eq_some_head (Walk.support_ne_nil p_tail),
            Walk.head_support, Walk.head_support, Option.some.injEq] at hhd
          exact hz_ne_a₁ hhd
        · simp
      exact hq_len q _ htake
    have hq_chain : ∀ {x y : V} (r : H.Walk x y), r.support.IsChain H.Adj := by
      intro x y r; induction r with
      | nil => exact List.isChain_singleton _
      | @cons _ w _ hxw s ih =>
        rw [Walk.support_cons]; cases hss : s.support with
        | nil => exact (Walk.support_ne_nil s hss).elim
        | cons w' ws =>
          have hw' : w' = w := by have hh := Walk.head_support s; simpa [hss] using hh
          subst hw'; rw [hss] at ih; exact List.isChain_cons_cons.mpr ⟨hxw, ih⟩
    have hchain_H : q.support.IsChain H.Adj := hq_chain q
    have hC_ne : q.support ≠ [] := Walk.support_ne_nil q
    have hcl_G : G.IsClosedSeqWalk q.support := ⟨hC_ne, hchain_H.imp (fun _ _ h ↦ Or.inr h.1),
        by rw [Walk.head_support, Walk.getLast_support]; exact Or.inr haz.1⟩
    refine ⟨q.support, ⟨hcl_G, hq_path.support_nodup, hlen_q⟩, ?_⟩
    rintro e ⟨⟨u, w⟩, ⟨i, hi, hp_eq⟩, rfl⟩
    have hu : u = q.support[i]'hi := congrArg Prod.fst hp_eq
    have hw : w = q.support[(i + 1) % q.support.length]'(Nat.mod_lt _ (by omega)) :=
      congrArg Prod.snd hp_eq
    subst hu hw; by_cases hlt : i + 1 < q.support.length
    · simp only [Nat.mod_eq_of_lt hlt]; exact ((List.isChain_iff_getElem.mp hchain_H) i hlt).2
    · have hi_last : i = q.support.length - 1 := by omega
      have hmod : (i + 1) % q.support.length = 0 := by
        rw [hi_last, Nat.sub_add_cancel (by omega), Nat.mod_self]
      have hlast_eq : q.support[i]'hi = z :=
        (show q.support[i]'hi = q.support[q.support.length - 1]'(by omega) by congr 1).trans
          ((List.getLast_eq_getElem hC_ne).symm.trans (Walk.getLast_support q))
      have hhead_eq : q.support[(i + 1) % q.support.length]'(Nat.mod_lt _ (by omega)) = a := by
        simp only [hmod, List.getElem_zero]; exact Walk.head_support q
      rw [hlast_eq, hhead_eq]; exact haz.symm.2
private lemma exists_face_coloring_of_even_edges [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {R : G.RotationScheme} (hR : G.IsPlanarMap R) {E : Set (Sym2 V)}
    (hsub : E ⊆ G.edgeSet) (heven : ∀ v : V, edgeParity G E v = 0) :
    ∃ φ : Face R → Bool, ∀ d : G.Dart, (φ (faceOf R d.symm) ≠ φ (faceOf R d) ↔ d.edge ∈ E) := by
  classical
  suffices ∀ (n : ℕ) (E' : Set (Sym2 V)), E' ⊆ G.edgeSet → (∀ v : V, edgeParity G E' v = 0) →
      {e : G.edgeSet | e.1 ∈ E'}.ncard = n →
      ∃ φ : Face R → Bool, ∀ d : G.Dart, (φ (faceOf R d.symm) ≠ φ (faceOf R d) ↔ d.edge ∈ E') by
    exact this _ E hsub heven rfl
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro E' hsub' heven' hcard; by_cases hn : n = 0
    · subst hn; refine ⟨fun _ ↦ false, fun d ↦ ⟨fun h ↦ (h rfl).elim, fun hd ↦ ?_⟩⟩
      have hpos := (Set.ncard_pos (Set.toFinite _)).mpr
        (⟨⟨d.edge, d.edge_mem⟩, hd⟩ : {e : G.edgeSet | e.1 ∈ E'}.Nonempty)
      omega
    · obtain ⟨⟨e₀, he₀_G⟩, he₀_E⟩ :=
        (Set.ncard_pos (s := {e : G.edgeSet | e.1 ∈ E'}) (Set.toFinite _)).mp (by omega)
      induction e₀ using Sym2.ind with
      | _ u₀ u₁ =>
        obtain ⟨C, hC, hC_sub⟩ := exists_simpleCycle_of_even_edges heven' he₀_G he₀_E
        let E_rem := E' \ SimpleGraph.cycleEdgeSet C
        have heven_rem : ∀ v : V, edgeParity G E_rem v = 0 := fun v ↦ by
          have h1 := heven' v
          rw [(Set.sdiff_union_of_subset hC_sub).symm,
            edgeParity_union_of_disjoint G Set.disjoint_sdiff_left,
            edgeParity_cycleEdgeSet G hC] at h1; simpa using h1
        have hcard_lt : {e : G.edgeSet | e.1 ∈ E_rem}.ncard < n := by
          rw [← hcard]; refine Set.ncard_lt_ncard ⟨fun e he ↦ he.1, ?_⟩ (Set.toFinite _)
          have hlen := hC.2.2
          have he_cyc : s(C[0]'(by omega), C[1]'(by omega)) ∈ SimpleGraph.cycleEdgeSet C :=
            ⟨(C[0]'(by omega), C[1]'(by omega)),
              ⟨0, by omega, Prod.ext rfl (by simp [Nat.mod_eq_of_lt (by omega : 1 < C.length)])⟩,
              rfl⟩
          exact fun hall ↦ (hall (hC_sub he_cyc :
            (⟨_, hsub' (hC_sub he_cyc)⟩ : G.edgeSet) ∈ {e : G.edgeSet | e.1 ∈ E'})).2 he_cyc
        obtain ⟨φ', hφ'⟩ := ih _ hcard_lt E_rem (Set.sdiff_subset.trans hsub') heven_rem rfl
        have hχ := isCycleSide_cycleDartSide hR hC
        refine ⟨fun f ↦ (φ' f != cycleFaceSide R C f), fun d ↦ ?_⟩
        by_cases hdC : d.edge ∈ SimpleGraph.cycleEdgeSet C
        · have hsame' : φ' (faceOf R d.symm) = φ' (faceOf R d) := by
            by_contra hne; exact ((hφ' d).mp hne).2 hdC
          simp only [cycleFaceSide_faceOf, hχ.2.2.1 d hdC, hsame', hC_sub hdC, iff_true]
          cases φ' (faceOf R d) <;> cases cycleDartSide R C d <;> decide
        · rw [← (⟨fun h ↦ h.1, fun h ↦ ⟨h, hdC⟩⟩ : d.edge ∈ E_rem ↔ d.edge ∈ E'), ← hφ' d]
          simp only [cycleFaceSide_faceOf, hχ.2.1 d hdC]
          cases φ' (faceOf R d.symm) <;> cases φ' (faceOf R d) <;>
            cases cycleDartSide R C d <;> decide
private lemma mainSLEComb_eq_sum_three_faces [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (h2 : G.IsVertexConnected 2) (hcub : G.IsRegularOfDegree 3) {R : G.RotationScheme}
    (hR : G.IsPlanarMap R) (f_out : Face R) (c : InternalFace R f_out → ZMod 3)
    (c_full : Face R → ZMod 3) (hc_out : c_full f_out = 0)
    (hc_in : ∀ f : InternalFace R f_out, c_full f.val = c f) {d : G.Dart} {v : V} (hv : d.fst = v) :
    mainSLEComb R f_out c v =
      c_full (faceOf R d) + c_full (faceOf R (R.rot d)) + c_full (faceOf R (R.rot (R.rot d))) := by
  classical
  let _ : Fintype (Face R) := Fintype.ofFinite (Face R)
  let _ : Fintype (InternalFace R f_out) := Fintype.ofFinite (InternalFace R f_out)
  rw [mainSLEComb_eq_sum R f_out c v]
  obtain ⟨h12, h13, h23⟩ := three_faces_at_dart_distinct h2 hcub hR d
  let T : Finset (Face R) := {faceOf R d, faceOf R (R.rot d), faceOf R (R.rot (R.rot d))}
  have hT_eq : (Finset.univ.filter fun f : Face R ↦ v ∈ faceVertSet R f) = T := by
    ext f; simp only [mem_filter, mem_univ, true_and, T, mem_insert, mem_singleton]
    exact mem_faceVertSet_iff_three_faces hcub R hv f
  have hsum_T : T.sum c_full =
      c_full (faceOf R d) + c_full (faceOf R (R.rot d)) + c_full (faceOf R (R.rot (R.rot d))) := by
    dsimp only [T]; rw [sum_insert (by simp [h12, h13]), sum_insert (by simp [h23]),
      sum_singleton, add_assoc]
  rw [← hsum_T, ← hT_eq, show (Finset.univ.filter fun f : Face R ↦ v ∈ faceVertSet R f).sum c_full =
      (Finset.univ.filter fun f : Face R ↦ v ∈ faceVertSet R f ∧ f ≠ f_out).sum c_full from
    (Finset.sum_subset (fun f hf ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hf).2.1⟩)
      fun f hf hnot ↦ by
        rw [show f = f_out by by_contra h; exact hnot (mem_filter.mpr ⟨mem_univ _,
          (mem_filter.mp hf).2, h⟩), hc_out]).symm]
  exact Finset.sum_bij (fun (g : InternalFace R f_out) _ ↦ g.val)
    (fun g hg ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hg).2, g.prop⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun f hf ↦ ⟨⟨f, (mem_filter.mp hf).2.2⟩, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hf).2.1⟩,
      rfl⟩)
    (fun g _ ↦ (hc_in g).symm)
private lemma walk_length_pos_of_ne {G : SimpleGraph V} {a b : V} (p : G.Walk a b) (h : a ≠ b) :
    0 < p.length := by cases p with | nil => exact (h rfl).elim | cons _ _ => simp
private lemma exists_adj_mem_walk_edges {G : SimpleGraph V} :
    ∀ {a b : V} (p : G.Walk a b), 0 < p.length → ∀ {v : V}, v ∈ p.support →
      ∃ w : V, G.Adj v w ∧ s(v, w) ∈ p.edges
  | _, _, .nil, hlen, _, _ => by simp at hlen
  | a, _, .cons (v := x) hax .nil, _, v, hv => by
    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl; exacts [⟨x, hax, by simp⟩, ⟨a, hax.symm, by simp [Sym2.eq_swap]⟩]
  | _, _, .cons (v := x) hax (.cons hxy s), _, v, hv => by
    rw [Walk.support_cons] at hv; rcases List.mem_cons.mp hv with rfl | hvr
    · exact ⟨x, hax, by simp⟩
    · obtain ⟨w, hvw, he⟩ := exists_adj_mem_walk_edges (Walk.cons hxy s) (by simp) hvr
      exact ⟨w, hvw, List.mem_cons_of_mem _ he⟩
private lemma walk_endpoints_mem_support_of_mem_edges {G : SimpleGraph V} :
    ∀ {a b : V} (p : G.Walk a b) {x y : V}, s(x, y) ∈ p.edges → x ∈ p.support ∧ y ∈ p.support
  | _, _, .nil, _, _, he => by simp at he
  | _, _, .cons _ r, x, y, he => by
    rw [Walk.edges_cons, List.mem_cons] at he; rcases he with heq | her
    · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨by simp, List.mem_cons_of_mem _ (Walk.start_mem_support r)⟩
      · exact ⟨List.mem_cons_of_mem _ (Walk.start_mem_support r), by simp⟩
    · obtain ⟨hx, hy⟩ := walk_endpoints_mem_support_of_mem_edges r her
      exact ⟨List.mem_cons_of_mem _ hx, List.mem_cons_of_mem _ hy⟩
private lemma disjoint_of_sym2_fst {S₁ S₂ : Set (Sym2 V)} {U₁ U₂ : Set V}
    (h₁ : ∀ x y, s(x, y) ∈ S₁ → x ∈ U₁) (h₂ : ∀ x y, s(x, y) ∈ S₂ → x ∈ U₂)
    (hd : Disjoint U₁ U₂) : Disjoint S₁ S₂ :=
  Set.disjoint_left.mpr fun e he1 he2 ↦ by
    induction e using Sym2.ind with
    | _ x y => exact Set.disjoint_left.mp hd (h₁ x y he1) (h₂ x y he2)
private lemma zebra_cycle_vertex_comb_eval [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (h2 : G.IsVertexConnected 2) (hcub : G.IsRegularOfDegree 3) {R : G.RotationScheme}
    (hR : G.IsPlanarMap R) {f_out : Face R} (Z : ZebraStruct R f_out) {E_cyc : Set (Sym2 V)}
    {φ : Face R → Bool} (hφ : ∀ d : G.Dart, φ (faceOf R d.symm) ≠ φ (faceOf R d) ↔
      d.edge ∈ E_cyc ∪ ⋃ j, {e | e ∈ (Z.pathWalk j).edges})
    (c : InternalFace R f_out → ZMod 3) (c_full : Face R → ZMod 3) (hc_out : c_full f_out = 0)
    (hc_in : ∀ f : InternalFace R f_out, c_full f.val = c f)
    (hc_def : ∀ f : Face R, (f ∈ Z.zebraFaceBody → c_full f = (if φ f then 1 else -1)) ∧
      (f ∉ Z.zebraFaceBody → c_full f = 0)) {C : List V} (hC : IsSimpleCycle G C)
    (hcross : ∀ d : G.Dart, d.edge ∈ SimpleGraph.cycleEdgeSet C →
      (faceOf R d ∈ Z.zebraFaceBody ↔ faceOf R d.symm ∉ Z.zebraFaceBody)) {v : V} (hvC : v ∈ C)
    (honly_C : ∀ d : G.Dart, d.fst = v → d.edge ∈ E_cyc → d.edge ∈ SimpleGraph.cycleEdgeSet C)
    (hnot_path_int : ∀ j, v ∉ (Z.pathWalk j).support.tail.dropLast) :
    (v ∈ Z.chosenVerts → mainSLEComb R f_out c v = 0) ∧
      (v ∉ Z.chosenVerts → mainSLEComb R f_out c v ≠ 0) := by
  have hrot_face : ∀ d : G.Dart, faceOf R (R.rot d) = faceOf R d.symm :=
    fun d ↦ by simpa using faceOf_rot_symm R d.symm
  obtain ⟨df, db, hff, hfb, hfwd, hbwd, hdf_ne_db⟩ := exists_fwd_bwd_dart_of_mem_simpleCycle hC hvC
  obtain ⟨hd1, hd2, hd3, hrot3, hout⟩ := outgoingDarts_cubic_orbit hcub R df
  have hrot3_eq : R.rot (R.rot (R.rot df)) = df := by
    simpa [pow_succ', Equiv.Perm.mul_apply] using hrot3
  have hdb_mem : db ∈ ({df, R.rot df, R.rot (R.rot df)} : Set G.Dart) := by
    rw [← hout]; exact hfb.trans hff.symm
  have hdf_cyc : df.edge ∈ SimpleGraph.cycleEdgeSet C := ⟨_, hfwd, rfl⟩
  have hdb_cyc := (SimpleGraph.dart_edge_mem_cycleEdgeSet_iff db).mpr (Or.inr hbwd)
  have hf₁_eq := hrot_face df; have hf₂_eq := hrot_face (R.rot df)
  have hf₀_eq : faceOf R df = faceOf R (R.rot (R.rot df)).symm := by
    rw [← hrot_face (R.rot (R.rot df)), hrot3_eq]
  have hcomb_v := mainSLEComb_eq_sum_three_faces h2 hcub hR f_out c c_full hc_out hc_in hff
  have hthird : ∀ (da dc dt : G.Dart), dt.fst = v → da.edge ∈ SimpleGraph.cycleEdgeSet C →
      dc.edge ∈ SimpleGraph.cycleEdgeSet C → dt ≠ df → dt ≠ db →
      ({d' : G.Dart | d'.fst = v} : Set G.Dart) = {da, dc, dt} →
      faceOf R da.symm = faceOf R dc → faceOf R dc.symm = faceOf R dt →
      faceOf R dt.symm = faceOf R da →
      c_full (faceOf R df) + c_full (faceOf R (R.rot df)) + c_full (faceOf R (R.rot (R.rot df))) =
        c_full (faceOf R da) + c_full (faceOf R dc) + c_full (faceOf R dt) →
      (v ∈ Z.chosenVerts → mainSLEComb R f_out c v = 0) ∧
        (v ∉ Z.chosenVerts → mainSLEComb R f_out c v ≠ 0) := by
    intro da dc dt hdt_f hda_c hdc_c hdt_nf hdt_nb hset_v hf_ac hf_ct hf_ta hperm
    rw [hcomb_v, hperm]; have hdt_notC : dt.edge ∉ SimpleGraph.cycleEdgeSet C := fun hm ↦ by
      rcases SimpleGraph.dart_edge_mem_cycleEdgeSet_eq_fwd_or_bwd hC.2.1
        (hfb.trans hff.symm) (hdt_f.trans hff.symm) hfwd hbwd hm with rfl | rfl
      · exact hdt_nf rfl
      · exact hdt_nb rfl
    have hcr_a := hcross da hda_c; rw [hf_ac] at hcr_a
    have hcr_c := hcross dc hdc_c; rw [hf_ct] at hcr_c; refine ⟨fun hvW ↦ ?_, fun hv_notW ↦ ?_⟩
    · have hvW' := hvW; rw [Z.chosenVerts_eq_endpoints, Set.mem_iUnion] at hvW'
      obtain ⟨j, hj_end⟩ := hvW'; have hv_sup_j : v ∈ (Z.pathWalk j).support := by
        rcases Set.mem_insert_iff.mp hj_end with rfl | h2
        · exact Walk.start_mem_support _
        · rw [Set.mem_singleton_iff.mp h2]; exact Walk.end_mem_support _
      obtain ⟨w, hvw, he_j⟩ := exists_adj_mem_walk_edges (Z.pathWalk j)
        (walk_length_pos_of_ne (Z.pathWalk j) (Z.pathStart_ne_pathEnd j)) hv_sup_j
      let dp : G.Dart := ⟨(v, w), hvw⟩
      have hdp_in : faceOf R dp ∈ Z.zebraFaceBody ∧ faceOf R dp.symm ∈ Z.zebraFaceBody := by
        have he_d := he_j; rw [Walk.edges_eq_map_darts, List.mem_map] at he_d
        obtain ⟨d', hd', hd'_edge⟩ := he_d
        rcases (SimpleGraph.dart_edge_eq_iff dp d').mp hd'_edge.symm with hdeq | hdeq
        · rw [hdeq]; exact Z.path_dart_mem_faceBody j d' hd'
        · rw [hdeq, Dart.symm_symm]; exact (Z.path_dart_mem_faceBody j d' hd').symm
      have hdp_notC : dp.edge ∉ SimpleGraph.cycleEdgeSet C := fun hm ↦
        ((hcross dp hm).mp hdp_in.1) hdp_in.2
      have hdp_mem : dp ∈ ({da, dc, dt} : Set G.Dart) := by rw [← hset_v]; rfl
      have hdp_eq_dt : dp = dt := by
        rcases hdp_mem with hpa | hpc | hpt
        · exact (hdp_notC (hpa ▸ hda_c)).elim
        · exact (hdp_notC (hpc ▸ hdc_c)).elim
        · exact hpt
      have hft_in := hdp_eq_dt ▸ hdp_in.1; have hfa_in := hf_ta ▸ hdp_eq_dt ▸ hdp_in.2
      have hdt_E : dt.edge ∈ E_cyc ∪ ⋃ j', {e | e ∈ (Z.pathWalk j').edges} :=
        hdp_eq_dt ▸ Or.inr (Set.mem_iUnion.mpr ⟨j, he_j⟩)
      rw [(hc_def (faceOf R da)).1 hfa_in, (hc_def (faceOf R dc)).2 (hcr_a.mp hfa_in),
        (hc_def (faceOf R dt)).1 hft_in, add_zero]
      exact zmod3_opp_signs _ _ (hf_ta ▸ (hφ dt).mpr hdt_E)
    · have hdt_notE : dt.edge ∉ E_cyc ∪ ⋃ j, {e | e ∈ (Z.pathWalk j).edges} := by
        rintro (hecyc | hep)
        · exact hdt_notC (honly_C dt hdt_f hecyc)
        · rw [Set.mem_iUnion] at hep; obtain ⟨j, hej⟩ := hep
          have hv_sup := hdt_f ▸ (walk_endpoints_mem_support_of_mem_edges (Z.pathWalk j) hej).1
          rcases walk_mem_support_cases (Z.pathWalk j) (Z.pathStart_ne_pathEnd j) hv_sup with
            rfl | rfl | hv_int
          · exact hv_notW (Z.chosenVerts_eq_endpoints ▸ Set.mem_iUnion.mpr ⟨j, by simp⟩)
          · exact hv_notW (Z.chosenVerts_eq_endpoints ▸ Set.mem_iUnion.mpr ⟨j, by simp⟩)
          · exact hnot_path_int j hv_int
      have hφ_eq : φ (faceOf R da) = φ (faceOf R dt) := by
        by_contra hne; exact hdt_notE ((hφ dt).mp (hf_ta.symm ▸ hne))
      by_cases hfc_in : faceOf R dc ∈ Z.zebraFaceBody
      · rw [(hc_def (faceOf R da)).2 (fun h ↦ (hcr_a.mp h) hfc_in),
          (hc_def (faceOf R dc)).1 hfc_in, (hc_def (faceOf R dt)).2 (hcr_c.mp hfc_in),
          zero_add, add_zero]
        cases φ (faceOf R dc) <;> decide
      · have hft_in : faceOf R dt ∈ Z.zebraFaceBody := by
          by_contra hft_out; exact hfc_in (hcr_c.mpr hft_out)
        rw [(hc_def (faceOf R da)).1 (hcr_a.mpr hfc_in), (hc_def (faceOf R dc)).2 hfc_in,
          (hc_def (faceOf R dt)).1 hft_in, add_zero, hφ_eq]
        exact zmod3_same_signs_ne_zero _
  have hout_v := hff ▸ hout; rcases hdb_mem with rfl | hdb_rot1 | hdb_rot2
  · exact (hdf_ne_db rfl).elim
  · exact hthird df (R.rot df) (R.rot (R.rot df)) (((R.fst_rot _).trans (R.fst_rot df)).trans hff)
      hdf_cyc (hdb_rot1 ▸ hdb_cyc) hd2.symm (hdb_rot1 ▸ hd3.symm) hout_v
      hf₁_eq.symm hf₂_eq.symm hf₀_eq.symm rfl
  · have hperm_set : ({df, R.rot df, R.rot (R.rot df)} : Set G.Dart) =
        {R.rot (R.rot df), df, R.rot df} := by
      ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    exact hthird (R.rot (R.rot df)) df (R.rot df) ((R.fst_rot df).trans hff)
      (hdb_rot2 ▸ hdb_cyc) hdf_cyc hd1.symm (hdb_rot2 ▸ hd3) (hout_v.trans hperm_set)
      hf₀_eq.symm hf₁_eq.symm hf₂_eq.symm (by abel)

/-- Every `Z : ZebraStruct R f_out` on a finite `2`-vertex-connected cubic planar map `(G, R)` is
realized as `mainSLECombSupport R f_out c` for a nonzero combination `c` whose support on internal
faces is `Z.zebraFaceBody`. -/
theorem exists_nonzero_comb_of_zebraStruct [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (h2 : G.IsVertexConnected 2) (hcub : G.IsRegularOfDegree 3) {R : G.RotationScheme}
    (hR : G.IsPlanarMap R) {f_out : Face R} (Z : ZebraStruct R f_out) :
    ∃ c : InternalFace R f_out → ZMod 3, c ≠ 0 ∧
      (∀ f : InternalFace R f_out, c f ≠ 0 ↔ f.val ∈ Z.zebraFaceBody) ∧
      Z.zebraSet = mainSLECombSupport R f_out c := by
  classical
  have hconn := connected_of_twoConnected h2
  obtain ⟨A₀, hA₀_sub, hA₀_par⟩ :=
    exists_alternating_cycle_arcs G Z.isSimpleCycle_outer Z.chosenVerts Z.even_chosen_outer
  have hex_hole : ∀ i : Fin Z.numHoles, ∃ A ⊆ SimpleGraph.cycleEdgeSet (Z.holeCycle i),
      ∀ v : V, edgeParity G A v = if v ∈ Z.chosenVerts ∧ v ∈ Z.holeCycle i then 1 else 0 :=
    fun i ↦ exists_alternating_cycle_arcs G (Z.isSimpleCycle_hole i) Z.chosenVerts
      (Z.even_chosen_hole i)
  let A_hole : Fin Z.numHoles → Set (Sym2 V) := fun i ↦ Classical.choose (hex_hole i)
  have hA_hole_sub : ∀ i, A_hole i ⊆ SimpleGraph.cycleEdgeSet (Z.holeCycle i) :=
    fun i ↦ (Classical.choose_spec (hex_hole i)).1
  have hA_hole_par : ∀ i v,
      edgeParity G (A_hole i) v = if v ∈ Z.chosenVerts ∧ v ∈ Z.holeCycle i then 1 else 0 :=
    fun i ↦ (Classical.choose_spec (hex_hole i)).2
  let B_path : Fin Z.numPaths → Set (Sym2 V) := fun j ↦ {e | e ∈ (Z.pathWalk j).edges}
  have houter_edge_cross : ∀ d : G.Dart, d.edge ∈ SimpleGraph.cycleEdgeSet Z.outerCycle →
      (faceOf R d ∈ Z.zebraFaceBody ↔ faceOf R d.symm ∉ Z.zebraFaceBody) := fun d hd ↦ by
    have hflip := (isCycleSide_cycleDartSide hR Z.isSimpleCycle_outer).2.2.1 d hd
    have hno_hole : ∀ d' : G.Dart, d'.fst ∈ Z.outerCycle →
        ∀ i, faceOf R d' ∉ cycleInternalFaces R f_out (Z.holeCycle i) := fun d' hd' i hfi ↦ by
      have hdom : d'.fst ∈ {u : V | u ∈ Z.holeCycle i} ∪
          cycleInternalVerts R f_out (Z.holeCycle i) := by
        rw [cycle_union_cycleInternalVerts_eq_biUnion hR f_out (Z.isSimpleCycle_hole i)]
        exact Set.mem_biUnion hfi ⟨d', rfl, rfl⟩
      exact (Z.hole_union_subset_outer hconn hR i hdom).2 hd'
    obtain ⟨hd_fst, hd_snd⟩ := SimpleGraph.mem_of_mem_cycleEdgeSet hd
    have h_iff : ∀ d' : G.Dart, d'.fst ∈ Z.outerCycle → (faceOf R d' ∈ Z.zebraFaceBody ↔
          cycleDartSide R Z.outerCycle d' ≠ cycleFaceSide R Z.outerCycle f_out) := fun d' hd' ↦
      ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun hU ↦ by
        rw [Set.mem_iUnion] at hU; obtain ⟨i, hi⟩ := hU; exact hno_hole d' hd' i hi⟩⟩
    rw [h_iff d hd_fst, h_iff d.symm hd_snd, hflip]
    cases cycleDartSide R Z.outerCycle d <;> cases cycleFaceSide R Z.outerCycle f_out <;> decide
  have hhole_edge_cross : ∀ (i : Fin Z.numHoles) (d : G.Dart),
      d.edge ∈ SimpleGraph.cycleEdgeSet (Z.holeCycle i) →
      (faceOf R d ∈ Z.zebraFaceBody ↔ faceOf R d.symm ∉ Z.zebraFaceBody) := fun i d hd ↦ by
    have hflip := (isCycleSide_cycleDartSide hR (Z.isSimpleCycle_hole i)).2.2.1 d hd
    obtain ⟨hd_fst, hd_snd⟩ := SimpleGraph.mem_of_mem_cycleEdgeSet hd
    have h_iff : ∀ d' : G.Dart, d'.fst ∈ Z.holeCycle i → (faceOf R d' ∈ Z.zebraFaceBody ↔
          cycleDartSide R (Z.holeCycle i) d' = cycleFaceSide R (Z.holeCycle i) f_out) := by
      intro d' hd'; have hv_in₀ := Z.hole_subset_internal i hd'
      have h0 := (mem_cycleInternalVerts_iff_faceOf_mem hR f_out Z.isSimpleCycle_outer
        hv_in₀.2 rfl).mp hv_in₀
      have hoth : ∀ i' ≠ i, faceOf R d' ∉ cycleInternalFaces R f_out (Z.holeCycle i') := by
        intro i' hii' hfi'
        have hdom' : d'.fst ∈ {u : V | u ∈ Z.holeCycle i'} ∪
            cycleInternalVerts R f_out (Z.holeCycle i') := by
          rw [cycle_union_cycleInternalVerts_eq_biUnion hR f_out (Z.isSimpleCycle_hole i')]
          exact Set.mem_biUnion hfi' ⟨d', rfl, rfl⟩
        exact Set.disjoint_left.mp (Z.pairwise_disjoint_holes (Ne.symm hii')) (Or.inl hd') hdom'
      simp only [ZebraStruct.zebraFaceBody, Set.mem_sdiff, h0, true_and, Set.mem_iUnion, not_exists]
      refine ⟨fun hall ↦ not_not.mp (hall i), fun heq i' hfi' ↦ ?_⟩; by_cases hii' : i' = i
      · subst hii'; exact hfi' heq
      · exact hoth i' hii' hfi'
    rw [h_iff d hd_fst, h_iff d.symm hd_snd, hflip]
    cases cycleDartSide R (Z.holeCycle i) d <;>
      cases cycleFaceSide R (Z.holeCycle i) f_out <;> decide
  have hdisj_A0_Ah : ∀ i, Disjoint A₀ (A_hole i) := fun i ↦
    disjoint_of_sym2_fst (U₁ := {v | v ∈ Z.outerCycle}) (U₂ := {v | v ∈ Z.holeCycle i})
      (fun _ _ h ↦ (SimpleGraph.mem_of_mem_cycleEdgeSet (hA₀_sub h)).1)
      (fun _ _ h ↦ (SimpleGraph.mem_of_mem_cycleEdgeSet (hA_hole_sub i h)).1)
      (Set.disjoint_left.mpr fun _ h0 hi ↦ (Z.hole_subset_internal i hi).2 h0)
  have hdisj_Ah : Pairwise fun i₁ i₂ ↦ Disjoint (A_hole i₁) (A_hole i₂) := fun i₁ i₂ hne ↦
    disjoint_of_sym2_fst
      (fun _ _ h ↦ Or.inl (SimpleGraph.mem_of_mem_cycleEdgeSet (hA_hole_sub i₁ h)).1)
      (fun _ _ h ↦ Or.inl (SimpleGraph.mem_of_mem_cycleEdgeSet (hA_hole_sub i₂ h)).1)
      (Z.pairwise_disjoint_holes hne)
  have hdisj_Bp : Pairwise fun j₁ j₂ ↦ Disjoint (B_path j₁) (B_path j₂) := fun j₁ j₂ hne ↦
    disjoint_of_sym2_fst (fun _ _ h ↦ (walk_endpoints_mem_support_of_mem_edges (Z.pathWalk j₁) h).1)
      (fun _ _ h ↦ (walk_endpoints_mem_support_of_mem_edges (Z.pathWalk j₂) h).1)
      (Z.pairwise_disjoint_paths hne)
  have hpath_not_cyc : ∀ j e, e ∈ B_path j → e ∉ SimpleGraph.cycleEdgeSet Z.outerCycle ∧
      ∀ i, e ∉ SimpleGraph.cycleEdgeSet (Z.holeCycle i) := fun j e he ↦ by
    have he' : e ∈ (Z.pathWalk j).edges := he
    rw [Walk.edges_eq_map_darts, List.mem_map] at he'; obtain ⟨d, hd, rfl⟩ := he'
    obtain ⟨hd_in, hds_in⟩ := Z.path_dart_mem_faceBody j d hd
    exact ⟨fun h0 ↦ ((houter_edge_cross d h0).mp hd_in) hds_in,
      fun i hi ↦ ((hhole_edge_cross i d hi).mp hd_in) hds_in⟩
  let E_cyc := A₀ ∪ ⋃ i, A_hole i; let E_paths := ⋃ j, B_path j; let E_alt := E_cyc ∪ E_paths
  have hdisj_cyc_paths : Disjoint E_cyc E_paths := Set.disjoint_left.mpr fun e hec hep ↦ by
    rw [Set.mem_iUnion] at hep; obtain ⟨j, hej⟩ := hep; rcases hec with he0 | hei
    · exact (hpath_not_cyc j e hej).1 (hA₀_sub he0)
    · rw [Set.mem_iUnion] at hei; obtain ⟨i, hei⟩ := hei
      exact (hpath_not_cyc j e hej).2 i (hA_hole_sub i hei)
  have hE_alt_sub : E_alt ⊆ G.edgeSet := by
    rintro e ((he0 | hei) | hep)
    · exact SimpleGraph.cycleEdgeSet_subset_edgeSet Z.isSimpleCycle_outer.1
        Z.isSimpleCycle_outer.2.1 Z.isSimpleCycle_outer.2.2 (hA₀_sub he0)
    · rw [Set.mem_iUnion] at hei; obtain ⟨i, hei⟩ := hei
      exact SimpleGraph.cycleEdgeSet_subset_edgeSet (Z.isSimpleCycle_hole i).1
        (Z.isSimpleCycle_hole i).2.1 (Z.isSimpleCycle_hole i).2.2 (hA_hole_sub i hei)
    · rw [Set.mem_iUnion] at hep; obtain ⟨j, hej⟩ := hep
      exact Walk.edges_subset_edgeSet (Z.pathWalk j) hej
  have hE_alt_even : ∀ v : V, edgeParity G E_alt v = 0 := fun v ↦ by
    have hpar_cyc : edgeParity G E_cyc v = if v ∈ Z.chosenVerts then 1 else 0 := by
      rw [edgeParity_union_of_disjoint G (Set.disjoint_iUnion_right.mpr hdisj_A0_Ah), hA₀_par v,
        edgeParity_iUnion_of_pairwise_disjoint G A_hole hdisj_Ah v]
      simp_rw [hA_hole_par]; rw [zmod2_sum_ite_unique _ fun i₁ i₂ h1 h2 ↦ by
        by_contra hne
        exact Set.disjoint_left.mp (Z.pairwise_disjoint_holes hne) (Or.inl h1.2) (Or.inl h2.2)]
      by_cases hvW : v ∈ Z.chosenVerts
      · rcases Z.chosenVerts_subset hvW with hv0 | hvh
        · have hv0' : v ∈ Z.outerCycle := hv0
          simp [hvW, hv0', show ∀ i, v ∉ Z.holeCycle i from
            fun i hi ↦ (Z.hole_subset_internal i hi).2 hv0']
        · rw [Set.mem_iUnion] at hvh; obtain ⟨i₀, hvi₀⟩ := hvh
          have hvi₀' : v ∈ Z.holeCycle i₀ := hvi₀
          simp [hvW, show v ∉ Z.outerCycle from (Z.hole_subset_internal i₀ hvi₀').2,
            show ∃ i, v ∈ Z.holeCycle i from ⟨i₀, hvi₀'⟩]
      · simp [hvW]
    have hpar_paths : edgeParity G E_paths v = if v ∈ Z.chosenVerts then 1 else 0 := by
      rw [edgeParity_iUnion_of_pairwise_disjoint G B_path hdisj_Bp v]
      have hp_each : ∀ j : Fin Z.numPaths, edgeParity G (B_path j) v =
          if v = Z.pathStart j ∨ v = Z.pathEnd j then 1 else 0 := fun j ↦ by
        rw [edgeParity_path_edges G (Z.pathWalk j) (Z.isPath_pathWalk j) v]
        have hne := Z.pathStart_ne_pathEnd j; by_cases h1 : v = Z.pathStart j
        · subst h1; simp [hne]
        · by_cases h2 : v = Z.pathEnd j
          · subst h2; simp [hne.symm]
          · simp [h1, h2]
      simp_rw [hp_each]
      have hmem_end : ∀ {j}, v = Z.pathStart j ∨ v = Z.pathEnd j → v ∈ (Z.pathWalk j).support := by
        rintro j (rfl | rfl); exacts [Walk.start_mem_support _, Walk.end_mem_support _]
      rw [zmod2_sum_ite_unique _ fun j₁ j₂ h1 h2 ↦ by
        by_contra hne
        exact Set.disjoint_left.mp (Z.pairwise_disjoint_paths hne) (hmem_end h1) (hmem_end h2)]
      simp [show (∃ j, v = Z.pathStart j ∨ v = Z.pathEnd j) ↔ v ∈ Z.chosenVerts by
        rw [Z.chosenVerts_eq_endpoints]; simp]
    rw [edgeParity_union_of_disjoint G hdisj_cyc_paths, hpar_cyc, hpar_paths, zmod2_add_self]
  obtain ⟨φ, hφ⟩ := exists_face_coloring_of_even_edges hR hE_alt_sub hE_alt_even
  let c_full : Face R → ZMod 3 := fun f ↦
    if f ∈ Z.zebraFaceBody then (if φ f then 1 else -1) else 0
  let c : InternalFace R f_out → ZMod 3 := fun f ↦ c_full f.val
  have hc_out : c_full f_out = 0 := by
    simp [c_full, show f_out ∉ Z.zebraFaceBody from fun h ↦
      notMem_cycleInternalFaces_self R f_out Z.outerCycle h.1]
  have hc_def : ∀ f : Face R, (f ∈ Z.zebraFaceBody → c_full f = (if φ f then 1 else -1)) ∧
      (f ∉ Z.zebraFaceBody → c_full f = 0) :=
    fun f ↦ ⟨fun h ↦ by simp [c_full, h], fun h ↦ by simp [c_full, h]⟩
  have hc_iff : ∀ f : InternalFace R f_out, c f ≠ 0 ↔ f.val ∈ Z.zebraFaceBody := fun f ↦ by
    dsimp only [c, c_full]; by_cases hf : f.val ∈ Z.zebraFaceBody
    · simp only [hf, ↓reduceIte, iff_true]; cases φ f.val <;> decide
    · simp [hf]
  have hc_ne : c ≠ 0 := by
    obtain ⟨f₀, hf₀⟩ := Z.zebraFaceBody_nonempty hconn hR
    have hf₀_ne : f₀ ≠ f_out :=
      fun h ↦ notMem_cycleInternalFaces_self R f_out Z.outerCycle (h ▸ hf₀.1)
    intro h0; exact (hc_iff ⟨f₀, hf₀_ne⟩).mpr hf₀ (congrFun h0 ⟨f₀, hf₀_ne⟩)
  refine ⟨c, hc_ne, hc_iff, ?_⟩
  have hrot_face : ∀ d : G.Dart, faceOf R (R.rot d) = faceOf R d.symm :=
    fun d ↦ by simpa using faceOf_rot_symm R d.symm
  ext v; rw [mem_mainSLECombSupport_iff]; by_cases hv_out : v ∈ Z.outerCycle
  · have honly₀ : ∀ d : G.Dart, d.fst = v → d.edge ∈ E_cyc →
        d.edge ∈ SimpleGraph.cycleEdgeSet Z.outerCycle := by
      rintro d hdf (he0 | hei)
      · exact hA₀_sub he0
      · rw [Set.mem_iUnion] at hei; obtain ⟨i, hei⟩ := hei
        exact ((Z.hole_subset_internal i
          (hdf ▸ (SimpleGraph.mem_of_mem_cycleEdgeSet (hA_hole_sub i hei)).1)).2 hv_out).elim
    obtain ⟨hW, hnW⟩ := zebra_cycle_vertex_comb_eval h2 hcub hR Z hφ c c_full hc_out (fun _ ↦ rfl)
      hc_def Z.isSimpleCycle_outer houter_edge_cross hv_out honly₀
      (fun j hvj ↦ (Z.path_internal_subset j v hvj).1.2 hv_out)
    by_cases hvW : v ∈ Z.chosenVerts
    · exact ⟨fun hZ ↦ (hZ.2 hvW).elim, fun hne ↦ (hne (hW hvW)).elim⟩
    · exact ⟨fun _ ↦ hnW hvW, fun _ ↦ ⟨Or.inl (Or.inl hv_out), hvW⟩⟩
  · by_cases hv_hole : ∃ i, v ∈ Z.holeCycle i
    · obtain ⟨i₀, hvi₀⟩ := hv_hole
      have honly_i : ∀ d : G.Dart, d.fst = v → d.edge ∈ E_cyc →
          d.edge ∈ SimpleGraph.cycleEdgeSet (Z.holeCycle i₀) := by
        rintro d hdf (he0 | hei)
        · exact ((Z.hole_subset_internal i₀ hvi₀).2
            (hdf ▸ (SimpleGraph.mem_of_mem_cycleEdgeSet (hA₀_sub he0)).1)).elim
        · rw [Set.mem_iUnion] at hei; obtain ⟨i, hei⟩ := hei
          have hvi := hdf ▸ (SimpleGraph.mem_of_mem_cycleEdgeSet (hA_hole_sub i hei)).1
          by_cases hii₀ : i = i₀
          · subst hii₀; exact hA_hole_sub i hei
          · exact (Set.disjoint_left.mp (Z.pairwise_disjoint_holes hii₀)
              (Or.inl hvi) (Or.inl hvi₀)).elim
      obtain ⟨hW, hnW⟩ := zebra_cycle_vertex_comb_eval h2 hcub hR Z hφ c c_full hc_out (fun _ ↦ rfl)
        hc_def (Z.isSimpleCycle_hole i₀) (hhole_edge_cross i₀) hvi₀ honly_i
        (fun j hvj ↦ (Z.path_internal_subset j v hvj).2 (Set.mem_iUnion.mpr ⟨i₀, Or.inl hvi₀⟩))
      by_cases hvW : v ∈ Z.chosenVerts
      · exact ⟨fun hZ ↦ (hZ.2 hvW).elim, fun hne ↦ (hne (hW hvW)).elim⟩
      · exact ⟨fun _ ↦ hnW hvW, fun _ ↦ ⟨Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨i₀, hvi₀⟩)), hvW⟩⟩
    · push Not at hv_hole; have hv_notW : v ∉ Z.chosenVerts := fun hvW ↦ by
        rcases Z.chosenVerts_subset hvW with h0 | hi
        · exact hv_out h0
        · rw [Set.mem_iUnion] at hi; obtain ⟨i, hi⟩ := hi; exact hv_hole i hi
      obtain ⟨w, hvw⟩ := (G.degree_pos_iff_exists_adj v).mp (by rw [hcub.degree_eq v]; decide)
      let d₀ : G.Dart := ⟨(v, w), hvw⟩
      rw [mainSLEComb_eq_sum_three_faces h2 hcub hR f_out c c_full hc_out (fun _ ↦ rfl)
        (d := d₀) rfl]
      dsimp only [c_full]; by_cases hv_body : v ∈ Z.zebraBody
      · have hall_in : ∀ d : G.Dart, d.fst = v → faceOf R d ∈ Z.zebraFaceBody := fun d hd ↦ by
          obtain ⟨hv_dom₀, hv_no_h⟩ := hv_body
          refine ⟨(mem_cycleInternalVerts_iff_faceOf_mem hR f_out Z.isSimpleCycle_outer
            hv_out hd).mp (hv_dom₀.resolve_left hv_out), ?_⟩
          rw [Set.mem_iUnion]; rintro ⟨i, hfi⟩
          exact hv_no_h (Set.mem_iUnion.mpr ⟨i, (mem_cycleInternalVerts_iff_faceOf_mem hR f_out
            (Z.isSimpleCycle_hole i) (hv_hole i) hd).mpr hfi⟩)
        simp only [hall_in d₀ rfl, hall_in (R.rot d₀) (R.fst_rot d₀),
          hall_in (R.rot (R.rot d₀)) ((R.fst_rot _).trans (R.fst_rot d₀)), ↓reduceIte]
        by_cases hv_path : ∃ j, v ∈ (Z.pathWalk j).support
        · obtain ⟨j, hvj⟩ := hv_path
          refine ⟨fun _ ↦ ?_, fun _ ↦ ⟨Or.inr (Set.mem_iUnion.mpr ⟨j, hvj⟩), hv_notW⟩⟩
          rw [ne_eq, zmod3_sum_three_signs]; rintro ⟨heq01, heq12⟩
          obtain ⟨u, hvu, he_j⟩ := exists_adj_mem_walk_edges (Z.pathWalk j)
            (walk_length_pos_of_ne (Z.pathWalk j) (Z.pathStart_ne_pathEnd j)) hvj
          let dp : G.Dart := ⟨(v, u), hvu⟩
          have hfl := (hφ dp).mpr (Or.inr (Set.mem_iUnion.mpr ⟨j, he_j⟩))
          rw [← hrot_face dp] at hfl
          obtain ⟨_, _, _, hrot3, hout⟩ := outgoingDarts_cubic_orbit hcub R d₀
          have hrot3_eq : R.rot (R.rot (R.rot d₀)) = d₀ := by
            simpa [pow_succ', Equiv.Perm.mul_apply] using hrot3
          have hdp_out : dp ∈ ({d₀, R.rot d₀, R.rot (R.rot d₀)} : Set G.Dart) := by rw [← hout]; rfl
          rcases hdp_out with hdp | hdp | hdp
          · rw [hdp] at hfl; exact hfl heq01.symm
          · rw [hdp] at hfl; exact hfl heq12.symm
          · rw [hdp, hrot3_eq] at hfl; exact hfl (heq01.trans heq12)
        · push Not at hv_path; have hnotZ : v ∉ Z.zebraSet := by
            rintro ⟨(hv0 | hvh) | hvp, _⟩
            · exact hv_out hv0
            · rw [Set.mem_iUnion] at hvh; obtain ⟨i, hi⟩ := hvh; exact hv_hole i hi
            · rw [Set.mem_iUnion] at hvp; obtain ⟨j, hj⟩ := hvp; exact hv_path j hj
          have hno_E : ∀ d : G.Dart, d.fst = v → d.edge ∉ E_alt := by
            rintro d hdf ((he0 | hei) | hep)
            · exact hv_out (hdf ▸ (SimpleGraph.mem_of_mem_cycleEdgeSet (hA₀_sub he0)).1)
            · rw [Set.mem_iUnion] at hei; obtain ⟨i, hei⟩ := hei
              exact hv_hole i (hdf ▸ (SimpleGraph.mem_of_mem_cycleEdgeSet (hA_hole_sub i hei)).1)
            · rw [Set.mem_iUnion] at hep; obtain ⟨j, hej⟩ := hep
              exact hv_path j (hdf ▸ (walk_endpoints_mem_support_of_mem_edges (Z.pathWalk j) hej).1)
          have heq01 : φ (faceOf R d₀) = φ (faceOf R (R.rot d₀)) := by
            by_contra hne
            exact hno_E d₀ rfl ((hφ d₀).mp (by rw [← hrot_face d₀]; exact Ne.symm hne))
          have heq12 : φ (faceOf R (R.rot d₀)) = φ (faceOf R (R.rot (R.rot d₀))) := by
            by_contra hne; exact hno_E (R.rot d₀) (R.fst_rot d₀)
              ((hφ (R.rot d₀)).mp (by rw [← hrot_face (R.rot d₀)]; exact Ne.symm hne))
          simp [hnotZ, (zmod3_sum_three_signs _ _ _).mpr ⟨heq01, heq12⟩]
      · have hnotZ : v ∉ Z.zebraSet := fun hZ ↦ hv_body (Z.zebraSet_subset_zebraBody hconn hR hZ)
        have hall_out : ∀ d : G.Dart, d.fst = v → faceOf R d ∉ Z.zebraFaceBody :=
          fun d hd hfd ↦ hv_body (Z.zebraBody_eq_biUnion_faceVertSet hconn hR ▸
            Set.mem_biUnion hfd ⟨d, rfl, hd⟩)
        simp [hall_out d₀ rfl, hall_out (R.rot d₀) (R.fst_rot d₀),
          hall_out (R.rot (R.rot d₀)) ((R.fst_rot _).trans (R.fst_rot d₀)), hnotZ]

/-- Every zebra on a finite `2`-vertex-connected cubic planar map is a support of the main SLE. -/
theorem isMainSLESupport_of_isZebra [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (h2 : G.IsVertexConnected 2) (hcub : G.IsRegularOfDegree 3) {R : G.RotationScheme}
    (hR : G.IsPlanarMap R) {f_out : Face R} {S : Set V}
    (hZ : IsZebra R f_out S) : IsMainSLESupport R f_out S := by
  obtain ⟨Z, rfl⟩ := hZ; obtain ⟨c, _, _, hsupp⟩ := exists_nonzero_comb_of_zebraStruct h2 hcub hR Z
  exact ⟨c, hsupp⟩

end ZebraSupportConverse

/-! ### 4. Dual 3-Coloring of Zero-Support Combinations and Empty-Zebra Bipartiteness -/

section EmptyZebraBipartite
variable {V : Type*}
private lemma zmod3_diff_eq_of_sum_zero :
    ∀ x y z : ZMod 3, x + y + z = 0 → y - x = z - y ∧ z - y = x - z := by decide
private lemma zmod3_ne_zero_cases : ∀ x : ZMod 3, x ≠ 0 → x = 1 ∨ x = -1 := by decide

/-- If a nonzero linear combination `c` of equations in the main SLE on a finite
`2`-vertex-connected cubic planar map `(G, R)` has empty support, then `G` is bipartite. -/
theorem isBipartite_of_mainSLECombSupport_eq_empty [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h2 : G.IsVertexConnected 2) (hcub : G.IsRegularOfDegree 3)
    {R : G.RotationScheme} (hR : G.IsPlanarMap R) {f_out : Face R}
    {c : InternalFace R f_out → ZMod 3} (hc_ne : c ≠ 0)
    (hempty : mainSLECombSupport R f_out c = ∅) : G.IsBipartite := by
  classical
  have hconn := connected_of_twoConnected h2
  let c_full : Face R → ZMod 3 := fun f ↦ if hf : f ≠ f_out then c ⟨f, hf⟩ else 0
  have hc_out : c_full f_out = 0 := by simp [c_full]
  have hc_in : ∀ f : InternalFace R f_out, c_full f.val = c f := fun f ↦ by
    dsimp only [c_full]; rw [dite_eq_left_of_eq_true (eq_true f.prop)]; rfl
  have hrot_face : ∀ d : G.Dart, faceOf R (R.rot d) = faceOf R d.symm :=
    fun d ↦ by simpa using faceOf_rot_symm R d.symm
  let spinDiff : G.Dart → ZMod 3 := fun d ↦ c_full (faceOf R d.symm) - c_full (faceOf R d)
  have hdiff_symm : ∀ d : G.Dart, spinDiff d.symm = -spinDiff d := fun d ↦ by simp [spinDiff]
  have hdiff_rot : ∀ d : G.Dart, spinDiff (R.rot d) = spinDiff d ∧
      spinDiff (R.rot (R.rot d)) = spinDiff d := fun d ↦ by
    have hcomb0 : mainSLEComb R f_out c d.fst = 0 := by
      by_contra hne; have hm := mem_mainSLECombSupport_iff.mpr hne; rw [hempty] at hm; exact hm
    have hsum := mainSLEComb_eq_sum_three_faces h2 hcub hR f_out c c_full hc_out hc_in (d := d) rfl
    rw [hcomb0] at hsum; obtain ⟨h1, h2⟩ := zmod3_diff_eq_of_sum_zero _ _ _ hsum.symm
    obtain ⟨_, _, _, hrot3, _⟩ := outgoingDarts_cubic_orbit hcub R d
    have hrot3_eq : R.rot (R.rot (R.rot d)) = d := by
      simpa [pow_succ', Equiv.Perm.mul_apply] using hrot3
    have hs0 : spinDiff d = c_full (faceOf R (R.rot d)) - c_full (faceOf R d) := by
      dsimp only [spinDiff]; rw [hrot_face d]
    have hs1 : spinDiff (R.rot d) =
        c_full (faceOf R (R.rot (R.rot d))) - c_full (faceOf R (R.rot d)) := by
      dsimp only [spinDiff]; rw [hrot_face (R.rot d)]
    have hs2 : spinDiff (R.rot (R.rot d)) =
        c_full (faceOf R d) - c_full (faceOf R (R.rot (R.rot d))) := by
      dsimp only [spinDiff]; rw [← hrot_face (R.rot (R.rot d)), hrot3_eq]
    exact ⟨hs1.trans (h1.symm.trans hs0.symm), hs2.trans (h2.symm.trans (h1.symm.trans hs0.symm))⟩
  have hdiff_fst : ∀ d₁ d₂ : G.Dart, d₁.fst = d₂.fst → spinDiff d₁ = spinDiff d₂ := by
    intro d₁ d₂ hfst; have hd₂ : d₂ ∈ ({d₁, R.rot d₁, R.rot (R.rot d₁)} : Set G.Dart) := by
      rw [← (outgoingDarts_cubic_orbit hcub R d₁).2.2.2.2]; exact hfst.symm
    rcases hd₂ with rfl | rfl | rfl
    · rfl
    · exact (hdiff_rot d₁).1.symm
    · exact (hdiff_rot d₁).2.symm
  have hdiff_ne_zero : ∀ d₀ : G.Dart, spinDiff d₀ ≠ 0 := fun d₀ hd₀_zero ↦ by
    have hz_const := dart_const_of_fst_of_symm hconn (fun d ↦ spinDiff d == 0)
      (fun d₁ d₂ hf ↦ by simp [hdiff_fst d₁ d₂ hf]) (fun d ↦ by simp [hdiff_symm d])
    have hall_zero : ∀ d : G.Dart, c_full (faceOf R d.symm) = c_full (faceOf R d) := fun d ↦
      sub_eq_zero.mp (beq_iff_eq.mp ((hz_const d d₀).trans (beq_iff_eq.mpr hd₀_zero)))
    have hface_fst : ∀ d₁ d₂ : G.Dart, d₁.fst = d₂.fst →
        c_full (faceOf R d₁) = c_full (faceOf R d₂) := fun d₁ d₂ hfst ↦ by
      have hd₂ : d₂ ∈ ({d₁, R.rot d₁, R.rot (R.rot d₁)} : Set G.Dart) := by
        rw [← (outgoingDarts_cubic_orbit hcub R d₁).2.2.2.2]; exact hfst.symm
      rcases hd₂ with rfl | rfl | rfl
      · rfl
      · rw [hrot_face d₁, hall_zero d₁]
      · rw [hrot_face (R.rot d₁), hall_zero (R.rot d₁), hrot_face d₁, hall_zero d₁]
    obtain ⟨d_out, hd_out⟩ := faceOf_surjective R f_out
    apply hc_ne; funext ⟨f, hf⟩; obtain ⟨df, hdf⟩ := faceOf_surjective R f
    have heq : c_full (faceOf R df) = c_full (faceOf R d_out) :=
      dart_const_of_fst_of_symm hconn (fun d ↦ c_full (faceOf R d)) hface_fst hall_zero df d_out
    rw [hdf, hd_out, hc_out, hc_in ⟨f, hf⟩] at heq; exact heq
  let col : V → Fin 2 := fun v ↦ if ∃ d : G.Dart, d.fst = v ∧ spinDiff d = 1 then 0 else 1
  refine ⟨SimpleGraph.Coloring.mk col fun {u v} huv ↦ ?_⟩; let d : G.Dart := ⟨(u, v), huv⟩
  rcases zmod3_ne_zero_cases (spinDiff d) (hdiff_ne_zero d) with hd1 | hd_neg1
  · have hu : ∃ d' : G.Dart, d'.fst = u ∧ spinDiff d' = 1 := ⟨d, rfl, hd1⟩
    have hv : ¬ ∃ d' : G.Dart, d'.fst = v ∧ spinDiff d' = 1 := fun ⟨d', hd'_f, hd'_1⟩ ↦
      absurd (hd'_1.symm.trans (by rw [hdiff_fst d' d.symm hd'_f, hdiff_symm d, hd1])) (by decide)
    simp [col, hu, hv]
  · have hu : ¬ ∃ d' : G.Dart, d'.fst = u ∧ spinDiff d' = 1 := fun ⟨d', hd'_f, hd'_1⟩ ↦
      absurd (hd'_1.symm.trans ((hdiff_fst d' d hd'_f).trans hd_neg1)) (by decide)
    have hv : ∃ d' : G.Dart, d'.fst = v ∧ spinDiff d' = 1 :=
      ⟨d.symm, rfl, by rw [hdiff_symm d, hd_neg1, neg_neg]⟩
    simp [col, hu, hv]

/-- **Empty-zebra bipartiteness**: on a finite `2`-vertex-connected cubic planar map `(G, R)`,
the empty set `∅` is a zebra only if `G` is bipartite. -/
theorem isBipartite_of_isZebra_empty [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (h2 : G.IsVertexConnected 2) (hcub : G.IsRegularOfDegree 3) {R : G.RotationScheme}
    (hR : G.IsPlanarMap R) {f_out : Face R} (hZ : IsZebra R f_out ∅) : G.IsBipartite := by
  obtain ⟨Z, hZ_eq⟩ := hZ
  obtain ⟨c, hc_ne, _, hsupp⟩ := exists_nonzero_comb_of_zebraStruct h2 hcub hR Z
  exact isBipartite_of_mainSLECombSupport_eq_empty h2 hcub hR hc_ne (hsupp.symm.trans hZ_eq.symm)

end EmptyZebraBipartite

end Papers.arxiv_2411_15992
