module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Ghrist, Julian Gould, Miguel Lopez,
   "Lattice-Valued Bottleneck Duality", arXiv:2410.00315, https://arxiv.org/abs/2410.00315.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_00315.Defs
public import Papers.arxiv_2410_00315.BottleneckDuality
public import Mathlib.Basic.Real.Basic

/-!
# Bottleneck Duality Applications and Lattice-Valued Bottleneck Max-Flow Min-Cut

Formalization of Section 2.3 (Bottleneck Duality Applications and Birkhoff's Ring-of-Sets
Representation Theorem) and Section 3 (Lattice-Valued Bottleneck Max-Flow Min-Cut, Dead-End
Extension, and Secure Information Flows) of *Lattice-Valued Bottleneck Duality* (`arXiv:2410.00315`
by Robert Ghrist, Julian Gould, and Miguel Lopez), developed under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2410_00315.supply_chain_resource_duality`: supply chain resource-set duality in
  `Set R`, proving both `maxPathBottleneck = minCutBottleneckCap` and the explicit
  `(⋃ P ∈ N.paths, ⋂ e ∈ P.arcs, c e) = ⋂ C ∈ N.cuts, ⋃ e ∈ C.arcs, c e` identity.
* `Papers.arxiv_2410_00315.birkhoff_ring_of_sets_iff`,
  `Papers.arxiv_2410_00315.safeBundle`,
  `Papers.arxiv_2410_00315.packagingSublattice`,
  `Papers.arxiv_2410_00315.packagingSublattice_respects_safety`,
  `Papers.arxiv_2410_00315.packaging_safety_duality`: Birkhoff's representation theorem
  characterizing distributive lattices as rings of sets, together with the packaging-and-safety
  ring of sets and safety-preserving bottleneck duality.
* `Papers.arxiv_2410_00315.ComplianceInterval`,
  `Papers.arxiv_2410_00315.regulatory_compliance_duality`: the distributive bounded lattice of
  regulatory compliance intervals `[a, b] ⊆ [0, 1]` and its coordinatewise bottleneck duality.
* `Papers.arxiv_2410_00315.botCap`, `Papers.arxiv_2410_00315.pathFlow`,
  `Papers.arxiv_2410_00315.LatticeFlow.val_le_cutBottleneckCap`,
  `Papers.arxiv_2410_00315.lattice_bottleneck_max_flow_min_cut`,
  `Papers.arxiv_2410_00315.lattice_bottleneck_max_flow_min_cut_fintype`,
  `Papers.arxiv_2410_00315.lattice_bottleneck_max_flow_min_cut_iSup`:
  Lattice-Valued Bottleneck Max-Flow Min-Cut on general distributive lattices, finite distributive
  lattices, and complete distributive lattices.
* `Papers.arxiv_2410_00315.bottleneck_max_flow_min_cut_with_dead_ends`: extension of
  Lattice-Valued Bottleneck Max-Flow Min-Cut to finite acyclic digraphs with dead ends over
  lower-bounded distributive lattices.
* `Papers.arxiv_2410_00315.secure_information_flow_duality`,
  `Papers.arxiv_2410_00315.compliance_and_secure_flow_example`: two-dimensional confidentiality
  and reliability information flow duality on `I_C × I_R` and concrete multi-path sanity checks.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2410.00315`):
* Section 2.3.1: `supply_chain_resource_duality`.
* Section 2.3.2: `birkhoff_ring_of_sets_iff`,
  `safeBundle`, `packagingSublattice`, `packagingSublattice_respects_safety`,
  `packaging_safety_duality`.
* Section 2.3.3: `ComplianceInterval`, `regulatory_compliance_duality`.
* Section 3.1: `botCap`, `pathFlow`,
  `LatticeFlow.val_le_cutBottleneckCap`, `lattice_bottleneck_max_flow_min_cut`,
  `lattice_bottleneck_max_flow_min_cut_fintype`, `lattice_bottleneck_max_flow_min_cut_iSup`.
* Section 3.1: `zeroFlowBot`, `pathFlowBot`,
  `LatticeFlowBot.val_le_cutBottleneckCapBot`, `bottleneck_max_flow_min_cut_with_dead_ends`.
* Section 3.2.1: `secure_information_flow_duality`,
  `compliance_and_secure_flow_example`.

## Formalization Notes

None (note: the proof of `\label{thm:LVBMFMC}` in `main.tex:444-445` omits the weak flow-cut
inequality `val(ϕ) ≤ cap(C)`, which is supplied directly via topological induction in
`LatticeFlow.val_le_cutBottleneckCap`).
-/

public section

namespace Papers.arxiv_2410_00315

open PaperLib Relation TauCeti

/-! ### Supply Chain Resource Allocation, Birkhoff's Theorem, and Packaging Safety -/

/-- **Supply Chain Resource Allocation Duality**: for capacities `c : Arc N.digraph → Set R` valued
in subsets of a resource universe `R`, `maxPathBottleneck` equals `minCutBottleneckCap`, and both
coincide with the set-theoretic union-of-intersections and intersection-of-unions formulas. -/
theorem supply_chain_resource_duality {V R : Type*} [Finite V] (N : FlowNetwork V)
    (hP : N.paths.Nonempty) (c : Arc N.digraph → Set R) :
    maxPathBottleneck N hP c = minCutBottleneckCap N hP c ∧
      maxPathBottleneck N hP c = (⋃ P ∈ N.paths, ⋂ e ∈ P.arcs, c e) ∧
      minCutBottleneckCap N hP c = (⋂ C ∈ N.cuts, ⋃ e ∈ C.arcs, c e) ∧
      (⋃ P ∈ N.paths, ⋂ e ∈ P.arcs, c e) = ⋂ C ∈ N.cuts, ⋃ e ∈ C.arcs, c e := by
  have hdual := lattice_bottleneck_duality N hP c
  have hmax : maxPathBottleneck N hP c = ⋃ P ∈ N.paths, ⋂ e ∈ P.arcs, c e := by
    ext r; constructor
    · intro hr; by_contra hnot
      simp only [Set.mem_iUnion, Set.mem_iInter, not_exists, not_forall] at hnot
      have hle : maxPathBottleneck N hP c ≤ {x : R | x ≠ r} := by
        rw [maxPathBottleneck_le_iff]; intro P
        obtain ⟨e, he, hne⟩ := hnot P (N.mem_paths P)
        exact (pathBottleneck_le c N.source_ne_sink P (P.mem_arcs_iff.mp he)).trans
          fun x hx hxr ↦ hne (hxr ▸ hx)
      exact hle hr rfl
    · simp only [Set.mem_iUnion, Set.mem_iInter]; rintro ⟨P, _, hrP⟩
      have hle : {r} ≤ pathBottleneck c N.source_ne_sink P :=
        le_pathBottleneck_iff.mpr fun e he _ hx ↦
          Set.mem_singleton_iff.mp hx ▸ hrP e (P.mem_arcs_iff.mpr he)
      exact (hle.trans (pathBottleneck_le_maxPathBottleneck N hP c P)) rfl
  have hmin : minCutBottleneckCap N hP c = ⋂ C ∈ N.cuts, ⋃ e ∈ C.arcs, c e := by
    ext r; constructor
    · intro hr; simp only [Set.mem_iInter, Set.mem_iUnion]; intro C _
      have hrC := minCutBottleneckCap_le_cutBottleneckCap N hP c C hr
      by_contra hnot; push Not at hnot
      have hle : cutBottleneckCap c C (N.cut_arcs_nonempty hP C) ≤ {x : R | x ≠ r} :=
        cutBottleneckCap_le_iff.mpr fun e he _ hx hxr ↦
          hnot e (C.mem_arcs_iff.mpr he) (hxr ▸ hx)
      exact hle hrC rfl
    · simp only [Set.mem_iInter, Set.mem_iUnion]; intro hall
      have hle : {r} ≤ minCutBottleneckCap N hP c := by
        rw [le_minCutBottleneckCap_iff]; intro C x hx
        rcases Set.mem_singleton_iff.mp hx with rfl
        obtain ⟨e, he, hre⟩ := hall C (N.mem_cuts C)
        exact le_cutBottleneckCap c C (N.cut_arcs_nonempty hP C) (C.mem_arcs_iff.mp he) hre
      exact hle rfl
  exact ⟨hdual, hmax, hmin, hmax.symm.trans (hdual.trans hmin)⟩

/-- **Birkhoff's Ring-of-Sets Representation Theorem**: a lattice `L` is distributive if and only
if it is order-isomorphic to a sublattice (ring of sets closed under binary unions and
intersections) of `Set X` for some set `X`. -/
theorem birkhoff_ring_of_sets_iff.{u} {L : Type u} [Lattice L] :
    IsDistribLattice L ↔ ∃ (X : Type u) (R : Sublattice (Set X)), Nonempty (L ≃o R) :=
  Order.isDistribLattice_iff_exists_sublattice_set

/-- The elementary safe resource-packaging bundle `{inl r} ∪ (inr '' req r) ⊆ R ⊕ M` pairing a
resource `r : R` with all packaging materials `req r ⊆ M` required to transport `r`. -/
def safeBundle {R M : Type*} (req : R → Set M) (r : R) : Set (R ⊕ M) :=
  {Sum.inl r} ∪ (Sum.inr '' req r)

lemma safeBundle_def {R M : Type*} (req : R → Set M) (r : R) :
    safeBundle req r = {Sum.inl r} ∪ (Sum.inr '' req r) := by rfl

@[simp] theorem mem_safeBundle_iff {R M : Type*} {req : R → Set M} {r : R} {x : R ⊕ M} :
    x ∈ safeBundle req r ↔ x = Sum.inl r ∨ ∃ m ∈ req r, Sum.inr m = x := by
  simp [safeBundle]

/-- The packaging-and-safety ring of sets in `Set (R ⊕ M)` generated under finite unions and
intersections by `{safeBundle req r | r : R}`. -/
def packagingSublattice {R M : Type*} (req : R → Set M) : Sublattice (Set (R ⊕ M)) :=
  Sublattice.ofIsSublattice (latticeClosure (Set.range (safeBundle req)))
    isSublattice_latticeClosure

lemma packagingSublattice_def {R M : Type*} (req : R → Set M) :
    packagingSublattice req =
      Sublattice.ofIsSublattice (latticeClosure (Set.range (safeBundle req)))
        isSublattice_latticeClosure := by rfl

@[simp] theorem mem_packagingSublattice_iff {R M : Type*} {req : R → Set M} {S : Set (R ⊕ M)} :
    S ∈ packagingSublattice req ↔ S ∈ latticeClosure (Set.range (safeBundle req)) := by
  simp [packagingSublattice]

/-- Every generator `safeBundle req r` belongs to `packagingSublattice req`. -/
theorem safeBundle_mem_packagingSublattice {R M : Type*} (req : R → Set M) (r : R) :
    safeBundle req r ∈ packagingSublattice req :=
  mem_packagingSublattice_iff.mpr (subset_latticeClosure ⟨r, rfl⟩)

/-- Every set in `packagingSublattice req` respects packaging requirements: whenever resource `r`
is present (`Sum.inl r ∈ S`), every required packaging material `m ∈ req r` is also present
(`Sum.inr m ∈ S`). -/
theorem packagingSublattice_respects_safety {R M : Type*} {req : R → Set M}
    (S : packagingSublattice req) {r : R} (hr : Sum.inl r ∈ (S : Set (R ⊕ M))) :
    ∀ m ∈ req r, Sum.inr m ∈ (S : Set (R ⊕ M)) := by
  have hS : (S : Set (R ⊕ M)) ∈ latticeClosure (Set.range (safeBundle req)) :=
    mem_packagingSublattice_iff.mp S.2
  revert r hr
  refine latticeClosure_sup_inf_induction
    (fun (A : Set (R ⊕ M)) _ ↦ ∀ {r : R}, Sum.inl r ∈ A → ∀ m ∈ req r, Sum.inr m ∈ A)
    ?_ ?_ ?_ hS
  · rintro _ ⟨r₀, rfl⟩ r hr m hm
    rcases mem_safeBundle_iff.mp hr with h_eq | ⟨_, _, h_bad⟩
    · injection h_eq with hrr
      subst hrr
      exact mem_safeBundle_iff.mpr (Or.inr ⟨m, hm, rfl⟩)
    · cases h_bad
  · intro A _ B _ ihA ihB r hr m hm
    rcases hr with hrA | hrB
    · exact Or.inl (ihA hrA m hm)
    · exact Or.inr (ihB hrB m hm)
  · intro A _ B _ ihA ihB r hr m hm
    exact ⟨ihA hr.1 m hm, ihB hr.2 m hm⟩

/-- **Packaging and Safety Bottleneck Duality**: bottleneck duality holds in the distributive
sublattice `packagingSublattice req`, and the common bottleneck value satisfies all packaging
safety requirements. -/
theorem packaging_safety_duality {V R M : Type*} [Finite V] (N : FlowNetwork V)
    (hP : N.paths.Nonempty) (req : R → Set M)
    (c : Arc N.digraph → packagingSublattice req) :
    maxPathBottleneck N hP c = minCutBottleneckCap N hP c ∧
      ∀ {r : R}, Sum.inl r ∈ ((maxPathBottleneck N hP c : packagingSublattice req) : Set (R ⊕ M)) →
        ∀ m ∈ req r,
          Sum.inr m ∈ ((maxPathBottleneck N hP c : packagingSublattice req) : Set (R ⊕ M)) :=
  ⟨lattice_bottleneck_duality N hP c, fun hr ↦ packagingSublattice_respects_safety _ hr⟩

/-! ### Regulatory Compliance Intervals -/

/-- A closed subinterval `[lower, upper] ⊆ [0, 1]` representing guaranteed and achievable
regulatory compliance levels. -/
@[ext]
structure ComplianceInterval where
  /-- Guaranteed minimum compliance level in `[0, 1]`. -/
  lower : Set.Icc (0 : ℝ) 1
  /-- Achievable maximum compliance level in `[0, 1]`. -/
  upper : Set.Icc (0 : ℝ) 1
  /-- Interval validity `lower ≤ upper`. -/
  lower_le_upper : lower ≤ upper

namespace ComplianceInterval

instance instDistribLattice : DistribLattice ComplianceInterval where
  le A B := A.lower ≤ B.lower ∧ A.upper ≤ B.upper
  le_refl A := ⟨le_rfl, le_rfl⟩
  le_trans _ _ _ h₁ h₂ := ⟨h₁.1.trans h₂.1, h₁.2.trans h₂.2⟩
  le_antisymm _ _ h₁ h₂ := ComplianceInterval.ext (le_antisymm h₁.1 h₂.1) (le_antisymm h₁.2 h₂.2)
  sup A B := ⟨A.lower ⊔ B.lower, A.upper ⊔ B.upper, sup_le_sup A.lower_le_upper B.lower_le_upper⟩
  le_sup_left _ _ := ⟨le_sup_left, le_sup_left⟩
  le_sup_right _ _ := ⟨le_sup_right, le_sup_right⟩
  sup_le _ _ _ h₁ h₂ := ⟨sup_le h₁.1 h₂.1, sup_le h₁.2 h₂.2⟩
  inf A B := ⟨A.lower ⊓ B.lower, A.upper ⊓ B.upper, inf_le_inf A.lower_le_upper B.lower_le_upper⟩
  inf_le_left _ _ := ⟨inf_le_left, inf_le_left⟩
  inf_le_right _ _ := ⟨inf_le_right, inf_le_right⟩
  le_inf _ _ _ h₁ h₂ := ⟨le_inf h₁.1 h₂.1, le_inf h₁.2 h₂.2⟩
  le_sup_inf _ _ _ := ⟨le_sup_inf, le_sup_inf⟩

@[simp] theorem le_iff (A B : ComplianceInterval) :
    A ≤ B ↔ A.lower ≤ B.lower ∧ A.upper ≤ B.upper := by rfl

instance instBoundedOrder : BoundedOrder ComplianceInterval where
  top := ⟨⟨1, by norm_num⟩, ⟨1, by norm_num⟩, le_rfl⟩
  le_top A := ⟨A.lower.2.2, A.upper.2.2⟩
  bot := ⟨⟨0, by norm_num⟩, ⟨0, by norm_num⟩, le_rfl⟩
  bot_le A := ⟨A.lower.2.1, A.upper.2.1⟩

@[simp] theorem sup_lower (A B : ComplianceInterval) : (A ⊔ B).lower = A.lower ⊔ B.lower := by rfl
@[simp] theorem sup_upper (A B : ComplianceInterval) : (A ⊔ B).upper = A.upper ⊔ B.upper := by rfl
@[simp] theorem inf_lower (A B : ComplianceInterval) : (A ⊓ B).lower = A.lower ⊓ B.lower := by rfl
@[simp] theorem inf_upper (A B : ComplianceInterval) : (A ⊓ B).upper = A.upper ⊓ B.upper := by rfl
@[simp] theorem bot_lower : (⊥ : ComplianceInterval).lower = ⟨0, by norm_num⟩ := by rfl
@[simp] theorem bot_upper : (⊥ : ComplianceInterval).upper = ⟨0, by norm_num⟩ := by rfl
@[simp] theorem top_lower : (⊤ : ComplianceInterval).lower = ⟨1, by norm_num⟩ := by rfl
@[simp] theorem top_upper : (⊤ : ComplianceInterval).upper = ⟨1, by norm_num⟩ := by rfl

end ComplianceInterval

/-- **Regulatory Compliance Bottleneck Duality**: on a flow network with `ComplianceInterval`
capacities, `maxPathBottleneck` equals `minCutBottleneckCap`, and the lower and upper compliance
endpoints each satisfy bottleneck duality independently. -/
theorem regulatory_compliance_duality {V : Type*} [Finite V] (N : FlowNetwork V)
    (hP : N.paths.Nonempty) (c : Arc N.digraph → ComplianceInterval) :
    maxPathBottleneck N hP c = minCutBottleneckCap N hP c ∧
      (maxPathBottleneck N hP c).lower =
        maxPathBottleneck N hP (fun e ↦ (c e).lower) ∧
      (maxPathBottleneck N hP c).upper =
        maxPathBottleneck N hP (fun e ↦ (c e).upper) := by
  refine ⟨lattice_bottleneck_duality N hP c, ?_, ?_⟩
  · rw [maxPathBottleneck_def, maxPathBottleneck_def,
      Finset.apply_sup'_eq_sup'_comp hP ComplianceInterval.lower ComplianceInterval.sup_lower]
    refine Finset.sup'_congr hP rfl fun P _ ↦ ?_
    simp only [Function.comp_apply, pathBottleneck_def]
    exact Finset.apply_inf'_eq_inf'_comp (P.arcs_nonempty N.source_ne_sink)
      ComplianceInterval.lower ComplianceInterval.inf_lower
  · rw [maxPathBottleneck_def, maxPathBottleneck_def,
      Finset.apply_sup'_eq_sup'_comp hP ComplianceInterval.upper ComplianceInterval.sup_upper]
    refine Finset.sup'_congr hP rfl fun P _ ↦ ?_
    simp only [Function.comp_apply, pathBottleneck_def]
    exact Finset.apply_inf'_eq_inf'_comp (P.arcs_nonempty N.source_ne_sink)
      ComplianceInterval.upper ComplianceInterval.inf_upper

/-! ### Lattice-Valued Bottleneck Max-Flow Min-Cut -/

private lemma arrowWalk_out_of_mem_vertices {V : Type*} [Finite V] {D : Digraph V} {s t v : V}
    (p : ArrowWalk D.AdjHom s t) (hv : v ∈ p.vertices) (hvt : v ≠ t) :
    ∃ e : Arc D, e ∈ outArcs D v ∧ ⟨e.1.1, e.1.2, ⟨e.2⟩⟩ ∈ p.arrows := by
  induction p with
  | nil => simp only [ArrowWalk.vertices_nil, List.mem_singleton] at hv; exact absurd hv hvt
  | @cons u w q a ih =>
    rw [ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append, List.mem_singleton] at hv
    rcases hv with hvq | rfl
    · by_cases hvu : v = u
      · subst hvu; refine ⟨⟨(v, w), a.1⟩, mem_outArcs_iff.mpr rfl, ?_⟩
        rw [ArrowWalk.arrows_cons, List.mem_append, List.mem_singleton]; exact Or.inr rfl
      · obtain ⟨e, he_out, he_arr⟩ := ih hvq hvu
        refine ⟨e, he_out, ?_⟩; rw [ArrowWalk.arrows_cons, List.mem_append]; exact Or.inl he_arr
    · exact absurd rfl hvt

private lemma arrowWalk_in_of_mem_vertices {V : Type*} [Finite V] {D : Digraph V} {s t v : V}
    (p : ArrowWalk D.AdjHom s t) (hv : v ∈ p.vertices) (hvs : v ≠ s) :
    ∃ e : Arc D, e ∈ inArcs D v ∧ ⟨e.1.1, e.1.2, ⟨e.2⟩⟩ ∈ p.arrows := by
  rw [p.vertices_eq_cons_map_target_arrows, List.mem_cons] at hv
  rcases hv with rfl | hv_tail
  · exact absurd rfl hvs
  · obtain ⟨⟨u, w, ⟨huw⟩⟩, ha, rfl⟩ := List.mem_map.mp hv_tail
    exact ⟨⟨(u, w), huw⟩, mem_inArcs_iff.mpr rfl, ha⟩

private lemma stPath_in_iff_out {V : Type*} [Finite V] {D : Digraph V} {s t v : V}
    (P : STPath D s t) (hvs : v ≠ s) (hvt : v ≠ t) :
    (∃ e ∈ inArcs D v, e ∈ P.arcSet) ↔ ∃ e ∈ outArcs D v, e ∈ P.arcSet := by
  constructor
  · rintro ⟨e, he_in, heP⟩
    have hv_eq : e.1.2 = v := mem_inArcs_iff.mp he_in
    have he_arr := P.mem_arcSet_iff.mp heP
    have hv_mem : v ∈ P.1.vertices := by
      rw [← hv_eq, P.1.vertices_eq_cons_map_target_arrows]
      exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨⟨e.1.1, e.1.2, ⟨e.2⟩⟩, he_arr, rfl⟩)
    obtain ⟨e', he'_out, he'_arr⟩ := arrowWalk_out_of_mem_vertices P.1 hv_mem hvt
    exact ⟨e', he'_out, P.mem_arcSet_iff.mpr he'_arr⟩
  · rintro ⟨e, he_out, heP⟩
    have hv_eq : e.1.1 = v := mem_outArcs_iff.mp he_out
    have hv_mem : v ∈ P.1.vertices :=
      hv_eq ▸ P.1.source_mem_vertices_of_mem_arrows (P.mem_arcSet_iff.mp heP)
    obtain ⟨e', he'_in, he'_arr⟩ := arrowWalk_in_of_mem_vertices P.1 hv_mem hvs
    exact ⟨e', he'_in, P.mem_arcSet_iff.mpr he'_arr⟩

private lemma stPath_exists_out_source {V : Type*} [Finite V] {D : Digraph V} {s t : V}
    (hst : s ≠ t) (P : STPath D s t) : ∃ e ∈ outArcs D s, e ∈ P.arcSet := by
  have hs_mem : s ∈ P.1.vertices := P.1.vertices_eq_cons_map_target_arrows ▸ List.mem_cons_self ..
  obtain ⟨e, he_out, he_arr⟩ := arrowWalk_out_of_mem_vertices P.1 hs_mem hst
  exact ⟨e, he_out, P.mem_arcSet_iff.mpr he_arr⟩

private lemma sup'_indicator_eq {α L : Type*} [SemilatticeSup L] {S : Finset α}
    (hS : S.Nonempty) (p : α → Prop) [DecidablePred p] {a b : L} (hab : b ≤ a) :
    S.sup' hS (fun x ↦ if p x then a else b) = if ∃ x ∈ S, p x then a else b := by
  split_ifs with hex
  · obtain ⟨x₀, hx₀S, hx₀p⟩ := hex
    refine le_antisymm (Finset.sup'_le hS _ fun x _ ↦ ?_) ?_
    · split_ifs
      · exact le_rfl
      · exact hab
    · have hle := Finset.le_sup' (fun x ↦ if p x then a else b) hx₀S
      rwa [ite_eq_left_iff.mpr fun h ↦ absurd hx₀p h] at hle
  · push Not at hex; have ⟨x₀, hx₀S⟩ : ∃ x₀, x₀ ∈ S := hS
    refine le_antisymm (Finset.sup'_le hS _ fun x hx ↦ ?_) ?_
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (hex x hx)]
    · have hle := Finset.le_sup' (fun x ↦ if p x then a else b) hx₀S
      rwa [ite_eq_right_iff.mpr fun h ↦ absurd h (hex x₀ hx₀S)] at hle

/-- The network-wide infimum capacity `⋀_{e ∈ E} c(e)` on a flow network with at least one
$s$-$t$ path, serving as a lower baseline in any lattice without requiring a global bottom `⊥`. -/
noncomputable def botCap {V L : Type*} [Finite V] [SemilatticeInf L]
    (N : FlowNetwork V) (hP : N.paths.Nonempty) (c : Arc N.digraph → L) : L :=
  (arcFinset N.digraph).inf' (N.paths_nonempty_iff_arcs_nonempty.mp hP) c

lemma botCap_def {V L : Type*} [Finite V] [SemilatticeInf L]
    (N : FlowNetwork V) (hP : N.paths.Nonempty) (c : Arc N.digraph → L) :
    botCap N hP c = (arcFinset N.digraph).inf' (N.paths_nonempty_iff_arcs_nonempty.mp hP) c := by
  rfl

@[simp] theorem le_botCap_iff {V L : Type*} [Finite V] [SemilatticeInf L]
    {N : FlowNetwork V} {hP : N.paths.Nonempty} {c : Arc N.digraph → L} {x : L} :
    x ≤ botCap N hP c ↔ ∀ e : Arc N.digraph, x ≤ c e := by
  rw [botCap_def, Finset.le_inf'_iff]
  simp

/-- `botCap N hP c` is bounded above by the capacity `c e` of every arc `e`. -/
theorem botCap_le {V L : Type*} [Finite V] [SemilatticeInf L]
    (N : FlowNetwork V) (hP : N.paths.Nonempty) (c : Arc N.digraph → L) (e : Arc N.digraph) :
    botCap N hP c ≤ c e :=
  Finset.inf'_le c (mem_arcFinset e)

/-- `botCap N hP c` is bounded above by the bottleneck value of every simple $s$-$t$ path. -/
theorem botCap_le_pathBottleneck {V L : Type*} [Finite V] [SemilatticeInf L]
    (N : FlowNetwork V) (hP : N.paths.Nonempty) (c : Arc N.digraph → L)
    (P : STPath N.digraph N.source N.sink) :
    botCap N hP c ≤ pathBottleneck c N.source_ne_sink P :=
  le_pathBottleneck_iff.mpr fun e _ ↦ botCap_le N hP c e

/-- The canonical $L$-valued path bottleneck flow `ϕ_P` assigning `pathBottleneck c _ P` on arcs of
`P` and `botCap N hP c` on all other arcs. -/
noncomputable def pathFlow {V L : Type*} [Finite V] [Lattice L]
    (N : FlowNetwork V) (hP : N.paths.Nonempty) (c : Arc N.digraph → L)
    (P : STPath N.digraph N.source N.sink) : LatticeFlow N c where
  toFun e :=
    @ite _ (e ∈ P.arcs) (Classical.propDecidable _)
      (pathBottleneck c N.source_ne_sink P) (botCap N hP c)
  le_cap e := by
    classical
    split_ifs with he
    · exact pathBottleneck_le c N.source_ne_sink P (P.mem_arcs_iff.mp he)
    · exact botCap_le N hP c e
  conserve v hvs hvt := by
    classical
    have hbot := botCap_le_pathBottleneck N hP c P
    have hfun : (fun e : Arc N.digraph ↦ @ite _ (e ∈ P.arcs) (Classical.propDecidable _)
        (pathBottleneck c N.source_ne_sink P) (botCap N hP c)) =
        fun e ↦ if e ∈ P.arcs then pathBottleneck c N.source_ne_sink P else botCap N hP c := by
      ext e; congr
    rw [hfun, sup'_indicator_eq (N.inArcs_nonempty hvs hvt) (· ∈ P.arcs) hbot,
      sup'_indicator_eq (N.outArcs_nonempty hvs hvt) (· ∈ P.arcs) hbot]
    have hiff : (∃ e ∈ inArcs N.digraph v, e ∈ P.arcs) ↔ ∃ e ∈ outArcs N.digraph v, e ∈ P.arcs := by
      simp only [STPath.mem_arcs_iff]
      exact stPath_in_iff_out P hvs hvt
    by_cases hex : ∃ e ∈ inArcs N.digraph v, e ∈ P.arcs
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hex h,
        ite_eq_left_iff.mpr fun h ↦ absurd (hiff.mp hex) h]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hex,
        ite_eq_right_iff.mpr fun h ↦ absurd (hiff.mpr h) hex]

lemma pathFlow_def {V L : Type*} [Finite V] [Lattice L]
    (N : FlowNetwork V) (hP : N.paths.Nonempty) (c : Arc N.digraph → L)
    (P : STPath N.digraph N.source N.sink) :
    ⇑(pathFlow N hP c P) = fun e ↦
      @ite _ (e ∈ P.arcs) (Classical.propDecidable _)
        (pathBottleneck c N.source_ne_sink P) (botCap N hP c) := by rfl

@[simp] theorem pathFlow_apply {V L : Type*} [Finite V] [Lattice L]
    (N : FlowNetwork V) (hP : N.paths.Nonempty) (c : Arc N.digraph → L)
    (P : STPath N.digraph N.source N.sink) (e : Arc N.digraph) :
    pathFlow N hP c P e =
      @ite _ (e ∈ P.arcs) (Classical.propDecidable _)
        (pathBottleneck c N.source_ne_sink P) (botCap N hP c) := by rfl

/-- The flow value of `pathFlow N hP c P` equals the bottleneck capacity of `P`. -/
@[simp] theorem pathFlow_val {V L : Type*} [Finite V] [Lattice L]
    (N : FlowNetwork V) (hP : N.paths.Nonempty) (c : Arc N.digraph → L)
    (P : STPath N.digraph N.source N.sink) :
    (pathFlow N hP c P).val hP = pathBottleneck c N.source_ne_sink P := by
  classical
  have hfun : ⇑(pathFlow N hP c P) =
      fun e ↦ if e ∈ P.arcs then pathBottleneck c N.source_ne_sink P else botCap N hP c := by
    ext e; rw [pathFlow_apply]; congr
  rw [LatticeFlow.val_def, hfun, sup'_indicator_eq (N.outArcs_source_nonempty hP)
    (· ∈ P.arcs) (botCap_le_pathBottleneck N hP c P)]
  obtain ⟨e, he_out, heP⟩ := stPath_exists_out_source N.source_ne_sink P
  exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨e, he_out, P.mem_arcs_iff.mpr heP⟩ h

/-- **Weak Flow-Cut Bottleneck Inequality**: in any join-semilattice `L`, the value of every
$L$-valued bottleneck flow `ϕ` on `N` is bounded above by the bottleneck capacity of every $s$-$t$
cut `C`. -/
theorem LatticeFlow.val_le_cutBottleneckCap {V L : Type*} [Finite V] [SemilatticeSup L]
    {N : FlowNetwork V} (hP : N.paths.Nonempty) {c : Arc N.digraph → L}
    (ϕ : LatticeFlow N c) (C : STCut N.digraph N.source N.sink) :
    ϕ.val hP ≤ cutBottleneckCap c C (N.cut_arcs_nonempty hP C) := by
  have : Fintype V := Fintype.ofFinite V
  obtain ⟨σ, hσ⟩ := Digraph.isAcyclic_iff_exists_equiv_fin.mp N.isAcyclic
  let capC := cutBottleneckCap c C (N.cut_arcs_nonempty hP C)
  suffices hleft : ∀ k : ℕ, ∀ u : V, Fintype.card V - (σ u : ℕ) ≤ k →
      u ∈ C.left → ∀ e ∈ outArcs N.digraph u, ϕ e ≤ capC by
    rw [LatticeFlow.val_le_iff]
    exact hleft (Fintype.card V) N.source (Nat.sub_le _ _) C.source_mem
  intro k; induction k with
  | zero => intro u hk; omega
  | succ k ih =>
    intro u hk hu e he_out
    have hu_fst : e.1.1 = u := mem_outArcs_iff.mp he_out
    let w := e.1.2
    have huw : N.digraph.Adj u w := hu_fst ▸ e.2
    by_cases hw : w ∈ C.right
    · exact (ϕ.le_cap e).trans (le_cutBottleneckCap c C (N.cut_arcs_nonempty hP C)
        (STCut.mem_arcSet_iff.mpr ⟨hu_fst.symm ▸ hu, hw⟩))
    · have hw_left : w ∈ C.left := by
        by_contra hnot; exact hw (C.mem_right_iff_notMem_left.mpr hnot)
      have hws : w ≠ N.source := fun h ↦ N.isSource_source.not_adj u (h ▸ huw)
      have hwt : w ≠ N.sink := fun h ↦ C.sink_notMem_left (Set.mem_of_eq_of_mem h.symm hw_left)
      have hlt : (σ u : ℕ) < (σ w : ℕ) := hσ huw
      have hbound : (σ w : ℕ) < Fintype.card V := (σ w).isLt
      have hkw : Fintype.card V - (σ w : ℕ) ≤ k := by omega
      have hout_le : (outArcs N.digraph w).sup' (N.outArcs_nonempty hws hwt) ϕ ≤ capC :=
        Finset.sup'_le _ _ fun e' he' ↦ ih w hkw hw_left e' he'
      have hin_le : (inArcs N.digraph w).sup' (N.inArcs_nonempty hws hwt) ϕ ≤ capC :=
        (ϕ.conserve w hws hwt).trans_le hout_le
      exact (Finset.le_sup' (⇑ϕ) (mem_inArcs_iff.mpr rfl : e ∈ inArcs N.digraph w)).trans hin_le

/-- Variant of Lattice-Valued Bottleneck Max-Flow Min-Cut stated for `[Lattice L]
[IsDistribLattice L]`. -/
theorem lattice_bottleneck_max_flow_min_cut_of_isDistribLattice {V L : Type*} [Finite V]
    [Lattice L] [IsDistribLattice L] (N : FlowNetwork V) (hP : N.paths.Nonempty)
    (c : Arc N.digraph → L) :
    IsLUB (Set.range (LatticeFlow.val hP : LatticeFlow N c → L)) (minCutBottleneckCap N hP c) ∧
      IsLUB (Set.range (LatticeFlow.val hP : LatticeFlow N c → L)) (maxPathBottleneck N hP c) := by
  have hdual := lattice_bottleneck_duality_of_isDistribLattice N hP c
  have hmax :
      IsLUB (Set.range (LatticeFlow.val hP : LatticeFlow N c → L)) (maxPathBottleneck N hP c) := by
    refine ⟨?_, fun b hb ↦ maxPathBottleneck_le_iff.mpr fun P ↦ ?_⟩
    · rintro _ ⟨ϕ, rfl⟩; rw [hdual, le_minCutBottleneckCap_iff]
      exact ϕ.val_le_cutBottleneckCap hP
    · rw [← pathFlow_val N hP c P]; exact hb ⟨pathFlow N hP c P, rfl⟩
  exact ⟨hdual ▸ hmax, hmax⟩

/-- **Lattice-Valued Bottleneck Max-Flow Min-Cut**: on any flow network `N` with at least one
$s$-$t$ path and capacities `c` in a distributive lattice `L`, both `maxPathBottleneck N hP c` and
`minCutBottleneckCap N hP c` are the least upper bound of `{val(ϕ) | ϕ : LatticeFlow N c}`. -/
theorem lattice_bottleneck_max_flow_min_cut {V L : Type*} [Finite V] [DistribLattice L]
    (N : FlowNetwork V) (hP : N.paths.Nonempty) (c : Arc N.digraph → L) :
    IsLUB (Set.range (LatticeFlow.val hP : LatticeFlow N c → L)) (minCutBottleneckCap N hP c) ∧
      IsLUB (Set.range (LatticeFlow.val hP : LatticeFlow N c → L)) (maxPathBottleneck N hP c) :=
  lattice_bottleneck_max_flow_min_cut_of_isDistribLattice N hP c

instance instFiniteLatticeFlow {V L : Type*} [Finite V] [Finite L] [SemilatticeSup L]
    {N : FlowNetwork V} {c : Arc N.digraph → L} : Finite (LatticeFlow N c) :=
  Finite.of_injective (⇑· : LatticeFlow N c → Arc N.digraph → L) DFunLike.coe_injective

noncomputable instance instFintypeLatticeFlow {V L : Type*} [Finite V] [Fintype L]
    [SemilatticeSup L] {N : FlowNetwork V} {c : Arc N.digraph → L} : Fintype (LatticeFlow N c) :=
  Fintype.ofFinite (LatticeFlow N c)

/-- Whenever `N.paths` is nonempty, `Finset.univ : Finset (LatticeFlow N c)` is nonempty. -/
theorem LatticeFlow.univ_nonempty {V L : Type*} [Finite V] [Fintype L] [Lattice L]
    (N : FlowNetwork V) (hP : N.paths.Nonempty) (c : Arc N.digraph → L) :
    (Finset.univ : Finset (LatticeFlow N c)).Nonempty := by
  have ⟨P, _⟩ : ∃ P, P ∈ N.paths := hP
  exact ⟨pathFlow N hP c P, Finset.mem_univ _⟩

/-- Finite-lattice specialization of Lattice-Valued Bottleneck Max-Flow Min-Cut: when `L` is finite,
the finite join `⋁_{ϕ ∈ Φ} val(ϕ)` over all `L`-valued flows equals `minCutBottleneckCap N hP c`. -/
theorem lattice_bottleneck_max_flow_min_cut_fintype {V L : Type*} [Finite V] [Fintype L]
    [DistribLattice L] (N : FlowNetwork V) (hP : N.paths.Nonempty) (c : Arc N.digraph → L) :
    Finset.univ.sup' (LatticeFlow.univ_nonempty N hP c) (LatticeFlow.val hP) =
      minCutBottleneckCap N hP c := by
  obtain ⟨hlub, -⟩ := lattice_bottleneck_max_flow_min_cut N hP c
  refine le_antisymm (Finset.sup'_le _ _ fun ϕ _ ↦ hlub.1 ⟨ϕ, rfl⟩) (hlub.2 ?_)
  rintro _ ⟨ϕ, rfl⟩
  exact Finset.le_sup' (LatticeFlow.val hP) (Finset.mem_univ ϕ)

/-- Complete-lattice `iSup` specialization of Lattice-Valued Bottleneck Max-Flow Min-Cut: in a
complete distributive lattice, `⨆ ϕ : LatticeFlow N c, ϕ.val hP = minCutBottleneckCap N hP c`. -/
theorem lattice_bottleneck_max_flow_min_cut_iSup {V L : Type*} [Finite V] [CompleteLattice L]
    [IsDistribLattice L] (N : FlowNetwork V) (hP : N.paths.Nonempty) (c : Arc N.digraph → L) :
    (⨆ ϕ : LatticeFlow N c, ϕ.val hP) = minCutBottleneckCap N hP c := by
  have ⟨P, _⟩ : ∃ P, P ∈ N.paths := hP
  have : Nonempty (LatticeFlow N c) := ⟨pathFlow N hP c P⟩
  exact (lattice_bottleneck_max_flow_min_cut_of_isDistribLattice N hP c).1.ciSup_eq

/-! ### Extension to Acyclic Digraphs with Dead Ends -/

private lemma sup_indicator_bot_eq {α L : Type*} [SemilatticeSup L] [OrderBot L] (S : Finset α)
    (p : α → Prop) [DecidablePred p] (a : L) :
    S.sup (fun x ↦ if p x then a else ⊥) = if ∃ x ∈ S, p x then a else ⊥ := by
  split_ifs with hex
  · obtain ⟨x₀, hx₀S, hx₀p⟩ := hex
    refine le_antisymm (Finset.sup_le fun x _ ↦ ?_) ?_
    · split_ifs
      · exact le_rfl
      · exact bot_le
    · have hle := Finset.le_sup (f := fun x ↦ if p x then a else ⊥) hx₀S
      rwa [ite_eq_left_iff.mpr fun h ↦ absurd hx₀p h] at hle
  · push Not at hex
    refine le_antisymm (Finset.sup_le fun x hx ↦ ?_) bot_le
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (hex x hx)]

/-- The trivial zero flow assigning `⊥` to every arc in `(D, s, t)`. -/
def zeroFlowBot {V L : Type*} [Finite V] [SemilatticeSup L] [OrderBot L]
    (D : Digraph V) (s t : V) (c : Arc D → L) : LatticeFlowBot D s t c where
  toFun _ := ⊥
  le_cap _ := bot_le
  conserve _ _ _ := by simp

lemma zeroFlowBot_def {V L : Type*} [Finite V] [SemilatticeSup L] [OrderBot L]
    (D : Digraph V) (s t : V) (c : Arc D → L) :
    ⇑(zeroFlowBot D s t c) = fun _ ↦ ⊥ := by rfl

@[simp] theorem zeroFlowBot_apply {V L : Type*} [Finite V] [SemilatticeSup L] [OrderBot L]
    (D : Digraph V) (s t : V) (c : Arc D → L) (e : Arc D) :
    zeroFlowBot D s t c e = ⊥ := by rfl

@[simp] theorem zeroFlowBot_val {V L : Type*} [Finite V] [SemilatticeSup L] [OrderBot L]
    (D : Digraph V) (s t : V) (c : Arc D → L) :
    (zeroFlowBot D s t c).val = ⊥ := by
  rw [LatticeFlowBot.val_def, zeroFlowBot_def]
  simp

/-- The $L$-valued path bottleneck flow on a general finite digraph `(D, s, t)` with bottom `⊥`,
assigning `pathBottleneck c hst P` on arcs of `P` and `⊥` elsewhere (allowing dead ends). -/
noncomputable def pathFlowBot {V L : Type*} [Finite V] [Lattice L] [OrderBot L]
    {D : Digraph V} {s t : V} (hst : s ≠ t) (c : Arc D → L) (P : STPath D s t) :
    LatticeFlowBot D s t c where
  toFun e :=
    @ite _ (e ∈ P.arcs) (Classical.propDecidable _) (pathBottleneck c hst P) ⊥
  le_cap e := by
    classical
    split_ifs with he
    · exact pathBottleneck_le c hst P (P.mem_arcs_iff.mp he)
    · exact bot_le
  conserve v hvs hvt := by
    classical
    have hfun : (fun e : Arc D ↦ @ite _ (e ∈ P.arcs) (Classical.propDecidable _)
        (pathBottleneck c hst P) ⊥) =
        fun e ↦ if e ∈ P.arcs then pathBottleneck c hst P else ⊥ := by
      ext e; congr
    rw [hfun, sup_indicator_bot_eq (inArcs D v) (· ∈ P.arcs),
      sup_indicator_bot_eq (outArcs D v) (· ∈ P.arcs)]
    have hiff : (∃ e ∈ inArcs D v, e ∈ P.arcs) ↔ ∃ e ∈ outArcs D v, e ∈ P.arcs := by
      simp only [STPath.mem_arcs_iff]
      exact stPath_in_iff_out P hvs hvt
    by_cases hex : ∃ e ∈ inArcs D v, e ∈ P.arcs
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hex h,
        ite_eq_left_iff.mpr fun h ↦ absurd (hiff.mp hex) h]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hex,
        ite_eq_right_iff.mpr fun h ↦ absurd (hiff.mpr h) hex]

lemma pathFlowBot_def {V L : Type*} [Finite V] [Lattice L] [OrderBot L]
    {D : Digraph V} {s t : V} (hst : s ≠ t) (c : Arc D → L) (P : STPath D s t) :
    ⇑(pathFlowBot hst c P) = fun e ↦
      @ite _ (e ∈ P.arcs) (Classical.propDecidable _) (pathBottleneck c hst P) ⊥ := by rfl

@[simp] theorem pathFlowBot_apply {V L : Type*} [Finite V] [Lattice L] [OrderBot L]
    {D : Digraph V} {s t : V} (hst : s ≠ t) (c : Arc D → L) (P : STPath D s t) (e : Arc D) :
    pathFlowBot hst c P e =
      @ite _ (e ∈ P.arcs) (Classical.propDecidable _) (pathBottleneck c hst P) ⊥ := by rfl

@[simp] theorem pathFlowBot_val {V L : Type*} [Finite V] [Lattice L] [OrderBot L]
    {D : Digraph V} {s t : V} (hst : s ≠ t) (c : Arc D → L) (P : STPath D s t) :
    (pathFlowBot hst c P).val = pathBottleneck c hst P := by
  classical
  have hfun : ⇑(pathFlowBot hst c P) =
      fun e ↦ if e ∈ P.arcs then pathBottleneck c hst P else ⊥ := by
    ext e; rw [pathFlowBot_apply]; congr
  rw [LatticeFlowBot.val_def, hfun, sup_indicator_bot_eq (outArcs D s) (· ∈ P.arcs)]
  obtain ⟨e, he_out, heP⟩ := stPath_exists_out_source hst P
  exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨e, he_out, P.mem_arcs_iff.mpr heP⟩ h

/-- Weak flow-cut bottleneck inequality on finite acyclic digraphs with dead ends. -/
theorem LatticeFlowBot.val_le_cutBottleneckCapBot {V L : Type*} [Finite V] [SemilatticeSup L]
    [OrderBot L] {D : Digraph V} (hacyc : D.IsAcyclic) {s t : V} (hs : D.IsSource s)
    {c : Arc D → L} (ϕ : LatticeFlowBot D s t c) (C : STCut D s t) :
    ϕ.val ≤ cutBottleneckCapBot c C := by
  have : Fintype V := Fintype.ofFinite V
  obtain ⟨σ, hσ⟩ := Digraph.isAcyclic_iff_exists_equiv_fin.mp hacyc
  suffices hleft : ∀ k : ℕ, ∀ u : V, Fintype.card V - (σ u : ℕ) ≤ k →
      u ∈ C.left → ∀ e ∈ outArcs D u, ϕ e ≤ cutBottleneckCapBot c C by
    rw [LatticeFlowBot.val_le_iff]
    exact hleft (Fintype.card V) s (Nat.sub_le _ _) C.source_mem
  intro k; induction k with
  | zero => intro u hk; omega
  | succ k ih =>
    intro u hk hu e he_out
    have hu_fst : e.1.1 = u := mem_outArcs_iff.mp he_out
    let w := e.1.2
    have huw : D.Adj u w := hu_fst ▸ e.2
    by_cases hw : w ∈ C.right
    · exact (ϕ.le_cap e).trans (le_cutBottleneckCapBot c C
        (STCut.mem_arcSet_iff.mpr ⟨hu_fst.symm ▸ hu, hw⟩))
    · have hw_left : w ∈ C.left := by
        by_contra hnot; exact hw (C.mem_right_iff_notMem_left.mpr hnot)
      have hws : w ≠ s := fun h ↦ hs.not_adj u (h ▸ huw)
      have hwt : w ≠ t := fun h ↦ C.sink_notMem_left (Set.mem_of_eq_of_mem h.symm hw_left)
      have hlt : (σ u : ℕ) < (σ w : ℕ) := hσ huw
      have hbound : (σ w : ℕ) < Fintype.card V := (σ w).isLt
      have hkw : Fintype.card V - (σ w : ℕ) ≤ k := by omega
      have hout_le : (outArcs D w).sup ϕ ≤ cutBottleneckCapBot c C :=
        Finset.sup_le fun e' he' ↦ ih w hkw hw_left e' he'
      have hin_le : (inArcs D w).sup ϕ ≤ cutBottleneckCapBot c C :=
        (ϕ.conserve w hws hwt).trans_le hout_le
      exact (Finset.le_sup (f := ⇑ϕ) (mem_inArcs_iff.mpr rfl : e ∈ inArcs D w)).trans hin_le

/-- **Lattice-Valued Bottleneck Max-Flow Min-Cut with Dead Ends**: on any finite acyclic digraph
`D` with source `s`, distinct target `t`, and capacities in a distributive lattice `L` with bottom
`⊥`, the minimum cut bottleneck capacity `⋀_{C ∈ C} ca(C)` is the least upper bound of all
`L`-valued flow values `{val(ϕ) | ϕ : LatticeFlowBot D s t c}` (even when dead ends exist or no
$s$-$t$ path exists). -/
theorem bottleneck_max_flow_min_cut_with_dead_ends {V L : Type*} [Finite V]
    [DistribLattice L] [OrderBot L] {D : Digraph V} (hacyc : D.IsAcyclic) {s t : V}
    (hs : D.IsSource s) (hst : s ≠ t) (c : Arc D → L) :
    IsLUB (Set.range (LatticeFlowBot.val : LatticeFlowBot D s t c → L))
      ((stCutsFinset D s t).inf' (stCutsFinset_nonempty D hst) (cutBottleneckCapBot c)) := by
  refine ⟨?_, fun b hb ↦ ?_⟩
  · rintro _ ⟨ϕ, rfl⟩; rw [Finset.le_inf'_iff]; intro C _
    exact ϕ.val_le_cutBottleneckCapBot hacyc hs C
  · rw [← bottleneck_duality_with_dead_ends D hst c]
    refine Finset.sup_le fun P _ ↦ ?_
    rw [← pathFlowBot_val hst c P]; exact hb ⟨pathFlowBot hst c P, rfl⟩

/-! ### Secure Information Flows and Intended-Domain Sanity Checks -/

/-- **Secure Information Flow Duality**: for capacities `c : Arc N.digraph → I_C × I_R` valued in
the product of two totally ordered confidentiality and reliability scales `I_C` and `I_R`, the
minimum cut bottleneck capacity is the least upper bound of all two-dimensional secure flow values,
and its confidentiality and reliability components decompose coordinatewise. -/
theorem secure_information_flow_duality {V I_C I_R : Type*} [Finite V]
    [LinearOrder I_C] [LinearOrder I_R] (N : FlowNetwork V) (hP : N.paths.Nonempty)
    (c : Arc N.digraph → I_C × I_R) :
    IsLUB (Set.range (LatticeFlow.val hP : LatticeFlow N c → I_C × I_R))
        (minCutBottleneckCap N hP c) ∧
      (minCutBottleneckCap N hP c).1 = minCutBottleneckCap N hP (fun e ↦ (c e).1) ∧
      (minCutBottleneckCap N hP c).2 = minCutBottleneckCap N hP (fun e ↦ (c e).2) := by
  refine ⟨(lattice_bottleneck_max_flow_min_cut_of_isDistribLattice N hP c).1, ?_, ?_⟩
  · rw [← lattice_bottleneck_duality_of_isDistribLattice N hP c,
      ← lattice_bottleneck_duality N hP (fun e ↦ (c e).1),
      maxPathBottleneck_def, maxPathBottleneck_def,
      Finset.apply_sup'_eq_sup'_comp hP Prod.fst (fun _ _ ↦ rfl)]
    refine Finset.sup'_congr hP rfl fun P _ ↦ ?_
    simp only [Function.comp_apply, pathBottleneck_def]
    exact Finset.apply_inf'_eq_inf'_comp (P.arcs_nonempty N.source_ne_sink)
      Prod.fst (fun _ _ ↦ rfl)
  · rw [← lattice_bottleneck_duality_of_isDistribLattice N hP c,
      ← lattice_bottleneck_duality N hP (fun e ↦ (c e).2),
      maxPathBottleneck_def, maxPathBottleneck_def,
      Finset.apply_sup'_eq_sup'_comp hP Prod.snd (fun _ _ ↦ rfl)]
    refine Finset.sup'_congr hP rfl fun P _ ↦ ?_
    simp only [Function.comp_apply, pathBottleneck_def]
    exact Finset.apply_inf'_eq_inf'_comp (P.arcs_nonempty N.source_ne_sink)
      Prod.snd (fun _ _ ↦ rfl)

private def twoBranchDigraph : Digraph (Fin 4) where
  Adj i j := (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 3) ∨ (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 3)

private instance instDecidableRelTwoBranchDigraphAdj : DecidableRel twoBranchDigraph.Adj :=
  fun i j ↦ inferInstanceAs
    (Decidable ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 3) ∨ (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 3)))

private def twoBranchNet : FlowNetwork (Fin 4) where
  digraph := twoBranchDigraph
  source := 0
  sink := 3
  isLoopless i := by fin_cases i <;> decide
  isAcyclic :=
    Digraph.isAcyclic_iff_exists_equiv_fin.mpr ⟨Equiv.refl (Fin 4), fun u v huv ↦ by
      fin_cases u <;> fin_cases v <;> first | exact absurd huv (by decide) | decide⟩
  source_ne_sink := by decide
  isSource_source u hu := by fin_cases u <;> simp_all [twoBranchDigraph]
  isSink_sink w hw := by fin_cases w <;> simp_all [twoBranchDigraph]
  forall_other_reachable v hvs hvt := by
    fin_cases v
    · exact absurd rfl hvs
    · exact ⟨ReflTransGen.single (by decide), ReflTransGen.single (by decide)⟩
    · exact ⟨ReflTransGen.single (by decide), ReflTransGen.single (by decide)⟩
    · exact absurd rfl hvt

/-- Non-degenerate intended-domain sanity check on a 4-vertex parallel two-branch flow network
(`0 → 1 → 3` and `0 → 2 → 3`), exhibiting incomparable path bottlenecks in both `ComplianceInterval`
(`[1/5, 9/10]` vs. `[3/5, 7/10]`, supremum `[3/5, 9/10]`) and `ℝ × ℝ` (`(1, 5)` vs. `(4, 2)`,
supremum `(4, 5)`). -/
theorem compliance_and_secure_flow_example :
    ∃ (N : FlowNetwork (Fin 4)) (hP : N.paths.Nonempty) (ci₁ ci₂ : ComplianceInterval)
      (cCI : Arc N.digraph → ComplianceInterval) (cSec : Arc N.digraph → ℝ × ℝ),
      ¬ (ci₁ ≤ ci₂) ∧ ¬ (ci₂ ≤ ci₁) ∧
      minCutBottleneckCap N hP cCI =
        ⟨⟨3 / 5, by norm_num⟩, ⟨9 / 10, by norm_num⟩, by norm_num⟩ ∧
      minCutBottleneckCap N hP cSec = (4, 5) ∧
      IsLUB (Set.range (LatticeFlow.val hP : LatticeFlow N cSec → ℝ × ℝ)) (4, 5) := by
  let walk₁ : ArrowWalk twoBranchDigraph.AdjHom 0 3 :=
    ((ArrowWalk.nil (Q := twoBranchDigraph.AdjHom) (0 : Fin 4)).cons (x := 1) ⟨by decide⟩).cons
      ⟨by decide⟩
  let walk₂ : ArrowWalk twoBranchDigraph.AdjHom 0 3 :=
    ((ArrowWalk.nil (Q := twoBranchDigraph.AdjHom) (0 : Fin 4)).cons (x := 2) ⟨by decide⟩).cons
      ⟨by decide⟩
  let P₁ : STPath twoBranchNet.digraph twoBranchNet.source twoBranchNet.sink :=
    ⟨walk₁, twoBranchNet.isPath_of_arrowWalk walk₁⟩
  let P₂ : STPath twoBranchNet.digraph twoBranchNet.source twoBranchNet.sink :=
    ⟨walk₂, twoBranchNet.isPath_of_arrowWalk walk₂⟩
  let hP : twoBranchNet.paths.Nonempty := ⟨P₁, twoBranchNet.mem_paths P₁⟩
  let ci₁ : ComplianceInterval := ⟨⟨1 / 5, by norm_num⟩, ⟨9 / 10, by norm_num⟩, by norm_num⟩
  let ci₂ : ComplianceInterval := ⟨⟨3 / 5, by norm_num⟩, ⟨7 / 10, by norm_num⟩, by norm_num⟩
  let ciOpt : ComplianceInterval := ⟨⟨3 / 5, by norm_num⟩, ⟨9 / 10, by norm_num⟩, by norm_num⟩
  let cCI : Arc twoBranchNet.digraph → ComplianceInterval :=
    fun e ↦ if e.1 = (0, 1) ∨ e.1 = (1, 3) then ci₁ else ci₂
  let cSec : Arc twoBranchNet.digraph → ℝ × ℝ :=
    fun e ↦ if e.1 = (0, 1) ∨ e.1 = (1, 3) then (1, 5) else (4, 2)
  have hP₁ : ∀ e ∈ P₁.arcSet, e.1 = (0, 1) ∨ e.1 = (1, 3) := by
    rintro ⟨⟨u, v⟩, huv⟩ he; rw [STPath.mem_arcSet_iff] at he
    change (⟨u, v, ⟨huv⟩⟩ : Σ x y, twoBranchDigraph.AdjHom x y) ∈ walk₁.arrows at he
    rw [ArrowWalk.arrows_cons, ArrowWalk.arrows_cons, ArrowWalk.arrows_nil] at he
    simp only [List.nil_append, List.singleton_append, List.mem_cons, List.not_mem_nil,
      or_false] at he
    rcases he with h | h <;> obtain ⟨rfl, h'⟩ := Sigma.mk.inj_iff.mp h <;>
      obtain ⟨rfl, -⟩ := Sigma.mk.inj_iff.mp (eq_of_heq h') <;> simp
  have hP₂ : ∀ e ∈ P₂.arcSet, ¬ (e.1 = (0, 1) ∨ e.1 = (1, 3)) := by
    rintro ⟨⟨u, v⟩, huv⟩ he; rw [STPath.mem_arcSet_iff] at he
    change (⟨u, v, ⟨huv⟩⟩ : Σ x y, twoBranchDigraph.AdjHom x y) ∈ walk₂.arrows at he
    rw [ArrowWalk.arrows_cons, ArrowWalk.arrows_cons, ArrowWalk.arrows_nil] at he
    simp only [List.nil_append, List.singleton_append, List.mem_cons, List.not_mem_nil,
      or_false] at he
    rcases he with h | h <;> obtain ⟨rfl, h'⟩ := Sigma.mk.inj_iff.mp h <;>
      obtain ⟨rfl, -⟩ := Sigma.mk.inj_iff.mp (eq_of_heq h') <;> simp
  let C₀ : STCut twoBranchNet.digraph twoBranchNet.source twoBranchNet.sink :=
    STCut.ofLeft twoBranchNet.digraph ({0} : Set (Fin 4)) (by decide) (by decide)
  have hC₀ : ∀ e ∈ C₀.arcSet, e.1 = (0, 1) ∨ e.1 = (0, 2) := by
    rintro ⟨⟨u, v⟩, huv⟩ he; rw [STCut.mem_arcSet_iff, STCut.ofLeft_left] at he
    obtain rfl : u = 0 := Set.mem_singleton_iff.mp he.1
    change twoBranchDigraph.Adj 0 v at huv
    fin_cases v <;> first | exact absurd huv (by decide) | simp
  have hCI : minCutBottleneckCap twoBranchNet hP cCI = ciOpt := by
    have hsup : ci₁ ⊔ ci₂ = ciOpt := by ext <;> simp [ci₁, ci₂, ciOpt, max_def] <;> norm_num
    refine le_antisymm ((minCutBottleneckCap_le_cutBottleneckCap twoBranchNet hP cCI C₀).trans ?_)
      ?_
    · rw [← hsup, cutBottleneckCap_le_iff]; intro e he
      rcases hC₀ e he with he₁ | he₂
      · simp [cCI, he₁]
      · simp [cCI, he₂]
    · rw [← lattice_bottleneck_duality, ← hsup]
      exact sup_le ((le_pathBottleneck_iff.mpr fun e he ↦ by simp [cCI, hP₁ e he]).trans
        (pathBottleneck_le_maxPathBottleneck _ hP cCI P₁))
        ((le_pathBottleneck_iff.mpr fun e he ↦ by simp [cCI, hP₂ e he]).trans
        (pathBottleneck_le_maxPathBottleneck _ hP cCI P₂))
  have hSec : minCutBottleneckCap twoBranchNet hP cSec = (4, 5) := by
    have hsup : ((1 : ℝ), (5 : ℝ)) ⊔ ((4 : ℝ), (2 : ℝ)) = (4, 5) := by
      ext <;> simp [max_def]; norm_num
    refine le_antisymm ((minCutBottleneckCap_le_cutBottleneckCap twoBranchNet hP cSec C₀).trans ?_)
      ?_
    · rw [← hsup, cutBottleneckCap_le_iff]; intro e he
      rcases hC₀ e he with he₁ | he₂
      · simp [cSec, he₁]
      · simp [cSec, he₂]
    · rw [← lattice_bottleneck_duality_of_isDistribLattice, ← hsup]
      exact sup_le ((le_pathBottleneck_iff.mpr fun e he ↦ by simp [cSec, hP₁ e he]).trans
        (pathBottleneck_le_maxPathBottleneck _ hP cSec P₁))
        ((le_pathBottleneck_iff.mpr fun e he ↦ by simp [cSec, hP₂ e he]).trans
        (pathBottleneck_le_maxPathBottleneck _ hP cSec P₂))
  refine ⟨twoBranchNet, hP, ci₁, ci₂, cCI, cSec, ?_, ?_, hCI, hSec,
    hSec ▸ (secure_information_flow_duality twoBranchNet hP cSec).1⟩
  · rw [ComplianceInterval.le_iff]
    exact fun h ↦ absurd (show (9 / 10 : ℝ) ≤ 7 / 10 from h.2) (by norm_num)
  · rw [ComplianceInterval.le_iff]
    exact fun h ↦ absurd (show (3 / 5 : ℝ) ≤ 1 / 5 from h.1) (by norm_num)

end Papers.arxiv_2410_00315
end
