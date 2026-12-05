module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ernestine Großmann, Kenneth Langedal,
   Christian Schulz, "Accelerating Reductions Using Graph Neural Networks and a New Concurrent
   Local Search for the Maximum Weight Independent Set Problem", arXiv:2412.14198 (v1),
   https://arxiv.org/abs/2412.14198v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_14198.Defs

/-!
# Baseline Local Search, Alternating Augmenting Paths, and CHILS (`arXiv:2412.14198v1`)

Formalization of Section 5 of Großmann, Langedal, and Schulz (`arXiv:2412.14198v1`) on canonical
`SimpleGraph` carriers under standard Lean axioms: Neighborhood Swap, Two-One Swap, Alternating
Augmenting Paths (AAP) with path-revisit steps, Difference-Core (`D-Core`) subgraph construction
and solution reconstruction, the 10-vertex Figure 3 `D-Core` witness, and validity and
population-best weight monotonicity of `BASELINE` and `CHILS`.

## Main declarations

- **Neighborhood & Two-One Swaps**: `neighborhoodSwap`, `isIndepSet_neighborhoodSwap`,
  `vertexWeight_neighborhoodSwap`, `vertexWeight_lt_neighborhoodSwap_iff`, `oneTightNeighbors`,
  `twoOneSwap`, `isIndepSet_twoOneSwap`, `vertexWeight_twoOneSwap`,
  `vertexWeight_lt_twoOneSwap_iff`.
- **Alternating Augmenting Paths**: `applyAAP`, `isIndepSet_applyAAP_iff`,
  `vertexWeight_applyAAP`, `vertexWeight_lt_applyAAP_iff`, `AAPReachable`, `AAPTightReachable`,
  `isIndepSet_applyAAP_of_aapReachable`, `card_le_card_applyAAP_add_one_of_aapReachable`,
  `externalNeighborFinset_inter_eq_and_card_le_of_aapTightReachable`.
- **Difference-Core (`D-Core`) & Figure 3**: `dCoreUnion`, `dCoreCommon`, `dCoreVertices`,
  `dCoreOffset`, `dCoreGraph`, `applyDCore`, `mem_dCoreCommon_iff`, `isIndepSet_applyDCore`,
  `vertexWeight_applyDCore`, `le_maxIndepWeight_dCoreGraph_add_offset`,
  `maxIndepWeight_dCoreGraph_add_offset_le`, `chilsFig3Graph`, `chils_fig3_dCore_witness`,
  `chils_fig3_aap_and_applyDCore_witness`.
- **`BASELINE` & `CHILS` invariants**: `baselineIter`, `isIndepSet_baselineIter`,
  `le_vertexWeight_baselineIter`, `popMaxWeight`, `chilsDCoreStep`, `isIndepSet_chilsDCoreStep`,
  `le_popMaxWeight_chilsDCoreStep`, `chilsParallelPerturb`, `isIndepSet_chilsParallelPerturb`,
  `le_popMaxWeight_chilsParallelPerturb`.

## Source correspondence

- `50_PILS.tex` (`22–115`) and `tikz/chilsCore.tex`.
-/

public section

namespace Papers.arxiv_2412_14198

open SimpleGraph

variable {V : Type*}

/-! ### 1. Neighborhood Swap and Two-One Swap -/

/-- Neighborhood swap inserting `u` into `S` and removing `N(u)`: `{u} ∪ (S \ N(u))`. -/
noncomputable def neighborhoodSwap [Fintype V] [DecidableEq V] (G : SimpleGraph V) (S : Finset V)
    (u : V) : Finset V := insert u (S \ G.externalNeighborFinset {u})
lemma neighborhoodSwap_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) (S : Finset V)
    (u : V) : neighborhoodSwap G S u = insert u (S \ G.externalNeighborFinset {u}) := by rfl

@[simp, grind =]
lemma mem_neighborhoodSwap [Fintype V] [DecidableEq V] {G : SimpleGraph V} {S : Finset V}
    {u x : V} : x ∈ neighborhoodSwap G S u ↔
      x = u ∨ (x ∈ S ∧ x ∉ G.externalNeighborFinset {u}) := by simp [neighborhoodSwap_def]

/-- `neighborhoodSwap G S u` preserves independence in `G`. -/
theorem isIndepSet_neighborhoodSwap [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {S : Finset V} (hS : G.IsIndepSet (S : Set V)) (u : V) :
    G.IsIndepSet (neighborhoodSwap G S u : Set V) := by
  rw [neighborhoodSwap_def, Finset.coe_insert, Finset.coe_sdiff]; intro a ha b hb hab hadj
  rcases Set.mem_insert_iff.mp ha with rfl | ⟨haS, haN⟩ <;>
    rcases Set.mem_insert_iff.mp hb with rfl | ⟨hbS, hbN⟩
  · exact hab rfl
  · exact hbN (Finset.mem_coe.mp (G.coe_externalNeighborFinset {a} ▸
      G.mem_externalNeighborSet_iff.mpr ⟨Finset.notMem_singleton.mpr hab.symm,
        a, Finset.mem_singleton_self a, hadj⟩))
  · exact haN (Finset.mem_coe.mp (G.coe_externalNeighborFinset {b} ▸
      G.mem_externalNeighborSet_iff.mpr ⟨Finset.notMem_singleton.mpr hab,
        b, Finset.mem_singleton_self b, hadj.symm⟩))
  · exact hS haS hbS hab hadj

/-- Exact weight formula for `neighborhoodSwap G S u` when `u ∉ S`. -/
theorem vertexWeight_neighborhoodSwap [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (ω : V → ℝ) {S : Finset V} {u : V} (hu : u ∉ S) :
    vertexSetWeight ω (neighborhoodSwap G S u) =
      vertexSetWeight ω S + ω u - vertexSetWeight ω (G.externalNeighborFinset {u} ∩ S) := by
  have hu' : u ∉ S \ G.externalNeighborFinset {u} := fun h ↦ hu (Finset.mem_sdiff.mp h).1
  have hsdiff : S \ G.externalNeighborFinset {u} = S \ (G.externalNeighborFinset {u} ∩ S) := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto
  rw [neighborhoodSwap_def, vertexSetWeight_insert ω hu', hsdiff,
    vertexSetWeight_sdiff ω Finset.inter_subset_right]; ring

/-- `neighborhoodSwap G S u` strictly increases `vertexSetWeight` iff `ω(N(u) ∩ S) < ω(u)`. -/
theorem vertexWeight_lt_neighborhoodSwap_iff [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (ω : V → ℝ) {S : Finset V} {u : V} (hu : u ∉ S) :
    vertexSetWeight ω S < vertexSetWeight ω (neighborhoodSwap G S u) ↔
      vertexSetWeight ω (G.externalNeighborFinset {u} ∩ S) < ω u := by
  rw [vertexWeight_neighborhoodSwap ω hu]; constructor <;> intro h <;> linarith

/-- The 1-tight neighbors `T = {v ∈ N(u) | N(v) ∩ S = {u}}` of `u` with respect to `S`. -/
noncomputable def oneTightNeighbors [Fintype V] [DecidableEq V] (G : SimpleGraph V) (S : Finset V)
    (u : V) : Finset V :=
  (G.externalNeighborFinset {u}).filter fun v ↦ G.externalNeighborFinset {v} ∩ S = {u}
lemma oneTightNeighbors_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) (S : Finset V)
    (u : V) : oneTightNeighbors G S u =
      (G.externalNeighborFinset {u}).filter fun v ↦ G.externalNeighborFinset {v} ∩ S = {u} := by
  rfl

@[simp, grind =]
lemma mem_oneTightNeighbors [Fintype V] [DecidableEq V] {G : SimpleGraph V} {S : Finset V}
    {u v : V} : v ∈ oneTightNeighbors G S u ↔
      v ∈ G.externalNeighborFinset {u} ∧ G.externalNeighborFinset {v} ∩ S = {u} := by
  simp [oneTightNeighbors_def]

/-- Two-one swap operator `(S \ {u}) ∪ {x, y}` replacing `u` by 1-tight neighbors `x, y`. -/
def twoOneSwap [DecidableEq V] (S : Finset V) (u x y : V) : Finset V :=
  insert x (insert y (S.erase u))
lemma twoOneSwap_def [DecidableEq V] (S : Finset V) (u x y : V) :
    twoOneSwap S u x y = insert x (insert y (S.erase u)) := by rfl

@[simp, grind =]
lemma mem_twoOneSwap [DecidableEq V] {S : Finset V} {u x y z : V} :
    z ∈ twoOneSwap S u x y ↔ z = x ∨ z = y ∨ (z ≠ u ∧ z ∈ S) := by simp [twoOneSwap_def]

private lemma oneTight_props [Fintype V] [DecidableEq V] {G : SimpleGraph V} {S : Finset V}
    {u v : V} (hv : v ∈ oneTightNeighbors G S u) :
    G.Adj u v ∧ u ∈ S ∧ ∀ w ∈ S, w ≠ u → ¬ G.Adj v w := by
  obtain ⟨hv_ext, hv_eq⟩ := mem_oneTightNeighbors.mp hv
  obtain ⟨_, z, hz, hadj_zv⟩ := G.mem_externalNeighborFinset_iff.mp hv_ext
  have hu_mem : u ∈ G.externalNeighborFinset {v} ∩ S := hv_eq ▸ Finset.mem_singleton_self u
  refine ⟨(Finset.mem_singleton.mp hz) ▸ hadj_zv, (Finset.mem_inter.mp hu_mem).2,
    fun w hwS hwu hadj_vw ↦ hwu (Finset.mem_singleton.mp (hv_eq ▸ Finset.mem_inter.mpr
      ⟨G.mem_externalNeighborFinset_iff.mpr ⟨Finset.notMem_singleton.mpr
        (G.ne_of_adj hadj_vw).symm, v, Finset.mem_singleton_self v, hadj_vw⟩, hwS⟩))⟩

/-- If `S` is independent and `x, y` are non-adjacent 1-tight neighbors of `u`, then
`twoOneSwap S u x y` is independent in `G`. -/
theorem isIndepSet_twoOneSwap [Fintype V] [DecidableEq V] {G : SimpleGraph V} {S : Finset V}
    {u x y : V} (hS : G.IsIndepSet (S : Set V)) (hx : x ∈ oneTightNeighbors G S u)
    (hy : y ∈ oneTightNeighbors G S u) (hnadj : ¬ G.Adj x y) :
    G.IsIndepSet (twoOneSwap S u x y : Set V) := by
  have hxp := oneTight_props hx; have hyp := oneTight_props hy
  intro a ha b hb hab hadj; rw [Finset.mem_coe, mem_twoOneSwap] at ha hb
  rcases ha with rfl | rfl | ⟨hau, haS⟩ <;> rcases hb with rfl | rfl | ⟨hbu, hbS⟩
  · exact hab rfl
  · exact hnadj hadj
  · exact hxp.2.2 _ hbS hbu hadj
  · exact hnadj hadj.symm
  · exact hab rfl
  · exact hyp.2.2 _ hbS hbu hadj
  · exact hxp.2.2 _ haS hau hadj.symm
  · exact hyp.2.2 _ haS hau hadj.symm
  · exact hS haS hbS hab hadj

/-- Exact weight formula for `twoOneSwap S u x y` on distinct 1-tight neighbors `x ≠ y`. -/
theorem vertexWeight_twoOneSwap [Fintype V] [DecidableEq V] {G : SimpleGraph V} (ω : V → ℝ)
    {S : Finset V} {u x y : V} (hS : G.IsIndepSet (S : Set V))
    (hx : x ∈ oneTightNeighbors G S u) (hy : y ∈ oneTightNeighbors G S u) (hxy : x ≠ y) :
    vertexSetWeight ω (twoOneSwap S u x y) = vertexSetWeight ω S - ω u + ω x + ω y := by
  obtain ⟨hadj_ux, huS, _⟩ := oneTight_props hx; obtain ⟨hadj_uy, _, _⟩ := oneTight_props hy
  have hx_notS : x ∉ S := fun hxS ↦ hS huS hxS (G.ne_of_adj hadj_ux) hadj_ux
  have hy_notS : y ∉ S := fun hyS ↦ hS huS hyS (G.ne_of_adj hadj_uy) hadj_uy
  have hy_notEr : y ∉ S.erase u := fun h ↦ hy_notS (Finset.mem_of_mem_erase h)
  have hx_notIns : x ∉ insert y (S.erase u) := fun h ↦
    (Finset.mem_insert.mp h).elim hxy fun hxEr ↦ hx_notS (Finset.mem_of_mem_erase hxEr)
  rw [twoOneSwap_def, vertexSetWeight_insert ω hx_notIns, vertexSetWeight_insert ω hy_notEr,
    vertexSetWeight_erase ω huS]; ring

/-- `twoOneSwap S u x y` strictly increases `vertexSetWeight` iff `ω(u) < ω(x) + ω(y)`. -/
theorem vertexWeight_lt_twoOneSwap_iff [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (ω : V → ℝ) {S : Finset V} {u x y : V} (hS : G.IsIndepSet (S : Set V))
    (hx : x ∈ oneTightNeighbors G S u) (hy : y ∈ oneTightNeighbors G S u) (hxy : x ≠ y) :
    vertexSetWeight ω S < vertexSetWeight ω (twoOneSwap S u x y) ↔ ω u < ω x + ω y := by
  rw [vertexWeight_twoOneSwap ω hS hx hy hxy]; constructor <;> intro h <;> linarith

/-! ### 2. Alternating Augmenting Paths (AAP) -/

/-- Applies an alternating augmenting path `(U, Ubar)` to `S`, producing `(S \ U) ∪ Ubar`. -/
def applyAAP [DecidableEq V] (S U Ubar : Finset V) : Finset V := (S \ U) ∪ Ubar
lemma applyAAP_def [DecidableEq V] (S U Ubar : Finset V) :
    applyAAP S U Ubar = (S \ U) ∪ Ubar := by rfl

@[simp, grind =]
lemma mem_applyAAP [DecidableEq V] {S U Ubar : Finset V} {x : V} :
    x ∈ applyAAP S U Ubar ↔ (x ∈ S ∧ x ∉ U) ∨ x ∈ Ubar := by simp [applyAAP_def]

private lemma isIndepSet_applyAAP_set_iff [DecidableEq V] {G : SimpleGraph V}
    {S U Ubar : Finset V} (hS : G.IsIndepSet (S : Set V)) (hdisj : Disjoint Ubar S) :
    G.IsIndepSet (applyAAP S U Ubar : Set V) ↔ G.IsIndepSet (Ubar : Set V) ∧
      G.externalNeighborSet (Ubar : Set V) ∩ (S : Set V) ⊆ (U : Set V) := by
  constructor
  · intro hind
    refine ⟨hind.mono (by rw [applyAAP_def, Finset.coe_union]; exact Set.subset_union_right),
      fun s ⟨hsN, hsS⟩ ↦ ?_⟩
    obtain ⟨_, v, hvUbar, hadj⟩ := G.mem_externalNeighborSet_iff.mp hsN; by_contra hsU
    exact hind (Finset.mem_coe.mpr (mem_applyAAP.mpr (Or.inr hvUbar)))
      (Finset.mem_coe.mpr (mem_applyAAP.mpr (Or.inl ⟨hsS, hsU⟩))) (G.ne_of_adj hadj) hadj
  · rintro ⟨hUbar, hNsub⟩ a ha b hb hab hadj; rw [Finset.mem_coe, mem_applyAAP] at ha hb
    rcases ha with ⟨haS, haU⟩ | haUb <;> rcases hb with ⟨hbS, hbU⟩ | hbUb
    · exact hS haS hbS hab hadj
    · exact haU (hNsub ⟨G.mem_externalNeighborSet_iff.mpr
        ⟨Finset.disjoint_right.mp hdisj haS, b, hbUb, hadj.symm⟩, haS⟩)
    · exact hbU (hNsub ⟨G.mem_externalNeighborSet_iff.mpr
        ⟨Finset.disjoint_right.mp hdisj hbS, a, haUb, hadj⟩, hbS⟩)
    · exact hUbar haUb hbUb hab hadj

/-- `(S \ U) ∪ Ubar` is independent iff `Ubar` is independent and `N(Ubar) ∩ S ⊆ U`. -/
theorem isIndepSet_applyAAP_iff [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {S U Ubar : Finset V} (hS : G.IsIndepSet (S : Set V)) (hdisj : Disjoint Ubar S) :
    G.IsIndepSet (applyAAP S U Ubar : Set V) ↔
      G.IsIndepSet (Ubar : Set V) ∧ G.externalNeighborFinset Ubar ∩ S ⊆ U := by
  rw [isIndepSet_applyAAP_set_iff hS hdisj, ← Finset.coe_subset, Finset.coe_inter,
    G.coe_externalNeighborFinset]

/-- Exact weight change of `applyAAP S U Ubar` when `U ⊆ S` and `Disjoint Ubar S`. -/
theorem vertexWeight_applyAAP [DecidableEq V] (ω : V → ℝ) {S U Ubar : Finset V}
    (hUS : U ⊆ S) (hdisj : Disjoint Ubar S) :
    vertexSetWeight ω (applyAAP S U Ubar) =
      vertexSetWeight ω S - vertexSetWeight ω U + vertexSetWeight ω Ubar := by
  rw [applyAAP_def,
    vertexSetWeight_union_disjoint ω (Disjoint.mono_right Finset.sdiff_subset hdisj).symm,
    vertexSetWeight_sdiff ω hUS]

/-- `applyAAP S U Ubar` strictly increases `vertexSetWeight` iff `ω(U) < ω(Ubar)`. -/
theorem vertexWeight_lt_applyAAP_iff [DecidableEq V] (ω : V → ℝ) {S U Ubar : Finset V}
    (hUS : U ⊆ S) (hdisj : Disjoint Ubar S) :
    vertexSetWeight ω S < vertexSetWeight ω (applyAAP S U Ubar) ↔
      vertexSetWeight ω U < vertexSetWeight ω Ubar := by
  rw [vertexWeight_applyAAP ω hUS hdisj]; constructor <;> intro h <;> linarith

/-- Inductive AAP construction starting from `u ∈ S` or a 1-tight pair `(v, u)`, extending by
two vertices `x ∈ N(u), y ∈ N(x)` satisfying the three AAP conditions (allowing `y ∈ U`). -/
inductive AAPReachable (G : SimpleGraph V) (S : Finset V) :
    Finset V → Finset V → V → Prop
  | base_in {u : V} : u ∈ S → AAPReachable G S {u} ∅ u
  | base_pair {v u : V} : v ∉ S → u ∈ S →
      G.externalNeighborSet {v} ∩ (S : Set V) = {u} → AAPReachable G S {u} {v} u
  | step {U Ubar U' Ubar' : Finset V} {u x y : V} :
      AAPReachable G S U Ubar u → G.Adj u x → G.Adj x y →
      (∀ w ∈ Ubar, ¬ G.Adj x w) → x ∉ Ubar →
      G.externalNeighborSet {x} ∩ (S : Set V) = {u, y} → u ≠ y →
      (U' : Set V) = insert y (U : Set V) → (Ubar' : Set V) = insert x (Ubar : Set V) →
      AAPReachable G S U' Ubar' y

/-- Convenience finset step constructor for `AAPReachable` under `[Fintype V] [DecidableEq V]`. -/
theorem AAPReachable.step_insert [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {S U Ubar : Finset V} {u x y : V} (h : AAPReachable G S U Ubar u)
    (hux : G.Adj u x) (hxy : G.Adj x y) (hno : ∀ w ∈ Ubar, ¬ G.Adj x w) (hx : x ∉ Ubar)
    (hNx : G.externalNeighborFinset {x} ∩ S = {u, y}) (huy : u ≠ y) :
    AAPReachable G S (insert y U) (insert x Ubar) y := by
  refine AAPReachable.step h hux hxy hno hx ?_ huy (Finset.coe_insert y U)
    (Finset.coe_insert x Ubar)
  simpa [Finset.coe_inter, G.coe_externalNeighborFinset] using
    congrArg (fun A : Finset V ↦ (A : Set V)) hNx

/-- Specialization of `AAPReachable` to paths initiated from a 1-tight pair `(v, u)`. -/
inductive AAPTightReachable (G : SimpleGraph V) (S : Finset V) :
    Finset V → Finset V → V → Prop
  | base_pair {v u : V} : v ∉ S → u ∈ S →
      G.externalNeighborSet {v} ∩ (S : Set V) = {u} → AAPTightReachable G S {u} {v} u
  | step {U Ubar U' Ubar' : Finset V} {u x y : V} :
      AAPTightReachable G S U Ubar u → G.Adj u x → G.Adj x y →
      (∀ w ∈ Ubar, ¬ G.Adj x w) → x ∉ Ubar →
      G.externalNeighborSet {x} ∩ (S : Set V) = {u, y} → u ≠ y →
      (U' : Set V) = insert y (U : Set V) → (Ubar' : Set V) = insert x (Ubar : Set V) →
      AAPTightReachable G S U' Ubar' y

/-- Every 1-tight-started AAP is in particular an `AAPReachable` path. -/
theorem AAPTightReachable.toAAPReachable {G : SimpleGraph V} {S U Ubar : Finset V}
    {last : V} (h : AAPTightReachable G S U Ubar last) : AAPReachable G S U Ubar last := by
  induction h with
  | base_pair hv hu hN => exact AAPReachable.base_pair hv hu hN
  | step _ hux hxy hno hx hNx huy hU' hUb' ih =>
    exact AAPReachable.step ih hux hxy hno hx hNx huy hU' hUb'

private lemma aapReachable_invariants {G : SimpleGraph V} {S U Ubar : Finset V} {last : V}
    (hS : G.IsIndepSet (S : Set V)) (h : AAPReachable G S U Ubar last) :
    last ∈ U ∧ U ⊆ S ∧ Disjoint Ubar S ∧ G.IsIndepSet (Ubar : Set V) ∧
      G.externalNeighborSet (Ubar : Set V) ∩ (S : Set V) ⊆ (U : Set V) ∧
      U.card ≤ Ubar.card + 1 := by
  classical
  induction h with
  | base_in hu =>
    exact ⟨Finset.mem_singleton_self _, Finset.singleton_subset_iff.mpr hu,
      Finset.disjoint_empty_left S, by simp [IsIndepSet], by simp, by simp⟩
  | @base_pair v₀ u₀ hv hu hN =>
    exact ⟨Finset.mem_singleton_self _, Finset.singleton_subset_iff.mpr hu,
      Finset.disjoint_singleton_left.mpr hv, by simp [IsIndepSet], by simpa using hN.subset,
      by simp⟩
  | @step U₁ Ubar₁ U' Ubar' u x y _ hux _ hno hx hNx _ hU' hUb' ih =>
    obtain ⟨huU, hUS, hdisj, hUb_ind, hNsub, hcard⟩ := ih
    have hU'_eq : U' = insert y U₁ := Finset.coe_inj.mp (hU'.trans (Finset.coe_insert y U₁).symm)
    have hUb'_eq : Ubar' = insert x Ubar₁ :=
      Finset.coe_inj.mp (hUb'.trans (Finset.coe_insert x Ubar₁).symm)
    subst hU'_eq hUb'_eq
    have hy_in : y ∈ G.externalNeighborSet {x} ∩ (S : Set V) := hNx ▸ by simp
    have hx_notS : x ∉ S := fun hxS ↦ hS (hUS huU) hxS (G.ne_of_adj hux) hux
    have hUb'_ind : G.IsIndepSet ((insert x Ubar₁ : Finset V) : Set V) := by
      rw [Finset.coe_insert]; intro a ha b hb hab hadj
      rcases Set.mem_insert_iff.mp ha with rfl | haUb <;>
        rcases Set.mem_insert_iff.mp hb with rfl | hbUb
      · exact hab rfl
      · exact hno b hbUb hadj
      · exact hno a haUb hadj.symm
      · exact hUb_ind haUb hbUb hab hadj
    have hN'_sub : G.externalNeighborSet ((insert x Ubar₁ : Finset V) : Set V) ∩ (S : Set V) ⊆
        ((insert y U₁ : Finset V) : Set V) := fun s ⟨hsN, hsS⟩ ↦ by
      obtain ⟨_, w, hw, hadj_ws⟩ := G.mem_externalNeighborSet_iff.mp hsN
      rw [Finset.coe_insert] at hw ⊢
      rcases Set.mem_insert_iff.mp hw with rfl | hwUb
      · have hs_set : s ∈ ({u, y} : Set V) := hNx ▸ ⟨G.mem_externalNeighborSet_iff.mpr
          ⟨Set.notMem_singleton_iff.mpr (G.ne_of_adj hadj_ws).symm, w, rfl, hadj_ws⟩, hsS⟩
        rcases Set.mem_insert_iff.mp hs_set with rfl | hsy
        · exact Set.mem_insert_of_mem y huU
        · exact (Set.mem_singleton_iff.mp hsy) ▸ Set.mem_insert s _
      · exact Set.mem_insert_of_mem y (hNsub ⟨G.mem_externalNeighborSet_iff.mpr
          ⟨Finset.disjoint_right.mp hdisj hsS, w, hwUb, hadj_ws⟩, hsS⟩)
    have hcard' : (insert y U₁).card ≤ (insert x Ubar₁).card + 1 := by
      rw [Finset.card_insert_of_notMem hx]
      exact (Finset.card_insert_le y U₁).trans (Nat.add_le_add_right hcard 1)
    exact ⟨Finset.mem_insert_self y U₁, Finset.insert_subset_iff.mpr ⟨hy_in.2, hUS⟩,
      Finset.disjoint_insert_left.mpr ⟨hx_notS, hdisj⟩, hUb'_ind, hN'_sub, hcard'⟩

/-- Every `AAPReachable` path from an independent set `S` produces a valid independent set. -/
theorem isIndepSet_applyAAP_of_aapReachable [DecidableEq V] {G : SimpleGraph V}
    {S U Ubar : Finset V} {last : V} (hS : G.IsIndepSet (S : Set V))
    (h : AAPReachable G S U Ubar last) : G.IsIndepSet (applyAAP S U Ubar : Set V) := by
  have hinv := aapReachable_invariants hS h
  exact (isIndepSet_applyAAP_set_iff hS hinv.2.2.1).mpr ⟨hinv.2.2.2.1, hinv.2.2.2.2.1⟩

/-- Applying any `AAPReachable` path decreases cardinality by at most `1`. -/
theorem card_le_card_applyAAP_add_one_of_aapReachable [DecidableEq V]
    {G : SimpleGraph V} {S U Ubar : Finset V} {last : V} (hS : G.IsIndepSet (S : Set V))
    (h : AAPReachable G S U Ubar last) : S.card ≤ (applyAAP S U Ubar).card + 1 := by
  obtain ⟨_, hUS, hdisj, _, _, hcard⟩ := aapReachable_invariants hS h
  have hdisj' : Disjoint (S \ U) Ubar := (Disjoint.mono_right Finset.sdiff_subset hdisj).symm
  have hU_le : U.card ≤ S.card := Finset.card_le_card hUS
  rw [applyAAP_def, Finset.card_union_of_disjoint hdisj', Finset.card_sdiff_of_subset hUS]; omega

private lemma aapTightReachable_set_eq_and_card {G : SimpleGraph V}
    {S U Ubar : Finset V} {last : V} (hS : G.IsIndepSet (S : Set V))
    (h : AAPTightReachable G S U Ubar last) :
    G.externalNeighborSet (Ubar : Set V) ∩ (S : Set V) = (U : Set V) ∧ U.card ≤ Ubar.card := by
  classical
  induction h with
  | base_pair _ _ hN => exact ⟨by simpa using hN, le_rfl⟩
  | @step U₁ Ubar₁ U' Ubar' u x y hprev hux hxy hno hx hNx huy hU' hUb' ih =>
    have hU'_eq : U' = insert y U₁ := Finset.coe_inj.mp (hU'.trans (Finset.coe_insert y U₁).symm)
    have hUb'_eq : Ubar' = insert x Ubar₁ :=
      Finset.coe_inj.mp (hUb'.trans (Finset.coe_insert x Ubar₁).symm)
    subst hU'_eq hUb'_eq
    have hinv := aapReachable_invariants hS (AAPReachable.step hprev.toAAPReachable
      hux hxy hno hx hNx huy (Finset.coe_insert y U₁) (Finset.coe_insert x Ubar₁))
    refine ⟨Set.Subset.antisymm hinv.2.2.2.2.1 (fun z hz ↦ ?_), ?_⟩
    · have hzS : z ∈ S := hinv.2.1 hz
      have hz_notUb' : z ∉ insert x Ubar₁ := Finset.disjoint_right.mp hinv.2.2.1 hzS
      rcases Finset.mem_insert.mp hz with rfl | hzU₁
      · exact ⟨G.mem_externalNeighborSet_iff.mpr
          ⟨hz_notUb', x, Finset.mem_insert_self x Ubar₁, hxy⟩, hzS⟩
      · have hz_prev : z ∈ G.externalNeighborSet (Ubar₁ : Set V) ∩ (S : Set V) :=
          ih.1.symm ▸ Finset.mem_coe.mpr hzU₁
        obtain ⟨_, w, hwUb, hadj_wz⟩ := G.mem_externalNeighborSet_iff.mp hz_prev.1
        exact ⟨G.mem_externalNeighborSet_iff.mpr
          ⟨hz_notUb', w, Finset.mem_insert_of_mem hwUb, hadj_wz⟩, hzS⟩
    · rw [Finset.card_insert_of_notMem hx]
      exact (Finset.card_insert_le y U₁).trans (Nat.add_le_add_right ih.2 1)

/-- Every `AAPTightReachable` path satisfies `N(Ubar) ∩ S = U` and `|S| ≤ |applyAAP S U Ubar|`. -/
theorem externalNeighborFinset_inter_eq_and_card_le_of_aapTightReachable [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} {S U Ubar : Finset V} {last : V}
    (hS : G.IsIndepSet (S : Set V)) (h : AAPTightReachable G S U Ubar last) :
    G.externalNeighborFinset Ubar ∩ S = U ∧ S.card ≤ (applyAAP S U Ubar).card := by
  obtain ⟨_, hUS, hdisj, _, _, _⟩ := aapReachable_invariants hS h.toAAPReachable
  obtain ⟨heq, hcard⟩ := aapTightReachable_set_eq_and_card hS h
  have hdisj' : Disjoint (S \ U) Ubar := (Disjoint.mono_right Finset.sdiff_subset hdisj).symm
  have hU_le : U.card ≤ S.card := Finset.card_le_card hUS
  refine ⟨Finset.coe_inj.mp (by simpa [Finset.coe_inter, G.coe_externalNeighborFinset] using heq),
    ?_⟩
  rw [applyAAP_def, Finset.card_union_of_disjoint hdisj', Finset.card_sdiff_of_subset hUS]; omega

/-! ### 3. Difference-Core (`D-Core`) and Figure 3 Witness -/

/-- Union of all solutions in a population `C`: vertices appearing in at least one solution. -/
def dCoreUnion [DecidableEq V] (C : List (Finset V)) : Finset V := C.foldr (· ∪ ·) ∅
lemma dCoreUnion_def [DecidableEq V] (C : List (Finset V)) :
    dCoreUnion C = C.foldr (· ∪ ·) ∅ := by rfl

@[simp, grind =]
lemma mem_dCoreUnion [DecidableEq V] {C : List (Finset V)} {v : V} :
    v ∈ dCoreUnion C ↔ ∃ S ∈ C, v ∈ S := by
  rw [dCoreUnion_def]; induction C with | nil => simp | cons S rest ih => simp [ih]

/-- Intersection of all solutions in a nonempty population `C` (empty if `C = []`). -/
def dCoreCommon [DecidableEq V] (C : List (Finset V)) : Finset V :=
  match C with | [] => ∅ | S :: rest => rest.foldr (· ∩ ·) S
lemma dCoreCommon_def [DecidableEq V] (C : List (Finset V)) :
    dCoreCommon C = match C with | [] => ∅ | S :: rest => rest.foldr (· ∩ ·) S := by rfl

private lemma mem_foldr_inter_iff [DecidableEq V] (S : Finset V) (rest : List (Finset V))
    (v : V) : v ∈ rest.foldr (· ∩ ·) S ↔ v ∈ S ∧ ∀ T ∈ rest, v ∈ T := by
  induction rest with
  | nil => simp
  | cons T tl ih =>
    simp only [List.foldr_cons, Finset.mem_inter, ih, List.mem_cons, forall_eq_or_imp]; tauto

/-- For any nonempty population `C ≠ []`, `v ∈ dCoreCommon C` iff `v` belongs to every `S ∈ C`. -/
theorem mem_dCoreCommon_iff [DecidableEq V] {C : List (Finset V)} (hC : C ≠ []) {v : V} :
    v ∈ dCoreCommon C ↔ ∀ S ∈ C, v ∈ S := by
  cases C with
  | nil => exact absurd rfl hC
  | cons S rest => simp [dCoreCommon_def, mem_foldr_inter_iff]

/-- The **Difference-Core** (`D-Core`) vertex set `dCoreUnion C \ dCoreCommon C`. -/
def dCoreVertices [DecidableEq V] (C : List (Finset V)) : Finset V := dCoreUnion C \ dCoreCommon C
lemma dCoreVertices_def [DecidableEq V] (C : List (Finset V)) :
    dCoreVertices C = dCoreUnion C \ dCoreCommon C := by rfl

@[simp, grind =]
lemma mem_dCoreVertices [DecidableEq V] {C : List (Finset V)} {v : V} :
    v ∈ dCoreVertices C ↔ v ∈ dCoreUnion C ∧ v ∉ dCoreCommon C := by simp [dCoreVertices_def]

/-- Weight offset `ω(dCoreCommon C)` of vertices included in every solution of `C`. -/
def dCoreOffset [DecidableEq V] (ω : V → ℝ) (C : List (Finset V)) : ℝ :=
  vertexSetWeight ω (dCoreCommon C)
lemma dCoreOffset_def [DecidableEq V] (ω : V → ℝ) (C : List (Finset V)) :
    dCoreOffset ω C = vertexSetWeight ω (dCoreCommon C) := by rfl

/-- The induced **Difference-Core** subgraph `G[dCoreVertices C]`. -/
def dCoreGraph [DecidableEq V] (G : SimpleGraph V) (C : List (Finset V)) :
    SimpleGraph {v : V // v ∈ (dCoreVertices C : Set V)} := G.induce (dCoreVertices C : Set V)
lemma dCoreGraph_def [DecidableEq V] (G : SimpleGraph V) (C : List (Finset V)) :
    dCoreGraph G C = G.induce (dCoreVertices C : Set V) := by rfl

/-- Applies a `D-Core` independent set `S'` back to `V` by adjoining `dCoreCommon C`. -/
def applyDCore [DecidableEq V] (C : List (Finset V))
    (S' : Finset {v : V // v ∈ (dCoreVertices C : Set V)}) : Finset V :=
  S'.map ⟨Subtype.val, Subtype.val_injective⟩ ∪ dCoreCommon C
lemma applyDCore_def [DecidableEq V] (C : List (Finset V))
    (S' : Finset {v : V // v ∈ (dCoreVertices C : Set V)}) :
    applyDCore C S' = S'.map ⟨Subtype.val, Subtype.val_injective⟩ ∪ dCoreCommon C := by rfl

/-- No edge of `G` connects `dCoreVertices C` to `dCoreCommon C` for independent `C ≠ []`. -/
theorem not_adj_of_mem_dCoreVertices_of_mem_dCoreCommon [DecidableEq V] {G : SimpleGraph V}
    {C : List (Finset V)} (hC : C ≠ []) (hind : ∀ S ∈ C, G.IsIndepSet (S : Set V))
    {u v : V} (hu : u ∈ dCoreVertices C) (hv : v ∈ dCoreCommon C) : ¬ G.Adj u v := fun hadj ↦ by
  obtain ⟨S, hSC, huS⟩ := mem_dCoreUnion.mp (mem_dCoreVertices.mp hu).1
  exact hind S hSC huS ((mem_dCoreCommon_iff hC).mp hv S hSC) (G.ne_of_adj hadj) hadj

/-- Every independent set `S'` of `dCoreGraph G C` lifts via `applyDCore C S'` to `G`. -/
theorem isIndepSet_applyDCore [DecidableEq V] {G : SimpleGraph V} {C : List (Finset V)}
    (hC : C ≠ []) (hind : ∀ S ∈ C, G.IsIndepSet (S : Set V))
    {S' : Finset {v : V // v ∈ (dCoreVertices C : Set V)}}
    (hS' : (dCoreGraph G C).IsIndepSet (S' : Set {v : V // v ∈ (dCoreVertices C : Set V)})) :
    G.IsIndepSet (applyDCore C S' : Set V) := by
  obtain ⟨S₀, hS₀⟩ := List.exists_mem_of_ne_nil C hC
  have hCommon_ind : G.IsIndepSet (dCoreCommon C : Set V) :=
    (hind S₀ hS₀).mono fun x hx ↦ (mem_dCoreCommon_iff hC).mp hx S₀ hS₀
  rw [applyDCore_def, Finset.coe_union, Finset.coe_map]; intro a ha b hb hab hadj
  rcases ha with ⟨x, hx, rfl⟩ | haC <;> rcases hb with ⟨y, hy, rfl⟩ | hbC
  · exact hS' hx hy (fun h ↦ hab (congrArg Subtype.val h)) hadj
  · exact not_adj_of_mem_dCoreVertices_of_mem_dCoreCommon hC hind x.2 hbC hadj
  · exact not_adj_of_mem_dCoreVertices_of_mem_dCoreCommon hC hind y.2 haC hadj.symm
  · exact hCommon_ind haC hbC hab hadj

/-- Exact weight decomposition `ω(applyDCore C S') = ω(S') + dCoreOffset ω C`. -/
@[simp]
theorem vertexWeight_applyDCore [DecidableEq V] (ω : V → ℝ) (C : List (Finset V))
    (S' : Finset {v : V // v ∈ (dCoreVertices C : Set V)}) :
    vertexSetWeight ω (applyDCore C S') =
      vertexSetWeight (ω ∘ Subtype.val) S' + dCoreOffset ω C := by
  have hdisj : Disjoint (S'.map ⟨Subtype.val, Subtype.val_injective⟩) (dCoreCommon C) :=
    Finset.disjoint_left.mpr fun _ hx hcom ↦ by
      obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hx; exact (mem_dCoreVertices.mp u.2).2 hcom
  rw [applyDCore_def, vertexSetWeight_union_disjoint ω hdisj, vertexSetWeight_map,
    dCoreOffset_def]; rfl

/-- Every member solution `S ∈ C` has weight at most `α_ω(dCoreGraph G C) + dCoreOffset ω C`. -/
theorem le_maxIndepWeight_dCoreGraph_add_offset [DecidableEq V] {G : SimpleGraph V}
    (ω : V → ℝ) {C : List (Finset V)} {S : Finset V}
    [Fintype {v : V // v ∈ (dCoreVertices C : Set V)}]
    (hS_mem : S ∈ C) (hind : ∀ T ∈ C, G.IsIndepSet (T : Set V)) :
    vertexSetWeight ω S ≤
      (dCoreGraph G C).maxIndepWeight (ω ∘ Subtype.val) + dCoreOffset ω C := by
  classical
  have hC : C ≠ [] := List.ne_nil_of_mem hS_mem
  have hCom_sub : dCoreCommon C ⊆ S := fun v hv ↦ (mem_dCoreCommon_iff hC).mp hv S hS_mem
  have hDiff_sub : S \ dCoreCommon C ⊆ dCoreVertices C := fun v hv ↦
    mem_dCoreVertices.mpr ⟨mem_dCoreUnion.mpr ⟨S, hS_mem, (Finset.mem_sdiff.mp hv).1⟩,
      (Finset.mem_sdiff.mp hv).2⟩
  let S' : Finset {v : V // v ∈ (dCoreVertices C : Set V)} :=
    Finset.univ.filter fun u ↦ u.1 ∈ S \ dCoreCommon C
  have hS'_ind : (dCoreGraph G C).IsIndepSet
      (S' : Set {v : V // v ∈ (dCoreVertices C : Set V)}) := fun a ha b hb hab hadj ↦
    hind S hS_mem (Finset.mem_sdiff.mp (Finset.mem_filter.mp ha).2).1
      (Finset.mem_sdiff.mp (Finset.mem_filter.mp hb).2).1 (fun h ↦ hab (Subtype.ext h)) hadj
  have happly : applyDCore C S' = S := by
    ext v; simp only [applyDCore_def, Finset.mem_union, Finset.mem_map, Finset.mem_filter,
      Finset.mem_univ, true_and, Function.Embedding.coeFn_mk, Finset.mem_sdiff, S']
    exact ⟨fun h ↦ h.elim (fun ⟨_, ⟨hvS, _⟩, hval⟩ ↦ hval ▸ hvS) (fun hvCom ↦ hCom_sub hvCom),
      fun hvS ↦ if hvCom : v ∈ dCoreCommon C then Or.inr hvCom else
        Or.inl ⟨⟨v, hDiff_sub (Finset.mem_sdiff.mpr ⟨hvS, hvCom⟩)⟩, ⟨hvS, hvCom⟩, rfl⟩⟩
  rw [← happly, vertexWeight_applyDCore]
  linarith [vertexSetWeight_le_maxIndepWeight hS'_ind (ω := ω ∘ Subtype.val)]

/-- For any nonempty independent population `C`, every lifted `D-Core` optimal value is bounded
above by `α_ω(G)`. -/
theorem maxIndepWeight_dCoreGraph_add_offset_le [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (ω : V → ℝ) {C : List (Finset V)} (hC : C ≠ [])
    (hind : ∀ T ∈ C, G.IsIndepSet (T : Set V))
    [Fintype {v : V // v ∈ (dCoreVertices C : Set V)}] :
    (dCoreGraph G C).maxIndepWeight (ω ∘ Subtype.val) + dCoreOffset ω C ≤
      G.maxIndepWeight ω := by
  obtain ⟨S', hS', hmax⟩ := (dCoreGraph G C).exists_isMaxWeightIndepSet (ω ∘ Subtype.val)
  have hind_lift := isIndepSet_applyDCore hC hind hS'.isIndepSet
  have hwt := vertexWeight_applyDCore ω C S'
  rw [← hmax, ← hwt]
  exact vertexSetWeight_le_maxIndepWeight hind_lift

/-- The 15 edges of the Figure 3 `D-Core` illustration on `Fin 10` (`0=a..3=d, 4=u..9=z`). -/
def chilsFig3Edges : Finset (Sym2 (Fin 10)) :=
  {s(6, 5), s(5, 7), s(5, 8), s(5, 9), s(4, 7), s(4, 8), s(4, 9), s(8, 9),
   s(6, 7), s(0, 4), s(0, 2), s(1, 9), s(1, 5), s(2, 8), s(3, 7)}
lemma chilsFig3Edges_def : chilsFig3Edges =
    {s(6, 5), s(5, 7), s(5, 8), s(5, 9), s(4, 7), s(4, 8), s(4, 9), s(8, 9),
     s(6, 7), s(0, 4), s(0, 2), s(1, 9), s(1, 5), s(2, 8), s(3, 7)} := by rfl

/-- The 10-vertex Figure 3 graph illustrating `D-Core` construction. -/
def chilsFig3Graph : SimpleGraph (Fin 10) :=
  SimpleGraph.fromEdgeSet (chilsFig3Edges : Set (Sym2 (Fin 10)))
lemma chilsFig3Graph_def :
    chilsFig3Graph = SimpleGraph.fromEdgeSet (chilsFig3Edges : Set (Sym2 (Fin 10))) := by rfl

/-- Solution 1 `{u, v, c, d} = {4, 5, 2, 3}` in Figure 3. -/
def chilsFig3Sol1 : Finset (Fin 10) := {4, 5, 2, 3}
/-- Solution 2 `{z, w, c, d} = {9, 6, 2, 3}` in Figure 3. -/
def chilsFig3Sol2 : Finset (Fin 10) := {9, 6, 2, 3}
/-- Solution 3 `{u, w, b, c, d} = {4, 6, 1, 2, 3}` in Figure 3. -/
def chilsFig3Sol3 : Finset (Fin 10) := {4, 6, 1, 2, 3}

/-- Three-solution population `[S₁, S₂, S₃]` from Figure 3. -/
def chilsFig3Pop : List (Finset (Fin 10)) := [chilsFig3Sol1, chilsFig3Sol2, chilsFig3Sol3]
lemma chilsFig3Pop_def : chilsFig3Pop = [chilsFig3Sol1, chilsFig3Sol2, chilsFig3Sol3] := by rfl

/-- Verification of Figure 3: all three solutions in `chilsFig3Pop` are independent,
`dCoreCommon = {2, 3}`, `dCoreVertices = {9, 5, 6, 4, 1}`, and complement `{0, 7, 8}`. -/
theorem chils_fig3_dCore_witness :
    (∀ S ∈ chilsFig3Pop, chilsFig3Graph.IsIndepSet (S : Set (Fin 10))) ∧
      dCoreCommon chilsFig3Pop = {2, 3} ∧ dCoreVertices chilsFig3Pop = {9, 5, 6, 4, 1} ∧
      (dCoreUnion chilsFig3Pop)ᶜ = {0, 7, 8} := by
  have hne : chilsFig3Pop ≠ [] := by simp [chilsFig3Pop_def]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro S hS a ha b hb _ hadj
    rw [chilsFig3Graph_def, fromEdgeSet_adj, Finset.mem_coe] at hadj
    rw [chilsFig3Pop_def, List.mem_cons, List.mem_cons, List.mem_singleton] at hS
    rcases hS with rfl | rfl | rfl
    · simp only [chilsFig3Sol1, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
        exact absurd hadj.1 (by decide)
    · simp only [chilsFig3Sol2, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
        exact absurd hadj.1 (by decide)
    · simp only [chilsFig3Sol3, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl | rfl | rfl | rfl <;>
        rcases hb with rfl | rfl | rfl | rfl | rfl <;> exact absurd hadj.1 (by decide)
  · ext v; rw [mem_dCoreCommon_iff hne]
    fin_cases v <;> simp [chilsFig3Pop_def, chilsFig3Sol1, chilsFig3Sol2, chilsFig3Sol3]
  · ext v; rw [mem_dCoreVertices, mem_dCoreUnion, mem_dCoreCommon_iff hne]
    fin_cases v <;> simp [chilsFig3Pop_def, chilsFig3Sol1, chilsFig3Sol2, chilsFig3Sol3]
  · ext v; rw [Finset.mem_compl, mem_dCoreUnion]
    fin_cases v <;> simp [chilsFig3Pop_def, chilsFig3Sol1, chilsFig3Sol2, chilsFig3Sol3]

private instance instDecidableRelChilsFig3GraphAdj : DecidableRel chilsFig3Graph.Adj := fun u v ↦
  decidable_of_iff (s(u, v) ∈ chilsFig3Edges ∧ u ≠ v) (by
    rw [chilsFig3Graph_def, fromEdgeSet_adj, Finset.mem_coe])

/-- Concrete Figure 3 joint witness connecting Section 5 operators: on `(chilsFig3Graph,
chilsFig3Sol1)`, `1, 6` are 1-tight neighbors of `5` with `twoOneSwap chilsFig3Sol1 5 1 6 =
chilsFig3Sol3`, `AAPTightReachable chilsFig3Graph chilsFig3Sol1 {4, 5} {6, 9} 4` yields
`chilsFig3Sol2`, and `isIndepSet_applyDCore` lifts `D-Core` subset `{1, 4, 6}` to
`chilsFig3Sol3`. -/
theorem chils_fig3_aap_and_applyDCore_witness :
    (1 : Fin 10) ∈ oneTightNeighbors chilsFig3Graph chilsFig3Sol1 5 ∧
      (6 : Fin 10) ∈ oneTightNeighbors chilsFig3Graph chilsFig3Sol1 5 ∧
      ¬ chilsFig3Graph.Adj 1 6 ∧
      twoOneSwap chilsFig3Sol1 5 1 6 = chilsFig3Sol3 ∧
      AAPTightReachable chilsFig3Graph chilsFig3Sol1 {4, 5} {6, 9} 4 ∧
      applyAAP chilsFig3Sol1 {4, 5} {6, 9} = chilsFig3Sol2 ∧
      ∃ S' : Finset {v : Fin 10 // v ∈ (dCoreVertices chilsFig3Pop : Set (Fin 10))},
        (dCoreGraph chilsFig3Graph chilsFig3Pop).IsIndepSet (S' : Set _) ∧
        chilsFig3Graph.IsIndepSet (applyDCore chilsFig3Pop S' : Set (Fin 10)) ∧
        applyDCore chilsFig3Pop S' = chilsFig3Sol3 := by
  have h1tight : (1 : Fin 10) ∈ oneTightNeighbors chilsFig3Graph chilsFig3Sol1 5 := by
    rw [mem_oneTightNeighbors]; refine ⟨?_, ?_⟩
    · rw [mem_externalNeighborFinset_iff]
      exact ⟨by decide, 5, by simp, by decide⟩
    · ext x; rw [Finset.mem_inter, mem_externalNeighborFinset_iff]
      fin_cases x <;>
        simp only [chilsFig3Sol1, Finset.mem_singleton, exists_eq_left, Finset.mem_insert] <;>
        decide
  have h6tight : (6 : Fin 10) ∈ oneTightNeighbors chilsFig3Graph chilsFig3Sol1 5 := by
    rw [mem_oneTightNeighbors]; refine ⟨?_, ?_⟩
    · rw [mem_externalNeighborFinset_iff]
      exact ⟨by decide, 5, by simp, by decide⟩
    · ext x; rw [Finset.mem_inter, mem_externalNeighborFinset_iff]
      fin_cases x <;>
        simp only [chilsFig3Sol1, Finset.mem_singleton, exists_eq_left, Finset.mem_insert] <;>
        decide
  have hswap : twoOneSwap chilsFig3Sol1 5 1 6 = chilsFig3Sol3 := by
    ext x; rw [mem_twoOneSwap]; fin_cases x <;> simp [chilsFig3Sol1, chilsFig3Sol3]
  have haap0 : AAPTightReachable chilsFig3Graph chilsFig3Sol1 {5} {6} 5 := by
    refine AAPTightReachable.base_pair (by decide) (by decide) ?_
    ext x; rw [Set.mem_inter_iff, mem_externalNeighborSet_iff]; fin_cases x <;>
      simp only [chilsFig3Sol1, Set.mem_singleton_iff, exists_eq_left, SetLike.mem_coe,
        Finset.mem_insert, Finset.mem_singleton] <;> decide
  have haap : AAPTightReachable chilsFig3Graph chilsFig3Sol1 {4, 5} {6, 9} 4 := by
    refine AAPTightReachable.step (x := 9) (y := 4) haap0 (by decide) (by decide)
      (fun w hw ↦ by simp only [Finset.mem_singleton] at hw; subst hw; decide)
      (by decide) ?_ (by decide) (by ext x; simp) (by ext x; simp; tauto)
    ext x; rw [Set.mem_inter_iff, mem_externalNeighborSet_iff]; fin_cases x <;>
      simp only [chilsFig3Sol1, Set.mem_singleton_iff, exists_eq_left, SetLike.mem_coe,
        Finset.mem_insert, Finset.mem_singleton, Set.mem_insert_iff] <;> decide
  have happly_aap : applyAAP chilsFig3Sol1 {4, 5} {6, 9} = chilsFig3Sol2 := by
    ext x; rw [mem_applyAAP]; fin_cases x <;> simp [chilsFig3Sol1, chilsFig3Sol2]
  have hdcore_mem : ∀ z ∈ ({1, 4, 6} : Finset (Fin 10)),
      z ∈ (dCoreVertices chilsFig3Pop : Set (Fin 10)) := by
    intro z hz; rw [Finset.mem_coe, chils_fig3_dCore_witness.2.2.1]; fin_cases z <;> simp_all
  let v1 : {v : Fin 10 // v ∈ (dCoreVertices chilsFig3Pop : Set (Fin 10))} :=
    ⟨1, hdcore_mem 1 (by simp)⟩
  let v4 : {v : Fin 10 // v ∈ (dCoreVertices chilsFig3Pop : Set (Fin 10))} :=
    ⟨4, hdcore_mem 4 (by simp)⟩
  let v6 : {v : Fin 10 // v ∈ (dCoreVertices chilsFig3Pop : Set (Fin 10))} :=
    ⟨6, hdcore_mem 6 (by simp)⟩
  let S' : Finset {v : Fin 10 // v ∈ (dCoreVertices chilsFig3Pop : Set (Fin 10))} := {v1, v4, v6}
  have hS'ind : (dCoreGraph chilsFig3Graph chilsFig3Pop).IsIndepSet (S' : Set _) := by
    intro a ha b hb hab hadj
    change chilsFig3Graph.Adj a.1 b.1 at hadj
    simp only [S', Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      dsimp only [v1, v4, v6] at hadj <;>
      (first | exact hab rfl | exact absurd hadj (by decide))
  have hlifted : applyDCore chilsFig3Pop S' = chilsFig3Sol3 := by
    ext x; rw [applyDCore_def, Finset.mem_union, Finset.mem_map, chils_fig3_dCore_witness.2.1]
    fin_cases x <;> simp [S', v1, v4, v6, chilsFig3Sol3]
  exact ⟨h1tight, h6tight, by decide, hswap, haap, happly_aap, S', hS'ind,
    isIndepSet_applyDCore (by simp [chilsFig3Pop_def]) chils_fig3_dCore_witness.1 hS'ind,
    hlifted⟩

/-! ### 4. `BASELINE` Backtrack and `CHILS` Population Monotonicity -/

/-- One iteration of `BASELINE` local search with backtracking (`ω(S) ≤ ω(S_cand)`). -/
noncomputable def baselineIter (ω : V → ℝ) (S S_cand : Finset V) : Finset V :=
  @ite _ (vertexSetWeight ω S_cand < vertexSetWeight ω S) (Classical.propDecidable _) S S_cand
lemma baselineIter_def (ω : V → ℝ) (S S_cand : Finset V) :
    baselineIter ω S S_cand =
      @ite _ (vertexSetWeight ω S_cand < vertexSetWeight ω S)
        (Classical.propDecidable _) S S_cand := by
  rfl

/-- `baselineIter` preserves independence whenever both `S` and `S_cand` are independent. -/
theorem isIndepSet_baselineIter {G : SimpleGraph V} {ω : V → ℝ} {S S_cand : Finset V}
    (hS : G.IsIndepSet (S : Set V)) (hCand : G.IsIndepSet (S_cand : Set V)) :
    G.IsIndepSet (baselineIter ω S S_cand : Set V) := by
  rw [baselineIter_def]; split_ifs <;> assumption

/-- `baselineIter` never decreases total vertex weight. -/
theorem le_vertexWeight_baselineIter (ω : V → ℝ) (S S_cand : Finset V) :
    vertexSetWeight ω S ≤ vertexSetWeight ω (baselineIter ω S S_cand) := by
  rw [baselineIter_def]; split_ifs with h
  · exact le_rfl
  · linarith

/-- Maximum solution weight across a `P`-slot population `C : Fin P → Finset V`. -/
noncomputable def popMaxWeight {P : ℕ} [NeZero P] (ω : V → ℝ) (C : Fin P → Finset V) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i ↦ vertexSetWeight ω (C i)
lemma popMaxWeight_def {P : ℕ} [NeZero P] (ω : V → ℝ) (C : Fin P → Finset V) :
    popMaxWeight ω C =
      Finset.univ.sup' Finset.univ_nonempty fun i ↦ vertexSetWeight ω (C i) := by rfl

/-- Every slot `i` has weight at most `popMaxWeight ω C`. -/
theorem vertexWeight_le_popMaxWeight {P : ℕ} [NeZero P] (ω : V → ℝ) (C : Fin P → Finset V)
    (i : Fin P) : vertexSetWeight ω (C i) ≤ popMaxWeight ω C :=
  Finset.le_sup' (fun j ↦ vertexSetWeight ω (C j)) (Finset.mem_univ i)

/-- Parallel `D-Core` replacement phase of `CHILS` (`alg:pils`, lines 99–105). -/
noncomputable def chilsDCoreStep [DecidableEq V] {P : ℕ} (ω : V → ℝ) (C : Fin P → Finset V)
    (bestIdx : Fin P)
    (S' : Fin P → Finset {v : V // v ∈ (dCoreVertices (List.ofFn C) : Set V)})
    (i : Fin P) : Finset V :=
  @ite _ (vertexSetWeight ω (C i) ≤
    vertexSetWeight (ω ∘ Subtype.val) (S' i) + dCoreOffset ω (List.ofFn C) ∨
      (Odd i.1 ∧ i ≠ bestIdx)) (Classical.propDecidable _) (applyDCore (List.ofFn C) (S' i)) (C i)
lemma chilsDCoreStep_def [DecidableEq V] {P : ℕ} (ω : V → ℝ) (C : Fin P → Finset V)
    (bestIdx : Fin P)
    (S' : Fin P → Finset {v : V // v ∈ (dCoreVertices (List.ofFn C) : Set V)}) (i : Fin P) :
    chilsDCoreStep ω C bestIdx S' i =
      @ite _ (vertexSetWeight ω (C i) ≤
        vertexSetWeight (ω ∘ Subtype.val) (S' i) + dCoreOffset ω (List.ofFn C) ∨
          (Odd i.1 ∧ i ≠ bestIdx)) (Classical.propDecidable _)
        (applyDCore (List.ofFn C) (S' i)) (C i) := by rfl

/-- Every slot of `chilsDCoreStep` remains a valid independent set of `G`. -/
theorem isIndepSet_chilsDCoreStep [DecidableEq V] {P : ℕ} [NeZero P] {G : SimpleGraph V}
    {ω : V → ℝ} {C : Fin P → Finset V} (bestIdx : Fin P)
    {S' : Fin P → Finset {v : V // v ∈ (dCoreVertices (List.ofFn C) : Set V)}}
    (hC : ∀ j : Fin P, G.IsIndepSet (C j : Set V))
    (hS' : ∀ j : Fin P, (dCoreGraph G (List.ofFn C)).IsIndepSet
      (S' j : Set {v : V // v ∈ (dCoreVertices (List.ofFn C) : Set V)})) (i : Fin P) :
    G.IsIndepSet (chilsDCoreStep ω C bestIdx S' i : Set V) := by
  rw [chilsDCoreStep_def]; split_ifs
  · have hne : List.ofFn C ≠ [] := List.ofFn_eq_nil_iff.not.mpr (NeZero.ne P)
    have hall : ∀ T ∈ List.ofFn C, G.IsIndepSet (T : Set V) := fun T hT ↦ by
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hT; exact hC j
    exact isIndepSet_applyDCore hne hall (hS' i)
  · exact hC i

/-- `chilsDCoreStep` never decreases `popMaxWeight` when `C bestIdx` is optimal in `C`. -/
theorem le_popMaxWeight_chilsDCoreStep [DecidableEq V] {P : ℕ} [NeZero P] (ω : V → ℝ)
    (C : Fin P → Finset V) (bestIdx : Fin P)
    (hbest : vertexSetWeight ω (C bestIdx) = popMaxWeight ω C)
    (S' : Fin P → Finset {v : V // v ∈ (dCoreVertices (List.ofFn C) : Set V)}) :
    popMaxWeight ω C ≤ popMaxWeight ω (chilsDCoreStep ω C bestIdx S') := by
  rw [← hbest]
  refine (?_ : vertexSetWeight ω (C bestIdx) ≤
      vertexSetWeight ω (chilsDCoreStep ω C bestIdx S' bestIdx)).trans
    (vertexWeight_le_popMaxWeight ω (chilsDCoreStep ω C bestIdx S') bestIdx)
  rw [chilsDCoreStep_def]; split_ifs with h
  · rcases h with hle | ⟨_, hne⟩
    · rwa [vertexWeight_applyDCore]
    · exact absurd rfl hne
  · exact le_rfl

/-- `CHILS` diversification (`parallel_perturbe`): perturbs odd slots other than `bestIdx`. -/
def chilsParallelPerturb {P : ℕ} (C : Fin P → Finset V) (bestIdx : Fin P)
    (P_cand : Fin P → Finset V) (i : Fin P) : Finset V :=
  if Odd i.1 ∧ i ≠ bestIdx then P_cand i else C i
lemma chilsParallelPerturb_def {P : ℕ} (C : Fin P → Finset V) (bestIdx : Fin P)
    (P_cand : Fin P → Finset V) (i : Fin P) :
    chilsParallelPerturb C bestIdx P_cand i =
      if Odd i.1 ∧ i ≠ bestIdx then P_cand i else C i := by rfl

/-- `chilsParallelPerturb` preserves independence across all slots. -/
theorem isIndepSet_chilsParallelPerturb {P : ℕ} {G : SimpleGraph V} {C P_cand : Fin P → Finset V}
    (bestIdx : Fin P) (hC : ∀ j : Fin P, G.IsIndepSet (C j : Set V))
    (hP : ∀ j : Fin P, G.IsIndepSet (P_cand j : Set V)) (i : Fin P) :
    G.IsIndepSet (chilsParallelPerturb C bestIdx P_cand i : Set V) := by
  rw [chilsParallelPerturb_def]; split_ifs
  · exact hP i
  · exact hC i

/-- `chilsParallelPerturb` never decreases `popMaxWeight` when `C bestIdx` is optimal in `C`. -/
theorem le_popMaxWeight_chilsParallelPerturb {P : ℕ} [NeZero P] (ω : V → ℝ)
    (C P_cand : Fin P → Finset V) (bestIdx : Fin P)
    (hbest : vertexSetWeight ω (C bestIdx) = popMaxWeight ω C) :
    popMaxWeight ω C ≤ popMaxWeight ω (chilsParallelPerturb C bestIdx P_cand) := by
  rw [← hbest]
  have hfix : chilsParallelPerturb C bestIdx P_cand bestIdx = C bestIdx := by
    rw [chilsParallelPerturb_def]; split_ifs with h
    · exact absurd rfl h.2
    · rfl
  rw [← hfix]
  exact vertexWeight_le_popMaxWeight ω (chilsParallelPerturb C bestIdx P_cand) bestIdx

end Papers.arxiv_2412_14198
