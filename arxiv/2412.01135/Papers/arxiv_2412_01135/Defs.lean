module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cashous Bortner, John Gilliana, Dev Patel,
   Zaia Tamras, "Graph-Based Proofs of Indistinguishability of Linear Compartmental Models",
   arXiv:2412.01135, https://arxiv.org/abs/2412.01135. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.RootedForest
public import PaperLib.Combinatorics.MatrixTree.Directed
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Elementary

/-!
# Definitions for Linear Compartmental Models, Incoming Forests, and Indistinguishability

Core definitions and definitional API lemmas for Cashous Bortner, John Gilliana, Dev Patel, and
Zaia Tamras, *Graph-Based Proofs of Indistinguishability of Linear Compartmental Models*
(`arXiv:2412.01135`, submitted 2024-12-02).

## Main declarations

- `Papers.arxiv_2412_01135.pairMultigraph`, `arcFinset`, `IsIncomingForest`,
  `incomingForests`, `incomingForestsPath`, `productivity`
- `Papers.arxiv_2412_01135.RateParam`, `LinearCompartmentalModel`,
  `LinearCompartmentalModel.paramFinset`, `LinearCompartmentalModel.Param`,
  `LinearCompartmentalModel.IsSkeletalPathModel`, `LinearCompartmentalModel.pathLeakModel`,
  `LinearCompartmentalModel.pathReturnGraph`, `LinearCompartmentalModel.pathCycleModel`
- `Papers.arxiv_2412_01135.LinearCompartmentalModel.compartmentalMatrix`,
  `LinearCompartmentalModel.IsCompartmentalTrajectory`,
  `LinearCompartmentalModel.universalMatrix`, `LinearCompartmentalModel.ioCoeffC`,
  `LinearCompartmentalModel.ioCoeffDAt`, `Papers.arxiv_2412_01135.SatisfiesInputOutputODE`,
  `LinearCompartmentalModel.coeffMapAt`
- `Papers.arxiv_2412_01135.LinearCompartmentalModel.IsPermIndistinguishableVia`,
  `LinearCompartmentalModel.IsPermIndistinguishable`
- `Papers.arxiv_2412_01135.elemSymmOn`
- `Papers.arxiv_2412_01135.LinearCompartmentalModel.associatedGraph`,
  `LinearCompartmentalModel.associatedGraphStar`,
  `LinearCompartmentalModel.associatedEdgeWeight`

## Source correspondence

- `indist-ug.tex`:
  - Section 1.1: `pairMultigraph`, `arcFinset`, `IsIncomingForest`,
    `incomingForests`, `incomingForestsPath`, `productivity`.
  - Section 1.2: `RateParam`, `LinearCompartmentalModel`,
    `IsSkeletalPathModel`, `pathLeakModel`, `pathReturnGraph`, `pathCycleModel`,
    `compartmentalMatrix`, `IsCompartmentalTrajectory`, `SatisfiesInputOutputODE`, `coeffMapAt`.
  - Section 1.3: `IsPermIndistinguishableVia`,
    `IsPermIndistinguishable`.
  - Section 1.4: `elemSymmOn`, `elemSymmOn_zero`, `elemSymmOn_of_neg`.
  - Section 2: `associatedGraph`, `associatedGraphStar`, `associatedEdgeWeight`.

## Formalization Notes

- Section 1.2's four-branch piecewise display for the compartmental matrix implicitly assumes the
  underlying digraph is loopless so off-diagonal transfer entries do not overlap diagonal outflow;
  `compartmentalMatrix` cancels any self-loop unconditionally and
  `compartmentalMatrix_apply_of_isLoopless` recovers the four-branch formula when loopless.
- Section 1.4's remark states $\sigma_0(Q) = 1$ and $\sigma_i(Q) = 0$ for $i < 0$ or
  $Q = \emptyset$; at $(0, \emptyset)$, $\sigma_0(\emptyset) = 1$ takes precedence
  (`elemSymmOn_zero`, `elemSymmOn_empty_of_ne_zero`).
-/

public section

open scoped BigOperators Graph

namespace Papers.arxiv_2412_01135

/-! ### Section 1.1: Incoming Forests and Edge Productivity -/

section IncomingForests

variable {V : Type*}

/-- Canonical directed multigraph on vertex type `V` with edge type `V × V`. -/
def pairMultigraph (V : Type*) : DirectedMultigraph V (V × V) :=
  ⟨Prod.fst, Prod.snd⟩

lemma pairMultigraph_def (V : Type*) :
    pairMultigraph V = ⟨Prod.fst, Prod.snd⟩ := by unfold pairMultigraph; rfl

@[simp, grind =]
theorem pairMultigraph_src (V : Type*) (e : V × V) :
    (pairMultigraph V).src e = e.1 := by unfold pairMultigraph; rfl

@[simp, grind =]
theorem pairMultigraph_tgt (V : Type*) (e : V × V) :
    (pairMultigraph V).tgt e = e.2 := by unfold pairMultigraph; rfl

/-- Finite set of directed arcs `(u, v)` of a finite digraph `D`. -/
noncomputable def arcFinset [Fintype V] (D : Digraph V) : Finset (V × V) :=
  @Finset.filter (V × V) (fun e ↦ D.Adj e.1 e.2) (Classical.decPred _) Finset.univ

lemma arcFinset_def [Fintype V] (D : Digraph V) :
    arcFinset D =
      @Finset.filter (V × V) (fun e ↦ D.Adj e.1 e.2) (Classical.decPred _) Finset.univ := by
  unfold arcFinset; rfl

@[simp, grind =]
theorem mem_arcFinset [Fintype V] {D : Digraph V} {e : V × V} :
    e ∈ arcFinset D ↔ D.Adj e.1 e.2 := by
  simp [arcFinset_def]

/-- A finite set of directed edges `F : Finset (V × V)` is an incoming forest if its underlying
undirected multigraph has no cycles (`Graph.IsForest`) and every vertex has out-degree at most `1`.
-/
def IsIncomingForest {V : Type*} (F : Finset (V × V)) : Prop :=
  ((pairMultigraph V).restrictGraph F).IsForest ∧
    ∀ u v₁ v₂ : V, (u, v₁) ∈ F → (u, v₂) ∈ F → v₁ = v₂

lemma isIncomingForest_def {V : Type*} (F : Finset (V × V)) :
    IsIncomingForest F =
      (((pairMultigraph V).restrictGraph F).IsForest ∧
        ∀ u v₁ v₂ : V, (u, v₁) ∈ F → (u, v₂) ∈ F → v₁ = v₂) := by
  unfold IsIncomingForest; rfl

@[grind =]
theorem isIncomingForest_iff {V : Type*} {F : Finset (V × V)} :
    IsIncomingForest F ↔
      ((pairMultigraph V).restrictGraph F).IsForest ∧
        ∀ u v₁ v₂ : V, (u, v₁) ∈ F → (u, v₂) ∈ F → v₁ = v₂ := by
  rw [isIncomingForest_def]

/-- Finite set $\mathcal{F}_k(D)$ of `k`-edge incoming forests in `D`. -/
noncomputable def incomingForests [Fintype V] (D : Digraph V) (k : ℕ) :
    Finset (Finset (V × V)) :=
  @Finset.filter (Finset (V × V)) (fun F ↦ IsIncomingForest F ∧ F.card = k)
    (Classical.decPred _) (arcFinset D).powerset

lemma incomingForests_def [Fintype V] (D : Digraph V) (k : ℕ) :
    incomingForests D k =
      @Finset.filter (Finset (V × V)) (fun F ↦ IsIncomingForest F ∧ F.card = k)
        (Classical.decPred _) (arcFinset D).powerset := by
  unfold incomingForests; rfl

@[simp, grind =]
theorem mem_incomingForests [Fintype V] {D : Digraph V} {k : ℕ} {F : Finset (V × V)} :
    F ∈ incomingForests D k ↔ F ⊆ arcFinset D ∧ IsIncomingForest F ∧ F.card = k := by
  simp [incomingForests_def]

/-- Finite set $\mathcal{F}_k^{u, v}(D)$ of `k`-edge incoming forests in `D` containing a
directed path from `u` to `v`. -/
noncomputable def incomingForestsPath [Fintype V] (D : Digraph V) (k : ℕ) (u v : V) :
    Finset (Finset (V × V)) :=
  @Finset.filter (Finset (V × V)) (fun F ↦ (pairMultigraph V).ReachesIn F u v)
    (Classical.decPred _) (incomingForests D k)

lemma incomingForestsPath_def [Fintype V] (D : Digraph V) (k : ℕ) (u v : V) :
    incomingForestsPath D k u v =
      @Finset.filter (Finset (V × V)) (fun F ↦ (pairMultigraph V).ReachesIn F u v)
        (Classical.decPred _) (incomingForests D k) := by
  unfold incomingForestsPath; rfl

@[simp, grind =]
theorem mem_incomingForestsPath [Fintype V] {D : Digraph V} {k : ℕ} {u v : V}
    {F : Finset (V × V)} :
    F ∈ incomingForestsPath D k u v ↔
      F ∈ incomingForests D k ∧ (pairMultigraph V).ReachesIn F u v := by
  simp [incomingForestsPath_def]

/-- Productivity $\pi_F = \prod_{e \in F} L(e)$ of an edge set `F` under edge-label map `L`. -/
def productivity {R : Type*} [CommMonoid R] (L : V × V → R) (F : Finset (V × V)) : R :=
  ∏ e ∈ F, L e

lemma productivity_def {R : Type*} [CommMonoid R] (L : V × V → R) (F : Finset (V × V)) :
    productivity L F = ∏ e ∈ F, L e := by
  unfold productivity; rfl

@[simp, grind =]
theorem productivity_empty {R : Type*} [CommMonoid R] (L : V × V → R) :
    productivity L (∅ : Finset (V × V)) = 1 := by
  simp [productivity_def]

/-- Productivity of inserting a fresh edge `e ∉ F` multiplies by `L e`. -/
theorem productivity_insert [DecidableEq V] {R : Type*} [CommMonoid R] (L : V × V → R)
    {e : V × V} {F : Finset (V × V)} (he : e ∉ F) :
    productivity L (insert e F) = L e * productivity L F := by
  simp [productivity_def, Finset.prod_insert he]

@[simp, grind =]
theorem productivity_singleton {R : Type*} [CommMonoid R] (L : V × V → R) (e : V × V) :
    productivity L {e} = L e := by
  simp [productivity_def]

/-- The directed path `Digraph.orientedPath n` on `Fin n` has no self-loops. -/
@[simp]
theorem isLoopless_orientedPath (n : ℕ) : (Digraph.orientedPath n).IsLoopless :=
  (Digraph.isOriented_orientedPath n).isLoopless

/-- In `Digraph.orientedPath n`, vertex `i` reaches vertex `j` whenever `i.val ≤ j.val`. -/
theorem reflTransGen_orientedPath_of_le {n : ℕ} {i j : Fin n} (hij : i.val ≤ j.val) :
    Relation.ReflTransGen (Digraph.orientedPath n).Adj i j := by
  have hstep : ∀ (d : ℕ) (hd : i.val + d < n),
      Relation.ReflTransGen (Digraph.orientedPath n).Adj i ⟨i.val + d, hd⟩ := by
    intro d
    induction d with
    | zero => intro hd; exact (show i = ⟨i.val + 0, hd⟩ from Fin.ext rfl) ▸ .refl
    | succ d ih =>
      intro hd; exact (ih (by omega)).tail (by simp [Digraph.orientedPath_adj, Nat.add_assoc])
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hij
  exact (Fin.ext hd.symm : (⟨i.val + d, hd ▸ j.isLt⟩ : Fin n) = j) ▸ hstep d (hd ▸ j.isLt)

end IncomingForests

/-! ### Section 1.2: Linear Compartmental Models, Matrices, and Input-Output Coefficients -/

/-- Parameter index for a linear compartmental model on compartment vertex type `V`. -/
inductive RateParam (V : Type*) where
  /-- Transfer rate parameter $a_{\mathrm{tgt},\,\mathrm{src}}$ along directed edge
  `src → tgt`. -/
  | edge (src tgt : V) : RateParam V
  /-- Leak rate parameter $a_{0,\,\mathrm{src}}$ from compartment `src`. -/
  | leak (src : V) : RateParam V
  deriving DecidableEq

namespace RateParam

/-- Canonical equivalence between `RateParam V` and `(V × V) ⊕ V`. -/
def equivSum (V : Type*) : RateParam V ≃ (V × V) ⊕ V :=
  ⟨fun | .edge u v => .inl (u, v) | .leak j => .inr j,
   fun | .inl (u, v) => .edge u v | .inr j => .leak j,
   fun p ↦ by cases p <;> rfl, fun s ↦ by rcases s with ⟨u, v⟩ | j <;> rfl⟩

@[simp]
theorem equivSum_edge (V : Type*) (u v : V) :
    equivSum V (.edge u v) = .inl (u, v) := by unfold equivSum; rfl

@[simp]
theorem equivSum_leak (V : Type*) (j : V) :
    equivSum V (.leak j) = .inr j := by unfold equivSum; rfl

@[simp]
theorem equivSum_symm_inl (V : Type*) (e : V × V) :
    (equivSum V).symm (.inl e) = .edge e.1 e.2 := by unfold equivSum; rfl

@[simp]
theorem equivSum_symm_inr (V : Type*) (j : V) :
    (equivSum V).symm (.inr j) = .leak j := by unfold equivSum; rfl

/-- Finite compartment vertex sets induce finitely many potential rate parameters. -/
instance instFintype {V : Type*} [Fintype V] : Fintype (RateParam V) :=
  Fintype.ofEquiv ((V × V) ⊕ V) (equivSum V).symm

end RateParam

/-- A linear compartmental model $\mathcal{M} = (G, \mathrm{In}, \mathrm{Out}, \mathrm{Leak})$. -/
@[ext]
structure LinearCompartmentalModel (V : Type*) where
  /-- Directed graph of compartments and inter-compartmental transfers. -/
  graph : Digraph V
  /-- Input compartments receiving external inflow. -/
  inputs : Finset V
  /-- Output compartments observed externally. -/
  outputs : Finset V
  /-- Leak compartments losing mass to the environment. -/
  leaks : Finset V

namespace LinearCompartmentalModel

section ModelStructure

variable {V : Type*}

/-- Finite set $\mathcal{P}(\mathcal{M})$ of active rate parameters of `M`. -/
noncomputable def paramFinset [Fintype V] (M : LinearCompartmentalModel V) :
    Finset (RateParam V) :=
  @Finset.filter (RateParam V)
    (fun p ↦ match p with | .edge u v => M.graph.Adj u v | .leak j => j ∈ M.leaks)
    (Classical.decPred _) Finset.univ

lemma paramFinset_def [Fintype V] (M : LinearCompartmentalModel V) :
    M.paramFinset =
      @Finset.filter (RateParam V)
        (fun p ↦ match p with | .edge u v => M.graph.Adj u v | .leak j => j ∈ M.leaks)
        (Classical.decPred _) Finset.univ := by
  unfold paramFinset; rfl

@[simp, grind =]
theorem edge_mem_paramFinset [Fintype V] (M : LinearCompartmentalModel V) {u v : V} :
    RateParam.edge u v ∈ M.paramFinset ↔ M.graph.Adj u v := by
  simp [paramFinset_def]

@[simp, grind =]
theorem leak_mem_paramFinset [Fintype V] (M : LinearCompartmentalModel V) {j : V} :
    RateParam.leak j ∈ M.paramFinset ↔ j ∈ M.leaks := by
  simp [paramFinset_def]

/-- Active parameter subtype `{p : RateParam V // p ∈ M.paramFinset}` of `M`. -/
abbrev Param [Fintype V] (M : LinearCompartmentalModel V) : Type _ :=
  {p : RateParam V // p ∈ M.paramFinset}

/-- `M` is a skeletal path model if it has a single input `vIn`, single output `vOut`, and a
directed path from `vIn` to `vOut` in `M.graph.loopless`. -/
def IsSkeletalPathModel (M : LinearCompartmentalModel V) : Prop :=
  ∃ vIn vOut : V,
    M.inputs = {vIn} ∧ M.outputs = {vOut} ∧ Relation.ReflTransGen M.graph.loopless.Adj vIn vOut

lemma isSkeletalPathModel_def (M : LinearCompartmentalModel V) :
    M.IsSkeletalPathModel =
      ∃ vIn vOut : V,
        M.inputs = {vIn} ∧ M.outputs = {vOut} ∧
          Relation.ReflTransGen M.graph.loopless.Adj vIn vOut := by
  unfold IsSkeletalPathModel; rfl

@[grind =]
theorem isSkeletalPathModel_iff {M : LinearCompartmentalModel V} :
    M.IsSkeletalPathModel ↔
      ∃ vIn vOut : V,
        M.inputs = {vIn} ∧ M.outputs = {vOut} ∧
          Relation.ReflTransGen M.graph.loopless.Adj vIn vOut := by
  rw [isSkeletalPathModel_def]

/-- Canonical single-leak path model $\mathcal{M}_i = (P_n, \{1\}, \{n\}, \{i\})$ on `Fin n`. -/
def pathLeakModel (n : ℕ) (hn : 0 < n) (i : Fin n) : LinearCompartmentalModel (Fin n) :=
  ⟨Digraph.orientedPath n, {⟨0, hn⟩}, {⟨n - 1, Nat.sub_lt hn zero_lt_one⟩}, {i}⟩

lemma pathLeakModel_def (n : ℕ) (hn : 0 < n) (i : Fin n) :
    pathLeakModel n hn i =
      ⟨Digraph.orientedPath n, {⟨0, hn⟩}, {⟨n - 1, Nat.sub_lt hn zero_lt_one⟩}, {i}⟩ := by
  unfold pathLeakModel; rfl

@[simp]
theorem pathLeakModel_graph (n : ℕ) (hn : 0 < n) (i : Fin n) :
    (pathLeakModel n hn i).graph = Digraph.orientedPath n := by
  rw [pathLeakModel_def]

@[simp]
theorem pathLeakModel_inputs (n : ℕ) (hn : 0 < n) (i : Fin n) :
    (pathLeakModel n hn i).inputs = {⟨0, hn⟩} := by
  rw [pathLeakModel_def]

@[simp]
theorem pathLeakModel_outputs (n : ℕ) (hn : 0 < n) (i : Fin n) :
    (pathLeakModel n hn i).outputs = {⟨n - 1, Nat.sub_lt hn zero_lt_one⟩} := by
  rw [pathLeakModel_def]

@[simp]
theorem pathLeakModel_leaks (n : ℕ) (hn : 0 < n) (i : Fin n) :
    (pathLeakModel n hn i).leaks = {i} := by
  rw [pathLeakModel_def]

/-- Directed graph $H = P_n \cup \{n \to n - 1\}$ on `Fin n` (`2 ≤ n`). -/
def pathReturnGraph (n : ℕ) (hn : 2 ≤ n) : Digraph (Fin n) where
  Adj u v := (Digraph.orientedPath n).Adj u v ∨ (u = ⟨n - 1, by omega⟩ ∧ v = ⟨n - 2, by omega⟩)

lemma pathReturnGraph_def (n : ℕ) (hn : 2 ≤ n) :
    pathReturnGraph n hn =
      ⟨fun u v ↦
        (Digraph.orientedPath n).Adj u v ∨ (u = ⟨n - 1, by omega⟩ ∧ v = ⟨n - 2, by omega⟩)⟩ := by
  unfold pathReturnGraph; rfl

@[simp, grind =]
theorem pathReturnGraph_adj (n : ℕ) (hn : 2 ≤ n) (u v : Fin n) :
    (pathReturnGraph n hn).Adj u v ↔
      (Digraph.orientedPath n).Adj u v ∨ (u = ⟨n - 1, by omega⟩ ∧ v = ⟨n - 2, by omega⟩) := by
  rw [pathReturnGraph_def]

/-- Canonical leakless return-cycle path model $\mathcal{M}_n = (H, \{1\}, \{n\}, \emptyset)$. -/
def pathCycleModel (n : ℕ) (hn : 2 ≤ n) : LinearCompartmentalModel (Fin n) :=
  ⟨pathReturnGraph n hn, {⟨0, by omega⟩}, {⟨n - 1, by omega⟩}, ∅⟩

lemma pathCycleModel_def (n : ℕ) (hn : 2 ≤ n) :
    pathCycleModel n hn =
      ⟨pathReturnGraph n hn, {⟨0, by omega⟩}, {⟨n - 1, by omega⟩}, ∅⟩ := by
  unfold pathCycleModel; rfl

@[simp]
theorem pathCycleModel_graph (n : ℕ) (hn : 2 ≤ n) :
    (pathCycleModel n hn).graph = pathReturnGraph n hn := by
  rw [pathCycleModel_def]

@[simp]
theorem pathCycleModel_inputs (n : ℕ) (hn : 2 ≤ n) :
    (pathCycleModel n hn).inputs = {⟨0, by omega⟩} := by
  rw [pathCycleModel_def]

@[simp]
theorem pathCycleModel_outputs (n : ℕ) (hn : 2 ≤ n) :
    (pathCycleModel n hn).outputs = {⟨n - 1, by omega⟩} := by
  rw [pathCycleModel_def]

@[simp]
theorem pathCycleModel_leaks (n : ℕ) (hn : 2 ≤ n) :
    (pathCycleModel n hn).leaks = ∅ := by
  rw [pathCycleModel_def]

end ModelStructure

/-! ### Compartmental Matrix and Input-Output Coefficients -/

section CompartmentalMatrix

variable {V : Type*} [Fintype V] {R : Type*} [CommRing R]

/-- Compartmental matrix $A(a)$ of `M` for parameter assignment `a : M.Param → R`. -/
noncomputable def compartmentalMatrix (M : LinearCompartmentalModel V) (a : M.Param → R) :
    Matrix V V R :=
  Matrix.of fun i j ↦
    (@dite R (M.graph.Adj j i) (Classical.dec _)
      (fun hji ↦ a ⟨.edge j i, M.edge_mem_paramFinset.mpr hji⟩) (fun _ ↦ 0)) -
    @ite R (i = j) (Classical.dec _) ((@dite R (i ∈ M.leaks) (Classical.dec _)
        (fun hi ↦ a ⟨.leak i, M.leak_mem_paramFinset.mpr hi⟩) (fun _ ↦ 0)) +
      ∑ k : V, @dite R (M.graph.Adj i k) (Classical.dec _)
        (fun hik ↦ a ⟨.edge i k, M.edge_mem_paramFinset.mpr hik⟩) (fun _ ↦ 0)) 0

lemma compartmentalMatrix_def (M : LinearCompartmentalModel V) (a : M.Param → R) :
    M.compartmentalMatrix a = Matrix.of fun i j ↦
      (@dite R (M.graph.Adj j i) (Classical.dec _)
        (fun hji ↦ a ⟨.edge j i, M.edge_mem_paramFinset.mpr hji⟩) (fun _ ↦ 0)) -
      @ite R (i = j) (Classical.dec _) ((@dite R (i ∈ M.leaks) (Classical.dec _)
          (fun hi ↦ a ⟨.leak i, M.leak_mem_paramFinset.mpr hi⟩) (fun _ ↦ 0)) +
        ∑ k : V, @dite R (M.graph.Adj i k) (Classical.dec _)
          (fun hik ↦ a ⟨.edge i k, M.edge_mem_paramFinset.mpr hik⟩) (fun _ ↦ 0)) 0 := by
  unfold compartmentalMatrix; rfl

@[simp, grind =]
theorem compartmentalMatrix_apply (M : LinearCompartmentalModel V) (a : M.Param → R) (i j : V) :
    M.compartmentalMatrix a i j =
      (@dite R (M.graph.Adj j i) (Classical.dec _)
        (fun hji ↦ a ⟨.edge j i, M.edge_mem_paramFinset.mpr hji⟩) (fun _ ↦ 0)) -
      @ite R (i = j) (Classical.dec _) ((@dite R (i ∈ M.leaks) (Classical.dec _)
          (fun hi ↦ a ⟨.leak i, M.leak_mem_paramFinset.mpr hi⟩) (fun _ ↦ 0)) +
        ∑ k : V, @dite R (M.graph.Adj i k) (Classical.dec _)
          (fun hik ↦ a ⟨.edge i k, M.edge_mem_paramFinset.mpr hik⟩) (fun _ ↦ 0)) 0 := by
  rw [compartmentalMatrix_def]; rfl

end CompartmentalMatrix

section InputOutputCoeffs

variable {V : Type*} [Fintype V]

/-- State-input-output trajectory `(x, u, y)` of $\dot{x}(t) = A(a)x(t) + u(t)$ with $u_i = 0$
off `M.inputs` and $y_j = x_j$ on `M.outputs`. -/
def IsCompartmentalTrajectory (M : LinearCompartmentalModel V) (a : M.Param → ℝ)
    (x u y : ℝ → V → ℝ) : Prop :=
  (∀ i ∉ M.inputs, ∀ t, u t i = 0) ∧ (∀ j ∈ M.outputs, ∀ t, y t j = x t j) ∧
    ∀ (i : V) (t : ℝ),
      HasDerivAt (fun s ↦ x s i) (∑ j : V, M.compartmentalMatrix a i j * x t j + u t i) t

lemma isCompartmentalTrajectory_def (M : LinearCompartmentalModel V) (a : M.Param → ℝ)
    (x u y : ℝ → V → ℝ) :
    M.IsCompartmentalTrajectory a x u y =
      ((∀ i ∉ M.inputs, ∀ t, u t i = 0) ∧ (∀ j ∈ M.outputs, ∀ t, y t j = x t j) ∧
        ∀ (i : V) (t : ℝ),
          HasDerivAt (fun s ↦ x s i) (∑ j : V, M.compartmentalMatrix a i j * x t j + u t i) t) := by
  unfold IsCompartmentalTrajectory; rfl

@[grind =]
theorem isCompartmentalTrajectory_iff {M : LinearCompartmentalModel V} {a : M.Param → ℝ}
    {x u y : ℝ → V → ℝ} :
    M.IsCompartmentalTrajectory a x u y ↔
      (∀ i ∉ M.inputs, ∀ t, u t i = 0) ∧ (∀ j ∈ M.outputs, ∀ t, y t j = x t j) ∧
        ∀ (i : V) (t : ℝ),
          HasDerivAt (fun s ↦ x s i) (∑ j : V, M.compartmentalMatrix a i j * x t j + u t i) t := by
  rw [isCompartmentalTrajectory_def]

variable (M : LinearCompartmentalModel V) (R : Type*) [CommRing R]

/-- Universal compartmental matrix of `M` over `MvPolynomial M.Param R`. -/
noncomputable def universalMatrix : Matrix V V (MvPolynomial M.Param R) :=
  M.compartmentalMatrix MvPolynomial.X

lemma universalMatrix_def : M.universalMatrix R = M.compartmentalMatrix MvPolynomial.X := by
  unfold universalMatrix; rfl

/-- Left-hand input-output polynomial $c_k = [X^k] \det(X I - A_{\mathrm{univ}})$. -/
noncomputable def ioCoeffC (k : ℕ) : MvPolynomial M.Param R :=
  (@Matrix.charpoly _ _ V (Classical.decEq V) _ (M.universalMatrix R)).coeff k

lemma ioCoeffC_def (k : ℕ) :
    M.ioCoeffC R k =
      (@Matrix.charpoly _ _ V (Classical.decEq V) _ (M.universalMatrix R)).coeff k := by
  unfold ioCoeffC; rfl

/-- Right-hand input-output polynomial $d_k$ for input `vIn` and output `vOut`. -/
noncomputable def ioCoeffDAt (vIn vOut : V) (k : ℕ) : MvPolynomial M.Param R :=
  (@Matrix.adjugate V _ (Classical.decEq V) _ _
    (@Matrix.charmatrix _ _ V (Classical.decEq V) _ (M.universalMatrix R)) vOut vIn).coeff k

lemma ioCoeffDAt_def (vIn vOut : V) (k : ℕ) :
    M.ioCoeffDAt R vIn vOut k =
      (@Matrix.adjugate V _ (Classical.decEq V) _ _
        (@Matrix.charmatrix _ _ V (Classical.decEq V) _ (M.universalMatrix R)) vOut vIn).coeff
        k := by
  unfold ioCoeffDAt; rfl

/-- Coefficient map sending `a` to evaluated `(c_k)` and `(d_k)` for `vIn` and `vOut`. -/
noncomputable def coeffMapAt (vIn vOut : V) (a : M.Param → R) :
    (Fin (Fintype.card V) → R) × (Fin (Fintype.card V) → R) :=
  (fun k ↦ MvPolynomial.eval a (M.ioCoeffC R k.val),
   fun k ↦ MvPolynomial.eval a (M.ioCoeffDAt R vIn vOut k.val))

lemma coeffMapAt_def (vIn vOut : V) (a : M.Param → R) :
    M.coeffMapAt R vIn vOut a =
      (fun k ↦ MvPolynomial.eval a (M.ioCoeffC R k.val),
       fun k ↦ MvPolynomial.eval a (M.ioCoeffDAt R vIn vOut k.val)) := by
  unfold coeffMapAt; rfl

@[simp, grind =]
theorem coeffMapAt_fst (vIn vOut : V) (a : M.Param → R) (k : Fin (Fintype.card V)) :
    (M.coeffMapAt R vIn vOut a).1 k = MvPolynomial.eval a (M.ioCoeffC R k.val) := by
  rw [coeffMapAt_def]

@[simp, grind =]
theorem coeffMapAt_snd (vIn vOut : V) (a : M.Param → R) (k : Fin (Fintype.card V)) :
    (M.coeffMapAt R vIn vOut a).2 k = MvPolynomial.eval a (M.ioCoeffDAt R vIn vOut k.val) := by
  rw [coeffMapAt_def]

end InputOutputCoeffs

end LinearCompartmentalModel

/-- Scalar input-output linear ODE $y_{\mathrm{out}}^{(n)} + \sum_{k<n} c_k y_{\mathrm{out}}^{(k)} =
\sum_{k<n} d_k u_{\mathrm{in}}^{(k)}$. -/
def SatisfiesInputOutputODE (n : ℕ) (c d : ℕ → ℝ) (uIn yOut : ℝ → ℝ) : Prop :=
  ∀ t : ℝ,
    iteratedDeriv n yOut t + ∑ k ∈ Finset.range n, c k * iteratedDeriv k yOut t =
      ∑ k ∈ Finset.range n, d k * iteratedDeriv k uIn t

lemma satisfiesInputOutputODE_def (n : ℕ) (c d : ℕ → ℝ) (uIn yOut : ℝ → ℝ) :
    SatisfiesInputOutputODE n c d uIn yOut =
      ∀ t : ℝ,
        iteratedDeriv n yOut t + ∑ k ∈ Finset.range n, c k * iteratedDeriv k yOut t =
          ∑ k ∈ Finset.range n, d k * iteratedDeriv k uIn t := by
  unfold SatisfiesInputOutputODE; rfl

@[grind =]
theorem satisfiesInputOutputODE_iff {n : ℕ} {c d : ℕ → ℝ} {uIn yOut : ℝ → ℝ} :
    SatisfiesInputOutputODE n c d uIn yOut ↔
      ∀ t : ℝ,
        iteratedDeriv n yOut t + ∑ k ∈ Finset.range n, c k * iteratedDeriv k yOut t =
          ∑ k ∈ Finset.range n, d k * iteratedDeriv k uIn t := by
  rw [satisfiesInputOutputODE_def]

/-! ### Section 1.3: Permutation Indistinguishability -/

namespace LinearCompartmentalModel

section PermIndistinguishability

variable {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]

/-- `M₁` and `M₂` are permutation indistinguishable via `Φ` if input/output bijections align all
integral input-output polynomials under `MvPolynomial.rename Φ`. -/
def IsPermIndistinguishableVia (M₁ : LinearCompartmentalModel V₁)
    (M₂ : LinearCompartmentalModel V₂) (Φ : M₁.Param ≃ M₂.Param) : Prop :=
  ∃ (eIn : M₁.inputs ≃ M₂.inputs) (eOut : M₁.outputs ≃ M₂.outputs),
    (∀ k : ℕ, MvPolynomial.rename Φ (M₁.ioCoeffC ℤ k) = M₂.ioCoeffC ℤ k) ∧
      ∀ (i : M₁.inputs) (o : M₁.outputs) (k : ℕ),
        MvPolynomial.rename Φ (M₁.ioCoeffDAt ℤ i.1 o.1 k) =
          M₂.ioCoeffDAt ℤ (eIn i).1 (eOut o).1 k

lemma isPermIndistinguishableVia_def (M₁ : LinearCompartmentalModel V₁)
    (M₂ : LinearCompartmentalModel V₂) (Φ : M₁.Param ≃ M₂.Param) :
    M₁.IsPermIndistinguishableVia M₂ Φ =
      ∃ (eIn : M₁.inputs ≃ M₂.inputs) (eOut : M₁.outputs ≃ M₂.outputs),
        (∀ k : ℕ, MvPolynomial.rename Φ (M₁.ioCoeffC ℤ k) = M₂.ioCoeffC ℤ k) ∧
          ∀ (i : M₁.inputs) (o : M₁.outputs) (k : ℕ),
            MvPolynomial.rename Φ (M₁.ioCoeffDAt ℤ i.1 o.1 k) =
              M₂.ioCoeffDAt ℤ (eIn i).1 (eOut o).1 k := by
  unfold IsPermIndistinguishableVia; rfl

@[grind =]
theorem isPermIndistinguishableVia_iff {M₁ : LinearCompartmentalModel V₁}
    {M₂ : LinearCompartmentalModel V₂} {Φ : M₁.Param ≃ M₂.Param} :
    M₁.IsPermIndistinguishableVia M₂ Φ ↔
      ∃ (eIn : M₁.inputs ≃ M₂.inputs) (eOut : M₁.outputs ≃ M₂.outputs),
        (∀ k : ℕ, MvPolynomial.rename Φ (M₁.ioCoeffC ℤ k) = M₂.ioCoeffC ℤ k) ∧
          ∀ (i : M₁.inputs) (o : M₁.outputs) (k : ℕ),
            MvPolynomial.rename Φ (M₁.ioCoeffDAt ℤ i.1 o.1 k) =
              M₂.ioCoeffDAt ℤ (eIn i).1 (eOut o).1 k := by
  rw [isPermIndistinguishableVia_def]

/-- `M₁` and `M₂` are permutation indistinguishable if there exists a parameter bijection
`Φ : M₁.Param ≃ M₂.Param` certifying `M₁.IsPermIndistinguishableVia M₂ Φ`. -/
def IsPermIndistinguishable (M₁ : LinearCompartmentalModel V₁)
    (M₂ : LinearCompartmentalModel V₂) : Prop :=
  ∃ Φ : M₁.Param ≃ M₂.Param, M₁.IsPermIndistinguishableVia M₂ Φ

lemma isPermIndistinguishable_def (M₁ : LinearCompartmentalModel V₁)
    (M₂ : LinearCompartmentalModel V₂) :
    M₁.IsPermIndistinguishable M₂ =
      ∃ Φ : M₁.Param ≃ M₂.Param, M₁.IsPermIndistinguishableVia M₂ Φ := by
  unfold IsPermIndistinguishable; rfl

@[grind =]
theorem isPermIndistinguishable_iff {M₁ : LinearCompartmentalModel V₁}
    {M₂ : LinearCompartmentalModel V₂} :
    M₁.IsPermIndistinguishable M₂ ↔
      ∃ Φ : M₁.Param ≃ M₂.Param, M₁.IsPermIndistinguishableVia M₂ Φ := by
  rw [isPermIndistinguishable_def]

end PermIndistinguishability

end LinearCompartmentalModel

/-! ### Section 1.4: Elementary Symmetric Polynomials on Parameter Subsets -/

section ElemSymmOn

variable {σ : Type*} (R : Type*) [CommSemiring R]

/-- Integer-indexed elementary symmetric polynomial $\sigma_k(S)$ in variable subset `S`. -/
noncomputable def elemSymmOn (k : ℤ) (S : Finset σ) : MvPolynomial σ R :=
  MvPolynomial.rename (Subtype.val : S → σ) (TauCeti.esymmInt S R k)

lemma elemSymmOn_def (k : ℤ) (S : Finset σ) :
    elemSymmOn R k S = MvPolynomial.rename (Subtype.val : S → σ) (TauCeti.esymmInt S R k) := by
  unfold elemSymmOn; rfl

@[simp]
theorem elemSymmOn_zero (S : Finset σ) : elemSymmOn R 0 S = 1 := by
  rw [elemSymmOn_def, TauCeti.esymmInt_zero, map_one]

/-- For negative degree `k < 0`, `elemSymmOn R k S` vanishes. -/
theorem elemSymmOn_of_neg {k : ℤ} (hk : k < 0) (S : Finset σ) : elemSymmOn R k S = 0 := by
  rw [elemSymmOn_def, TauCeti.esymmInt_of_neg hk, map_zero]

end ElemSymmOn

/-! ### Section 2.1: Associated Leak-Augmented and Output-Truncated Graphs -/

namespace LinearCompartmentalModel

section AssociatedGraphs

variable {V : Type*}

/-- Associated leak-augmented digraph $\widetilde{G}$ on `Option V` (`none` represents `"0"`). -/
def associatedGraph (M : LinearCompartmentalModel V) : Digraph (Option V) where
  Adj | some u, some v => M.graph.Adj u v | some j, none => j ∈ M.leaks | none, _ => False

lemma associatedGraph_def (M : LinearCompartmentalModel V) :
    M.associatedGraph = ⟨fun x y ↦ match x, y with
      | some u, some v => M.graph.Adj u v
      | some j, none => j ∈ M.leaks
      | none, _ => False⟩ := by
  unfold associatedGraph; rfl

@[simp, grind =]
theorem associatedGraph_adj_some_some (M : LinearCompartmentalModel V) (u v : V) :
    M.associatedGraph.Adj (some u) (some v) ↔ M.graph.Adj u v := by
  rw [associatedGraph_def]

@[simp, grind =]
theorem associatedGraph_adj_some_none (M : LinearCompartmentalModel V) (j : V) :
    M.associatedGraph.Adj (some j) none ↔ j ∈ M.leaks := by
  rw [associatedGraph_def]

@[simp, grind =]
theorem associatedGraph_adj_none (M : LinearCompartmentalModel V) (y : Option V) :
    M.associatedGraph.Adj none y ↔ False := by
  rw [associatedGraph_def]

/-- Associated output-truncated digraph $\widetilde{G}^\ast$ on `Option V`. -/
def associatedGraphStar (M : LinearCompartmentalModel V) : Digraph (Option V) where
  Adj x y := M.associatedGraph.Adj x y ∧ ∀ v ∈ M.outputs, x ≠ some v

lemma associatedGraphStar_def (M : LinearCompartmentalModel V) :
    M.associatedGraphStar =
      ⟨fun x y ↦ M.associatedGraph.Adj x y ∧ ∀ v ∈ M.outputs, x ≠ some v⟩ := by
  unfold associatedGraphStar; rfl

@[simp, grind =]
theorem associatedGraphStar_adj (M : LinearCompartmentalModel V) (x y : Option V) :
    M.associatedGraphStar.Adj x y ↔ M.associatedGraph.Adj x y ∧ ∀ v ∈ M.outputs, x ≠ some v := by
  rw [associatedGraphStar_def]

/-- Canonical indeterminate edge-weight function on `Option V × Option V`. -/
noncomputable def associatedEdgeWeight [Fintype V] (M : LinearCompartmentalModel V)
    (R : Type*) [CommRing R] : Option V × Option V → MvPolynomial M.Param R
  | (some u, some v) => @dite _ (M.graph.Adj u v) (Classical.dec _)
      (fun huv ↦ MvPolynomial.X ⟨.edge u v, M.edge_mem_paramFinset.mpr huv⟩) (fun _ ↦ 0)
  | (some j, none) => @dite _ (j ∈ M.leaks) (Classical.dec _)
      (fun hj ↦ MvPolynomial.X ⟨.leak j, M.leak_mem_paramFinset.mpr hj⟩) (fun _ ↦ 0)
  | (none, _) => 0

lemma associatedEdgeWeight_def [Fintype V] (M : LinearCompartmentalModel V) (R : Type*)
    [CommRing R] (e : Option V × Option V) :
    M.associatedEdgeWeight R e = match e with
      | (some u, some v) => @dite _ (M.graph.Adj u v) (Classical.dec _)
          (fun huv ↦ MvPolynomial.X ⟨.edge u v, M.edge_mem_paramFinset.mpr huv⟩) (fun _ ↦ 0)
      | (some j, none) => @dite _ (j ∈ M.leaks) (Classical.dec _)
          (fun hj ↦ MvPolynomial.X ⟨.leak j, M.leak_mem_paramFinset.mpr hj⟩) (fun _ ↦ 0)
      | (none, _) => 0 := by
  unfold associatedEdgeWeight; rfl

@[simp]
theorem associatedEdgeWeight_some_some_of_adj [Fintype V] (M : LinearCompartmentalModel V)
    (R : Type*) [CommRing R] {u v : V} (huv : M.graph.Adj u v) :
    M.associatedEdgeWeight R (some u, some v) =
      MvPolynomial.X ⟨.edge u v, M.edge_mem_paramFinset.mpr huv⟩ := by
  simp [associatedEdgeWeight_def, huv]

@[simp]
theorem associatedEdgeWeight_some_some_of_not_adj [Fintype V] (M : LinearCompartmentalModel V)
    (R : Type*) [CommRing R] {u v : V} (huv : ¬ M.graph.Adj u v) :
    M.associatedEdgeWeight R (some u, some v) = 0 := by
  simp [associatedEdgeWeight_def, huv]

@[simp]
theorem associatedEdgeWeight_some_none_of_mem [Fintype V] (M : LinearCompartmentalModel V)
    (R : Type*) [CommRing R] {j : V} (hj : j ∈ M.leaks) :
    M.associatedEdgeWeight R (some j, none) =
      MvPolynomial.X ⟨.leak j, M.leak_mem_paramFinset.mpr hj⟩ := by
  simp [associatedEdgeWeight_def, hj]

@[simp]
theorem associatedEdgeWeight_some_none_of_notMem [Fintype V] (M : LinearCompartmentalModel V)
    (R : Type*) [CommRing R] {j : V} (hj : j ∉ M.leaks) :
    M.associatedEdgeWeight R (some j, none) = 0 := by
  simp [associatedEdgeWeight_def, hj]

@[simp]
theorem associatedEdgeWeight_none [Fintype V] (M : LinearCompartmentalModel V)
    (R : Type*) [CommRing R] (y : Option V) :
    M.associatedEdgeWeight R (none, y) = 0 := by
  rw [associatedEdgeWeight_def]

end AssociatedGraphs

end LinearCompartmentalModel

end Papers.arxiv_2412_01135
