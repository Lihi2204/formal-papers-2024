module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ted Dobson, Gregory Robson, "On the BCI
   Problem", arXiv:2411.07652, https://arxiv.org/abs/2411.07652. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_07652.NormalizerStructure

/-!
# Cayley Objects, Haar Objects, CI, ABCI, and Solving Sets

This module formalizes Section 2 (`def:CI` through Lemma 2.8) and the Cayley solving set /
CI-extension equivalence (`Dobson2014, Lemma 20`) of Dobson and Robson ("On the BCI Problem",
arXiv:2411.07652v1) under standard Lean axioms:

1. **Cayley objects, CI-objects, and Babai's criterion**:
   `objAutSubgroup`, `ArePermIso`, `IsCayleyObject`, `IsCIObjectIn`, `IsCIGroupFor`,
   `IsCIDigraph`, `IsCIGraph`, and Babai's conjugacy criterion `isCIObjectIn_iff_conj_in_aut`.
2. **Haar objects, `haarIsoSet`, and the alternative BCI (ABCI) problem**:
   `IsHaarObject`, `eq_haarGraph_of_isHaarObject`, `haarIsoSet`, the nonabelian absorption
   identity `haarRightLower_mul_upper_mul_leftTrans`, normalizer-isomorphism equivalence
   `exists_normalizer_smul_eq_iff_haarIsoSet` and `abelian_haarGraph_normalizer_iso_iff`, and
   `IsABCIObjectIn`, `IsABCIGroupFor`, `IsABCIGraph`.
3. **Cayley solving sets and CI-extensions**:
   `IsCayleySolvingSetObj`, `IsCIExtensionObj`, `IsCayleySolvingSetClass`, `IsCIExtensionClass`,
   and their exact equivalences `isCayleySolvingSetObj_mulAut_mul_iff_isCIExtensionObj` and
   `isCayleySolvingSetClass_mulAut_mul_iff_isCIExtensionClass`.
-/

@[expose] public section

namespace Papers.arxiv_2411_07652

open scoped Pointwise Papers.arxiv_2411_07652

section CombinatorialCIAndABCI

/-- Automorphism subgroup `\mathrm{Aut}(X) ≤ Equiv.Perm V` of a combinatorial object `X : Obj`
acted upon by `Equiv.Perm V`. -/
def objAutSubgroup {V Obj : Type*} [MulAction (Equiv.Perm V) Obj] (X : Obj) :
    Subgroup (Equiv.Perm V) :=
  MulAction.stabilizer (Equiv.Perm V) X

/-- Definitional unfolding of `objAutSubgroup`. -/
lemma objAutSubgroup_def {V Obj : Type*} [MulAction (Equiv.Perm V) Obj] (X : Obj) :
    objAutSubgroup X = MulAction.stabilizer (Equiv.Perm V) X := rfl

/-- Membership in `objAutSubgroup X`. -/
@[simp, grind =]
theorem mem_objAutSubgroup_iff {V Obj : Type*} [MulAction (Equiv.Perm V) Obj]
    {X : Obj} {φ : Equiv.Perm V} :
    φ ∈ (objAutSubgroup (V := V) X) ↔ φ • X = X := Iff.rfl

/-- Conjugation formula `\mathrm{Aut}(\varphi \cdot X) = \varphi \mathrm{Aut}(X) \varphi⁻¹`. -/
theorem objAutSubgroup_smul {V Obj : Type*} [MulAction (Equiv.Perm V) Obj]
    (φ : Equiv.Perm V) (X : Obj) :
    objAutSubgroup (V := V) (φ • X) =
      (objAutSubgroup (V := V) X).map (MulAut.conj φ).toMonoidHom := by
  ext ψ
  simp only [mem_objAutSubgroup_iff, Subgroup.mem_map, MulEquiv.coe_toMonoidHom,
    MulAut.conj_apply]
  constructor
  · intro h
    refine ⟨φ⁻¹ * ψ * φ, ?_, by group⟩
    rw [mul_smul, mul_smul, h, inv_smul_smul]
  · rintro ⟨v, hv, rfl⟩
    rw [mul_smul, mul_smul, inv_smul_smul, hv]

/-- For a simple graph `Γ : SimpleGraph V`, `φ ∈ objAutSubgroup Γ` iff `φ` underlies an
automorphism `Γ ≃g Γ`. -/
theorem mem_objAutSubgroup_simpleGraph_iff {V : Type*} (Γ : SimpleGraph V) (φ : Equiv.Perm V) :
    φ ∈ objAutSubgroup Γ ↔ ∃ e : Γ ≃g Γ, e.toEquiv = φ :=
  permMapGraph_eq_self_iff φ Γ

/-- For a digraph `D : Digraph V`, `φ ∈ objAutSubgroup D` iff `φ` underlies an automorphism
`D.Iso D`. -/
theorem mem_objAutSubgroup_digraph_iff {V : Type*} (D : Digraph V) (φ : Equiv.Perm V) :
    φ ∈ objAutSubgroup D ↔ ∃ e : D.Iso D, e.toEquiv = φ :=
  permMapDigraph_eq_self_iff φ D

/-- Permutation isomorphism between two combinatorial objects `X, Y : Obj` on `V`. -/
def ArePermIso (V : Type*) {Obj : Type*} [MulAction (Equiv.Perm V) Obj] (X Y : Obj) : Prop :=
  ∃ φ : Equiv.Perm V, φ • X = Y

/-- Definitional unfolding of `ArePermIso`. -/
lemma arePermIso_def (V : Type*) {Obj : Type*} [MulAction (Equiv.Perm V) Obj] (X Y : Obj) :
    ArePermIso V X Y = ∃ φ : Equiv.Perm V, φ • X = Y := rfl

/-- Equivalence between `ArePermIso V Γ₁ Γ₂` and `Nonempty (Γ₁ ≃g Γ₂)` for simple graphs on `V`.
-/
theorem arePermIso_simpleGraph_iff {V : Type*} (Γ₁ Γ₂ : SimpleGraph V) :
    ArePermIso V Γ₁ Γ₂ ↔ Nonempty (Γ₁ ≃g Γ₂) := by
  constructor
  · rintro ⟨φ, rfl⟩
    exact ⟨isoPermMapGraph φ Γ₁⟩
  · rintro ⟨e⟩
    refine ⟨e.toEquiv, ?_⟩
    ext u v
    exact e.symm.map_rel_iff

/-- Equivalence between `ArePermIso V D₁ D₂` and `Nonempty (D₁.Iso D₂)` for digraphs on `V`. -/
theorem arePermIso_digraph_iff {V : Type*} (D₁ D₂ : Digraph V) :
    ArePermIso V D₁ D₂ ↔ Nonempty (D₁.Iso D₂) := by
  constructor
  · rintro ⟨φ, rfl⟩
    exact ⟨isoPermMapDigraph φ D₁⟩
  · rintro ⟨e⟩
    refine ⟨e.toEquiv, ?_⟩
    ext u v
    exact e.symm.map_rel_iff

/-- A combinatorial object `X : Obj` on `G` is a Cayley object of `G` if its automorphism group
contains `leftRegSubgroup G`. -/
def IsCayleyObject (G : Type*) [Group G] {Obj : Type*} [MulAction (Equiv.Perm G) Obj]
    (X : Obj) : Prop :=
  leftRegSubgroup G ≤ objAutSubgroup X

/-- Definitional unfolding of `IsCayleyObject`. -/
lemma isCayleyObject_def (G : Type*) [Group G] {Obj : Type*} [MulAction (Equiv.Perm G) Obj]
    (X : Obj) :
    IsCayleyObject G X = (leftRegSubgroup G ≤ objAutSubgroup X) := rfl

/-- Every Cayley digraph `Digraph.cayley G S` is a Cayley object of `G`. -/
theorem isCayleyObject_cayleyDigraph (G : Type*) [Group G] (S : Set G) :
    IsCayleyObject G (Digraph.cayley G S) := by
  rintro _ ⟨g, rfl⟩
  rw [mem_objAutSubgroup_digraph_iff]
  exact ⟨Digraph.cayleyLeftMulIso G S g, rfl⟩

/-- Conversely, every `D : Digraph G` that is a Cayley object of `G` equals `Digraph.cayley G S`
for `S = {g : G | D.Adj 1 g}`. -/
theorem eq_cayleyDigraph_of_isCayleyObject {G : Type*} [Group G] {D : Digraph G}
    (hD : IsCayleyObject G D) :
    D = Digraph.cayley G {g : G | D.Adj 1 g} := by
  ext x y
  have hmem : leftTrans x⁻¹ ∈ objAutSubgroup D := hD ⟨x⁻¹, rfl⟩
  rw [mem_objAutSubgroup_digraph_iff] at hmem
  rcases hmem with ⟨e, he⟩
  have hadj := e.map_rel_iff (a := x) (b := y)
  have hex : e x = 1 := by
    change e.toEquiv x = 1
    rw [he, leftTrans_apply, inv_mul_cancel]
  have hey : e y = x⁻¹ * y := by
    change e.toEquiv y = x⁻¹ * y
    rw [he, leftTrans_apply]
  rw [hex, hey] at hadj
  exact hadj.symm

/-- Every undirected Cayley graph `SimpleGraph.mulCayley S` is a Cayley object of `G`. -/
theorem isCayleyObject_mulCayley (G : Type*) [Group G] (S : Set G) :
    IsCayleyObject G (SimpleGraph.mulCayley S) := by
  rintro _ ⟨g, rfl⟩
  rw [mem_objAutSubgroup_simpleGraph_iff]
  refine ⟨⟨leftTrans g, ?_⟩, rfl⟩
  intro u v
  exact SimpleGraph.mulCayley_adj_mul_iff_right

/-- Group automorphisms `α : MulAut G` preserve Cayley objects of `G`. -/
theorem IsCayleyObject.mulAut_smul {G : Type*} [Group G] {Obj : Type*}
    [MulAction (Equiv.Perm G) Obj] {X : Obj} (hX : IsCayleyObject G X) (α : MulAut G) :
    IsCayleyObject G (MulAut.toPerm G α • X) := by
  rw [IsCayleyObject, objAutSubgroup_smul]
  rintro _ ⟨g, rfl⟩
  refine ⟨leftTrans (α⁻¹ g), hX ⟨α⁻¹ g, rfl⟩, ?_⟩
  ext x
  change α (α⁻¹ g * α⁻¹ x) = g * x
  rw [map_mul, MulAut.apply_inv_self, MulAut.apply_inv_self]

/-- A Cayley object `X` of `G` in a class `K : Set Obj` is a CI-object of `G` in `K` if for every
Cayley object `X' ∈ K`, `X` and `X'` are isomorphic iff they are mapped to each other by an element
of `MulAut G`. -/
def IsCIObjectIn (G : Type*) [Group G] {Obj : Type*} [MulAction (Equiv.Perm G) Obj]
    (K : Set Obj) (X : Obj) : Prop :=
  X ∈ K ∧ IsCayleyObject G X ∧
    ∀ X' ∈ K, IsCayleyObject G X' →
      (ArePermIso G X X' ↔ ∃ α : MulAut G, MulAut.toPerm G α • X = X')

/-- Definitional unfolding of `IsCIObjectIn`. -/
lemma isCIObjectIn_def (G : Type*) [Group G] {Obj : Type*} [MulAction (Equiv.Perm G) Obj]
    (K : Set Obj) (X : Obj) :
    IsCIObjectIn G K X =
      (X ∈ K ∧ IsCayleyObject G X ∧
        ∀ X' ∈ K, IsCayleyObject G X' →
          (ArePermIso G X X' ↔ ∃ α : MulAut G, MulAut.toPerm G α • X = X')) := rfl

/-- A group `G` is a CI-group with respect to `K : Set Obj` if every Cayley object of `G` in `K` is
a CI-object of `G` in `K`. -/
def IsCIGroupFor (G : Type*) [Group G] {Obj : Type*} [MulAction (Equiv.Perm G) Obj]
    (K : Set Obj) : Prop :=
  ∀ X ∈ K, IsCayleyObject G X → IsCIObjectIn G K X

/-- Definitional unfolding of `IsCIGroupFor`. -/
lemma isCIGroupFor_def (G : Type*) [Group G] {Obj : Type*} [MulAction (Equiv.Perm G) Obj]
    (K : Set Obj) :
    IsCIGroupFor G K = ∀ X ∈ K, IsCayleyObject G X → IsCIObjectIn G K X := rfl

/-- `Digraph.cayley G S` is a CI-digraph of `G` if every isomorphic Cayley digraph of `G` is an
automorphic image `Digraph.cayley G (α '' S)`. -/
def IsCIDigraph (G : Type*) [Group G] (S : Set G) : Prop :=
  ∀ T : Set G,
    Nonempty ((Digraph.cayley G S).Iso (Digraph.cayley G T)) ↔
      ∃ α : MulAut G, Digraph.cayley G (α '' S) = Digraph.cayley G T

/-- Definitional unfolding of `IsCIDigraph`. -/
lemma isCIDigraph_def (G : Type*) [Group G] (S : Set G) :
    IsCIDigraph G S =
      ∀ T : Set G,
        Nonempty ((Digraph.cayley G S).Iso (Digraph.cayley G T)) ↔
          ∃ α : MulAut G, Digraph.cayley G (α '' S) = Digraph.cayley G T := rfl

/-- Equivalence between `IsCIDigraph G S` and `IsCIObjectIn G Set.univ (Digraph.cayley G S)`. -/
theorem isCIDigraph_iff_isCIObjectIn (G : Type*) [Group G] (S : Set G) :
    IsCIDigraph G S ↔ IsCIObjectIn G (Set.univ : Set (Digraph G)) (Digraph.cayley G S) := by
  constructor
  · intro hCI
    refine ⟨Set.mem_univ _, isCayleyObject_cayleyDigraph G S, fun D _ hD ↦ ?_⟩
    rw [eq_cayleyDigraph_of_isCayleyObject hD, arePermIso_digraph_iff, hCI]
    simp_rw [perm_smul_digraph, permMapDigraph_mulAut_cayley]
  · intro ⟨_, _, hCI⟩ T
    have hT := hCI (Digraph.cayley G T) (Set.mem_univ _) (isCayleyObject_cayleyDigraph G T)
    rw [← arePermIso_digraph_iff, hT]
    simp_rw [perm_smul_digraph, permMapDigraph_mulAut_cayley]

/-- `SimpleGraph.mulCayley S` is a CI-graph of `G` if every isomorphic Cayley graph of `G` is an
automorphic image under `MulAut G`. -/
def IsCIGraph (G : Type*) [Group G] (S : Set G) : Prop :=
  ∀ T : Set G,
    Nonempty (SimpleGraph.mulCayley S ≃g SimpleGraph.mulCayley T) ↔
      ∃ α : MulAut G,
        permMapGraph (MulAut.toPerm G α) (SimpleGraph.mulCayley S) = SimpleGraph.mulCayley T

/-- Definitional unfolding of `IsCIGraph`. -/
lemma isCIGraph_def (G : Type*) [Group G] (S : Set G) :
    IsCIGraph G S =
      ∀ T : Set G,
        Nonempty (SimpleGraph.mulCayley S ≃g SimpleGraph.mulCayley T) ↔
          ∃ α : MulAut G,
            permMapGraph (MulAut.toPerm G α) (SimpleGraph.mulCayley S) =
              SimpleGraph.mulCayley T := rfl

/-- Normalizer factorization in `Equiv.Perm G`: every permutation normalizing `leftRegSubgroup G`
is of the form `leftTrans g * MulAut.toPerm G α` (`Holomorph.range_toPerm_eq_normalizer`). -/
theorem mem_normalizer_leftRegSubgroup_iff {G : Type*} [Group G] (π : Equiv.Perm G) :
    π ∈ Subgroup.normalizer (leftRegSubgroup G : Set (Equiv.Perm G)) ↔
      ∃ (g : G) (α : MulAut G), π = leftTrans g * MulAut.toPerm G α := by
  rw [leftRegSubgroup_eq_holomorph, ← Holomorph.range_toPerm_eq_normalizer, MonoidHom.mem_range]
  constructor
  · rintro ⟨z, rfl⟩
    refine ⟨z.left, z.right, ?_⟩
    ext x
    rw [Holomorph.toPerm_apply]
    rfl
  · rintro ⟨g, α, rfl⟩
    refine ⟨⟨g, α⟩, ?_⟩
    ext x
    rw [Holomorph.toPerm_apply]
    rfl

/-- Babai's criterion characterizing CI-objects `X` of `G` inside any permutation-invariant class
`K` by conjugacy of `φ⁻¹ G_L φ` and `G_L` inside `objAutSubgroup X`. -/
theorem isCIObjectIn_iff_conj_in_aut {G : Type*} [Group G] {Obj : Type*}
    [MulAction (Equiv.Perm G) Obj] {K : Set Obj}
    (hK : ∀ (φ : Equiv.Perm G) {Y : Obj}, Y ∈ K → φ • Y ∈ K)
    {X : Obj} (hXK : X ∈ K) (hXCay : IsCayleyObject G X) :
    IsCIObjectIn G K X ↔
      ∀ φ : Equiv.Perm G,
        (leftRegSubgroup G).map (MulAut.conj φ⁻¹).toMonoidHom ≤ objAutSubgroup X →
          ∃ v ∈ objAutSubgroup X,
            (leftRegSubgroup G).map (MulAut.conj (φ * v)⁻¹).toMonoidHom = leftRegSubgroup G := by
  constructor
  · intro ⟨_, _, hCI⟩ φ hsub
    have hφK : φ • X ∈ K := hK φ hXK
    have hφCay : IsCayleyObject G (φ • X) := by
      rw [IsCayleyObject, objAutSubgroup_smul]
      rintro σ ⟨g, rfl⟩
      have hmem : φ⁻¹ * leftRegHom G g * φ ∈ objAutSubgroup X :=
        hsub ⟨leftRegHom G g, ⟨g, rfl⟩, rfl⟩
      exact ⟨φ⁻¹ * leftRegHom G g * φ, hmem, by simp [MulAut.conj_apply, mul_assoc]⟩
    have hiso : ArePermIso G X (φ • X) := ⟨φ, rfl⟩
    obtain ⟨α, hα⟩ := (hCI (φ • X) hφK hφCay).mp hiso
    let v : Equiv.Perm G := φ⁻¹ * MulAut.toPerm G α
    have hv : v ∈ objAutSubgroup X := by
      rw [mem_objAutSubgroup_iff]
      dsimp [v]
      rw [mul_smul, hα, inv_smul_smul]
    refine ⟨v, hv, ?_⟩
    have hφv : φ * v = MulAut.toPerm G α := by simp [v]
    rw [hφv]
    ext τ
    simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
      mem_leftRegSubgroup_iff]
    constructor
    · rintro ⟨_, ⟨g, rfl⟩, rfl⟩
      refine ⟨α⁻¹ g, ?_⟩
      ext x
      change α⁻¹ g * x = α⁻¹ (g * α x)
      rw [map_mul, MulAut.inv_apply_self]
    · rintro ⟨g, rfl⟩
      refine ⟨leftTrans (α g), ⟨α g, rfl⟩, ?_⟩
      ext x
      change α⁻¹ (α g * α x) = g * x
      rw [map_mul, MulAut.inv_apply_self, MulAut.inv_apply_self]
  · intro hconj
    refine ⟨hXK, hXCay, fun X' hX'K hX'Cay ↦ ?_⟩
    constructor
    · rintro ⟨φ, rfl⟩
      have hsub : (leftRegSubgroup G).map (MulAut.conj φ⁻¹).toMonoidHom ≤ objAutSubgroup X := by
        rintro _ ⟨σ, hσ, rfl⟩
        rw [mem_objAutSubgroup_iff]
        have hσ' : σ • (φ • X) = φ • X := hX'Cay hσ
        simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, mul_smul, inv_inv]
        rw [hσ', inv_smul_smul]
      obtain ⟨v, hv, heq⟩ := hconj φ hsub
      have hnorm : φ * v ∈ Subgroup.normalizer (leftRegSubgroup G : Set (Equiv.Perm G)) := by
        rw [Subgroup.mem_normalizer_iff]
        intro σ
        constructor
        · intro hσ
          have hinv_eq : (leftRegSubgroup G).map (MulAut.conj (φ * v)).toMonoidHom =
              leftRegSubgroup G := by
            ext τ
            rw [Subgroup.mem_map]
            constructor
            · rintro ⟨ρ, hρ, rfl⟩
              have hρ' := heq ▸ hρ
              rcases hρ' with ⟨μ, hμ, hμ_eq⟩
              change (φ * v) * ρ * (φ * v)⁻¹ ∈ leftRegSubgroup G
              change (φ * v)⁻¹ * μ * (φ * v) = ρ at hμ_eq
              rw [← hμ_eq]
              simpa [mul_assoc] using hμ
            · intro hτ
              refine ⟨(φ * v)⁻¹ * τ * (φ * v), ?_, ?_⟩
              · rw [← heq]
                exact ⟨τ, hτ, rfl⟩
              · change (φ * v) * ((φ * v)⁻¹ * τ * (φ * v)) * (φ * v)⁻¹ = τ
                group
          rw [← hinv_eq]
          exact ⟨σ, hσ, rfl⟩
        · intro hσ
          rw [← heq]
          exact ⟨(φ * v) * σ * (φ * v)⁻¹, hσ, by simp [mul_assoc]⟩
      obtain ⟨g, α, hgα⟩ := (mem_normalizer_leftRegSubgroup_iff (φ * v)).mp hnorm
      have hg_inv : leftTrans g⁻¹ ∈ objAutSubgroup (φ • X) := hX'Cay ⟨g⁻¹, rfl⟩
      refine ⟨α, ?_⟩
      have hφvX : (φ * v) • X = φ • X := by
        rw [mul_smul, mem_objAutSubgroup_iff.mp hv]
      have hα_eq : MulAut.toPerm G α = leftTrans g⁻¹ * (φ * v) := by
        rw [hgα, ← mul_assoc]
        have : leftTrans g⁻¹ * leftTrans g = 1 := by
          rw [← leftRegHom_def, ← leftRegHom_def, ← map_mul, inv_mul_cancel, map_one]
        rw [this, one_mul]
      rw [hα_eq, mul_smul, hφvX, mem_objAutSubgroup_iff.mp hg_inv]
    · rintro ⟨α, rfl⟩
      exact ⟨MulAut.toPerm G α, rfl⟩

/-- A combinatorial object `X : Obj` on `ZMod 2 × G` is a Haar object of `G` if its automorphism
group contains `haarLeftRegSubgroup G`. -/
def IsHaarObject (G : Type*) [Group G] {Obj : Type*}
    [MulAction (Equiv.Perm (ZMod 2 × G)) Obj] (X : Obj) : Prop :=
  haarLeftRegSubgroup G ≤ objAutSubgroup X

/-- Definitional unfolding of `IsHaarObject`. -/
lemma isHaarObject_def (G : Type*) [Group G] {Obj : Type*}
    [MulAction (Equiv.Perm (ZMod 2 × G)) Obj] (X : Obj) :
    IsHaarObject G X = (haarLeftRegSubgroup G ≤ objAutSubgroup X) := rfl

/-- Every Haar graph `haarGraph G S` is a Haar object of `G`. -/
theorem isHaarObject_haarGraph (G : Type*) [Group G] (S : Set G) :
    IsHaarObject G (haarGraph G S) := by
  rintro _ ⟨g, rfl⟩
  rw [mem_objAutSubgroup_simpleGraph_iff]
  exact haarLeftTrans_isHaarAut G S g

/-- Conversely, every simple graph `Γ` on `ZMod 2 × G` that is bipartite with respect to
`haarPart G 0` and `haarPart G 1` and is a Haar object of `G` equals `haarGraph G S` for
`S = {g : G | Γ.Adj (0, 1) (1, g)}`. -/
theorem eq_haarGraph_of_isHaarObject {G : Type*} [Group G] {Γ : SimpleGraph (ZMod 2 × G)}
    (hbip : Γ.IsBipartiteWith (haarPart G 0) (haarPart G 1))
    (hHaar : IsHaarObject G Γ) :
    Γ = haarGraph G {g : G | Γ.Adj (0, 1) (1, g)} := by
  ext ⟨i, x⟩ ⟨j, y⟩
  fin_cases i <;> fin_cases j
  · constructor
    · intro hadj
      rcases hbip.mem_of_adj hadj with ⟨_, h1⟩ | ⟨h1, _⟩ <;> exact False.elim (zero_ne_one h1)
    · intro hadj
      exact False.elim (haarGraph_not_adj_same _ 0 x y hadj)
  · change Γ.Adj (0, x) (1, y) ↔ (haarGraph G {g | Γ.Adj (0, 1) (1, g)}).Adj (0, x) (1, y)
    rw [haarGraph_adj_zero_one, Set.mem_ofPred_eq]
    have hmem : haarLeftTrans x⁻¹ ∈ objAutSubgroup Γ := hHaar ⟨x⁻¹, rfl⟩
    rcases (mem_objAutSubgroup_simpleGraph_iff Γ _).mp hmem with ⟨e, he⟩
    have hadj := e.map_adj_iff (v := (0, x)) (w := (1, y))
    have hex : e (0, x) = (0, 1) := by
      change e.toEquiv (0, x) = (0, 1)
      rw [he, haarLeftTrans_apply, inv_mul_cancel]
    have hey : e (1, y) = (1, x⁻¹ * y) := by
      change e.toEquiv (1, y) = (1, x⁻¹ * y)
      rw [he, haarLeftTrans_apply]
    rw [hex, hey] at hadj
    exact hadj.symm
  · change Γ.Adj (1, x) (0, y) ↔ (haarGraph G {g | Γ.Adj (0, 1) (1, g)}).Adj (1, x) (0, y)
    rw [haarGraph_adj_one_zero, Set.mem_ofPred_eq, Γ.adj_comm]
    have hmem : haarLeftTrans y⁻¹ ∈ objAutSubgroup Γ := hHaar ⟨y⁻¹, rfl⟩
    rcases (mem_objAutSubgroup_simpleGraph_iff Γ _).mp hmem with ⟨e, he⟩
    have hadj := e.map_adj_iff (v := (0, y)) (w := (1, x))
    have hey : e (0, y) = (0, 1) := by
      change e.toEquiv (0, y) = (0, 1)
      rw [he, haarLeftTrans_apply, inv_mul_cancel]
    have hex : e (1, x) = (1, y⁻¹ * x) := by
      change e.toEquiv (1, x) = (1, y⁻¹ * x)
      rw [he, haarLeftTrans_apply]
    rw [hey, hex] at hadj
    exact hadj.symm
  · constructor
    · intro hadj
      rcases hbip.mem_of_adj hadj with ⟨h0, _⟩ | ⟨_, h0⟩ <;> exact False.elim (one_ne_zero h0)
    · intro hadj
      exact False.elim (haarGraph_not_adj_same _ 1 x y hadj)

/-- Normalizer elements preserve Haar objects of `G`. -/
theorem IsHaarObject.normalizer_smul {G : Type*} [Group G] {Obj : Type*}
    [MulAction (Equiv.Perm (ZMod 2 × G)) Obj] {X : Obj} (hX : IsHaarObject G X)
    {φ : Equiv.Perm (ZMod 2 × G)}
    (hφ : φ ∈ Subgroup.normalizer (haarLeftRegSubgroup G : Set (Equiv.Perm (ZMod 2 × G)))) :
    IsHaarObject G (φ • X) := by
  rw [IsHaarObject, objAutSubgroup_smul]
  intro σ hσ
  have hinv : φ⁻¹ ∈
      Subgroup.normalizer (haarLeftRegSubgroup G : Set (Equiv.Perm (ZMod 2 × G))) := inv_mem hφ
  have hback : φ⁻¹ * σ * φ ∈ haarLeftRegSubgroup G := by
    simpa [mul_assoc] using (Subgroup.mem_normalizer_iff.mp hinv σ).mp hσ
  exact ⟨φ⁻¹ * σ * φ, hX hback, by simp [MulAut.conj_apply, mul_assoc]⟩

/-- The explicit set `\mathrm{Iso}(G)` of natural isomorphism candidates
`\{\tau^i \widehat{\alpha} \bar{g} \mid i \in \mathbb{Z}_2, \alpha \in \mathrm{Aut}(G), g \in G\}`
for the alternative BCI problem. -/
def haarIsoSet (G : Type*) [Group G] : Set (Equiv.Perm (ZMod 2 × G)) :=
  {φ | ∃ (i : ZMod 2) (α : MulAut G) (g : G),
    φ = (if i = 0 then 1 else haarSwap G) * haarLiftAutHom G α * haarRightUpper g}

/-- Definitional unfolding of `haarIsoSet`. -/
lemma haarIsoSet_def (G : Type*) [Group G] :
    haarIsoSet G =
      {φ | ∃ (i : ZMod 2) (α : MulAut G) (g : G),
        φ = (if i = 0 then 1 else haarSwap G) * haarLiftAutHom G α * haarRightUpper g} := rfl

/-- Membership in `haarIsoSet G`. -/
@[simp, grind =]
theorem mem_haarIsoSet_iff {G : Type*} [Group G] {φ : Equiv.Perm (ZMod 2 × G)} :
    φ ∈ haarIsoSet G ↔
      ∃ (i : ZMod 2) (α : MulAut G) (g : G),
        φ = (if i = 0 then 1 else haarSwap G) * haarLiftAutHom G α * haarRightUpper g := Iff.rfl

/-- Every element of `haarIsoSet G` normalizes `haarLeftRegSubgroup G`. -/
theorem haarIsoSet_subset_normalizer (G : Type*) [Group G] :
    haarIsoSet G ⊆
      (Subgroup.normalizer (haarLeftRegSubgroup G : Set (Equiv.Perm (ZMod 2 × G))) :
        Set (Equiv.Perm (ZMod 2 × G))) := by
  rintro φ ⟨i, α, g, rfl⟩
  rw [SetLike.mem_coe, normalizer_haarLeftRegSubgroup]
  exact ⟨i, α, 1, g, by simp⟩

/-- The identity permutation belongs to `haarIsoSet G`. -/
theorem one_mem_haarIsoSet (G : Type*) [Group G] :
    (1 : Equiv.Perm (ZMod 2 × G)) ∈ haarIsoSet G :=
  ⟨0, 1, 1, by simp⟩

/-- Key nonabelian absorption identity eliminating `\widetilde{h}` against `\widehat{h}_L`:
`haarRightLower h * haarRightUpper g' * haarLeftTrans h =
haarLiftAutHom G (MulAut.conj h) * haarRightUpper (h⁻¹ * g')`. -/
theorem haarRightLower_mul_upper_mul_leftTrans {G : Type*} [Group G] (h g' : G) :
    haarRightLower h * haarRightUpper g' * haarLeftTrans h =
      haarLiftAutHom G (MulAut.conj h) * haarRightUpper (h⁻¹ * g') := by
  ext ⟨i, x⟩
  · by_cases hi : i = 0 <;> simp [haarRightLower_def, haarRightUpper_def, hi]
  · by_cases hi : i = 0
    · subst hi
      simp [haarRightLower_def, haarRightUpper_def, mul_assoc]
    · change (haarRightLower h (haarRightUpper g' (i, h * x))).2 =
        (haarLiftAutHom G (MulAut.conj h) (haarRightUpper (h⁻¹ * g') (i, x))).2
      have hite : (if i = 0 then (i, h * x) else (i, h * x * g'⁻¹)) = (i, h * x * g'⁻¹) :=
        ite_eq_right hi
      have hite2 : (if i = 0 then (i, x) else (i, x * (h⁻¹ * g')⁻¹)) =
          (i, x * (h⁻¹ * g')⁻¹) := ite_eq_right hi
      have hl : haarRightLower h (i, h * x * g'⁻¹) = (i, h * x * g'⁻¹) := by
        change (if i = 0 then (i, h * x * g'⁻¹ * h⁻¹) else (i, h * x * g'⁻¹)) = (i, h * x * g'⁻¹)
        exact ite_eq_right hi
      change (haarRightLower h (if i = 0 then (i, h * x) else (i, h * x * g'⁻¹))).2 =
        (haarLiftAutHom G (MulAut.conj h)
          (if i = 0 then (i, x) else (i, x * (h⁻¹ * g')⁻¹))).2
      rw [hite, hite2, hl, haarLiftAutHom_apply, MulAut.conj_apply]
      change h * x * g'⁻¹ = h * (x * (h⁻¹ * g')⁻¹) * h⁻¹
      rw [mul_inv_rev, inv_inv]
      simp only [mul_assoc, mul_inv_cancel, mul_one]

/-- Two Haar objects `X, Y` of an arbitrary group `G` (abelian or nonabelian) are mapped to each
other by an element of `(haarLeftRegSubgroup G).normalizer` if and only if they are mapped to each
other by an element of `haarIsoSet G`. -/
theorem exists_normalizer_smul_eq_iff_haarIsoSet {G : Type*} [Group G] {Obj : Type*}
    [MulAction (Equiv.Perm (ZMod 2 × G)) Obj] {X Y : Obj} (hX : IsHaarObject G X) :
    (∃ φ ∈ Subgroup.normalizer (haarLeftRegSubgroup G : Set (Equiv.Perm (ZMod 2 × G))),
        φ • X = Y) ↔
      ∃ ψ ∈ haarIsoSet G, ψ • X = Y := by
  constructor
  · rintro ⟨φ, hφ, rfl⟩
    rcases (normalizer_haarLeftRegSubgroup G φ).mp hφ with ⟨i, α, h, g', rfl⟩
    let τi : Equiv.Perm (ZMod 2 × G) := if i = 0 then 1 else haarSwap G
    have hh_aut : haarLeftTrans h ∈ objAutSubgroup X := hX ⟨h, rfl⟩
    let ψ : Equiv.Perm (ZMod 2 × G) :=
      τi * haarLiftAutHom G (α * MulAut.conj h) * haarRightUpper (h⁻¹ * g')
    refine ⟨ψ, ⟨i, α * MulAut.conj h, h⁻¹ * g', rfl⟩, ?_⟩
    have hψ_eq : ψ = τi * haarLiftAutHom G α * haarRightLower h * haarRightUpper g' *
        haarLeftTrans h := by
      dsimp [ψ]
      rw [map_mul, ← mul_assoc, mul_assoc (τi * haarLiftAutHom G α),
        ← haarRightLower_mul_upper_mul_leftTrans h g']
      group
    rw [hψ_eq, mul_smul, mem_objAutSubgroup_iff.mp hh_aut]
  · rintro ⟨ψ, hψ, rfl⟩
    exact ⟨ψ, haarIsoSet_subset_normalizer G hψ, rfl⟩

/-- For any commutative group `A`, two Haar graphs `haarGraph A S` and `haarGraph A T` are mapped
to each other by an element of `(haarLeftRegSubgroup A).normalizer` if and only if they are mapped
to each other by a bipartition-preserving map `haarLiftAutHom A α * haarRightUpper a`. -/
theorem abelian_haarGraph_normalizer_iso_iff {A : Type*} [CommGroup A] (S T : Set A) :
    (∃ φ ∈ Subgroup.normalizer (haarLeftRegSubgroup A : Set (Equiv.Perm (ZMod 2 × A))),
        permMapGraph φ (haarGraph A S) = haarGraph A T) ↔
      ∃ (α : MulAut A) (a : A),
        permMapGraph (haarLiftAutHom A α * haarRightUpper a) (haarGraph A S) = haarGraph A T := by
  simp_rw [← perm_smul_simpleGraph]
  rw [exists_normalizer_smul_eq_iff_haarIsoSet (isHaarObject_haarGraph A S)]
  constructor
  · rintro ⟨ψ, ⟨i, α, a, rfl⟩, hψ⟩
    fin_cases i
    · refine ⟨α, a, ?_⟩
      change permMapGraph ((if (0 : ZMod 2) = 0 then 1 else haarSwap A) *
        haarLiftAutHom A α * haarRightUpper a) (haarGraph A S) = haarGraph A T at hψ
      have hite : (if (0 : ZMod 2) = 0 then (1 : Equiv.Perm (ZMod 2 × A)) else haarSwap A) = 1 :=
        ite_eq_left rfl
      rwa [hite, one_mul] at hψ
    · refine ⟨commInvMulAut A * α, a, ?_⟩
      have hswapT : permMapGraph (haarInvSwap A) (haarGraph A T) = haarGraph A T :=
        permMapGraph_haarInvSwap T
      have hne1 : (1 : ZMod 2) ≠ 0 := one_ne_zero
      have hite : (if (1 : ZMod 2) = 0 then (1 : Equiv.Perm (ZMod 2 × A)) else haarSwap A) =
          haarSwap A := ite_eq_right hne1
      have hprod : haarInvSwap A * ((if (1 : ZMod 2) = 0 then 1 else haarSwap A) *
          haarLiftAutHom A α * haarRightUpper a) =
            haarLiftAutHom A (commInvMulAut A * α) * haarRightUpper a := by
        rw [hite, haarInvSwap_eq_liftInv_mul_haarSwap, map_mul]
        calc
          haarLiftAutHom A (commInvMulAut A) * haarSwap A *
              (haarSwap A * haarLiftAutHom A α * haarRightUpper a)
              = haarLiftAutHom A (commInvMulAut A) * (haarSwap A * haarSwap A) *
                  haarLiftAutHom A α * haarRightUpper a := by group
          _ = haarLiftAutHom A (commInvMulAut A) * haarLiftAutHom A α * haarRightUpper a := by
            rw [haarSwap_mul_self, mul_one]
      have hψ' : permMapGraph ((if (1 : ZMod 2) = 0 then 1 else haarSwap A) *
          haarLiftAutHom A α * haarRightUpper a) (haarGraph A S) = haarGraph A T := hψ
      rw [perm_smul_simpleGraph, ← hprod, permMapGraph_mul, hψ', hswapT]
  · rintro ⟨α, a, h⟩
    exact ⟨haarLiftAutHom A α * haarRightUpper a, ⟨0, α, a, by simp⟩, h⟩

/-- A Haar object `X` of `G` in a class `K : Set Obj` is an ABCI-object (alternative BCI-object)
of `G` in `K` if for every Haar object `X' ∈ K`, `X` and `X'` are isomorphic iff `ψ • X = X'` for
some `ψ ∈ haarIsoSet G`. -/
def IsABCIObjectIn (G : Type*) [Group G] {Obj : Type*}
    [MulAction (Equiv.Perm (ZMod 2 × G)) Obj] (K : Set Obj) (X : Obj) : Prop :=
  X ∈ K ∧ IsHaarObject G X ∧
    ∀ X' ∈ K, IsHaarObject G X' →
      (ArePermIso (ZMod 2 × G) X X' ↔ ∃ ψ ∈ haarIsoSet G, ψ • X = X')

/-- Definitional unfolding of `IsABCIObjectIn`. -/
lemma isABCIObjectIn_def (G : Type*) [Group G] {Obj : Type*}
    [MulAction (Equiv.Perm (ZMod 2 × G)) Obj] (K : Set Obj) (X : Obj) :
    IsABCIObjectIn G K X =
      (X ∈ K ∧ IsHaarObject G X ∧
        ∀ X' ∈ K, IsHaarObject G X' →
          (ArePermIso (ZMod 2 × G) X X' ↔ ∃ ψ ∈ haarIsoSet G, ψ • X = X')) := rfl

/-- A group `G` is an ABCI-group with respect to `K : Set Obj` if every Haar object of `G` in
`K` is an ABCI-object of `G` in `K`. -/
def IsABCIGroupFor (G : Type*) [Group G] {Obj : Type*}
    [MulAction (Equiv.Perm (ZMod 2 × G)) Obj] (K : Set Obj) : Prop :=
  ∀ X ∈ K, IsHaarObject G X → IsABCIObjectIn G K X

/-- Definitional unfolding of `IsABCIGroupFor`. -/
lemma isABCIGroupFor_def (G : Type*) [Group G] {Obj : Type*}
    [MulAction (Equiv.Perm (ZMod 2 × G)) Obj] (K : Set Obj) :
    IsABCIGroupFor G K = ∀ X ∈ K, IsHaarObject G X → IsABCIObjectIn G K X := rfl

/-- A Haar graph `haarGraph G S` is an ABCI-graph of `G` if every isomorphic Haar graph
`haarGraph G T` is mapped to `haarGraph G S` by an element of `haarIsoSet G`. -/
def IsABCIGraph (G : Type*) [Group G] (S : Set G) : Prop :=
  ∀ T : Set G,
    Nonempty (haarGraph G S ≃g haarGraph G T) ↔
      ∃ ψ ∈ haarIsoSet G, permMapGraph ψ (haarGraph G S) = haarGraph G T

/-- Definitional unfolding of `IsABCIGraph`. -/
lemma isABCIGraph_def (G : Type*) [Group G] (S : Set G) :
    IsABCIGraph G S =
      ∀ T : Set G,
        Nonempty (haarGraph G S ≃g haarGraph G T) ↔
          ∃ ψ ∈ haarIsoSet G, permMapGraph ψ (haarGraph G S) = haarGraph G T := rfl

/-- A group `G` is an ABCI-graph group if every Haar graph `haarGraph G S` is an ABCI-graph. -/
def IsABCIGraphGroup (G : Type*) [Group G] : Prop :=
  ∀ S : Set G, IsABCIGraph G S

/-- Definitional unfolding of `IsABCIGraphGroup`. -/
lemma isABCIGraphGroup_def (G : Type*) [Group G] :
    IsABCIGraphGroup G = ∀ S : Set G, IsABCIGraph G S := rfl

private lemma mulAut_image_mul_singleton {A : Type*} [CommGroup A] (α : MulAut A) (S : Set A)
    (a : A) :
    α '' (S * {a⁻¹}) = (α '' S) * {(α a)⁻¹} := by
  ext x
  simp only [Set.mem_image, Set.mem_mul, Set.mem_singleton_iff]
  constructor
  · rintro ⟨y, ⟨s, hs, t, rfl, rfl⟩, rfl⟩
    refine ⟨α s, ⟨s, hs, rfl⟩, (α a)⁻¹, rfl, ?_⟩
    rw [map_mul, map_inv]
  · rintro ⟨_, ⟨s, hs, rfl⟩, _, rfl, rfl⟩
    refine ⟨s * a⁻¹, ⟨s, hs, a⁻¹, rfl, rfl⟩, ?_⟩
    rw [map_mul, map_inv]

/-- For an abelian group `A`, `haarGraph A S` is an ABCI-graph iff every isomorphic Haar graph
`haarGraph A T` is of the form `haarGraph A ((α '' S) * {a⁻¹})` for some `α : MulAut A` and
`a : A`. -/
theorem isABCIGraph_comm_iff {A : Type*} [CommGroup A] (S : Set A) :
    IsABCIGraph A S ↔
      ∀ T : Set A,
        Nonempty (haarGraph A S ≃g haarGraph A T) ↔
          ∃ (α : MulAut A) (a : A),
            haarGraph A T = haarGraph A ((α '' S) * {a⁻¹}) := by
  have heq_set (α : MulAut A) (a : A) :
      α '' (S * {a⁻¹}) = (α '' S) * {(α a)⁻¹} :=
    mulAut_image_mul_singleton α S a
  constructor
  · intro hABCI T
    rw [hABCI T]
    constructor
    · rintro ⟨ψ, hψ, hmap⟩
      have hnorm : ∃ φ ∈ Subgroup.normalizer
          (haarLeftRegSubgroup A : Set (Equiv.Perm (ZMod 2 × A))),
          permMapGraph φ (haarGraph A S) = haarGraph A T :=
        ⟨ψ, haarIsoSet_subset_normalizer A hψ, hmap⟩
      obtain ⟨α, a, hα⟩ := (abelian_haarGraph_normalizer_iso_iff S T).mp hnorm
      refine ⟨α, α a, ?_⟩
      rw [← hα, permMapGraph_mul, permMapGraph_haarRightUpper, permMapGraph_haarLiftAut, heq_set]
    · rintro ⟨α, a, hT⟩
      refine ⟨haarLiftAutHom A α * haarRightUpper (α⁻¹ a), ⟨0, α, α⁻¹ a, by simp⟩, ?_⟩
      rw [permMapGraph_mul, permMapGraph_haarRightUpper, permMapGraph_haarLiftAut, hT, heq_set,
        MulAut.apply_inv_self]
  · intro h T
    rw [h T]
    constructor
    · rintro ⟨α, a, hT⟩
      refine ⟨haarLiftAutHom A α * haarRightUpper (α⁻¹ a), ⟨0, α, α⁻¹ a, by simp⟩, ?_⟩
      rw [permMapGraph_mul, permMapGraph_haarRightUpper, permMapGraph_haarLiftAut, hT, heq_set,
        MulAut.apply_inv_self]
    · rintro ⟨ψ, hψ, hmap⟩
      have hnorm : ∃ φ ∈ Subgroup.normalizer
          (haarLeftRegSubgroup A : Set (Equiv.Perm (ZMod 2 × A))),
          permMapGraph φ (haarGraph A S) = haarGraph A T :=
        ⟨ψ, haarIsoSet_subset_normalizer A hψ, hmap⟩
      obtain ⟨α, a, hα⟩ := (abelian_haarGraph_normalizer_iso_iff S T).mp hnorm
      refine ⟨α, α a, ?_⟩
      rw [← hα, permMapGraph_mul, permMapGraph_haarRightUpper, permMapGraph_haarLiftAut, heq_set]

/-! ### Cayley Solving Sets and CI-Extensions -/

/-- A subset `S : Set (Equiv.Perm G)` is a **Cayley solving set** for a Cayley object `X ∈ K`
if whenever a Cayley object `X' ∈ K` is isomorphic to `X`, some `s ∈ S` maps `X` to `X'`,
every `s ∈ S` fixes `1 : G`, and `MulAut G` embeds into `S`. -/
def IsCayleySolvingSetObj (G : Type*) [Group G] {Obj : Type*}
    [MulAction (Equiv.Perm G) Obj] (K : Set Obj) (X : Obj) (S : Set (Equiv.Perm G)) : Prop :=
  (∀ X' ∈ K, IsCayleyObject G X' → ArePermIso G X X' → ∃ s ∈ S, s • X = X') ∧
    (∀ s ∈ S, s 1 = 1) ∧ (∀ α : MulAut G, MulAut.toPerm G α ∈ S)

/-- Definitional unfolding of `IsCayleySolvingSetObj`. -/
lemma isCayleySolvingSetObj_def (G : Type*) [Group G] {Obj : Type*}
    [MulAction (Equiv.Perm G) Obj] (K : Set Obj) (X : Obj) (S : Set (Equiv.Perm G)) :
    IsCayleySolvingSetObj G K X S =
      ((∀ X' ∈ K, IsCayleyObject G X' → ArePermIso G X X' → ∃ s ∈ S, s • X = X') ∧
        (∀ s ∈ S, s 1 = 1) ∧ (∀ α : MulAut G, MulAut.toPerm G α ∈ S)) := rfl

/-- A subset `T : Set (Equiv.Perm G)` is a **CI-extension** of `MulAut G` for a Cayley object
`X ∈ K` if `1 ∈ T`, every `t ∈ T` fixes `1 : G`, and for every `δ ∈ Equiv.Perm G` with
`δ • X ∈ K` and `δ⁻¹ G_L δ ≤ Aut(X)`, there exist `v ∈ Aut(X)`, `α ∈ MulAut G`, and `t ∈ T`
such that `δ * v = MulAut.toPerm G α * t` (so `δ⁻¹ G_L δ` and `t⁻¹ G_L t` are conjugate in
`Aut(X)`). -/
def IsCIExtensionObj (G : Type*) [Group G] {Obj : Type*} [MulAction (Equiv.Perm G) Obj]
    (K : Set Obj) (X : Obj) (T : Set (Equiv.Perm G)) : Prop :=
  1 ∈ T ∧ (∀ t ∈ T, t 1 = 1) ∧
    ∀ δ : Equiv.Perm G, δ • X ∈ K →
      (leftRegSubgroup G).map (MulAut.conj δ⁻¹).toMonoidHom ≤ objAutSubgroup X →
        ∃ v ∈ objAutSubgroup X, ∃ α : MulAut G, ∃ t ∈ T,
          (leftRegSubgroup G).map (MulAut.conj (δ * v)⁻¹).toMonoidHom =
            (leftRegSubgroup G).map (MulAut.conj (MulAut.toPerm G α * t)⁻¹).toMonoidHom

/-- Definitional unfolding of `IsCIExtensionObj`. -/
lemma isCIExtensionObj_def (G : Type*) [Group G] {Obj : Type*}
    [MulAction (Equiv.Perm G) Obj] (K : Set Obj) (X : Obj) (T : Set (Equiv.Perm G)) :
    IsCIExtensionObj G K X T =
      (1 ∈ T ∧ (∀ t ∈ T, t 1 = 1) ∧
        ∀ δ : Equiv.Perm G, δ • X ∈ K →
          (leftRegSubgroup G).map (MulAut.conj δ⁻¹).toMonoidHom ≤ objAutSubgroup X →
            ∃ v ∈ objAutSubgroup X, ∃ α : MulAut G, ∃ t ∈ T,
              (leftRegSubgroup G).map (MulAut.conj (δ * v)⁻¹).toMonoidHom =
                (leftRegSubgroup G).map
                  (MulAut.conj (MulAut.toPerm G α * t)⁻¹).toMonoidHom) := rfl

/-- Equivalence between `MulAut G * T` being a Cayley solving set for `X` in `K` (assuming
`1 ∈ T` and `t 1 = 1`) and `T` being a CI-extension for `X` in `K`. -/
theorem isCayleySolvingSetObj_mulAut_mul_iff_isCIExtensionObj {G : Type*} [Group G]
    {Obj : Type*} [MulAction (Equiv.Perm G) Obj] (K : Set Obj) (X : Obj)
    {T : Set (Equiv.Perm G)} (h1T : 1 ∈ T) (hTfix : ∀ t ∈ T, t 1 = 1) :
    IsCayleySolvingSetObj G K X {s | ∃ (α : MulAut G) (t : Equiv.Perm G), t ∈ T ∧
        s = MulAut.toPerm G α * t} ↔
      IsCIExtensionObj G K X T := by
  constructor
  · intro hSol
    refine ⟨h1T, hTfix, fun δ hδK hsub ↦ ?_⟩
    have hδCay : IsCayleyObject G (δ • X) := by
      rw [IsCayleyObject, objAutSubgroup_smul]
      rintro _ ⟨g, rfl⟩
      have hmem : δ⁻¹ * leftRegHom G g * δ ∈ objAutSubgroup X :=
        hsub ⟨leftRegHom G g, ⟨g, rfl⟩, rfl⟩
      exact ⟨δ⁻¹ * leftRegHom G g * δ, hmem, by simp [MulAut.conj_apply, mul_assoc]⟩
    obtain ⟨s, ⟨α, t, htT, rfl⟩, hsX⟩ := hSol.1 (δ • X) hδK hδCay ⟨δ, rfl⟩
    let v : Equiv.Perm G := δ⁻¹ * (MulAut.toPerm G α * t)
    have hv : v ∈ objAutSubgroup X := by
      rw [mem_objAutSubgroup_iff]
      dsimp [v]
      rw [mul_smul, hsX, inv_smul_smul]
    refine ⟨v, hv, α, t, htT, ?_⟩
    have hδv : δ * v = MulAut.toPerm G α * t := by simp [v]
    rw [hδv]
  · rintro ⟨_, _, hExt⟩
    refine ⟨?_, ?_, fun α ↦ ⟨α, 1, h1T, (mul_one _).symm⟩⟩
    · rintro X' hX'K hX'Cay ⟨δ, rfl⟩
      have hsub : (leftRegSubgroup G).map (MulAut.conj δ⁻¹).toMonoidHom ≤ objAutSubgroup X := by
        rintro _ ⟨σ, hσ, rfl⟩
        rw [mem_objAutSubgroup_iff]
        have hσ' : σ • (δ • X) = δ • X := hX'Cay hσ
        simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, mul_smul, inv_inv]
        rw [hσ', inv_smul_smul]
      obtain ⟨v, hv, α, t, htT, heq⟩ := hExt δ hX'K hsub
      let γ : Equiv.Perm G := MulAut.toPerm G α * t
      let c : Equiv.Perm G := (δ * v) * γ⁻¹
      have hc_norm : c ∈
          Subgroup.normalizer (leftRegSubgroup G : Set (Equiv.Perm G)) := by
        rw [Subgroup.mem_normalizer_iff]
        intro σ
        constructor
        · intro hσ
          have h1 : γ⁻¹ * σ * γ ∈
              (leftRegSubgroup G).map (MulAut.conj γ⁻¹).toMonoidHom :=
            ⟨σ, hσ, rfl⟩
          rw [← heq] at h1
          rcases h1 with ⟨ρ, hρ, hρ_eq⟩
          change (δ * v)⁻¹ * ρ * (δ * v) = γ⁻¹ * σ * γ at hρ_eq
          have hconj : c * σ * c⁻¹ = ρ := by
            dsimp [c]
            calc
              (δ * v * γ⁻¹) * σ * (δ * v * γ⁻¹)⁻¹
                  = (δ * v) * (γ⁻¹ * σ * γ) * (δ * v)⁻¹ := by group
              _ = (δ * v) * ((δ * v)⁻¹ * ρ * (δ * v)) * (δ * v)⁻¹ := by rw [hρ_eq]
              _ = ρ := by group
          rw [hconj]
          exact hρ
        · intro hconj
          have h1 : (δ * v)⁻¹ * (c * σ * c⁻¹) * (δ * v) ∈
              (leftRegSubgroup G).map (MulAut.conj (δ * v)⁻¹).toMonoidHom :=
            ⟨c * σ * c⁻¹, hconj, rfl⟩
          rw [heq] at h1
          rcases h1 with ⟨μ, hμ, hμ_eq⟩
          change γ⁻¹ * μ * γ = (δ * v)⁻¹ * (c * σ * c⁻¹) * (δ * v) at hμ_eq
          have hσ_eq : σ = μ := by
            dsimp [c] at hμ_eq
            calc
              σ = γ * ((δ * v)⁻¹ * ((δ * v * γ⁻¹) * σ * (δ * v * γ⁻¹)⁻¹) * (δ * v)) *
                    γ⁻¹ := by group
              _ = γ * (γ⁻¹ * μ * γ) * γ⁻¹ := by rw [← hμ_eq]
              _ = μ := by group
          rw [hσ_eq]
          exact hμ
      have hnorm : γ * (δ * v)⁻¹ ∈
          Subgroup.normalizer (leftRegSubgroup G : Set (Equiv.Perm G)) := by
        have hcinv : c⁻¹ = γ * (δ * v)⁻¹ := by
          dsimp [c]
          group
        rw [← hcinv]
        exact inv_mem hc_norm
      obtain ⟨g, β, hgβ⟩ := (mem_normalizer_leftRegSubgroup_iff (γ * (δ * v)⁻¹)).mp hnorm
      have hδvX : (δ * v) • X = δ • X := by
        rw [mul_smul, mem_objAutSubgroup_iff.mp hv]
      have hg_conj : (MulAut.toPerm G β)⁻¹ * leftTrans g * MulAut.toPerm G β =
          leftTrans (β⁻¹ g) := by
        ext x
        change β⁻¹ (g * β x) = β⁻¹ g * x
        rw [map_mul, MulAut.inv_apply_self]
      have hbinvg_aut : leftTrans (β⁻¹ g) ∈ objAutSubgroup (δ • X) := hX'Cay ⟨β⁻¹ g, rfl⟩
      refine ⟨MulAut.toPerm G (β⁻¹ * α) * t, ⟨β⁻¹ * α, t, htT, rfl⟩, ?_⟩
      have h_eq : MulAut.toPerm G (β⁻¹ * α) * t = leftTrans (β⁻¹ g) * (δ * v) := by
        calc
          MulAut.toPerm G (β⁻¹ * α) * t
              = MulAut.toPerm G β⁻¹ * (MulAut.toPerm G α * t) := by
                rw [map_mul, mul_assoc]
          _ = (MulAut.toPerm G β)⁻¹ * γ := by rw [map_inv]
          _ = (MulAut.toPerm G β)⁻¹ * ((γ * (δ * v)⁻¹) * (δ * v)) := by group
          _ = (MulAut.toPerm G β)⁻¹ * ((leftTrans g * MulAut.toPerm G β) * (δ * v)) := by
                rw [hgβ]
          _ = ((MulAut.toPerm G β)⁻¹ * leftTrans g * MulAut.toPerm G β) * (δ * v) := by group
          _ = leftTrans (β⁻¹ g) * (δ * v) := by rw [hg_conj]
      rw [h_eq, mul_smul, hδvX, mem_objAutSubgroup_iff.mp hbinvg_aut]
    · rintro _ ⟨α, t, htT, rfl⟩
      change α (t 1) = 1
      rw [hTfix t htT, map_one]

/-- Class-level Cayley solving set: `S` solves every Cayley object `X ∈ K`, every `s ∈ S`
fixes `1 : G`, and `MulAut G` embeds into `S`. -/
def IsCayleySolvingSetClass (G : Type*) [Group G] {Obj : Type*}
    [MulAction (Equiv.Perm G) Obj] (K : Set Obj) (S : Set (Equiv.Perm G)) : Prop :=
  (∀ X ∈ K, IsCayleyObject G X →
    ∀ X' ∈ K, IsCayleyObject G X' → ArePermIso G X X' → ∃ s ∈ S, s • X = X') ∧
    (∀ s ∈ S, s 1 = 1) ∧ (∀ α : MulAut G, MulAut.toPerm G α ∈ S)

/-- Definitional unfolding of `IsCayleySolvingSetClass`. -/
lemma isCayleySolvingSetClass_def (G : Type*) [Group G] {Obj : Type*}
    [MulAction (Equiv.Perm G) Obj] (K : Set Obj) (S : Set (Equiv.Perm G)) :
    IsCayleySolvingSetClass G K S =
      ((∀ X ∈ K, IsCayleyObject G X →
          ∀ X' ∈ K, IsCayleyObject G X' → ArePermIso G X X' → ∃ s ∈ S, s • X = X') ∧
        (∀ s ∈ S, s 1 = 1) ∧ (∀ α : MulAut G, MulAut.toPerm G α ∈ S)) := rfl

/-- Class-level CI-extension: `T` is a CI-extension for every Cayley object `X ∈ K`. -/
def IsCIExtensionClass (G : Type*) [Group G] {Obj : Type*}
    [MulAction (Equiv.Perm G) Obj] (K : Set Obj) (T : Set (Equiv.Perm G)) : Prop :=
  1 ∈ T ∧ (∀ t ∈ T, t 1 = 1) ∧ ∀ X ∈ K, IsCayleyObject G X → IsCIExtensionObj G K X T

/-- Class-level equivalence between `MulAut G * T` being a Cayley solving set and `T` being a
CI-extension for any class `K`. -/
theorem isCayleySolvingSetClass_mulAut_mul_iff_isCIExtensionClass {G : Type*} [Group G]
    {Obj : Type*} [MulAction (Equiv.Perm G) Obj] (K : Set Obj)
    {T : Set (Equiv.Perm G)} (h1T : 1 ∈ T) (hTfix : ∀ t ∈ T, t 1 = 1) :
    IsCayleySolvingSetClass G K {s | ∃ (α : MulAut G) (t : Equiv.Perm G), t ∈ T ∧
        s = MulAut.toPerm G α * t} ↔
      IsCIExtensionClass G K T := by
  constructor
  · intro hSol
    refine ⟨h1T, hTfix, fun X hXK hXCay ↦ ?_⟩
    exact (isCayleySolvingSetObj_mulAut_mul_iff_isCIExtensionObj K X h1T hTfix).mp
      ⟨hSol.1 X hXK hXCay, hSol.2.1, hSol.2.2⟩
  · rintro ⟨_, _, hExt⟩
    refine ⟨fun X hXK hXCay ↦ ?_, ?_, fun α ↦ ⟨α, 1, h1T, (mul_one _).symm⟩⟩
    · exact ((isCayleySolvingSetObj_mulAut_mul_iff_isCIExtensionObj K X h1T hTfix).mpr
        (hExt X hXK hXCay)).1
    · rintro _ ⟨α, t, htT, rfl⟩
      change α (t 1) = 1
      rw [hTfix t htT, map_one]

end CombinatorialCIAndABCI

end Papers.arxiv_2411_07652
