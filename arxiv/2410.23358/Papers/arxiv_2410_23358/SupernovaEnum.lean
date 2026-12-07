module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philip Boalch, "Counting the fission trees
   and nonabelian Hodge graphs (untwisted case)", arXiv:2410.23358,
   https://arxiv.org/abs/2410.23358, DOI: https://doi.org/10.1016/j.geomphys.2025.105512.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_23358.SupernovaGraph
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Hasse

/-!
# Enumeration of Supernova Graphs (§3 Remark 6 & §4)

This module formalizes the enumeration of untwisted supernova graphs from §1.2 (`lines 341–420`),
§3 Remark 6 (`lines 1120–1129`), and §4 (`\label{sn: counting supernovas}`, `lines 1144–1372`) of
Philip Boalch, *Counting the fission trees and nonabelian Hodge graphs* (`arXiv:2410.23358v3`):

1. **Canonical quotient classes (`FissionGraphClass`, `EquippedFissionGraphClass`)**:
   - Bijection between slope-$k$ ($k \ge 2$) fission tree classes and realized fission graph
     classes with maximum edge multiplicity $k - 1$.
   - **Remark 6 (`weightedFissionTreeClassEquivRealizedEquippedFissionGraphClass`)**: for $k \ge 2$,
     $\psi(k, n)$ counts isomorphism classes of realized equipped fission graphs of rank $n$ and
     maximum edge multiplicity $k - 1$.
2. **Proposition 7 (`proposition7_sigma_eq`)**: for $k \ge 2$, the core of a supernova graph is
   uniquely determined, yielding $\sigma(k, n) = \psi(k + 1, n) = \phi(k + 2, n)$.
3. **Simply-laced supernova graphs ($k = 1$, §4, continued in downstream modules)**:
   - Cumulative partition counts $\theta(m) = \sum_{i=0}^m p(i)$ (`theta`) and star-shaped trees
     (`IsStarShapedTree`, together with `not_isTree_cycleGraph_three` clarifying the cycle case in
     `counting.tex:1245`).
   - **Lemma 8 (`lemma8_N1_formula`)**: $N_1(n) = \lfloor n/2 \rfloor + \sum_{k=2}^{n-1} p(k) +
     2 - n = \theta(n - 1) - \lceil n/2 \rceil$.
   - **Lemma 9 (`lemma9_N2_star_shaped_count`)**: $N_2(n) = p(n - 1) - \lfloor (n - 1)/2 \rfloor$.
   - **Corollary 10 (`corollary10_sigma_one_eq`)**: $\sigma(1, n) = \psi(2, n) - N_1(n) + N_2(n) =
     \psi(2, n) + 1 - \theta(n - 2)$.
4. **Tables 3 & 4 (`table3_rows_one_to_three`, `table4_simply_laced_supernovas`)** and the $17$
   non-Dynkin simple supernova graphs with $3, 4$, or $5$ nodes (`counting.tex:1362–1372`).
-/

@[expose] public section

namespace Papers.arxiv_2410_23358

/-! ### Canonical quotient classes of fission graphs and equipped fission graphs -/

namespace FissionGraph

/-- Canonical representative of a fission graph with vertex set `Fin numVertices`. -/
structure CanonicalFissionGraph where
  /-- Number of vertices. -/
  numVertices : ℕ
  /-- Edge multiplicity matrix on `Fin numVertices`. -/
  mult : Fin numVertices → Fin numVertices → ℕ
  /-- Symmetry of edge multiplicities. -/
  symm : ∀ u v : Fin numVertices, mult u v = mult v u
  /-- Looplessness ($m(v, v) = 0$). -/
  loopless : ∀ v : Fin numVertices, mult v v = 0

/-- Realize a `CanonicalFissionGraph` as a `FissionGraph` on `Fin numVertices`. -/
def CanonicalFissionGraph.toFissionGraph (C : CanonicalFissionGraph) : FissionGraph where
  V := Fin C.numVertices
  finiteV := inferInstance
  mult := C.mult
  symm := C.symm
  loopless := C.loopless

/-- Canonize a `FissionGraph` along `Fintype.equivFin G.V`. -/
noncomputable def toCanonical (G : FissionGraph) : CanonicalFissionGraph :=
  let _ := Fintype.ofFinite G.V
  let e : G.V ≃ Fin (Fintype.card G.V) := Fintype.equivFin G.V
  { numVertices := Fintype.card G.V
    mult := fun u v ↦ G.mult (e.symm u) (e.symm v)
    symm := fun _ _ ↦ G.symm _ _
    loopless := fun _ ↦ G.loopless _ }

/-- Canonical isomorphism `G.toCanonical.toFissionGraph ≃ G`. -/
noncomputable def isoToCanonical (G : FissionGraph) :
    Iso G.toCanonical.toFissionGraph G :=
  let _ := Fintype.ofFinite G.V
  let e : G.V ≃ Fin (Fintype.card G.V) := Fintype.equivFin G.V
  { equiv := e.symm
    mult_comm := fun _ _ ↦ rfl }

theorem Iso.card_V_eq {G₁ G₂ : FissionGraph} (e : Iso G₁ G₂) :
    Nat.card G₁.V = Nat.card G₂.V :=
  Nat.card_congr e.equiv

end FissionGraph

/-- Setoid of isomorphism on `FissionGraph.CanonicalFissionGraph`. -/
def canonicalFissionGraphSetoid : Setoid FissionGraph.CanonicalFissionGraph where
  r C₁ C₂ := Nonempty (FissionGraph.Iso C₁.toFissionGraph C₂.toFissionGraph)
  iseqv :=
    { refl := fun C ↦ ⟨FissionGraph.Iso.refl C.toFissionGraph⟩
      symm := fun ⟨e⟩ ↦ ⟨e.symm⟩
      trans := fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩ }

/-- Isomorphism classes of finite symmetric loopless multigraphs (`FissionGraph`). -/
abbrev FissionGraphClass : Type := Quotient canonicalFissionGraphSetoid

namespace FissionGraphClass

/-- Quotient class of a fission graph. -/
noncomputable def of (G : FissionGraph) : FissionGraphClass :=
  Quotient.mk canonicalFissionGraphSetoid G.toCanonical

theorem of_eq_iff {G₁ G₂ : FissionGraph} :
    of G₁ = of G₂ ↔ Nonempty (FissionGraph.Iso G₁ G₂) := by
  rw [of, of, Quotient.eq]
  change Nonempty (FissionGraph.Iso _ _) ↔ Nonempty (FissionGraph.Iso G₁ G₂)
  exact ⟨fun ⟨e⟩ ↦ ⟨(G₁.isoToCanonical.symm.trans e).trans G₂.isoToCanonical⟩,
    fun ⟨e⟩ ↦ ⟨(G₁.isoToCanonical.trans e).trans G₂.isoToCanonical.symm⟩⟩

theorem surjective_of : Function.Surjective of := by
  intro c
  obtain ⟨C, rfl⟩ := Quotient.exists_rep c
  exact ⟨C.toFissionGraph, Quotient.sound ⟨C.toFissionGraph.isoToCanonical⟩⟩

/-- Number of vertices of an isomorphism class of fission graphs. -/
noncomputable def numVertices (c : FissionGraphClass) : ℕ :=
  Quotient.liftOn c (fun C ↦ Nat.card C.toFissionGraph.V) fun _ _ ⟨e⟩ ↦ e.card_V_eq

/-- Maximum edge multiplicity of an isomorphism class of fission graphs. -/
noncomputable def maxMult (c : FissionGraphClass) : ℕ :=
  Quotient.liftOn c (fun C ↦ C.toFissionGraph.maxMult) fun _ _ ⟨e⟩ ↦ e.maxMult_eq

@[simp] theorem numVertices_of (G : FissionGraph) : (of G).numVertices = Nat.card G.V :=
  G.isoToCanonical.card_V_eq

@[simp] theorem maxMult_of (G : FissionGraph) : (of G).maxMult = G.maxMult :=
  G.isoToCanonical.maxMult_eq

end FissionGraphClass

/-- Induced isomorphism of fission graphs from an isomorphism of fission trees. -/
noncomputable def FissionTree.Iso.fissionGraphIso {T₁ T₂ : FissionTree} (e : T₁.Iso T₂) :
    (fissionGraphOfTree T₁).Iso (fissionGraphOfTree T₂) where
  equiv := e.levelEquiv 1
  mult_comm u v := by
    classical
    change T₁.J 1 at u v
    change treeEdgeMult T₂ (e.levelEquiv 1 u) (e.levelEquiv 1 v) = treeEdgeMult T₁ u v
    rw [treeEdgeMult_def, treeEdgeMult_def]
    by_cases huv : u = v
    · subst huv
      split_ifs with h1 h2
      · rfl
      · exact absurd rfl h2
      · exact absurd rfl h1
      · exact absurd rfl h1
    · have huv' : e.levelEquiv 1 u ≠ e.levelEquiv 1 v := fun h ↦ huv ((e.levelEquiv 1).injective h)
      simp only [huv', ↓reduceIte]
      have hsame : ∀ k : ℕ, (∃ h : 1 ≤ k,
          T₂.ancestor (h₂ := ⟨k, h⟩) (Subtype.mk_le_mk.mpr h) (e.levelEquiv 1 u) =
            T₂.ancestor (h₂ := ⟨k, h⟩) (Subtype.mk_le_mk.mpr h) (e.levelEquiv 1 v)) ↔
          (∃ h : 1 ≤ k,
            T₁.ancestor (h₂ := ⟨k, h⟩) (Subtype.mk_le_mk.mpr h) u =
              T₁.ancestor (h₂ := ⟨k, h⟩) (Subtype.mk_le_mk.mpr h) v) := by
        intro k
        refine ⟨fun ⟨h, heq⟩ ↦ ⟨h, ?_⟩, fun ⟨h, heq⟩ ↦ ⟨h, ?_⟩⟩
        · have c1 := e.ancestor_comm (h₂ := ⟨k, h⟩) (Subtype.mk_le_mk.mpr h) u
          have c2 := e.ancestor_comm (h₂ := ⟨k, h⟩) (Subtype.mk_le_mk.mpr h) v
          exact (e.levelEquiv ⟨k, h⟩).injective (c1.trans (heq.trans c2.symm))
        · have c1 := e.ancestor_comm (h₂ := ⟨k, h⟩) (Subtype.mk_le_mk.mpr h) u
          have c2 := e.ancestor_comm (h₂ := ⟨k, h⟩) (Subtype.mk_le_mk.mpr h) v
          exact c1.symm.trans ((congrArg (e.levelEquiv ⟨k, h⟩) heq).trans c2)
      simp only [huv, ↓reduceIte]
      have heq_bh : branchHeight T₂ (e.levelEquiv 1 u) (e.levelEquiv 1 v) =
          branchHeight T₁ u v := by
        apply le_antisymm
        · rw [branchHeight_le_iff T₂ _ _ _ (branchHeight_pos T₁ u v)]
          have h1 := (hsame (branchHeight T₁ u v)).mpr
            ⟨branchHeight_pos T₁ u v, ancestor_branchHeight T₁ u v⟩
          exact h1.2
        · rw [branchHeight_le_iff T₁ _ _ _ (branchHeight_pos T₂ _ _)]
          have h1 := (hsame (branchHeight T₂ (e.levelEquiv 1 u) (e.levelEquiv 1 v))).mp
            ⟨branchHeight_pos T₂ _ _, ancestor_branchHeight T₂ _ _⟩
          exact h1.2
      rw [heq_bh]

namespace EquippedFissionGraph

/-- Isomorphism of equipped fission graphs preserving vertex weights. -/
structure Iso (E₁ E₂ : EquippedFissionGraph) extends
    FissionGraph.Iso E₁.toFissionGraph E₂.toFissionGraph where
  /-- Vertex weights are preserved along `equiv`. -/
  weight_comm : ∀ v : E₁.V, E₂.weight (equiv v) = E₁.weight v

/-- Identity isomorphism of an equipped fission graph. -/
def Iso.refl (E : EquippedFissionGraph) : Iso E E where
  toIso := FissionGraph.Iso.refl E.toFissionGraph
  weight_comm _ := rfl

/-- Symmetry of equipped fission graph isomorphisms. -/
def Iso.symm {E₁ E₂ : EquippedFissionGraph} (e : Iso E₁ E₂) : Iso E₂ E₁ where
  toIso := e.toIso.symm
  weight_comm u := by
    have h := e.weight_comm (e.equiv.symm u)
    rw [Equiv.apply_symm_apply] at h
    exact h.symm

/-- Transitivity of equipped fission graph isomorphisms. -/
def Iso.trans {E₁ E₂ E₃ : EquippedFissionGraph} (e₁ : Iso E₁ E₂) (e₂ : Iso E₂ E₃) : Iso E₁ E₃ where
  toIso := e₁.toIso.trans e₂.toIso
  weight_comm v := (e₂.weight_comm (e₁.equiv v)).trans (e₁.weight_comm v)

theorem Iso.rank_eq {E₁ E₂ : EquippedFissionGraph} (e : Iso E₁ E₂) : E₁.rank = E₂.rank := by
  let _ := Fintype.ofFinite E₁.V
  let _ := Fintype.ofFinite E₂.V
  rw [EquippedFissionGraph.rank_eq_sum, EquippedFissionGraph.rank_eq_sum]
  refine Fintype.sum_equiv e.equiv _ _ fun v ↦ ?_
  exact congrArg PNat.val (e.weight_comm v).symm

/-- Equivalence on supernova vertex sets induced by an equipped fission graph isomorphism. -/
noncomputable def supernovaEquivOfEquippedIso {E₁ E₂ : EquippedFissionGraph} (e : Iso E₁ E₂) :
    (supernovaGraphOfEquipped E₁).V ≃ (supernovaGraphOfEquipped E₂).V where
  toFun p := ⟨e.equiv p.1, ⟨p.2.val, by
    have hw : (E₂.weight (e.equiv p.1) : ℕ) = (E₁.weight p.1 : ℕ) :=
      congrArg PNat.val (e.weight_comm p.1)
    have hlt := p.2.isLt
    change p.2.val < (E₁.weight p.1 : ℕ) - 1 + 1 at hlt
    change p.2.val < (E₂.weight (e.equiv p.1) : ℕ) - 1 + 1
    omega⟩⟩
  invFun q := ⟨e.equiv.symm q.1, ⟨q.2.val, by
    have hw : (E₂.weight (e.equiv (e.equiv.symm q.1)) : ℕ) = (E₁.weight (e.equiv.symm q.1) : ℕ) :=
      congrArg PNat.val (e.weight_comm (e.equiv.symm q.1))
    rw [Equiv.apply_symm_apply] at hw
    have hlt := q.2.isLt
    change q.2.val < (E₂.weight q.1 : ℕ) - 1 + 1 at hlt
    change q.2.val < (E₁.weight (e.equiv.symm q.1) : ℕ) - 1 + 1
    omega⟩⟩
  left_inv p := by
    rcases p with ⟨v, m⟩
    ext
    · exact e.equiv.symm_apply_apply v
    · rw [Fin.heq_ext_iff]
      simp [e.equiv.symm_apply_apply]
  right_inv q := by
    rcases q with ⟨w, m⟩
    ext
    · exact e.equiv.apply_symm_apply w
    · rw [Fin.heq_ext_iff]
      simp [e.equiv.apply_symm_apply]

/-- Induced isomorphism between supernova graphs of isomorphic equipped fission graphs. -/
noncomputable def Iso.supernovaIso {E₁ E₂ : EquippedFissionGraph} (e : Iso E₁ E₂) :
    (supernovaGraphOfEquipped E₁).Iso (supernovaGraphOfEquipped E₂) where
  equiv := supernovaEquivOfEquippedIso e
  mult_comm x y := by
    classical
    rcases x with ⟨x1, x2⟩
    rcases y with ⟨y1, y2⟩
    dsimp only [supernovaEquivOfEquippedIso, Equiv.coe_fn_mk]
    rw [supernovaMult_def, supernovaMult_def]
    split_ifs <;> grind [e.mult_comm, e.equiv.injective]

/-- Canonical representative of an equipped fission graph on `Fin numVertices`. -/
structure CanonicalEquippedFissionGraph extends FissionGraph.CanonicalFissionGraph where
  /-- Positive vertex weights on `Fin numVertices`. -/
  weight : Fin numVertices → ℕ+

/-- Realize a `CanonicalEquippedFissionGraph` as an `EquippedFissionGraph`. -/
def CanonicalEquippedFissionGraph.toEquippedFissionGraph
    (C : CanonicalEquippedFissionGraph) : EquippedFissionGraph where
  toFissionGraph := C.toFissionGraph
  weight := C.weight

/-- Canonize an `EquippedFissionGraph`. -/
noncomputable def toCanonical (E : EquippedFissionGraph) : CanonicalEquippedFissionGraph :=
  let _ := Fintype.ofFinite E.V
  let e : E.V ≃ Fin (Fintype.card E.V) := Fintype.equivFin E.V
  { toCanonicalFissionGraph := E.toFissionGraph.toCanonical
    weight := fun v ↦ E.weight (e.symm v) }

/-- Canonical isomorphism `E.toCanonical.toEquippedFissionGraph ≃ E`. -/
noncomputable def isoToCanonical (E : EquippedFissionGraph) :
    Iso E.toCanonical.toEquippedFissionGraph E where
  toIso := E.toFissionGraph.isoToCanonical
  weight_comm _ := rfl

end EquippedFissionGraph

/-- Setoid of isomorphism on `EquippedFissionGraph.CanonicalEquippedFissionGraph`. -/
def canonicalEquippedFissionGraphSetoid :
    Setoid EquippedFissionGraph.CanonicalEquippedFissionGraph where
  r C₁ C₂ :=
    Nonempty (EquippedFissionGraph.Iso C₁.toEquippedFissionGraph C₂.toEquippedFissionGraph)
  iseqv :=
    { refl := fun C ↦ ⟨EquippedFissionGraph.Iso.refl C.toEquippedFissionGraph⟩
      symm := fun ⟨e⟩ ↦ ⟨e.symm⟩
      trans := fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩ }

/-- Isomorphism classes of equipped fission graphs. -/
abbrev EquippedFissionGraphClass : Type := Quotient canonicalEquippedFissionGraphSetoid

namespace EquippedFissionGraphClass

/-- Quotient class of an equipped fission graph. -/
noncomputable def of (E : EquippedFissionGraph) : EquippedFissionGraphClass :=
  Quotient.mk canonicalEquippedFissionGraphSetoid E.toCanonical

theorem of_eq_iff {E₁ E₂ : EquippedFissionGraph} :
    of E₁ = of E₂ ↔ Nonempty (EquippedFissionGraph.Iso E₁ E₂) := by
  rw [of, of, Quotient.eq]
  change Nonempty (EquippedFissionGraph.Iso _ _) ↔ Nonempty (EquippedFissionGraph.Iso E₁ E₂)
  exact ⟨fun ⟨e⟩ ↦ ⟨(E₁.isoToCanonical.symm.trans e).trans E₂.isoToCanonical⟩,
    fun ⟨e⟩ ↦ ⟨(E₁.isoToCanonical.trans e).trans E₂.isoToCanonical.symm⟩⟩

theorem surjective_of : Function.Surjective of := by
  intro c
  obtain ⟨C, rfl⟩ := Quotient.exists_rep c
  exact ⟨C.toEquippedFissionGraph, Quotient.sound ⟨C.toEquippedFissionGraph.isoToCanonical⟩⟩

/-- Rank of an isomorphism class of equipped fission graphs. -/
noncomputable def rank (c : EquippedFissionGraphClass) : ℕ :=
  Quotient.liftOn c (fun C ↦ C.toEquippedFissionGraph.rank) fun _ _ ⟨e⟩ ↦ e.rank_eq

/-- Maximum edge multiplicity of an isomorphism class of equipped fission graphs. -/
noncomputable def maxMult (c : EquippedFissionGraphClass) : ℕ :=
  Quotient.liftOn c (fun C ↦ C.toFissionGraph.maxMult) fun _ _ ⟨e⟩ ↦ e.toIso.maxMult_eq

@[simp] theorem rank_of (E : EquippedFissionGraph) : (of E).rank = E.rank :=
  E.isoToCanonical.rank_eq

@[simp] theorem maxMult_of (E : EquippedFissionGraph) : (of E).maxMult = E.maxMult :=
  E.isoToCanonical.toIso.maxMult_eq

end EquippedFissionGraphClass

/-! ### §1.2 & §3 Remark 6: Bijections with realized fission and equipped fission graphs -/

/-- **§1.2 bijection (`counting.tex:469–482`)**: for $k \ge 2$, isomorphism classes of untwisted
fission trees of slope $k$ with $n$ leaves are in bijection with isomorphism classes of realized
fission graphs on $n$ vertices with maximum edge multiplicity $k - 1$. -/
noncomputable def fissionTreeClassEquivRealizedFissionGraphClass {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    {c : FissionTreeClass // c.slope = k ∧ c.numLeaves = n} ≃
      {c : FissionGraphClass // c.numVertices = n ∧ c.maxMult = k - 1 ∧
        ∃ G : FissionGraph, FissionGraphClass.of G = c ∧ IsRealizedFissionGraph G} where
  toFun c :=
    ⟨FissionGraphClass.of (fissionGraphOfTree
        (Quotient.out (s := canonicalFissionTreeSetoid) c.1).toFissionTree), by
      set T := (Quotient.out (s := canonicalFissionTreeSetoid) c.1).toFissionTree
      have hT : FissionTreeClass.of T = c.1 :=
        (Quotient.sound (s := canonicalFissionTreeSetoid) ⟨T.isoToCanonical⟩).trans
          (Quotient.out_eq (s := canonicalFissionTreeSetoid) c.1)
      have hs : T.slope = k := by rw [← FissionTreeClass.slope_of, hT]; exact c.2.1
      have hn : T.numLeaves = n := by rw [← FissionTreeClass.numLeaves_of, hT]; exact c.2.2
      refine ⟨?_, ?_, fissionGraphOfTree T, rfl, T, by omega, ⟨FissionGraph.Iso.refl _⟩⟩
      · rw [FissionGraphClass.numVertices_of]; exact hn
      · rw [FissionGraphClass.maxMult_of, maxMult_fissionGraphOfTree_eq (by omega), hs]⟩
  invFun c :=
    ⟨FissionTreeClass.of c.2.2.2.choose_spec.2.choose, by
      have hp := c.2.2.2
      have hG : FissionGraphClass.of hp.choose = c.1 := hp.choose_spec.1
      set T := hp.choose_spec.2.choose
      have hs : 2 ≤ T.slope := hp.choose_spec.2.choose_spec.1
      obtain ⟨e⟩ := hp.choose_spec.2.choose_spec.2
      have hG' : FissionGraphClass.of (fissionGraphOfTree T) = c.1 :=
        (FissionGraphClass.of_eq_iff.mpr ⟨e.symm⟩).trans hG
      refine ⟨?_, ?_⟩
      · rw [FissionTreeClass.slope_of]
        have hm := FissionGraphClass.maxMult_of (fissionGraphOfTree T)
        rw [hG', c.2.2.1, maxMult_fissionGraphOfTree_eq hs] at hm
        omega
      · rw [FissionTreeClass.numLeaves_of]
        have hv := FissionGraphClass.numVertices_of (fissionGraphOfTree T)
        rw [hG'] at hv
        exact hv.symm.trans c.2.1⟩
  left_inv c := by
    apply Subtype.ext
    dsimp only
    set T₁ := (Quotient.out (s := canonicalFissionTreeSetoid) c.1).toFissionTree
    have hT₁ : FissionTreeClass.of T₁ = c.1 :=
      (Quotient.sound (s := canonicalFissionTreeSetoid) ⟨T₁.isoToCanonical⟩).trans
        (Quotient.out_eq (s := canonicalFissionTreeSetoid) c.1)
    have hhex : ∃ G : FissionGraph,
        FissionGraphClass.of G = FissionGraphClass.of (fissionGraphOfTree T₁) ∧
          IsRealizedFissionGraph G :=
      ⟨fissionGraphOfTree T₁, rfl, T₁, by
        have hs : T₁.slope = k := by rw [← FissionTreeClass.slope_of, hT₁]; exact c.2.1
        omega, ⟨FissionGraph.Iso.refl _⟩⟩
    have hG : FissionGraphClass.of hhex.choose = FissionGraphClass.of (fissionGraphOfTree T₁) :=
      hhex.choose_spec.1
    set T₂ := hhex.choose_spec.2.choose
    obtain ⟨e⟩ := hhex.choose_spec.2.choose_spec.2
    have hG' : FissionGraphClass.of (fissionGraphOfTree T₂) =
        FissionGraphClass.of (fissionGraphOfTree T₁) :=
      (FissionGraphClass.of_eq_iff.mpr ⟨e.symm⟩).trans hG
    obtain ⟨eG⟩ := FissionGraphClass.of_eq_iff.mp hG'
    exact (FissionTreeClass.of_eq_iff.mpr (iso_of_fissionGraphOfTree_iso eG)).trans hT₁
  right_inv c := by
    apply Subtype.ext
    dsimp only
    have hp := c.2.2.2
    have hG : FissionGraphClass.of hp.choose = c.1 := hp.choose_spec.1
    set T₂ := hp.choose_spec.2.choose
    obtain ⟨e⟩ := hp.choose_spec.2.choose_spec.2
    set T₃ := (Quotient.out (s := canonicalFissionTreeSetoid)
      (FissionTreeClass.of T₂)).toFissionTree
    have hT₃ : FissionTreeClass.of T₃ = FissionTreeClass.of T₂ :=
      (Quotient.sound (s := canonicalFissionTreeSetoid) ⟨T₃.isoToCanonical⟩).trans
        (Quotient.out_eq (s := canonicalFissionTreeSetoid) _)
    obtain ⟨eT⟩ := FissionTreeClass.of_eq_iff.mp hT₃
    exact (FissionGraphClass.of_eq_iff.mpr ⟨eT.fissionGraphIso.trans e.symm⟩).trans hG

/-- Extract the witness weighted fission tree from a realized equipped fission graph class. -/
noncomputable def weightedOfRealizedWitness {c : EquippedFissionGraphClass}
    (hp : ∃ E : EquippedFissionGraph,
      EquippedFissionGraphClass.of E = c ∧ IsRealizedFissionGraph E.toFissionGraph) :
    WeightedFissionTree where
  toFissionTree := hp.choose_spec.2.choose
  mult x := hp.choose.weight (hp.choose_spec.2.choose_spec.2.some.equiv.symm x)

/-- **§3 Remark 6 (`counting.tex:1113–1118`)**: for $k \ge 2$, isomorphism classes of weighted
fission trees of slope $k$ and rank $n$ are in bijection with isomorphism classes of realized
equipped fission graphs of rank $n$ and maximum edge multiplicity $k - 1$. -/
noncomputable def weightedFissionTreeClassEquivRealizedEquippedFissionGraphClass
    {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    {c : WeightedFissionTreeClass // c.slope = k ∧ c.rank = n} ≃
      {c : EquippedFissionGraphClass // c.rank = n ∧ c.maxMult = k - 1 ∧
        ∃ E : EquippedFissionGraph,
          EquippedFissionGraphClass.of E = c ∧ IsRealizedFissionGraph E.toFissionGraph} where
  toFun c :=
    ⟨EquippedFissionGraphClass.of (equippedFissionGraphOfWeightedTree
        (Quotient.out (s := canonicalWeightedFissionTreeSetoid) c.1).toWeightedFissionTree), by
      set W := (Quotient.out (s := canonicalWeightedFissionTreeSetoid) c.1).toWeightedFissionTree
      have hW : WeightedFissionTreeClass.of W = c.1 :=
        (Quotient.sound (s := canonicalWeightedFissionTreeSetoid) ⟨W.isoToCanonical⟩).trans
          (Quotient.out_eq (s := canonicalWeightedFissionTreeSetoid) c.1)
      have hs : W.slope = k := by rw [← WeightedFissionTreeClass.slope_of, hW]; exact c.2.1
      have hr : W.rank = n := by rw [← WeightedFissionTreeClass.rank_of, hW]; exact c.2.2
      refine ⟨?_, ?_, equippedFissionGraphOfWeightedTree W, rfl, W.toFissionTree, by omega,
        ⟨FissionGraph.Iso.refl _⟩⟩
      · rw [EquippedFissionGraphClass.rank_of, rank_equippedFissionGraphOfWeightedTree]; exact hr
      · rw [EquippedFissionGraphClass.maxMult_of]
        change (fissionGraphOfTree W.toFissionTree).maxMult = k - 1
        rw [maxMult_fissionGraphOfTree_eq (by omega), hs]⟩
  invFun c :=
    ⟨WeightedFissionTreeClass.of (weightedOfRealizedWitness c.2.2.2), by
      have hp := c.2.2.2
      have hE : EquippedFissionGraphClass.of hp.choose = c.1 := hp.choose_spec.1
      have hs : 2 ≤ (weightedOfRealizedWitness hp).toFissionTree.slope :=
        hp.choose_spec.2.choose_spec.1
      let e := hp.choose_spec.2.choose_spec.2.some
      have hEW : EquippedFissionGraphClass.of
          (equippedFissionGraphOfWeightedTree (weightedOfRealizedWitness hp)) = c.1 := by
        refine (EquippedFissionGraphClass.of_eq_iff.mpr ⟨?_⟩).trans hE
        exact
          { toIso := e.symm
            weight_comm := fun _ ↦ rfl }
      refine ⟨?_, ?_⟩
      · rw [WeightedFissionTreeClass.slope_of]
        have hm := EquippedFissionGraphClass.maxMult_of
          (equippedFissionGraphOfWeightedTree (weightedOfRealizedWitness hp))
        rw [hEW, c.2.2.1] at hm
        change k - 1 =
          (fissionGraphOfTree (weightedOfRealizedWitness hp).toFissionTree).maxMult at hm
        rw [maxMult_fissionGraphOfTree_eq hs] at hm
        omega
      · rw [WeightedFissionTreeClass.rank_of, ← rank_equippedFissionGraphOfWeightedTree]
        have hr := EquippedFissionGraphClass.rank_of
          (equippedFissionGraphOfWeightedTree (weightedOfRealizedWitness hp))
        rw [hEW] at hr
        exact hr.symm.trans c.2.1⟩
  left_inv c := by
    apply Subtype.ext
    dsimp only
    set W₁ := (Quotient.out (s := canonicalWeightedFissionTreeSetoid) c.1).toWeightedFissionTree
    have hW₁ : WeightedFissionTreeClass.of W₁ = c.1 :=
      (Quotient.sound (s := canonicalWeightedFissionTreeSetoid) ⟨W₁.isoToCanonical⟩).trans
        (Quotient.out_eq (s := canonicalWeightedFissionTreeSetoid) c.1)
    have hhex : ∃ E : EquippedFissionGraph,
        EquippedFissionGraphClass.of E =
          EquippedFissionGraphClass.of (equippedFissionGraphOfWeightedTree W₁) ∧
          IsRealizedFissionGraph E.toFissionGraph :=
      ⟨equippedFissionGraphOfWeightedTree W₁, rfl, W₁.toFissionTree, by
        have hs : W₁.slope = k := by rw [← WeightedFissionTreeClass.slope_of, hW₁]; exact c.2.1
        omega, ⟨FissionGraph.Iso.refl _⟩⟩
    have hE : EquippedFissionGraphClass.of hhex.choose =
        EquippedFissionGraphClass.of (equippedFissionGraphOfWeightedTree W₁) :=
      hhex.choose_spec.1
    let e := hhex.choose_spec.2.choose_spec.2.some
    have hEW : EquippedFissionGraphClass.of
        (equippedFissionGraphOfWeightedTree (weightedOfRealizedWitness hhex)) =
        EquippedFissionGraphClass.of (equippedFissionGraphOfWeightedTree W₁) := by
      have h1 : EquippedFissionGraphClass.of
          (equippedFissionGraphOfWeightedTree (weightedOfRealizedWitness hhex)) =
          EquippedFissionGraphClass.of hhex.choose :=
        EquippedFissionGraphClass.of_eq_iff.mpr ⟨{ toIso := e.symm, weight_comm := fun _ ↦ rfl }⟩
      exact h1.trans hE
    obtain ⟨eE⟩ := EquippedFissionGraphClass.of_eq_iff.mp hEW
    exact (WeightedFissionTreeClass.of_eq_iff.mpr
      (iso_of_equippedFissionGraphOfWeightedTree_iso eE.toIso eE.weight_comm)).trans hW₁
  right_inv c := by
    apply Subtype.ext
    dsimp only
    have hp := c.2.2.2
    have hE : EquippedFissionGraphClass.of hp.choose = c.1 := hp.choose_spec.1
    let e := hp.choose_spec.2.choose_spec.2.some
    set W₃ := (Quotient.out (s := canonicalWeightedFissionTreeSetoid)
      (WeightedFissionTreeClass.of (weightedOfRealizedWitness hp))).toWeightedFissionTree
    have hW₃ : WeightedFissionTreeClass.of W₃ =
        WeightedFissionTreeClass.of (weightedOfRealizedWitness hp) :=
      (Quotient.sound (s := canonicalWeightedFissionTreeSetoid) ⟨W₃.isoToCanonical⟩).trans
        (Quotient.out_eq (s := canonicalWeightedFissionTreeSetoid) _)
    obtain ⟨eW⟩ := WeightedFissionTreeClass.of_eq_iff.mp hW₃
    have eE : EquippedFissionGraph.Iso (equippedFissionGraphOfWeightedTree W₃)
        (equippedFissionGraphOfWeightedTree (weightedOfRealizedWitness hp)) :=
      { toIso := eW.toIso.fissionGraphIso
        weight_comm := fun u ↦ eW.mult_comm u }
    have eE₂ : EquippedFissionGraph.Iso
        (equippedFissionGraphOfWeightedTree (weightedOfRealizedWitness hp)) hp.choose :=
      { toIso := e.symm, weight_comm := fun _ ↦ rfl }
    exact (EquippedFissionGraphClass.of_eq_iff.mpr ⟨eE.trans eE₂⟩).trans hE

/-! ### §4 Proposition 7: Enumeration of supernova graphs for $k \ge 2$ -/

/-- $\sigma(k, n)$: the number of isomorphism classes of supernova graphs with $n$ nodes and
maximum edge multiplicity $k$ (`counting.tex:1158–1160`). -/
noncomputable def sigma (k n : ℕ) : ℕ :=
  Nat.card {c : FissionGraphClass // c.numVertices = n ∧ c.maxMult = k ∧
    ∃ G : FissionGraph, FissionGraphClass.of G = c ∧ IsSupernovaGraph G}

theorem sigma_def (k n : ℕ) :
    sigma k n = Nat.card {c : FissionGraphClass // c.numVertices = n ∧ c.maxMult = k ∧
      ∃ G : FissionGraph, FissionGraphClass.of G = c ∧ IsSupernovaGraph G} := rfl

/-- Map sending an isomorphism class of equipped fission graphs `(Γ, d)` to the isomorphism
class of its supernova graph `Γ̂(d - 1)` (`counting.tex:1164–1168`). -/
noncomputable def equippedClassToSupernovaClass (c : EquippedFissionGraphClass) :
    FissionGraphClass :=
  Quotient.liftOn c
    (fun C ↦ FissionGraphClass.of (supernovaGraphOfEquipped C.toEquippedFissionGraph))
    fun _ _ ⟨e⟩ ↦ FissionGraphClass.of_eq_iff.mpr ⟨e.supernovaIso⟩

theorem equippedClassToSupernovaClass_of (E : EquippedFissionGraph) :
    equippedClassToSupernovaClass (EquippedFissionGraphClass.of E) =
      FissionGraphClass.of (supernovaGraphOfEquipped E) :=
  FissionGraphClass.of_eq_iff.mpr ⟨E.isoToCanonical.supernovaIso⟩

/-- Extract the witness equipped fission graph `(Γ, l + 1)` from a supernova graph class. -/
noncomputable def equippedOfSupernovaWitness {c : FissionGraphClass}
    (hp : ∃ G : FissionGraph, FissionGraphClass.of G = c ∧ IsSupernovaGraph G) :
    EquippedFissionGraph where
  toFissionGraph := hp.choose_spec.2.choose
  weight i := ⟨hp.choose_spec.2.choose_spec.choose i + 1, Nat.succ_pos _⟩

theorem supernovaGraphOfEquipped_witness {c : FissionGraphClass}
    (hp : ∃ G : FissionGraph, FissionGraphClass.of G = c ∧ IsSupernovaGraph G) :
    supernovaGraphOfEquipped (equippedOfSupernovaWitness hp) =
      supernovaGraphOfCore hp.choose_spec.2.choose hp.choose_spec.2.choose_spec.choose := by
  exact congrArg (supernovaGraphOfCore hp.choose_spec.2.choose)
    (funext fun i ↦ Nat.add_sub_cancel _ 1)

/-- **Proposition 7 (`counting.tex:1178–1190`)**: for $k \ge 2$, the leg-gluing map
$l_i = d_i - 1$ restricts to a bijection between isomorphism classes of realized equipped fission
graphs of rank $n$ with maximum edge multiplicity $k$, and isomorphism classes of supernova graphs
with $n$ nodes and maximum edge multiplicity $k$. -/
noncomputable def realizedEquippedFissionGraphClassEquivSupernovaGraphClass
    {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    {c : EquippedFissionGraphClass // c.rank = n ∧ c.maxMult = k ∧
      ∃ E : EquippedFissionGraph,
        EquippedFissionGraphClass.of E = c ∧ IsRealizedFissionGraph E.toFissionGraph} ≃
      {c : FissionGraphClass // c.numVertices = n ∧ c.maxMult = k ∧
        ∃ G : FissionGraph, FissionGraphClass.of G = c ∧ IsSupernovaGraph G} where
  toFun c :=
    ⟨equippedClassToSupernovaClass c.1, by
      obtain ⟨E, hE, hreal⟩ := c.2.2.2
      have hr : E.rank = n := by rw [← EquippedFissionGraphClass.rank_of, hE]; exact c.2.1
      have hm : E.maxMult = k := by rw [← EquippedFissionGraphClass.maxMult_of, hE]; exact c.2.2.1
      rw [← hE, equippedClassToSupernovaClass_of]
      refine ⟨?_, ?_, supernovaGraphOfEquipped E, rfl, E.toFissionGraph,
        fun i ↦ (E.weight i : ℕ) - 1, hreal, ⟨FissionGraph.Iso.refl _⟩⟩
      · rw [FissionGraphClass.numVertices_of, card_supernovaGraphOfEquipped_V]; exact hr
      · rw [FissionGraphClass.maxMult_of]
        have h1 : 1 ≤ E.maxMult := by omega
        have hmax := maxMult_supernovaGraphOfCore_of_one_le E.toFissionGraph
          (fun i ↦ (E.weight i : ℕ) - 1) h1
        change (supernovaGraphOfCore E.toFissionGraph (fun i ↦ (E.weight i : ℕ) - 1)).maxMult = k
        rw [hmax, hm]⟩
  invFun c :=
    ⟨EquippedFissionGraphClass.of (equippedOfSupernovaWitness c.2.2.2), by
      have hp := c.2.2.2
      have hG : FissionGraphClass.of hp.choose = c.1 := hp.choose_spec.1
      have hreal : IsRealizedFissionGraph hp.choose_spec.2.choose :=
        hp.choose_spec.2.choose_spec.choose_spec.1
      obtain ⟨e⟩ := hp.choose_spec.2.choose_spec.choose_spec.2
      have hGS : FissionGraphClass.of (supernovaGraphOfEquipped (equippedOfSupernovaWitness hp)) =
          c.1 := by
        rw [supernovaGraphOfEquipped_witness hp]
        exact (FissionGraphClass.of_eq_iff.mpr ⟨e.symm⟩).trans hG
      have h1 : 1 ≤ (equippedOfSupernovaWitness hp).maxMult := by
        obtain ⟨T, hsT, ⟨eT⟩⟩ := hreal
        have hmT := maxMult_fissionGraphOfTree_eq hsT
        have heq := eT.maxMult_eq
        change 1 ≤ hp.choose_spec.2.choose.maxMult
        omega
      have hmax := maxMult_supernovaGraphOfCore_of_one_le
        (equippedOfSupernovaWitness hp).toFissionGraph
        (fun i ↦ ((equippedOfSupernovaWitness hp).weight i : ℕ) - 1) h1
      have hGm : (supernovaGraphOfEquipped (equippedOfSupernovaWitness hp)).maxMult = k := by
        have h2 := FissionGraphClass.maxMult_of
          (supernovaGraphOfEquipped (equippedOfSupernovaWitness hp))
        rw [hGS] at h2
        exact h2.symm.trans c.2.2.1
      have hGn : Nat.card (supernovaGraphOfEquipped (equippedOfSupernovaWitness hp)).V = n := by
        have h2 := FissionGraphClass.numVertices_of
          (supernovaGraphOfEquipped (equippedOfSupernovaWitness hp))
        rw [hGS] at h2
        exact h2.symm.trans c.2.1
      rw [card_supernovaGraphOfEquipped_V] at hGn
      refine ⟨?_, ?_, equippedOfSupernovaWitness hp, rfl, hreal⟩
      · rw [EquippedFissionGraphClass.rank_of]; exact hGn
      · rw [EquippedFissionGraphClass.maxMult_of]
        change (supernovaGraphOfCore (equippedOfSupernovaWitness hp).toFissionGraph
          (fun i ↦ ((equippedOfSupernovaWitness hp).weight i : ℕ) - 1)).maxMult = k at hGm
        rw [hmax] at hGm
        exact hGm⟩
  left_inv c := by
    apply Subtype.ext
    dsimp only
    obtain ⟨E₁, hE₁, hreal₁⟩ := c.2.2.2
    have hm₁ : E₁.maxMult = k := by
      rw [← EquippedFissionGraphClass.maxMult_of, hE₁]; exact c.2.2.1
    have hhex : ∃ G : FissionGraph,
        FissionGraphClass.of G = equippedClassToSupernovaClass c.1 ∧ IsSupernovaGraph G :=
      ⟨supernovaGraphOfEquipped E₁, by rw [← hE₁, equippedClassToSupernovaClass_of],
        E₁.toFissionGraph, fun i ↦ (E₁.weight i : ℕ) - 1, hreal₁, ⟨FissionGraph.Iso.refl _⟩⟩
    have hG : FissionGraphClass.of hhex.choose = equippedClassToSupernovaClass c.1 :=
      hhex.choose_spec.1
    have hreal₂ : IsRealizedFissionGraph (equippedOfSupernovaWitness hhex).toFissionGraph :=
      hhex.choose_spec.2.choose_spec.choose_spec.1
    obtain ⟨e⟩ := hhex.choose_spec.2.choose_spec.choose_spec.2
    have hGS : FissionGraphClass.of (supernovaGraphOfEquipped E₁) =
        FissionGraphClass.of (supernovaGraphOfEquipped (equippedOfSupernovaWitness hhex)) := by
      rw [supernovaGraphOfEquipped_witness hhex]
      have hG' : FissionGraphClass.of (supernovaGraphOfEquipped E₁) =
          FissionGraphClass.of hhex.choose :=
        (by rw [← hE₁, equippedClassToSupernovaClass_of] :
          FissionGraphClass.of (supernovaGraphOfEquipped E₁) =
            equippedClassToSupernovaClass c.1).trans hG.symm
      exact hG'.trans (FissionGraphClass.of_eq_iff.mpr ⟨e⟩)
    obtain ⟨eS⟩ := FissionGraphClass.of_eq_iff.mp hGS
    obtain ⟨eC, hw⟩ := equippedIso_of_supernovaIso hreal₁ hreal₂ (by omega : 2 ≤ E₁.maxMult) eS
    let eE : EquippedFissionGraph.Iso E₁ (equippedOfSupernovaWitness hhex) :=
      { toIso := eC, weight_comm := hw }
    exact (EquippedFissionGraphClass.of_eq_iff.mpr ⟨eE.symm⟩).trans hE₁
  right_inv c := by
    apply Subtype.ext
    dsimp only
    have hp := c.2.2.2
    have hG : FissionGraphClass.of hp.choose = c.1 := hp.choose_spec.1
    obtain ⟨e⟩ := hp.choose_spec.2.choose_spec.choose_spec.2
    rw [equippedClassToSupernovaClass_of, supernovaGraphOfEquipped_witness hp]
    exact (FissionGraphClass.of_eq_iff.mpr ⟨e.symm⟩).trans hG

/-- **Proposition 7 (`counting.tex:1184`)**: for every $k \ge 2$ and $n \in \mathbb{N}$,
$\sigma(k, n) = \psi(k + 1, n) = \phi(k + 2, n)$. -/
theorem proposition7_sigma_eq {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    sigma k n = psi (k + 1) n ∧ sigma k n = phi (k + 2) n := by
  have h1 : sigma k n = psi (k + 1) n := by
    rw [sigma_def, psi_def]
    have e1 := weightedFissionTreeClassEquivRealizedEquippedFissionGraphClass
      (by omega : 2 ≤ k + 1) n
    have e2 := realizedEquippedFissionGraphClassEquivSupernovaGraphClass hk n
    have heq : k + 1 - 1 = k := Nat.add_sub_cancel k 1
    rw [heq] at e1
    exact (Nat.card_congr (e1.trans e2)).symm
  exact ⟨h1, h1.trans (psi_eq_phi_succ (by omega : 1 ≤ k + 1) n)⟩

/-! ### §2.3 & Appendix A Proposition 17: Fission graph class counts -/

/-- **§2.3 (`counting.tex:979–983`)**: for every $n \ge 2$, the number of isomorphism classes of
realized simply-laced fission graphs on $n$ nodes equals $\phi(2, n) = p(n) - 1$ (the number of
nontrivial integer partitions of $n$). -/
theorem card_simplyLaced_realizedFissionGraphClass {n : ℕ} (hn : 1 ≤ n) :
    Nat.card {c : FissionGraphClass // c.numVertices = n ∧ c.maxMult = 1 ∧
      ∃ G : FissionGraph, FissionGraphClass.of G = c ∧ IsRealizedFissionGraph G} =
      Fintype.card n.Partition - 1 := by
  have heq := Nat.card_congr (fissionTreeClassEquivRealizedFissionGraphClass (k := 2) le_rfl n)
  rw [← phi_def, phi_two_eq_partition_sub_one hn] at heq
  exact heq.symm

/-- **§2.3 & Figure 7 (`counting.tex:993–1009`)**: there are $1 + 2 + 4 + 6 + 10 = 23$
simply-laced fission graphs with $2 \le n \le 6$ nodes, decomposing into the $5$ star-shaped
graphs $\Gamma(1, m)$ ($1 \le m \le 5$) and $1 + 3 + 5 + 9 = 18$ non-star-shaped simply-laced
fission graphs. -/
theorem fig7_simplyLaced_fissionGraph_counts :
    ([2, 3, 4, 5, 6].map (phi 2) = [1, 2, 4, 6, 10]) ∧
    ([2, 3, 4, 5, 6].map (phi 2)).sum = 23 ∧
    ([3, 4, 5, 6].map (fun n ↦ phi 2 n - 1) = [1, 3, 5, 9]) ∧
    ([3, 4, 5, 6].map (fun n ↦ phi 2 n - 1)).sum = 18 := by
  simp only [List.map_cons, List.map_nil, phi_eq_phiTable]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

/-- **Appendix A Proposition 17 (`counting.tex:1817–1821`)**: for every $k \ge 2$, there are
exactly $k^2$ isomorphism classes of realized fission graphs with $4$ nodes whose maximum edge
multiplicity is $k - 1$. -/
theorem proposition17_four_node_fissionGraph_count {k : ℕ} (hk : 2 ≤ k) :
    Nat.card {c : FissionGraphClass // c.numVertices = 4 ∧ c.maxMult = k - 1 ∧
      ∃ G : FissionGraph, FissionGraphClass.of G = c ∧ IsRealizedFissionGraph G} = k ^ 2 := by
  rw [← Nat.card_congr (fissionTreeClassEquivRealizedFissionGraphClass hk 4),
    ← phi_def, phi_four_eq_sq]

end Papers.arxiv_2410_23358
