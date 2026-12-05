module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Willem Conradie, Krishna Manoorkar,
   Alessandra Palmigiano, Mattia Panettiere, "Modal reduction principles: a parametric shift to
   graphs", arXiv:2403.14026, https://arxiv.org/abs/2403.14026. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_14026.InductiveMRP

/-!
# Relational Compositions and the Languages $\mathsf{GRel}$ and $\mathsf{KRel}$

Section 5 (`\label{sec: composing crisp}`, lines 1701–2024) and the syntactic term-to-relation maps
of Sections 6.1–6.2 (`\label{def:graph-based rels associated with terms}`, lines 2036–2065 and
2181–2208) of Conradie,
Manoorkar, Palmigiano, and Panettiere, *"Modal reduction principles: a parametric shift to graphs"*
(`arXiv:2403.14026v1`).

## Main declarations

- `ReflexiveGraph.compDia`, `ReflexiveGraph.compBox`, `compAst`, `ReflexiveGraph.DiaCompatibleRel`,
  `ReflexiveGraph.BoxCompatibleRel`: $E$-mediated and heterogeneous relational compositions and
  compatible relation monoids.
- `GraphRelationAlgebra`, `KripkeRelationAlgebra`, `GRelTerm`, `KRelTerm`, `GRelTerm.toKRel`,
  `grelOfDiaWord`, `grelOfBoxWord`, `grelOfChi`, `grelOfZeta`, `krelOfDiaWord`, `krelOfBoxWord`,
  `krelOfChi`, `krelOfZeta`: relation algebras, relational term languages, translation $\tau$, and
  syntactic word-to-relation maps.

## Source correspondence

- `MRP_graph.tex`, §5.1: `ReflexiveGraph.compDia`, `ReflexiveGraph.compBox`,
  `compAst`, `ReflexiveGraph.discrete_compDia`, `ReflexiveGraph.discrete_compBox`,
  `ReflexiveGraph.IsDiaCompatible.compDia_converseEdge`,
  `ReflexiveGraph.IsBoxCompatible.compBox_edge`, `ReflexiveGraph.relSqLower_compDia`,
  `ReflexiveGraph.IsDiaCompatible.compDia`, `ReflexiveGraph.compDia_assoc`,
  `ReflexiveGraph.DiaCompatibleRel`, `ReflexiveGraph.BoxCompatibleRel`, `compAst_not_assoc_fin2`.
- `MRP_graph.tex`, §5.2:
  `GraphRelationAlgebra`, `KripkeRelationAlgebra`, `KRelTerm`, `GRelTerm`, `GRelTerm.toKRel`,
  `GRelTerm.eval_ofKripkeLFrame`, `GRelTerm.modelsGRelLe_ofKripkeLFrame_iff`.
- `MRP_graph.tex`, §6.1–§6.2: `grelOfDiaWord`, `grelOfBoxWord`,
  `grelOfChi`, `grelOfZeta`, `krelOfDiaWord`, `krelOfBoxWord`, `krelOfChi`, `krelOfZeta`.

## Formalization Notes

- In `MRP_graph.tex` (`arXiv:2403.14026v1`,
  item 2, lines 1741 and 1750–1758), $E$-compatibility of $R$ alone yields left-polar singleton
  Galois stability (`IsDiaCompatible.cl01_relSqLower_compDia_singleton`,
  `IsDiaCompatible.cl01_relSqLower_compAst_singleton`,
  `IsBoxCompatible.cl10_relSqLower_compBox_singleton`,
  `IsBoxCompatible.cl10_relSqLower_compAst_singleton`), whereas full two-sided $E$-compatibility
  fails on `pentagonGraph` for `compAst E E` (`not_isBoxCompatible_compAst_pentagonEdge`,
  `not_isDiaCompatible_compAst_pentagonEdge`) and `compDia D T`
  (`not_forall_isDiaCompatible_compDia_pentagon`); two-sided compatibility holds when both $R$ and
  $T$ are compatible (`IsDiaCompatible.compDia`, `IsBoxCompatible.compBox`).
-/

@[expose] public section

namespace Papers.arxiv_2403_14026
open Set

/-! ### 1. Relational compositions on reflexive graphs and sets -/

/-- Heterogeneous/pseudo relational composition $R \ast T$ on `W`. -/
def compAst {W : Type*} (R T : SetRel W W) : SetRel W W :=
  {p : W × W | p.1 ∉ ReflexiveGraph.relSqLower R (ReflexiveGraph.relSqLower T {p.2})}
lemma compAst_def {W : Type*} (R T : SetRel W W) : compAst R T =
    {p : W × W | p.1 ∉ ReflexiveGraph.relSqLower R (ReflexiveGraph.relSqLower T {p.2})} := rfl
@[simp] lemma mem_compAst_iff {W : Type*} {R T : SetRel W W} {a x : W} :
    (a, x) ∈ compAst R T ↔
      a ∉ ReflexiveGraph.relSqLower R (ReflexiveGraph.relSqLower T {x}) := Iff.rfl
/-- Singleton lower-polar identity $(R \ast T)^{[0]}[\{x\}] = R^{[0]}[T^{[0]}[\{x\}]]$. -/
@[simp] theorem relSqLower_compAst_singleton {W : Type*} (R T : SetRel W W) (x : W) :
    ReflexiveGraph.relSqLower (compAst R T) {x} =
      ReflexiveGraph.relSqLower R (ReflexiveGraph.relSqLower T {x}) := by ext a; simp

namespace ReflexiveGraph
section Compositions
variable {Z S : Type*} (G : ReflexiveGraph Z)

/-- Diamond $E$-mediated composition $R \;;_\Diamond\; T$ on a reflexive graph $\mathbb{G}$. -/
def compDia (R T : SetRel Z Z) : SetRel Z Z :=
  {p : Z × Z | p.1 ∉ relSqLower R (G.downPolar (relSqLower T {p.2}))}
/-- Box $E$-mediated composition $R \;;_\Box\; T$ on a reflexive graph $\mathbb{G}$. -/
def compBox (R T : SetRel Z Z) : SetRel Z Z :=
  {p : Z × Z | p.1 ∉ relSqLower R (G.upPolar (relSqLower T {p.2}))}
lemma compDia_def (R T : SetRel Z Z) :
    G.compDia R T = {p : Z × Z | p.1 ∉ relSqLower R (G.downPolar (relSqLower T {p.2}))} := rfl
lemma compBox_def (R T : SetRel Z Z) :
    G.compBox R T = {p : Z × Z | p.1 ∉ relSqLower R (G.upPolar (relSqLower T {p.2}))} := rfl
@[simp] lemma mem_compDia_iff {R T : SetRel Z Z} {x a : Z} :
    (x, a) ∈ G.compDia R T ↔ x ∉ relSqLower R (G.downPolar (relSqLower T {a})) := Iff.rfl
@[simp] lemma mem_compBox_iff {R T : SetRel Z Z} {a x : Z} :
    (a, x) ∈ G.compBox R T ↔ a ∉ relSqLower R (G.upPolar (relSqLower T {x})) := Iff.rfl
@[simp] lemma dualGraph_compDia (R T : SetRel Z Z) : G.dualGraph.compDia R T = G.compBox R T := rfl
@[simp] lemma dualGraph_compBox (R T : SetRel Z Z) : G.dualGraph.compBox R T = G.compDia R T := rfl
@[simp] lemma dualGraph_converseEdge : G.dualGraph.converseEdge = G.edge := by ext ⟨a, x⟩; simp
lemma relSqLower_edge (Y : Set Z) : relSqLower G.edge Y = G.downPolar Y := rfl
lemma relSqLower_converseEdge (B : Set Z) : relSqLower G.converseEdge B = G.upPolar B := rfl
/-- Singleton polar law $(R \;;_\Diamond\; T)^{[0]}[\{a\}] = R^{[0]}[E^{[0]}[T^{[0]}[\{a\}]]]$. -/
@[simp] theorem relSqLower_compDia_singleton (R T : SetRel Z Z) (a : Z) :
    relSqLower (G.compDia R T) {a} = relSqLower R (G.downPolar (relSqLower T {a})) := by ext x; simp
/-- Singleton polar law $(R \;;_\Box\; T)^{[0]}[\{x\}] = R^{[0]}[E^{[1]}[T^{[0]}[\{x\}]]]$. -/
@[simp] theorem relSqLower_compBox_singleton (R T : SetRel Z Z) (x : Z) :
    relSqLower (G.compBox R T) {x} = relSqLower R (G.upPolar (relSqLower T {x})) := by ext a; simp

/-- Collapse of $\Diamond$-mediated composition on $(S, \Delta)$ to standard composition. -/
@[simp] theorem discrete_compDia (R T : SetRel S S) : (discrete S).compDia R T = R.comp T := by
  ext ⟨x, a⟩; simp only [mem_compDia_iff, discrete_downPolar, mem_relSqLower_iff, mem_compl_iff,
    mem_singleton_iff, forall_eq, SetRel.mem_comp]
  push Not; exact ⟨fun ⟨z, hzT, hxz⟩ ↦ ⟨z, hxz, hzT⟩, fun ⟨z, hxz, hzT⟩ ↦ ⟨z, hzT, hxz⟩⟩

/-- Collapse of $\Box$-mediated composition on $(S, \Delta)$ to standard composition. -/
@[simp] theorem discrete_compBox (R T : SetRel S S) : (discrete S).compBox R T = R.comp T := by
  ext ⟨a, x⟩; simp only [mem_compBox_iff, discrete_upPolar, mem_relSqLower_iff, mem_compl_iff,
    mem_singleton_iff, forall_eq, SetRel.mem_comp]
  push Not; exact ⟨fun ⟨z, hzT, haz⟩ ↦ ⟨z, haz, hzT⟩, fun ⟨z, haz, hzT⟩ ↦ ⟨z, hzT, haz⟩⟩

private lemma upPolar_iUnion {ι : Sort*} (f : ι → Set Z) :
    G.upPolar (⋃ i, f i) = ⋂ i, G.upPolar (f i) := by
  ext x; simp only [mem_upPolar_iff, mem_iUnion, mem_iInter]
  exact ⟨fun h i _ ha ↦ h ⟨i, ha⟩, fun h _ ⟨i, ha⟩ ↦ h i ha⟩
end Compositions

section Properties
variable {Z : Type*} {G : ReflexiveGraph Z} {R T U : SetRel Z Z}

/-- Right unit law $R \;;_\Diamond\; D = R$ for $\Diamond$-$E$-compatible $R$. -/
theorem IsDiaCompatible.compDia_converseEdge (hR : G.IsDiaCompatible R) :
    G.compDia R G.converseEdge = R := relSqLower_singleton_eq_iff.mp fun a ↦ by
  rw [G.relSqLower_compDia_singleton, G.relSqLower_converseEdge, ← G.cl10_def, hR.relSqLower_cl10]

/-- Left unit law $D \;;_\Diamond\; R = R$ for $\Diamond$-$E$-compatible $R$. -/
theorem IsDiaCompatible.converseEdge_compDia (hR : G.IsDiaCompatible R) :
    G.compDia G.converseEdge R = R := relSqLower_singleton_eq_iff.mp fun a ↦ by
  rw [G.relSqLower_compDia_singleton, G.relSqLower_converseEdge, ← G.cl01_def,
    hR.cl01_relSqLower_eq]

/-- Right unit law $R \;;_\Box\; E = R$ for $\Box$-$E$-compatible $R$. -/
theorem IsBoxCompatible.compBox_edge (hR : G.IsBoxCompatible R) : G.compBox R G.edge = R := by
  simpa using (show G.dualGraph.IsDiaCompatible R from hR).compDia_converseEdge

/-- Left unit law $E \;;_\Box\; R = R$ for $\Box$-$E$-compatible $R$. -/
theorem IsBoxCompatible.edge_compBox (hR : G.IsBoxCompatible R) : G.compBox G.edge R = R := by
  simpa using (show G.dualGraph.IsDiaCompatible R from hR).converseEdge_compDia

/-- Arbitrary-subset lower-polar identity $(R \;;_\Diamond\; T)^{[0]}[Y] =
R^{[0]}[E^{[0]}[T^{[0]}[Y]]]$ for $\Diamond$-$E$-compatible $R$ and $T$. -/
theorem relSqLower_compDia (hR : G.IsDiaCompatible R) (hT : G.IsDiaCompatible T) (Y : Set Z) :
    relSqLower (G.compDia R T) Y = relSqLower R (G.downPolar (relSqLower T Y)) := by
  have hY : (⋃ y : Y, ({(y : Z)} : Set Z)) = Y := by ext z; simp
  have hT_eq : relSqLower T Y = G.upPolar (⋃ y : Y, G.downPolar (relSqLower T {(y : Z)})) := by
    nth_rw 1 [← hY]; rw [relSqLower_iUnion, G.upPolar_iUnion]
    exact iInter_congr fun (y : Y) ↦ (hT.cl01_relSqLower_eq {(y : Z)}).symm.trans (G.cl01_def _)
  calc relSqLower (G.compDia R T) Y
    _ = ⋂ y : Y, relSqLower R (G.downPolar (relSqLower T {(y : Z)})) := by
      nth_rw 1 [← hY]; rw [relSqLower_iUnion]
      exact iInter_congr fun (y : Y) ↦ G.relSqLower_compDia_singleton R T y
    _ = relSqLower R (G.cl10 (⋃ y : Y, G.downPolar (relSqLower T {(y : Z)}))) := by
      rw [← relSqLower_iUnion, hR.relSqLower_cl10]
    _ = relSqLower R (G.downPolar (relSqLower T Y)) := by rw [G.cl10_def, ← hT_eq]

/-- Arbitrary-subset lower-polar identity $(R \;;_\Box\; T)^{[0]}[Y] =
R^{[0]}[E^{[1]}[T^{[0]}[Y]]]$ for $\Box$-$E$-compatible $R$ and $T$. -/
theorem relSqLower_compBox (hR : G.IsBoxCompatible R) (hT : G.IsBoxCompatible T) (Y : Set Z) :
    relSqLower (G.compBox R T) Y = relSqLower R (G.upPolar (relSqLower T Y)) :=
  G.dualGraph.relSqLower_compDia hR hT Y

lemma IsDiaCompatible.cl01_relSqLower_compDia_singleton (hR : G.IsDiaCompatible R)
    (T : SetRel Z Z) (a : Z) :
    G.cl01 (relSqLower (G.compDia R T) {a}) = relSqLower (G.compDia R T) {a} := by
  rw [G.relSqLower_compDia_singleton]; exact hR.cl01_relSqLower_eq _
lemma IsDiaCompatible.cl01_relSqLower_compAst_singleton (hR : G.IsDiaCompatible R)
    (T : SetRel Z Z) (a : Z) :
    G.cl01 (relSqLower (compAst R T) {a}) = relSqLower (compAst R T) {a} := by
  rw [relSqLower_compAst_singleton]; exact hR.cl01_relSqLower_eq _
lemma IsBoxCompatible.cl10_relSqLower_compBox_singleton (hR : G.IsBoxCompatible R)
    (T : SetRel Z Z) (x : Z) :
    G.cl10 (relSqLower (G.compBox R T) {x}) = relSqLower (G.compBox R T) {x} := by
  rw [G.relSqLower_compBox_singleton]; exact hR.cl10_relSqLower_eq _
lemma IsBoxCompatible.cl10_relSqLower_compAst_singleton (hR : G.IsBoxCompatible R)
    (T : SetRel Z Z) (x : Z) :
    G.cl10 (relSqLower (compAst R T) {x}) = relSqLower (compAst R T) {x} := by
  rw [relSqLower_compAst_singleton]; exact hR.cl10_relSqLower_eq _

/-- Closure of $\Diamond$-$E$-compatible relations under $\Diamond$-mediated composition. -/
theorem IsDiaCompatible.compDia (hR : G.IsDiaCompatible R) (hT : G.IsDiaCompatible T) :
    G.IsDiaCompatible (G.compDia R T) :=
  ⟨fun b ↦ (hR.cl01_relSqLower_compDia_singleton T b).subset,
    (G.dualGraph.cl01_relSqUpper_singleton_iff_relSqLower_cl01 (R := G.compDia R T)).mpr fun B ↦ by
      rw [G.relSqLower_compDia hR hT, G.relSqLower_compDia hR hT, G.dualGraph_cl01,
        hT.relSqLower_cl10]⟩

/-- Closure of $\Box$-$E$-compatible relations under $\Box$-mediated composition. -/
theorem IsBoxCompatible.compBox (hR : G.IsBoxCompatible R) (hT : G.IsBoxCompatible T) :
    G.IsBoxCompatible (G.compBox R T) :=
  (show G.dualGraph.IsDiaCompatible R from hR).compDia hT

/-- Associativity of $\Diamond$-mediated composition on $\Diamond$-$E$-compatible relations. -/
theorem compDia_assoc (hR : G.IsDiaCompatible R) (hT : G.IsDiaCompatible T)
    (hU : G.IsDiaCompatible U) : G.compDia R (G.compDia T U) = G.compDia (G.compDia R T) U :=
  relSqLower_singleton_eq_iff.mp fun a ↦ by
    rw [G.relSqLower_compDia hR (hT.compDia hU), G.relSqLower_compDia hT hU,
      G.relSqLower_compDia (hR.compDia hT) hU, G.relSqLower_compDia hR hT]

/-- Associativity of $\Box$-mediated composition on $\Box$-$E$-compatible relations. -/
theorem compBox_assoc (hR : G.IsBoxCompatible R) (hT : G.IsBoxCompatible T)
    (hU : G.IsBoxCompatible U) : G.compBox R (G.compBox T U) = G.compBox (G.compBox R T) U :=
  G.dualGraph.compDia_assoc hR hT hU
end Properties

section Monoids
variable {Z : Type*} (G : ReflexiveGraph Z)
/-- Subtype of $\Diamond$-$E$-compatible binary relations on a reflexive graph $\mathbb{G}$. -/
def DiaCompatibleRel : Type _ := {R : SetRel Z Z // G.IsDiaCompatible R}
/-- Subtype of $\Box$-$E$-compatible binary relations on a reflexive graph $\mathbb{G}$. -/
def BoxCompatibleRel : Type _ := {R : SetRel Z Z // G.IsBoxCompatible R}
/-- Monoid structure on $\Diamond$-$E$-compatible relations under `compDia` and `converseEdge`. -/
instance DiaCompatibleRel.instMonoid : Monoid G.DiaCompatibleRel where
  mul R T := ⟨G.compDia R.1 T.1, R.2.compDia T.2⟩
  one := ⟨G.converseEdge, G.isDiaCompatible_converseEdge⟩
  mul_assoc R T U := Subtype.ext (G.compDia_assoc R.2 T.2 U.2).symm
  one_mul R := Subtype.ext R.2.converseEdge_compDia
  mul_one R := Subtype.ext R.2.compDia_converseEdge
/-- Monoid structure on $\Box$-$E$-compatible relations under `compBox` and `edge`. -/
instance BoxCompatibleRel.instMonoid : Monoid G.BoxCompatibleRel where
  mul R T := ⟨G.compBox R.1 T.1, R.2.compBox T.2⟩
  one := ⟨G.edge, G.isBoxCompatible_edge⟩
  mul_assoc R T U := Subtype.ext (G.compBox_assoc R.2 T.2 U.2).symm
  one_mul R := Subtype.ext R.2.edge_compBox; mul_one R := Subtype.ext R.2.compBox_edge
@[simp] lemma DiaCompatibleRel.val_one : (1 : G.DiaCompatibleRel).1 = G.converseEdge := rfl
@[simp] lemma DiaCompatibleRel.val_mul (R T : G.DiaCompatibleRel) :
    (R * T : G.DiaCompatibleRel).1 = G.compDia R.1 T.1 := rfl
@[simp] lemma BoxCompatibleRel.val_one : (1 : G.BoxCompatibleRel).1 = G.edge := rfl
@[simp] lemma BoxCompatibleRel.val_mul (R T : G.BoxCompatibleRel) :
    (R * T : G.BoxCompatibleRel).1 = G.compBox R.1 T.1 := rfl
end Monoids
end ReflexiveGraph

private lemma mem_relSqUpper_compAst_pentagonEdge_zero {x : Fin 3} :
    x ∈ ReflexiveGraph.relSqUpper
      (compAst GraphBasedFrame.pentagonGraph.edge GraphBasedFrame.pentagonGraph.edge) {0} ↔
      x = 1 := by
  simp only [ReflexiveGraph.mem_relSqUpper_iff, mem_singleton_iff, forall_eq, mem_compAst_iff,
    not_not, ReflexiveGraph.mem_relSqLower_iff, GraphBasedFrame.mem_pentagonGraph_edge]
  match x with | 0 | 1 | 2 => decide

/-- On `pentagonGraph`, `compAst E E` fails $\Box$-$E$-compatibility though $E$ is compatible. -/
theorem not_isBoxCompatible_compAst_pentagonEdge :
    ¬ GraphBasedFrame.pentagonGraph.IsBoxCompatible
      (compAst GraphBasedFrame.pentagonGraph.edge GraphBasedFrame.pentagonGraph.edge) := fun h ↦ by
  let G := GraphBasedFrame.pentagonGraph
  have h0 : (0 : Fin 3) ∈ G.cl01 (ReflexiveGraph.relSqUpper (compAst G.edge G.edge) {0}) :=
    fun a ha ↦ by
      have ha1 := ha (mem_relSqUpper_compAst_pentagonEdge_zero.mpr rfl)
      simp only [G, GraphBasedFrame.mem_pentagonGraph_edge] at ha1 ⊢
      match a with | 0 | 1 | 2 => revert ha1; decide
  exact absurd (mem_relSqUpper_compAst_pentagonEdge_zero.mp (h.2 0 h0)) (by decide)
/-- On `pentagonGraph`, `compAst E E` also fails $\Diamond$-$E$-compatibility. -/
theorem not_isDiaCompatible_compAst_pentagonEdge :
    ¬ GraphBasedFrame.pentagonGraph.IsDiaCompatible
      (compAst GraphBasedFrame.pentagonGraph.edge GraphBasedFrame.pentagonGraph.edge) := fun h ↦ by
  let G := GraphBasedFrame.pentagonGraph
  have h2 : (2 : Fin 3) ∈ G.cl10 (ReflexiveGraph.relSqUpper (compAst G.edge G.edge) {0}) :=
    fun x hx ↦ by
      have hx1 := hx (mem_relSqUpper_compAst_pentagonEdge_zero.mpr rfl)
      simp only [G, GraphBasedFrame.mem_pentagonGraph_edge] at hx1 ⊢
      match x with | 0 | 1 | 2 => revert hx1; decide
  exact absurd (mem_relSqUpper_compAst_pentagonEdge_zero.mp (h.2 0 h2)) (by decide)
/-- On `pentagonGraph`, $\Diamond$-compatibility of $D$ alone does not make $D \;;_\Diamond\; T$
two-sided $\Diamond$-$E$-compatible for arbitrary $T$. -/
theorem not_forall_isDiaCompatible_compDia_pentagon :
    ¬ ∀ T : SetRel (Fin 3) (Fin 3), GraphBasedFrame.pentagonGraph.IsDiaCompatible
      (GraphBasedFrame.pentagonGraph.compDia GraphBasedFrame.pentagonGraph.converseEdge T) := by
  intro h; let G := GraphBasedFrame.pentagonGraph
  let T : SetRel (Fin 3) (Fin 3) := {p | p.2 = 2 ∧ p.1 ≠ 0}
  have h1_in : (1 : Fin 3) ∈ ReflexiveGraph.relSqUpper (G.compDia G.converseEdge T) {1} := by
    simp only [ReflexiveGraph.mem_relSqUpper_iff, mem_singleton_iff, forall_eq,
      ReflexiveGraph.mem_compDia_iff, not_not, ReflexiveGraph.mem_relSqLower_iff,
      ReflexiveGraph.mem_downPolar_iff, T]
    exact fun y hy ↦ absurd (G.edge.refl y) (hy (x := y) (by simp))
  have h2_cl : (2 : Fin 3) ∈ G.cl10 (ReflexiveGraph.relSqUpper (G.compDia G.converseEdge T) {1}) :=
    fun z hz ↦ by
      have hz1 : ((1 : Fin 3), z) ∉ G.edge := hz h1_in
      simp only [G, GraphBasedFrame.mem_pentagonGraph_edge] at hz1 ⊢
      match z with | 0 | 1 | 2 => revert hz1; decide
  have h2_notin : (2 : Fin 3) ∉ ReflexiveGraph.relSqUpper (G.compDia G.converseEdge T) {1} := by
    simp only [ReflexiveGraph.mem_relSqUpper_iff, mem_singleton_iff, forall_eq,
      ReflexiveGraph.mem_compDia_iff, not_not, ReflexiveGraph.mem_relSqLower_iff,
      ReflexiveGraph.mem_downPolar_iff, ReflexiveGraph.mem_converseEdge_iff, G,
      GraphBasedFrame.mem_pentagonGraph_edge, T]
    refine fun h2 ↦ h2 (x := 1) (fun u hu ↦ ?_) (Or.inl rfl)
    match u with | 0 | 1 | 2 => revert hu; decide
  exact h2_notin ((h T).2 1 h2_cl)

lemma compAst_univ_id_empty_right (W : Type*) :
    compAst (Set.univ : SetRel W W) (compAst SetRel.id ∅) = ∅ := by ext ⟨a, x⟩; simp
lemma compAst_univ_id_empty_left_fin2 :
    compAst (compAst (Set.univ : SetRel (Fin 2) (Fin 2)) SetRel.id) ∅ = Set.univ := by
  ext ⟨a, x⟩; simp only [mem_univ, iff_true, mem_compAst_iff, ReflexiveGraph.mem_relSqLower_iff,
    not_not]; exact fun h ↦ (h (x := (0 : Fin 2)) (by simp)) (x := (1 : Fin 2)) (by simp) trivial
/-- Non-associativity of `compAst` on `Fin 2` for `R = Set.univ`, `T = SetRel.id`, `U = ∅`,
where all relations on `discrete (Fin 2)` are both $\Diamond$-compatible and $\Box$-compatible. -/
theorem compAst_not_assoc_fin2 :
    (∀ R : SetRel (Fin 2) (Fin 2), (ReflexiveGraph.discrete (Fin 2)).IsDiaCompatible R ∧
      (ReflexiveGraph.discrete (Fin 2)).IsBoxCompatible R) ∧
      compAst (Set.univ : SetRel (Fin 2) (Fin 2)) (compAst SetRel.id ∅) ≠
        compAst (compAst Set.univ SetRel.id) ∅ := by
  refine ⟨fun R ↦ ⟨ReflexiveGraph.isDiaCompatible_discrete R,
    ReflexiveGraph.isBoxCompatible_discrete R⟩, ?_⟩
  rw [compAst_univ_id_empty_right, compAst_univ_id_empty_left_fin2]
  exact fun h ↦ Set.notMem_empty ((0 : Fin 2), (0 : Fin 2)) (h ▸ mem_univ _)

/-! ### 2. Relation algebras, $\mathsf{GRel}$, $\mathsf{KRel}$, and translation $\tau$ -/

/-- Algebra of binary relations $\mathbb{F}^\ast$ of graph-based signature on `Z`. -/
@[ext] structure GraphRelationAlgebra (Z : Type*) where
  /-- Inherent indiscernibility relation $E$. -/ e : SetRel Z Z
  /-- Converse indiscernibility relation $D$. -/ d : SetRel Z Z
  /-- Diamond relation $R_\Diamond$. -/ relDia : SetRel Z Z
  /-- Black-diamond relation $R_{\Diamondblack}$. -/ relBlackDia : SetRel Z Z
  /-- Box relation $R_\Box$. -/ relBox : SetRel Z Z
  /-- Black-box relation $R_{\blacksquare}$. -/ relBlackBox : SetRel Z Z
  /-- Binary $\Diamond$-composition operation. -/ opDia : SetRel Z Z → SetRel Z Z → SetRel Z Z
  /-- Binary $\Box$-composition operation. -/ opBox : SetRel Z Z → SetRel Z Z → SetRel Z Z
  /-- Binary $\ast$-composition operation. -/ opAst : SetRel Z Z → SetRel Z Z → SetRel Z Z

/-- Algebra of binary relations $\mathbb{X}^\ast$ of Kripke signature on `W`. -/
@[ext] structure KripkeRelationAlgebra (W : Type*) where
  /-- Identity constant $\Delta$. -/ delta : SetRel W W
  /-- Diamond relation $R_\Diamond$. -/ relDia : SetRel W W
  /-- Black-diamond relation $R_{\Diamondblack}$. -/ relBlackDia : SetRel W W
  /-- Box relation $R_\Box$. -/ relBox : SetRel W W
  /-- Black-box relation $R_{\blacksquare}$. -/ relBlackBox : SetRel W W
  /-- Standard relational composition $\circ$. -/ opComp : SetRel W W → SetRel W W → SetRel W W
  /-- Pseudo-composition $\star$. -/ opStar : SetRel W W → SetRel W W → SetRel W W

/-- Relation algebra $\mathbb{F}^\ast$ associated with a graph-based $\mathcal{L}$-frame. -/
@[simp] def GraphBasedFrame.relationAlgebra {Z : Type*}
    (F : GraphBasedFrame Z) : GraphRelationAlgebra Z :=
  ⟨F.edge, F.converseEdge, F.relDia, F.relBlackDia, F.relBox, F.relBlackBox, F.compDia, F.compBox,
    compAst⟩
/-- Relation algebra $\mathbb{X}^\ast$ associated with a Kripke $\mathcal{L}$-frame. -/
@[simp] def KripkeLFrame.relationAlgebra {W : Type*}
    (X : KripkeLFrame W) : KripkeRelationAlgebra W :=
  ⟨SetRel.id, X.relDia, X.relBlackDia, X.relBox, X.relBlackBox, SetRel.comp, compAst⟩

/-- Terms of the Kripke relational language $\mathsf{KRel}_{\mathcal{L}}$. -/
inductive KRelTerm : Type
  /-- Identity constant $\Delta$. -/ | delta : KRelTerm
  /-- Diamond constant $R_\Diamond$. -/ | relDia : KRelTerm
  /-- Black-diamond constant $R_{\Diamondblack}$. -/ | relBlackDia : KRelTerm
  /-- Box constant $R_\Box$. -/ | relBox : KRelTerm
  /-- Black-box constant $R_{\blacksquare}$. -/ | relBlackBox : KRelTerm
  /-- Relational composition $\xi_1 \circ \xi_2$. -/ | comp (ξ₁ ξ₂ : KRelTerm) : KRelTerm
  /-- Pseudo-composition $\xi_1 \star \xi_2$. -/ | star (ξ₁ ξ₂ : KRelTerm) : KRelTerm
  deriving DecidableEq, Inhabited

/-- Terms of the graph-based relational language $\mathsf{GRel}_{\mathcal{L}}$. -/
inductive GRelTerm : Type
  /-- Converse edge constant $D$. -/ | d : GRelTerm
  /-- Edge constant $E$. -/ | e : GRelTerm
  /-- Diamond constant $R_\Diamond$. -/ | relDia : GRelTerm
  /-- Black-diamond constant $R_{\Diamondblack}$. -/ | relBlackDia : GRelTerm
  /-- Box constant $R_\Box$. -/ | relBox : GRelTerm
  /-- Black-box constant $R_{\blacksquare}$. -/ | relBlackBox : GRelTerm
  /-- Diamond $E$-composition. -/ | compDia (α₁ α₂ : GRelTerm) : GRelTerm
  /-- Box $E$-composition. -/ | compBox (α₁ α₂ : GRelTerm) : GRelTerm
  /-- Heterogeneous $\ast$-composition. -/ | compAst (α₁ α₂ : GRelTerm) : GRelTerm
  deriving DecidableEq, Inhabited

/-- Interpretation $\xi^{\mathbb{X}}$ of a $\mathsf{KRel}_{\mathcal{L}}$-term on a Kripke frame. -/
@[simp] def KRelTerm.eval {W : Type*} (X : KripkeLFrame W) : KRelTerm → SetRel W W
  | .delta => SetRel.id | .relDia => X.relDia | .relBlackDia => X.relBlackDia
  | .relBox => X.relBox | .relBlackBox => X.relBlackBox
  | .comp ξ₁ ξ₂ => (ξ₁.eval X).comp (ξ₂.eval X) | .star ξ₁ ξ₂ => compAst (ξ₁.eval X) (ξ₂.eval X)
/-- Algebraic evaluation of a $\mathsf{KRel}_{\mathcal{L}}$-term in a `KripkeRelationAlgebra`. -/
@[simp] def KRelTerm.evalAlg {W : Type*} (A : KripkeRelationAlgebra W) : KRelTerm → SetRel W W
  | .delta => A.delta | .relDia => A.relDia | .relBlackDia => A.relBlackDia
  | .relBox => A.relBox | .relBlackBox => A.relBlackBox
  | .comp ξ₁ ξ₂ => A.opComp (ξ₁.evalAlg A) (ξ₂.evalAlg A)
  | .star ξ₁ ξ₂ => A.opStar (ξ₁.evalAlg A) (ξ₂.evalAlg A)
lemma KRelTerm.eval_eq_evalAlg {W : Type*} (X : KripkeLFrame W) (ξ : KRelTerm) :
    ξ.eval X = ξ.evalAlg X.relationAlgebra := by induction ξ <;> simp_all
/-- Satisfaction of $\xi_1 \subseteq \xi_2$ in a `KripkeRelationAlgebra`. -/
def KripkeRelationAlgebra.ModelsLe {W : Type*} (A : KripkeRelationAlgebra W)
    (ξ₁ ξ₂ : KRelTerm) : Prop := ξ₁.evalAlg A ⊆ ξ₂.evalAlg A
@[simp] lemma KripkeRelationAlgebra.modelsLe_iff {W : Type*} (A : KripkeRelationAlgebra W)
    (ξ₁ ξ₂ : KRelTerm) : A.ModelsLe ξ₁ ξ₂ ↔ ξ₁.evalAlg A ⊆ ξ₂.evalAlg A := Iff.rfl
/-- Satisfaction $\mathbb{X} \models \xi_1 \subseteq \xi_2$ on a Kripke $\mathcal{L}$-frame. -/
def KripkeLFrame.ModelsKRelLe {W : Type*} (X : KripkeLFrame W) (ξ₁ ξ₂ : KRelTerm) : Prop :=
  ξ₁.eval X ⊆ ξ₂.eval X
@[simp] lemma KripkeLFrame.modelsKRelLe_iff {W : Type*} (X : KripkeLFrame W) (ξ₁ ξ₂ : KRelTerm) :
    X.ModelsKRelLe ξ₁ ξ₂ ↔ ξ₁.eval X ⊆ ξ₂.eval X := Iff.rfl
lemma KripkeLFrame.modelsKRelLe_iff_relationAlgebra {W : Type*} (X : KripkeLFrame W)
    (ξ₁ ξ₂ : KRelTerm) : X.ModelsKRelLe ξ₁ ξ₂ ↔ X.relationAlgebra.ModelsLe ξ₁ ξ₂ := by
  simp only [modelsKRelLe_iff, KripkeRelationAlgebra.modelsLe_iff, ← KRelTerm.eval_eq_evalAlg]

/-- Interpretation $\alpha^{\mathbb{F}}$ of a $\mathsf{GRel}_{\mathcal{L}}$-term on a graph-based
frame. -/
@[simp] def GRelTerm.eval {Z : Type*} (F : GraphBasedFrame Z) : GRelTerm → SetRel Z Z
  | .d => F.converseEdge | .e => F.edge | .relDia => F.relDia | .relBlackDia => F.relBlackDia
  | .relBox => F.relBox | .relBlackBox => F.relBlackBox
  | .compDia α₁ α₂ => F.compDia (α₁.eval F) (α₂.eval F)
  | .compBox α₁ α₂ => F.compBox (α₁.eval F) (α₂.eval F)
  | .compAst α₁ α₂ => Papers.arxiv_2403_14026.compAst (α₁.eval F) (α₂.eval F)
/-- Algebraic evaluation of a $\mathsf{GRel}_{\mathcal{L}}$-term in a `GraphRelationAlgebra`. -/
@[simp] def GRelTerm.evalAlg {Z : Type*} (A : GraphRelationAlgebra Z) : GRelTerm → SetRel Z Z
  | .d => A.d | .e => A.e | .relDia => A.relDia | .relBlackDia => A.relBlackDia
  | .relBox => A.relBox | .relBlackBox => A.relBlackBox
  | .compDia α₁ α₂ => A.opDia (α₁.evalAlg A) (α₂.evalAlg A)
  | .compBox α₁ α₂ => A.opBox (α₁.evalAlg A) (α₂.evalAlg A)
  | .compAst α₁ α₂ => A.opAst (α₁.evalAlg A) (α₂.evalAlg A)
lemma GRelTerm.eval_eq_evalAlg {Z : Type*} (F : GraphBasedFrame Z) (α : GRelTerm) :
    α.eval F = α.evalAlg F.relationAlgebra := by induction α <;> simp_all
/-- Satisfaction of $\alpha_1 \subseteq \alpha_2$ in a `GraphRelationAlgebra`. -/
def GraphRelationAlgebra.ModelsLe {Z : Type*} (A : GraphRelationAlgebra Z)
    (α₁ α₂ : GRelTerm) : Prop := α₁.evalAlg A ⊆ α₂.evalAlg A
@[simp] lemma GraphRelationAlgebra.modelsLe_iff {Z : Type*} (A : GraphRelationAlgebra Z)
    (α₁ α₂ : GRelTerm) : A.ModelsLe α₁ α₂ ↔ α₁.evalAlg A ⊆ α₂.evalAlg A := Iff.rfl
/-- Satisfaction $\mathbb{F} \models \alpha_1 \subseteq \alpha_2$ on a graph-based
$\mathcal{L}$-frame. -/
def GraphBasedFrame.ModelsGRelLe {Z : Type*} (F : GraphBasedFrame Z) (α₁ α₂ : GRelTerm) : Prop :=
  α₁.eval F ⊆ α₂.eval F
@[simp] lemma GraphBasedFrame.modelsGRelLe_iff {Z : Type*} (F : GraphBasedFrame Z)
    (α₁ α₂ : GRelTerm) : F.ModelsGRelLe α₁ α₂ ↔ α₁.eval F ⊆ α₂.eval F := Iff.rfl
lemma GraphBasedFrame.modelsGRelLe_iff_relationAlgebra {Z : Type*} (F : GraphBasedFrame Z)
    (α₁ α₂ : GRelTerm) : F.ModelsGRelLe α₁ α₂ ↔ F.relationAlgebra.ModelsLe α₁ α₂ := by
  simp only [modelsGRelLe_iff, GraphRelationAlgebra.modelsLe_iff, ← GRelTerm.eval_eq_evalAlg]

/-- Natural translation $\tau : \mathsf{GRel}_{\mathcal{L}} \to \mathsf{KRel}_{\mathcal{L}}$. -/
@[simp] def GRelTerm.toKRel : GRelTerm → KRelTerm
  | .d | .e => .delta | .relDia => .relDia | .relBlackDia => .relBlackDia
  | .relBox => .relBox | .relBlackBox => .relBlackBox
  | .compDia α₁ α₂ | .compBox α₁ α₂ => .comp α₁.toKRel α₂.toKRel
  | .compAst α₁ α₂ => .star α₁.toKRel α₂.toKRel

/-- Semantic compatibility $\alpha^{\mathbb{F}_{\mathbb{X}}} = \tau(\alpha)^{\mathbb{X}}$ on Kripke
$\mathcal{L}$-frames. -/
theorem GRelTerm.eval_ofKripkeLFrame {W : Type*} (X : KripkeLFrame W) (α : GRelTerm) :
    α.eval (GraphBasedFrame.ofKripkeLFrame X) = α.toKRel.eval X := by induction α <;> simp_all
lemma GRelTerm.eval_ofKripke {W : Type*} (R : SetRel W W) (α : GRelTerm) :
    α.eval (GraphBasedFrame.ofKripke R) = α.toKRel.eval (.ofSingle R) := by
  have hF : GraphBasedFrame.ofKripke R = GraphBasedFrame.ofKripkeLFrame (.ofSingle R) :=
    GraphBasedFrame.ext (by simp) (by simp) (by simp)
  rw [hF, α.eval_ofKripkeLFrame]
/-- Equivalence $\mathbb{F}_{\mathbb{X}} \models \alpha_1 \subseteq \alpha_2 \iff \mathbb{X} \models
\tau(\alpha_1) \subseteq \tau(\alpha_2)$. -/
theorem GRelTerm.modelsGRelLe_ofKripkeLFrame_iff {W : Type*} (X : KripkeLFrame W)
    (α₁ α₂ : GRelTerm) : (GraphBasedFrame.ofKripkeLFrame X).ModelsGRelLe α₁ α₂ ↔
      X.ModelsKRelLe α₁.toKRel α₂.toKRel := by simp [eval_ofKripkeLFrame]
lemma GRelTerm.modelsGRelLe_ofKripke_iff {W : Type*} (R : SetRel W W) (α₁ α₂ : GRelTerm) :
    (GraphBasedFrame.ofKripke R).ModelsGRelLe α₁ α₂ ↔
      (KripkeLFrame.ofSingle R).ModelsKRelLe α₁.toKRel α₂.toKRel := by simp [eval_ofKripke]

/-! ### 3. Syntactic term-to-relation maps on unary $\mathcal{L}^*$-words -/

namespace StarModalWord
/-- Modal depth of a `StarModalWord`. -/
@[simp] def length : StarModalWord → ℕ
  | .var => 0 | .box w | .dia w | .blackBox w | .blackDia w => w.length + 1
/-- Maximal leading prefix of $\{\Diamond, \Diamondblack\}$ connectives of a `StarModalWord`. -/
@[simp] def leadDiaWord : StarModalWord → DiaWord
  | .dia w => .dia w.leadDiaWord | .blackDia w => .blackDia w.leadDiaWord
  | .var | .box _ | .blackBox _ => .var
/-- Remainder after stripping the maximal leading $\{\Diamond, \Diamondblack\}$ prefix. -/
@[simp] def afterLeadDiaWord : StarModalWord → StarModalWord
  | .dia w | .blackDia w => w.afterLeadDiaWord
  | .var => .var | .box w => .box w | .blackBox w => .blackBox w
/-- Maximal leading prefix of $\{\Box, \blacksquare\}$ connectives of a `StarModalWord`. -/
@[simp] def leadBoxWord : StarModalWord → BoxWord
  | .box w => .box w.leadBoxWord | .blackBox w => .blackBox w.leadBoxWord
  | .var | .dia _ | .blackDia _ => .var
/-- Remainder after stripping the maximal leading $\{\Box, \blacksquare\}$ prefix. -/
@[simp] def afterLeadBoxWord : StarModalWord → StarModalWord
  | .box w | .blackBox w => w.afterLeadBoxWord
  | .var => .var | .dia w => .dia w | .blackDia w => .blackDia w

lemma leadDiaWord_comp_afterLeadDiaWord (w : StarModalWord) :
    w.leadDiaWord.toStar.comp w.afterLeadDiaWord = w := by induction w <;> simp_all
lemma leadBoxWord_comp_afterLeadBoxWord (w : StarModalWord) :
    w.leadBoxWord.toStar.comp w.afterLeadBoxWord = w := by induction w <;> simp_all
lemma afterLeadDiaWord_length_le (w : StarModalWord) : w.afterLeadDiaWord.length ≤ w.length := by
  induction w <;> simp_all <;> omega
lemma afterLeadBoxWord_length_le (w : StarModalWord) : w.afterLeadBoxWord.length ≤ w.length := by
  induction w <;> simp_all <;> omega
lemma afterLeadDiaWord_sizeOf_le (w : StarModalWord) : sizeOf w.afterLeadDiaWord ≤ sizeOf w := by
  induction w <;> simp_all <;> omega
lemma afterLeadBoxWord_sizeOf_le (w : StarModalWord) : sizeOf w.afterLeadBoxWord ≤ sizeOf w := by
  induction w <;> simp_all <;> omega
lemma afterLeadDiaWord_length_lt {w : StarModalWord} (hvar : w ≠ .var)
    (hbox : ∀ u, w ≠ .box u ∧ w ≠ .blackBox u) : w.afterLeadDiaWord.length < w.length := by
  cases w with
  | var => exact absurd rfl hvar | box u => exact absurd rfl (hbox u).1
  | blackBox u => exact absurd rfl (hbox u).2
  | dia u | blackDia u => exact Nat.lt_succ_of_le u.afterLeadDiaWord_length_le
lemma afterLeadBoxWord_length_lt {w : StarModalWord} (hvar : w ≠ .var)
    (hdia : ∀ u, w ≠ .dia u ∧ w ≠ .blackDia u) : w.afterLeadBoxWord.length < w.length := by
  cases w with
  | var => exact absurd rfl hvar | dia u => exact absurd rfl (hdia u).1
  | blackDia u => exact absurd rfl (hdia u).2
  | box u | blackBox u => exact Nat.lt_succ_of_le u.afterLeadBoxWord_length_le
lemma afterLeadDiaWord_sizeOf_lt {w : StarModalWord} (hvar : w ≠ .var)
    (hbox : ∀ u, w ≠ .box u ∧ w ≠ .blackBox u) : sizeOf w.afterLeadDiaWord < sizeOf w := by
  cases w with
  | var => exact absurd rfl hvar | box u => exact absurd rfl (hbox u).1
  | blackBox u => exact absurd rfl (hbox u).2
  | dia u | blackDia u => exact Nat.lt_of_le_of_lt u.afterLeadDiaWord_sizeOf_le (by simp)
lemma afterLeadBoxWord_sizeOf_lt {w : StarModalWord} (hvar : w ≠ .var)
    (hdia : ∀ u, w ≠ .dia u ∧ w ≠ .blackDia u) : sizeOf w.afterLeadBoxWord < sizeOf w := by
  cases w with
  | var => exact absurd rfl hvar | dia u => exact absurd rfl (hdia u).1
  | blackDia u => exact absurd rfl (hdia u).2
  | box u | blackBox u => exact Nat.lt_of_le_of_lt u.afterLeadBoxWord_sizeOf_le (by simp)
lemma afterLeadDiaWord_not_dia (w u : StarModalWord) :
    w.afterLeadDiaWord ≠ .dia u ∧ w.afterLeadDiaWord ≠ .blackDia u := by induction w <;> simp_all
lemma afterLeadBoxWord_not_box (w u : StarModalWord) :
    w.afterLeadBoxWord ≠ .box u ∧ w.afterLeadBoxWord ≠ .blackBox u := by induction w <;> simp_all
@[simp] lemma leadDiaWord_diaWord_toStar (φ : DiaWord) : φ.toStar.leadDiaWord = φ := by
  induction φ <;> simp_all
@[simp] lemma afterLeadDiaWord_diaWord_toStar (φ : DiaWord) : φ.toStar.afterLeadDiaWord = .var := by
  induction φ <;> simp_all
@[simp] lemma leadBoxWord_boxWord_toStar (ψ : BoxWord) : ψ.toStar.leadBoxWord = ψ := by
  induction ψ <;> simp_all
@[simp] lemma afterLeadBoxWord_boxWord_toStar (ψ : BoxWord) : ψ.toStar.afterLeadBoxWord = .var := by
  induction ψ <;> simp_all
lemma leadDiaWord_comp_of_not_dia (φ : DiaWord) {w : StarModalWord}
    (hw : ∀ u, w ≠ .dia u ∧ w ≠ .blackDia u) : (φ.toStar.comp w).leadDiaWord = φ := by
  induction φ with | var => cases w <;> simp_all | dia _ ih | blackDia _ ih => simp [ih]
lemma afterLeadDiaWord_comp_of_not_dia (φ : DiaWord) {w : StarModalWord}
    (hw : ∀ u, w ≠ .dia u ∧ w ≠ .blackDia u) : (φ.toStar.comp w).afterLeadDiaWord = w := by
  induction φ with | var => cases w <;> simp_all | dia _ ih | blackDia _ ih => simp [ih]
lemma leadBoxWord_comp_of_not_box (ψ : BoxWord) {w : StarModalWord}
    (hw : ∀ u, w ≠ .box u ∧ w ≠ .blackBox u) : (ψ.toStar.comp w).leadBoxWord = ψ := by
  induction ψ with | var => cases w <;> simp_all | box _ ih | blackBox _ ih => simp [ih]
lemma afterLeadBoxWord_comp_of_not_box (ψ : BoxWord) {w : StarModalWord}
    (hw : ∀ u, w ≠ .box u ∧ w ≠ .blackBox u) : (ψ.toStar.comp w).afterLeadBoxWord = w := by
  induction ψ with | var => cases w <;> simp_all | box _ ih | blackBox _ ih => simp [ih]
end StarModalWord

/-- Graph-based relational term $R_\varphi \in \mathsf{GRel}_{\mathcal{L}}$ for a `DiaWord`. -/
@[simp] def grelOfDiaWord : DiaWord → GRelTerm
  | .var => .d | .dia .var => .relDia | .blackDia .var => .relBlackDia
  | .dia (.dia w) => .compDia .relDia (grelOfDiaWord (.dia w))
  | .dia (.blackDia w) => .compDia .relDia (grelOfDiaWord (.blackDia w))
  | .blackDia (.dia w) => .compDia .relBlackDia (grelOfDiaWord (.dia w))
  | .blackDia (.blackDia w) => .compDia .relBlackDia (grelOfDiaWord (.blackDia w))
/-- Graph-based relational term $R_\psi \in \mathsf{GRel}_{\mathcal{L}}$ for a `BoxWord`. -/
@[simp] def grelOfBoxWord : BoxWord → GRelTerm
  | .var => .e | .box .var => .relBox | .blackBox .var => .relBlackBox
  | .box (.box w) => .compBox .relBox (grelOfBoxWord (.box w))
  | .box (.blackBox w) => .compBox .relBox (grelOfBoxWord (.blackBox w))
  | .blackBox (.box w) => .compBox .relBlackBox (grelOfBoxWord (.box w))
  | .blackBox (.blackBox w) => .compBox .relBlackBox (grelOfBoxWord (.blackBox w))
/-- Kripke relational term $R_\varphi \in \mathsf{KRel}_{\mathcal{L}}$ for a `DiaWord`. -/
@[simp] def krelOfDiaWord : DiaWord → KRelTerm
  | .var => .delta | .dia .var => .relDia | .blackDia .var => .relBlackDia
  | .dia (.dia w) => .comp .relDia (krelOfDiaWord (.dia w))
  | .dia (.blackDia w) => .comp .relDia (krelOfDiaWord (.blackDia w))
  | .blackDia (.dia w) => .comp .relBlackDia (krelOfDiaWord (.dia w))
  | .blackDia (.blackDia w) => .comp .relBlackDia (krelOfDiaWord (.blackDia w))
/-- Kripke relational term $R_\psi \in \mathsf{KRel}_{\mathcal{L}}$ for a `BoxWord`. -/
@[simp] def krelOfBoxWord : BoxWord → KRelTerm
  | .var => .delta | .box .var => .relBox | .blackBox .var => .relBlackBox
  | .box (.box w) => .comp .relBox (krelOfBoxWord (.box w))
  | .box (.blackBox w) => .comp .relBox (krelOfBoxWord (.blackBox w))
  | .blackBox (.box w) => .comp .relBlackBox (krelOfBoxWord (.box w))
  | .blackBox (.blackBox w) => .comp .relBlackBox (krelOfBoxWord (.blackBox w))

/-- Commutation $\tau(R_\varphi) = R_\varphi$ for $\{\Diamond, \Diamondblack\}$-words. -/
@[simp] theorem toKRel_grelOfDiaWord (φ : DiaWord) :
    (grelOfDiaWord φ).toKRel = krelOfDiaWord φ := by
  induction φ with | var => rfl | dia w ih | blackDia w ih => cases w <;> simp_all
/-- Commutation $\tau(R_\psi) = R_\psi$ for $\{\Box, \blacksquare\}$-words. -/
@[simp] theorem toKRel_grelOfBoxWord (ψ : BoxWord) :
    (grelOfBoxWord ψ).toKRel = krelOfBoxWord ψ := by
  induction ψ with | var => rfl | box w ih | blackBox w ih => cases w <;> simp_all

section WordEval
variable {Z W : Type*} (F : GraphBasedFrame Z) (X : KripkeLFrame W)
lemma eval_grelOfDiaWord_dia (φ : DiaWord) :
    (grelOfDiaWord (.dia φ)).eval F = F.compDia F.relDia ((grelOfDiaWord φ).eval F) := by
  cases φ <;> first | exact F.isDiaCompatible_relDia.compDia_converseEdge.symm | rfl
lemma eval_grelOfDiaWord_blackDia (φ : DiaWord) :
    (grelOfDiaWord (.blackDia φ)).eval F = F.compDia F.relBlackDia ((grelOfDiaWord φ).eval F) := by
  cases φ <;> first | exact F.isDiaCompatible_relBlackDia.compDia_converseEdge.symm | rfl
lemma eval_grelOfBoxWord_box (ψ : BoxWord) :
    (grelOfBoxWord (.box ψ)).eval F = F.compBox F.relBox ((grelOfBoxWord ψ).eval F) := by
  cases ψ <;> first | exact F.isBoxCompatible_relBox.compBox_edge.symm | rfl
lemma eval_grelOfBoxWord_blackBox (ψ : BoxWord) :
    (grelOfBoxWord (.blackBox ψ)).eval F = F.compBox F.relBlackBox ((grelOfBoxWord ψ).eval F) := by
  cases ψ <;> first | exact F.isBoxCompatible_relBlackBox.compBox_edge.symm | rfl
lemma isDiaCompatible_eval_grelOfDiaWord (φ : DiaWord) :
    F.IsDiaCompatible ((grelOfDiaWord φ).eval F) := by
  induction φ with
  | var => exact F.isDiaCompatible_converseEdge
  | dia _ ih => rw [eval_grelOfDiaWord_dia]; exact F.isDiaCompatible_relDia.compDia ih
  | blackDia _ ih =>
    rw [eval_grelOfDiaWord_blackDia]; exact F.isDiaCompatible_relBlackDia.compDia ih
lemma isBoxCompatible_eval_grelOfBoxWord (ψ : BoxWord) :
    F.IsBoxCompatible ((grelOfBoxWord ψ).eval F) := by
  induction ψ with
  | var => exact F.isBoxCompatible_edge
  | box _ ih => rw [eval_grelOfBoxWord_box]; exact F.isBoxCompatible_relBox.compBox ih
  | blackBox _ ih =>
    rw [eval_grelOfBoxWord_blackBox]; exact F.isBoxCompatible_relBlackBox.compBox ih
lemma eval_grelOfDiaWord_comp (φ₁ φ₂ : DiaWord) : (grelOfDiaWord (φ₁.comp φ₂)).eval F =
    F.compDia ((grelOfDiaWord φ₁).eval F) ((grelOfDiaWord φ₂).eval F) := by
  induction φ₁ with
  | var => exact (isDiaCompatible_eval_grelOfDiaWord F φ₂).converseEdge_compDia.symm
  | dia w ih =>
    change (grelOfDiaWord (.dia (w.comp φ₂))).eval F = _
    rw [eval_grelOfDiaWord_dia, ih, eval_grelOfDiaWord_dia, F.compDia_assoc
      F.isDiaCompatible_relDia (isDiaCompatible_eval_grelOfDiaWord F w)
      (isDiaCompatible_eval_grelOfDiaWord F φ₂)]
  | blackDia w ih =>
    change (grelOfDiaWord (.blackDia (w.comp φ₂))).eval F = _
    rw [eval_grelOfDiaWord_blackDia, ih, eval_grelOfDiaWord_blackDia, F.compDia_assoc
      F.isDiaCompatible_relBlackDia (isDiaCompatible_eval_grelOfDiaWord F w)
      (isDiaCompatible_eval_grelOfDiaWord F φ₂)]
lemma eval_grelOfBoxWord_comp (ψ₁ ψ₂ : BoxWord) : (grelOfBoxWord (ψ₁.comp ψ₂)).eval F =
    F.compBox ((grelOfBoxWord ψ₁).eval F) ((grelOfBoxWord ψ₂).eval F) := by
  induction ψ₁ with
  | var => exact (isBoxCompatible_eval_grelOfBoxWord F ψ₂).edge_compBox.symm
  | box w ih =>
    change (grelOfBoxWord (.box (w.comp ψ₂))).eval F = _
    rw [eval_grelOfBoxWord_box, ih, eval_grelOfBoxWord_box, F.compBox_assoc
      F.isBoxCompatible_relBox (isBoxCompatible_eval_grelOfBoxWord F w)
      (isBoxCompatible_eval_grelOfBoxWord F ψ₂)]
  | blackBox w ih =>
    change (grelOfBoxWord (.blackBox (w.comp ψ₂))).eval F = _
    rw [eval_grelOfBoxWord_blackBox, ih, eval_grelOfBoxWord_blackBox, F.compBox_assoc
      F.isBoxCompatible_relBlackBox (isBoxCompatible_eval_grelOfBoxWord F w)
      (isBoxCompatible_eval_grelOfBoxWord F ψ₂)]
lemma eval_krelOfDiaWord_dia (φ : DiaWord) :
    (krelOfDiaWord (.dia φ)).eval X = X.relDia.comp ((krelOfDiaWord φ).eval X) := by
  simpa [← toKRel_grelOfDiaWord, ← GRelTerm.eval_ofKripkeLFrame] using
    eval_grelOfDiaWord_dia (GraphBasedFrame.ofKripkeLFrame X) φ
lemma eval_krelOfDiaWord_blackDia (φ : DiaWord) :
    (krelOfDiaWord (.blackDia φ)).eval X = X.relBlackDia.comp ((krelOfDiaWord φ).eval X) := by
  simpa [← toKRel_grelOfDiaWord, ← GRelTerm.eval_ofKripkeLFrame] using
    eval_grelOfDiaWord_blackDia (GraphBasedFrame.ofKripkeLFrame X) φ
lemma eval_krelOfDiaWord_comp (φ₁ φ₂ : DiaWord) : (krelOfDiaWord (φ₁.comp φ₂)).eval X =
    ((krelOfDiaWord φ₁).eval X).comp ((krelOfDiaWord φ₂).eval X) := by
  simpa [← toKRel_grelOfDiaWord, ← GRelTerm.eval_ofKripkeLFrame] using
    eval_grelOfDiaWord_comp (GraphBasedFrame.ofKripkeLFrame X) φ₁ φ₂
lemma eval_krelOfBoxWord_box (ψ : BoxWord) :
    (krelOfBoxWord (.box ψ)).eval X = X.relBox.comp ((krelOfBoxWord ψ).eval X) := by
  simpa [← toKRel_grelOfBoxWord, ← GRelTerm.eval_ofKripkeLFrame] using
    eval_grelOfBoxWord_box (GraphBasedFrame.ofKripkeLFrame X) ψ
lemma eval_krelOfBoxWord_blackBox (ψ : BoxWord) :
    (krelOfBoxWord (.blackBox ψ)).eval X = X.relBlackBox.comp ((krelOfBoxWord ψ).eval X) := by
  simpa [← toKRel_grelOfBoxWord, ← GRelTerm.eval_ofKripkeLFrame] using
    eval_grelOfBoxWord_blackBox (GraphBasedFrame.ofKripkeLFrame X) ψ
lemma eval_krelOfBoxWord_comp (ψ₁ ψ₂ : BoxWord) : (krelOfBoxWord (ψ₁.comp ψ₂)).eval X =
    ((krelOfBoxWord ψ₁).eval X).comp ((krelOfBoxWord ψ₂).eval X) := by
  simpa [← toKRel_grelOfBoxWord, ← GRelTerm.eval_ofKripkeLFrame] using
    eval_grelOfBoxWord_comp (GraphBasedFrame.ofKripkeLFrame X) ψ₁ ψ₂
end WordEval

/-- Fuel-bounded structural recursion computing `grelOfChi`. -/
def grelOfChiFuel : ℕ → StarModalWord → GRelTerm
  | 0, _ | _ + 1, .var | _ + 1, .box _ | _ + 1, .blackBox _ => .d
  | n + 1, w@(.dia _) | n + 1, w@(.blackDia _) =>
      if w.afterLeadDiaWord = .var then grelOfDiaWord w.leadDiaWord
      else .compAst (grelOfDiaWord w.leadDiaWord) (.compAst
        (grelOfBoxWord w.afterLeadDiaWord.leadBoxWord)
        (grelOfChiFuel n w.afterLeadDiaWord.afterLeadBoxWord))
/-- Fuel-bounded structural recursion computing `grelOfZeta`. -/
def grelOfZetaFuel : ℕ → StarModalWord → GRelTerm
  | 0, _ | _ + 1, .var | _ + 1, .dia _ | _ + 1, .blackDia _ => .e
  | n + 1, w@(.box _) | n + 1, w@(.blackBox _) =>
      if w.afterLeadBoxWord = .var then grelOfBoxWord w.leadBoxWord
      else .compAst (grelOfBoxWord w.leadBoxWord) (.compAst
        (grelOfDiaWord w.afterLeadBoxWord.leadDiaWord)
        (grelOfZetaFuel n w.afterLeadBoxWord.afterLeadDiaWord))
/-- Graph-based relational term $R_\chi \in \mathsf{GRel}_{\mathcal{L}}$ for a $\Diamond$-word. -/
def grelOfChi (w : StarModalWord) : GRelTerm := grelOfChiFuel w.length w
/-- Graph-based relational term $R_\zeta \in \mathsf{GRel}_{\mathcal{L}}$ for a $\Box$-word. -/
def grelOfZeta (w : StarModalWord) : GRelTerm := grelOfZetaFuel w.length w
/-- Kripke relational term $R_\chi \in \mathsf{KRel}_{\mathcal{L}}$ for a $\Diamond$-headed word. -/
def krelOfChi (w : StarModalWord) : KRelTerm := (grelOfChi w).toKRel
/-- Kripke relational term $R_\zeta \in \mathsf{KRel}_{\mathcal{L}}$ for a $\Box$-headed word. -/
def krelOfZeta (w : StarModalWord) : KRelTerm := (grelOfZeta w).toKRel

@[simp] lemma grelOfChi_var : grelOfChi .var = .d := rfl
@[simp] lemma grelOfZeta_var : grelOfZeta .var = .e := rfl
@[simp] lemma krelOfChi_var : krelOfChi .var = .delta := rfl
@[simp] lemma krelOfZeta_var : krelOfZeta .var = .delta := rfl
/-- Commutation $\tau(R_\chi) = R_\chi$ for all `w : StarModalWord`. -/
@[simp] theorem toKRel_grelOfChi (w : StarModalWord) : (grelOfChi w).toKRel = krelOfChi w := rfl
/-- Commutation $\tau(R_\zeta) = R_\zeta$ for all `w : StarModalWord`. -/
@[simp] theorem toKRel_grelOfZeta (w : StarModalWord) : (grelOfZeta w).toKRel = krelOfZeta w := rfl

private lemma grelOfChiFuel_congr :
    ∀ (n m : ℕ) (w : StarModalWord), w.length ≤ n → w.length ≤ m →
      grelOfChiFuel n w = grelOfChiFuel m w
  | 0, m, w, hn, _ => by cases w <;> simp at hn; cases m <;> rfl
  | _ + 1, 0, w, _, hm => by cases w <;> simp at hm; rfl
  | _ + 1, _ + 1, .var, _, _ | _ + 1, _ + 1, .box _, _, _ | _ + 1, _ + 1, .blackBox _, _, _ => rfl
  | n + 1, m + 1, .dia u, hn, hm | n + 1, m + 1, .blackDia u, hn, hm => by
      have hw := u.afterLeadDiaWord.afterLeadBoxWord_length_le.trans u.afterLeadDiaWord_length_le
      simp only [grelOfChiFuel, StarModalWord.afterLeadDiaWord]
      rw [grelOfChiFuel_congr n m _ (hw.trans (Nat.le_of_succ_le_succ hn))
        (hw.trans (Nat.le_of_succ_le_succ hm))]
private lemma grelOfZetaFuel_congr :
    ∀ (n m : ℕ) (w : StarModalWord), w.length ≤ n → w.length ≤ m →
      grelOfZetaFuel n w = grelOfZetaFuel m w
  | 0, m, w, hn, _ => by cases w <;> simp at hn; cases m <;> rfl
  | _ + 1, 0, w, _, hm => by cases w <;> simp at hm; rfl
  | _ + 1, _ + 1, .var, _, _ | _ + 1, _ + 1, .dia _, _, _ | _ + 1, _ + 1, .blackDia _, _, _ => rfl
  | n + 1, m + 1, .box u, hn, hm | n + 1, m + 1, .blackBox u, hn, hm => by
      have hw := u.afterLeadBoxWord.afterLeadDiaWord_length_le.trans u.afterLeadBoxWord_length_le
      simp only [grelOfZetaFuel, StarModalWord.afterLeadBoxWord]
      rw [grelOfZetaFuel_congr n m _ (hw.trans (Nat.le_of_succ_le_succ hn))
        (hw.trans (Nat.le_of_succ_le_succ hm))]

lemma grelOfChi_eq_of_dia {w : StarModalWord} (hvar : w ≠ .var)
    (hbox : ∀ u, w ≠ .box u ∧ w ≠ .blackBox u) : grelOfChi w =
      if w.afterLeadDiaWord = .var then grelOfDiaWord w.leadDiaWord
      else .compAst (grelOfDiaWord w.leadDiaWord) (.compAst
        (grelOfBoxWord w.afterLeadDiaWord.leadBoxWord)
        (grelOfChi w.afterLeadDiaWord.afterLeadBoxWord)) := by
  cases w with
  | var => exact absurd rfl hvar | box u => exact absurd rfl (hbox u).1
  | blackBox u => exact absurd rfl (hbox u).2
  | dia u | blackDia u =>
      simp only [grelOfChi, StarModalWord.length, grelOfChiFuel, StarModalWord.afterLeadDiaWord]
      rw [grelOfChiFuel_congr _ _ _ le_rfl
        (u.afterLeadDiaWord.afterLeadBoxWord_length_le.trans u.afterLeadDiaWord_length_le)]
lemma grelOfZeta_eq_of_box {w : StarModalWord} (hvar : w ≠ .var)
    (hdia : ∀ u, w ≠ .dia u ∧ w ≠ .blackDia u) : grelOfZeta w =
      if w.afterLeadBoxWord = .var then grelOfBoxWord w.leadBoxWord
      else .compAst (grelOfBoxWord w.leadBoxWord) (.compAst
        (grelOfDiaWord w.afterLeadBoxWord.leadDiaWord)
        (grelOfZeta w.afterLeadBoxWord.afterLeadDiaWord)) := by
  cases w with
  | var => exact absurd rfl hvar | dia u => exact absurd rfl (hdia u).1
  | blackDia u => exact absurd rfl (hdia u).2
  | box u | blackBox u =>
      simp only [grelOfZeta, StarModalWord.length, grelOfZetaFuel, StarModalWord.afterLeadBoxWord]
      rw [grelOfZetaFuel_congr _ _ _ le_rfl
        (u.afterLeadBoxWord.afterLeadDiaWord_length_le.trans u.afterLeadBoxWord_length_le)]
lemma krelOfChi_eq_of_dia {w : StarModalWord} (hvar : w ≠ .var)
    (hbox : ∀ u, w ≠ .box u ∧ w ≠ .blackBox u) : krelOfChi w =
      if w.afterLeadDiaWord = .var then krelOfDiaWord w.leadDiaWord
      else .star (krelOfDiaWord w.leadDiaWord) (.star
        (krelOfBoxWord w.afterLeadDiaWord.leadBoxWord)
        (krelOfChi w.afterLeadDiaWord.afterLeadBoxWord)) := by
  rw [← toKRel_grelOfChi, grelOfChi_eq_of_dia hvar hbox]; split_ifs <;> simp
lemma krelOfZeta_eq_of_box {w : StarModalWord} (hvar : w ≠ .var)
    (hdia : ∀ u, w ≠ .dia u ∧ w ≠ .blackDia u) : krelOfZeta w =
      if w.afterLeadBoxWord = .var then krelOfBoxWord w.leadBoxWord
      else .star (krelOfBoxWord w.leadBoxWord) (.star
        (krelOfDiaWord w.afterLeadBoxWord.leadDiaWord)
        (krelOfZeta w.afterLeadBoxWord.afterLeadDiaWord)) := by
  rw [← toKRel_grelOfZeta, grelOfZeta_eq_of_box hvar hdia]; split_ifs <;> simp

/-- Specialization of `grelOfChi` to a pure $\{\Diamond, \Diamondblack\}$-word. -/
@[simp] theorem grelOfChi_diaWord_toStar (φ : DiaWord) : grelOfChi φ.toStar = grelOfDiaWord φ := by
  cases φ with
  | var => rfl | dia _ | blackDia _ => rw [grelOfChi_eq_of_dia (by simp) (by simp)]; simp
/-- Specialization of `grelOfZeta` to a pure $\{\Box, \blacksquare\}$-word. -/
@[simp] theorem grelOfZeta_boxWord_toStar (ψ : BoxWord) :
    grelOfZeta ψ.toStar = grelOfBoxWord ψ := by
  cases ψ with
  | var => rfl | box _ | blackBox _ => rw [grelOfZeta_eq_of_box (by simp) (by simp)]; simp
/-- Specialization of `krelOfChi` to a pure $\{\Diamond, \Diamondblack\}$-word. -/
@[simp] theorem krelOfChi_diaWord_toStar (φ : DiaWord) : krelOfChi φ.toStar = krelOfDiaWord φ := by
  rw [← toKRel_grelOfChi, grelOfChi_diaWord_toStar, toKRel_grelOfDiaWord]
/-- Specialization of `krelOfZeta` to a pure $\{\Box, \blacksquare\}$-word. -/
@[simp] theorem krelOfZeta_boxWord_toStar (ψ : BoxWord) :
    krelOfZeta ψ.toStar = krelOfBoxWord ψ := by
  rw [← toKRel_grelOfZeta, grelOfZeta_boxWord_toStar, toKRel_grelOfBoxWord]
lemma grelOfChi_dia_box_var :
    grelOfChi (.dia (.box .var)) = .compAst .relDia (.compAst .relBox .d) := rfl

end Papers.arxiv_2403_14026
