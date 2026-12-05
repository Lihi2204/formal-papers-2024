module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergio Celani, Rafał Gruszczyński, Paula
   Menchón, "Conditional algebras", arXiv:2404.13480, https://arxiv.org/abs/2404.13480.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_13480.Basic
public import Papers.arxiv_2404_13480.Morphisms
public import Papers.arxiv_2404_13480.StoneExtensions
public import Papers.arxiv_2404_13480.Witnesses
public import Papers.arxiv_2404_13480.UltrafilterFrame
public import Papers.arxiv_2404_13480.TFrameRepresentation

/-!
# Topological Duality for Conditional Algebras

This module formalizes Section 5 of *Conditional algebras* (Sergio Celani, Rafał Gruszczyński, and
Paula Menchón, `arXiv:2404.13480`, 2025-02-27):

1. **Conditional spaces and clopen algebras**: defines `ConditionalSpace` (Boolean spaces with a
   ternary hybrid relation satisfying `(T1)`–`(T3)`), proves upward closure on closed and clopen
   sets (`ConditionalSpace.rel_isUpwardClosedIn_closed`), and equips `TopologicalSpace.Clopens X`
   with its dual conditional algebra structure $\mathsf{Co}(\mathfrak{X})$.
2. **Expanded Stone spaces**: equips `StoneSpectrum A` with its conditional space structure
   $\mathsf{Es}(\mathfrak{A})$ (`ConditionalAlgebra.instConditionalSpaceStoneSpectrum`), builds
   the algebraic representation `ConditionalAlgebra.stoneClopensEquiv`
   ($\mathfrak{A} \cong \mathsf{Co}(\mathsf{Es}(\mathfrak{A}))$), and gives the concrete
   four-element witness `TrivialCondAlgebra.boolProd_conditionalSpace_witness`.
3. **Spatial representation**: defines `ConditionalSpaceEquiv` and proves
   `ConditionalSpace.evalEquiv` ($\mathfrak{X} \cong \mathsf{Es}(\mathsf{Co}(\mathfrak{X}))$).

## Main declarations

- `Papers.arxiv_2404_13480.ConditionalSpace`,
  `ConditionalSpace.rel_isUpwardClosedIn_closed`,
  `ConditionalSpace.rel_isUpwardClosedIn_clopen`,
  `ConditionalSpace.fullTCondi_clopen_eq`,
  `ConditionalSpace.instConditionalAlgebraClopens`,
  `ConditionalSpace.mem_clopens_condi_iff_rel_subset`
- `ConditionalAlgebra.basicSet_condi`,
  `ConditionalAlgebra.instConditionalSpaceStoneSpectrum`,
  `ConditionalAlgebra.stoneSpace_rel_iff`,
  `ConditionalAlgebra.stoneSpace_rel_closedOfPFilter_iff`,
  `ConditionalAlgebra.stoneClopensEquiv`
- `TrivialCondAlgebra.boolProd_conditionalSpace_witness`
- `ConditionalSpaceEquiv`, `ConditionalSpace.pfilterOfSet_image_evalPoint_of_isClosed`,
  `ConditionalSpace.evalEquiv`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2404.13480`, 2025-02-27),
Section 5 (lines 986–1092):

- Definition 5.1 (lines 991–1000): `ConditionalSpace`.
- Example 5.2 (lines 1002–1009): `TrivialCondAlgebra.boolProd_conditionalSpace_witness`.
- Proposition 5.3 (`\label{prop:monotonicity-for-T}`, lines 1012–1014):
  `ConditionalSpace.rel_isUpwardClosedIn_closed`, `ConditionalSpace.rel_isUpwardClosedIn_clopen`.
- Definition 5.4 & Theorem 5.5 (`\label{th:Es-is-CS}`, lines 1016–1040):
  `ConditionalAlgebra.instConditionalSpaceStoneSpectrum`.
- Proposition 5.6 (lines 1043–1049): `ConditionalSpace.instConditionalAlgebraClopens`.
- Theorem 5.7 (lines 1054–1056): `ConditionalAlgebra.stoneClopensEquiv`.
- Definition 5.8 (lines 1058–1063): `ConditionalSpaceEquiv`.
- Theorem 5.9 (`\label{th:CS-iso-Es}`, lines 1068–1091): `ConditionalSpace.evalEquiv`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2404_13480

open scoped ConditionalAlgebra

/-! ### Conditional spaces and clopen conditional algebras -/

/-- A conditional space is a Boolean (compact, Hausdorff, totally disconnected) topological space
equipped with a ternary hybrid relation `rel` on `X × Closeds(X) × X` satisfying `(T1)` (closed
sections), `(T2)` (clopen stability of `fullTCondi`), and `(T3)` (clopen approximation). -/
class ConditionalSpace (X : Type*) [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TotallyDisconnectedSpace X] where
  /-- The ternary hybrid accessibility relation `T ⊆ X × Closeds(X) × X`. -/
  rel : X → Set X → X → Prop
  /-- Every middle set occurring in `rel` is closed in `X`. -/
  mid_isClosed : ∀ {x : X} {Z : Set X} {y : X}, rel x Z y → IsClosed Z
  /-- Condition `(T1)`: every relational section `T(x, Y)` at a closed set `Y` is closed. -/
  t1_closed_section : ∀ (x : X) {Y : Set X}, IsClosed Y → IsClosed {y : X | rel x Y y}
  /-- Condition `(T2)`: `TFrame.fullTCondi rel U V` is clopen for all clopen sets `U, V`. -/
  t2_clopen_condi : ∀ U V : TopologicalSpace.Clopens X, IsClopen (TFrame.fullTCondi rel U V)
  /-- Condition `(T3)`: `rel x Y y` at a closed `Y` holds iff `rel x U y` for all clopen
  `U ⊇ Y`. -/
  t3_clopen_approx : ∀ (x y : X) {Y : Set X}, IsClosed Y →
    (rel x Y y ↔ ∀ U : TopologicalSpace.Clopens X, Y ⊆ U → rel x U y)

namespace ConditionalSpace

section SpaceProperties

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [TotallyDisconnectedSpace X] [ConditionalSpace X]

/-- Upward closure of `ConditionalSpace.rel` on closed sets `{Y | IsClosed Y}`. -/
theorem rel_isUpwardClosedIn_closed :
    TFrame.IsUpwardClosedIn (rel (X := X)) {Y | IsClosed Y} := fun _ _ _ _ hrel hZY hY ↦
  (t3_clopen_approx _ _ hY).mpr fun U hYU ↦
    (t3_clopen_approx _ _ (mid_isClosed hrel)).mp hrel U (hZY.trans hYU)

/-- Upward closure of `ConditionalSpace.rel` on clopen sets `{U | IsClopen U}`. -/
theorem rel_isUpwardClosedIn_clopen :
    TFrame.IsUpwardClosedIn (rel (X := X)) {U | IsClopen U} :=
  fun _ _ _ _ hrel hZU hU ↦ rel_isUpwardClosedIn_closed hrel hZU hU.isClosed

/-- On clopen sets `U, V`, `TFrame.fullTCondi rel U V` reduces to `{x | ∀ y, rel x U y → y ∈ V}`. -/
theorem fullTCondi_clopen_eq (U V : TopologicalSpace.Clopens X) :
    TFrame.fullTCondi (rel (X := X)) U V = {x : X | ∀ y : X, rel x U y → y ∈ V} := by
  ext x
  exact ⟨fun h y hrel ↦ h U Set.Subset.rfl y hrel,
    fun h _ hZU y hrel ↦ h y (rel_isUpwardClosedIn_clopen hrel hZU U.isClopen)⟩

end SpaceProperties

/-- Compact separation in a Boolean space: any point `y ∉ K` outside a closed set `K` can be
avoided by a clopen superset `V ⊇ K`. -/
theorem exists_clopen_superset_notMem_of_isClosed {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] [TotallyDisconnectedSpace X] {K : Set X} (hK : IsClosed K)
    {y : X} (hy : y ∉ K) : ∃ V : TopologicalSpace.Clopens X, K ⊆ V ∧ y ∉ V := by
  have hpt : ∀ z : K, ∃ W : TopologicalSpace.Clopens X, z.1 ∈ W ∧ y ∉ W := fun z ↦ by
    obtain ⟨S, hScl, hzS, hyS⟩ :=
      exists_isClopen_of_totally_separated (show z.1 ≠ y from fun h ↦ hy (h ▸ z.2))
    exact ⟨⟨S, hScl⟩, hzS, hyS⟩
  choose W hWz hWy using hpt
  obtain ⟨t, ht⟩ := hK.isCompact.elim_finite_subcover (fun z : K ↦ (W z : Set X))
    (fun z ↦ (W z).isOpen) (fun z hz ↦ Set.mem_iUnion.mpr ⟨⟨z, hz⟩, hWz ⟨z, hz⟩⟩)
  refine ⟨t.sup W, fun z hz ↦ ?_, fun hyV ↦ ?_⟩
  · obtain ⟨w, hwt, hzw⟩ := Set.mem_iUnion₂.mp (ht hz)
    rw [TopologicalSpace.Clopens.coe_finset_sup]
    exact Set.mem_iUnion₂.mpr ⟨w, hwt, hzw⟩
  · change y ∈ (↑(t.sup W) : Set X) at hyV
    rw [TopologicalSpace.Clopens.coe_finset_sup] at hyV
    obtain ⟨w, -, hyw⟩ := Set.mem_iUnion₂.mp hyV
    exact hWy w hyw

section ClopensConditionalAlgebra

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [TotallyDisconnectedSpace X] [ConditionalSpace X]

/-- The dual conditional algebra $\mathsf{Co}(\mathfrak{X})$ of clopen subsets of a conditional
space `X`. -/
instance instConditionalAlgebraClopens : ConditionalAlgebra (TopologicalSpace.Clopens X) where
  condi U V := ⟨TFrame.fullTCondi ConditionalSpace.rel U V, ConditionalSpace.t2_clopen_condi U V⟩
  condi_top _ := TopologicalSpace.Clopens.ext (TFrame.fullTCondi_univ_right _ _)
  condi_inf _ _ _ := TopologicalSpace.Clopens.ext (TFrame.fullTCondi_inter _ _ _ _)
  sup_condi_le _ _ _ := TFrame.union_fullTCondi_subset _ _ _ _

/-- Definitional unfolding of `▷` on `TopologicalSpace.Clopens X`. -/
lemma clopens_condi_def (U V : TopologicalSpace.Clopens X) :
    U ▷ V = ⟨TFrame.fullTCondi ConditionalSpace.rel U V, ConditionalSpace.t2_clopen_condi U V⟩ :=
  rfl

@[simp, grind =] lemma coe_clopens_condi (U V : TopologicalSpace.Clopens X) :
    ((U ▷ V : TopologicalSpace.Clopens X) : Set X) = TFrame.fullTCondi ConditionalSpace.rel U V :=
  rfl

@[simp, grind =] lemma mem_clopens_condi_iff {U V : TopologicalSpace.Clopens X} {x : X} :
    x ∈ U ▷ V ↔ ∀ Z ⊆ (U : Set X), ∀ y, ConditionalSpace.rel x Z y → y ∈ V := Iff.rfl

/-- Section-inclusion characterization of `x ∈ U ▷ V` on a conditional space. -/
theorem mem_clopens_condi_iff_rel_subset {U V : TopologicalSpace.Clopens X} {x : X} :
    x ∈ U ▷ V ↔ {y : X | ConditionalSpace.rel x U y} ⊆ V := by
  change x ∈ ((U ▷ V : TopologicalSpace.Clopens X) : Set X) ↔ _
  rw [coe_clopens_condi, fullTCondi_clopen_eq]
  rfl

end ClopensConditionalAlgebra

end ConditionalSpace

/-! ### Expanded Stone spaces and algebraic representation -/

namespace ConditionalAlgebra

section ExpandedStoneSpace

variable {A : Type*} [ConditionalAlgebra A]

/-- On `StoneSpectrum A`, `basicSet (a ▷ b)` equals
`TFrame.fullTCondi (ultrafilterRel A) (basicSet a) (basicSet b)`. -/
theorem basicSet_condi (a b : A) :
    StoneSpectrum.basicSet (a ▷ b) = TFrame.fullTCondi (ultrafilterRel A)
      (StoneSpectrum.basicSet a) (StoneSpectrum.basicSet b) := by
  have hmap := (stoneCondHom A).map_condi a b
  rw [stoneCondHom_apply, stoneCondHom_apply, stoneCondHom_apply,
    TFrame.ComplexAlgebra.condi_ofSet] at hmap
  exact TFrame.ComplexAlgebra.ofSet.injective hmap

variable (A) in
/-- The expanded Stone space $\mathsf{Es}(\mathfrak{A}) = \langle \mathrm{Ul}(A), \tau_S,
T_A \rangle$ of a conditional algebra `A` is a conditional space. -/
instance instConditionalSpaceStoneSpectrum : ConditionalSpace (StoneSpectrum A) where
  rel := ultrafilterRel A
  mid_isClosed := isClosed_of_ultrafilterRel
  t1_closed_section u Y hY := by
    obtain ⟨F, rfl⟩ := exists_pfilter_closedOfPFilter_eq hY
    have hsec :
        {v : StoneSpectrum A | ultrafilterRel A u (closedOfPFilter F) v} =
          (ultrafilterFrame A).sectionAt u (closedOfPFilter F) := by
      ext v
      rw [TFrame.mem_sectionAt, rel_ultrafilterFrame]
      rfl
    rw [hsec]
    exact isClosed_sectionAt_ultrafilterFrame_closedOfPFilter u F
  t2_clopen_condi U V := by
    obtain ⟨a, ha⟩ := StoneSpectrum.basicClopen_surjective U
    obtain ⟨b, hb⟩ := StoneSpectrum.basicClopen_surjective V
    rw [← ha, ← hb, StoneSpectrum.coe_basicClopen, StoneSpectrum.coe_basicClopen, ← basicSet_condi]
    exact StoneSpectrum.isClopen_basicSet (a ▷ b)
  t3_clopen_approx u v {Y} hY := by
    obtain ⟨F, rfl⟩ := exists_pfilter_closedOfPFilter_eq hY
    rw [ultrafilterRel_closedOfPFilter_iff]
    refine ⟨fun hle U hFU ↦ ?_, fun h b hb ↦ ?_⟩
    · obtain ⟨a, rfl⟩ := StoneSpectrum.basicClopen_surjective U
      rw [StoneSpectrum.coe_basicClopen] at hFU ⊢
      rw [ultrafilterRel_basicSet_iff]
      exact (conseqFilter_mono_right
        (Order.PFilter.principal_le_iff.mpr (closedOfPFilter_subset_basicSet_iff.mp hFU))).trans hle
    · obtain ⟨a, haF, hba⟩ := (mem_conseqFilter_iff_exists_principal u.toPFilter F b).mp hb
      have hrel := h (StoneSpectrum.basicClopen a) (closedOfPFilter_subset_basicSet_iff.mpr haF)
      rw [StoneSpectrum.coe_basicClopen, ultrafilterRel_basicSet_iff] at hrel
      exact hrel hba

@[simp, grind =] lemma stoneSpace_rel_iff (u : StoneSpectrum A) (Z : Set (StoneSpectrum A))
    (v : StoneSpectrum A) :
    ConditionalSpace.rel u Z v ↔ ultrafilterRel A u Z v := Iff.rfl

/-- Evaluation of `ConditionalSpace.rel` on `StoneSpectrum A` at `closedOfPFilter F`. -/
lemma stoneSpace_rel_closedOfPFilter_iff (u v : StoneSpectrum A) (F : Order.PFilter A) :
    ConditionalSpace.rel u (closedOfPFilter F) v ↔ conseqFilter u.toPFilter F ≤ v.toPFilter := by
  rw [stoneSpace_rel_iff, ultrafilterRel_closedOfPFilter_iff]

end ExpandedStoneSpace

section AlgebraicRepresentation

variable (A : Type*) [ConditionalAlgebra A]

/-- Algebraic Stone representation for conditional algebras: `A` is conditionally isomorphic to
`TopologicalSpace.Clopens (StoneSpectrum A)` ($\mathsf{Co}(\mathsf{Es}(\mathfrak{A}))$) via
$a \mapsto \widehat{a}$. -/
noncomputable def stoneClopensEquiv :
    ConditionalEquiv A (TopologicalSpace.Clopens (StoneSpectrum A)) where
  toRelIso := StoneSpectrum.clopensOrderIso A
  map_condi' a b := TopologicalSpace.Clopens.ext <| by
    change (StoneSpectrum.clopensOrderIso A (a ▷ b) : Set (StoneSpectrum A)) =
      ((StoneSpectrum.clopensOrderIso A a ▷ StoneSpectrum.clopensOrderIso A b :
        TopologicalSpace.Clopens (StoneSpectrum A)) : Set (StoneSpectrum A))
    rw [StoneSpectrum.coe_clopensOrderIso_apply, ConditionalSpace.coe_clopens_condi,
      StoneSpectrum.coe_clopensOrderIso_apply, StoneSpectrum.coe_clopensOrderIso_apply]
    exact basicSet_condi a b

lemma stoneClopensEquiv_def :
    (stoneClopensEquiv A : A → TopologicalSpace.Clopens (StoneSpectrum A)) =
      StoneSpectrum.clopensOrderIso A := rfl

@[simp, grind =] lemma stoneClopensEquiv_apply (a : A) :
    stoneClopensEquiv A a = StoneSpectrum.basicClopen a := rfl

@[grind =] lemma coe_stoneClopensEquiv_apply (a : A) :
    (stoneClopensEquiv A a : Set (StoneSpectrum A)) = StoneSpectrum.basicSet a := rfl

@[simp, grind =] lemma stoneClopensEquiv_symm_apply
    (K : TopologicalSpace.Clopens (StoneSpectrum A)) :
    (stoneClopensEquiv A).symm K = (StoneSpectrum.clopensOrderIso A).symm K := rfl

@[grind =] lemma mem_stoneClopensEquiv_symm_iff
    {K : TopologicalSpace.Clopens (StoneSpectrum A)} {u : StoneSpectrum A} :
    (stoneClopensEquiv A).symm K ∈ u ↔ u ∈ K := StoneSpectrum.mem_clopensOrderIso_symm_iff

end AlgebraicRepresentation

end ConditionalAlgebra

namespace TrivialCondAlgebra

private lemma ext_iff_mem_tf {u v : StoneSpectrum (TrivialCondAlgebra (Bool × Bool))} :
    u = v ↔ (of (true, false) ∈ u ↔ of (true, false) ∈ v) := by
  refine ⟨fun h ↦ h ▸ Iff.rfl, fun h ↦ SetLike.ext fun x ↦ ?_⟩
  rw [← of.apply_symm_apply x]
  rcases of.symm x with ⟨b₁, b₂⟩
  cases b₁ <;> cases b₂
  · simp [show of (false, false) = (⊥ : TrivialCondAlgebra (Bool × Bool)) from rfl]
  · change (of (true, false))ᶜ ∈ u ↔ (of (true, false))ᶜ ∈ v
    rw [u.compl_mem_iff, v.compl_mem_iff, h]
  · exact h
  · simp [show of (true, true) = (⊤ : TrivialCondAlgebra (Bool × Bool)) from rfl]

private lemma eq_fst_or_snd (u : StoneSpectrum (TrivialCondAlgebra (Bool × Bool))) :
    u = trivialBoolProdFst ∨ u = trivialBoolProdSnd := by
  classical
  have hne : ¬ (of (true, false) ∈ trivialBoolProdFst ↔ of (true, false) ∈ trivialBoolProdSnd) :=
    fun h ↦ boolProd_ultrafilterFrame_witness.1 (ext_iff_mem_tf.mpr h)
  rw [ext_iff_mem_tf, ext_iff_mem_tf]
  tauto

private lemma subset_eq_four_basic
    (Z : Set (StoneSpectrum (TrivialCondAlgebra (Bool × Bool)))) :
    Z = ∅ ∨ Z = StoneSpectrum.basicSet (of (true, false)) ∨
      Z = StoneSpectrum.basicSet (of (false, true)) ∨ Z = Set.univ := by
  classical
  have hsing : ∀ u : StoneSpectrum (TrivialCondAlgebra (Bool × Bool)),
      ({u} : Set _) = StoneSpectrum.basicSet (of (true, false)) ∨
        ({u} : Set _) = StoneSpectrum.basicSet (of (false, true)) := fun u ↦ by
    by_cases hu : of (true, false) ∈ u
    · refine Or.inl (Set.ext fun w ↦ ⟨fun hw ↦ hw ▸ hu, fun hw ↦ ?_⟩)
      exact ext_iff_mem_tf.mpr (iff_of_true hw hu)
    · refine Or.inr (Set.ext fun w ↦ ?_)
      have hcw : of (false, true) ∈ w ↔ of (true, false) ∉ w := by
        change (of (true, false))ᶜ ∈ w ↔ _
        exact w.compl_mem_iff
      exact ⟨fun hw ↦ hcw.mpr (hw ▸ hu), fun hw ↦ ext_iff_mem_tf.mpr (iff_of_false (hcw.mp hw) hu)⟩
  by_cases h1 : trivialBoolProdFst ∈ Z <;> by_cases h2 : trivialBoolProdSnd ∈ Z
  · exact Or.inr (Or.inr (Or.inr (Set.eq_univ_iff_forall.mpr fun u ↦
      (eq_fst_or_snd u).elim (fun h ↦ h ▸ h1) (fun h ↦ h ▸ h2))))
  · have hZ : Z = {trivialBoolProdFst} := Set.ext fun u ↦
      ⟨fun hu ↦ (eq_fst_or_snd u).elim id (fun h ↦ False.elim (h2 (h ▸ hu))), fun hu ↦ hu ▸ h1⟩
    rcases hsing trivialBoolProdFst with h | h <;> simp [hZ.trans h]
  · have hZ : Z = {trivialBoolProdSnd} := Set.ext fun u ↦
      ⟨fun hu ↦ (eq_fst_or_snd u).elim (fun h ↦ False.elim (h1 (h ▸ hu))) id, fun hu ↦ hu ▸ h2⟩
    rcases hsing trivialBoolProdSnd with h | h <;> simp [hZ.trans h]
  · exact Or.inl (Set.eq_empty_iff_forall_notMem.mpr fun u hu ↦
      (eq_fst_or_snd u).elim (fun h ↦ h1 (h ▸ hu)) (fun h ↦ h2 (h ▸ hu)))

/-- Concrete witness on the four-element conditional algebra `TrivialCondAlgebra (Bool × Bool)`:
its expanded Stone space is a non-degenerate two-point conditional space whose relation consists of
precisely the 8 diagonal triples `(u, Z, u)` with `u ∈ {trivialBoolProdFst, trivialBoolProdSnd}`
and `Z ∈ {∅, basicSet (of (true, false)), basicSet (of (false, true)), Set.univ}`. -/
theorem boolProd_conditionalSpace_witness :
    trivialBoolProdFst ≠ trivialBoolProdSnd ∧
      ∀ (u v : StoneSpectrum (TrivialCondAlgebra (Bool × Bool)))
        (Z : Set (StoneSpectrum (TrivialCondAlgebra (Bool × Bool)))),
        ConditionalSpace.rel u Z v ↔
          ((u = trivialBoolProdFst ∧ v = trivialBoolProdFst) ∨
            (u = trivialBoolProdSnd ∧ v = trivialBoolProdSnd)) ∧
          (Z = ∅ ∨ Z = StoneSpectrum.basicSet (of (true, false)) ∨
            Z = StoneSpectrum.basicSet (of (false, true)) ∨ Z = Set.univ) := by
  refine ⟨boolProd_ultrafilterFrame_witness.1, fun u v Z ↦ ?_⟩
  have hZcl : IsClosed Z := by
    rcases subset_eq_four_basic Z with rfl | rfl | rfl | rfl
    exacts [isClosed_empty, StoneSpectrum.isClosed_basicSet _,
      StoneSpectrum.isClosed_basicSet _, isClosed_univ]
  obtain ⟨F, rfl⟩ := exists_pfilter_closedOfPFilter_eq hZcl
  rw [ConditionalAlgebra.stoneSpace_rel_closedOfPFilter_iff, conseqFilter_eq_left]
  have huv : u.toPFilter ≤ v.toPFilter ↔ u = v :=
    ⟨fun h ↦ StoneSpectrum.ext
      (Order.PFilter.eq_of_le_of_isPrime u.isPrime v.isPrime.isProper h), fun h ↦ h ▸ le_rfl⟩
  rw [huv]
  refine ⟨fun h ↦ ⟨?_, subset_eq_four_basic _⟩, fun ⟨h1, _⟩ ↦ ?_⟩
  · subst h
    rcases eq_fst_or_snd u with rfl | rfl <;> simp
  · rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl

end TrivialCondAlgebra

/-! ### Conditional space isomorphisms and spatial representation -/

/-- An isomorphism between conditional spaces `X` and `Y` is a homeomorphism `e : X ≃ₜ Y` that
preserves and reflects the ternary hybrid relation `ConditionalSpace.rel`. -/
structure ConditionalSpaceEquiv (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [T2Space X] [TotallyDisconnectedSpace X] [ConditionalSpace X]
    [CompactSpace Y] [T2Space Y] [TotallyDisconnectedSpace Y] [ConditionalSpace Y]
    extends X ≃ₜ Y where
  /-- Preservation and reflection of `ConditionalSpace.rel` on all triples `(x, Z, y)`. -/
  map_rel_iff' : ∀ (x : X) (Z : Set X) (y : X),
    ConditionalSpace.rel x Z y ↔ ConditionalSpace.rel (toFun x) (toFun '' Z) (toFun y)

namespace ConditionalSpaceEquiv

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [CompactSpace X] [T2Space X] [TotallyDisconnectedSpace X] [ConditionalSpace X]
  [CompactSpace Y] [T2Space Y] [TotallyDisconnectedSpace Y] [ConditionalSpace Y]
  [CompactSpace Z] [T2Space Z] [TotallyDisconnectedSpace Z] [ConditionalSpace Z]

lemma toHomeomorph_injective :
    Function.Injective (toHomeomorph : ConditionalSpaceEquiv X Y → (X ≃ₜ Y))
  | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl

/-- `EquivLike` instance for conditional space isomorphisms. -/
instance instEquivLike : EquivLike (ConditionalSpaceEquiv X Y) X Y where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' _ _ h _ := toHomeomorph_injective (DFunLike.coe_injective h)

/-- `ContinuousMapClass` instance for conditional space isomorphisms. -/
instance instContinuousMapClass : ContinuousMapClass (ConditionalSpaceEquiv X Y) X Y where
  map_continuous e := e.continuous_toFun

@[ext] theorem ext {e₁ e₂ : ConditionalSpaceEquiv X Y} (h : ∀ x, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

@[simp, grind =] lemma coe_toHomeomorph (e : ConditionalSpaceEquiv X Y) :
    ⇑e.toHomeomorph = e := rfl

lemma map_rel_iff (e : ConditionalSpaceEquiv X Y) (x : X) (W : Set X) (y : X) :
    ConditionalSpace.rel (e x) (e '' W) (e y) ↔ ConditionalSpace.rel x W y :=
  (e.map_rel_iff' x W y).symm

variable (X) in
/-- The identity isomorphism on a conditional space `X`. -/
protected def refl : ConditionalSpaceEquiv X X where
  toHomeomorph := Homeomorph.refl X
  map_rel_iff' _ _ _ := by simp

/-- Default inhabited witness `ConditionalSpaceEquiv.refl X` for `ConditionalSpaceEquiv X X`. -/
instance instInhabited : Inhabited (ConditionalSpaceEquiv X X) := ⟨ConditionalSpaceEquiv.refl X⟩

@[simp, grind =] lemma coe_refl : ⇑(ConditionalSpaceEquiv.refl X) = _root_.id := rfl
@[simp, grind =] lemma refl_apply (x : X) : ConditionalSpaceEquiv.refl X x = x := rfl

/-- Inverse of a conditional space isomorphism. -/
protected def symm (e : ConditionalSpaceEquiv X Y) : ConditionalSpaceEquiv Y X where
  toHomeomorph := e.toHomeomorph.symm
  map_rel_iff' y W x := by
    have heqv := e.map_rel_iff' (e.toHomeomorph.symm y) (e.toHomeomorph.symm '' W)
      (e.toHomeomorph.symm x)
    rw [show e.toFun (e.toHomeomorph.symm y) = y from e.apply_symm_apply y,
      show e.toFun (e.toHomeomorph.symm x) = x from e.apply_symm_apply x,
      show e.toFun '' (e.toHomeomorph.symm '' W) = W from
        e.toHomeomorph.toEquiv.image_symm_image W] at heqv
    exact heqv.symm

@[simp, grind =] lemma symm_apply_apply (e : ConditionalSpaceEquiv X Y) (x : X) :
    e.symm (e x) = x := e.toHomeomorph.symm_apply_apply x

@[simp, grind =] lemma apply_symm_apply (e : ConditionalSpaceEquiv X Y) (y : Y) :
    e (e.symm y) = y := e.toHomeomorph.apply_symm_apply y

@[simp, grind =] lemma symm_symm (e : ConditionalSpaceEquiv X Y) : e.symm.symm = e := rfl

/-- Composition of conditional space isomorphisms. -/
protected def trans (e₁ : ConditionalSpaceEquiv X Y) (e₂ : ConditionalSpaceEquiv Y Z) :
    ConditionalSpaceEquiv X Z where
  toHomeomorph := e₁.toHomeomorph.trans e₂.toHomeomorph
  map_rel_iff' x W y := by
    have h1 := e₁.map_rel_iff' x W y
    have h2 := e₂.map_rel_iff' (e₁.toFun x) (e₁.toFun '' W) (e₁.toFun y)
    have heq : (e₁.toHomeomorph.trans e₂.toHomeomorph).toFun '' W =
        e₂.toFun '' (e₁.toFun '' W) := (Set.image_image e₂.toFun e₁.toFun W).symm
    change ConditionalSpace.rel x W y ↔
      ConditionalSpace.rel (e₂.toFun (e₁.toFun x))
        ((e₁.toHomeomorph.trans e₂.toHomeomorph).toFun '' W) (e₂.toFun (e₁.toFun y))
    rw [heq]
    exact h1.trans h2

@[simp, grind =] lemma coe_trans (e₁ : ConditionalSpaceEquiv X Y) (e₂ : ConditionalSpaceEquiv Y Z) :
    ⇑(e₁.trans e₂) = e₂ ∘ e₁ := rfl

@[simp, grind =] lemma trans_apply (e₁ : ConditionalSpaceEquiv X Y)
    (e₂ : ConditionalSpaceEquiv Y Z) (x : X) : e₁.trans e₂ x = e₂ (e₁ x) := rfl

end ConditionalSpaceEquiv

namespace ConditionalSpace

section SpatialRepresentation

@[grind =] lemma mem_pfilterOfSet_image_evalPoint {X : Type*} [TopologicalSpace X]
    (Z : Set X) (U : TopologicalSpace.Clopens X) :
    U ∈ pfilterOfSet (StoneSpectrum.evalPoint X '' Z) ↔ Z ⊆ (U : Set X) := by
  rw [mem_pfilterOfSet]
  refine ⟨fun h z hz ↦ h ⟨z, hz, rfl⟩, fun h ↦ ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  exact h hz

/-- For a closed subset `Z` of a Boolean space `X`,
`closedOfPFilter (pfilterOfSet (StoneSpectrum.evalPoint X '' Z))` equals
`StoneSpectrum.evalPoint X '' Z`. -/
theorem pfilterOfSet_image_evalPoint_of_isClosed {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] [TotallyDisconnectedSpace X] {Z : Set X} (hZ : IsClosed Z) :
    closedOfPFilter (pfilterOfSet (StoneSpectrum.evalPoint X '' Z)) =
      StoneSpectrum.evalPoint X '' Z :=
  closedOfPFilter_pfilterOfSet_of_isClosed
    (show IsClosed (StoneSpectrum.evalHomeomorph X '' Z) from
      (StoneSpectrum.evalHomeomorph X).isClosed_image.mpr hZ)

variable (X : Type*) [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [TotallyDisconnectedSpace X] [ConditionalSpace X]

/-- Spatial representation theorem for conditional spaces: `X` is isomorphic to
`StoneSpectrum (TopologicalSpace.Clopens X)` ($\mathsf{Es}(\mathsf{Co}(\mathfrak{X}))$) via
`StoneSpectrum.evalPoint X`. -/
noncomputable def evalEquiv :
    ConditionalSpaceEquiv X (StoneSpectrum (TopologicalSpace.Clopens X)) where
  toHomeomorph := StoneSpectrum.evalHomeomorph X
  map_rel_iff' x Z y := by
    change ConditionalSpace.rel x Z y ↔
      ConditionalSpace.rel (StoneSpectrum.evalPoint X x) (StoneSpectrum.evalPoint X '' Z)
        (StoneSpectrum.evalPoint X y)
    refine ⟨fun hrel ↦ ?_, fun hrel ↦ ?_⟩
    · rw [← pfilterOfSet_image_evalPoint_of_isClosed (mid_isClosed hrel),
        ConditionalAlgebra.stoneSpace_rel_closedOfPFilter_iff]
      rintro U ⟨V, hVZ, hVU⟩
      exact (StoneSpectrum.mem_evalPoint.mp hVU) Z
        ((mem_pfilterOfSet_image_evalPoint Z V).mp hVZ) y hrel
    · by_contra hnot
      by_cases hZcl : IsClosed Z
      · have hnot' : ¬ ∀ U : TopologicalSpace.Clopens X, Z ⊆ U → rel x U y :=
          fun hall ↦ hnot ((t3_clopen_approx x y hZcl).mpr hall)
        push Not at hnot'
        obtain ⟨U, hZU, hnrel⟩ := hnot'
        obtain ⟨V, hKV, hyV⟩ := exists_clopen_superset_notMem_of_isClosed
          (t1_closed_section x U.isClosed) hnrel
        have hVcon : V ∈ ConditionalAlgebra.conseqFilter (StoneSpectrum.evalPoint X x).toPFilter
            (pfilterOfSet (StoneSpectrum.evalPoint X '' Z)) :=
          ⟨U, (mem_pfilterOfSet_image_evalPoint Z U).mpr hZU,
            mem_clopens_condi_iff_rel_subset.mpr hKV⟩
        rw [← pfilterOfSet_image_evalPoint_of_isClosed hZcl,
          ConditionalAlgebra.stoneSpace_rel_closedOfPFilter_iff] at hrel
        exact hyV (hrel hVcon)
      · exact (show ¬ IsClosed (StoneSpectrum.evalHomeomorph X '' Z) from
          fun hc ↦ hZcl ((StoneSpectrum.evalHomeomorph X).isClosed_image.mp hc)) (mid_isClosed hrel)

lemma evalEquiv_def : (evalEquiv X).toHomeomorph = StoneSpectrum.evalHomeomorph X := rfl
@[simp, grind =] lemma evalEquiv_apply (x : X) : evalEquiv X x = StoneSpectrum.evalPoint X x := rfl
@[simp, grind =] lemma evalEquiv_symm_apply (u : StoneSpectrum (TopologicalSpace.Clopens X)) :
    (evalEquiv X).symm u = (StoneSpectrum.evalHomeomorph X).symm u := rfl
@[simp, grind =] lemma coe_evalEquiv_toHomeomorph :
    (evalEquiv X).toHomeomorph = StoneSpectrum.evalHomeomorph X := rfl

end SpatialRepresentation

end ConditionalSpace

end Papers.arxiv_2404_13480
