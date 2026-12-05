module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Chajda, Miroslav Kolařík, Helmut
   Länger, "Induced orthogonality in semilattices with 0 and in pseudocomplemented lattices and
   posets", arXiv:2404.13361, https://arxiv.org/abs/2404.13361, DOI:
   https://doi.org/10.1007/s11083-025-09696-y. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_13361.Defs
public import PaperLib.Order.Lattice.ModularHeightTwo
public import PaperLib.Order.Ortholattice.ReducedProduct
public import Mathlib.Data.Fintype.Order

/-!
# Induced Orthogonality in Meet-Semilattices with Zero

This module formalizes Section 2 of Chajda, Kolařík, and Länger, *Induced orthogonality in
semilattices with 0 and in pseudocomplemented lattices and posets* (`arXiv:2404.13361`,
`main.tex`, lines 82–302), over `Papers.arxiv_2404_13361.Defs`.

## Main declarations

- **Remark 2.1 (`rem1`) & erratum**: `orthoPolar_subset_iff_subset_orthoPolar`, `gc_orthoPolar`,
  `isClosed_setOf_eq_sInter`, `rem1_inter_polar_empty_ne`,
  `rem1_inter_polar_singleton_top_ne`, and the sharp repair `rem1_inter_polar_iff_bot_mem`.
- **Lemma 2.2 (`lem3`)**: `lem3_completeOrtholattice`, `lem3_iSup_eq_closure`, `lem3_coe_iSup`,
  and `lem3_coe_iInf`.
- **Example 2.3 (`ex1`)**: `Ex1Lattice` (the 9-element lattice $\mathbf{L}_1$), exact singleton
  polars `ex1_elemPolar_*`, `ex1_closed_eq_ofElemPolar`, and `ex1ClosedEquivCube`.
- **Theorem 2.4 (`th1`)**: `orthoPolar_eq_setOf_atoms`, `atomicPolarMap`, `th1OrderIso`,
  `th1Equiv`, and `completeAtomicBooleanAlgebraOfIsAtomic`.
- **Corollary 2.5**: `cor_modularM`, `cor_modularM_fin`, `cor_powerset`, and
  `cor_completeAtomicBooleanAlgebra`.
- **Theorem 2.6 & Corollary 2.7**: `prod_orthoPolar_eq_pi`, `prod_isClosed_iff`,
  `prodOrtholatticeEquiv`, `binaryProdOrtholatticeEquiv`, `cor_modularM_prod_powerset`, and
  `cor_modularM_prod_powerset_finSum`.

## Formalization Notes

- In `main.tex` line 112 (`rem1`), the paper asserts $A \cap A^\perp = \{0\}$ for all
  $A \subseteq S$. This fails whenever $0 \notin A$ (for example $A = \emptyset$, or $A = \{1\}$ in
  any nontrivial bounded order), where $A \cap A^\perp = \emptyset$. The sharp characterization is
  $A \cap A^\perp = \{0\} \iff 0 \in A$ (`rem1_inter_polar_iff_bot_mem`).
-/

public section

namespace Papers.arxiv_2404_13361

open scoped Ortholattice

/-! ### Helper equivalences for Boolean algebra / ortholattice isomorphisms -/

/-- Upgrade an order isomorphism between Boolean algebras to an `OrtholatticeEquiv`. -/
private def ortholatticeEquivOfBooleanOrderIso {A B : Type*} [BooleanAlgebra A] [BooleanAlgebra B]
    (e : A ≃o B) : A ≃ₒ B where
  toRelIso := e
  map_compl' a := map_compl' e a

/-- Lift an equivalence `α ≃ β` to an `OrtholatticeEquiv` `Set α ≃ₒ Set β`. -/
private def setOrtholatticeEquivCongr {α β : Type*} (e : α ≃ β) : Set α ≃ₒ Set β :=
  ortholatticeEquivOfBooleanOrderIso
    { toEquiv := Equiv.setCongr e
      map_rel_iff' := Set.image_subset_image_iff e.injective }

/-- Lift a pair of ortholattice equivalences to an ortholattice equivalence of products,
using `Ortholattice` instances on the products sharing coordinatewise `Compl`. -/
private def prodOrtholatticeEquivOfOrderIso {A₁ A₂ B₁ B₂ : Type*}
    [Ortholattice A₁] [Ortholattice A₂] [Ortholattice B₁] [Ortholattice B₂]
    [instA : Ortholattice (A₁ × A₂)] [instB : Ortholattice (B₁ × B₂)]
    (hleA : ∀ x y : A₁ × A₂, @LE.le _ instA.toLE x y ↔ x.1 ≤ y.1 ∧ x.2 ≤ y.2)
    (hleB : ∀ x y : B₁ × B₂, @LE.le _ instB.toLE x y ↔ x.1 ≤ y.1 ∧ x.2 ≤ y.2)
    (hcA : ∀ x : A₁ × A₂, @Compl.compl _ instA.toCompl x = (x.1ᶜ, x.2ᶜ))
    (hcB : ∀ y : B₁ × B₂, @Compl.compl _ instB.toCompl y = (y.1ᶜ, y.2ᶜ))
    (e₁ : A₁ ≃ₒ B₁) (e₂ : A₂ ≃ₒ B₂) : (A₁ × A₂) ≃ₒ (B₁ × B₂) where
  toFun p := (e₁ p.1, e₂ p.2)
  invFun q := (e₁.symm q.1, e₂.symm q.2)
  left_inv p := Prod.ext (e₁.symm_apply_apply p.1) (e₂.symm_apply_apply p.2)
  right_inv q := Prod.ext (e₁.apply_symm_apply q.1) (e₂.apply_symm_apply q.2)
  map_rel_iff' := fun {x y} ↦ by
    change @LE.le _ instB.toLE (e₁ x.1, e₂ x.2) (e₁ y.1, e₂ y.2) ↔ @LE.le _ instA.toLE x y
    rw [hleB, hleA, map_le_map_iff, map_le_map_iff]
  map_compl' x := by
    change (e₁ (@Compl.compl _ instA.toCompl x).1, e₂ (@Compl.compl _ instA.toCompl x).2) =
      @Compl.compl _ instB.toCompl (e₁ x.1, e₂ x.2)
    rw [hcA x, hcB, e₁.map_compl, e₂.map_compl]

/-! ### Section 2: Remark `rem1` (`L98-113`) and Case-1 Erratum (`L112`) -/

section Remark1

variable {α : Type*} [PartialOrder α] [OrderBot α]

/-- Symmetry of inclusion into orthogonal polars: `A ⊆ orthoPolar B ↔ B ⊆ orthoPolar A`. -/
theorem orthoPolar_subset_iff_subset_orthoPolar {A B : Set α} :
    A ⊆ orthoPolar B ↔ B ⊆ orthoPolar A := by
  constructor
  · intro h y hy
    rw [mem_orthoPolar_iff]
    exact fun x hx ↦ (mem_orthoPolar_iff.mp (h hx) y hy).symm
  · intro h x hx
    rw [mem_orthoPolar_iff]
    exact fun y hy ↦ (mem_orthoPolar_iff.mp (h hy) x hx).symm

/-- Antitone Galois connection `(·^\perp, ·^\perp)` between `(Set α)` and `(Set α)ᵒᵈ`. -/
theorem gc_orthoPolar :
    GaloisConnection (OrderDual.toDual ∘ (orthoPolar : Set α → Set α))
      (orthoPolar ∘ OrderDual.ofDual) := by
  intro A B
  exact orthoPolar_subset_iff_subset_orthoPolar

/-- The bottom element of `OrthogonalityClosed α` equals `ofOrthoPolar Set.univ`. -/
theorem rem1_bot_eq_ofOrthoPolar_univ :
    (⊥ : OrthogonalityClosed α) = OrthogonalityClosed.ofOrthoPolar Set.univ :=
  OrthogonalityClosed.ext (by simp)

/-- The top element of `OrthogonalityClosed α` equals `ofOrthoPolar ∅`. -/
theorem rem1_top_eq_ofOrthoPolar_empty :
    (⊤ : OrthogonalityClosed α) = OrthogonalityClosed.ofOrthoPolar ∅ :=
  OrthogonalityClosed.ext (by simp)

/-- A subset `A : Set α` is closed iff it is the intersection of some family of singleton
polars `elemPolar x`. -/
theorem isClosed_iff_exists_subset_range_elemPolar_sInter {A : Set α} :
    (orthoClosure α).IsClosed A ↔ ∃ T ⊆ Set.range (elemPolar (α := α)), A = ⋂₀ T := by
  constructor
  · intro hA
    refine ⟨elemPolar '' orthoPolar A, Set.image_subset_range _ _, ?_⟩
    rw [Set.sInter_image, ← orthoPolar_eq_iInter_elemPolar, isClosed_orthoClosure_iff.mp hA]
  · rintro ⟨T, hT, rfl⟩
    refine isClosed_sInter fun B hB ↦ ?_
    rcases hT hB with ⟨x, rfl⟩
    exact isClosed_elemPolar x

/-- Any collection `ℱ : Set (Set α)` containing all singleton polars and closed under
arbitrary intersections contains every closed subset. -/
theorem mem_of_isClosed_of_range_elemPolar_subset_of_sInter {ℱ : Set (Set α)}
    (hrange : Set.range (elemPolar (α := α)) ⊆ ℱ) (hsInter : ∀ T ⊆ ℱ, ⋂₀ T ∈ ℱ)
    {A : Set α} (hA : (orthoClosure α).IsClosed A) : A ∈ ℱ := by
  rcases isClosed_iff_exists_subset_range_elemPolar_sInter.mp hA with ⟨T, hT, rfl⟩
  exact hsInter T (hT.trans hrange)

/-- The family of closed subsets is the smallest subset of `Set α` containing `Set.range elemPolar`
and closed under arbitrary intersections. -/
theorem isClosed_setOf_eq_sInter :
    {A : Set α | (orthoClosure α).IsClosed A} =
      ⋂₀ {ℱ : Set (Set α) | Set.range (elemPolar (α := α)) ⊆ ℱ ∧ ∀ T ⊆ ℱ, ⋂₀ T ∈ ℱ} := by
  refine Set.Subset.antisymm ?_ ?_
  · intro A hA
    rw [Set.mem_sInter]
    rintro ℱ ⟨hrange, hsInter⟩
    exact mem_of_isClosed_of_range_elemPolar_subset_of_sInter hrange hsInter hA
  · refine Set.sInter_subset_of_mem ⟨?_, ?_⟩
    · rintro _ ⟨x, rfl⟩
      exact isClosed_elemPolar x
    · exact fun _ hT ↦ isClosed_sInter hT

/-- The image of `OrthogonalityClosed α` in `Set α` is the least `sInter`-closed family
containing all singleton polars. -/
theorem range_coe_orthogonalityClosed_eq_sInter :
    Set.range ((↑) : OrthogonalityClosed α → Set α) =
      ⋂₀ {ℱ : Set (Set α) | Set.range (elemPolar (α := α)) ⊆ ℱ ∧ ∀ T ⊆ ℱ, ⋂₀ T ∈ ℱ} := by
  rw [← isClosed_setOf_eq_sInter]
  ext A
  exact ⟨fun ⟨C, hC⟩ ↦ hC ▸ C.isClosed, fun hA ↦ ⟨⟨A, hA⟩, rfl⟩⟩

/-- Counterexample to `A ∩ A^\perp = {⊥}` (`main.tex` line 112): for `A = ∅`,
`∅ ∩ orthoPolar ∅ ≠ {⊥}` in every poset with `⊥`. -/
theorem rem1_inter_polar_empty_ne :
    (∅ : Set α) ∩ orthoPolar (∅ : Set α) ≠ ({⊥} : Set α) := by
  intro h
  have hmem : (⊥ : α) ∈ (∅ : Set α) ∩ orthoPolar (∅ : Set α) := h ▸ Set.mem_singleton ⊥
  exact hmem.1

/-- Nonempty counterexample to `A ∩ A^\perp = {⊥}` (`main.tex` line 112): in any nontrivial
bounded poset, `{⊤} ∩ orthoPolar {⊤} ≠ {⊥}`. -/
theorem rem1_inter_polar_singleton_top_ne {β : Type*} [PartialOrder β] [BoundedOrder β]
    [Nontrivial β] : ({⊤} : Set β) ∩ orthoPolar ({⊤} : Set β) ≠ ({⊥} : Set β) := by
  intro h
  have hmem : (⊥ : β) ∈ ({⊤} : Set β) ∩ orthoPolar ({⊤} : Set β) := h ▸ Set.mem_singleton ⊥
  exact bot_ne_top (Set.mem_singleton_iff.mp hmem.1)

/-- Whenever `⊥ ∉ A`, the intersection `A ∩ orthoPolar A` is empty. -/
theorem rem1_inter_polar_eq_empty_of_bot_not_mem {A : Set α} (hbot : (⊥ : α) ∉ A) :
    A ∩ orthoPolar A = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  rintro x hx
  have hxbot : x = ⊥ := Set.mem_singleton_iff.mp (inter_orthoPolar_subset_singleton_bot A hx)
  exact hbot (hxbot ▸ hx.1)

/-- Sharp repair of `main.tex` line 112: `A ∩ orthoPolar A = {⊥}` holds if and only if
`⊥ ∈ A`. -/
theorem rem1_inter_polar_iff_bot_mem {A : Set α} :
    A ∩ orthoPolar A = {⊥} ↔ (⊥ : α) ∈ A := by
  constructor
  · intro h
    have hmem : (⊥ : α) ∈ A ∩ orthoPolar A := h ▸ Set.mem_singleton ⊥
    exact hmem.1
  · exact inter_orthoPolar_eq_singleton_bot_of_bot_mem

end Remark1

/-! ### Section 2: Lemma `lem3` (`L117-128`) -/

section Lemma3

/-- Lemma 2.2 (`lem3`): for any meet-semilattice `S` with `0`, `OrthogonalityClosed S` is a
`CompleteOrtholattice`. -/
@[instance_reducible]
def lem3_completeOrtholattice (S : Type*) [SemilatticeInf S] [OrderBot S] :
    CompleteOrtholattice (OrthogonalityClosed S) :=
  inferInstance

variable {S : Type*} [SemilatticeInf S] [OrderBot S]

/-- Orthogonality in a meet-semilattice with `0` coincides with `x ⊓ y = ⊥`. -/
theorem semilattice_disjoint_iff {x y : S} : Disjoint x y ↔ x ⊓ y = ⊥ :=
  disjoint_iff

/-- Membership in `orthoPolar A` in terms of `x ⊓ y = ⊥`. -/
theorem mem_orthoPolar_iff_inf_eq_bot {A : Set S} {x : S} :
    x ∈ orthoPolar A ↔ ∀ y ∈ A, x ⊓ y = ⊥ := by
  simp [disjoint_iff]

/-- Membership in `elemPolar a` in terms of `x ⊓ a = ⊥`. -/
theorem mem_elemPolar_iff_inf_eq_bot {a x : S} :
    x ∈ elemPolar a ↔ x ⊓ a = ⊥ := by
  simp [disjoint_iff]

/-- Disjointness in `OrthogonalityClosed S` coincides with `x ⊓ y = ⊥`. -/
theorem lem3_disjoint_iff {x y : OrthogonalityClosed S} : Disjoint x y ↔ x ⊓ y = ⊥ :=
  disjoint_iff

/-- Supremum formula in `OrthogonalityClosed S`: `⨆ i, A i = closure (⋃ i, A i)`. -/
theorem lem3_iSup_eq_closure {ι : Sort*} (A : ι → OrthogonalityClosed S) :
    (⨆ i, A i) = OrthogonalityClosed.closure (⋃ i, (A i : Set S)) :=
  OrthogonalityClosed.ext (by simp)

/-- Underlying set of `⨆ i, A i` in `OrthogonalityClosed S`. -/
theorem lem3_coe_iSup {ι : Sort*} (A : ι → OrthogonalityClosed S) :
    ((⨆ i, A i : OrthogonalityClosed S) : Set S) = orthoPolar (orthoPolar (⋃ i, (A i : Set S))) :=
  OrthogonalityClosed.coe_iSup A

/-- Underlying set of `⨅ i, A i` in `OrthogonalityClosed S`. -/
theorem lem3_coe_iInf {ι : Sort*} (A : ι → OrthogonalityClosed S) :
    ((⨅ i, A i : OrthogonalityClosed S) : Set S) = ⋂ i, (A i : Set S) :=
  OrthogonalityClosed.coe_iInf A

end Lemma3

/-! ### Section 2: Example `ex1` (`L141-215`, Figs. 1 & 2) -/

/-- The 9-element lattice $\mathbf{L}_1$ from Example 2.3 (`ex1`, Fig. 1). -/
inductive Ex1Lattice : Type
  /-- Bottom element `0`. -/
  | bot
  /-- Atom `a`. -/
  | a
  /-- Atom `b`. -/
  | b
  /-- Element `c = a ⊔ b`. -/
  | c
  /-- Atom `d`. -/
  | d
  /-- Element `e = a ⊔ d`. -/
  | e
  /-- Element `f = b ⊔ d`. -/
  | f
  /-- Element `g` covering `d` and covered by `1`. -/
  | g
  /-- Top element `1`. -/
  | top

namespace Ex1Lattice

/-- Explicit kernel-reducible `DecidableEq` on `Ex1Lattice`. -/
instance instDecidableEq : DecidableEq Ex1Lattice
  | .bot, .bot => isTrue rfl | .a, .a => isTrue rfl | .b, .b => isTrue rfl
  | .c, .c => isTrue rfl | .d, .d => isTrue rfl | .e, .e => isTrue rfl
  | .f, .f => isTrue rfl | .g, .g => isTrue rfl | .top, .top => isTrue rfl
  | .bot, .a | .bot, .b | .bot, .c | .bot, .d | .bot, .e | .bot, .f | .bot, .g | .bot, .top
  | .a, .bot | .a, .b | .a, .c | .a, .d | .a, .e | .a, .f | .a, .g | .a, .top
  | .b, .bot | .b, .a | .b, .c | .b, .d | .b, .e | .b, .f | .b, .g | .b, .top
  | .c, .bot | .c, .a | .c, .b | .c, .d | .c, .e | .c, .f | .c, .g | .c, .top
  | .d, .bot | .d, .a | .d, .b | .d, .c | .d, .e | .d, .f | .d, .g | .d, .top
  | .e, .bot | .e, .a | .e, .b | .e, .c | .e, .d | .e, .f | .e, .g | .e, .top
  | .f, .bot | .f, .a | .f, .b | .f, .c | .f, .d | .f, .e | .f, .g | .f, .top
  | .g, .bot | .g, .a | .g, .b | .g, .c | .g, .d | .g, .e | .g, .f | .g, .top
  | .top, .bot | .top, .a | .top, .b | .top, .c | .top, .d | .top, .e | .top, .f
  | .top, .g => isFalse (fun h ↦ nomatch h)

/-- `Fintype` instance for `Ex1Lattice`. -/
instance instFintype : Fintype Ex1Lattice where
  elems := ⟨{.bot, .a, .b, .c, .d, .e, .f, .g, .top}, by decide⟩
  complete x := by cases x <;> decide

/-- Boolean order relation on `Ex1Lattice` matching Fig. 1. -/
def leBool : Ex1Lattice → Ex1Lattice → Bool
  | .bot, _ => true
  | _, .top => true
  | .a, .a | .a, .c | .a, .e => true
  | .b, .b | .b, .c | .b, .f => true
  | .d, .d | .d, .e | .d, .f | .d, .g => true
  | .c, .c | .e, .e | .f, .f | .g, .g => true
  | _, _ => false

/-- Join operation on `Ex1Lattice`. -/
def supOp : Ex1Lattice → Ex1Lattice → Ex1Lattice
  | .bot, y => y
  | x, .bot => x
  | .top, _ => .top
  | _, .top => .top
  | .a, .a => .a
  | .a, .b => .c | .b, .a => .c
  | .a, .c => .c | .c, .a => .c
  | .a, .d => .e | .d, .a => .e
  | .a, .e => .e | .e, .a => .e
  | .b, .b => .b
  | .b, .c => .c | .c, .b => .c
  | .b, .d => .f | .d, .b => .f
  | .b, .f => .f | .f, .b => .f
  | .c, .c => .c
  | .d, .d => .d
  | .d, .e => .e | .e, .d => .e
  | .d, .f => .f | .f, .d => .f
  | .d, .g => .g | .g, .d => .g
  | .e, .e => .e
  | .f, .f => .f
  | .g, .g => .g
  | _, _ => .top

/-- Meet operation on `Ex1Lattice`. -/
def infOp : Ex1Lattice → Ex1Lattice → Ex1Lattice
  | .bot, _ => .bot
  | _, .bot => .bot
  | .top, y => y
  | x, .top => x
  | .a, .a | .a, .c | .c, .a | .a, .e | .e, .a => .a
  | .b, .b | .b, .c | .c, .b | .b, .f | .f, .b => .b
  | .c, .c => .c
  | .c, .e | .e, .c => .a
  | .c, .f | .f, .c => .b
  | .d, .d | .d, .e | .e, .d | .d, .f | .f, .d | .d, .g | .g, .d => .d
  | .e, .e => .e
  | .e, .f | .f, .e | .e, .g | .g, .e | .f, .g | .g, .f => .d
  | .f, .f => .f
  | .g, .g => .g
  | _, _ => .bot

/-- Bottom element of `Ex1Lattice`. -/
instance instBot : Bot Ex1Lattice := ⟨.bot⟩

/-- Top element of `Ex1Lattice`. -/
instance instTop : Top Ex1Lattice := ⟨.top⟩

/-- Partial order on `Ex1Lattice`. -/
instance instPartialOrder : PartialOrder Ex1Lattice where
  le x y := leBool x y = true
  lt x y := leBool x y = true ∧ ¬ leBool y x = true
  le_refl x := by cases x <;> rfl
  le_trans x y z := by cases x <;> cases y <;> cases z <;> decide
  le_antisymm x y := by cases x <;> cases y <;> decide
  lt_iff_le_not_ge _ _ := Iff.rfl

/-- Decidable `≤` on `Ex1Lattice`. -/
instance instDecidableLE : DecidableRel (· ≤ · : Ex1Lattice → Ex1Lattice → Prop) :=
  fun x y ↦ inferInstanceAs (Decidable (leBool x y = true))

/-- Decidable `<` on `Ex1Lattice`. -/
instance instDecidableLT : DecidableRel (· < · : Ex1Lattice → Ex1Lattice → Prop) :=
  fun x y ↦ inferInstanceAs (Decidable (leBool x y = true ∧ ¬ leBool y x = true))

/-- Definitional characterization of `≤` on `Ex1Lattice`. -/
lemma le_def {x y : Ex1Lattice} : x ≤ y ↔ leBool x y = true := by rfl

/-- Bounded order on `Ex1Lattice`. -/
instance instBoundedOrder : BoundedOrder Ex1Lattice where
  bot := .bot
  bot_le x := by cases x <;> rfl
  top := .top
  le_top x := by cases x <;> rfl

/-- `⊥` in `Ex1Lattice` is `Ex1Lattice.bot`. -/
@[simp] lemma bot_eq : (⊥ : Ex1Lattice) = .bot := by rfl

/-- `⊤` in `Ex1Lattice` is `Ex1Lattice.top`. -/
@[simp] lemma top_eq : (⊤ : Ex1Lattice) = .top := by rfl

/-- Lattice structure on `Ex1Lattice`. -/
instance instLattice : Lattice Ex1Lattice where
  sup := supOp
  le_sup_left x y := by cases x <;> cases y <;> decide
  le_sup_right x y := by cases x <;> cases y <;> decide
  sup_le x y z := by cases x <;> cases y <;> cases z <;> decide
  inf := infOp
  inf_le_left x y := by cases x <;> cases y <;> decide
  inf_le_right x y := by cases x <;> cases y <;> decide
  le_inf x y z := by cases x <;> cases y <;> cases z <;> decide

/-- Definitional unfolding of `⊔` on `Ex1Lattice`. -/
lemma sup_def (x y : Ex1Lattice) : x ⊔ y = supOp x y := by rfl

/-- Definitional unfolding of `⊓` on `Ex1Lattice`. -/
lemma inf_def (x y : Ex1Lattice) : x ⊓ y = infOp x y := by rfl

/-- Map each element of `Ex1Lattice` to the 3-bit indicator of atoms `{a, b, d}` below it. -/
private def atomMask : Ex1Lattice → Bool × Bool × Bool
  | .bot => (false, false, false)
  | .a => (true, false, false)
  | .b => (false, true, false)
  | .d | .g => (false, false, true)
  | .c => (true, true, false)
  | .e => (true, false, true)
  | .f => (false, true, true)
  | .top => (true, true, true)

/-- Recover an element of `Ex1Lattice` representing a 3-bit atom mask. -/
private def ofAtomMask : Bool × Bool × Bool → Ex1Lattice
  | (false, false, false) => .bot
  | (true, false, false) => .a
  | (false, true, false) => .b
  | (false, false, true) => .d
  | (true, true, false) => .c
  | (true, false, true) => .e
  | (false, true, true) => .f
  | (true, true, true) => .top

/-- Combine two elements of `Ex1Lattice` so that `(polarMeet x y)^\perp = x^\perp ∩ y^\perp`. -/
private def polarMeet (x y : Ex1Lattice) : Ex1Lattice :=
  let m := atomMask x
  let n := atomMask y
  ofAtomMask (m.1 || n.1, m.2.1 || n.2.1, m.2.2 || n.2.2)

private lemma elemPolar_inter_elemPolar (x y : Ex1Lattice) :
    elemPolar x ∩ elemPolar y = elemPolar (polarMeet x y) := by
  ext z
  simp only [Set.mem_inter_iff, mem_elemPolar_iff_inf_eq_bot, inf_def, bot_eq]
  cases x <;> cases y <;> cases z <;> decide

end Ex1Lattice

/-- Exact cover relations of `Ex1Lattice` (`main.tex` Fig. 1). -/
theorem ex1_covers :
    Ex1Lattice.a ⋖ Ex1Lattice.c ∧ Ex1Lattice.a ⋖ Ex1Lattice.e ∧
      Ex1Lattice.b ⋖ Ex1Lattice.c ∧ Ex1Lattice.b ⋖ Ex1Lattice.f ∧
      Ex1Lattice.d ⋖ Ex1Lattice.e ∧ Ex1Lattice.d ⋖ Ex1Lattice.g ∧
      Ex1Lattice.d ⋖ Ex1Lattice.f ∧ Ex1Lattice.c ⋖ Ex1Lattice.top ∧
      Ex1Lattice.e ⋖ Ex1Lattice.top ∧ Ex1Lattice.g ⋖ Ex1Lattice.top ∧
      Ex1Lattice.f ⋖ Ex1Lattice.top := by
  have hcov : ∀ x y : Ex1Lattice,
      x < y → (∀ z : Ex1Lattice, ¬ (x < z ∧ z < y)) → x ⋖ y := fun x y hlt h ↦
    ⟨hlt, fun z hxz hzy ↦ h z ⟨hxz, hzy⟩⟩
  refine ⟨hcov _ _ (by decide) (by decide), hcov _ _ (by decide) (by decide),
    hcov _ _ (by decide) (by decide), hcov _ _ (by decide) (by decide),
    hcov _ _ (by decide) (by decide), hcov _ _ (by decide) (by decide),
    hcov _ _ (by decide) (by decide), hcov _ _ (by decide) (by decide),
    hcov _ _ (by decide) (by decide), hcov _ _ (by decide) (by decide),
    hcov _ _ (by decide) (by decide)⟩

/-- Atoms of `Ex1Lattice` are precisely `a`, `b`, and `d`. -/
theorem ex1_isAtom_iff {x : Ex1Lattice} :
    IsAtom x ↔ x = .a ∨ x = .b ∨ x = .d := by
  constructor
  · intro ⟨hne, hlt⟩
    cases x with
    | bot => exact absurd Ex1Lattice.bot_eq.symm hne
    | a => exact Or.inl rfl
    | b => exact Or.inr (Or.inl rfl)
    | d => exact Or.inr (Or.inr rfl)
    | c => exact absurd (hlt Ex1Lattice.a (by decide)) (by decide)
    | e => exact absurd (hlt Ex1Lattice.a (by decide)) (by decide)
    | f => exact absurd (hlt Ex1Lattice.b (by decide)) (by decide)
    | g => exact absurd (hlt Ex1Lattice.d (by decide)) (by decide)
    | top => exact absurd (hlt Ex1Lattice.a (by decide)) (by decide)
  · rintro (rfl | rfl | rfl)
    · refine ⟨by decide, fun z hlt ↦ ?_⟩
      cases z <;> first | exact Ex1Lattice.bot_eq.symm | exact absurd hlt (by decide)
    · refine ⟨by decide, fun z hlt ↦ ?_⟩
      cases z <;> first | exact Ex1Lattice.bot_eq.symm | exact absurd hlt (by decide)
    · refine ⟨by decide, fun z hlt ↦ ?_⟩
      cases z <;> first | exact Ex1Lattice.bot_eq.symm | exact absurd hlt (by decide)

/-- `elemPolar Ex1Lattice.bot = Set.univ`. -/
theorem ex1_elemPolar_bot : elemPolar Ex1Lattice.bot = Set.univ := by
  rw [← Ex1Lattice.bot_eq, elemPolar_bot]

/-- `elemPolar Ex1Lattice.a = {.bot, .b, .d, .f, .g}`. -/
theorem ex1_elemPolar_a :
    elemPolar Ex1Lattice.a = {.bot, .b, .d, .f, .g} := by
  ext z
  simp only [mem_elemPolar_iff_inf_eq_bot, Ex1Lattice.inf_def, Ex1Lattice.bot_eq,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  cases z <;> decide

/-- `elemPolar Ex1Lattice.b = {.bot, .a, .d, .e, .g}`. -/
theorem ex1_elemPolar_b :
    elemPolar Ex1Lattice.b = {.bot, .a, .d, .e, .g} := by
  ext z
  simp only [mem_elemPolar_iff_inf_eq_bot, Ex1Lattice.inf_def, Ex1Lattice.bot_eq,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  cases z <;> decide

/-- `elemPolar Ex1Lattice.c = Set.Iic Ex1Lattice.g`. -/
theorem ex1_elemPolar_c : elemPolar Ex1Lattice.c = Set.Iic Ex1Lattice.g := by
  ext z
  simp only [mem_elemPolar_iff_inf_eq_bot, Ex1Lattice.inf_def, Ex1Lattice.bot_eq,
    Set.mem_Iic, Ex1Lattice.le_def]
  cases z <;> decide

/-- `elemPolar Ex1Lattice.d = Set.Iic Ex1Lattice.c`. -/
theorem ex1_elemPolar_d : elemPolar Ex1Lattice.d = Set.Iic Ex1Lattice.c := by
  ext z
  simp only [mem_elemPolar_iff_inf_eq_bot, Ex1Lattice.inf_def, Ex1Lattice.bot_eq,
    Set.mem_Iic, Ex1Lattice.le_def]
  cases z <;> decide

/-- `elemPolar Ex1Lattice.g = Set.Iic Ex1Lattice.c`. -/
theorem ex1_elemPolar_g : elemPolar Ex1Lattice.g = Set.Iic Ex1Lattice.c := by
  ext z
  simp only [mem_elemPolar_iff_inf_eq_bot, Ex1Lattice.inf_def, Ex1Lattice.bot_eq,
    Set.mem_Iic, Ex1Lattice.le_def]
  cases z <;> decide

/-- `elemPolar Ex1Lattice.e = Set.Iic Ex1Lattice.b`. -/
theorem ex1_elemPolar_e : elemPolar Ex1Lattice.e = Set.Iic Ex1Lattice.b := by
  ext z
  simp only [mem_elemPolar_iff_inf_eq_bot, Ex1Lattice.inf_def, Ex1Lattice.bot_eq,
    Set.mem_Iic, Ex1Lattice.le_def]
  cases z <;> decide

/-- `elemPolar Ex1Lattice.f = Set.Iic Ex1Lattice.a`. -/
theorem ex1_elemPolar_f : elemPolar Ex1Lattice.f = Set.Iic Ex1Lattice.a := by
  ext z
  simp only [mem_elemPolar_iff_inf_eq_bot, Ex1Lattice.inf_def, Ex1Lattice.bot_eq,
    Set.mem_Iic, Ex1Lattice.le_def]
  cases z <;> decide

/-- `elemPolar Ex1Lattice.top = {.bot}`. -/
theorem ex1_elemPolar_top : elemPolar Ex1Lattice.top = {.bot} := by
  rw [← Ex1Lattice.top_eq, elemPolar_top, Ex1Lattice.bot_eq]

/-- Every closed subset of `Ex1Lattice` is a singleton polar `ofElemPolar x`. -/
theorem ex1_closed_eq_ofElemPolar (A : OrthogonalityClosed Ex1Lattice) :
    ∃ x : Ex1Lattice, A = OrthogonalityClosed.ofElemPolar x := by
  classical
  have hS : ∀ s : Finset Ex1Lattice, ∃ x : Ex1Lattice, (⋂ y ∈ s, elemPolar y) = elemPolar x := by
    intro s
    refine Finset.induction_on s ⟨.bot, ?_⟩ ?_
    · simp [ex1_elemPolar_bot]
    rintro y t _ ⟨x, hx⟩
    rw [Finset.set_biInter_insert, hx]
    exact ⟨Ex1Lattice.polarMeet y x, Ex1Lattice.elemPolar_inter_elemPolar y x⟩
  let s : Finset Ex1Lattice := Finset.univ.filter (· ∈ orthoPolar (A : Set Ex1Lattice))
  rcases hS s with ⟨x, hx⟩
  refine ⟨x, OrthogonalityClosed.ext ?_⟩
  have hA : (A : Set Ex1Lattice) = orthoPolar (orthoPolar (A : Set Ex1Lattice)) :=
    (isClosed_orthoClosure_iff.mp A.isClosed).symm
  rw [hA, orthoPolar_eq_iInter_elemPolar]
  have hs : (⋂ y ∈ orthoPolar (A : Set Ex1Lattice), elemPolar y) = ⋂ y ∈ s, elemPolar y := by
    ext z
    simp [s]
  rw [hs, hx, OrthogonalityClosed.coe_ofElemPolar]

/-- Map `Fin 3` to the three atoms `a`, `b`, `d` of `Ex1Lattice`. -/
def ex1Atom : Fin 3 → Ex1Lattice
  | 0 => .a
  | 1 => .b
  | 2 => .d

private lemma mem_ofElemPolar_ex1_iff {x z : Ex1Lattice} :
    z ∈ OrthogonalityClosed.ofElemPolar x ↔ z ⊓ x = ⊥ := by
  rw [← OrthogonalityClosed.mem_coe, OrthogonalityClosed.coe_ofElemPolar,
    mem_elemPolar_iff_inf_eq_bot]

private lemma mem_compl_ofElemPolar_ex1_iff {x z : Ex1Lattice} :
    z ∈ (OrthogonalityClosed.ofElemPolar x)ᶜ ↔ ∀ y : Ex1Lattice, y ⊓ x = ⊥ → z ⊓ y = ⊥ := by
  rw [← OrthogonalityClosed.mem_coe, OrthogonalityClosed.coe_compl,
    OrthogonalityClosed.coe_ofElemPolar, mem_orthoPolar_iff_inf_eq_bot]
  simp only [mem_elemPolar_iff_inf_eq_bot]

/-- Ortholattice isomorphism `OrthogonalityClosed Ex1Lattice ≃ₒ Set (Fin 3)` (Fig. 2). -/
def ex1ClosedEquivCube : OrthogonalityClosed Ex1Lattice ≃ₒ Set (Fin 3) :=
  let toFun (A : OrthogonalityClosed Ex1Lattice) : Set (Fin 3) := {i : Fin 3 | ex1Atom i ∈ A}
  let invFun (s : Set (Fin 3)) : OrthogonalityClosed Ex1Lattice :=
    OrthogonalityClosed.ofOrthoPolar (ex1Atom '' sᶜ)
  have hle_inv : ∀ {s t : Set (Fin 3)}, s ⊆ t ↔ invFun s ≤ invFun t := by
    intro s t
    constructor
    · intro hst z hz
      rw [OrthogonalityClosed.coe_ofOrthoPolar, mem_orthoPolar_iff] at hz ⊢
      rintro y ⟨j, hj, rfl⟩
      exact hz (ex1Atom j) ⟨j, fun hjs ↦ hj (hst hjs), rfl⟩
    · intro hst i his
      by_contra hin
      have hi_mem : ex1Atom i ∈ (invFun s : Set Ex1Lattice) := by
        rw [OrthogonalityClosed.coe_ofOrthoPolar, mem_orthoPolar_iff_inf_eq_bot]
        rintro _ ⟨j, hjs, rfl⟩
        have hij : i ≠ j := fun h ↦ hjs (h ▸ his)
        fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide
      have hcontra := hst hi_mem
      dsimp [invFun] at hcontra
      rw [OrthogonalityClosed.coe_ofOrthoPolar, mem_orthoPolar_iff_inf_eq_bot] at hcontra
      have hself := hcontra (ex1Atom i) ⟨i, hin, rfl⟩
      fin_cases i <;> exact absurd hself (by decide)
  have hright : ∀ s : Set (Fin 3), toFun (invFun s) = s := by
    intro s
    ext i
    simp only [toFun, invFun, Set.mem_ofPred_eq]
    rw [← OrthogonalityClosed.mem_coe, OrthogonalityClosed.coe_ofOrthoPolar,
      mem_orthoPolar_iff_inf_eq_bot]
    constructor
    · intro h
      by_contra his
      have hself := h (ex1Atom i) ⟨i, his, rfl⟩
      fin_cases i <;> exact absurd hself (by decide)
    · rintro his _ ⟨j, hj, rfl⟩
      have hij : i ≠ j := fun h ↦ hj (h ▸ his)
      fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide
  have hleft : ∀ A : OrthogonalityClosed Ex1Lattice, invFun (toFun A) = A := by
    intro A
    rcases ex1_closed_eq_ofElemPolar A with ⟨x, rfl⟩
    ext z
    simp only [invFun, toFun, OrthogonalityClosed.coe_ofOrthoPolar,
      mem_orthoPolar_iff_inf_eq_bot, Set.mem_image, Set.mem_compl_iff, Set.mem_ofPred_eq,
      forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    rw [OrthogonalityClosed.mem_coe, mem_ofElemPolar_ex1_iff]
    simp only [mem_ofElemPolar_ex1_iff, Ex1Lattice.inf_def, Ex1Lattice.bot_eq]
    have hfin : (∀ i : Fin 3, ¬ (ex1Atom i).infOp x = .bot → z.infOp (ex1Atom i) = .bot) ↔
        (¬ (ex1Atom 0).infOp x = .bot → z.infOp (ex1Atom 0) = .bot) ∧
        (¬ (ex1Atom 1).infOp x = .bot → z.infOp (ex1Atom 1) = .bot) ∧
        (¬ (ex1Atom 2).infOp x = .bot → z.infOp (ex1Atom 2) = .bot) :=
      ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i ↦ by fin_cases i <;> assumption⟩
    rw [hfin]
    simp only [ex1Atom]
    cases x <;> cases z <;> decide
  have hcompl : ∀ A : OrthogonalityClosed Ex1Lattice, toFun Aᶜ = (toFun A)ᶜ := by
    intro A
    rcases ex1_closed_eq_ofElemPolar A with ⟨x, rfl⟩
    ext i
    simp only [toFun, Set.mem_compl_iff, Set.mem_ofPred_eq, mem_compl_ofElemPolar_ex1_iff,
      mem_ofElemPolar_ex1_iff, Ex1Lattice.inf_def, Ex1Lattice.bot_eq]
    fin_cases i <;> simp only [ex1Atom] <;> cases x <;> decide
  { toFun := toFun
    invFun := invFun
    left_inv := hleft
    right_inv := hright
    map_rel_iff' := by
      intro A B
      change toFun A ⊆ toFun B ↔ A ≤ B
      have h := hle_inv (s := toFun A) (t := toFun B)
      rwa [hleft A, hleft B] at h
    map_compl' := hcompl }

/-- Evaluation of `ex1ClosedEquivCube`. -/
@[simp]
theorem ex1ClosedEquivCube_apply (A : OrthogonalityClosed Ex1Lattice) :
    ex1ClosedEquivCube A = {i : Fin 3 | ex1Atom i ∈ A} := by
  rfl

/-- Inverse evaluation of `ex1ClosedEquivCube`. -/
@[simp]
theorem ex1ClosedEquivCube_symm_apply (s : Set (Fin 3)) :
    ex1ClosedEquivCube.symm s = OrthogonalityClosed.ofOrthoPolar (ex1Atom '' sᶜ) := by
  rfl

/-! ### Section 2: Theorem `th1` (`L247-265`) -/

section Theorem1

variable {S : Type*} [SemilatticeInf S] [OrderBot S] [IsAtomic S]

/-- Intermediate polar identity (`main.tex` lines 252–256): in an atomic meet-semilattice with `0`,
`x ∈ orthoPolar A` iff `x` lies above no atom `y` that lies below some element of `A`. -/
theorem orthoPolar_eq_setOf_atoms (A : Set S) :
    orthoPolar A =
      {x : S | ∀ y : {a : S // IsAtom a}, (∃ c ∈ A, (y : S) ≤ c) → ¬ ((y : S) ≤ x)} := by
  ext x
  simp only [mem_orthoPolar_iff_inf_eq_bot, Set.mem_ofPred_eq]
  constructor
  · rintro hx ⟨y, hy⟩ ⟨c, hcA, hyc⟩ hyx
    have hyle : y ≤ x ⊓ c := le_inf hyx hyc
    rw [hx c hcA, le_bot_iff] at hyle
    exact hy.1 hyle
  · intro hx d hdA
    by_contra hne
    rcases IsAtomic.eq_bot_or_exists_atom_le (x ⊓ d) with hbot | ⟨y, hy, hyxd⟩
    · exact hne hbot
    · exact hx ⟨y, hy⟩ ⟨d, hdA, hyxd.trans inf_le_right⟩ (hyxd.trans inf_le_left)

/-- The map `f(C) = {x ∈ S | ∀ y ∉ C, ¬ (y ≤ x)}` sending subsets of atoms of `S` to
`OrthogonalityClosed S` (`main.tex` lines 257–258). -/
def atomicPolarMap (C : Set {a : S // IsAtom a}) : OrthogonalityClosed S where
  carrier := {x : S | ∀ y ∉ C, ¬ ((y : S) ≤ x)}
  isClosed' := by
    have heq : {x : S | ∀ y ∉ C, ¬ ((y : S) ≤ x)} = orthoPolar ((↑) '' Cᶜ) := by
      rw [orthoPolar_eq_setOf_atoms]
      ext x
      simp only [Set.mem_ofPred_eq]
      constructor
      · rintro hx y ⟨c, ⟨z, hzC, rfl⟩, hyz⟩
        have hyz_eq : y = z := Subtype.ext ((z.2.le_iff.mp hyz).resolve_left y.2.1)
        exact hx y (hyz_eq ▸ hzC)
      · intro hx y hyC
        exact hx y ⟨y.1, ⟨y, hyC, rfl⟩, le_rfl⟩
    rw [heq]
    exact isClosed_orthoPolar _

/-- Definitional carrier of `atomicPolarMap C`. -/
@[simp, norm_cast]
lemma coe_atomicPolarMap (C : Set {a : S // IsAtom a}) :
    (atomicPolarMap C : Set S) = {x : S | ∀ y ∉ C, ¬ ((y : S) ≤ x)} := by
  rfl

/-- Membership characterization for `atomicPolarMap C`. -/
@[simp]
lemma mem_atomicPolarMap_iff {C : Set {a : S // IsAtom a}} {x : S} :
    x ∈ atomicPolarMap C ↔ ∀ y ∉ C, ¬ ((y : S) ≤ x) := by
  rfl

/-- `atomicPolarMap C` equals the polar of the complement of `C` inside `S`. -/
theorem atomicPolarMap_eq_ofOrthoPolar (C : Set {a : S // IsAtom a}) :
    atomicPolarMap C = OrthogonalityClosed.ofOrthoPolar ((↑) '' Cᶜ) := by
  ext x
  rw [OrthogonalityClosed.mem_coe, mem_atomicPolarMap_iff, OrthogonalityClosed.coe_ofOrthoPolar,
    orthoPolar_eq_setOf_atoms]
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro hx y ⟨c, ⟨z, hzC, rfl⟩, hyz⟩
    have hyz_eq : y = z := Subtype.ext ((z.2.le_iff.mp hyz).resolve_left y.2.1)
    exact hx y (hyz_eq ▸ hzC)
  · intro hx y hyC
    exact hx y ⟨y.1, ⟨y, hyC, rfl⟩, le_rfl⟩

/-- Intersecting `atomicPolarMap C` with the set of atoms recovers `C` (`main.tex` line 262). -/
theorem atoms_inter_atomicPolarMap (C : Set {a : S // IsAtom a}) :
    {y : {a : S // IsAtom a} | (y : S) ∈ atomicPolarMap C} = C := by
  ext y
  simp only [Set.mem_ofPred_eq, mem_atomicPolarMap_iff]
  constructor
  · intro h
    by_contra hyC
    exact h y hyC le_rfl
  · intro hyC z hzC hzy
    exact hzC (Subtype.ext ((y.2.le_iff.mp hzy).resolve_left z.2.1) ▸ hyC)

/-- Every closed subset `A` of `S` equals `atomicPolarMap {y | (y : S) ∈ A}`. -/
theorem isClosed_eq_atomicPolarMap (A : OrthogonalityClosed S) :
    A = atomicPolarMap {y : {a : S // IsAtom a} | (y : S) ∈ A} := by
  apply OrthogonalityClosed.ext
  ext x
  have hA : (A : Set S) = orthoPolar (orthoPolar (A : Set S)) :=
    (isClosed_orthoClosure_iff.mp A.isClosed).symm
  rw [hA, orthoPolar_eq_setOf_atoms, coe_atomicPolarMap]
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro hx y hyA hyx
    apply hyA
    rw [← OrthogonalityClosed.mem_coe, hA, orthoPolar_eq_setOf_atoms]
    rintro z ⟨c, hc, hzc⟩ hyz
    have hz_eq : z = y := Subtype.ext ((y.2.le_iff.mp hyz).resolve_left z.2.1)
    rw [hz_eq] at hzc
    exact hx y ⟨c, hc, hzc⟩ hyx
  · rintro hx y ⟨c, hc, hyc⟩ hyx
    have hyA : (y : S) ∉ A := by
      intro hy_mem
      have hdisj := mem_orthoPolar_iff.mp hc (y : S) hy_mem
      exact y.2.1 (le_bot_iff.mp (hdisj hyc le_rfl))
    exact hx y hyA hyx

/-- `atomicPolarMap` preserves and reflects inclusion (`main.tex` lines 260–263). -/
theorem atomicPolarMap_le_iff {C D : Set {a : S // IsAtom a}} :
    atomicPolarMap C ≤ atomicPolarMap D ↔ C ⊆ D := by
  constructor
  · intro h y hyC
    have hy_mem : (y : S) ∈ atomicPolarMap C :=
      (atoms_inter_atomicPolarMap C).symm.subset hyC
    exact (atoms_inter_atomicPolarMap D).subset (h hy_mem)
  · intro hCD x hx y hyD
    exact hx y (fun hyC ↦ hyD (hCD hyC))

/-- `atomicPolarMap` commutes with complementation. -/
@[simp]
theorem atomicPolarMap_compl (C : Set {a : S // IsAtom a}) :
    atomicPolarMap Cᶜ = (atomicPolarMap C)ᶜ := by
  apply OrthogonalityClosed.ext
  ext x
  rw [coe_atomicPolarMap, OrthogonalityClosed.coe_compl, orthoPolar_eq_setOf_atoms]
  simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_not]
  constructor
  · rintro hx y ⟨c, hc, hyc⟩
    have hyC : y ∈ C := by
      by_contra hy_not
      exact (mem_atomicPolarMap_iff.mp hc) y hy_not hyc
    exact hx y hyC
  · intro hx y hyC
    have hy_mem : (y : S) ∈ atomicPolarMap C :=
      (atoms_inter_atomicPolarMap C).symm.subset hyC
    exact hx y ⟨(y : S), hy_mem, le_rfl⟩

/-- Order isomorphism `OrthogonalityClosed S ≃o Set {a : S // IsAtom a}` (`th1`). -/
def th1OrderIso : OrthogonalityClosed S ≃o Set {a : S // IsAtom a} where
  toFun A := {y : {a : S // IsAtom a} | (y : S) ∈ A}
  invFun := atomicPolarMap
  left_inv A := (isClosed_eq_atomicPolarMap A).symm
  right_inv := atoms_inter_atomicPolarMap
  map_rel_iff' := by
    intro A B
    change {y : {a : S // IsAtom a} | (y : S) ∈ A} ⊆ {y | (y : S) ∈ B} ↔ A ≤ B
    have h := atomicPolarMap_le_iff (C := {y : {a : S // IsAtom a} | (y : S) ∈ A})
      (D := {y : {a : S // IsAtom a} | (y : S) ∈ B}).symm
    rwa [← isClosed_eq_atomicPolarMap A, ← isClosed_eq_atomicPolarMap B] at h

/-- Evaluation of `th1OrderIso`. -/
@[simp]
theorem th1OrderIso_apply (A : OrthogonalityClosed S) :
    th1OrderIso A = {y : {a : S // IsAtom a} | (y : S) ∈ A} := by
  rfl

/-- Inverse evaluation of `th1OrderIso`. -/
@[simp]
theorem th1OrderIso_symm_apply (C : Set {a : S // IsAtom a}) :
    th1OrderIso.symm C = atomicPolarMap C := by
  rfl

/-- Ortholattice isomorphism `OrthogonalityClosed S ≃ₒ Set {a : S // IsAtom a}` (`th1`,
`main.tex` lines 247–265). -/
def th1Equiv : OrthogonalityClosed S ≃ₒ Set {a : S // IsAtom a} where
  toRelIso := th1OrderIso
  map_compl' A := by
    change th1OrderIso Aᶜ = (th1OrderIso A)ᶜ
    have hA : A = atomicPolarMap (th1OrderIso A) := isClosed_eq_atomicPolarMap A
    conv_lhs => rw [hA, ← atomicPolarMap_compl]
    exact atoms_inter_atomicPolarMap (th1OrderIso A)ᶜ

/-- Evaluation of `th1Equiv`. -/
@[simp]
theorem th1Equiv_apply (A : OrthogonalityClosed S) :
    th1Equiv A = {y : {a : S // IsAtom a} | (y : S) ∈ A} := by
  rfl

/-- Inverse evaluation of `th1Equiv`. -/
@[simp]
theorem th1Equiv_symm_apply (C : Set {a : S // IsAtom a}) :
    th1Equiv.symm C = atomicPolarMap C := by
  rfl

/-- Distributivity of `OrthogonalityClosed S` when `S` is atomic. -/
theorem orthogonalityClosed_distrib (x y z : OrthogonalityClosed S) :
    x ⊓ (y ⊔ z) = (x ⊓ y) ⊔ (x ⊓ z) := by
  apply th1OrderIso.injective
  simp only [OrderIso.map_inf, OrderIso.map_sup]
  exact inf_sup_left _ _ _

/-- When `S` is an atomic meet-semilattice with `0`, `OrthogonalityClosed S` is atomic. -/
instance instIsAtomic_orthogonalityClosed : IsAtomic (OrthogonalityClosed S) := by
  rw [isAtomic_iff]
  intro A
  rcases IsAtomic.eq_bot_or_exists_atom_le (th1OrderIso A) with hbot | ⟨p, hp, hpA⟩
  · left
    exact th1OrderIso.injective (hbot.trans (map_bot th1OrderIso).symm)
  · right
    refine ⟨th1OrderIso.symm p, (th1OrderIso.symm.isAtom_iff p).mpr hp, ?_⟩
    exact (th1OrderIso.symm.monotone hpA).trans_eq (th1OrderIso.symm_apply_apply A)

/-- Theorem 2.4 (`th1`): for any atomic meet-semilattice `S` with `0`, `OrthogonalityClosed S` is
a `CompleteAtomicBooleanAlgebra` reusing `instCompleteLattice` and `instCompl`. -/
@[instance_reducible]
def completeAtomicBooleanAlgebraOfIsAtomic :
    CompleteAtomicBooleanAlgebra (OrthogonalityClosed S) :=
  let ba : BooleanAlgebra (OrthogonalityClosed S) :=
    Ortholattice.toBooleanAlgebraOfDistrib orthogonalityClosed_distrib
  let cba : CompleteBooleanAlgebra (OrthogonalityClosed S) :=
    { (inferInstance : CompleteLattice (OrthogonalityClosed S)) with
      le_sup_inf := ba.le_sup_inf
      compl := (inferInstance : Compl (OrthogonalityClosed S)).compl
      sdiff := ba.sdiff
      himp := ba.himp
      inf_compl_le_bot := ba.inf_compl_le_bot
      top_le_sup_compl := ba.top_le_sup_compl
      sdiff_eq := ba.sdiff_eq
      himp_eq := ba.himp_eq }
  @CompleteBooleanAlgebra.toCompleteAtomicBooleanAlgebra _ cba instIsAtomic_orthogonalityClosed

end Theorem1

/-! ### Section 2: Corollary (`L269-277`) -/

section Corollary2_5

/-- Every element `ModularM.atom a` is an atom of `ModularM A`. -/
theorem modularM_isAtom_atom {A : Type*} (a : A) : IsAtom (ModularM.atom a) := by
  refine ⟨fun h ↦ by simp [ModularM.bot_eq] at h, fun b hlt ↦ ?_⟩
  rcases ModularM.le_def.mp hlt.le with rfl | htop | rfl
  · exact ModularM.bot_eq.symm
  · cases htop
  · exact absurd rfl hlt.ne

/-- When `A` is nonempty, the atoms of `ModularM A` are precisely `ModularM.atom a`. -/
theorem modularM_isAtom_iff {A : Type*} [Nonempty A] {x : ModularM A} :
    IsAtom x ↔ ∃ a : A, x = ModularM.atom a := by
  constructor
  · intro hx
    cases x with
    | bot => exact absurd rfl hx.1
    | atom a => exact ⟨a, rfl⟩
    | top =>
      obtain ⟨a₀⟩ := ‹Nonempty A›
      have hlt : ModularM.atom a₀ < ModularM.top :=
        lt_of_le_of_ne le_top (fun h ↦ nomatch h)
      exact absurd (hx.2 (ModularM.atom a₀) hlt) (fun h ↦ nomatch h)
  · rintro ⟨a, rfl⟩
    exact modularM_isAtom_atom a

/-- When `A` is nonempty, the height-two modular lattice `ModularM A` is atomic. -/
theorem modularM_isAtomic {A : Type*} [Nonempty A] : IsAtomic (ModularM A) := by
  rw [isAtomic_iff]
  intro x
  cases x with
  | bot => exact Or.inl rfl
  | atom a => exact Or.inr ⟨ModularM.atom a, modularM_isAtom_atom a, le_rfl⟩
  | top =>
    obtain ⟨a₀⟩ := ‹Nonempty A›
    exact Or.inr ⟨ModularM.atom a₀, modularM_isAtom_atom a₀, le_top⟩

/-- Corollary 2.5 (i): for any nonempty type `A`, `ModularM A` is a modular lattice and
`OrthogonalityClosed (ModularM A) ≃ₒ Set A`. -/
noncomputable def cor_modularM {A : Type*} [Nonempty A] :
    OrthogonalityClosed (ModularM A) ≃ₒ Set A :=
  let : IsAtomic (ModularM A) := modularM_isAtomic
  let e : {x : ModularM A // IsAtom x} ≃ A :=
    { toFun := fun ⟨_, hx⟩ ↦ (modularM_isAtom_iff.mp hx).choose
      invFun := fun a ↦ ⟨ModularM.atom a, modularM_isAtom_atom a⟩
      left_inv := fun ⟨_, hx⟩ ↦ Subtype.ext ((modularM_isAtom_iff.mp hx).choose_spec.symm)
      right_inv := fun a ↦
        ModularM.atom.inj ((modularM_isAtom_iff.mp (modularM_isAtom_atom a)).choose_spec.symm) }
  th1Equiv.trans (setOrtholatticeEquivCongr e)

/-- Corollary 2.5 (ii): for every positive integer `n`,
`OrthogonalityClosed (ModularM (Fin n)) ≃ₒ Set (Fin n)`. -/
noncomputable def cor_modularM_fin (n : ℕ) (hn : 0 < n) :
    OrthogonalityClosed (ModularM (Fin n)) ≃ₒ Set (Fin n) :=
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  cor_modularM

/-- Corollary 2.5 (iii): for every type `A`, `OrthogonalityClosed (Set A) ≃ₒ Set A`. -/
noncomputable def cor_powerset {A : Type*} : OrthogonalityClosed (Set A) ≃ₒ Set A :=
  let e : {s : Set A // IsAtom s} ≃ A :=
    { toFun := fun ⟨_, hs⟩ ↦ (Set.isAtom_iff.mp hs).choose
      invFun := fun a ↦ ⟨{a}, Set.isAtom_iff.mpr ⟨a, rfl⟩⟩
      left_inv := fun ⟨_, hs⟩ ↦ Subtype.ext ((Set.isAtom_iff.mp hs).choose_spec.symm)
      right_inv := fun a ↦
        Set.singleton_injective
          ((Set.isAtom_iff.mp (Set.isAtom_iff.mpr ⟨a, rfl⟩)).choose_spec.symm) }
  th1Equiv.trans (setOrtholatticeEquivCongr e)

/-- Corollary 2.5 (iv): for every complete atomic Boolean algebra `L`,
`OrthogonalityClosed L ≃ₒ L`. -/
def cor_completeAtomicBooleanAlgebra {L : Type*} [CompleteAtomicBooleanAlgebra L] :
    OrthogonalityClosed L ≃ₒ L :=
  th1Equiv.trans
    (ortholatticeEquivOfBooleanOrderIso CompleteAtomicBooleanAlgebra.toSetOfIsAtom.symm)

end Corollary2_5

/-! ### Section 2: Product Theorem (`L283-298`) & Corollary (`L300-302`) -/

section ProductTheorem

variable {ι : Type*} {S : ι → Type*} [∀ i, SemilatticeInf (S i)] [∀ i, OrderBot (S i)]

/-- Product polar identity (`main.tex` lines 293–295): in `∀ i, S i`,
`orthoPolar A = Set.univ.pi (fun i ↦ orthoPolar (Function.eval i '' A))`. -/
theorem prod_orthoPolar_eq_pi (A : Set (∀ i, S i)) :
    orthoPolar A = Set.univ.pi (fun i ↦ orthoPolar (Function.eval i '' A)) := by
  ext x
  simp only [mem_orthoPolar_iff_inf_eq_bot, Set.mem_pi, Set.mem_univ, forall_true_left,
    Set.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  constructor
  · intro h i y hy
    exact congrFun (h y hy) i
  · intro h y hy
    funext i
    exact h i y hy

/-- Characterization of closed subsets of `∀ i, S i` (`main.tex` line 297):
a subset is closed iff it is a `Set.univ.pi` of closed subsets `F i : OrthogonalityClosed (S i)`. -/
theorem prod_isClosed_iff {A : Set (∀ i, S i)} :
    (orthoClosure (∀ i, S i)).IsClosed A ↔
      ∃ F : ∀ i, OrthogonalityClosed (S i), A = Set.univ.pi (fun i ↦ (F i : Set (S i))) := by
  constructor
  · intro hA
    refine ⟨fun i ↦ OrthogonalityClosed.ofOrthoPolar (Function.eval i '' orthoPolar A), ?_⟩
    conv_lhs => rw [← isClosed_orthoClosure_iff.mp hA, prod_orthoPolar_eq_pi]
    simp only [OrthogonalityClosed.coe_ofOrthoPolar]
  · rintro ⟨F, rfl⟩
    have hne :
        (Set.univ.pi fun j ↦ (((F j)ᶜ : OrthogonalityClosed (S j)) : Set (S j))).Nonempty :=
      ⟨fun _ ↦ ⊥, fun j _ ↦ OrthogonalityClosed.mem_coe.mpr (F j)ᶜ.bot_mem⟩
    have heq : Set.univ.pi (fun i ↦ (F i : Set (S i))) =
        orthoPolar (Set.univ.pi fun j ↦ (((F j)ᶜ : OrthogonalityClosed (S j)) : Set (S j))) := by
      rw [prod_orthoPolar_eq_pi]
      congr 1
      ext i x
      rw [Set.eval_image_univ_pi hne, OrthogonalityClosed.coe_compl,
        isClosed_orthoClosure_iff.mp (F i).isClosed]
    rw [heq]
    exact isClosed_orthoPolar _

/-- Ortholattice isomorphism `OrthogonalityClosed (∀ i, S i) ≃ₒ (∀ i, OrthogonalityClosed (S i))`
(`main.tex` lines 283–298). -/
def prodOrtholatticeEquiv :
    OrthogonalityClosed (∀ i, S i) ≃ₒ (∀ i, OrthogonalityClosed (S i)) :=
  let toFun (A : OrthogonalityClosed (∀ i, S i)) (i : ι) : OrthogonalityClosed (S i) :=
    OrthogonalityClosed.ofOrthoPolar (Function.eval i '' orthoPolar (A : Set (∀ j, S j)))
  let invFun (F : ∀ i, OrthogonalityClosed (S i)) : OrthogonalityClosed (∀ i, S i) :=
    ⟨Set.univ.pi (fun i ↦ (F i : Set (S i))),
      prod_isClosed_iff.mpr ⟨F, rfl⟩⟩
  have hle_inv : ∀ {F G : ∀ i, OrthogonalityClosed (S i)}, F ≤ G ↔ invFun F ≤ invFun G := by
    classical
    intro F G
    constructor
    · intro hFG x hx i _
      exact hFG i (hx i trivial)
    · intro hFG i x hx
      let f : ∀ j, S j := Function.update (fun _ ↦ ⊥) i x
      have hf : f ∈ (invFun F : Set (∀ j, S j)) := by
        intro j _
        by_cases hij : j = i
        · subst hij
          simpa [f] using hx
        · simp [f, hij, OrthogonalityClosed.mem_coe.mpr (F j).bot_mem]
      have hmem := hFG hf i trivial
      simpa [f] using hmem
  have hright : ∀ F : ∀ i, OrthogonalityClosed (S i), toFun (invFun F) = F := by
    intro F
    funext i
    apply OrthogonalityClosed.ext
    have hne : (Set.univ.pi (fun j ↦ (F j : Set (S j)))).Nonempty :=
      ⟨fun _ ↦ ⊥, fun j _ ↦ (F j).bot_mem⟩
    have hpi : orthoPolar (invFun F : Set (∀ j, S j)) =
        Set.univ.pi (fun j ↦ orthoPolar (F j : Set (S j))) := by
      change orthoPolar (Set.univ.pi (fun j ↦ (F j : Set (S j)))) = _
      rw [prod_orthoPolar_eq_pi]
      congr 1
      ext j y
      rw [Set.eval_image_univ_pi hne]
    have hne_pol : (Set.univ.pi (fun j ↦ orthoPolar (F j : Set (S j)))).Nonempty :=
      ⟨fun _ ↦ ⊥, fun j _ ↦ bot_mem_orthoPolar _⟩
    dsimp [toFun]
    rw [OrthogonalityClosed.coe_ofOrthoPolar, hpi, Set.eval_image_univ_pi hne_pol,
      isClosed_orthoClosure_iff.mp (F i).isClosed]
  have hleft : ∀ A : OrthogonalityClosed (∀ i, S i), invFun (toFun A) = A := by
    intro A
    apply OrthogonalityClosed.ext
    have hA : (A : Set (∀ i, S i)) = orthoPolar (orthoPolar (A : Set (∀ i, S i))) :=
      (isClosed_orthoClosure_iff.mp A.isClosed).symm
    have hcoe : (invFun (toFun A) : Set (∀ i, S i)) =
        Set.univ.pi (fun i ↦ (toFun A i : Set (S i))) := rfl
    rw [hcoe]
    dsimp [toFun]
    simp only [OrthogonalityClosed.coe_ofOrthoPolar]
    rw [← prod_orthoPolar_eq_pi, ← hA]
  have hcompl : ∀ F : ∀ i, OrthogonalityClosed (S i), invFun Fᶜ = (invFun F)ᶜ := by
    intro F
    apply OrthogonalityClosed.ext
    have hne : (Set.univ.pi (fun j ↦ (F j : Set (S j)))).Nonempty :=
      ⟨fun _ ↦ ⊥, fun j _ ↦ (F j).bot_mem⟩
    dsimp [invFun]
    rw [OrthogonalityClosed.coe_compl]
    change Set.univ.pi (fun i ↦ ((Fᶜ i : OrthogonalityClosed (S i)) : Set (S i))) =
      orthoPolar (Set.univ.pi (fun i ↦ (F i : Set (S i))))
    rw [prod_orthoPolar_eq_pi]
    congr 1
    ext i x
    change x ∈ ((F i)ᶜ : OrthogonalityClosed (S i)) ↔ x ∈ orthoPolar (Function.eval i '' _)
    rw [Set.eval_image_univ_pi hne, ← OrthogonalityClosed.mem_coe, OrthogonalityClosed.coe_compl]
  { toFun := toFun
    invFun := invFun
    left_inv := hleft
    right_inv := hright
    map_rel_iff' := by
      intro A B
      change toFun A ≤ toFun B ↔ A ≤ B
      have h := hle_inv (F := toFun A) (G := toFun B)
      rwa [hleft A, hleft B] at h
    map_compl' := fun A ↦ by
      change toFun Aᶜ = (toFun A)ᶜ
      have hA : A = invFun (toFun A) := (hleft A).symm
      conv_lhs => rw [hA, ← hcompl]
      exact hright (toFun A)ᶜ }

/-- Evaluation of `prodOrtholatticeEquiv`. -/
@[simp]
theorem prodOrtholatticeEquiv_apply (A : OrthogonalityClosed (∀ i, S i)) (i : ι) :
    prodOrtholatticeEquiv A i =
      OrthogonalityClosed.ofOrthoPolar (Function.eval i '' orthoPolar (A : Set (∀ j, S j))) := by
  rfl

/-- Inverse evaluation of `prodOrtholatticeEquiv`. -/
@[simp]
theorem prodOrtholatticeEquiv_symm_coe (F : ∀ i, OrthogonalityClosed (S i)) :
    (prodOrtholatticeEquiv.symm F : Set (∀ i, S i)) = Set.univ.pi (fun i ↦ (F i : Set (S i))) := by
  rfl

end ProductTheorem

section BinaryProduct

variable {S₁ S₂ : Type*} [SemilatticeInf S₁] [OrderBot S₁] [SemilatticeInf S₂] [OrderBot S₂]

/-- Scoped `Ortholattice` instance on `OrthogonalityClosed S₁ × OrthogonalityClosed S₂`. -/
scoped instance instOrtholatticeProdClosed :
    Ortholattice (OrthogonalityClosed S₁ × OrthogonalityClosed S₂) where
  compl_compl x := Prod.ext (Ortholattice.compl_compl x.1) (Ortholattice.compl_compl x.2)
  compl_anti h := ⟨Ortholattice.compl_anti h.1, Ortholattice.compl_anti h.2⟩
  inf_compl_eq_bot x :=
    Prod.ext (Ortholattice.inf_compl_eq_bot x.1) (Ortholattice.inf_compl_eq_bot x.2)
  sup_compl_eq_top x :=
    Prod.ext (Ortholattice.sup_compl_eq_top x.1) (Ortholattice.sup_compl_eq_top x.2)

/-- Binary product polar identity:
`orthoPolar A = (orthoPolar (Prod.fst '' A)) ×ˢ (orthoPolar (Prod.snd '' A))`. -/
theorem binaryProd_orthoPolar_eq (A : Set (S₁ × S₂)) :
    orthoPolar A = (orthoPolar (Prod.fst '' A)) ×ˢ (orthoPolar (Prod.snd '' A)) := by
  ext ⟨x₁, x₂⟩
  simp only [mem_orthoPolar_iff_inf_eq_bot, Set.mem_prod]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · rintro y₁ ⟨⟨z₁, z₂⟩, hz, rfl⟩
      exact congrArg Prod.fst (h (z₁, z₂) hz)
    · rintro y₂ ⟨⟨z₁, z₂⟩, hz, rfl⟩
      exact congrArg Prod.snd (h (z₁, z₂) hz)
  · rintro ⟨h₁, h₂⟩ ⟨y₁, y₂⟩ hy
    exact Prod.ext (h₁ y₁ ⟨(y₁, y₂), hy, rfl⟩) (h₂ y₂ ⟨(y₁, y₂), hy, rfl⟩)

/-- Binary product closure characterization: closed subsets of `S₁ × S₂` are rectangles
`F₁ ×ˢ F₂` of closed subsets. -/
theorem binaryProd_isClosed_iff {A : Set (S₁ × S₂)} :
    (orthoClosure (S₁ × S₂)).IsClosed A ↔
      ∃ (F₁ : OrthogonalityClosed S₁) (F₂ : OrthogonalityClosed S₂),
        A = (F₁ : Set S₁) ×ˢ (F₂ : Set S₂) := by
  constructor
  · intro hA
    refine ⟨OrthogonalityClosed.ofOrthoPolar (Prod.fst '' orthoPolar A),
      OrthogonalityClosed.ofOrthoPolar (Prod.snd '' orthoPolar A), ?_⟩
    conv_lhs => rw [← isClosed_orthoClosure_iff.mp hA, binaryProd_orthoPolar_eq]
    simp only [OrthogonalityClosed.coe_ofOrthoPolar]
  · rintro ⟨F₁, F₂, rfl⟩
    have heq : (F₁ : Set S₁) ×ˢ (F₂ : Set S₂) =
        orthoPolar (((F₁ᶜ : OrthogonalityClosed S₁) : Set S₁) ×ˢ
          ((F₂ᶜ : OrthogonalityClosed S₂) : Set S₂)) := by
      rw [binaryProd_orthoPolar_eq,
        Set.fst_image_prod _ ⟨⊥, OrthogonalityClosed.mem_coe.mpr F₂ᶜ.bot_mem⟩,
        Set.snd_image_prod ⟨⊥, OrthogonalityClosed.mem_coe.mpr F₁ᶜ.bot_mem⟩ _,
        OrthogonalityClosed.coe_compl, OrthogonalityClosed.coe_compl,
        isClosed_orthoClosure_iff.mp F₁.isClosed,
        isClosed_orthoClosure_iff.mp F₂.isClosed]
    rw [heq]
    exact isClosed_orthoPolar _

/-- Ortholattice isomorphism
`OrthogonalityClosed (S₁ × S₂) ≃ₒ (OrthogonalityClosed S₁ × OrthogonalityClosed S₂)`. -/
def binaryProdOrtholatticeEquiv :
    OrthogonalityClosed (S₁ × S₂) ≃ₒ (OrthogonalityClosed S₁ × OrthogonalityClosed S₂) :=
  let toFun (A : OrthogonalityClosed (S₁ × S₂)) :
      OrthogonalityClosed S₁ × OrthogonalityClosed S₂ :=
    (OrthogonalityClosed.ofOrthoPolar (Prod.fst '' orthoPolar (A : Set (S₁ × S₂))),
      OrthogonalityClosed.ofOrthoPolar (Prod.snd '' orthoPolar (A : Set (S₁ × S₂))))
  let invFun (F : OrthogonalityClosed S₁ × OrthogonalityClosed S₂) :
      OrthogonalityClosed (S₁ × S₂) :=
    ⟨(F.1 : Set S₁) ×ˢ (F.2 : Set S₂), binaryProd_isClosed_iff.mpr ⟨F.1, F.2, rfl⟩⟩
  have hle_inv : ∀ {F G : OrthogonalityClosed S₁ × OrthogonalityClosed S₂},
      F ≤ G ↔ invFun F ≤ invFun G := by
    intro F G
    constructor
    · rintro ⟨h₁, h₂⟩ ⟨x₁, x₂⟩ ⟨hx₁, hx₂⟩
      exact ⟨h₁ hx₁, h₂ hx₂⟩
    · intro hFG
      refine ⟨fun x₁ hx₁ ↦ ?_, fun x₂ hx₂ ↦ ?_⟩
      · have hmem : (x₁, (⊥ : S₂)) ∈ (invFun F : Set (S₁ × S₂)) :=
          ⟨hx₁, OrthogonalityClosed.mem_coe.mpr F.2.bot_mem⟩
        exact (hFG hmem).1
      · have hmem : ((⊥ : S₁), x₂) ∈ (invFun F : Set (S₁ × S₂)) :=
          ⟨OrthogonalityClosed.mem_coe.mpr F.1.bot_mem, hx₂⟩
        exact (hFG hmem).2
  have hright : ∀ F : OrthogonalityClosed S₁ × OrthogonalityClosed S₂, toFun (invFun F) = F := by
    intro ⟨F₁, F₂⟩
    have hcoe : (invFun (F₁, F₂) : Set (S₁ × S₂)) = (F₁ : Set S₁) ×ˢ (F₂ : Set S₂) := rfl
    ext1
    · apply OrthogonalityClosed.ext
      dsimp [toFun]
      rw [OrthogonalityClosed.coe_ofOrthoPolar, hcoe, binaryProd_orthoPolar_eq,
        Set.fst_image_prod _ ⟨⊥, F₂.bot_mem⟩, Set.snd_image_prod ⟨⊥, F₁.bot_mem⟩ _,
        Set.fst_image_prod _ ⟨⊥, bot_mem_orthoPolar _⟩,
        isClosed_orthoClosure_iff.mp F₁.isClosed]
    · apply OrthogonalityClosed.ext
      dsimp [toFun]
      rw [OrthogonalityClosed.coe_ofOrthoPolar, hcoe, binaryProd_orthoPolar_eq,
        Set.fst_image_prod _ ⟨⊥, F₂.bot_mem⟩, Set.snd_image_prod ⟨⊥, F₁.bot_mem⟩ _,
        Set.snd_image_prod ⟨⊥, bot_mem_orthoPolar _⟩ _,
        isClosed_orthoClosure_iff.mp F₂.isClosed]
  have hleft : ∀ A : OrthogonalityClosed (S₁ × S₂), invFun (toFun A) = A := by
    intro A
    apply OrthogonalityClosed.ext
    have hA : (A : Set (S₁ × S₂)) = orthoPolar (orthoPolar (A : Set (S₁ × S₂))) :=
      (isClosed_orthoClosure_iff.mp A.isClosed).symm
    have hcoe : (invFun (toFun A) : Set (S₁ × S₂)) =
        ((toFun A).1 : Set S₁) ×ˢ ((toFun A).2 : Set S₂) := rfl
    rw [hcoe]
    dsimp [toFun]
    rw [OrthogonalityClosed.coe_ofOrthoPolar, OrthogonalityClosed.coe_ofOrthoPolar,
      ← binaryProd_orthoPolar_eq, ← hA]
  have hcompl : ∀ F : OrthogonalityClosed S₁ × OrthogonalityClosed S₂,
      invFun Fᶜ = (invFun F)ᶜ := by
    intro ⟨F₁, F₂⟩
    apply OrthogonalityClosed.ext
    have hcoe₁ : (invFun (F₁, F₂)ᶜ : Set (S₁ × S₂)) =
        ((F₁ᶜ : OrthogonalityClosed S₁) : Set S₁) ×ˢ
          ((F₂ᶜ : OrthogonalityClosed S₂) : Set S₂) := rfl
    have hcoe₂ : (invFun (F₁, F₂) : Set (S₁ × S₂)) = (F₁ : Set S₁) ×ˢ (F₂ : Set S₂) := rfl
    rw [hcoe₁]
    conv_rhs => rw [OrthogonalityClosed.coe_compl, hcoe₂]
    rw [binaryProd_orthoPolar_eq,
      Set.fst_image_prod _ ⟨⊥, F₂.bot_mem⟩, Set.snd_image_prod ⟨⊥, F₁.bot_mem⟩ _,
      OrthogonalityClosed.coe_compl, OrthogonalityClosed.coe_compl]
  { toFun := toFun
    invFun := invFun
    left_inv := hleft
    right_inv := hright
    map_rel_iff' := by
      intro A B
      change toFun A ≤ toFun B ↔ A ≤ B
      have h := hle_inv (F := toFun A) (G := toFun B)
      rwa [hleft A, hleft B] at h
    map_compl' := fun A ↦ by
      change toFun Aᶜ = (toFun A)ᶜ
      have hA : A = invFun (toFun A) := (hleft A).symm
      conv_lhs => rw [hA, ← hcompl]
      exact hright (toFun A)ᶜ }

/-- Ortholattice isomorphism `(Set α × Set β) ≃ₒ Set (α ⊕ β)`. -/
def setProdEquivSetSum (α β : Type*) : (Set α × Set β) ≃ₒ Set (α ⊕ β) :=
  ortholatticeEquivOfBooleanOrderIso
    { toFun := fun p ↦ Sum.inl '' p.1 ∪ Sum.inr '' p.2
      invFun := fun s ↦ (Sum.inl ⁻¹' s, Sum.inr ⁻¹' s)
      left_inv := fun ⟨a, b⟩ ↦ by
        ext x <;> simp
      right_inv := fun s ↦ by
        ext (x | y) <;> simp
      map_rel_iff' := by
        rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
        change Sum.inl '' a₁ ∪ Sum.inr '' b₁ ⊆ Sum.inl '' a₂ ∪ Sum.inr '' b₂ ↔
          a₁ ⊆ a₂ ∧ b₁ ⊆ b₂
        constructor
        · intro h
          refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
          · have hmem := h (Or.inl ⟨x, hx, rfl⟩)
            rcases hmem with ⟨x', hx', hxx'⟩ | ⟨y', _, hyx⟩
            · exact Sum.inl.inj hxx' ▸ hx'
            · exact nomatch hyx
          · have hmem := h (Or.inr ⟨y, hy, rfl⟩)
            rcases hmem with ⟨x', _, hxy⟩ | ⟨y', hy', hyy'⟩
            · exact nomatch hxy
            · exact Sum.inr.inj hyy' ▸ hy'
        · rintro ⟨ha, hb⟩ _ (⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩)
          · exact Or.inl ⟨x, ha hx, rfl⟩
          · exact Or.inr ⟨y, hb hy, rfl⟩ }

/-- Corollary 2.7 (first isomorphism, `main.tex` lines 300–302):
for `n > 0` and `m : ℕ`,
`OrthogonalityClosed (ModularM (Fin n) × Set (Fin m)) ≃ₒ (Set (Fin n) × Set (Fin m))`. -/
noncomputable def cor_modularM_prod_powerset (n m : ℕ) (hn : 0 < n) :
    OrthogonalityClosed (ModularM (Fin n) × Set (Fin m)) ≃ₒ (Set (Fin n) × Set (Fin m)) :=
  binaryProdOrtholatticeEquiv.trans
    (prodOrtholatticeEquivOfOrderIso
      (fun _ _ ↦ Prod.le_def) (fun _ _ ↦ Prod.le_def) (fun _ ↦ rfl) (fun _ ↦ rfl)
      (cor_modularM_fin n hn) (cor_powerset (A := Fin m)))

/-- Corollary 2.7 (second isomorphism, `main.tex` lines 300–302):
for `n > 0` and `m : ℕ`,
`OrthogonalityClosed (ModularM (Fin n) × Set (Fin m)) ≃ₒ Set (Fin (n + m))`. -/
noncomputable def cor_modularM_prod_powerset_finSum (n m : ℕ) (hn : 0 < n) :
    OrthogonalityClosed (ModularM (Fin n) × Set (Fin m)) ≃ₒ Set (Fin (n + m)) :=
  ((cor_modularM_prod_powerset n m hn).trans (setProdEquivSetSum (Fin n) (Fin m))).trans
    (setOrtholatticeEquivCongr finSumFinEquiv)

end BinaryProduct

end Papers.arxiv_2404_13361
