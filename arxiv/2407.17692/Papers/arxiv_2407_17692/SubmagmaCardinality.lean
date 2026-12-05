module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carles Cardó, "Arithmetic and
   $k$-maximality of the cyclic free magma", arXiv:2407.17692 (v1),
   https://arxiv.org/abs/2407.17692, DOI: https://doi.org/10.1007/s00012-019-0608-2.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.SetTheory.Cardinal.Continuum
public import Papers.arxiv_2407_17692.SymmetricSubmagmas

/-!
# Right-Comb Generating Sets, Continuum Cardinality, and Direct Products

This module formalizes right-comb minimal generating sets, embeddings of countable free magmas into
`FreeAddMagma Unit`, the continuum cardinality $|\mathbf{Sub}(\mathbb{M})| = \mathfrak{c}$,
and direct-product generator isomorphisms including $\mathbb{M}^2 \simeq_+ \mathbb{M}
\setminus \{1\}$ in Section 4 of Carles Cardó, *Arithmetic and $k$-maximality of the cyclic free
magma* (`arXiv:2407.17692v1`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2407_17692.FreeAddMagma.rightCombGenSet`,
  `FreeAddMagma.isMinGeneratingSet_of_subset_rightCombGenSet`,
  `Papers.arxiv_2407_17692.FreeAddMagma.rightCombSubmagma`,
  `Papers.arxiv_2407_17692.FreeAddMagma.rightCombSubmagmaInf`
- `FreeAddMagma.exists_injective_addHom_unit`,
  `FreeAddMagma.exists_injective_addHom_unit_iff`,
  `Papers.arxiv_2407_17692.FreeAddMagma.mk_addSubsemigroup_unit_eq_continuum`,
  `FreeAddMagma.not_countable_addSubsemigroup_unit`
- `Papers.arxiv_2407_17692.FreeAddMagma.indecompSet_prod`,
  `Papers.arxiv_2407_17692.FreeAddMagma.prodAddEquivFreeAddMagma`,
  `Papers.arxiv_2407_17692.FreeAddMagma.prodUnitAddEquivMaximalProper`

## Source correspondence

- `\label{LemmaS}`: `FreeAddMagma.rightCombGenSet`,
  `FreeAddMagma.isMinGeneratingSet_of_subset_rightCombGenSet`, `FreeAddMagma.rightCombSubmagma`,
  `FreeAddMagma.rightCombSubmagmaInf`.
- `\label{NonCountability}`: `FreeAddMagma.exists_injective_addHom_unit`,
  `FreeAddMagma.exists_injective_addHom_unit_iff`,
  `FreeAddMagma.mk_addSubsemigroup_unit_eq_continuum`,
  `FreeAddMagma.not_countable_addSubsemigroup_unit`.
- `\label{GeneratorProduct}`: `FreeAddMagma.indecompSet_prod`,
  `FreeAddMagma.prodAddEquivFreeAddMagma`,
  `FreeAddMagma.prodUnitAddEquivMaximalProper`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Pointwise Cardinal Papers.arxiv_2407_17692.FreeAddMagma

namespace Papers.arxiv_2407_17692

universe u v

namespace FreeAddMagma
open _root_.FreeAddMagma

/-! ### Part 7: Right-comb generating families, countable embeddings, and continuum cardinality -/

/-- The infinite right-comb set $S = \{2, 3_+, 4_+, 5_+, \ldots\} = \{n_+ \mid 2 \le n\}$. -/
def rightCombGenSet : Set (FreeAddMagma Unit) := rightComb '' Set.Ici 2
theorem rightCombGenSet_def : rightCombGenSet = rightComb '' Set.Ici 2 := rfl
@[simp, grind =] theorem mem_rightCombGenSet_iff {x : FreeAddMagma Unit} :
    x ∈ rightCombGenSet ↔ ∃ n ≥ 2, rightComb n = x := Iff.rfl

/-- Every subset of `rightCombGenSet` is a minimal generating set in `FreeAddMagma Unit`. -/
theorem isMinGeneratingSet_of_subset_rightCombGenSet {A : Set (FreeAddMagma Unit)}
    (hA : A ⊆ rightCombGenSet) : AddSubsemigroup.IsMinGeneratingSet A := by
  rw [AddSubsemigroup.isMinGeneratingSet_iff_forall_notMem_closure_diff]
  intro z hzA hzmem
  obtain ⟨r, hr2, rfl⟩ := hA hzA; rw [Set.mem_Ici] at hr2
  have hle2 : AddSubsemigroup.closure (A \ {rightComb r}) ≤ tailSubmagma 2 := by
    refine AddSubsemigroup.closure_le.mpr fun u hu ↦ ?_
    obtain ⟨k, hk2, rfl⟩ := hA hu.1; rw [Set.mem_Ici] at hk2
    rw [SetLike.mem_coe, mem_tailSubmagma_iff, length_rightComb (by omega)]; exact hk2
  rcases AddSubsemigroup.mem_closure_iff_mem_or_exists_add.mp hzmem with hdiff | ⟨x, hx, _, _, heq⟩
  · exact hdiff.2 rfl
  · have hr_eq : rightComb r = 1 + rightComb (r - 1) := by
      have hsub : r = (r - 1) + 1 := by omega
      conv_lhs => rw [hsub]
      exact rightComb_succ_of_pos (by omega)
    rw [hr_eq] at heq; obtain ⟨rfl, _⟩ := add_inj.mp heq.symm
    have h1 := hle2 hx; simp at h1

/-- Finite-rank right-comb submagma $\mathcal{N}_n^+ = \langle 2, 3_+, \ldots, n_+ \rangle$. -/
def rightCombSubmagma (n : ℕ) : AddSubsemigroup (FreeAddMagma Unit) :=
  AddSubsemigroup.closure (rightComb '' Set.Icc 2 n)
theorem rightCombSubmagma_def (n : ℕ) :
    rightCombSubmagma n = AddSubsemigroup.closure (rightComb '' Set.Icc 2 n) := rfl

/-- Infinite-rank right-comb submagma $\mathcal{N}_\infty^+$. -/
def rightCombSubmagmaInf : AddSubsemigroup (FreeAddMagma Unit) :=
  AddSubsemigroup.closure rightCombGenSet
theorem rightCombSubmagmaInf_def :
    rightCombSubmagmaInf = AddSubsemigroup.closure rightCombGenSet := rfl
@[simp] theorem minGenSet_rightCombSubmagma (n : ℕ) :
    minGenSet (rightCombSubmagma n) = rightComb '' Set.Icc 2 n :=
  minGenSet_closure_of_isMinGeneratingSet <|
    isMinGeneratingSet_of_subset_rightCombGenSet (Set.image_mono fun _ hk ↦ hk.1)
@[simp] theorem minGenSet_rightCombSubmagmaInf :
    minGenSet rightCombSubmagmaInf = rightCombGenSet :=
  minGenSet_closure_of_isMinGeneratingSet
    (isMinGeneratingSet_of_subset_rightCombGenSet Set.Subset.rfl)

/-- For every `1 ≤ n`, `rightCombSubmagma n` has rank `n - 1`. -/
theorem submagmaRank_rightCombSubmagma {n : ℕ} (hn : 1 ≤ n) :
    submagmaRank (rightCombSubmagma n) = (n - 1 : ℕ) := by
  rcases n with _ | k
  · omega
  · rw [submagmaRank_def, minGenSet_rightCombSubmagma]
    have hinj : Set.InjOn rightComb (Set.Icc 2 (k + 1)) :=
      rightComb_injOn.mono fun _ hk ↦ (by omega : 1 ≤ 2).trans hk.1
    rw [hinj.encard_image, ← Finset.coe_Icc, Set.encard_coe_eq_coe_finsetCard, Nat.card_Icc]; rfl

private theorem rightComb_add_two_injective :
    Function.Injective (fun k : ℕ ↦ rightComb (k + 2)) := fun a b hab ↦ by
  have heq := rightComb_injOn (show 1 ≤ a + 2 by omega) (show 1 ≤ b + 2 by omega) hab; omega

/-- `rightCombSubmagmaInf` has infinite rank (`⊤ : ℕ∞`). -/
@[simp] theorem submagmaRank_rightCombSubmagmaInf : submagmaRank rightCombSubmagmaInf = ⊤ := by
  rw [submagmaRank_def, minGenSet_rightCombSubmagmaInf, Set.encard_eq_top_iff]
  exact Set.infinite_of_injective_forall_mem rightComb_add_two_injective
    fun k ↦ ⟨k + 2, show 2 ≤ k + 2 by omega, rfl⟩

/-- `FreeAddMagma Unit` is infinite. -/
scoped instance instInfiniteUnit : Infinite (FreeAddMagma Unit) :=
  Infinite.of_injective _ rightComb_add_two_injective

/-- `FreeAddMagma Unit` is countable. -/
scoped instance instCountableUnit : Countable (FreeAddMagma Unit) := by
  rw [← Set.countable_univ_iff]
  have huniv : (Set.univ : Set (FreeAddMagma Unit)) = ⋃ n : ℕ, (univLengthFinset n : Set _) :=
    Set.ext fun _ ↦ by simp
  rw [huniv]; exact Set.countable_iUnion fun n ↦ (univLengthFinset n).countable_toSet

/-- For every countable type `X`, `FreeAddMagma X` embeds into `FreeAddMagma Unit`. -/
theorem exists_injective_addHom_unit (X : Type u) [Countable X] :
    ∃ f : FreeAddMagma X →ₙ+ FreeAddMagma Unit, Function.Injective f := by
  obtain ⟨ι, hι⟩ := exists_injective_nat X
  let g : X → minGenSet rightCombSubmagmaInf := fun x ↦
    ⟨rightComb (ι x + 2), by
      rw [minGenSet_rightCombSubmagmaInf]; exact ⟨ι x + 2, show 2 ≤ ι x + 2 by omega, rfl⟩⟩
  have hg_inj : Function.Injective g := fun _ _ h ↦
    hι (rightComb_add_two_injective (congrArg Subtype.val h))
  let m : FreeAddMagma X →ₙ+ FreeAddMagma (minGenSet rightCombSubmagmaInf) := FreeAddMagma.map g
  have hm_inj : Function.Injective m := by
    intro t₁ t₂
    induction t₁ generalizing t₂ with
    | ih1 a =>
      refine FreeAddMagma.recOnAdd t₂ (fun _ h ↦ congrArg of (hg_inj (of_injective h)))
        fun u v _ _ h ↦ (of_ne_add (g a) (m u) (m v) h).elim
    | ih2 u₁ v₁ ihu ihv =>
      refine FreeAddMagma.recOnAdd t₂ (fun b h ↦ (add_ne_of (m u₁) (m v₁) (g b) h).elim)
        fun _ _ _ _ h ↦ ?_
      simp only [m, map_add, add_inj] at h; rw [ihu h.1, ihv h.2]
  let e := freeAddMagmaMinGenEquiv rightCombSubmagmaInf
  exact ⟨(AddMemClass.subtype rightCombSubmagmaInf).comp (e.toAddHom.comp m),
    Subtype.val_injective.comp (e.injective.comp hm_inj)⟩

/-- `FreeAddMagma X` embeds into `FreeAddMagma Unit` iff `X` is countable. -/
theorem exists_injective_addHom_unit_iff (X : Type u) :
    (∃ f : FreeAddMagma X →ₙ+ FreeAddMagma Unit, Function.Injective f) ↔ Countable X :=
  ⟨fun ⟨_, hf⟩ ↦ Function.Injective.countable (hf.comp of_injective),
    fun _ ↦ exists_injective_addHom_unit X⟩

private theorem set_nat_embed_submagma_injective :
    Function.Injective (fun U : Set ℕ ↦
      AddSubsemigroup.closure ((fun n : ℕ ↦ rightComb (n + 2)) '' U)) := by
  intro U V hUV; dsimp only at hUV
  have hsub : ∀ W : Set ℕ, (fun n : ℕ ↦ rightComb (n + 2)) '' W ⊆ rightCombGenSet := by
    rintro _ _ ⟨n, _, rfl⟩; exact ⟨n + 2, show 2 ≤ n + 2 by omega, rfl⟩
  have himg : (fun n : ℕ ↦ rightComb (n + 2)) '' U = (fun n : ℕ ↦ rightComb (n + 2)) '' V :=
    (minGenSet_closure_of_isMinGeneratingSet
      (isMinGeneratingSet_of_subset_rightCombGenSet (hsub U))).symm.trans
      ((congrArg minGenSet hUV).trans (minGenSet_closure_of_isMinGeneratingSet
        (isMinGeneratingSet_of_subset_rightCombGenSet (hsub V))))
  exact rightComb_add_two_injective.image_injective himg

/-- The lattice `AddSubsemigroup (FreeAddMagma Unit)` is uncountable. -/
theorem not_countable_addSubsemigroup_unit :
    ¬ Countable (AddSubsemigroup (FreeAddMagma Unit)) := fun hcount ↦ by
  have hset : Countable (Set ℕ) :=
    @Function.Injective.countable _ _ hcount _ set_nat_embed_submagma_injective
  have hle : #(Set ℕ) ≤ ℵ₀ := Cardinal.mk_le_aleph0
  rw [Cardinal.mk_set_nat] at hle; exact not_lt_of_ge hle Cardinal.aleph0_lt_continuum

/-- Exact cardinality $|\mathbf{Sub}(\mathbb{M})| = 2^{\aleph_0} = \mathfrak{c}$. -/
theorem mk_addSubsemigroup_unit_eq_continuum :
    #(AddSubsemigroup (FreeAddMagma Unit)) = 𝔠 := by
  refine le_antisymm ?_ ?_
  · have hcoe : #(AddSubsemigroup (FreeAddMagma Unit)) ≤ #(Set (FreeAddMagma Unit)) :=
      Cardinal.mk_le_of_injective SetLike.coe_injective
    have hM : #(FreeAddMagma Unit) = ℵ₀ :=
      le_antisymm Cardinal.mk_le_aleph0 (Cardinal.infinite_iff.mp inferInstance)
    rwa [Cardinal.mk_set, hM, Cardinal.two_power_aleph0] at hcoe
  · rw [← Cardinal.mk_set_nat]
    exact Cardinal.mk_le_of_injective set_nat_embed_submagma_injective

/-! ### Part 8: Direct products and isomorphism $\mathbb{M}^2 \simeq_+ \mathbb{M} \setminus \{1\}$
-/

/-- The indecomposable elements of `FreeAddMagma X × FreeAddMagma Y` are
$(\mathbb{M}_X \times Y) \cup (X \times \mathbb{M}_Y)$. -/
theorem indecompSet_prod (X : Type u) (Y : Type v) :
    {p : FreeAddMagma X × FreeAddMagma Y | ∀ u v, p ≠ u + v} =
      (Set.univ ×ˢ Set.range (of (α := Y))) ∪ (Set.range (of (α := X)) ×ˢ Set.univ) := by
  ext ⟨x, y⟩
  simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_prod, Set.mem_univ, true_and, and_true,
    ← forall_ne_add_iff_mem_range_of]
  refine ⟨fun h ↦ ?_, ?_⟩
  · by_contra hnot; push Not at hnot
    obtain ⟨⟨y₁, y₂, rfl⟩, ⟨x₁, x₂, rfl⟩⟩ := hnot; exact h (x₁, y₁) (x₂, y₂) rfl
  · rintro (hy | hx) ⟨u₁, u₂⟩ ⟨v₁, v₂⟩ heq
    · exact hy u₂ v₂ (Prod.mk.inj heq).2
    · exact hx u₁ v₁ (Prod.mk.inj heq).1

/-- Canonical additive isomorphism
$\mathbb{M}_X \times \mathbb{M}_Y \simeq_+ \mathbb{M}_{(\mathbb{M}_X \times Y) \cup
(X \times \mathbb{M}_Y)}$. -/
noncomputable def prodAddEquivFreeAddMagma (X : Type u) (Y : Type v) :
    (FreeAddMagma X × FreeAddMagma Y) ≃+
      FreeAddMagma {p : FreeAddMagma X × FreeAddMagma Y //
        p.1 ∈ Set.range (of (α := X)) ∨ p.2 ∈ Set.range (of (α := Y))} :=
  let e := Equiv.subtypeEquivRight fun p : FreeAddMagma X × FreeAddMagma Y ↦ by
    change p ∈ {q : FreeAddMagma X × FreeAddMagma Y | ∀ u v, q ≠ u + v} ↔ _
    rw [indecompSet_prod]; simp [or_comm]
  (AddMagma.freeAddMagmaIndecompEquiv (FreeAddMagma X × FreeAddMagma Y)).symm.trans
    (Equiv.freeAddMagmaCongr e)

/-- The indecomposable elements of $\mathbb{M}^2$ are
$(\{1\} \times \mathbb{M}) \cup (\mathbb{M} \times \{1\})$. -/
theorem indecompSet_prod_unit :
    {p : FreeAddMagma Unit × FreeAddMagma Unit | ∀ u v, p ≠ u + v} =
      (({1} : Set (FreeAddMagma Unit)) ×ˢ Set.univ) ∪
        (Set.univ ×ˢ ({1} : Set (FreeAddMagma Unit))) := by
  rw [indecompSet_prod, Set.union_comm]
  have hr : Set.range (of (α := Unit)) = {1} := Set.ext fun _ ↦ by simp [eq_comm]
  rw [hr]

/-- Bijection $(x, y) \mapsto x + y$ between the indecomposable elements of $\mathbb{M}^2$ and
$\mathcal{G}(\mathbb{M} \setminus \{1\})$. -/
def prodUnitGenEquiv :
    {p : FreeAddMagma Unit × FreeAddMagma Unit // ∀ u v, p ≠ u + v} ≃
      minGenSet maximalProperSubmagma where
  toFun p := ⟨p.1.1 + p.1.2, by
    have hp : p.1 ∈ (({1} : Set _) ×ˢ Set.univ) ∪ (Set.univ ×ˢ ({1} : Set _)) :=
      indecompSet_prod_unit ▸ p.2
    rw [mem_minGenSet_maximalProperSubmagma_iff]
    exact hp.imp (fun ⟨hx, _⟩ ↦ ⟨p.1.2, by rw [Set.mem_singleton_iff.mp hx]⟩)
      (fun ⟨_, hy⟩ ↦ ⟨p.1.1, by rw [Set.mem_singleton_iff.mp hy]⟩)⟩
  invFun z := ⟨FreeAddMagma.rec (fun _ ↦ (1, 1)) (fun x y _ _ ↦ (x, y)) z.1, by
    change _ ∈ {p : FreeAddMagma Unit × FreeAddMagma Unit | ∀ u v, p ≠ u + v}
    rw [indecompSet_prod_unit]
    rcases mem_minGenSet_maximalProperSubmagma_iff.mp z.2 with ⟨y, hy⟩ | ⟨x, hx⟩
    · rw [hy]; exact Or.inl ⟨rfl, trivial⟩
    · rw [hx]; exact Or.inr ⟨trivial, rfl⟩⟩
  left_inv _ := Subtype.ext rfl
  right_inv z := Subtype.ext <| by
    dsimp only
    rcases mem_minGenSet_maximalProperSubmagma_iff.mp z.2 with ⟨y, hy⟩ | ⟨x, hx⟩
    · rw [hy]; rfl
    · rw [hx]; rfl

/-- Canonical additive isomorphism $f : \mathbb{M}^2 \simeq_+ \mathbb{M} \setminus \{1\}$ sending
`(1, y)` to `1 + y` and `(x, 1)` to `x + 1`. -/
noncomputable def prodUnitAddEquivMaximalProper :
    (FreeAddMagma Unit × FreeAddMagma Unit) ≃+ maximalProperSubmagma :=
  (AddMagma.freeAddMagmaIndecompEquiv (FreeAddMagma Unit × FreeAddMagma Unit)).symm.trans
    ((Equiv.freeAddMagmaCongr prodUnitGenEquiv).trans
      (freeAddMagmaMinGenEquiv maximalProperSubmagma))
@[simp] theorem prodUnitAddEquivMaximalProper_one_left (y : FreeAddMagma Unit) :
    (prodUnitAddEquivMaximalProper (1, y) : FreeAddMagma Unit) = 1 + y := by
  let e₁ := AddMagma.freeAddMagmaIndecompEquiv (FreeAddMagma Unit × FreeAddMagma Unit)
  have hind : ∀ u v : FreeAddMagma Unit × FreeAddMagma Unit, (1, y) ≠ u + v := by
    change (1, y) ∈ {p : FreeAddMagma Unit × FreeAddMagma Unit | ∀ u v, p ≠ u + v}
    rw [indecompSet_prod_unit]; exact Or.inl ⟨rfl, trivial⟩
  have hsymm : e₁.symm (1, y) = of ⟨(1, y), hind⟩ := e₁.symm_apply_eq.mpr rfl
  simp [prodUnitAddEquivMaximalProper, e₁, hsymm, prodUnitGenEquiv]
@[simp] theorem prodUnitAddEquivMaximalProper_one_right (x : FreeAddMagma Unit) :
    (prodUnitAddEquivMaximalProper (x, 1) : FreeAddMagma Unit) = x + 1 := by
  let e₁ := AddMagma.freeAddMagmaIndecompEquiv (FreeAddMagma Unit × FreeAddMagma Unit)
  have hind : ∀ u v : FreeAddMagma Unit × FreeAddMagma Unit, (x, 1) ≠ u + v := by
    change (x, 1) ∈ {p : FreeAddMagma Unit × FreeAddMagma Unit | ∀ u v, p ≠ u + v}
    rw [indecompSet_prod_unit]; exact Or.inr ⟨trivial, rfl⟩
  have hsymm : e₁.symm (x, 1) = of ⟨(x, 1), hind⟩ := e₁.symm_apply_eq.mpr rfl
  simp [prodUnitAddEquivMaximalProper, e₁, hsymm, prodUnitGenEquiv]

/-- Concrete evaluation $f(2^2, 2) = 3_- \cdot 2$. -/
theorem prodUnitAddEquivMaximalProper_two_pow_two_two :
    (prodUnitAddEquivMaximalProper (two ^ 2, two) : FreeAddMagma Unit) = leftComb 3 * two := by
  have hp : ((two : FreeAddMagma Unit) ^ 2, two) = (two, 1) + (two, 1) := by
    have h22 : (two : FreeAddMagma Unit) ^ 2 = two + two := by
      rw [two_pow_eq_dyadicTree, dyadicTree_succ, dyadicTree_one]
    rw [h22]; exact Prod.ext rfl two_def
  rw [hp, map_add, AddMemClass.coe_add, prodUnitAddEquivMaximalProper_one_right]
  have h3 : leftComb 3 = two + 1 := rfl
  rw [h3, two_def, mul_add, mul_one]

/-- In general $f(x, y) \neq x + y$: $f(2^2, 2) = 3_- \cdot 2 \neq 2^2 + 2 = 2 \cdot 3_-$. -/
theorem prodUnitAddEquivMaximalProper_two_pow_two_two_ne_add :
    (prodUnitAddEquivMaximalProper (two ^ 2, two) : FreeAddMagma Unit) ≠ two ^ 2 + two := by
  rw [prodUnitAddEquivMaximalProper_two_pow_two_two]
  intro heq
  have hlhs : leftComb 3 * two = leftComb 3 + leftComb 3 := by rw [two_def, mul_add, mul_one]
  have hrhs : (two : FreeAddMagma Unit) ^ 2 = two + two := by
    rw [two_pow_eq_dyadicTree, dyadicTree_succ, dyadicTree_one]
  rw [hlhs, hrhs, add_inj] at heq
  have hlen := congrArg length heq.1
  rw [length_leftComb (by omega), length_add, length_two] at hlen; omega

end FreeAddMagma

end Papers.arxiv_2407_17692
