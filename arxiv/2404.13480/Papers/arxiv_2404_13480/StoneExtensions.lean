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

public import PaperLib.Order.BooleanAlgebra.StoneDuality
public import PaperLib.Order.Heyting.Subdirect

/-!
# Stone Space Filter–Closed and Ideal–Open Extensions

This module formalizes the Stone-space filter and ideal extension theory used throughout
*Conditional algebras* (Sergio Celani, Rafał Gruszczyński, and Paula Menchón, `arXiv:2404.13480`,
2025-02-27):

1. **Filter joins**: characterizations `pfilter_mem_sup_iff_exists` and
   `pfilter_mem_sup_principal_bool` for binary joins of order filters.
2. **Filter–closed set correspondence**: `closedOfPFilter` ($\varphi(\mathscr{F})$),
   `pfilterOfSet` ($\mathscr{F}_Y$), and the dual order isomorphism `closedsOrderIsoPFilter`.
3. **Ideal–open set correspondence and compactness separation**: `complPFilter`
   ($\neg\mathscr{I}$), `idealOfOpen` ($\mathscr{I}_O$), closed-in-open clopen separation via
   compactness (`exists_mem_idealOfOpen_subset_basicSet`), and disjointness of
   $\varphi(\mathscr{F})$ and $\varphi(\neg\mathscr{I})$
   (`disjoint_closedOfPFilter_complPFilter_iff`).
4. **Canonical points of `StoneSpectrum (Bool × Bool)`**: `boolProdFst`, `boolProdSnd`, and
   `boolProdFst_ne_boolProdSnd`.

## Main declarations

- `Papers.arxiv_2404_13480.pfilter_mem_sup_iff_exists`, `pfilter_mem_sup_principal_bool`
- `closedOfPFilter`, `pfilterOfSet`, `closedsOrderIsoPFilter`
- `complPFilter`, `idealOfOpen`, `exists_mem_idealOfOpen_subset_basicSet`,
  `disjoint_closedOfPFilter_complPFilter_iff`
- `boolProdFst`, `boolProdSnd`, `boolProdFst_ne_boolProdSnd`

## Source correspondence

From `main.tex` (`arXiv:2404.13480`, 2025-02-27):

- Section 1 (lines 352–366) & Section 2 (lines 466–486, 570–642):
  `closedOfPFilter`, `pfilterOfSet`, `closedsOrderIsoPFilter`, `complPFilter`, `idealOfOpen`,
  `exists_mem_idealOfOpen_subset_basicSet`, `disjoint_closedOfPFilter_complPFilter_iff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2404_13480

/-! ### Filter joins and the filter–closed set correspondence -/

section SupCharacterization

variable {A : Type*} [SemilatticeInf A] [OrderTop A]

/-- An element `x` lies in `F ⊔ G` iff `a ⊓ b ≤ x` for some `a ∈ F` and `b ∈ G`. -/
theorem pfilter_mem_sup_iff_exists {F G : Order.PFilter A} {x : A} :
    x ∈ F ⊔ G ↔ ∃ a ∈ F, ∃ b ∈ G, a ⊓ b ≤ x := by
  change OrderDual.toDual x ∈ (F ⊔ G).dual ↔ _
  rw [Order.PFilter.dual_sup, Order.Ideal.mem_sup]
  refine ⟨fun ⟨a, ha, b, hb, hab⟩ ↦ ⟨OrderDual.ofDual a, ha, OrderDual.ofDual b, hb, hab⟩,
    fun ⟨a, ha, b, hb, hab⟩ ↦ ⟨OrderDual.toDual a, ha, OrderDual.toDual b, hb, hab⟩⟩

/-- An element `x` lies in `F ⊔ principal a` iff `y ⊓ a ≤ x` for some `y ∈ F`. -/
theorem pfilter_mem_sup_principal_bool {F : Order.PFilter A} {a x : A} :
    x ∈ F ⊔ Order.PFilter.principal a ↔ ∃ y ∈ F, y ⊓ a ≤ x := by
  rw [pfilter_mem_sup_iff_exists]
  refine ⟨fun ⟨y, hy, b, hb, hybx⟩ ↦
      ⟨y, hy, (inf_le_inf_left y (Order.PFilter.mem_principal.mp hb)).trans hybx⟩,
    fun ⟨y, hy, hyax⟩ ↦ ⟨y, hy, a, Order.PFilter.mem_principal.mpr le_rfl, hyax⟩⟩

end SupCharacterization

section FilterClosedCorrespondence

variable {A : Type*} [BooleanAlgebra A]

/-- Closed set $\varphi(\mathscr{F}) = \{u \in \mathrm{Spec}_{\mathrm{B}}(A) \mid
\mathscr{F} \subseteq u\}$ of ultrafilters extending `F`. -/
def closedOfPFilter (F : Order.PFilter A) : Set (StoneSpectrum A) :=
  {u | F ≤ u.toPFilter}

/-- Definitional unfolding of `closedOfPFilter`. -/
lemma closedOfPFilter_def (F : Order.PFilter A) :
    closedOfPFilter F = {u : StoneSpectrum A | F ≤ u.toPFilter} := rfl

@[simp, grind =] lemma mem_closedOfPFilter {F : Order.PFilter A} {u : StoneSpectrum A} :
    u ∈ closedOfPFilter F ↔ F ≤ u.toPFilter := Iff.rfl

/-- `closedOfPFilter F` equals the intersection $\bigcap_{a \in F} \widehat{a}$. -/
theorem closedOfPFilter_eq_iInter (F : Order.PFilter A) :
    closedOfPFilter F = ⋂ a ∈ F, StoneSpectrum.basicSet a := by
  ext u
  simp only [mem_closedOfPFilter, IsConcreteLE.le_iff, Set.mem_iInter,
    StoneSpectrum.mem_basicSet, StoneSpectrum.mem_toPFilter]

/-- `closedOfPFilter F` is closed in `StoneSpectrum A`. -/
theorem isClosed_closedOfPFilter (F : Order.PFilter A) : IsClosed (closedOfPFilter F) := by
  rw [closedOfPFilter_eq_iInter]
  exact isClosed_biInter fun a _ ↦ StoneSpectrum.isClosed_basicSet a

@[simp, grind =] theorem closedOfPFilter_top :
    closedOfPFilter (⊤ : Order.PFilter A) = ∅ := by
  ext u
  simp only [mem_closedOfPFilter, Set.mem_empty_iff_false, iff_false]
  exact fun hle ↦ u.bot_notMem (hle (Order.PFilter.mem_top (⊥ : A)))

@[simp, grind =] theorem closedOfPFilter_bot :
    closedOfPFilter (⊥ : Order.PFilter A) = Set.univ := by
  ext u; simp [bot_le]

@[simp, grind =] theorem closedOfPFilter_principal (a : A) :
    closedOfPFilter (Order.PFilter.principal a) = StoneSpectrum.basicSet a := by
  ext u
  rw [mem_closedOfPFilter, Order.PFilter.principal_le_iff, StoneSpectrum.mem_basicSet,
    StoneSpectrum.mem_toPFilter]

@[simp, grind =] theorem closedOfPFilter_singleton (u : StoneSpectrum A) :
    closedOfPFilter u.toPFilter = {u} := by
  ext v
  simp only [mem_closedOfPFilter, Set.mem_singleton_iff]
  exact ⟨fun h ↦ StoneSpectrum.ext
    (Order.PFilter.eq_of_le_of_isPrime u.isPrime v.isPrime.isProper h).symm,
    fun h ↦ h ▸ le_rfl⟩

@[simp, grind =] theorem closedOfPFilter_sup (F₁ F₂ : Order.PFilter A) :
    closedOfPFilter (F₁ ⊔ F₂) = closedOfPFilter F₁ ∩ closedOfPFilter F₂ := by
  ext u; simp [sup_le_iff]

@[simp, grind =] theorem closedOfPFilter_inf (F₁ F₂ : Order.PFilter A) :
    closedOfPFilter (F₁ ⊓ F₂) = closedOfPFilter F₁ ∪ closedOfPFilter F₂ := by
  ext u
  simp only [mem_closedOfPFilter, Set.mem_union]
  refine ⟨fun h ↦ ?_, fun h ↦ h.elim (inf_le_left.trans ·) (inf_le_right.trans ·)⟩
  by_contra hcon
  push Not at hcon
  have hex₁ : ∃ a ∈ F₁, a ∉ u := by by_contra hno; push Not at hno; exact hcon.1 fun x hx ↦ hno x hx
  have hex₂ : ∃ b ∈ F₂, b ∉ u := by by_contra hno; push Not at hno; exact hcon.2 fun x hx ↦ hno x hx
  obtain ⟨a, haF₁, hau⟩ := hex₁
  obtain ⟨b, hbF₂, hbu⟩ := hex₂
  have hab : a ⊔ b ∈ F₁ ⊓ F₂ :=
    Order.PFilter.mem_inf.mpr ⟨F₁.mem_of_le le_sup_left haF₁, F₂.mem_of_le le_sup_right hbF₂⟩
  exact (u.sup_mem_iff.mp (h hab)).elim hau hbu

@[simp, grind =] theorem closedOfPFilter_subset_basicSet_iff {F : Order.PFilter A} {a : A} :
    closedOfPFilter F ⊆ StoneSpectrum.basicSet a ↔ a ∈ F := by
  refine ⟨fun hsub ↦ ?_, fun ha u hu ↦ hu ha⟩
  by_contra haF
  have hdisj : Disjoint (F : Set A) (Order.Ideal.principal a : Set A) := by
    rw [Set.disjoint_left]
    exact fun x hxF hxI ↦ haF (F.mem_of_le (Order.Ideal.mem_principal.mp hxI) hxF)
  obtain ⟨P, hP, hFP, hPI⟩ := DistribLattice.prime_filter_of_disjoint_filter_ideal hdisj
  exact Set.disjoint_right.mp hPI Order.Ideal.mem_principal_self
    (hsub (a := ⟨P, hP⟩) hFP)

/-- `closedOfPFilter F₁ ⊆ closedOfPFilter F₂` holds iff `F₂ ≤ F₁`. -/
theorem closedOfPFilter_subset_closedOfPFilter_iff {F₁ F₂ : Order.PFilter A} :
    closedOfPFilter F₁ ⊆ closedOfPFilter F₂ ↔ F₂ ≤ F₁ :=
  ⟨fun hsub _ haF₂ ↦ closedOfPFilter_subset_basicSet_iff.mp
    (hsub.trans fun _ hu ↦ StoneSpectrum.mem_basicSet.mpr (hu haF₂)), fun hle _ hu ↦ hle.trans hu⟩

/-- `closedOfPFilter` is injective. -/
theorem closedOfPFilter_injective : Function.Injective (closedOfPFilter (A := A)) :=
  fun _ _ h ↦ le_antisymm
    (closedOfPFilter_subset_closedOfPFilter_iff.mp h.superset)
    (closedOfPFilter_subset_closedOfPFilter_iff.mp h.subset)

@[simp, grind =] theorem closedOfPFilter_eq_empty_iff {F : Order.PFilter A} :
    closedOfPFilter F = ∅ ↔ F = ⊤ := by
  rw [← Set.subset_empty_iff, ← closedOfPFilter_top, closedOfPFilter_subset_closedOfPFilter_iff,
    top_le_iff]

/-- Elementwise recovery of `F` from `closedOfPFilter F`. -/
theorem sInter_closedOfPFilter (F : Order.PFilter A) (a : A) :
    (∀ u ∈ closedOfPFilter F, a ∈ u) ↔ a ∈ F :=
  closedOfPFilter_subset_basicSet_iff

/-- Every proper filter (`F ≠ ⊤`) has nonempty closed image `closedOfPFilter F`. -/
theorem closedOfPFilter_nonempty_of_ne_top {F : Order.PFilter A} (hF : F ≠ ⊤) :
    (closedOfPFilter F).Nonempty :=
  Set.nonempty_iff_ne_empty.mpr (fun h ↦ hF (closedOfPFilter_eq_empty_iff.mp h))

/-- `closedOfPFilter F` is nonempty iff `F ≠ ⊤`. -/
theorem closedOfPFilter_nonempty_iff {F : Order.PFilter A} :
    (closedOfPFilter F).Nonempty ↔ F ≠ ⊤ :=
  Set.nonempty_iff_ne_empty.trans closedOfPFilter_eq_empty_iff.not

/-- The order filter $\mathscr{F}_Y = \{a \in A \mid Y \subseteq \widehat{a}\}$ of a subset
`Y : Set (StoneSpectrum A)`. -/
def pfilterOfSet (Y : Set (StoneSpectrum A)) : Order.PFilter A :=
  Order.IsPFilter.toPFilter <|
    Order.IsPFilter.of_def (F := {a : A | Y ⊆ StoneSpectrum.basicSet a})
      ⟨⊤, by simp⟩
      (fun a ha b hb ↦ ⟨a ⊓ b, by
        rw [Set.mem_ofPred_eq, StoneSpectrum.basicSet_inf]; exact Set.subset_inter ha hb,
        inf_le_left, inf_le_right⟩)
      (fun {a b} hab ha ↦ ha.trans (StoneSpectrum.basicSet_subset_iff.mpr hab))

/-- Definitional unfolding of `pfilterOfSet`. -/
lemma pfilterOfSet_def (Y : Set (StoneSpectrum A)) :
    (pfilterOfSet Y : Set A) = {a : A | Y ⊆ StoneSpectrum.basicSet a} := rfl

@[simp, grind =] lemma mem_pfilterOfSet {Y : Set (StoneSpectrum A)} {a : A} :
    a ∈ pfilterOfSet Y ↔ Y ⊆ StoneSpectrum.basicSet a := Iff.rfl

/-- Every subset `Y` is contained in `closedOfPFilter (pfilterOfSet Y)`. -/
theorem subset_closedOfPFilter_pfilterOfSet (Y : Set (StoneSpectrum A)) :
    Y ⊆ closedOfPFilter (pfilterOfSet Y) :=
  fun _ hu _ ha ↦ ha hu

/-- For every closed `Y`, `closedOfPFilter (pfilterOfSet Y) = Y`. -/
theorem closedOfPFilter_pfilterOfSet_of_isClosed {Y : Set (StoneSpectrum A)} (hY : IsClosed Y) :
    closedOfPFilter (pfilterOfSet Y) = Y := by
  refine Set.Subset.antisymm (fun u hu ↦ ?_) (subset_closedOfPFilter_pfilterOfSet Y)
  by_contra huY
  obtain ⟨_, ⟨a, rfl⟩, hua, haYc⟩ :=
    StoneSpectrum.isTopologicalBasis_range_basicSet.exists_subset_of_mem_open huY hY.isOpen_compl
  have hYac : Y ⊆ StoneSpectrum.basicSet aᶜ := by
    rw [StoneSpectrum.basicSet_compl]; exact Set.subset_compl_comm.mp haYc
  exact (u.compl_mem_iff.mp (hu (mem_pfilterOfSet.mpr hYac))) hua

@[simp, grind =] theorem pfilterOfSet_closedOfPFilter (F : Order.PFilter A) :
    pfilterOfSet (closedOfPFilter F) = F :=
  SetLike.ext fun _ ↦ closedOfPFilter_subset_basicSet_iff

/-- Every closed subset `Y` of `StoneSpectrum A` equals `closedOfPFilter F` for some filter `F`. -/
theorem exists_pfilter_closedOfPFilter_eq {Y : Set (StoneSpectrum A)} (hY : IsClosed Y) :
    ∃ F : Order.PFilter A, Y = closedOfPFilter F :=
  ⟨pfilterOfSet Y, (closedOfPFilter_pfilterOfSet_of_isClosed hY).symm⟩

variable (A) in
/-- Dual order isomorphism `TopologicalSpace.Closeds (StoneSpectrum A) ≃o (Order.PFilter A)ᵒᵈ`. -/
def closedsOrderIsoPFilter :
    TopologicalSpace.Closeds (StoneSpectrum A) ≃o (Order.PFilter A)ᵒᵈ where
  toFun Y := OrderDual.toDual (pfilterOfSet (Y : Set (StoneSpectrum A)))
  invFun F := ⟨closedOfPFilter (OrderDual.ofDual F), isClosed_closedOfPFilter _⟩
  left_inv Y := TopologicalSpace.Closeds.ext (closedOfPFilter_pfilterOfSet_of_isClosed Y.isClosed)
  right_inv F := congrArg OrderDual.toDual (pfilterOfSet_closedOfPFilter _)
  map_rel_iff' {Y₁ Y₂} := by
    change pfilterOfSet (Y₂ : Set (StoneSpectrum A)) ≤ pfilterOfSet (Y₁ : Set (StoneSpectrum A)) ↔
      (Y₁ : Set (StoneSpectrum A)) ⊆ Y₂
    refine ⟨fun hle ↦ ?_, fun hsub _ ha ↦ hsub.trans ha⟩
    rw [← closedOfPFilter_pfilterOfSet_of_isClosed Y₁.isClosed,
      ← closedOfPFilter_pfilterOfSet_of_isClosed Y₂.isClosed]
    exact closedOfPFilter_subset_closedOfPFilter_iff.mpr hle

lemma closedsOrderIsoPFilter_def :
    (closedsOrderIsoPFilter A :
        TopologicalSpace.Closeds (StoneSpectrum A) → (Order.PFilter A)ᵒᵈ) =
      fun (Y : TopologicalSpace.Closeds (StoneSpectrum A)) ↦
        OrderDual.toDual (pfilterOfSet (Y : Set (StoneSpectrum A))) := rfl

@[simp, grind =] lemma closedsOrderIsoPFilter_apply
    (Y : TopologicalSpace.Closeds (StoneSpectrum A)) :
    closedsOrderIsoPFilter A Y = OrderDual.toDual (pfilterOfSet (Y : Set (StoneSpectrum A))) := rfl

@[simp, grind =] lemma coe_closedsOrderIsoPFilter_symm_apply (F : (Order.PFilter A)ᵒᵈ) :
    ((closedsOrderIsoPFilter A).symm F : Set (StoneSpectrum A)) =
      closedOfPFilter (OrderDual.ofDual F) := rfl

end FilterClosedCorrespondence

/-! ### Ideal–open set correspondence and compactness separation -/

section ComplPFilter

variable {A : Type*} [BooleanAlgebra A]

/-- Dual complement filter $\neg \mathscr{I} = \{b \in A \mid b^{\mathrm{c}} \in \mathscr{I}\}$. -/
def complPFilter (I : Order.Ideal A) : Order.PFilter A :=
  Order.IsPFilter.toPFilter <|
    Order.IsPFilter.of_def (F := {b : A | bᶜ ∈ I})
      ⟨⊤, by simp⟩
      (fun b₁ hb₁ b₂ hb₂ ↦ ⟨b₁ ⊓ b₂, by
        rw [Set.mem_ofPred_eq, compl_inf]; exact I.sup_mem hb₁ hb₂,
        inf_le_left, inf_le_right⟩)
      (fun {b₁ b₂} hle hb₁ ↦ I.lower (compl_le_compl hle) hb₁)

/-- Definitional unfolding of `complPFilter`. -/
lemma complPFilter_def (I : Order.Ideal A) :
    (complPFilter I : Set A) = {b : A | bᶜ ∈ I} := rfl

@[simp, grind =] lemma mem_complPFilter {I : Order.Ideal A} {b : A} :
    b ∈ complPFilter I ↔ bᶜ ∈ I := Iff.rfl

/-- Carrier of `complPFilter I` as the elementwise complement image `compl '' I`. -/
theorem coe_complPFilter (I : Order.Ideal A) :
    (complPFilter I : Set A) = compl '' (I : Set A) := by
  ext b
  refine ⟨fun hb ↦ ⟨bᶜ, hb, compl_compl b⟩, fun ⟨a, ha, hab⟩ ↦ ?_⟩
  change bᶜ ∈ I; rw [← hab, compl_compl]; exact ha

/-- `complPFilter` preserves and reflects inclusion. -/
theorem complPFilter_le_complPFilter_iff {I₁ I₂ : Order.Ideal A} :
    complPFilter I₁ ≤ complPFilter I₂ ↔ I₁ ≤ I₂ :=
  ⟨fun h a ha ↦ by
      have hac : aᶜ ∈ complPFilter I₁ := mem_complPFilter.mpr (by simpa using ha)
      simpa [mem_complPFilter] using h hac,
    fun h _ hb ↦ h hb⟩

/-- `complPFilter` is injective. -/
theorem complPFilter_injective : Function.Injective (complPFilter (A := A)) :=
  fun _ _ h ↦ le_antisymm
    (complPFilter_le_complPFilter_iff.mp h.le)
    (complPFilter_le_complPFilter_iff.mp h.ge)

@[simp, grind =] theorem complPFilter_inf (I₁ I₂ : Order.Ideal A) :
    complPFilter (I₁ ⊓ I₂) = complPFilter I₁ ⊓ complPFilter I₂ :=
  SetLike.ext fun _ ↦ Iff.rfl

@[simp, grind =] theorem complPFilter_sup (I₁ I₂ : Order.Ideal A) :
    complPFilter (I₁ ⊔ I₂) = complPFilter I₁ ⊔ complPFilter I₂ := by
  refine SetLike.ext fun b ↦ ?_
  rw [mem_complPFilter, Order.Ideal.mem_sup, pfilter_mem_sup_iff_exists]
  refine ⟨fun ⟨i, hi, j, hj, hle⟩ ↦
      ⟨iᶜ, mem_complPFilter.mpr (by simpa using hi),
       jᶜ, mem_complPFilter.mpr (by simpa using hj),
       by simpa [compl_sup] using compl_le_compl hle⟩,
    fun ⟨a, ha, c, hc, hle⟩ ↦
      ⟨aᶜ, ha, cᶜ, hc, by simpa [compl_inf] using compl_le_compl hle⟩⟩

@[simp, grind =] theorem complPFilter_bot : complPFilter (⊥ : Order.Ideal A) = ⊥ := by
  refine SetLike.ext fun b ↦ ?_
  rw [mem_complPFilter, Order.PFilter.mem_bot, ← Order.Ideal.principal_bot,
    Order.Ideal.mem_principal, le_bot_iff, compl_eq_bot]

@[simp, grind =] theorem complPFilter_top : complPFilter (⊤ : Order.Ideal A) = ⊤ :=
  SetLike.ext fun _ ↦ ⟨fun _ ↦ trivial, fun _ ↦ trivial⟩

end ComplPFilter

section IdealOpenCorrespondence

variable {A : Type*} [BooleanAlgebra A]

/-- Characterization of $\varphi(\neg\mathscr{I})$ as ultrafilters disjoint from `I`. -/
theorem closedOfPFilter_complPFilter_eq (I : Order.Ideal A) :
    closedOfPFilter (complPFilter I) = {u : StoneSpectrum A | ∀ a ∈ I, a ∉ u} := by
  ext u
  refine ⟨fun hu a ha hau ↦ ?_, fun hu b hb ↦ ?_⟩
  · exact (u.compl_mem_iff.mp (hu (mem_complPFilter.mpr (by simpa using ha)))) hau
  · exact compl_compl b ▸ u.compl_mem_iff.mpr (hu bᶜ hb)

/-- Representation of $\varphi(\neg\mathscr{I})$ as
$(\bigcup_{a \in \mathscr{I}} \widehat{a})^{\mathrm{c}}$. -/
theorem closedOfPFilter_complPFilter_eq_compl_iUnion (I : Order.Ideal A) :
    closedOfPFilter (complPFilter I) = (⋃ a ∈ I, StoneSpectrum.basicSet a)ᶜ := by
  rw [closedOfPFilter_complPFilter_eq]; ext u; simp

/-- $\varphi(\neg(\mathscr{I}_1 \cap \mathscr{I}_2)) =
\varphi(\neg\mathscr{I}_1) \cup \varphi(\neg\mathscr{I}_2)$. -/
theorem closedOfPFilter_complPFilter_inf (I₁ I₂ : Order.Ideal A) :
    closedOfPFilter (complPFilter (I₁ ⊓ I₂)) =
      closedOfPFilter (complPFilter I₁) ∪ closedOfPFilter (complPFilter I₂) := by
  rw [complPFilter_inf, closedOfPFilter_inf]

/-- The order ideal $\mathscr{I}_O = \{a \in A \mid \widehat{a} \subseteq O\}$ of a subset `O`. -/
def idealOfOpen (O : Set (StoneSpectrum A)) : Order.Ideal A where
  carrier := {a : A | StoneSpectrum.basicSet a ⊆ O}
  lower' {_ _} hxy hy := (StoneSpectrum.basicSet_subset_iff.mpr hxy).trans hy
  nonempty' := ⟨⊥, by simp⟩
  directed' x hx y hy := ⟨x ⊔ y, by
    change StoneSpectrum.basicSet (x ⊔ y) ⊆ O
    rw [StoneSpectrum.basicSet_sup]; exact Set.union_subset hx hy,
    le_sup_left, le_sup_right⟩

/-- Definitional unfolding of `idealOfOpen`. -/
lemma idealOfOpen_def (O : Set (StoneSpectrum A)) :
    (idealOfOpen O : Set A) = {a : A | StoneSpectrum.basicSet a ⊆ O} := rfl

@[simp, grind =] lemma mem_idealOfOpen {O : Set (StoneSpectrum A)} {a : A} :
    a ∈ idealOfOpen O ↔ StoneSpectrum.basicSet a ⊆ O := Iff.rfl

/-- Every open `O` in `StoneSpectrum A` equals $\bigcup_{a \in \mathscr{I}_O} \widehat{a}$. -/
theorem isOpen_eq_iUnion_idealOfOpen {O : Set (StoneSpectrum A)} (hO : IsOpen O) :
    O = ⋃ a ∈ idealOfOpen O, StoneSpectrum.basicSet a := by
  refine Set.Subset.antisymm (fun u hu ↦ ?_) (Set.iUnion₂_subset fun _ ha ↦ ha)
  obtain ⟨_, ⟨a, rfl⟩, hua, haO⟩ :=
    StoneSpectrum.isTopologicalBasis_range_basicSet.exists_subset_of_mem_open hu hO
  exact Set.mem_iUnion₂.mpr ⟨a, haO, hua⟩

/-- $(\varphi(\neg\mathscr{I}))^{\mathrm{c}}$ is open in `StoneSpectrum A`. -/
theorem isOpen_compl_closedOfPFilter_complPFilter (I : Order.Ideal A) :
    IsOpen (closedOfPFilter (complPFilter I))ᶜ :=
  (isClosed_closedOfPFilter (complPFilter I)).isOpen_compl

@[simp, grind =] theorem idealOfOpen_compl_closedOfPFilter_complPFilter (I : Order.Ideal A) :
    idealOfOpen (closedOfPFilter (complPFilter I))ᶜ = I := by
  refine SetLike.ext fun a ↦ ?_
  rw [mem_idealOfOpen, Set.subset_compl_comm, ← StoneSpectrum.basicSet_compl,
    closedOfPFilter_subset_basicSet_iff, mem_complPFilter, compl_compl]

/-- Every open `O` has closed complement `Oᶜ = closedOfPFilter (complPFilter (idealOfOpen O))`. -/
theorem compl_eq_closedOfPFilter_complPFilter_idealOfOpen
    {O : Set (StoneSpectrum A)} (hO : IsOpen O) :
    Oᶜ = closedOfPFilter (complPFilter (idealOfOpen O)) := by
  rw [closedOfPFilter_complPFilter_eq_compl_iUnion, ← isOpen_eq_iUnion_idealOfOpen hO]

/-- Compactness separation: if `Y` is closed, `O` is open, and `Y ⊆ O`, then there exists
`b ∈ idealOfOpen O` with `Y ⊆ basicSet b`. -/
theorem exists_mem_idealOfOpen_subset_basicSet {Y O : Set (StoneSpectrum A)}
    (hY : IsClosed Y) (hO : IsOpen O) (hYO : Y ⊆ O) :
    ∃ b ∈ idealOfOpen O, Y ⊆ StoneSpectrum.basicSet b := by
  have hcov : Y ⊆ ⋃ a : {a : A // a ∈ idealOfOpen O}, StoneSpectrum.basicSet a.1 := by
    intro u hu
    obtain ⟨a, ha, hua⟩ := Set.mem_iUnion₂.mp ((isOpen_eq_iUnion_idealOfOpen hO).subset (hYO hu))
    exact Set.mem_iUnion.mpr ⟨⟨a, ha⟩, hua⟩
  obtain ⟨t, ht⟩ := hY.isCompact.elim_finite_subcover
    (fun a : {a : A // a ∈ idealOfOpen O} ↦ StoneSpectrum.basicSet a.1)
    (fun a ↦ StoneSpectrum.isOpen_basicSet a.1) hcov
  refine ⟨t.sup Subtype.val, (Order.Ideal.finsetSup_mem_iff (idealOfOpen O)).mpr fun a _ ↦ a.2, ?_⟩
  rw [StoneSpectrum.basicSet_finsetSup]
  exact ht

/-- Compactness separation in filter–ideal form: if `Y` is closed, `O` is open, and `Y ⊆ O`, then
there exists `b ∈ pfilterOfSet Y` with `b ∈ idealOfOpen O`. -/
theorem exists_mem_pfilterOfSet_mem_idealOfOpen {Y O : Set (StoneSpectrum A)}
    (hY : IsClosed Y) (hO : IsOpen O) (hYO : Y ⊆ O) :
    ∃ b ∈ pfilterOfSet Y, b ∈ idealOfOpen O := by
  obtain ⟨b, hbO, hYb⟩ := exists_mem_idealOfOpen_subset_basicSet hY hO hYO
  exact ⟨b, mem_pfilterOfSet.mpr hYb, hbO⟩

/-- Disjointness of $\varphi(\mathscr{F})$ and $\varphi(\neg\mathscr{I})$ is equivalent to
$\mathscr{F} \cap \mathscr{I} \neq \emptyset$. -/
theorem disjoint_closedOfPFilter_complPFilter_iff (F : Order.PFilter A) (I : Order.Ideal A) :
    Disjoint (closedOfPFilter F) (closedOfPFilter (complPFilter I)) ↔
      ¬ Disjoint (F : Set A) (I : Set A) := by
  rw [Set.not_disjoint_iff]
  refine ⟨fun hdisj ↦ ?_, fun ⟨a, haF, haI⟩ ↦ ?_⟩
  · by_contra hno
    have hFI : Disjoint (F : Set A) (I : Set A) :=
      Set.disjoint_left.mpr fun a haF haI ↦ hno ⟨a, haF, haI⟩
    obtain ⟨P, hP, hFP, hPI⟩ := DistribLattice.prime_filter_of_disjoint_filter_ideal hFI
    let u : StoneSpectrum A := ⟨P, hP⟩
    have huI : u ∈ closedOfPFilter (complPFilter I) := fun b hb ↦
      compl_compl b ▸ u.compl_mem_iff.mpr (Set.disjoint_right.mp hPI hb)
    exact (Set.disjoint_left.mp hdisj (show u ∈ closedOfPFilter F from hFP)) huI
  · refine Set.disjoint_left.mpr fun u huF huI ↦ ?_
    exact (u.compl_mem_iff.mp (huI (mem_complPFilter.mpr (by simpa using haI)))) (huF haF)

/-- Existential form of the filter–ideal disjointness criterion. -/
theorem disjoint_closedOfPFilter_complPFilter_iff_exists
    (F : Order.PFilter A) (I : Order.Ideal A) :
    Disjoint (closedOfPFilter F) (closedOfPFilter (complPFilter I)) ↔ ∃ a ∈ F, a ∈ I :=
  (disjoint_closedOfPFilter_complPFilter_iff F I).trans Set.not_disjoint_iff

end IdealOpenCorrespondence

/-! ### Canonical points of `StoneSpectrum (Bool × Bool)` -/

section BoolProdPoints

/-- First canonical ultrafilter in `StoneSpectrum (Bool × Bool)`, generated by `(true, false)`. -/
def boolProdFst : StoneSpectrum (Bool × Bool) :=
  ⟨Order.PFilter.principal (true, false),
    Order.PFilter.isUltrafilter_iff_isPrime.mp StoneSpectrum.isUltrafilter_principal_bool_prod⟩

/-- Second canonical ultrafilter in `StoneSpectrum (Bool × Bool)`, generated by `(false, true)`. -/
def boolProdSnd : StoneSpectrum (Bool × Bool) :=
  ⟨Order.PFilter.principal (false, true),
    Order.PFilter.isUltrafilter_iff_isPrime.mp
      { isProper := Order.PFilter.isProper_of_notMem (x := (false, false)) (by simp)
        mem_or_compl := fun ⟨_, b₂⟩ ↦ by
          cases b₂
          · refine Or.inr ?_; rw [Order.PFilter.mem_principal]; exact ⟨bot_le, le_top⟩
          · refine Or.inl ?_; rw [Order.PFilter.mem_principal]; exact ⟨bot_le, le_rfl⟩ }⟩

/-- `boolProdFst` and `boolProdSnd` are distinct points of `StoneSpectrum (Bool × Bool)`. -/
theorem boolProdFst_ne_boolProdSnd : boolProdFst ≠ boolProdSnd := by
  intro h
  have hmem : ((true, false) : Bool × Bool) ∈ boolProdSnd := by
    rw [← h]; exact Order.PFilter.mem_principal.mpr le_rfl
  exact Bool.false_ne_true (eq_top_iff.mpr hmem.2)

end BoolProdPoints

end Papers.arxiv_2404_13480
