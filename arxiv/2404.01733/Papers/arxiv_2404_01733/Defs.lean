module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Borodulin-Nadzieja, Barnabás Farkas,
   Sebastian Jachimek, Anna Pelczar-Barwacz, "The zoo of combinatorial Banach spaces",
   arXiv:2404.01733, https://arxiv.org/abs/2404.01733, DOI:
   https://doi.org/10.4064/sm240407-14-1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.Constructions.SumProd

/-!
# Generating Families, Coordinate Projections, and Extended Combinatorial Norms

This module defines the combinatorial and set-topological foundations of *The zoo of combinatorial
Banach spaces* (`arXiv:2404.01733`, Sections 1 and 2):

1. **Cantor-space identification** (`setToCantor : Set Ω ≃ (Ω → Bool)`), topological closure
   `cantorClosure` ($\overline{\mathcal{C}}$), closedness `IsCantorClosed`, and compactness
   `IsCantorCompact` in $\mathcal{P}(\Omega) \simeq 2^\Omega$.
2. **Combinatorial family predicates and operations**: covers `IsCover`, hereditary families
   `IsHereditary`, hereditary closure `hereditaryClosure` ($\mathrm{hc}(\mathcal{C})$), finite
   hereditary covers `IsFHC` / `FHC` ($\mathrm{FHC}$), adequate families `IsAdequate` / `ADQ`
   ($\mathrm{ADQ}$), subset restrictions `restrictFamily` / `restrictSubsets`
   ($\mathcal{C} \upharpoonright H$), and maximal elements `maxSubsets` ($\max(\mathcal{H})$).
3. **Coordinate projections and extended combinatorial norms**: `coordProj` ($P_A$),
   `combENorm` ($\|\bullet\|_{\mathcal{C}} \in [0, \infty]$), `IsFinMem`, and `IsExhMem`.

The normed spaces $\mathrm{FIN}(\mathcal{C})$ and $X_{\mathcal{C}} = \mathrm{EXH}(\mathcal{C})$
and their Schauder basis structure are constructed in `Papers.arxiv_2404_01733.Spaces`.

## Main declarations

- `Papers.arxiv_2404_01733.setToCantor`, `Papers.arxiv_2404_01733.cantorClosure`,
  `Papers.arxiv_2404_01733.IsCantorClosed`, `Papers.arxiv_2404_01733.IsCantorCompact`
- `Papers.arxiv_2404_01733.IsCover`, `Papers.arxiv_2404_01733.IsHereditary`,
  `Papers.arxiv_2404_01733.hereditaryClosure`, `Papers.arxiv_2404_01733.IsFHC`,
  `Papers.arxiv_2404_01733.FHC`, `Papers.arxiv_2404_01733.IsAdequate`,
  `Papers.arxiv_2404_01733.ADQ`, `Papers.arxiv_2404_01733.restrictFamily`,
  `Papers.arxiv_2404_01733.restrictSubsets`, `Papers.arxiv_2404_01733.maxSubsets`
- `Papers.arxiv_2404_01733.coordProj`, `Papers.arxiv_2404_01733.combENorm`,
  `Papers.arxiv_2404_01733.IsFinMem`, `Papers.arxiv_2404_01733.IsExhMem`

## Source correspondence

- `ZOO-fin.tex`, lines 154–160, 232–260, 304–305
  (`arXiv:2404.01733`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2404_01733

open Filter Function Set Topology
open scoped BigOperators ENNReal NNReal

/-! ### 1. Cantor-space identification $\mathcal{P}(\Omega) \simeq 2^\Omega$ and closure -/

section CantorBridge

variable {Ω : Type*}

/-- Canonical bijection identifying $\mathcal{P}(\Omega)$ with Cantor space
$\Omega \to \mathrm{Bool}$ via characteristic functions. -/
def setToCantor : Set Ω ≃ (Ω → Bool) where
  toFun A k := by classical exact decide (k ∈ A)
  invFun x := {k : Ω | x k = true}
  left_inv A := by classical ext k; simp
  right_inv x := by classical funext k; cases h : x k <;> simp [h]

theorem setToCantor_def (A : Set Ω) (k : Ω) :
    setToCantor A k = (let _ := Classical.propDecidable; decide (k ∈ A)) := by
  rfl

@[simp, grind =]
theorem setToCantor_apply_eq_true_iff (A : Set Ω) (k : Ω) :
    setToCantor A k = true ↔ k ∈ A := by
  classical simp [setToCantor]

@[simp, grind =]
theorem setToCantor_apply_eq_false_iff (A : Set Ω) (k : Ω) :
    setToCantor A k = false ↔ k ∉ A := by
  classical simp [setToCantor]

@[simp, grind =]
theorem setToCantor_symm_apply (x : Ω → Bool) :
    setToCantor.symm x = {k : Ω | x k = true} := by
  rfl

@[grind =]
theorem mem_setToCantor_symm_iff (x : Ω → Bool) (k : Ω) :
    k ∈ setToCantor.symm x ↔ x k = true := by
  simp

@[simp]
theorem setToCantor_empty : setToCantor (∅ : Set Ω) = fun _ ↦ false := by
  funext k; simp

@[simp]
theorem setToCantor_univ : setToCantor (univ : Set Ω) = fun _ ↦ true := by
  funext k; simp

theorem setToCantor_union (A B : Set Ω) :
    setToCantor (A ∪ B) = fun k ↦ setToCantor A k || setToCantor B k := by
  funext k; exact Bool.eq_iff_iff.mpr (by simp)

theorem setToCantor_inter (A B : Set Ω) :
    setToCantor (A ∩ B) = fun k ↦ setToCantor A k && setToCantor B k := by
  funext k; exact Bool.eq_iff_iff.mpr (by simp)

theorem setToCantor_compl (A : Set Ω) :
    setToCantor Aᶜ = fun k ↦ !(setToCantor A k) := by
  funext k; exact Bool.eq_iff_iff.mpr (by simp)

/-- Topological closure $\overline{\mathcal{C}}$ of $\mathcal{C} \subseteq \mathcal{P}(\Omega)$
with respect to the product topology on $2^\Omega$. -/
def cantorClosure (𝒞 : Set (Set Ω)) : Set (Set Ω) :=
  setToCantor ⁻¹' closure (setToCantor '' 𝒞)

theorem cantorClosure_def (𝒞 : Set (Set Ω)) :
    cantorClosure 𝒞 = setToCantor ⁻¹' closure (setToCantor '' 𝒞) := by
  rfl

@[simp]
theorem image_setToCantor_cantorClosure (𝒞 : Set (Set Ω)) :
    setToCantor '' cantorClosure 𝒞 = closure (setToCantor '' 𝒞) := by
  exact setToCantor.image_preimage _

theorem subset_cantorClosure (𝒞 : Set (Set Ω)) : 𝒞 ⊆ cantorClosure 𝒞 := fun _ hA ↦ by
  exact subset_closure (mem_image_of_mem setToCantor hA)

theorem cantorClosure_mono {𝒞₁ 𝒞₂ : Set (Set Ω)} (h : 𝒞₁ ⊆ 𝒞₂) :
    cantorClosure 𝒞₁ ⊆ cantorClosure 𝒞₂ := by
  exact preimage_mono (closure_mono (image_mono h))

@[simp]
theorem cantorClosure_idem (𝒞 : Set (Set Ω)) :
    cantorClosure (cantorClosure 𝒞) = cantorClosure 𝒞 := by
  simp [cantorClosure]

@[simp]
theorem cantorClosure_empty : cantorClosure (∅ : Set (Set Ω)) = ∅ := by
  simp [cantorClosure]

/-- Finite-coordinate characterization of membership in $\overline{\mathcal{C}}$:
$A \in \overline{\mathcal{C}}$ iff for every finite set $I \subseteq \Omega$, some
$C \in \mathcal{C}$ agrees with $A$ on $I$. -/
theorem mem_cantorClosure_iff_finset {𝒞 : Set (Set Ω)} {A : Set Ω} :
    A ∈ cantorClosure 𝒞 ↔ ∀ I : Finset Ω, ∃ C ∈ 𝒞, ∀ k ∈ I, (k ∈ C ↔ k ∈ A) := by
  rw [cantorClosure_def, mem_preimage, mem_closure_iff]
  refine ⟨fun h I ↦ ?_, fun h U hUo hxU ↦ ?_⟩
  · let U : Set (Ω → Bool) := ⋂ k ∈ I, (fun y : Ω → Bool ↦ y k) ⁻¹' {setToCantor A k}
    have hUo : IsOpen U := I.finite_toSet.isOpen_biInter fun k _ ↦
      (isOpen_discrete _).preimage (continuous_apply k)
    obtain ⟨_, ⟨hyU, C, hC, rfl⟩⟩ := h U hUo (by simp [U])
    refine ⟨C, hC, fun k hk ↦ ?_⟩
    have hk' : setToCantor C k = setToCantor A k := by
      simpa [U] using mem_iInter₂.mp hyU k hk
    rw [← setToCantor_apply_eq_true_iff C k, ← setToCantor_apply_eq_true_iff A k, hk']
  · have hnhds : U ∈ 𝓝 (setToCantor A) := hUo.mem_nhds hxU
    rw [nhds_pi, Filter.mem_pi'] at hnhds
    obtain ⟨I, t, ht, hsub⟩ := hnhds
    obtain ⟨C, hC, hCA⟩ := h I
    refine ⟨setToCantor C, hsub fun k hk ↦ ?_, mem_image_of_mem setToCantor hC⟩
    have heq : setToCantor C k = setToCantor A k :=
      Bool.eq_iff_iff.mpr ((setToCantor_apply_eq_true_iff C k).trans
        ((hCA k hk).trans (setToCantor_apply_eq_true_iff A k).symm))
    rw [heq]; exact mem_of_mem_nhds (ht k)

/-- A family $\mathcal{C} \subseteq \mathcal{P}(\Omega)$ is closed in
$\mathcal{P}(\Omega) \simeq 2^\Omega$. -/
def IsCantorClosed (𝒞 : Set (Set Ω)) : Prop :=
  IsClosed (setToCantor '' 𝒞)

theorem isCantorClosed_def (𝒞 : Set (Set Ω)) :
    IsCantorClosed 𝒞 = IsClosed (setToCantor '' 𝒞) := by
  rfl

@[simp, grind =]
theorem isCantorClosed_iff {𝒞 : Set (Set Ω)} :
    IsCantorClosed 𝒞 ↔ IsClosed (setToCantor '' 𝒞) := by
  rfl

theorem isCantorClosed_iff_cantorClosure_eq {𝒞 : Set (Set Ω)} :
    IsCantorClosed 𝒞 ↔ cantorClosure 𝒞 = 𝒞 := by
  rw [isCantorClosed_iff, ← closure_eq_iff_isClosed]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [cantorClosure_def, h, setToCantor.preimage_image]
  · rw [← image_setToCantor_cantorClosure, h]

/-- A family $\mathcal{C} \subseteq \mathcal{P}(\Omega)$ is compact in
$\mathcal{P}(\Omega) \simeq 2^\Omega$. -/
def IsCantorCompact (𝒞 : Set (Set Ω)) : Prop :=
  IsCompact (setToCantor '' 𝒞)

theorem isCantorCompact_def (𝒞 : Set (Set Ω)) :
    IsCantorCompact 𝒞 = IsCompact (setToCantor '' 𝒞) := by
  rfl

@[simp, grind =]
theorem isCantorCompact_iff {𝒞 : Set (Set Ω)} :
    IsCantorCompact 𝒞 ↔ IsCompact (setToCantor '' 𝒞) := by
  rfl

theorem isCantorCompact_iff_isCantorClosed {𝒞 : Set (Set Ω)} :
    IsCantorCompact 𝒞 ↔ IsCantorClosed 𝒞 :=
  ⟨fun h ↦ h.isClosed, fun h ↦ h.isCompact⟩

theorem isCantorCompact_iff_cantorClosure_eq {𝒞 : Set (Set Ω)} :
    IsCantorCompact 𝒞 ↔ cantorClosure 𝒞 = 𝒞 :=
  isCantorCompact_iff_isCantorClosed.trans isCantorClosed_iff_cantorClosure_eq

theorem isCantorCompact_cantorClosure (𝒞 : Set (Set Ω)) :
    IsCantorCompact (cantorClosure 𝒞) := by
  rw [isCantorCompact_iff, image_setToCantor_cantorClosure]
  exact isClosed_closure.isCompact

end CantorBridge

/-! ### 2. Generating families: covers, hereditary closure, $\mathrm{FHC}$, $\mathrm{ADQ}$ -/

section Families

variable {Ω : Type*}

/-- A family $\mathcal{C} \subseteq \mathcal{P}(\Omega)$ covers $\Omega$ if every element of
$\Omega$ belongs to some member of $\mathcal{C}$. -/
class IsCover (𝒞 : Set (Set Ω)) : Prop where
  /-- Every point of $\Omega$ belongs to at least one member of $\mathcal{C}$. -/
  covers : ∀ k : Ω, ∃ C ∈ 𝒞, k ∈ C

theorem isCover_iff {𝒞 : Set (Set Ω)} :
    IsCover 𝒞 ↔ ∀ k : Ω, ∃ C ∈ 𝒞, k ∈ C :=
  ⟨fun h ↦ h.covers, fun h ↦ ⟨h⟩⟩

theorem IsCover.mono {𝒞₁ 𝒞₂ : Set (Set Ω)} (h₁ : IsCover 𝒞₁) (hsub : 𝒞₁ ⊆ 𝒞₂) :
    IsCover 𝒞₂ :=
  ⟨fun k ↦ let ⟨C, hC, hk⟩ := h₁.covers k; ⟨C, hsub hC, hk⟩⟩

instance instIsCoverCantorClosure (𝒞 : Set (Set Ω)) [h𝒞 : IsCover 𝒞] :
    IsCover (cantorClosure 𝒞) :=
  h𝒞.mono (subset_cantorClosure 𝒞)

/-- A family $\mathcal{C} \subseteq \mathcal{P}(\Omega)$ is hereditary if it is downward closed
under set inclusion. -/
class IsHereditary (𝒞 : Set (Set Ω)) : Prop where
  /-- Downward closure under set inclusion. -/
  subset_mem : ∀ ⦃E C : Set Ω⦄, E ⊆ C → C ∈ 𝒞 → E ∈ 𝒞

theorem isHereditary_iff {𝒞 : Set (Set Ω)} :
    IsHereditary 𝒞 ↔ ∀ ⦃E C : Set Ω⦄, E ⊆ C → C ∈ 𝒞 → E ∈ 𝒞 :=
  ⟨fun h ↦ h.subset_mem, fun h ↦ ⟨h⟩⟩

theorem IsHereditary.empty_mem {𝒞 : Set (Set Ω)} [h : IsHereditary 𝒞] (hne : 𝒞.Nonempty) :
    ∅ ∈ 𝒞 :=
  let ⟨C, hC⟩ := hne; h.subset_mem (empty_subset C) hC

theorem IsHereditary.singleton_mem (𝒞 : Set (Set Ω)) [h : IsHereditary 𝒞] [hcov : IsCover 𝒞]
    (k : Ω) : {k} ∈ 𝒞 :=
  let ⟨_, hC, hk⟩ := hcov.covers k; h.subset_mem (singleton_subset_iff.mpr hk) hC

/-- The hereditary closure
$\mathrm{hc}(\mathcal{C}) = \{E \subseteq \Omega : \exists C \in \mathcal{C},\; E \subseteq C\}$. -/
def hereditaryClosure (𝒞 : Set (Set Ω)) : Set (Set Ω) :=
  {E : Set Ω | ∃ C ∈ 𝒞, E ⊆ C}

theorem hereditaryClosure_def (𝒞 : Set (Set Ω)) :
    hereditaryClosure 𝒞 = {E : Set Ω | ∃ C ∈ 𝒞, E ⊆ C} := by
  rfl

@[simp, grind =]
theorem mem_hereditaryClosure_iff {𝒞 : Set (Set Ω)} {E : Set Ω} :
    E ∈ hereditaryClosure 𝒞 ↔ ∃ C ∈ 𝒞, E ⊆ C := by
  rfl

theorem subset_hereditaryClosure (𝒞 : Set (Set Ω)) : 𝒞 ⊆ hereditaryClosure 𝒞 :=
  fun C hC ↦ ⟨C, hC, Subset.rfl⟩

instance instIsHereditaryHereditaryClosure (𝒞 : Set (Set Ω)) :
    IsHereditary (hereditaryClosure 𝒞) :=
  ⟨fun _ _ hEC ⟨D, hD, hCD⟩ ↦ ⟨D, hD, hEC.trans hCD⟩⟩

@[simp]
theorem hereditaryClosure_eq_self (𝒞 : Set (Set Ω)) [h : IsHereditary 𝒞] :
    hereditaryClosure 𝒞 = 𝒞 :=
  Subset.antisymm (fun _ ⟨_, hC, hEC⟩ ↦ h.subset_mem hEC hC) (subset_hereditaryClosure 𝒞)

instance instIsCoverHereditaryClosure (𝒞 : Set (Set Ω)) [h𝒞 : IsCover 𝒞] :
    IsCover (hereditaryClosure 𝒞) :=
  h𝒞.mono (subset_hereditaryClosure 𝒞)

/-- The collection $[\Omega]^{<\infty}$ of all finite subsets of $\Omega$. -/
def finiteSubsets (Ω : Type*) : Set (Set Ω) :=
  {E : Set Ω | E.Finite}

@[simp, grind =]
theorem mem_finiteSubsets_iff {E : Set Ω} : E ∈ finiteSubsets Ω ↔ E.Finite := by
  rfl

/-- The collection $[\Omega]^\infty$ of all infinite subsets of $\Omega$. -/
def infiniteSubsets (Ω : Type*) : Set (Set Ω) :=
  {A : Set Ω | A.Infinite}

@[simp, grind =]
theorem mem_infiniteSubsets_iff {A : Set Ω} : A ∈ infiniteSubsets Ω ↔ A.Infinite := by
  rfl

/-- The collection $[\Omega]^{\le n}$ of finite subsets of $\Omega$ of cardinality at most $n$. -/
def atMostSubsets (Ω : Type*) (n : ℕ) : Set (Set Ω) :=
  {E : Set Ω | E.Finite ∧ E.ncard ≤ n}

@[simp, grind =]
theorem mem_atMostSubsets_iff {n : ℕ} {E : Set Ω} :
    E ∈ atMostSubsets Ω n ↔ E.Finite ∧ E.ncard ≤ n := by
  rfl

/-- A family $\mathcal{F} \subseteq \mathcal{P}(\Omega)$ belongs to $\mathrm{FHC}(\Omega)$ if it is
nonempty, consists of finite sets, is hereditary, and covers $\Omega$. -/
class IsFHC (ℱ : Set (Set Ω)) : Prop extends IsHereditary ℱ, IsCover ℱ where
  /-- The empty set belongs to $\mathcal{F}$. -/
  empty_mem : ∅ ∈ ℱ
  /-- Every member of $\mathcal{F}$ is finite. -/
  finite : ∀ ⦃F : Set Ω⦄, F ∈ ℱ → F.Finite

theorem isFHC_iff {ℱ : Set (Set Ω)} :
    IsFHC ℱ ↔ ∅ ∈ ℱ ∧ (∀ F ∈ ℱ, F.Finite) ∧ IsHereditary ℱ ∧ IsCover ℱ :=
  ⟨fun h ↦ ⟨h.empty_mem, fun _ hF ↦ h.finite hF, h.toIsHereditary, h.toIsCover⟩,
   fun ⟨he, hf, hh, hc⟩ ↦ { toIsHereditary := hh, toIsCover := hc, empty_mem := he, finite := hf }⟩

theorem IsFHC.singleton_mem (ℱ : Set (Set Ω)) [IsFHC ℱ] (k : Ω) : {k} ∈ ℱ :=
  IsHereditary.singleton_mem ℱ k

instance instIsFHCFiniteSubsets (Ω : Type*) : IsFHC (finiteSubsets Ω) where
  subset_mem _ _ hEC hC := (mem_finiteSubsets_iff.mp hC).subset hEC
  covers k := ⟨{k}, mem_finiteSubsets_iff.mpr (finite_singleton k), mem_singleton k⟩
  empty_mem := mem_finiteSubsets_iff.mpr finite_empty
  finite _ hF := mem_finiteSubsets_iff.mp hF

instance instIsFHCAtMostSubsetsSucc (Ω : Type*) (n : ℕ) : IsFHC (atMostSubsets Ω (n + 1)) where
  subset_mem _ _ hEC hC :=
    let ⟨hfin, hle⟩ := mem_atMostSubsets_iff.mp hC
    mem_atMostSubsets_iff.mpr ⟨hfin.subset hEC, (ncard_le_ncard hEC hfin).trans hle⟩
  covers k := ⟨{k}, mem_atMostSubsets_iff.mpr ⟨finite_singleton k, by simp⟩, mem_singleton k⟩
  empty_mem := mem_atMostSubsets_iff.mpr ⟨finite_empty, by simp⟩
  finite _ hF := (mem_atMostSubsets_iff.mp hF).1

/-- The set $\mathrm{FHC}(\Omega)$ of hereditary families of finite subsets covering $\Omega$. -/
def FHC (Ω : Type*) : Set (Set (Set Ω)) :=
  {ℱ : Set (Set Ω) | IsFHC ℱ}

@[simp, grind =]
theorem mem_FHC_iff {ℱ : Set (Set Ω)} : ℱ ∈ FHC Ω ↔ IsFHC ℱ := by
  rfl

/-- A family $\mathcal{C} \subseteq \mathcal{P}(\Omega)$ is adequate
($\mathcal{C} \in \mathrm{ADQ}(\Omega)$) if it is nonempty, compact in $2^\Omega$, hereditary,
and covers $\Omega$. -/
class IsAdequate (𝒞 : Set (Set Ω)) : Prop extends IsHereditary 𝒞, IsCover 𝒞 where
  /-- Nonemptiness of $\mathcal{C}$. -/
  nonempty : 𝒞.Nonempty
  /-- Compactness of $\mathcal{C}$ in $2^\Omega$. -/
  isCantorCompact : IsCantorCompact 𝒞

theorem isAdequate_iff {𝒞 : Set (Set Ω)} :
    IsAdequate 𝒞 ↔ 𝒞.Nonempty ∧ IsCantorCompact 𝒞 ∧ IsHereditary 𝒞 ∧ IsCover 𝒞 :=
  ⟨fun h ↦ ⟨h.nonempty, h.isCantorCompact, h.toIsHereditary, h.toIsCover⟩,
   fun ⟨hn, hcp, hh, hc⟩ ↦
    { toIsHereditary := hh, toIsCover := hc, nonempty := hn, isCantorCompact := hcp }⟩

/-- The set $\mathrm{ADQ}(\Omega)$ of adequate families on $\Omega$. -/
def ADQ (Ω : Type*) : Set (Set (Set Ω)) :=
  {𝒞 : Set (Set Ω) | IsAdequate 𝒞}

@[simp, grind =]
theorem mem_ADQ_iff {𝒞 : Set (Set Ω)} : 𝒞 ∈ ADQ Ω ↔ IsAdequate 𝒞 := by
  rfl

/-- Restriction $\mathcal{C} \upharpoonright H \subseteq \mathcal{P}(H)$ of a family
$\mathcal{C} \subseteq \mathcal{P}(\Omega)$ to the subtype $H \subseteq \Omega$. -/
def restrictFamily (𝒞 : Set (Set Ω)) (H : Set Ω) : Set (Set H) :=
  {E : Set H | (Subtype.val '' E) ∈ 𝒞}

theorem restrictFamily_def (𝒞 : Set (Set Ω)) (H : Set Ω) :
    restrictFamily 𝒞 H = {E : Set H | (Subtype.val '' E) ∈ 𝒞} := by
  rfl

@[simp, grind =]
theorem mem_restrictFamily_iff {𝒞 : Set (Set Ω)} {H : Set Ω} {E : Set H} :
    E ∈ restrictFamily 𝒞 H ↔ (Subtype.val '' E) ∈ 𝒞 := by
  rfl

instance instIsHereditaryRestrictFamily (𝒞 : Set (Set Ω)) (H : Set Ω) [hher : IsHereditary 𝒞] :
    IsHereditary (restrictFamily 𝒞 H) where
  subset_mem _ _ hsub hE₂ :=
    mem_restrictFamily_iff.mpr <| hher.subset_mem (image_mono hsub) (mem_restrictFamily_iff.mp hE₂)

instance instIsCoverRestrictFamily (𝒞 : Set (Set Ω)) (H : Set Ω) [IsCover 𝒞] [IsHereditary 𝒞] :
    IsCover (restrictFamily 𝒞 H) where
  covers x := ⟨{x}, mem_restrictFamily_iff.mpr (by simpa using IsHereditary.singleton_mem 𝒞 x.1),
    mem_singleton x⟩

instance instIsFHCRestrictFamily (ℱ : Set (Set Ω)) (H : Set Ω) [h : IsFHC ℱ] :
    IsFHC (restrictFamily ℱ H) where
  empty_mem := mem_restrictFamily_iff.mpr (by simpa using h.empty_mem)
  finite _ hE := (h.finite (mem_restrictFamily_iff.mp hE)).of_finite_image
    Subtype.val_injective.injOn

/-- Ambient-subset restriction
$\{F \in \mathcal{C} : F \subseteq H\} \subseteq \mathcal{P}(\Omega)$. -/
def restrictSubsets (𝒞 : Set (Set Ω)) (H : Set Ω) : Set (Set Ω) :=
  {F ∈ 𝒞 | F ⊆ H}

@[simp, grind =]
theorem mem_restrictSubsets_iff {𝒞 : Set (Set Ω)} {H F : Set Ω} :
    F ∈ restrictSubsets 𝒞 H ↔ F ∈ 𝒞 ∧ F ⊆ H := by
  rfl

/-- The family $\max(\mathcal{H})$ of $\subseteq$-maximal elements of
$\mathcal{H} \subseteq \mathcal{P}(\Omega)$. -/
def maxSubsets (ℋ : Set (Set Ω)) : Set (Set Ω) :=
  {A ∈ ℋ | ∀ B ∈ ℋ, A ⊆ B → B = A}

theorem maxSubsets_def (ℋ : Set (Set Ω)) :
    maxSubsets ℋ = {A ∈ ℋ | ∀ B ∈ ℋ, A ⊆ B → B = A} := by
  rfl

@[simp, grind =]
theorem mem_maxSubsets_iff {ℋ : Set (Set Ω)} {A : Set Ω} :
    A ∈ maxSubsets ℋ ↔ A ∈ ℋ ∧ ∀ B ∈ ℋ, A ⊆ B → B = A := by
  rfl

theorem maxSubsets_subset (ℋ : Set (Set Ω)) : maxSubsets ℋ ⊆ ℋ := by
  intro _ h; exact h.1

end Families

/-! ### 3. Coordinate projections and extended combinatorial norms -/

section ExtendedNorm

variable {Ω : Type*}

/-- Coordinate projection $P_A(x)$ of $x \in \mathbb{R}^\Omega$ onto $A \subseteq \Omega$. -/
def coordProj (A : Set Ω) (x : Ω → ℝ) : Ω → ℝ :=
  A.indicator x

theorem coordProj_def (A : Set Ω) (x : Ω → ℝ) :
    coordProj A x = A.indicator x := by
  rfl

theorem coordProj_apply (A : Set Ω) (x : Ω → ℝ) (k : Ω) :
    coordProj A x k = (let _ := Classical.propDecidable; if k ∈ A then x k else 0) := by
  classical simp [coordProj, indicator_apply]

@[simp, grind =]
theorem coordProj_apply_of_mem {A : Set Ω} {x : Ω → ℝ} {k : Ω} (hk : k ∈ A) :
    coordProj A x k = x k := by
  exact indicator_of_mem hk x

@[simp, grind =]
theorem coordProj_apply_of_notMem {A : Set Ω} {x : Ω → ℝ} {k : Ω} (hk : k ∉ A) :
    coordProj A x k = 0 := by
  exact indicator_of_notMem hk x

@[simp]
theorem coordProj_univ (x : Ω → ℝ) : coordProj univ x = x := by
  exact indicator_univ x

@[simp]
theorem coordProj_empty (x : Ω → ℝ) : coordProj (∅ : Set Ω) x = 0 := by
  exact indicator_empty x

@[simp]
theorem coordProj_zero (A : Set Ω) : coordProj A (0 : Ω → ℝ) = 0 := by
  ext k; by_cases hk : k ∈ A <;> simp [hk]

theorem coordProj_add (A : Set Ω) (x y : Ω → ℝ) :
    coordProj A (x + y) = coordProj A x + coordProj A y := by
  exact indicator_add A x y

theorem coordProj_neg (A : Set Ω) (x : Ω → ℝ) :
    coordProj A (-x) = -coordProj A x := by
  exact indicator_neg A x

theorem coordProj_sub (A : Set Ω) (x y : Ω → ℝ) :
    coordProj A (x - y) = coordProj A x - coordProj A y := by
  exact indicator_sub A x y

theorem coordProj_smul (A : Set Ω) (c : ℝ) (x : Ω → ℝ) :
    coordProj A (c • x) = c • coordProj A x := by
  ext k; by_cases hk : k ∈ A <;> simp [hk]

@[simp]
theorem coordProj_coordProj (A B : Set Ω) (x : Ω → ℝ) :
    coordProj A (coordProj B x) = coordProj (A ∩ B) x := by
  ext k; by_cases hkA : k ∈ A <;> by_cases hkB : k ∈ B <;> simp [hkA, hkB]

theorem coordProj_union_disjoint {A B : Set Ω} (hAB : Disjoint A B) (x : Ω → ℝ) :
    coordProj (A ∪ B) x = coordProj A x + coordProj B x := by
  exact indicator_union_of_disjoint hAB x

theorem abs_coordProj_le (A : Set Ω) (x : Ω → ℝ) (k : Ω) :
    |coordProj A x k| ≤ |x k| := by
  by_cases hk : k ∈ A <;> simp [hk]

/-- The extended combinatorial norm
$\|x\|_{\mathcal{C}} = \sup\{\sum_{k \in C} |x(k)| : C \in \mathcal{C}\} \in [0, \infty]$. -/
def combENorm (𝒞 : Set (Set Ω)) (x : Ω → ℝ) : ℝ≥0∞ :=
  ⨆ C ∈ 𝒞, ∑' k : C, ENNReal.ofReal |x k.1|

theorem combENorm_def (𝒞 : Set (Set Ω)) (x : Ω → ℝ) :
    combENorm 𝒞 x = ⨆ C ∈ 𝒞, ∑' k : C, ENNReal.ofReal |x k.1| := by
  rfl

/-- Expression of `combENorm` as a supremum over finite subsets of members of $\mathcal{C}$. -/
theorem combENorm_eq_iSup_finset (𝒞 : Set (Set Ω)) (x : Ω → ℝ) :
    combENorm 𝒞 x =
      ⨆ C ∈ 𝒞, ⨆ (F : Finset Ω) (_ : (F : Set Ω) ⊆ C), ENNReal.ofReal (∑ k ∈ F, |x k|) := by
  classical
  rw [combENorm_def]
  refine iSup_congr fun C ↦ iSup_congr fun _ ↦ ?_
  rw [tsum_eq_iSup_sum]
  refine le_antisymm (iSup_le fun s ↦ ?_) (iSup₂_le fun F hFC ↦ ?_)
  · let F : Finset Ω := s.image Subtype.val
    have hFC : (F : Set Ω) ⊆ C := by
      intro k hk; rcases Finset.mem_image.mp hk with ⟨⟨y, hy⟩, -, rfl⟩; exact hy
    have hsum : ∑ k ∈ s, ENNReal.ofReal |x k.1| = ENNReal.ofReal (∑ k ∈ F, |x k|) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ abs_nonneg _), Finset.sum_image]
      intro a _ b _ hab; exact Subtype.ext hab
    exact hsum ▸ le_iSup₂ (f := fun (F : Finset Ω) (_ : (F : Set Ω) ⊆ C) ↦
      ENNReal.ofReal (∑ k ∈ F, |x k|)) F hFC
  · let s : Finset C := F.subtype (· ∈ C)
    have hsum : ENNReal.ofReal (∑ k ∈ F, |x k|) = ∑ k ∈ s, ENNReal.ofReal |x k.1| := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ abs_nonneg _)]
      refine (Finset.sum_nbij (fun k : C ↦ k.1) (fun k hk ↦ Finset.mem_subtype.mp hk)
        (fun a _ b _ h ↦ Subtype.ext h)
        (fun k hk ↦ ⟨⟨k, hFC hk⟩, Finset.mem_subtype.mpr hk, rfl⟩)
        (fun _ _ ↦ rfl)).symm
    exact hsum ▸ le_iSup (fun s : Finset C ↦ ∑ k ∈ s, ENNReal.ofReal |x k.1|) s

theorem combENorm_eq_iSup_of_forall_finite {ℱ : Set (Set Ω)} (hfin : ∀ F ∈ ℱ, F.Finite)
    (x : Ω → ℝ) :
    combENorm ℱ x = ⨆ (F : Finset Ω) (_ : (F : Set Ω) ∈ ℱ), ENNReal.ofReal (∑ k ∈ F, |x k|) := by
  rw [combENorm_eq_iSup_finset]
  refine le_antisymm (iSup₂_le fun C hC ↦ iSup₂_le fun F hFC ↦ ?_)
    (iSup₂_le fun F hF ↦ le_iSup₂_of_le (F : Set Ω) hF (le_iSup₂_of_le F Subset.rfl le_rfl))
  let F₀ : Finset Ω := (hfin C hC).toFinset
  have hF₀_mem : (F₀ : Set Ω) ∈ ℱ := by simpa [F₀] using hC
  have hsub : F ⊆ F₀ := fun k hk ↦ (hfin C hC).mem_toFinset.mpr (hFC hk)
  refine le_iSup₂_of_le F₀ hF₀_mem (ENNReal.ofReal_le_ofReal ?_)
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ abs_nonneg _

@[simp]
theorem combENorm_zero (𝒞 : Set (Set Ω)) : combENorm 𝒞 (0 : Ω → ℝ) = 0 := by
  simp [combENorm]

@[simp]
theorem combENorm_empty (x : Ω → ℝ) : combENorm (∅ : Set (Set Ω)) x = 0 := by
  simp [combENorm]

@[simp]
theorem combENorm_neg (𝒞 : Set (Set Ω)) (x : Ω → ℝ) : combENorm 𝒞 (-x) = combENorm 𝒞 x := by
  simp [combENorm]

theorem combENorm_abs (𝒞 : Set (Set Ω)) (x : Ω → ℝ) :
    combENorm 𝒞 (fun k ↦ |x k|) = combENorm 𝒞 x := by
  simp [combENorm]

theorem combENorm_smul (𝒞 : Set (Set Ω)) (c : ℝ) (x : Ω → ℝ) :
    combENorm 𝒞 (c • x) = ENNReal.ofReal |c| * combENorm 𝒞 x := by
  rw [combENorm_def, combENorm_def, ENNReal.mul_iSup]
  refine iSup_congr fun C ↦ ?_
  rw [ENNReal.mul_iSup]
  refine iSup_congr fun _ ↦ ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  simp [Pi.smul_apply, abs_mul, ENNReal.ofReal_mul (abs_nonneg c)]

theorem combENorm_add_le (𝒞 : Set (Set Ω)) (x y : Ω → ℝ) :
    combENorm 𝒞 (x + y) ≤ combENorm 𝒞 x + combENorm 𝒞 y := by
  rw [combENorm_def]
  refine iSup₂_le fun C hC ↦ ?_
  calc ∑' k : C, ENNReal.ofReal |(x + y) k.1|
      ≤ ∑' k : C, (ENNReal.ofReal |x k.1| + ENNReal.ofReal |y k.1|) :=
        tsum_le_tsum fun k ↦ by
          rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (abs_add_le _ _)
    _ = (∑' k : C, ENNReal.ofReal |x k.1|) + ∑' k : C, ENNReal.ofReal |y k.1| := tsum_add
    _ ≤ combENorm 𝒞 x + combENorm 𝒞 y :=
        add_le_add (le_iSup₂ (f := fun (C : Set Ω) _ ↦ ∑' k : C, ENNReal.ofReal |x k.1|) C hC)
          (le_iSup₂ (f := fun (C : Set Ω) _ ↦ ∑' k : C, ENNReal.ofReal |y k.1|) C hC)

theorem combENorm_mono_family {𝒞₁ 𝒞₂ : Set (Set Ω)} (h : 𝒞₁ ⊆ 𝒞₂) (x : Ω → ℝ) :
    combENorm 𝒞₁ x ≤ combENorm 𝒞₂ x := by
  exact iSup₂_le fun C hC ↦
    le_iSup₂ (f := fun (C : Set Ω) _ ↦ ∑' k : C, ENNReal.ofReal |x k.1|) C (h hC)

theorem combENorm_mono_pointwise (𝒞 : Set (Set Ω)) {x y : Ω → ℝ} (h : ∀ k, |x k| ≤ |y k|) :
    combENorm 𝒞 x ≤ combENorm 𝒞 y := by
  exact iSup₂_mono fun _ _ ↦ tsum_le_tsum fun k ↦ ENNReal.ofReal_le_ofReal (h k.1)

theorem combENorm_coordProj_le (𝒞 : Set (Set Ω)) (A : Set Ω) (x : Ω → ℝ) :
    combENorm 𝒞 (coordProj A x) ≤ combENorm 𝒞 x :=
  combENorm_mono_pointwise 𝒞 (abs_coordProj_le A x)

theorem ofReal_abs_le_combENorm (𝒞 : Set (Set Ω)) [h𝒞 : IsCover 𝒞] (x : Ω → ℝ) (k : Ω) :
    ENNReal.ofReal |x k| ≤ combENorm 𝒞 x := by
  obtain ⟨C, hC, hk⟩ := h𝒞.covers k
  refine le_trans ?_ (le_iSup₂ (f := fun (C : Set Ω) _ ↦ ∑' j : C, ENNReal.ofReal |x j.1|) C hC)
  exact le_tsum (fun j : C ↦ ENNReal.ofReal |x j.1|) ⟨k, hk⟩

theorem combENorm_eq_zero_iff (𝒞 : Set (Set Ω)) [IsCover 𝒞] {x : Ω → ℝ} :
    combENorm 𝒞 x = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ funext fun k ↦ ?_, fun h ↦ h ▸ combENorm_zero 𝒞⟩
  have hk := (ofReal_abs_le_combENorm 𝒞 x k).trans_eq h
  simpa using hk

theorem combENorm_finSupp_le (𝒞 : Set (Set Ω)) (E : Finset Ω) (x : Ω → ℝ)
    (hx : ∀ k, k ∉ E → x k = 0) :
    combENorm 𝒞 x ≤ ENNReal.ofReal (∑ k ∈ E, |x k|) := by
  classical
  rw [combENorm_eq_iSup_finset]
  refine iSup₂_le fun C _ ↦ iSup₂_le fun F _ ↦ ENNReal.ofReal_le_ofReal ?_
  calc ∑ k ∈ F, |x k|
      = ∑ k ∈ F.filter (· ∈ E), |x k| := by
        refine (Finset.sum_filter_of_ne fun k _ hne ↦ ?_).symm
        by_contra hkE; exact hne (by simp [hx k hkE])
    _ ≤ ∑ k ∈ E, |x k| :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ (Finset.mem_filter.mp hk).2)
          fun _ _ _ ↦ abs_nonneg _

theorem combENorm_single_eq (𝒞 : Set (Set Ω)) [IsCover 𝒞] [DecidableEq Ω] (k : Ω) (c : ℝ) :
    combENorm 𝒞 (Pi.single (M := fun _ : Ω ↦ ℝ) k c) = ENNReal.ofReal |c| := by
  refine le_antisymm ?_ ?_
  · simpa [Pi.single_eq_same] using
      combENorm_finSupp_le 𝒞 {k} (Pi.single (M := fun _ : Ω ↦ ℝ) k c) fun j hj ↦ by
        rw [Finset.mem_singleton] at hj
        exact Pi.single_eq_of_ne (M := fun _ : Ω ↦ ℝ) hj c
  · simpa [Pi.single_eq_same] using
      ofReal_abs_le_combENorm 𝒞 (Pi.single (M := fun _ : Ω ↦ ℝ) k c) k

/-- Membership predicate for
$\mathrm{FIN}(\mathcal{C}) = \{x \in \mathbb{R}^\Omega : \|x\|_{\mathcal{C}} < \infty\}$. -/
def IsFinMem (𝒞 : Set (Set Ω)) (x : Ω → ℝ) : Prop :=
  combENorm 𝒞 x < ⊤

theorem isFinMem_def (𝒞 : Set (Set Ω)) (x : Ω → ℝ) :
    IsFinMem 𝒞 x = (combENorm 𝒞 x < ⊤) := by
  rfl

@[simp, grind =]
theorem isFinMem_iff {𝒞 : Set (Set Ω)} {x : Ω → ℝ} :
    IsFinMem 𝒞 x ↔ combENorm 𝒞 x < ⊤ := by
  rfl

/-- Membership predicate for $X_{\mathcal{C}} = \mathrm{EXH}(\mathcal{C}) =
\{x \in \mathbb{R}^\Omega :
\inf_{E \in [\Omega]^{<\infty}} \|P_{\Omega \setminus E}(x)\|_{\mathcal{C}} = 0\}$. -/
def IsExhMem (𝒞 : Set (Set Ω)) (x : Ω → ℝ) : Prop :=
  ⨅ E : Finset Ω, combENorm 𝒞 (coordProj (E : Set Ω)ᶜ x) = 0

theorem isExhMem_def (𝒞 : Set (Set Ω)) (x : Ω → ℝ) :
    IsExhMem 𝒞 x = (⨅ E : Finset Ω, combENorm 𝒞 (coordProj (E : Set Ω)ᶜ x) = 0) := by
  rfl

@[simp, grind =]
theorem isExhMem_iff {𝒞 : Set (Set Ω)} {x : Ω → ℝ} :
    IsExhMem 𝒞 x ↔ ⨅ E : Finset Ω, combENorm 𝒞 (coordProj (E : Set Ω)ᶜ x) = 0 := by
  rfl

theorem isExhMem_iff_forall_pos {𝒞 : Set (Set Ω)} {x : Ω → ℝ} :
    IsExhMem 𝒞 x ↔ ∀ ε : ℝ, 0 < ε →
      ∃ E : Finset Ω, combENorm 𝒞 (coordProj (E : Set Ω)ᶜ x) < ENNReal.ofReal ε := by
  rw [isExhMem_iff, ← bot_eq_zero, iInf_eq_bot]
  simp only [bot_eq_zero]
  refine ⟨fun h ε hε ↦ h (ENNReal.ofReal ε) (ENNReal.ofReal_pos.mpr hε), fun h r hr ↦ ?_⟩
  rcases eq_or_ne r ⊤ with rfl | hr_top
  · obtain ⟨E, hE⟩ := h 1 zero_lt_one
    exact ⟨E, hE.trans_le le_top⟩
  · obtain ⟨E, hE⟩ := h r.toReal (ENNReal.toReal_pos hr.ne' hr_top)
    rw [ENNReal.ofReal_toReal hr_top] at hE
    exact ⟨E, hE⟩

/-- Every element of $\mathrm{EXH}(\mathcal{C})$ automatically belongs to
$\mathrm{FIN}(\mathcal{C})$. -/
theorem IsExhMem.isFinMem {𝒞 : Set (Set Ω)} {x : Ω → ℝ} (hx : IsExhMem 𝒞 x) :
    IsFinMem 𝒞 x := by
  obtain ⟨E, hE⟩ := (isExhMem_iff_forall_pos.mp hx) 1 zero_lt_one
  have hsplit : x = coordProj (E : Set Ω) x + coordProj (E : Set Ω)ᶜ x := by
    ext k; by_cases hk : k ∈ (E : Set Ω) <;> simp [hk]
  rw [isFinMem_iff, hsplit]
  refine (combENorm_add_le 𝒞 _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨?_, hE.trans_le le_top⟩)
  exact (combENorm_finSupp_le 𝒞 E (coordProj (E : Set Ω) x) fun k hk ↦ by simp [hk]).trans_lt
    ENNReal.ofReal_lt_top

theorem isExhMem_of_finSupp (𝒞 : Set (Set Ω)) (E : Finset Ω) (x : Ω → ℝ)
    (hx : ∀ k, k ∉ E → x k = 0) : IsExhMem 𝒞 x := by
  rw [isExhMem_iff]
  refine le_antisymm (iInf_le_of_le E ?_) bot_le
  have h0 : coordProj (E : Set Ω)ᶜ x = 0 := by
    ext k
    by_cases hk : k ∈ E
    · simp [hk]
    · simp [hk, hx k hk]
  simp [h0]

end ExtendedNorm

end Papers.arxiv_2404_01733
