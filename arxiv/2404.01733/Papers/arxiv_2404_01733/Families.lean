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

public import PaperLib.Topology.Instances.BrouwerCantor
public import Mathlib.Topology.Sets.VietorisTopology
public import Papers.arxiv_2404_01733.Basic
import Mathlib.Topology.Sequences

/-!
# Relevant Generating Families, Vietoris Homeomorphism, and Compactness Characterizations

This module formalizes Section 2.A (*Relevant generating families*) of *The zoo of combinatorial
Banach spaces* (`arXiv:2404.01733`) under standard Lean axioms:

1. **Commutation of hereditary and topological closures**:
   $\mathrm{hc}(\overline{\mathcal{C}}) = \overline{\mathrm{hc}(\mathcal{C})}$, preservation of
   closedness under $\mathrm{hc}$ and of hereditariness under topological closure, and adequacy of
   $\overline{\mathcal{F}}$ for $\mathcal{F} \in \mathrm{FHC}(\Omega)$.
2. **Norm invariance across canonical generating families**: equality of extended combinatorial
   norms across $\mathcal{C}$, $\mathrm{hc}(\mathcal{C})$, $\overline{\mathcal{C}}$,
   $\mathrm{hc}(\overline{\mathcal{C}})$, and
   $\mathrm{hc}(\mathcal{C}) \cap [\Omega]^{<\infty} =
   \mathrm{hc}(\overline{\mathcal{C}}) \cap [\Omega]^{<\infty}$, together with the resulting
   identity-underlying linear isometric equivalences on $\mathrm{FIN}$ and $X_{\mathcal{C}}$.
3. **Vietoris and Cantor homeomorphisms**: explicit homeomorphism
   $\mathrm{FHC}(\Omega) \simeq_{\mathrm{top}} \mathrm{ADQ}(\Omega)$ via
   $\mathcal{F} \mapsto \overline{\mathcal{F}}$ and $\mathcal{C} \mapsto \mathcal{C} \cap
   [\Omega]^{<\infty}$, and homeomorphism of both spaces with $2^{\mathbb{N}}$ for countably
   infinite $\Omega$.
4. **Compactness characterizations and $\Delta$-systems**: equivalence of compactness of
   $\mathcal{F} \in \mathrm{FHC}(\Omega)$ with $\overline{\mathcal{F}} = \mathcal{F}$,
   $\overline{\mathcal{F}} \subseteq [\Omega]^{<\infty}$, absence of infinite $\subseteq$-chains,
   and (for countable $\Omega$) existence of $\Delta$-system subsequences.
5. **Scatteredness characterization**: equivalence of compactness of $\mathcal{F} \in
   \mathrm{FHC}(\Omega)$ with scatteredness of $\mathcal{F}$ and of $\overline{\mathcal{F}}$ in
   $2^\Omega$.

## Main declarations

- `Papers.arxiv_2404_01733.hereditaryClosure_cantorClosure_eq`
- `Papers.arxiv_2404_01733.combENorm_hereditaryClosure`,
  `Papers.arxiv_2404_01733.combENorm_cantorClosure`,
  `Papers.arxiv_2404_01733.combENorm_hereditaryClosure_cantorClosure`,
  `Papers.arxiv_2404_01733.combENorm_hereditaryClosure_inter_finiteSubsets`
- `Papers.arxiv_2404_01733.fhcHomeomorphAdq`,
  `Papers.arxiv_2404_01733.nonempty_homeomorph_fhc_nat_bool`,
  `Papers.arxiv_2404_01733.nonempty_homeomorph_adq_nat_bool`
- `Papers.arxiv_2404_01733.IsDeltaSystem`,
  `Papers.arxiv_2404_01733.isCantorCompact_iff_not_exists_strictMono`,
  `Papers.arxiv_2404_01733.isCantorCompact_iff_forall_exists_deltaSystem`
- `Papers.arxiv_2404_01733.IsCantorScattered`,
  `Papers.arxiv_2404_01733.isCantorCompact_iff_isCantorScattered`,
  `Papers.arxiv_2404_01733.scattered_fact`

## Source correspondence

- `ZOO-fin.tex`, lines 248–274 (`arXiv:2404.01733`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2404_01733

open Filter Function Set TopologicalSpace Topology
open scoped BigOperators ENNReal NNReal

/-! ### 1. Commutation of hereditary closure and topological closure -/

section ClosureCommutation

variable {Ω : Type*}

private def cantorAnd (p : (Ω → Bool) × (Ω → Bool)) : Ω → Bool :=
  fun k ↦ p.1 k && p.2 k

@[simp]
private theorem cantorAnd_apply (x y : Ω → Bool) :
    cantorAnd (x, y) = fun k ↦ x k && y k := by
  rfl

private theorem continuous_cantorAnd : Continuous (cantorAnd (Ω := Ω)) := by
  refine continuous_pi fun k ↦ ?_
  have hfst : Continuous fun p : (Ω → Bool) × (Ω → Bool) ↦ p.1 k :=
    (continuous_apply k).comp continuous_fst
  have hsnd : Continuous fun p : (Ω → Bool) × (Ω → Bool) ↦ p.2 k :=
    (continuous_apply k).comp continuous_snd
  exact (continuous_of_discreteTopology (f := fun q : Bool × Bool ↦ q.1 && q.2)).comp
    (hfst.prodMk hsnd)

private theorem image_setToCantor_hereditaryClosure (𝒞 : Set (Set Ω)) :
    setToCantor '' hereditaryClosure 𝒞 =
      cantorAnd '' ((setToCantor '' 𝒞) ×ˢ (univ : Set (Ω → Bool))) := by
  ext x
  refine ⟨?_, ?_⟩
  · rintro ⟨E, hE, rfl⟩
    obtain ⟨C, hC, hEC⟩ := mem_hereditaryClosure_iff.mp hE
    refine ⟨(setToCantor C, setToCantor E), ⟨mem_image_of_mem _ hC, mem_univ _⟩, ?_⟩
    have hinter : C ∩ E = E := inter_eq_right.mpr hEC
    simpa [hinter] using (setToCantor_inter C E).symm
  · rintro ⟨⟨y, z⟩, ⟨⟨C, hC, rfl⟩, -⟩, rfl⟩
    let B : Set Ω := setToCantor.symm z
    have hz : setToCantor B = z := setToCantor.apply_symm_apply z
    refine ⟨C ∩ B, mem_hereditaryClosure_iff.mpr ⟨C, hC, inter_subset_left⟩, ?_⟩
    simpa [hz] using setToCantor_inter C B

/-- If $\mathcal{C} \subseteq \mathcal{P}(\Omega)$ is closed in $2^\Omega$, then its hereditary
closure $\mathrm{hc}(\mathcal{C})$ is also closed in $2^\Omega$. -/
theorem IsCantorClosed.hereditaryClosure {𝒞 : Set (Set Ω)} (h : IsCantorClosed 𝒞) :
    IsCantorClosed (hereditaryClosure 𝒞) := by
  rw [isCantorClosed_iff, image_setToCantor_hereditaryClosure]
  have hcomp : IsCompact ((setToCantor '' 𝒞) ×ˢ (univ : Set (Ω → Bool))) :=
    (isCantorClosed_iff.mp h).isCompact.prod isCompact_univ
  exact (hcomp.image continuous_cantorAnd).isClosed

/-- If $\mathcal{C} \subseteq \mathcal{P}(\Omega)$ is compact in $2^\Omega$, then its hereditary
closure $\mathrm{hc}(\mathcal{C})$ is also compact in $2^\Omega$. -/
theorem IsCantorCompact.hereditaryClosure {𝒞 : Set (Set Ω)} (h : IsCantorCompact 𝒞) :
    IsCantorCompact (hereditaryClosure 𝒞) :=
  isCantorCompact_iff_isCantorClosed.mpr
    (IsCantorClosed.hereditaryClosure (isCantorCompact_iff_isCantorClosed.mp h))

/-- Monotonicity of hereditary closure with respect to family inclusion. -/
theorem hereditaryClosure_mono {𝒞₁ 𝒞₂ : Set (Set Ω)} (h : 𝒞₁ ⊆ 𝒞₂) :
    hereditaryClosure 𝒞₁ ⊆ hereditaryClosure 𝒞₂ := fun _ hE ↦
  let ⟨C, hC, hEC⟩ := mem_hereditaryClosure_iff.mp hE
  mem_hereditaryClosure_iff.mpr ⟨C, h hC, hEC⟩

/-- Hereditary closure and Cantor-space closure commute:
$\mathrm{hc}(\overline{\mathcal{C}}) = \overline{\mathrm{hc}(\mathcal{C})}$. -/
theorem hereditaryClosure_cantorClosure_eq (𝒞 : Set (Set Ω)) :
    hereditaryClosure (cantorClosure 𝒞) = cantorClosure (hereditaryClosure 𝒞) := by
  refine Subset.antisymm (fun E hE ↦ ?_) ?_
  · obtain ⟨A, hA, hEA⟩ := mem_hereditaryClosure_iff.mp hE
    refine mem_cantorClosure_iff_finset.mpr fun I ↦ ?_
    obtain ⟨C, hC, hCA⟩ := mem_cantorClosure_iff_finset.mp hA I
    refine ⟨C ∩ E, mem_hereditaryClosure_iff.mpr ⟨C, hC, inter_subset_left⟩, fun k hkI ↦ ?_⟩
    exact ⟨fun hk ↦ hk.2, fun hkE ↦ ⟨(hCA k hkI).mpr (hEA hkE), hkE⟩⟩
  · have hclosed : IsCantorClosed (hereditaryClosure (cantorClosure 𝒞)) :=
      IsCantorClosed.hereditaryClosure
        (isCantorCompact_iff_isCantorClosed.mp (isCantorCompact_cantorClosure 𝒞))
    calc cantorClosure (hereditaryClosure 𝒞)
        ⊆ cantorClosure (hereditaryClosure (cantorClosure 𝒞)) :=
          cantorClosure_mono (hereditaryClosure_mono (subset_cantorClosure 𝒞))
      _ = hereditaryClosure (cantorClosure 𝒞) :=
          isCantorClosed_iff_cantorClosure_eq.mp hclosed

/-- The topological closure $\overline{\mathcal{C}}$ of a hereditary family $\mathcal{C}$ is
hereditary. -/
instance instIsHereditaryCantorClosure (𝒞 : Set (Set Ω)) [IsHereditary 𝒞] :
    IsHereditary (cantorClosure 𝒞) := by
  have heq : hereditaryClosure (cantorClosure 𝒞) = cantorClosure 𝒞 := by
    rw [hereditaryClosure_cantorClosure_eq, hereditaryClosure_eq_self]
  refine isHereditary_iff.mpr fun E C hEC hC ↦ ?_
  rw [← heq]
  exact mem_hereditaryClosure_iff.mpr ⟨C, hC, hEC⟩

/-- For any nonempty hereditary cover $\mathcal{C}$, its closure $\overline{\mathcal{C}}$ is an
adequate family. -/
theorem isAdequate_cantorClosure {𝒞 : Set (Set Ω)} [IsHereditary 𝒞] [IsCover 𝒞]
    (hne : 𝒞.Nonempty) : IsAdequate (cantorClosure 𝒞) :=
  isAdequate_iff.mpr
    ⟨hne.mono (subset_cantorClosure 𝒞), isCantorCompact_cantorClosure 𝒞,
      inferInstance, inferInstance⟩

/-- For any $\mathcal{F} \in \mathrm{FHC}(\Omega)$, its topological closure $\overline{\mathcal{F}}$
is adequate. -/
instance instIsAdequateCantorClosure (ℱ : Set (Set Ω)) [hℱ : IsFHC ℱ] :
    IsAdequate (cantorClosure ℱ) :=
  isAdequate_cantorClosure ⟨∅, hℱ.empty_mem⟩

end ClosureCommutation

/-! ### 2. Norm invariance across the five canonical generating families -/

section NormInvariance

variable {Ω : Type*}

/-- Finite members of $\mathrm{hc}(\mathcal{C})$ and $\mathrm{hc}(\overline{\mathcal{C}})$
coincide:
$\mathrm{hc}(\mathcal{C}) \cap [\Omega]^{<\infty} =
\mathrm{hc}(\overline{\mathcal{C}}) \cap [\Omega]^{<\infty}$. -/
theorem hereditaryClosure_inter_finiteSubsets_cantorClosure (𝒞 : Set (Set Ω)) :
    hereditaryClosure 𝒞 ∩ finiteSubsets Ω =
      hereditaryClosure (cantorClosure 𝒞) ∩ finiteSubsets Ω := by
  refine Subset.antisymm
    (inter_subset_inter_left _ (hereditaryClosure_mono (subset_cantorClosure 𝒞))) ?_
  rintro E ⟨hE_hc, hE_fin⟩
  obtain ⟨A, hA, hEA⟩ := mem_hereditaryClosure_iff.mp hE_hc
  have hfin : E.Finite := mem_finiteSubsets_iff.mp hE_fin
  obtain ⟨C, hC, hCA⟩ := mem_cantorClosure_iff_finset.mp hA hfin.toFinset
  refine ⟨mem_hereditaryClosure_iff.mpr ⟨C, hC, fun k hkE ↦ ?_⟩, hE_fin⟩
  exact (hCA k (hfin.mem_toFinset.mpr hkE)).mpr (hEA hkE)

/-- Hereditariness of $\mathrm{hc}(\mathcal{C}) \cap [\Omega]^{<\infty}$. -/
instance instIsHereditaryHereditaryClosureInterFiniteSubsets (𝒞 : Set (Set Ω)) :
    IsHereditary (hereditaryClosure 𝒞 ∩ finiteSubsets Ω) :=
  isHereditary_iff.mpr fun _ _ hEC ⟨hC_hc, hC_fin⟩ ↦
    ⟨IsHereditary.subset_mem hEC hC_hc,
      mem_finiteSubsets_iff.mpr ((mem_finiteSubsets_iff.mp hC_fin).subset hEC)⟩

/-- If $\mathcal{C}$ covers $\Omega$, then $\mathrm{hc}(\mathcal{C}) \cap [\Omega]^{<\infty}$ also
covers $\Omega$. -/
instance instIsCoverHereditaryClosureInterFiniteSubsets (𝒞 : Set (Set Ω)) [IsCover 𝒞] :
    IsCover (hereditaryClosure 𝒞 ∩ finiteSubsets Ω) :=
  isCover_iff.mpr fun k ↦
    let ⟨C, hC, hk⟩ := (isCover_iff.mp ‹IsCover 𝒞›) k
    ⟨{k}, ⟨mem_hereditaryClosure_iff.mpr ⟨C, hC, singleton_subset_iff.mpr hk⟩,
      mem_finiteSubsets_iff.mpr (finite_singleton k)⟩, mem_singleton k⟩

/-- If $\mathcal{C}$ is a nonempty cover of $\Omega$, then
$\mathrm{hc}(\mathcal{C}) \cap [\Omega]^{<\infty}$ belongs to $\mathrm{FHC}(\Omega)$. -/
theorem isFHC_hereditaryClosure_inter_finiteSubsets {𝒞 : Set (Set Ω)} [IsCover 𝒞]
    (hne : 𝒞.Nonempty) : IsFHC (hereditaryClosure 𝒞 ∩ finiteSubsets Ω) := by
  obtain ⟨C, hC⟩ := hne
  exact isFHC_iff.mpr
    ⟨⟨mem_hereditaryClosure_iff.mpr ⟨C, hC, empty_subset C⟩,
        mem_finiteSubsets_iff.mpr finite_empty⟩,
      fun _ hF ↦ mem_finiteSubsets_iff.mp hF.2, inferInstance, inferInstance⟩

/-- Extended combinatorial norm invariance under hereditary closure:
$\|x\|_{\mathrm{hc}(\mathcal{C})} = \|x\|_{\mathcal{C}}$. -/
@[simp]
theorem combENorm_hereditaryClosure (𝒞 : Set (Set Ω)) (x : Ω → ℝ) :
    combENorm (hereditaryClosure 𝒞) x = combENorm 𝒞 x := by
  refine le_antisymm ?_ (combENorm_mono_family (subset_hereditaryClosure 𝒞) x)
  rw [combENorm_eq_iSup_finset, combENorm_eq_iSup_finset]
  refine iSup₂_le fun E hE ↦ iSup₂_le fun F hFE ↦ ?_
  obtain ⟨C, hC, hEC⟩ := mem_hereditaryClosure_iff.mp hE
  exact le_iSup₂_of_le C hC (le_iSup₂_of_le F (hFE.trans hEC) le_rfl)

/-- Extended combinatorial norm invariance when restricting $\mathrm{hc}(\mathcal{C})$ to finite
subsets: $\|x\|_{\mathrm{hc}(\mathcal{C}) \cap [\Omega]^{<\infty}} = \|x\|_{\mathcal{C}}$. -/
@[simp]
theorem combENorm_hereditaryClosure_inter_finiteSubsets (𝒞 : Set (Set Ω)) (x : Ω → ℝ) :
    combENorm (hereditaryClosure 𝒞 ∩ finiteSubsets Ω) x = combENorm 𝒞 x := by
  refine le_antisymm ?_ ?_
  · calc combENorm (hereditaryClosure 𝒞 ∩ finiteSubsets Ω) x
        ≤ combENorm (hereditaryClosure 𝒞) x := combENorm_mono_family inter_subset_left x
      _ = combENorm 𝒞 x := combENorm_hereditaryClosure 𝒞 x
  · rw [combENorm_eq_iSup_finset, combENorm_eq_iSup_finset]
    refine iSup₂_le fun C hC ↦ iSup₂_le fun F hFC ↦ ?_
    have hF_mem : (F : Set Ω) ∈ hereditaryClosure 𝒞 ∩ finiteSubsets Ω :=
      ⟨mem_hereditaryClosure_iff.mpr ⟨C, hC, hFC⟩, mem_finiteSubsets_iff.mpr F.finite_toSet⟩
    exact le_iSup₂_of_le (F : Set Ω) hF_mem (le_iSup₂_of_le F Subset.rfl le_rfl)

/-- Extended combinatorial norm invariance under combined topological and hereditary closures:
$\|x\|_{\mathrm{hc}(\overline{\mathcal{C}})} = \|x\|_{\mathcal{C}}$. -/
theorem combENorm_hereditaryClosure_cantorClosure (𝒞 : Set (Set Ω)) (x : Ω → ℝ) :
    combENorm (hereditaryClosure (cantorClosure 𝒞)) x = combENorm 𝒞 x := by
  calc combENorm (hereditaryClosure (cantorClosure 𝒞)) x
      = combENorm (cantorClosure 𝒞) x := combENorm_hereditaryClosure (cantorClosure 𝒞) x
    _ = combENorm (hereditaryClosure (cantorClosure 𝒞) ∩ finiteSubsets Ω) x :=
        (combENorm_hereditaryClosure_inter_finiteSubsets (cantorClosure 𝒞) x).symm
    _ = combENorm (hereditaryClosure 𝒞 ∩ finiteSubsets Ω) x := by
        rw [← hereditaryClosure_inter_finiteSubsets_cantorClosure 𝒞]
    _ = combENorm 𝒞 x := combENorm_hereditaryClosure_inter_finiteSubsets 𝒞 x

/-- Extended combinatorial norm invariance under Cantor-space closure:
$\|x\|_{\overline{\mathcal{C}}} = \|x\|_{\mathcal{C}}$. -/
@[simp]
theorem combENorm_cantorClosure (𝒞 : Set (Set Ω)) (x : Ω → ℝ) :
    combENorm (cantorClosure 𝒞) x = combENorm 𝒞 x := by
  refine le_antisymm ?_ (combENorm_mono_family (subset_cantorClosure 𝒞) x)
  calc combENorm (cantorClosure 𝒞) x
      ≤ combENorm (hereditaryClosure (cantorClosure 𝒞)) x :=
        combENorm_mono_family (subset_hereditaryClosure _) x
    _ = combENorm 𝒞 x := combENorm_hereditaryClosure_cantorClosure 𝒞 x

/-- Identity-underlying linear isometric equivalence $\mathrm{FIN}(\mathcal{C}_1) \simeq
\mathrm{FIN}(\mathcal{C}_2)$ induced by pointwise equality of extended combinatorial norms. -/
def FinSpace.congrOfCombENormEq {𝒞₁ 𝒞₂ : Set (Set Ω)} [IsCover 𝒞₁] [IsCover 𝒞₂]
    (h : ∀ x : Ω → ℝ, combENorm 𝒞₁ x = combENorm 𝒞₂ x) :
    FinSpace 𝒞₁ ≃ₗᵢ[ℝ] FinSpace 𝒞₂ where
  toFun x := ⟨x, isFinMem_iff.mpr (h x ▸ x.combENorm_lt_top)⟩
  invFun y := ⟨y, isFinMem_iff.mpr (h y ▸ y.combENorm_lt_top)⟩
  left_inv x := by ext k; rfl
  right_inv y := by ext k; rfl
  map_add' _ _ := by ext k; rfl
  map_smul' _ _ := by ext k; rfl
  norm_map' x := by simp [FinSpace.norm_def, h x]

@[simp]
theorem FinSpace.coe_congrOfCombENormEq {𝒞₁ 𝒞₂ : Set (Set Ω)} [IsCover 𝒞₁] [IsCover 𝒞₂]
    (h : ∀ x : Ω → ℝ, combENorm 𝒞₁ x = combENorm 𝒞₂ x) (x : FinSpace 𝒞₁) :
    (FinSpace.congrOfCombENormEq h x : Ω → ℝ) = x := by
  rfl

/-- Identity-underlying linear isometric equivalence $X_{\mathcal{C}_1} \simeq X_{\mathcal{C}_2}$
induced by pointwise equality of extended combinatorial norms. -/
def CombSpace.congrOfCombENormEq {𝒞₁ 𝒞₂ : Set (Set Ω)} [IsCover 𝒞₁] [IsCover 𝒞₂]
    (h : ∀ x : Ω → ℝ, combENorm 𝒞₁ x = combENorm 𝒞₂ x) :
    CombSpace 𝒞₁ ≃ₗᵢ[ℝ] CombSpace 𝒞₂ where
  toFun x := ⟨x, by
    rw [isExhMem_iff]
    simpa only [← h] using isExhMem_iff.mp x.isExhMem⟩
  invFun y := ⟨y, by
    rw [isExhMem_iff]
    simpa only [h] using isExhMem_iff.mp y.isExhMem⟩
  left_inv x := by ext k; rfl
  right_inv y := by ext k; rfl
  map_add' _ _ := by ext k; rfl
  map_smul' _ _ := by ext k; rfl
  norm_map' x := by simp [CombSpace.norm_def, h x]

@[simp]
theorem CombSpace.coe_congrOfCombENormEq {𝒞₁ 𝒞₂ : Set (Set Ω)} [IsCover 𝒞₁] [IsCover 𝒞₂]
    (h : ∀ x : Ω → ℝ, combENorm 𝒞₁ x = combENorm 𝒞₂ x) (x : CombSpace 𝒞₁) :
    (CombSpace.congrOfCombENormEq h x : Ω → ℝ) = x := by
  rfl

/-- Canonical identity linear isometry $\mathrm{FIN}(\mathcal{C}) \simeq
\mathrm{FIN}(\mathrm{hc}(\mathcal{C}))$. -/
def FinSpace.hereditaryClosureEquiv (𝒞 : Set (Set Ω)) [IsCover 𝒞] :
    FinSpace 𝒞 ≃ₗᵢ[ℝ] FinSpace (hereditaryClosure 𝒞) :=
  FinSpace.congrOfCombENormEq fun x ↦ (combENorm_hereditaryClosure 𝒞 x).symm

/-- Canonical identity linear isometry $\mathrm{FIN}(\mathcal{C}) \simeq
\mathrm{FIN}(\overline{\mathcal{C}})$. -/
def FinSpace.cantorClosureEquiv (𝒞 : Set (Set Ω)) [IsCover 𝒞] :
    FinSpace 𝒞 ≃ₗᵢ[ℝ] FinSpace (cantorClosure 𝒞) :=
  FinSpace.congrOfCombENormEq fun x ↦ (combENorm_cantorClosure 𝒞 x).symm

/-- Canonical identity linear isometry $\mathrm{FIN}(\mathcal{C}) \simeq
\mathrm{FIN}(\mathrm{hc}(\overline{\mathcal{C}}))$. -/
def FinSpace.hereditaryClosureCantorClosureEquiv (𝒞 : Set (Set Ω)) [IsCover 𝒞] :
    FinSpace 𝒞 ≃ₗᵢ[ℝ] FinSpace (hereditaryClosure (cantorClosure 𝒞)) :=
  FinSpace.congrOfCombENormEq fun x ↦ (combENorm_hereditaryClosure_cantorClosure 𝒞 x).symm

/-- Canonical identity linear isometry $\mathrm{FIN}(\mathcal{C}) \simeq
\mathrm{FIN}(\mathrm{hc}(\mathcal{C}) \cap [\Omega]^{<\infty})$. -/
def FinSpace.hereditaryClosureInterFiniteSubsetsEquiv (𝒞 : Set (Set Ω)) [IsCover 𝒞] :
    FinSpace 𝒞 ≃ₗᵢ[ℝ] FinSpace (hereditaryClosure 𝒞 ∩ finiteSubsets Ω) :=
  FinSpace.congrOfCombENormEq fun x ↦ (combENorm_hereditaryClosure_inter_finiteSubsets 𝒞 x).symm

/-- Canonical identity linear isometry $X_{\mathcal{C}} \simeq X_{\mathrm{hc}(\mathcal{C})}$. -/
def CombSpace.hereditaryClosureEquiv (𝒞 : Set (Set Ω)) [IsCover 𝒞] :
    CombSpace 𝒞 ≃ₗᵢ[ℝ] CombSpace (hereditaryClosure 𝒞) :=
  CombSpace.congrOfCombENormEq fun x ↦ (combENorm_hereditaryClosure 𝒞 x).symm

/-- Canonical identity linear isometry $X_{\mathcal{C}} \simeq X_{\overline{\mathcal{C}}}$. -/
def CombSpace.cantorClosureEquiv (𝒞 : Set (Set Ω)) [IsCover 𝒞] :
    CombSpace 𝒞 ≃ₗᵢ[ℝ] CombSpace (cantorClosure 𝒞) :=
  CombSpace.congrOfCombENormEq fun x ↦ (combENorm_cantorClosure 𝒞 x).symm

/-- Canonical identity linear isometry $X_{\mathcal{C}} \simeq
X_{\mathrm{hc}(\overline{\mathcal{C}})}$. -/
def CombSpace.hereditaryClosureCantorClosureEquiv (𝒞 : Set (Set Ω)) [IsCover 𝒞] :
    CombSpace 𝒞 ≃ₗᵢ[ℝ] CombSpace (hereditaryClosure (cantorClosure 𝒞)) :=
  CombSpace.congrOfCombENormEq fun x ↦ (combENorm_hereditaryClosure_cantorClosure 𝒞 x).symm

/-- Canonical identity linear isometry $X_{\mathcal{C}} \simeq
X_{\mathrm{hc}(\mathcal{C}) \cap [\Omega]^{<\infty}}$. -/
def CombSpace.hereditaryClosureInterFiniteSubsetsEquiv (𝒞 : Set (Set Ω)) [IsCover 𝒞] :
    CombSpace 𝒞 ≃ₗᵢ[ℝ] CombSpace (hereditaryClosure 𝒞 ∩ finiteSubsets Ω) :=
  CombSpace.congrOfCombENormEq fun x ↦ (combENorm_hereditaryClosure_inter_finiteSubsets 𝒞 x).symm

end NormInvariance

/-! ### 3. Vietoris homeomorphism $\mathrm{FHC}(\Omega) \simeq_{\mathrm{top}} \mathrm{ADQ}(\Omega)$
and Cantor-space identification -/

section VietorisAndCantor

variable {Ω : Type*}

/-- For a hereditary family $\mathcal{F} \subseteq \mathcal{P}(\Omega)$, a set $A \subseteq \Omega$
belongs to $\overline{\mathcal{F}}$ iff every finite subset of $A$ belongs to $\mathcal{F}$. -/
theorem mem_cantorClosure_iff_forall_finite_subset {ℱ : Set (Set Ω)} [IsHereditary ℱ]
    {A : Set Ω} :
    A ∈ cantorClosure ℱ ↔ ∀ E : Set Ω, E ⊆ A → E.Finite → E ∈ ℱ := by
  rw [mem_cantorClosure_iff_finset]
  refine ⟨fun h E hEA hEfin ↦ ?_, fun h I ↦ ?_⟩
  · obtain ⟨C, hC, hCA⟩ := h hEfin.toFinset
    refine IsHereditary.subset_mem (fun k hkE ↦ ?_) hC
    exact (hCA k (hEfin.mem_toFinset.mpr hkE)).mpr (hEA hkE)
  · refine ⟨A ∩ (I : Set Ω), h _ inter_subset_left (I.finite_toSet.subset inter_subset_right), ?_⟩
    intro k hkI
    simp [hkI]

/-- Explicit decomposition of the closure of $\mathcal{F} \in \mathrm{FHC}(\Omega)$ into finite and
infinite members:
$\overline{\mathcal{F}} = \mathcal{F} \cup \{A \in [\Omega]^\infty : [A]^{<\infty} \subseteq
\mathcal{F}\}$. -/
theorem cantorClosure_eq_union_infinite {ℱ : Set (Set Ω)} [hℱ : IsFHC ℱ] :
    cantorClosure ℱ = ℱ ∪ {A ∈ infiniteSubsets Ω | ∀ E, E ⊆ A → E.Finite → E ∈ ℱ} := by
  ext A
  rw [mem_cantorClosure_iff_forall_finite_subset, mem_union]
  rcases A.finite_or_infinite with hfin | hinf
  · have hni : A ∉ infiniteSubsets Ω := fun h ↦ (mem_infiniteSubsets_iff.mp h) hfin
    refine ⟨fun h ↦ Or.inl (h A Subset.rfl hfin), ?_⟩
    rintro (hA | ⟨hAinf, -⟩)
    · exact fun E hEA _ ↦ IsHereditary.subset_mem hEA hA
    · exact absurd hAinf hni
  · have hnf : A ∉ ℱ := fun hA ↦ hinf (hℱ.finite hA)
    refine ⟨fun h ↦ Or.inr ⟨mem_infiniteSubsets_iff.mpr hinf, h⟩, ?_⟩
    rintro (hA | ⟨-, h⟩)
    · exact absurd hA hnf
    · exact h

/-- Recovering $\mathcal{F} \in \mathrm{FHC}(\Omega)$ from its closure:
$\overline{\mathcal{F}} \cap [\Omega]^{<\infty} = \mathcal{F}$. -/
@[simp]
theorem cantorClosure_inter_finiteSubsets {ℱ : Set (Set Ω)} [hℱ : IsFHC ℱ] :
    cantorClosure ℱ ∩ finiteSubsets Ω = ℱ := by
  ext A
  rw [mem_inter_iff, mem_cantorClosure_iff_forall_finite_subset, mem_finiteSubsets_iff]
  exact ⟨fun ⟨h, hfin⟩ ↦ h A Subset.rfl hfin,
    fun hA ↦ ⟨fun E hEA _ ↦ IsHereditary.subset_mem hEA hA, hℱ.finite hA⟩⟩

/-- For any adequate family $\mathcal{C} \in \mathrm{ADQ}(\Omega)$, its finite-set trace
$\mathcal{C} \cap [\Omega]^{<\infty}$ belongs to $\mathrm{FHC}(\Omega)$. -/
instance instIsFHCInterFiniteSubsets (𝒞 : Set (Set Ω)) [h𝒞 : IsAdequate 𝒞] :
    IsFHC (𝒞 ∩ finiteSubsets Ω) :=
  isFHC_iff.mpr
    ⟨⟨IsHereditary.empty_mem h𝒞.nonempty, mem_finiteSubsets_iff.mpr finite_empty⟩,
      fun _ hF ↦ mem_finiteSubsets_iff.mp hF.2,
      isHereditary_iff.mpr fun _ _ hEC ⟨hC, hfin⟩ ↦
        ⟨IsHereditary.subset_mem hEC hC,
          mem_finiteSubsets_iff.mpr ((mem_finiteSubsets_iff.mp hfin).subset hEC)⟩,
      isCover_iff.mpr fun k ↦
        ⟨{k}, ⟨IsHereditary.singleton_mem 𝒞 k, mem_finiteSubsets_iff.mpr (finite_singleton k)⟩,
          mem_singleton k⟩⟩

/-- Every adequate family $\mathcal{C} \in \mathrm{ADQ}(\Omega)$ is the closure of its finite
members: $\overline{\mathcal{C} \cap [\Omega]^{<\infty}} = \mathcal{C}$. -/
@[simp]
theorem cantorClosure_inter_finiteSubsets_eq {𝒞 : Set (Set Ω)} [h𝒞 : IsAdequate 𝒞] :
    cantorClosure (𝒞 ∩ finiteSubsets Ω) = 𝒞 := by
  refine Subset.antisymm ?_ (fun A hA ↦ ?_)
  · calc cantorClosure (𝒞 ∩ finiteSubsets Ω)
        ⊆ cantorClosure 𝒞 := cantorClosure_mono inter_subset_left
      _ = 𝒞 := isCantorCompact_iff_cantorClosure_eq.mp h𝒞.isCantorCompact
  · exact mem_cantorClosure_iff_forall_finite_subset.mpr fun E hEA hEfin ↦
      ⟨IsHereditary.subset_mem hEA hA, mem_finiteSubsets_iff.mpr hEfin⟩

/-- Canonical embedding of $\mathrm{FHC}(\Omega)$ into the product space
$\mathrm{Finset}\ \Omega \to \mathrm{Bool}$ via finite-subset characteristic functions. -/
def fhcToCantor (ℱ : FHC Ω) : Finset Ω → Bool :=
  setToCantor {E : Finset Ω | (E : Set Ω) ∈ ℱ.1}

theorem fhcToCantor_def (ℱ : FHC Ω) :
    fhcToCantor ℱ = setToCantor {E : Finset Ω | (E : Set Ω) ∈ ℱ.1} := by
  rfl

@[simp, grind =]
theorem fhcToCantor_apply_eq_true_iff (ℱ : FHC Ω) (E : Finset Ω) :
    fhcToCantor ℱ E = true ↔ (E : Set Ω) ∈ ℱ.1 := by
  simp [fhcToCantor_def]

@[simp, grind =]
theorem fhcToCantor_apply_eq_false_iff (ℱ : FHC Ω) (E : Finset Ω) :
    fhcToCantor ℱ E = false ↔ (E : Set Ω) ∉ ℱ.1 := by
  simp [fhcToCantor_def]

theorem fhcToCantor_injective : Function.Injective (fhcToCantor (Ω := Ω)) := by
  intro ℱ₁ ℱ₂ h
  apply Subtype.ext
  ext A
  have hℱ₁ : IsFHC ℱ₁.1 := mem_FHC_iff.mp ℱ₁.2
  have hℱ₂ : IsFHC ℱ₂.1 := mem_FHC_iff.mp ℱ₂.2
  refine ⟨fun hA ↦ ?_, fun hA ↦ ?_⟩
  · let E : Finset Ω := (hℱ₁.finite hA).toFinset
    have hE : (E : Set Ω) ∈ ℱ₁.1 := by simpa [E] using hA
    have hE₂ : (E : Set Ω) ∈ ℱ₂.1 :=
      (fhcToCantor_apply_eq_true_iff ℱ₂ E).mp (h ▸ (fhcToCantor_apply_eq_true_iff ℱ₁ E).mpr hE)
    simpa [E] using hE₂
  · let E : Finset Ω := (hℱ₂.finite hA).toFinset
    have hE : (E : Set Ω) ∈ ℱ₂.1 := by simpa [E] using hA
    have hE₁ : (E : Set Ω) ∈ ℱ₁.1 :=
      (fhcToCantor_apply_eq_true_iff ℱ₁ E).mp (h.symm ▸ (fhcToCantor_apply_eq_true_iff ℱ₂ E).mpr hE)
    simpa [E] using hE₁

/-- Product subspace topology on $\mathrm{FHC}(\Omega)$ induced from
$\mathrm{Finset}\ \Omega \to \mathrm{Bool}$. -/
instance instTopologicalSpaceFHC (Ω : Type*) : TopologicalSpace (FHC Ω) :=
  TopologicalSpace.induced fhcToCantor inferInstance

theorem isEmbedding_fhcToCantor : IsEmbedding (fhcToCantor (Ω := Ω)) where
  injective := fhcToCantor_injective
  eq_induced := rfl

private theorem isClosed_range_fhcToCantor : IsClosed (Set.range (fhcToCantor (Ω := Ω))) := by
  have hrange : Set.range (fhcToCantor (Ω := Ω)) =
      {x : Finset Ω → Bool | x ∅ = true} ∩
      (⋂ k : Ω, {x : Finset Ω → Bool | x {k} = true}) ∩
      (⋂ (E₁ : Finset Ω) (E₂ : Finset Ω) (_ : E₁ ⊆ E₂),
        {x : Finset Ω → Bool | x E₂ = false ∨ x E₁ = true}) := by
    ext x
    simp only [mem_range, mem_inter_iff, mem_ofPred_eq, mem_iInter]
    refine ⟨?_, ?_⟩
    · rintro ⟨ℱ, rfl⟩
      have hℱ : IsFHC ℱ.1 := mem_FHC_iff.mp ℱ.2
      refine ⟨⟨?_, fun k ↦ ?_⟩, fun E₁ E₂ hsub ↦ ?_⟩
      · simpa using hℱ.empty_mem
      · simpa using IsFHC.singleton_mem ℱ.1 k
      · by_cases h₂ : (E₂ : Set Ω) ∈ ℱ.1
        · exact Or.inr ((fhcToCantor_apply_eq_true_iff ℱ E₁).mpr
            (IsHereditary.subset_mem (Finset.coe_subset.mpr hsub) h₂))
        · exact Or.inl ((fhcToCantor_apply_eq_false_iff ℱ E₂).mpr h₂)
    · rintro ⟨⟨hempty, hsing⟩, hher⟩
      let ℱ : Set (Set Ω) := {A : Set Ω | ∃ E : Finset Ω, (E : Set Ω) = A ∧ x E = true}
      have hmem (E : Finset Ω) : (E : Set Ω) ∈ ℱ ↔ x E = true := by
        refine ⟨fun ⟨E', hEE', hx⟩ ↦ ?_, fun hx ↦ ⟨E, rfl, hx⟩⟩
        rwa [Finset.coe_inj.mp hEE'] at hx
      have hℱ_fhc : IsFHC ℱ := by
        refine isFHC_iff.mpr ⟨⟨∅, by simp, hempty⟩, ?_, ?_, ?_⟩
        · rintro _ ⟨E, rfl, -⟩; exact E.finite_toSet
        · refine isHereditary_iff.mpr fun A B hAB ⟨E₂, hE₂B, hx₂⟩ ↦ ?_
          rw [← hE₂B] at hAB
          have hAfin : A.Finite := E₂.finite_toSet.subset hAB
          let E₁ : Finset Ω := hAfin.toFinset
          have hsub : E₁ ⊆ E₂ := fun k hk ↦ hAB (hAfin.mem_toFinset.mp hk)
          have hx₁ : x E₁ = true := (hher E₁ E₂ hsub).resolve_left (by simp [hx₂])
          exact ⟨E₁, hAfin.coe_toFinset, hx₁⟩
        · exact isCover_iff.mpr fun k ↦ ⟨{k}, ⟨{k}, by simp, hsing k⟩, mem_singleton k⟩
      refine ⟨⟨ℱ, mem_FHC_iff.mpr hℱ_fhc⟩, funext fun E ↦ ?_⟩
      exact Bool.eq_iff_iff.mpr ((fhcToCantor_apply_eq_true_iff _ E).trans (hmem E))
  rw [hrange]
  refine ((isClosed_eq (continuous_apply ∅) continuous_const).inter ?_).inter ?_
  · exact isClosed_iInter fun k ↦ isClosed_eq (continuous_apply {k}) continuous_const
  · exact isClosed_iInter fun E₁ ↦ isClosed_iInter fun E₂ ↦ isClosed_iInter fun _ ↦
      (isClosed_eq (continuous_apply E₂) continuous_const).union
        (isClosed_eq (continuous_apply E₁) continuous_const)

theorem isClosedEmbedding_fhcToCantor : IsClosedEmbedding (fhcToCantor (Ω := Ω)) where
  __ := isEmbedding_fhcToCantor
  isClosed_range := isClosed_range_fhcToCantor

instance instCompactSpaceFHC (Ω : Type*) : CompactSpace (FHC Ω) :=
  isClosedEmbedding_fhcToCantor.compactSpace

instance instT2SpaceFHC (Ω : Type*) : T2Space (FHC Ω) :=
  isEmbedding_fhcToCantor.t2Space

instance instTotallyDisconnectedSpaceFHC (Ω : Type*) : TotallyDisconnectedSpace (FHC Ω) := by
  rw [totallyDisconnectedSpace_iff]
  intro s _ hs
  have htd := (totallyDisconnectedSpace_iff (Finset Ω → Bool)).mp inferInstance
  have himg : (fhcToCantor '' s).Subsingleton :=
    htd _ (subset_univ _) (hs.image _ isEmbedding_fhcToCantor.continuous.continuousOn)
  exact fun x hx y hy ↦ fhcToCantor_injective (himg (mem_image_of_mem _ hx) (mem_image_of_mem _ hy))

instance instNonemptyFHC (Ω : Type*) : Nonempty (FHC Ω) :=
  ⟨⟨atMostSubsets Ω 1, mem_FHC_iff.mpr inferInstance⟩⟩

instance instSecondCountableTopologyFHC (Ω : Type*) [Countable Ω] :
    SecondCountableTopology (FHC Ω) := by
  classical
  exact isEmbedding_fhcToCantor.secondCountableTopology

/-- Canonical map sending an adequate family $\mathcal{C} \in \mathrm{ADQ}(\Omega)$ to its compact
subspace in $2^\Omega$. -/
def adqToCompacts (𝒞 : ADQ Ω) : Compacts (Ω → Bool) :=
  ⟨setToCantor '' 𝒞.1, isCantorCompact_iff.mp (mem_ADQ_iff.mp 𝒞.2).isCantorCompact⟩

@[simp]
theorem coe_adqToCompacts (𝒞 : ADQ Ω) :
    (adqToCompacts 𝒞 : Set (Ω → Bool)) = setToCantor '' 𝒞.1 := by
  rfl

/-- Canonical map sending an adequate family $\mathcal{C} \in \mathrm{ADQ}(\Omega)$ to its nonempty
compact subspace in $2^\Omega$. -/
def adqToNonemptyCompacts (𝒞 : ADQ Ω) : NonemptyCompacts (Ω → Bool) :=
  ⟨adqToCompacts 𝒞, (mem_ADQ_iff.mp 𝒞.2).nonempty.image setToCantor⟩

@[simp]
theorem toCompacts_adqToNonemptyCompacts (𝒞 : ADQ Ω) :
    (adqToNonemptyCompacts 𝒞).toCompacts = adqToCompacts 𝒞 := by
  rfl

theorem adqToCompacts_injective : Function.Injective (adqToCompacts (Ω := Ω)) := by
  intro 𝒞₁ 𝒞₂ h
  apply Subtype.ext
  have himg : setToCantor '' 𝒞₁.1 = setToCantor '' 𝒞₂.1 := congrArg SetLike.coe h
  exact (setToCantor.image_eq_iff_eq _ _).mp himg

/-- Vietoris subspace topology on $\mathrm{ADQ}(\Omega)$ induced from
$\mathrm{Compacts}(\Omega \to \mathrm{Bool})$. -/
instance instTopologicalSpaceADQ (Ω : Type*) : TopologicalSpace (ADQ Ω) :=
  TopologicalSpace.induced adqToCompacts inferInstance

theorem isEmbedding_adqToCompacts : IsEmbedding (adqToCompacts (Ω := Ω)) where
  injective := adqToCompacts_injective
  eq_induced := rfl

theorem isEmbedding_adqToNonemptyCompacts : IsEmbedding (adqToNonemptyCompacts (Ω := Ω)) :=
  NonemptyCompacts.isEmbedding_toCompacts.of_comp_iff.mp isEmbedding_adqToCompacts

instance instT2SpaceADQ (Ω : Type*) : T2Space (ADQ Ω) :=
  isEmbedding_adqToCompacts.t2Space

instance instNonemptyADQ (Ω : Type*) : Nonempty (ADQ Ω) :=
  ⟨⟨cantorClosure (atMostSubsets Ω 1), mem_ADQ_iff.mpr inferInstance⟩⟩

/-- Canonical bijection $\mathrm{FHC}(\Omega) \simeq \mathrm{ADQ}(\Omega)$ sending
$\mathcal{F} \mapsto \overline{\mathcal{F}}$ with inverse
$\mathcal{C} \mapsto \mathcal{C} \cap [\Omega]^{<\infty}$. -/
def fhcEquivAdq (Ω : Type*) : FHC Ω ≃ ADQ Ω where
  toFun ℱ := ⟨cantorClosure ℱ.1, by
    have : IsFHC ℱ.1 := mem_FHC_iff.mp ℱ.2
    exact mem_ADQ_iff.mpr inferInstance⟩
  invFun 𝒞 := ⟨𝒞.1 ∩ finiteSubsets Ω, by
    have : IsAdequate 𝒞.1 := mem_ADQ_iff.mp 𝒞.2
    exact mem_FHC_iff.mpr inferInstance⟩
  left_inv ℱ := Subtype.ext <| by
    have : IsFHC ℱ.1 := mem_FHC_iff.mp ℱ.2
    exact cantorClosure_inter_finiteSubsets
  right_inv 𝒞 := Subtype.ext <| by
    have : IsAdequate 𝒞.1 := mem_ADQ_iff.mp 𝒞.2
    exact cantorClosure_inter_finiteSubsets_eq

@[simp]
theorem coe_fhcEquivAdq (ℱ : FHC Ω) :
    ((fhcEquivAdq Ω ℱ : ADQ Ω) : Set (Set Ω)) = cantorClosure ℱ.1 := by
  rfl

@[simp]
theorem coe_fhcEquivAdq_symm (𝒞 : ADQ Ω) :
    (((fhcEquivAdq Ω).symm 𝒞 : FHC Ω) : Set (Set Ω)) = 𝒞.1 ∩ finiteSubsets Ω := by
  rfl

private theorem isOpen_fhc_subsets_of_isOpen {U : Set (Ω → Bool)} (hU : IsOpen U) :
    IsOpen {ℱ : FHC Ω | setToCantor '' cantorClosure ℱ.1 ⊆ U} := by
  rw [isOpen_iff_forall_mem_open]
  intro ℱ₀ hsub
  have hℱ₀_fhc : IsFHC ℱ₀.1 := mem_FHC_iff.mp ℱ₀.2
  let V (E : Finset Ω) : Set (Ω → Bool) := ⋂ k ∈ E, (fun x : Ω → Bool ↦ x k) ⁻¹' {true}
  have hVopen (E : Finset Ω) : IsOpen (V E) :=
    E.finite_toSet.isOpen_biInter fun k _ ↦
      (isOpen_discrete ({true} : Set Bool)).preimage (continuous_apply k)
  have hcover : Uᶜ ⊆ ⋃ E ∈ {E : Finset Ω | (E : Set Ω) ∉ ℱ₀.1}, V E := by
    intro x hxU
    have hx_not : x ∉ setToCantor '' cantorClosure ℱ₀.1 := fun hx ↦ hxU (hsub hx)
    let A : Set Ω := setToCantor.symm x
    have hxA : setToCantor A = x := setToCantor.apply_symm_apply x
    have hA_not : A ∉ cantorClosure ℱ₀.1 := fun hA ↦
      hx_not (hxA ▸ mem_image_of_mem setToCantor hA)
    rw [mem_cantorClosure_iff_forall_finite_subset] at hA_not
    push Not at hA_not
    obtain ⟨D, hDA, hDfin, hDnot⟩ := hA_not
    let E : Finset Ω := hDfin.toFinset
    have hEnot : E ∈ {E : Finset Ω | (E : Set Ω) ∉ ℱ₀.1} := by simpa [E] using hDnot
    refine mem_iUnion₂.mpr ⟨E, hEnot, mem_iInter₂.mpr fun k hkE ↦ ?_⟩
    have hkA : k ∈ A := hDA (hDfin.mem_toFinset.mp hkE)
    simpa [hxA] using (setToCantor_apply_eq_true_iff A k).mpr hkA
  obtain ⟨S, hS_mem, hS_fin, hS_sub⟩ :=
    hU.isClosed_compl.isCompact.elim_finite_subcover_image (fun E _ ↦ hVopen E) hcover
  let W : Set (FHC Ω) := ⋂ E ∈ S, (fun ℱ : FHC Ω ↦ fhcToCantor ℱ E) ⁻¹' {false}
  refine ⟨W, fun ℱ hℱW ↦ ?_, ?_, ?_⟩
  · have hℱ_fhc : IsFHC ℱ.1 := mem_FHC_iff.mp ℱ.2
    rintro x ⟨A, hA, rfl⟩
    by_contra hxU
    obtain ⟨E, hES, hxVE⟩ := mem_iUnion₂.mp (hS_sub hxU)
    have hE_false : fhcToCantor ℱ E = false := mem_iInter₂.mp hℱW E hES
    have hE_not : (E : Set Ω) ∉ ℱ.1 := (fhcToCantor_apply_eq_false_iff ℱ E).mp hE_false
    have hEA : (E : Set Ω) ⊆ A := fun k hkE ↦
      (setToCantor_apply_eq_true_iff A k).mp (mem_iInter₂.mp hxVE k hkE)
    exact hE_not ((mem_cantorClosure_iff_forall_finite_subset.mp hA) E hEA E.finite_toSet)
  · exact hS_fin.isOpen_biInter fun E _ ↦
      (isOpen_discrete ({false} : Set Bool)).preimage
        ((continuous_apply E).comp isEmbedding_fhcToCantor.continuous)
  · exact mem_iInter₂.mpr fun E hES ↦
      (fhcToCantor_apply_eq_false_iff ℱ₀ E).mpr (hS_mem hES)

private theorem isOpen_fhc_inter_nonempty_of_isOpen {U : Set (Ω → Bool)} (hU : IsOpen U) :
    IsOpen {ℱ : FHC Ω | ((setToCantor '' cantorClosure ℱ.1) ∩ U).Nonempty} := by
  have heq : {ℱ : FHC Ω | ((setToCantor '' cantorClosure ℱ.1) ∩ U).Nonempty} =
      ⋃ (E : Finset Ω) (_ : setToCantor (E : Set Ω) ∈ U),
        (fun ℱ : FHC Ω ↦ fhcToCantor ℱ E) ⁻¹' {true} := by
    ext ℱ
    simp only [mem_ofPred_eq, image_setToCantor_cantorClosure,
      closure_inter_open_nonempty_iff hU, mem_iUnion, exists_prop, mem_preimage,
      mem_singleton_iff, fhcToCantor_apply_eq_true_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨⟨A, hA, rfl⟩, hxU⟩⟩
      have hℱ : IsFHC ℱ.1 := mem_FHC_iff.mp ℱ.2
      let E : Finset Ω := (hℱ.finite hA).toFinset
      exact ⟨E, by simpa [E] using hxU, by simpa [E] using hA⟩
    · rintro ⟨E, hEU, hEℱ⟩
      exact ⟨setToCantor (E : Set Ω), ⟨mem_image_of_mem setToCantor hEℱ, hEU⟩⟩
  rw [heq]
  exact isOpen_iUnion fun E ↦ isOpen_iUnion fun _ ↦
    (isOpen_discrete ({true} : Set Bool)).preimage
      ((continuous_apply E).comp isEmbedding_fhcToCantor.continuous)

private theorem continuous_fhcEquivAdq (Ω : Type*) : Continuous (fhcEquivAdq Ω) := by
  rw [isEmbedding_adqToCompacts.continuous_iff,
    TopologicalSpace.Compacts.isTopologicalBasis.continuous_iff]
  rintro _ ⟨u, ⟨hu_fin, hu_open⟩, rfl⟩
  have heq : ((adqToCompacts ∘ fhcEquivAdq Ω) ⁻¹'
      {K : Compacts (Ω → Bool) | (K : Set (Ω → Bool)) ⊆ ⋃₀ u ∧
        ∀ U ∈ u, ((K : Set (Ω → Bool)) ∩ U).Nonempty}) =
      {ℱ : FHC Ω | setToCantor '' cantorClosure ℱ.1 ⊆ ⋃₀ u} ∩
        ⋂ U ∈ u, {ℱ : FHC Ω | ((setToCantor '' cantorClosure ℱ.1) ∩ U).Nonempty} := by
    ext ℱ; simp
  rw [heq]
  exact (isOpen_fhc_subsets_of_isOpen (isOpen_sUnion hu_open)).inter
    (hu_fin.isOpen_biInter fun U hU ↦ isOpen_fhc_inter_nonempty_of_isOpen (hu_open U hU))

/-- Explicit homeomorphism $\mathrm{FHC}(\Omega) \simeq_{\mathrm{top}} \mathrm{ADQ}(\Omega)$
given by $\mathcal{F} \mapsto \overline{\mathcal{F}}$ with inverse
$\mathcal{C} \mapsto \mathcal{C} \cap [\Omega]^{<\infty}$. -/
def fhcHomeomorphAdq (Ω : Type*) : FHC Ω ≃ₜ ADQ Ω :=
  (continuous_fhcEquivAdq Ω).homeoOfEquivCompactToT2

@[simp]
theorem fhcHomeomorphAdq_apply (ℱ : FHC Ω) :
    ((fhcHomeomorphAdq Ω ℱ : ADQ Ω) : Set (Set Ω)) = cantorClosure ℱ.1 := by
  rfl

@[simp]
theorem fhcHomeomorphAdq_symm_apply (𝒞 : ADQ Ω) :
    (((fhcHomeomorphAdq Ω).symm 𝒞 : FHC Ω) : Set (Set Ω)) = 𝒞.1 ∩ finiteSubsets Ω := by
  rfl

instance instCompactSpaceADQ (Ω : Type*) : CompactSpace (ADQ Ω) :=
  (fhcHomeomorphAdq Ω).compactSpace

/-- When $\Omega$ is infinite, $\mathrm{FHC}(\Omega)$ has no isolated points. -/
theorem not_isOpen_singleton_fhc [Infinite Ω] (ℱ : FHC Ω) :
    ¬ IsOpen ({ℱ} : Set (FHC Ω)) := by
  intro hopen
  have hnhds : ({ℱ} : Set (FHC Ω)) ∈ 𝓝 ℱ := hopen.mem_nhds (mem_singleton ℱ)
  rw [isEmbedding_fhcToCantor.nhds_eq_comap, mem_comap] at hnhds
  obtain ⟨V, hV, hpre⟩ := hnhds
  rw [nhds_pi, Filter.mem_pi'] at hV
  obtain ⟨S, t, ht, hSt⟩ := hV
  let U₀ : Set Ω := ⋃ E ∈ S, (E : Set Ω)
  have hU₀_fin : U₀.Finite := S.finite_toSet.biUnion fun E _ ↦ E.finite_toSet
  have hU₀c_inf : U₀ᶜ.Infinite := by
    rw [compl_eq_univ_sdiff]; exact infinite_univ.sdiff hU₀_fin
  obtain ⟨a, ha⟩ := hU₀c_inf.nonempty
  obtain ⟨b, hb_diff⟩ := (hU₀c_inf.sdiff (finite_singleton a)).nonempty
  have hb : b ∈ U₀ᶜ := hb_diff.1
  have hab : a ≠ b := Ne.symm (mem_singleton_iff.not.mp hb_diff.2)
  let P : Set Ω := {a, b}
  have hℱ_fhc : IsFHC ℱ.1 := mem_FHC_iff.mp ℱ.2
  have hagree_eq : ∀ 𝒢 : FHC Ω, (∀ E ∈ S, ((E : Set Ω) ∈ 𝒢.1 ↔ (E : Set Ω) ∈ ℱ.1)) → 𝒢 = ℱ := by
    intro 𝒢 hagree
    have hmemV : fhcToCantor 𝒢 ∈ V := hSt fun E hES ↦ by
      have heq : fhcToCantor 𝒢 E = fhcToCantor ℱ E :=
        Bool.eq_iff_iff.mpr ((fhcToCantor_apply_eq_true_iff 𝒢 E).trans
          ((hagree E hES).trans (fhcToCantor_apply_eq_true_iff ℱ E).symm))
      rw [heq]; exact mem_of_mem_nhds (ht E)
    exact mem_singleton_iff.mp (hpre hmemV)
  by_cases hP : P ∈ ℱ.1
  · let 𝒢₁ : Set (Set Ω) := {F ∈ ℱ.1 | ¬ P ⊆ F}
    have h𝒢₁_fhc : IsFHC 𝒢₁ := by
      refine isFHC_iff.mpr ⟨⟨hℱ_fhc.empty_mem, fun hsub ↦ notMem_empty a (hsub (Or.inl rfl))⟩,
        fun _ hF ↦ hℱ_fhc.finite hF.1,
        isHereditary_iff.mpr fun _ _ hsub ⟨hF, hnP⟩ ↦
          ⟨IsHereditary.subset_mem hsub hF, fun hPF ↦ hnP (hPF.trans hsub)⟩,
        isCover_iff.mpr fun k ↦ ⟨{k}, ⟨IsFHC.singleton_mem ℱ.1 k, fun hsub ↦ ?_⟩,
          mem_singleton k⟩⟩
      have hak : a = k := mem_singleton_iff.mp (hsub (Or.inl rfl))
      have hbk : b = k := mem_singleton_iff.mp (hsub (Or.inr (mem_singleton b)))
      exact hab (hak.trans hbk.symm)
    have heq := hagree_eq ⟨𝒢₁, mem_FHC_iff.mpr h𝒢₁_fhc⟩ fun E hES ↦
      ⟨fun hE ↦ hE.1, fun hE ↦ ⟨hE, fun hPE ↦ ha (mem_iUnion₂.mpr ⟨E, hES, hPE (Or.inl rfl)⟩)⟩⟩
    have hval : 𝒢₁ = ℱ.1 := congrArg Subtype.val heq
    have hP_mem : P ∈ 𝒢₁ := hval.symm ▸ hP
    exact hP_mem.2 Subset.rfl
  · let 𝒢₂ : Set (Set Ω) := ℱ.1 ∪ {D : Set Ω | D ⊆ P}
    have hPfin : P.Finite := (finite_singleton b).insert a
    have h𝒢₂_fhc : IsFHC 𝒢₂ := by
      refine isFHC_iff.mpr
        ⟨Or.inl hℱ_fhc.empty_mem, ?_, ?_, hℱ_fhc.toIsCover.mono subset_union_left⟩
      · rintro F (hF | hFP)
        · exact hℱ_fhc.finite hF
        · exact hPfin.subset hFP
      · refine isHereditary_iff.mpr fun D F hDF hF ↦ ?_
        rcases hF with hF | hFP
        · exact Or.inl (IsHereditary.subset_mem hDF hF)
        · exact Or.inr (hDF.trans hFP)
    have heq := hagree_eq ⟨𝒢₂, mem_FHC_iff.mpr h𝒢₂_fhc⟩ fun E hES ↦ by
      refine ⟨fun hE ↦ ?_, fun hE ↦ Or.inl hE⟩
      rcases hE with hE | hEP
      · exact hE
      · have hEempty : (E : Set Ω) = ∅ := eq_empty_iff_forall_notMem.mpr fun k hkE ↦ by
          have hkU₀ : k ∈ U₀ := mem_iUnion₂.mpr ⟨E, hES, hkE⟩
          rcases hEP hkE with rfl | hk_b
          · exact ha hkU₀
          · exact hb (mem_singleton_iff.mp hk_b ▸ hkU₀)
        exact hEempty ▸ hℱ_fhc.empty_mem
    have hval : 𝒢₂ = ℱ.1 := congrArg Subtype.val heq
    have hP_in : P ∈ 𝒢₂ := Or.inr Subset.rfl
    exact hP (hval ▸ hP_in)

/-- For any countably infinite set $\Omega$, $\mathrm{FHC}(\Omega)$ is homeomorphic to the Cantor
space $2^{\mathbb{N}}$. -/
theorem nonempty_homeomorph_fhc_nat_bool (Ω : Type*) [Countable Ω] [Infinite Ω] :
    Nonempty (FHC Ω ≃ₜ (ℕ → Bool)) :=
  TopologicalSpace.nonempty_homeomorph_nat_bool_of_no_isolated (FHC Ω) not_isOpen_singleton_fhc

/-- For any countably infinite set $\Omega$, $\mathrm{ADQ}(\Omega)$ is homeomorphic to the Cantor
space $2^{\mathbb{N}}$. -/
theorem nonempty_homeomorph_adq_nat_bool (Ω : Type*) [Countable Ω] [Infinite Ω] :
    Nonempty (ADQ Ω ≃ₜ (ℕ → Bool)) :=
  let ⟨e⟩ := nonempty_homeomorph_fhc_nat_bool Ω
  ⟨(fhcHomeomorphAdq Ω).symm.trans e⟩

end VietorisAndCantor

/-! ### 4. Compactness characterizations and $\Delta$-systems -/

section CompactnessAndDeltaSystems

variable {Ω : Type*}

/-- An indexed family $(F_i)_{i \in \iota}$ of subsets of $\Omega$ forms a $\Delta$-system
(sunflower) if there is a root $R \subseteq \Omega$ such that $F_i \cap F_j = R$ for all $i \ne j$.
-/
def IsDeltaSystem {ι : Type*} (F : ι → Set Ω) : Prop :=
  ∃ R : Set Ω, ∀ ⦃i j : ι⦄, i ≠ j → F i ∩ F j = R

theorem isDeltaSystem_def {ι : Type*} (F : ι → Set Ω) :
    IsDeltaSystem F = (∃ R : Set Ω, ∀ ⦃i j : ι⦄, i ≠ j → F i ∩ F j = R) := by
  rfl

@[simp, grind =]
theorem isDeltaSystem_iff {ι : Type*} {F : ι → Set Ω} :
    IsDeltaSystem F ↔ ∃ R : Set Ω, ∀ ⦃i j : ι⦄, i ≠ j → F i ∩ F j = R := by
  rfl

/-- For $\mathcal{F} \in \mathrm{FHC}(\Omega)$, $\mathcal{F}$ is compact iff
$\overline{\mathcal{F}} \subseteq [\Omega]^{<\infty}$. -/
theorem isCantorCompact_iff_cantorClosure_subset_finiteSubsets {ℱ : Set (Set Ω)} [hℱ : IsFHC ℱ] :
    IsCantorCompact ℱ ↔ cantorClosure ℱ ⊆ finiteSubsets Ω := by
  rw [isCantorCompact_iff_cantorClosure_eq]
  refine ⟨fun h A hA ↦ ?_, fun h ↦ ?_⟩
  · rw [h] at hA
    exact mem_finiteSubsets_iff.mpr (hℱ.finite hA)
  · calc cantorClosure ℱ
        = cantorClosure ℱ ∩ finiteSubsets Ω := (inter_eq_left.mpr h).symm
      _ = ℱ := cantorClosure_inter_finiteSubsets

/-- For $\mathcal{F} \in \mathrm{FHC}(\Omega)$, $\mathcal{F}$ is compact iff $\mathcal{F}$ contains
no strictly increasing infinite $\subseteq$-chain. -/
theorem isCantorCompact_iff_not_exists_strictMono {ℱ : Set (Set Ω)} [hℱ : IsFHC ℱ] :
    IsCantorCompact ℱ ↔ ¬ ∃ C : ℕ → Set Ω, StrictMono C ∧ ∀ n, C n ∈ ℱ := by
  rw [isCantorCompact_iff_cantorClosure_subset_finiteSubsets]
  refine ⟨fun h ⟨C, hCmono, hCmem⟩ ↦ ?_, fun h A hA ↦ ?_⟩
  · let A : Set Ω := ⋃ n : ℕ, C n
    have hA_cl : A ∈ cantorClosure ℱ := by
      refine mem_cantorClosure_iff_forall_finite_subset.mpr fun E hEA hEfin ↦ ?_
      choose idx hidx using fun y : E ↦ mem_iUnion.mp (hEA y.2)
      let N : ℕ := hEfin.toFinset.attach.sup fun z ↦
        idx ⟨z.1, hEfin.mem_toFinset.mp z.2⟩
      have hEN : E ⊆ C N := fun y hy ↦ by
        let z : {w // w ∈ hEfin.toFinset} := ⟨y, hEfin.mem_toFinset.mpr hy⟩
        have hle : idx ⟨y, hy⟩ ≤ N :=
          Finset.le_sup (f := fun w : {w // w ∈ hEfin.toFinset} ↦
            idx ⟨w.1, hEfin.mem_toFinset.mp w.2⟩) (Finset.mem_attach _ z)
        exact hCmono.monotone hle (hidx ⟨y, hy⟩)
      exact IsHereditary.subset_mem hEN (hCmem N)
    have hA_fin : A.Finite := mem_finiteSubsets_iff.mp (h hA_cl)
    have hex (n : ℕ) : ∃ x, x ∈ C (n + 1) ∧ x ∉ C n :=
      exists_of_ssubset (hCmono (Nat.lt_succ_self n))
    choose x hx_mem hx_not using hex
    have hinj : Function.Injective x := by
      intro m n hmn
      rcases lt_trichotomy m n with hlt | rfl | hgt
      · exfalso
        have hxm : x m ∈ C n := hCmono.monotone (Nat.succ_le_of_lt hlt) (hx_mem m)
        exact hx_not n (hmn ▸ hxm)
      · rfl
      · exfalso
        have hxn : x n ∈ C m := hCmono.monotone (Nat.succ_le_of_lt hgt) (hx_mem n)
        exact hx_not m (hmn.symm ▸ hxn)
    have hA_inf : A.Infinite :=
      infinite_of_injective_forall_mem hinj fun n ↦ mem_iUnion.mpr ⟨n + 1, hx_mem n⟩
    exact hA_inf hA_fin
  · rw [mem_finiteSubsets_iff]
    by_contra hA_inf
    have hinf : A.Infinite := hA_inf
    let g : ℕ ↪ A := hinf.natEmbedding
    let C (n : ℕ) : Set Ω := (fun k : ℕ ↦ (g k).1) '' {k : ℕ | k < n}
    refine h ⟨C, fun m n hmn ↦ ?_, fun n ↦ ?_⟩
    · refine ssubset_iff_subset_ne.mpr ⟨?_, fun heq ↦ ?_⟩
      · rintro x ⟨k, hk, rfl⟩
        exact ⟨k, lt_trans hk hmn, rfl⟩
      · have hm_in : (g m).1 ∈ C n := ⟨m, hmn, rfl⟩
        rw [← heq] at hm_in
        rcases hm_in with ⟨k, hk, hgk⟩
        have hkm : k = m := g.injective (Subtype.ext hgk)
        exact (ne_of_lt hk) hkm
    · refine (mem_cantorClosure_iff_forall_finite_subset.mp hA) (C n) ?_
        ((finite_lt_nat n).image _)
      rintro x ⟨k, -, rfl⟩
      exact (g k).2

/-- On a countable underlying set $\Omega$, $\mathcal{F} \in \mathrm{FHC}(\Omega)$ is compact iff
every sequence in $\mathcal{F}$ admits a $\Delta$-system subsequence. -/
theorem isCantorCompact_iff_forall_exists_deltaSystem {ℱ : Set (Set Ω)} [hℱ : IsFHC ℱ]
    [Countable Ω] :
    IsCantorCompact ℱ ↔
      ∀ F : ℕ → Set Ω, (∀ n, F n ∈ ℱ) → ∃ φ : ℕ → ℕ, StrictMono φ ∧ IsDeltaSystem (F ∘ φ) := by
  refine ⟨fun hcomp F hF ↦ ?_, fun hdelta ↦ ?_⟩
  · have hseq : IsSeqCompact (setToCantor '' ℱ) := (isCantorCompact_iff.mp hcomp).isSeqCompact
    obtain ⟨_, ⟨R, hRℱ, rfl⟩, ψ, hψ, htend⟩ :=
      hseq (x := fun n ↦ setToCantor (F n)) fun n ↦ mem_image_of_mem setToCantor (hF n)
    have hcoord (k : Ω) : ∀ᶠ n in atTop, (k ∈ F (ψ n) ↔ k ∈ R) := by
      have hk := ((continuous_apply k).tendsto _).comp htend
      rw [nhds_discrete, tendsto_pure] at hk
      filter_upwards [hk] with n hn
      have hn' : setToCantor (F (ψ n)) k = setToCantor R k := hn
      rw [← setToCantor_apply_eq_true_iff (F (ψ n)) k, ← setToCantor_apply_eq_true_iff R k, hn']
    have hRfin : R.Finite := hℱ.finite hRℱ
    have hev_sub : ∀ᶠ n in atTop, R ⊆ F (ψ n) := by
      have hall := (Filter.eventually_all_finite hRfin).mpr fun k _ ↦ hcoord k
      filter_upwards [hall] with n hn k hkR
      exact (hn k hkR).mpr hkR
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev_sub
    let G (n : ℕ) : Set Ω := F (ψ (n + N₀))
    have hRG (n : ℕ) : R ⊆ G n := hN₀ (n + N₀) (Nat.le_add_left N₀ n)
    have hGfin (n : ℕ) : (G n).Finite := hℱ.finite (hF (ψ (n + N₀)))
    let B (t : ℕ) : Set Ω := ⋃ j ≤ t, G j \ R
    have hB_avoid (t : ℕ) : ∃ M : ℕ, ∀ n ≥ M, Disjoint (G n \ R) (B t) := by
      have hBfin : (B t).Finite :=
        (finite_le_nat t).biUnion fun j _ ↦ (hGfin j).sdiff
      have hall := (Filter.eventually_all_finite hBfin).mpr fun k _ ↦ hcoord k
      obtain ⟨M, hM⟩ := eventually_atTop.mp hall
      refine ⟨M, fun n hn ↦ disjoint_left.mpr fun k hkG hkB ↦ ?_⟩
      have hk_in : k ∈ F (ψ (n + N₀)) ↔ k ∈ R :=
        hM (n + N₀) (hn.trans (Nat.le_add_right n N₀)) k hkB
      exact hkG.2 (hk_in.mp hkG.1)
    choose M hM using hB_avoid
    let τ : ℕ → ℕ := fun m ↦ Nat.rec 0 (fun _ prev ↦ max (prev + 1) (M prev)) m
    have hτ_mono : StrictMono τ := strictMono_nat_of_lt_succ fun m ↦
      Nat.lt_of_lt_of_le (Nat.lt_succ_self (τ m)) (le_max_left _ _)
    have hinter_lt {i j : ℕ} (hij : i < j) : G (τ i) ∩ G (τ j) = R := by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hij
      let prev := τ (i + d)
      have hτ_le : τ i ≤ prev := hτ_mono.monotone (Nat.le_add_right i d)
      have hτ_ge : M prev ≤ τ (i + d + 1) := le_max_right (prev + 1) (M prev)
      have hdisj := hM prev (τ (i + d + 1)) hτ_ge
      refine Subset.antisymm (fun k ⟨hki, hkj⟩ ↦ ?_) (subset_inter (hRG _) (hRG _))
      by_contra hkR
      have hkB : k ∈ B prev := mem_iUnion₂.mpr ⟨τ i, hτ_le, ⟨hki, hkR⟩⟩
      exact disjoint_left.mp hdisj ⟨hkj, hkR⟩ hkB
    refine ⟨fun m ↦ ψ (τ m + N₀), fun a b hab ↦ hψ (Nat.add_lt_add_right (hτ_mono hab) N₀),
      ⟨R, fun i j hij ↦ ?_⟩⟩
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hinter_lt hlt
    · rw [inter_comm]; exact hinter_lt hgt
  · rw [isCantorCompact_iff_not_exists_strictMono]
    rintro ⟨C, hCmono, hCmem⟩
    obtain ⟨φ, hφ, R, hR⟩ := hdelta C hCmem
    have h01 : C (φ 0) = R := by
      have hsub : C (φ 0) ⊆ C (φ 1) := hCmono.monotone (hφ zero_lt_one).le
      calc C (φ 0)
          = C (φ 0) ∩ C (φ 1) := (inter_eq_left.mpr hsub).symm
        _ = R := hR (by decide : (0 : ℕ) ≠ 1)
    have h12 : C (φ 1) = R := by
      have hsub : C (φ 1) ⊆ C (φ 2) := hCmono.monotone (hφ one_lt_two).le
      calc C (φ 1)
          = C (φ 1) ∩ C (φ 2) := (inter_eq_left.mpr hsub).symm
        _ = R := hR (by decide : (1 : ℕ) ≠ 2)
    exact (hCmono (hφ zero_lt_one)).ne (h01.trans h12.symm)

end CompactnessAndDeltaSystems

/-! ### 5. Scatteredness characterization of compact generating families -/

section ScatteredFact

variable {Ω : Type*}

/-- A family $\mathcal{H} \subseteq \mathcal{P}(\Omega)$ is scattered in $2^\Omega$ if every
nonempty subset $\mathcal{S} \subseteq \mathrm{setToCantor}(\mathcal{H})$ contains an isolated
point in the subspace topology. -/
def IsCantorScattered (ℋ : Set (Set Ω)) : Prop :=
  ∀ 𝒮 : Set (Ω → Bool), 𝒮 ⊆ setToCantor '' ℋ → 𝒮.Nonempty →
    ∃ x ∈ 𝒮, ∃ U : Set (Ω → Bool), IsOpen U ∧ U ∩ 𝒮 = {x}

theorem isCantorScattered_def (ℋ : Set (Set Ω)) :
    IsCantorScattered ℋ =
      (∀ 𝒮 : Set (Ω → Bool), 𝒮 ⊆ setToCantor '' ℋ → 𝒮.Nonempty →
        ∃ x ∈ 𝒮, ∃ U : Set (Ω → Bool), IsOpen U ∧ U ∩ 𝒮 = {x}) := by
  rfl

@[simp, grind =]
theorem isCantorScattered_iff {ℋ : Set (Set Ω)} :
    IsCantorScattered ℋ ↔
      ∀ 𝒮 : Set (Ω → Bool), 𝒮 ⊆ setToCantor '' ℋ → 𝒮.Nonempty →
        ∃ x ∈ 𝒮, ∃ U : Set (Ω → Bool), IsOpen U ∧ U ∩ 𝒮 = {x} := by
  rfl

/-- Reformulation of `IsCantorScattered` directly over nonempty subfamilies
$\mathcal{H}' \subseteq \mathcal{H}$. -/
theorem isCantorScattered_iff_subfamily {ℋ : Set (Set Ω)} :
    IsCantorScattered ℋ ↔
      ∀ ℋ' : Set (Set Ω), ℋ' ⊆ ℋ → ℋ'.Nonempty →
        ∃ H ∈ ℋ', ∃ U : Set (Ω → Bool), IsOpen U ∧
          U ∩ (setToCantor '' ℋ') = {setToCantor H} := by
  rw [isCantorScattered_iff]
  refine ⟨fun h ℋ' hsub hne ↦ ?_, fun h 𝒮 hsub hne ↦ ?_⟩
  · obtain ⟨_, ⟨H, hH, rfl⟩, U, hUo, hUeq⟩ :=
      h (setToCantor '' ℋ') (image_mono hsub) (hne.image setToCantor)
    exact ⟨H, hH, U, hUo, hUeq⟩
  · let ℋ' : Set (Set Ω) := setToCantor ⁻¹' 𝒮
    have himg : setToCantor '' ℋ' = 𝒮 := setToCantor.image_preimage 𝒮
    have hℋ'sub : ℋ' ⊆ ℋ := fun A hA ↦ by
      rcases hsub hA with ⟨B, hB, hBA⟩
      exact setToCantor.injective hBA ▸ hB
    obtain ⟨x₀, hx₀⟩ := hne
    have hℋ'ne : ℋ'.Nonempty := ⟨setToCantor.symm x₀, by
      change setToCantor (setToCantor.symm x₀) ∈ 𝒮
      rwa [setToCantor.apply_symm_apply]⟩
    obtain ⟨H, hH, U, hUo, hUeq⟩ := h ℋ' hℋ'sub hℋ'ne
    exact ⟨setToCantor H, hH, U, hUo, himg ▸ hUeq⟩

theorem IsCantorScattered.mono {ℋ₁ ℋ₂ : Set (Set Ω)} (h : IsCantorScattered ℋ₂)
    (hsub : ℋ₁ ⊆ ℋ₂) : IsCantorScattered ℋ₁ :=
  fun 𝒮 h𝒮 hne ↦ h 𝒮 (h𝒮.trans (image_mono hsub)) hne

private theorem not_isCantorScattered_of_infinite_subsets {ℋ : Set (Set Ω)} {A : Set Ω}
    (hA : A.Infinite) (hsub : {E : Set Ω | E ⊆ A ∧ E.Finite} ⊆ ℋ) :
    ¬ IsCantorScattered ℋ := by
  intro hscat
  let ℋ' : Set (Set Ω) := {E : Set Ω | E ⊆ A ∧ E.Finite}
  obtain ⟨E, ⟨hEA, hEfin⟩, U, hUo, hUeq⟩ :=
    isCantorScattered_iff_subfamily.mp hscat ℋ' hsub ⟨∅, empty_subset A, finite_empty⟩
  have hEU : setToCantor E ∈ U ∩ (setToCantor '' ℋ') := by
    rw [hUeq]; exact mem_singleton _
  have hnhds : U ∈ 𝓝 (setToCantor E) := hUo.mem_nhds hEU.1
  rw [nhds_pi, Filter.mem_pi'] at hnhds
  obtain ⟨I, t, ht, hIt⟩ := hnhds
  obtain ⟨a, haA, ha_not⟩ := (hA.sdiff (hEfin.union I.finite_toSet)).nonempty
  have haE : a ∉ E := fun h ↦ ha_not (Or.inl h)
  have haI : a ∉ (I : Set Ω) := fun h ↦ ha_not (Or.inr h)
  let E' : Set Ω := insert a E
  have hE'mem : E' ∈ ℋ' := ⟨insert_subset haA hEA, hEfin.insert a⟩
  have hE'U : setToCantor E' ∈ U := hIt fun k hkI ↦ by
    have hka : k ≠ a := fun h ↦ haI (h ▸ hkI)
    have heq : setToCantor E' k = setToCantor E k :=
      Bool.eq_iff_iff.mpr ((setToCantor_apply_eq_true_iff E' k).trans
        ((mem_insert_iff.trans (or_iff_right hka)).trans
          (setToCantor_apply_eq_true_iff E k).symm))
    rw [heq]; exact mem_of_mem_nhds (ht k)
  have hE'in : setToCantor E' ∈ ({setToCantor E} : Set (Ω → Bool)) := by
    rw [← hUeq]; exact ⟨hE'U, mem_image_of_mem setToCantor hE'mem⟩
  have hE'eq : E' = E := setToCantor.injective (mem_singleton_iff.mp hE'in)
  exact haE (hE'eq ▸ mem_insert a E)

/-- For $\mathcal{F} \in \mathrm{FHC}(\Omega)$, $\mathcal{F}$ is compact iff $\mathcal{F}$ is
scattered in $2^\Omega$. -/
theorem isCantorCompact_iff_isCantorScattered {ℱ : Set (Set Ω)} [hℱ : IsFHC ℱ] :
    IsCantorCompact ℱ ↔ IsCantorScattered ℱ := by
  refine ⟨fun hcomp ↦ isCantorScattered_iff_subfamily.mpr fun ℋ hℋsub ⟨H₀, hH₀⟩ ↦ ?_,
    fun hscat ↦ ?_⟩
  · have hex_max : ∃ M ∈ maxSubsets ℋ, H₀ ⊆ M := by
      by_contra hno
      push Not at hno
      have hstep : ∀ A : {B // B ∈ ℋ ∧ H₀ ⊆ B},
          ∃ B : {B // B ∈ ℋ ∧ H₀ ⊆ B}, A.1 ⊂ B.1 := by
        intro ⟨A, hAℋ, hH₀A⟩
        have hnot_max : A ∉ maxSubsets ℋ := fun hmax ↦ hno A hmax hH₀A
        rw [mem_maxSubsets_iff] at hnot_max
        push Not at hnot_max
        obtain ⟨B, hBℋ, hAB, hBA⟩ := hnot_max hAℋ
        exact ⟨⟨B, hBℋ, hH₀A.trans hAB⟩, ssubset_iff_subset_ne.mpr ⟨hAB, hBA.symm⟩⟩
      choose next hnext using hstep
      let c : ℕ → {B // B ∈ ℋ ∧ H₀ ⊆ B} :=
        fun n ↦ Nat.rec ⟨H₀, hH₀, Subset.rfl⟩ (fun _ prev ↦ next prev) n
      exact (isCantorCompact_iff_not_exists_strictMono.mp hcomp)
        ⟨fun n ↦ (c n).1, strictMono_nat_of_lt_succ fun n ↦ hnext (c n),
          fun n ↦ hℋsub (c n).2.1⟩
    obtain ⟨M, hMmax, -⟩ := hex_max
    obtain ⟨hMℋ, hM_max⟩ := mem_maxSubsets_iff.mp hMmax
    have hMfin : M.Finite := hℱ.finite (hℋsub hMℋ)
    let U : Set (Ω → Bool) := ⋂ k ∈ M, (fun x : Ω → Bool ↦ x k) ⁻¹' {true}
    have hUo : IsOpen U := hMfin.isOpen_biInter fun k _ ↦
      (isOpen_discrete ({true} : Set Bool)).preimage (continuous_apply k)
    refine ⟨M, hMℋ, U, hUo, Subset.antisymm ?_ ?_⟩
    · rintro _ ⟨hxU, B, hBℋ, rfl⟩
      have hMB : M ⊆ B := fun k hkM ↦
        (setToCantor_apply_eq_true_iff B k).mp (mem_iInter₂.mp hxU k hkM)
      rw [hM_max B hBℋ hMB]
      exact mem_singleton (setToCantor M)
    · rw [singleton_subset_iff]
      exact ⟨mem_iInter₂.mpr fun k hkM ↦ (setToCantor_apply_eq_true_iff M k).mpr hkM,
        mem_image_of_mem setToCantor hMℋ⟩
  · rw [isCantorCompact_iff_cantorClosure_subset_finiteSubsets]
    intro A hA
    rw [mem_finiteSubsets_iff]
    by_contra hA_inf
    exact not_isCantorScattered_of_infinite_subsets hA_inf
      (fun E ⟨hEA, hEfin⟩ ↦ (mem_cantorClosure_iff_forall_finite_subset.mp hA) E hEA hEfin) hscat

/-- For $\mathcal{F} \in \mathrm{FHC}(\Omega)$, $\mathcal{F}$ is compact iff its closure
$\overline{\mathcal{F}}$ is scattered in $2^\Omega$. -/
theorem isCantorCompact_iff_isCantorScattered_cantorClosure {ℱ : Set (Set Ω)} [IsFHC ℱ] :
    IsCantorCompact ℱ ↔ IsCantorScattered (cantorClosure ℱ) := by
  refine ⟨fun hcomp ↦ ?_, fun hscat ↦ ?_⟩
  · rw [isCantorCompact_iff_cantorClosure_eq.mp hcomp]
    exact isCantorCompact_iff_isCantorScattered.mp hcomp
  · rw [isCantorCompact_iff_cantorClosure_subset_finiteSubsets]
    intro A hA
    rw [mem_finiteSubsets_iff]
    by_contra hA_inf
    exact not_isCantorScattered_of_infinite_subsets hA_inf
      (fun E ⟨hEA, hEfin⟩ ↦ subset_cantorClosure ℱ
        ((mem_cantorClosure_iff_forall_finite_subset.mp hA) E hEA hEfin)) hscat

/-- Combined scatteredness characterization of compactness for
$\mathcal{F} \in \mathrm{FHC}(\Omega)$: $\mathcal{F}$ is compact iff $\mathcal{F}$ is scattered
iff $\overline{\mathcal{F}}$ is scattered. -/
theorem scattered_fact {ℱ : Set (Set Ω)} [IsFHC ℱ] :
    (IsCantorCompact ℱ ↔ IsCantorScattered ℱ) ∧
      (IsCantorCompact ℱ ↔ IsCantorScattered (cantorClosure ℱ)) :=
  ⟨isCantorCompact_iff_isCantorScattered, isCantorCompact_iff_isCantorScattered_cantorClosure⟩

end ScatteredFact

end Papers.arxiv_2404_01733
