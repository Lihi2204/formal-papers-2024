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

public import PaperLib.Analysis.NormedSpace.BanachProperties
public import PaperLib.Analysis.UnconditionalBasisRigidity.ReflexivityBasis
public import PaperLib.SetTheory.Descriptive.TailZeroOne
public import Papers.arxiv_2404_01733.Basic
public import Papers.arxiv_2404_01733.ExtremeDual
public import Papers.arxiv_2404_01733.Families
import Mathlib.Analysis.PSeries
import Mathlib.Data.Nat.Nth
import TauCeti.Analysis.Normed.Module.Bases.Dual.Basic

/-!
# $\mathcal{F}$-Ideals, Theorem 1.1, and Remark 2.2

This module formalizes Section 1's flagship characterization of compact generating families
(`\label{noell1}`, `ZOO-fin.tex:175–188`) and Section 2's shrinking-basis duality remark
(`ZOO-fin.tex:282–283`) of *The zoo of combinatorial Banach spaces* (`arXiv:2404.01733`) under
standard Lean axioms:

1. **$\mathcal{F}$-ideals $\mathcal{I}_{\mathcal{F}, \tau}$ (`ZOO-fin.tex:175–177`)**: for a
   positive weight sequence $\tau : \Omega \to (0, \infty)$, `fIdeal ℱ τ` is a Boolean ideal
   covering $\Omega$ (`empty_mem_fIdeal`, `subset_mem_fIdeal`, `union_mem_fIdeal`,
   `finite_mem_fIdeal`), together with triviality (`IsTrivialIdeal`) and $F_\sigma$ complexity
   (`IsCantorFSigma`).
2. **Theorem 1.1 (`\label{noell1}`, `ZOO-fin.tex:180–188`)**: for any hereditary family
   $\mathcal{F} \subseteq [\mathbb{N}]^{<\infty}$ covering $\mathbb{N}$, the following are
   equivalent (`tfae_noell1`):
   - `(i)` $\mathcal{F}$ is compact in $\mathcal{P}(\mathbb{N})$ (`IsCantorCompact ℱ`);
   - `(ii)` $X_{\mathcal{F}}$ does not contain $\ell_1$
     (`¬ NormedSpace.ContainsCopy ℝ ℓ^1(ℕ, ℝ) (CombSpace ℱ)`);
   - `(iii)` $X_{\mathcal{F}}$ is $c_0$-saturated
     (`NormedSpace.IsSaturatedBy ℝ C₀(ℕ, ℝ) (CombSpace ℱ)`);
   - `(iv)` non-trivial $\mathcal{F}$-ideals are not $F_\sigma$
     (`∀ τ : ℕ → ℝ, (∀ n, 0 < τ n) →
       ¬ IsTrivialIdeal (fIdeal ℱ τ) → ¬ IsCantorFSigma (fIdeal ℱ τ)`).
3. **Remark 2.2 (`ZOO-fin.tex:282–283`)**: weak$^*$ convergence of
   $\sum_{n=0}^\infty f(e_n) e_n^*$ for all $\mathcal{F} \in \mathrm{FHC}$, and equivalence of
   compactness of $\mathcal{F}$, shrinkingness of $(e_n)$, and norm convergence of
   $\sum_{n=0}^\infty f(e_n) e_n^*$ in $X_{\mathcal{F}}^*$ for every $f \in X_{\mathcal{F}}^*$.

## Main declarations

- `Papers.arxiv_2404_01733.fIdeal`, `Papers.arxiv_2404_01733.IsTrivialIdeal`,
  `Papers.arxiv_2404_01733.IsCantorFSigma`
- `Papers.arxiv_2404_01733.isSaturatedBy_zeroAtInfty_of_isCantorCompact`,
  `Papers.arxiv_2404_01733.containsCopy_lp_one_of_not_isCantorCompact`,
  `Papers.arxiv_2404_01733.exists_nontrivial_fSigma_fIdeal_of_not_isCantorCompact`,
  `Papers.arxiv_2404_01733.not_isCantorFSigma_fIdeal_of_isCantorCompact`,
  `Papers.arxiv_2404_01733.tfae_noell1`
- `Papers.arxiv_2404_01733.tendsto_toWeakDual_sum_dualToSeq`,
  `Papers.arxiv_2404_01733.isCantorCompact_iff_isShrinking_basis`,
  `Papers.arxiv_2404_01733.isShrinking_basis_iff_tendsto_sum_dualToSeq`

## Source correspondence

- `ZOO-fin.tex`, lines 174–188 and 280–284 (`arXiv:2404.01733`).

## Formalization Notes

None in this module's scope.
-/

public section

noncomputable section

namespace Papers.arxiv_2404_01733

open Filter Function PaperLib Set Topology
open scoped BigOperators ENNReal NNReal lp ZeroAtInfty

/-! ### 1. $\mathcal{F}$-ideals $\mathcal{I}_{\mathcal{F}, \tau}$ (`ZOO-fin.tex:175–177`) -/

section FIdeals

variable {Ω : Type*}

/-- The $\mathcal{F}$-ideal $\mathcal{I}_{\mathcal{F}, \tau} =
\{A \subseteq \Omega : P_A(\tau) \in X_{\mathcal{F}}\}$ associated with a family
$\mathcal{F} \subseteq \mathcal{P}(\Omega)$ and weight $\tau : \Omega \to \mathbb{R}$
(`ZOO-fin.tex:175`). -/
def fIdeal (ℱ : Set (Set Ω)) (τ : Ω → ℝ) : Set (Set Ω) :=
  {A : Set Ω | IsExhMem ℱ (coordProj A τ)}

theorem fIdeal_def (ℱ : Set (Set Ω)) (τ : Ω → ℝ) :
    fIdeal ℱ τ = {A : Set Ω | IsExhMem ℱ (coordProj A τ)} := by rfl

@[simp]
theorem mem_fIdeal_iff {ℱ : Set (Set Ω)} {τ : Ω → ℝ} {A : Set Ω} :
    A ∈ fIdeal ℱ τ ↔ IsExhMem ℱ (coordProj A τ) := Iff.rfl

theorem empty_mem_fIdeal (ℱ : Set (Set Ω)) (τ : Ω → ℝ) : ∅ ∈ fIdeal ℱ τ := by
  rw [mem_fIdeal_iff, coordProj_empty]
  exact isExhMem_of_finSupp ℱ ∅ 0 (by simp)

theorem subset_mem_fIdeal {ℱ : Set (Set Ω)} {τ : Ω → ℝ} {A B : Set Ω}
    (hAB : A ⊆ B) (hB : B ∈ fIdeal ℱ τ) : A ∈ fIdeal ℱ τ := by
  refine isExhMem_iff_forall_pos.mpr fun ε hε ↦ ?_
  obtain ⟨E, hE⟩ := isExhMem_iff_forall_pos.mp hB ε hε
  refine ⟨E, (combENorm_mono_pointwise ℱ fun k ↦ ?_).trans_lt hE⟩
  by_cases hkE : k ∈ (E : Set Ω)ᶜ
  · rw [coordProj_apply_of_mem hkE, coordProj_apply_of_mem hkE]
    by_cases hkA : k ∈ A
    · rw [coordProj_apply_of_mem hkA, coordProj_apply_of_mem (hAB hkA)]
    · rw [coordProj_apply_of_notMem hkA, abs_zero]; exact abs_nonneg _
  · simp [coordProj_apply_of_notMem hkE]

theorem union_mem_fIdeal {ℱ : Set (Set Ω)} {τ : Ω → ℝ} {A B : Set Ω}
    (hA : A ∈ fIdeal ℱ τ) (hB : B ∈ fIdeal ℱ τ) : A ∪ B ∈ fIdeal ℱ τ := by
  have hdisj : Disjoint A (B \ A) := disjoint_sdiff_self_right
  have hB' : B \ A ∈ fIdeal ℱ τ := subset_mem_fIdeal sdiff_subset hB
  have heq : coordProj (A ∪ B) τ = coordProj A τ + coordProj (B \ A) τ := by
    rw [← union_sdiff_self, coordProj_union_disjoint hdisj]
  rw [mem_fIdeal_iff, heq]
  exact IsExhMem.add hA hB'

theorem finite_mem_fIdeal (ℱ : Set (Set Ω)) (τ : Ω → ℝ) {A : Set Ω}
    (hA : A.Finite) : A ∈ fIdeal ℱ τ :=
  isExhMem_of_finSupp ℱ hA.toFinset (coordProj A τ) fun k hk ↦
    coordProj_apply_of_notMem (by simpa using hk)

theorem singleton_mem_fIdeal (ℱ : Set (Set Ω)) (τ : Ω → ℝ) (k : Ω) :
    {k} ∈ fIdeal ℱ τ :=
  finite_mem_fIdeal ℱ τ (finite_singleton k)

instance instIsCoverFIdeal (ℱ : Set (Set Ω)) (τ : Ω → ℝ) :
    IsCover (fIdeal ℱ τ) where
  covers k := ⟨{k}, singleton_mem_fIdeal ℱ τ k, mem_singleton k⟩

instance instIsHereditaryFIdeal (ℱ : Set (Set Ω)) (τ : Ω → ℝ) :
    IsHereditary (fIdeal ℱ τ) where
  subset_mem {_ _} hAB hB := subset_mem_fIdeal hAB hB

/-- An ideal $\mathcal{I} \subseteq \mathcal{P}(\Omega)$ is **trivial** (in the sense of Boolean
ideals containing $[\Omega]^{<\infty}$, cf. `BNF20` Section 2) if there exists $X \subseteq \Omega$
such that $\mathcal{I} = \{B \subseteq \Omega : B \cap X \text{ is finite}\}$. In particular,
$\mathcal{P}(\Omega)$ ($X = \emptyset$) and $[\Omega]^{<\infty}$ ($X = \Omega$) are trivial. -/
def IsTrivialIdeal (ℐ : Set (Set Ω)) : Prop :=
  ∃ X : Set Ω, ℐ = {B : Set Ω | (B ∩ X).Finite}

theorem isTrivialIdeal_def (ℐ : Set (Set Ω)) :
    IsTrivialIdeal ℐ = ∃ X : Set Ω, ℐ = {B : Set Ω | (B ∩ X).Finite} := by rfl

theorem isTrivialIdeal_univ : IsTrivialIdeal (univ : Set (Set Ω)) :=
  ⟨∅, by ext B; simp⟩

theorem isTrivialIdeal_finiteSubsets : IsTrivialIdeal (finiteSubsets Ω) :=
  ⟨univ, by ext B; simp [mem_finiteSubsets_iff]⟩

/-- A family $\mathcal{H} \subseteq \mathcal{P}(\Omega)$ is **$F_\sigma$** in the Cantor space
$\mathcal{P}(\Omega) \simeq 2^\Omega$ if its `setToCantor` image is $\boldsymbol{\Sigma}^0_2$. -/
def IsCantorFSigma (ℋ : Set (Set Ω)) : Prop :=
  Descriptive.IsBoldfaceSigma0 2 (setToCantor '' ℋ)

theorem isCantorFSigma_def (ℋ : Set (Set Ω)) :
    IsCantorFSigma ℋ = Descriptive.IsBoldfaceSigma0 2 (setToCantor '' ℋ) := by rfl

theorem isCantorFSigma_iff_exists_cantorClosed {ℋ : Set (Set Ω)} :
    IsCantorFSigma ℋ ↔ ∃ C : ℕ → Set (Set Ω), (∀ n, IsCantorClosed (C n)) ∧ ℋ = ⋃ n, C n := by
  rw [IsCantorFSigma, Descriptive.isBoldfaceSigma0_two_iff_exists_isClosed]
  refine ⟨fun ⟨F, hF, hEq⟩ ↦ ⟨fun n ↦ setToCantor.symm '' F n, fun n ↦ ?_, ?_⟩,
    fun ⟨C, hC, hEq⟩ ↦ ⟨fun n ↦ setToCantor '' C n, fun n ↦ isCantorClosed_iff.mp (hC n), ?_⟩⟩
  · rw [isCantorClosed_iff, Equiv.image_symm_image]
    exact hF n
  · apply setToCantor.injective.image_injective
    rw [hEq, image_iUnion]
    ext x
    simp only [mem_iUnion, Equiv.image_symm_image]
  · rw [hEq, image_iUnion]

end FIdeals

/-! ### 2. Theorem 1.1 (`\label{noell1}`, `ZOO-fin.tex:180–188`): `(i) ↔ (ii) ↔ (iii)` -/

section Theorem11Banach

/-- `(i) → (iii)` of Theorem 1.1 (`ZOO-fin.tex:183–185`): if $\mathcal{F} \in \mathrm{FHC}(\Omega)$
on a countable set $\Omega$ is compact, then $X_{\mathcal{F}}$ is $c_0$-saturated. -/
theorem isSaturatedBy_zeroAtInfty_of_isCantorCompact {Ω : Type*} [Countable Ω]
    {ℱ : Set (Set Ω)} [IsFHC ℱ] (hcomp : IsCantorCompact ℱ) :
    NormedSpace.IsSaturatedBy ℝ C₀(ℕ, ℝ) (CombSpace ℱ) := by
  classical
  have hcl_eq : cantorClosure ℱ = ℱ := isCantorCompact_iff_cantorClosure_eq.mp hcomp
  let K := StrongDual.toWeakDual '' WSet ℱ (cantorClosure ℱ)
  let hhomeo := wSetHomeomorphSignedSeqSet ℱ (Subset.rfl : cantorClosure ℱ ⊆ cantorClosure ℱ)
  have hS_count : Countable (signedSeqSet (cantorClosure ℱ)) := by
    have hfin_supp (σ : signedSeqSet (cantorClosure ℱ)) : (Function.support σ.1).Finite := by
      have hmem : Function.support σ.1 ∈ ℱ :=
        (Set.ext_iff.mp hcl_eq _).mp (mem_signedSeqSet_iff.mp σ.2).2
      exact IsFHC.finite hmem
    let enc : signedSeqSet (cantorClosure ℱ) → Finset Ω × Finset Ω := fun σ ↦
      ((hfin_supp σ).toFinset.filter (fun k ↦ σ.1 k = 1),
        (hfin_supp σ).toFinset.filter (fun k ↦ σ.1 k = -1))
    have henc : Injective enc := fun σ₁ σ₂ h ↦ Subtype.ext <| funext fun k ↦ by
      have h₁ : k ∈ (hfin_supp σ₁).toFinset ∧ σ₁.1 k = 1 ↔
          k ∈ (hfin_supp σ₂).toFinset ∧ σ₂.1 k = 1 := by
        simpa [enc] using Finset.ext_iff.mp (Prod.mk.inj h).1 k
      have h₂ : k ∈ (hfin_supp σ₁).toFinset ∧ σ₁.1 k = -1 ↔
          k ∈ (hfin_supp σ₂).toFinset ∧ σ₂.1 k = -1 := by
        simpa [enc] using Finset.ext_iff.mp (Prod.mk.inj h).2 k
      have hvals₁ : σ₁.1 k = -1 ∨ σ₁.1 k = 0 ∨ σ₁.1 k = 1 := by
        simpa using (mem_signedSeqSet_iff.mp σ₁.2).1 k
      have hvals₂ : σ₂.1 k = -1 ∨ σ₂.1 k = 0 ∨ σ₂.1 k = 1 := by
        simpa using (mem_signedSeqSet_iff.mp σ₂.2).1 k
      rcases hvals₁ with am1 | a0 | ap1
      · have hk₁ : k ∈ (hfin_supp σ₁).toFinset :=
          (Finite.mem_toFinset _).mpr (by rw [Function.mem_support, am1]; norm_num)
        rw [am1, (h₂.mp ⟨hk₁, am1⟩).2]
      · by_contra hne
        rcases hvals₂ with bm1 | b0 | bp1
        · have hk₂ : k ∈ (hfin_supp σ₂).toFinset :=
            (Finite.mem_toFinset _).mpr (by rw [Function.mem_support, bm1]; norm_num)
          have := (h₂.mpr ⟨hk₂, bm1⟩).2; linarith
        · exact hne (a0.trans b0.symm)
        · have hk₂ : k ∈ (hfin_supp σ₂).toFinset :=
            (Finite.mem_toFinset _).mpr (by rw [Function.mem_support, bp1]; norm_num)
          have := (h₁.mpr ⟨hk₂, bp1⟩).2; linarith
      · have hk₁ : k ∈ (hfin_supp σ₁).toFinset :=
          (Finite.mem_toFinset _).mpr (by rw [Function.mem_support, ap1]; norm_num)
        rw [ap1, (h₁.mp ⟨hk₁, ap1⟩).2]
    exact henc.countable
  have : Countable K := hhomeo.injective.countable
  have : T2Space K := hhomeo.isEmbedding.t2Space
  have hCK : NormedSpace.IsSaturatedBy ℝ C₀(ℕ, ℝ) C(K, ℝ) :=
    ContinuousMap.isSaturatedBy_zeroAtInfty_of_countable_compact K
  let L := CombSpace.toContinuousMapWSetLI ℱ
  have hrange_cl : IsClosed (LinearMap.range L.toLinearMap : Set C(K, ℝ)) := by
    change IsClosed (Set.range L)
    exact L.isometry.isClosedEmbedding.isClosed_range
  have hrange_sat : NormedSpace.IsSaturatedBy ℝ C₀(ℕ, ℝ) (LinearMap.range L.toLinearMap) :=
    hCK.submodule hrange_cl
  exact (NormedSpace.IsSaturatedBy.congr (ContinuousLinearEquiv.refl ℝ C₀(ℕ, ℝ))
    L.equivRange.toContinuousLinearEquiv.symm).mp hrange_sat

/-- `(iii) → (ii)` of Theorem 1.1 (`ZOO-fin.tex:184–185`): if $X_{\mathcal{F}}$ is $c_0$-saturated,
then $X_{\mathcal{F}}$ contains no isomorphic copy of $\ell_1$. -/
theorem not_containsCopy_lp_one_of_isSaturatedBy_zeroAtInfty {Ω : Type*}
    {ℱ : Set (Set Ω)} [IsFHC ℱ]
    (hsat : NormedSpace.IsSaturatedBy ℝ C₀(ℕ, ℝ) (CombSpace ℱ)) :
    ¬ NormedSpace.ContainsCopy ℝ ℓ^1(ℕ, ℝ) (CombSpace ℱ) :=
  hsat.not_containsCopy_of_zeroAtInfty_lp_one

/-- `¬(i) → ¬(ii)` of Theorem 1.1 (`ZOO-fin.tex:183–184`): if $\mathcal{F} \in \mathrm{FHC}(\Omega)$
is not compact, then $X_{\mathcal{F}}$ contains an isometric (hence isomorphic) copy of $\ell_1$. -/
theorem containsCopy_lp_one_of_not_isCantorCompact {Ω : Type*}
    {ℱ : Set (Set Ω)} [IsFHC ℱ] (hncomp : ¬ IsCantorCompact ℱ) :
    NormedSpace.ContainsCopy ℝ ℓ^1(ℕ, ℝ) (CombSpace ℱ) := by
  classical
  rw [isCantorCompact_iff_cantorClosure_subset_finiteSubsets, Set.not_subset] at hncomp
  obtain ⟨A, hA_cl, hA_not_fin⟩ := hncomp
  have hA_inf : A.Infinite := fun hfin ↦ hA_not_fin (mem_finiteSubsets_iff.mpr hfin)
  have hrest_eq : restrictFamily ℱ A = finiteSubsets A := by
    ext E
    rw [mem_restrictFamily_iff, mem_finiteSubsets_iff]
    refine ⟨fun h ↦ (IsFHC.finite h).of_finite_image Subtype.val_injective.injOn, fun hfin ↦ ?_⟩
    exact (mem_cantorClosure_iff_forall_finite_subset.mp hA_cl) (Subtype.val '' E)
      (by rintro _ ⟨z, _, rfl⟩; exact z.2) (hfin.image Subtype.val)
  have : Infinite A := hA_inf.to_subtype
  let embN : ℕ ↪ A := Infinite.natEmbedding A
  have hex_idx : ∀ z : A, ∃ n : ℕ, z ∈ Set.range embN → embN n = z := fun z ↦ by
    by_cases hz : z ∈ Set.range embN
    · obtain ⟨n, hn⟩ := hz; exact ⟨n, fun _ ↦ hn⟩
    · exact ⟨0, fun h ↦ absurd h hz⟩
  choose idxOf hidxOf using hex_idx
  let mapSeq (y : ℕ → ℝ) : A → ℝ := fun z ↦
    if z ∈ Set.range embN then y (idxOf z) else 0
  have hmapSeq_emb (y : ℕ → ℝ) (n : ℕ) : mapSeq y (embN n) = y n := by
    have hm : embN n ∈ Set.range embN := mem_range_self n
    have hidx : idxOf (embN n) = n := embN.injective (hidxOf (embN n) hm)
    simp only [mapSeq, hm, ↓reduceIte, hidx]
  have hcomb_eq (y : ℕ → ℝ) :
      combENorm (finiteSubsets A) (mapSeq y) = combENorm (finiteSubsets ℕ) y := by
    rw [combENorm_eq_iSup_of_forall_finite (fun _ hF ↦ mem_finiteSubsets_iff.mp hF),
      combENorm_eq_iSup_of_forall_finite (fun _ hF ↦ mem_finiteSubsets_iff.mp hF)]
    refine le_antisymm (iSup₂_le fun F _ ↦ ?_) (iSup₂_le fun S _ ↦ ?_)
    · let F' := F.filter (fun z ↦ z ∈ Set.range embN)
      let S : Finset ℕ := F'.image idxOf
      refine le_iSup₂_of_le S (mem_finiteSubsets_iff.mpr S.finite_toSet)
        (ENNReal.ofReal_le_ofReal ?_)
      have hsum_F : ∑ z ∈ F, |mapSeq y z| = ∑ z ∈ F', |mapSeq y z| := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        by_cases hz : z ∈ Set.range embN
        · simp only [hz, ↓reduceIte]
        · simp only [mapSeq, hz, ↓reduceIte, abs_zero]
      rw [hsum_F, Finset.sum_image (fun z₁ hz₁ z₂ hz₂ h ↦ by
        have h₁ := hidxOf z₁ (Finset.mem_filter.mp hz₁).2
        have h₂ := hidxOf z₂ (Finset.mem_filter.mp hz₂).2
        rw [← h₁, ← h₂, h])]
      refine le_of_eq (Finset.sum_congr rfl fun z hz ↦ ?_)
      have hspec := hidxOf z (Finset.mem_filter.mp hz).2
      nth_rw 1 [← hspec]
      rw [hmapSeq_emb]
    · let F : Finset A := S.image embN
      refine le_iSup₂_of_le F (mem_finiteSubsets_iff.mpr F.finite_toSet)
        (ENNReal.ofReal_le_ofReal ?_)
      rw [Finset.sum_image (fun _ _ _ _ h ↦ embN.injective h)]
      exact le_of_eq (Finset.sum_congr rfl fun n _ ↦ by rw [hmapSeq_emb])
  let embCombLI : CombSpace (finiteSubsets ℕ) →ₗᵢ[ℝ] CombSpace (finiteSubsets A) :=
    { toFun := fun y ↦ ⟨mapSeq y, isExhMem_iff_forall_pos.mpr fun ε hε ↦ by
        obtain ⟨E, hE⟩ := isExhMem_iff_forall_pos.mp y.isExhMem ε hε
        refine ⟨E.image embN, ?_⟩
        have hproj_eq : coordProj ((E.image embN : Finset A) : Set A)ᶜ (mapSeq y) =
            mapSeq (coordProj (E : Set ℕ)ᶜ y) := by
          ext z
          by_cases hz : z ∈ Set.range embN
          · obtain ⟨n, rfl⟩ := hz
            have hmemE : embN n ∈ ((E.image embN : Finset A) : Set A)ᶜ ↔ n ∈ (E : Set ℕ)ᶜ := by
              simp [embN.injective.eq_iff]
            by_cases hnE : n ∈ (E : Set ℕ)ᶜ
            · rw [coordProj_apply_of_mem (hmemE.mpr hnE), hmapSeq_emb, hmapSeq_emb,
                coordProj_apply_of_mem hnE]
            · rw [coordProj_apply_of_notMem (hmemE.not.mpr hnE), hmapSeq_emb,
                coordProj_apply_of_notMem hnE]
          · by_cases hzE : z ∈ ((E.image embN : Finset A) : Set A)ᶜ
            · rw [coordProj_apply_of_mem hzE]; simp only [mapSeq, hz, ↓reduceIte]
            · rw [coordProj_apply_of_notMem hzE]; simp only [mapSeq, hz, ↓reduceIte]
        rw [hproj_eq, hcomb_eq]
        exact hE⟩
      map_add' := fun u v ↦ CombSpace.ext <| funext fun z ↦ by
        by_cases hz : z ∈ Set.range embN
        · obtain ⟨n, rfl⟩ := hz; simp [hmapSeq_emb]
        · simp only [CombSpace.add_apply, mapSeq, hz, ↓reduceIte, add_zero]
      map_smul' := fun c u ↦ CombSpace.ext <| funext fun z ↦ by
        by_cases hz : z ∈ Set.range embN
        · obtain ⟨n, rfl⟩ := hz; simp [hmapSeq_emb]
        · simp only [CombSpace.smul_apply, mapSeq, hz, ↓reduceIte, mul_zero]
      norm_map' := fun y ↦ by
        rw [CombSpace.norm_def, CombSpace.norm_def]
        exact congrArg ENNReal.toReal (hcomb_eq y) }
  let isoRest : CombSpace (finiteSubsets A) ≃ₗᵢ[ℝ] CombSpace (restrictFamily ℱ A) :=
    CombSpace.congrOfCombENormEq fun y ↦ by rw [hrest_eq]
  let totalLI : ℓ^1(ℕ, ℝ) →ₗᵢ[ℝ] CombSpace ℱ :=
    (CombSpace.restrictLI ℱ A).comp (isoRest.toLinearIsometry.comp
      (embCombLI.comp (CombSpace.finiteSubsetsEquivLpOne ℕ).symm.toLinearIsometry))
  exact ⟨totalLI.toContinuousLinearMap, 1, one_pos, fun u ↦ by
    change 1 * ‖u‖ ≤ ‖totalLI u‖
    rw [one_mul, totalLI.norm_map]⟩

end Theorem11Banach

/-! ### 3. Theorem 1.1 (`\label{noell1}`, `ZOO-fin.tex:180–188`): `(i) ↔ (iv)` -/

section Theorem11Ideals

/-- `¬(i) → ¬(iv)` of Theorem 1.1 (`ZOO-fin.tex:183, 186`): if $\mathcal{F} \in
\mathrm{FHC}(\mathbb{N})$
is not compact, there exists a positive weight $\tau : \mathbb{N} \to (0, \infty)$ whose
$\mathcal{F}$-ideal $\mathcal{I}_{\mathcal{F}, \tau}$ is both non-trivial and $F_\sigma$. -/
theorem exists_nontrivial_fSigma_fIdeal_of_not_isCantorCompact
    {ℱ : Set (Set ℕ)} [IsFHC ℱ] (hncomp : ¬ IsCantorCompact ℱ) :
    ∃ τ : ℕ → ℝ, (∀ n, 0 < τ n) ∧ ¬ IsTrivialIdeal (fIdeal ℱ τ) ∧
      IsCantorFSigma (fIdeal ℱ τ) := by
  classical
  rw [isCantorCompact_iff_cantorClosure_subset_finiteSubsets, Set.not_subset] at hncomp
  obtain ⟨A, hA_cl, hA_not_fin⟩ := hncomp
  have hA_inf : A.Infinite := fun hfin ↦ hA_not_fin (mem_finiteSubsets_iff.mpr hfin)
  let a : ℕ → ℕ := Nat.nth (· ∈ A)
  have ha_inf' : (Set.ofPred (· ∈ A)).Infinite := hA_inf
  have ha_mono : StrictMono a := Nat.nth_strictMono ha_inf'
  have ha_mem : ∀ m : ℕ, a m ∈ A := Nat.nth_mem_of_infinite ha_inf'
  have ha_range : Set.range a = A := Nat.range_nth_of_infinite ha_inf'
  have hex_inv_a : ∀ k : ℕ, ∃ m : ℕ, k ∈ Set.range a → a m = k := fun k ↦ by
    by_cases hk : k ∈ Set.range a
    · obtain ⟨m, hm⟩ := hk; exact ⟨m, fun _ ↦ hm⟩
    · exact ⟨0, fun h ↦ absurd h hk⟩
  choose invA hinvA using hex_inv_a
  let τ : ℕ → ℝ := fun k ↦
    if k ∈ Set.range a then 1 / ((invA k : ℝ) + 1) else (1 / 2 : ℝ) ^ (k + 1)
  have hτ_pos : ∀ k, 0 < τ k := fun k ↦ by
    dsimp only [τ]; split_ifs <;> positivity
  have hτ_a (m : ℕ) : τ (a m) = 1 / ((m : ℝ) + 1) := by
    have hm : a m ∈ Set.range a := mem_range_self m
    have hinv : invA (a m) = m := ha_mono.injective (hinvA (a m) hm)
    simp only [τ, hm, ↓reduceIte, hinv]
  have hcompl_mem : Aᶜ ∈ fIdeal ℱ τ := by
    rw [mem_fIdeal_iff, isExhMem_nat_iff_tendsto_Ici]
    have hle (N : ℕ) : combENorm ℱ (coordProj (Ici N) (coordProj Aᶜ τ)) ≤
        ENNReal.ofReal ((1 / 2 : ℝ) ^ N) := by
      rw [combENorm_eq_iSup_of_forall_finite (fun _ hF ↦ IsFHC.finite hF)]
      refine iSup₂_le fun F _ ↦ ENNReal.ofReal_le_ofReal ?_
      calc ∑ k ∈ F, |coordProj (Ici N) (coordProj Aᶜ τ) k|
          ≤ ∑ k ∈ F, if N ≤ k then (1 / 2 : ℝ) ^ (k + 1) else 0 := Finset.sum_le_sum fun k _ ↦ by
            split_ifs with hkN
            · rw [coordProj_apply_of_mem hkN]
              by_cases hkA : k ∈ Aᶜ
              · have hnr : k ∉ Set.range a := by rw [ha_range]; exact hkA
                rw [coordProj_apply_of_mem hkA, abs_of_pos (hτ_pos k)]
                simp only [τ, hnr, ↓reduceIte, le_rfl]
              · rw [coordProj_apply_of_notMem hkA, abs_zero]; positivity
            · rw [coordProj_apply_of_notMem hkN, abs_zero]
        _ ≤ ∑ k ∈ Finset.Ico N (F.sup id + 1), (1 / 2 : ℝ) ^ (k + 1) := by
            rw [← Finset.sum_filter]
            refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ ?_) (fun _ _ _ ↦ by positivity)
            rcases Finset.mem_filter.mp hk with ⟨hkF, hkN⟩
            exact Finset.mem_Ico.mpr ⟨hkN, Nat.lt_succ_of_le (Finset.le_sup (f := id) hkF)⟩
        _ ≤ (1 / 2 : ℝ) ^ N := by
            let K := F.sup id + 1 - N
            have hsum_eq : ∑ k ∈ Finset.Ico N (F.sup id + 1), (1 / 2 : ℝ) ^ (k + 1) =
                (1 / 2 : ℝ) ^ (N + 1) * ∑ j ∈ Finset.range K, (1 / 2 : ℝ) ^ j := by
              by_cases hNK : N ≤ F.sup id + 1
              · rw [Finset.mul_sum, show F.sup id + 1 = N + K by omega,
                  Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                rw [← pow_add, show N + 1 + j = N + j + 1 by omega]
              · have hK0 : K = 0 := by omega
                rw [hK0, Finset.Ico_eq_empty_of_le (by omega)]; simp
            rw [hsum_eq, geom_sum_eq (by norm_num)]
            have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ K := by positivity
            have hring : (1 / 2 : ℝ) ^ (N + 1) * (((1 / 2 : ℝ) ^ K - 1) / (1 / 2 - 1)) =
                (1 / 2 : ℝ) ^ N - (1 / 2 : ℝ) ^ N * (1 / 2 : ℝ) ^ K := by
              rw [pow_succ]; ring
            have hnn2 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ N * (1 / 2 : ℝ) ^ K := by positivity
            rw [hring]; linarith
    have htend : Tendsto (fun N : ℕ ↦ ENNReal.ofReal ((1 / 2 : ℝ) ^ N)) atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend
      (fun _ ↦ zero_le) hle
  have hchar (B : Set ℕ) :
      B ∈ fIdeal ℱ τ ↔ Summable (fun m : ℕ ↦ if a m ∈ B then 1 / ((m : ℝ) + 1) else 0) := by
    have hsplit : B ∈ fIdeal ℱ τ ↔ B ∩ A ∈ fIdeal ℱ τ :=
      ⟨subset_mem_fIdeal inter_subset_left, fun hBA ↦ by
        have hBU : B = (B ∩ A) ∪ (B ∩ Aᶜ) := (inter_union_compl B A).symm
        rw [hBU]
        exact union_mem_fIdeal hBA (subset_mem_fIdeal inter_subset_right hcompl_mem)⟩
    rw [hsplit, mem_fIdeal_iff, isExhMem_nat_iff_tendsto_Ici]
    refine ⟨fun htend ↦ ?_, fun hsum ↦ ?_⟩
    · obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
        (htend.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr one_pos)))
      refine summable_of_sum_le (c := N + 1) (fun _ ↦ by split_ifs <;> positivity) fun s ↦ ?_
      let s₁ := s.filter fun m ↦ a m < N
      let s₂ := s.filter fun m ↦ N ≤ a m
      have hpart : s = s₁ ∪ s₂ := by
        ext m; simp only [s₁, s₂, Finset.mem_union, Finset.mem_filter]
        exact ⟨fun hm ↦ (lt_or_ge (a m) N).imp (fun h ↦ ⟨hm, h⟩) (fun h ↦ ⟨hm, h⟩),
          fun h ↦ h.elim And.left And.left⟩
      have hdisj : Disjoint s₁ s₂ := Finset.disjoint_left.mpr fun m h₁ h₂ ↦ by
        have := (Finset.mem_filter.mp h₁).2; have := (Finset.mem_filter.mp h₂).2; omega
      rw [hpart, Finset.sum_union hdisj]
      have hs₁_le : (∑ m ∈ s₁, if a m ∈ B then 1 / ((m : ℝ) + 1) else 0) ≤ N := by
        calc ∑ m ∈ s₁, (if a m ∈ B then 1 / ((m : ℝ) + 1) else 0)
            ≤ ∑ _m ∈ s₁, (1 : ℝ) := Finset.sum_le_sum fun m _ ↦ by
              split_ifs
              · exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) m]) (by positivity)
              · norm_num
          _ = s₁.card := by simp
          _ ≤ N := by
              have hsub : s₁ ⊆ Finset.range N := fun m hm ↦ Finset.mem_range.mpr <|
                lt_of_le_of_lt (ha_mono.id_le m) (Finset.mem_filter.mp hm).2
              exact_mod_cast (Finset.card_le_card hsub).trans_eq (Finset.card_range N)
      have hs₂_le : (∑ m ∈ s₂, if a m ∈ B then 1 / ((m : ℝ) + 1) else 0) ≤ 1 := by
        let F : Finset ℕ := (s₂.filter fun m ↦ a m ∈ B).image a
        have hF_sub_A : (F : Set ℕ) ⊆ A := by
          intro k hk
          rcases Finset.mem_image.mp hk with ⟨m, -, rfl⟩
          exact ha_mem m
        have hF_mem : (F : Set ℕ) ∈ ℱ :=
          (mem_cantorClosure_iff_forall_finite_subset.mp hA_cl) (F : Set ℕ) hF_sub_A F.finite_toSet
        have hsum_eq : (∑ m ∈ s₂, if a m ∈ B then 1 / ((m : ℝ) + 1) else 0) =
            ∑ k ∈ F, |coordProj (Ici N) (coordProj (B ∩ A) τ) k| := by
          rw [← Finset.sum_filter, Finset.sum_image (fun _ _ _ _ h ↦ ha_mono.injective h)]
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          rcases Finset.mem_filter.mp hm with ⟨hms₂, hmB⟩
          have hmN : N ≤ a m := (Finset.mem_filter.mp hms₂).2
          have hmBA : a m ∈ B ∩ A := ⟨hmB, ha_mem m⟩
          rw [coordProj_apply_of_mem hmN, coordProj_apply_of_mem hmBA,
            abs_of_pos (hτ_pos _), hτ_a]
        have hle_enorm : ENNReal.ofReal (∑ k ∈ F, |coordProj (Ici N) (coordProj (B ∩ A) τ) k|) ≤
            combENorm ℱ (coordProj (Ici N) (coordProj (B ∩ A) τ)) := by
          rw [combENorm_eq_iSup_of_forall_finite (fun _ hH ↦ IsFHC.finite hH)]
          exact le_iSup₂_of_le F hF_mem le_rfl
        have hlt := hle_enorm.trans_lt (hN N le_rfl)
        rw [← hsum_eq, ENNReal.ofReal_lt_ofReal_iff one_pos] at hlt
        exact hlt.le
      linarith
    · have htend_tail : Tendsto (fun M : ℕ ↦ ∑' m : ℕ,
          if M ≤ m then (if a m ∈ B then 1 / ((m : ℝ) + 1) else 0) else 0) atTop (𝓝 0) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        have hh := hsum.hasSum
        rw [HasSum, SummationFilter.unconditional_filter, Metric.tendsto_atTop] at hh
        obtain ⟨E, hE⟩ := hh (ε / 2) (half_pos hε)
        refine ⟨E.sup id + 1, fun M hM ↦ ?_⟩
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun m ↦ by split_ifs <;> positivity)]
        have hle_half : (∑' m : ℕ,
            if M ≤ m then (if a m ∈ B then 1 / ((m : ℝ) + 1) else 0) else 0) ≤ ε / 2 := by
          refine Real.tsum_le_of_sum_le (fun m ↦ by split_ifs <;> positivity) fun T ↦ ?_
          let T' := T.filter (fun m ↦ M ≤ m)
          have hdisj_ET : Disjoint E T' := Finset.disjoint_left.mpr fun m hmE hmT ↦ by
            have hle_E : m ≤ E.sup id := Finset.le_sup (f := id) hmE
            have := (Finset.mem_filter.mp hmT).2
            omega
          have hdist := hE (E ∪ T') Finset.subset_union_left
          have hdistE := hE E Subset.rfl
          rw [Real.dist_eq] at hdist hdistE
          have hnonneg_tail : ∑ m ∈ E, (if a m ∈ B then 1 / ((m : ℝ) + 1) else 0) ≤
              ∑' m, (if a m ∈ B then 1 / ((m : ℝ) + 1) else 0) :=
            hsum.sum_le_tsum E (fun _ _ ↦ by split_ifs <;> positivity)
          have hnonneg_UT : ∑ m ∈ E ∪ T', (if a m ∈ B then 1 / ((m : ℝ) + 1) else 0) ≤
              ∑' m, (if a m ∈ B then 1 / ((m : ℝ) + 1) else 0) :=
            hsum.sum_le_tsum (E ∪ T') (fun _ _ ↦ by split_ifs <;> positivity)
          rw [abs_of_nonpos (by linarith), Finset.sum_union hdisj_ET] at hdist
          rw [Finset.sum_union hdisj_ET] at hnonneg_UT
          rw [abs_of_nonpos (by linarith)] at hdistE
          have hT_eq : (∑ m ∈ T, if M ≤ m then (if a m ∈ B then 1 / ((m : ℝ) + 1) else 0) else 0) =
              ∑ m ∈ T', (if a m ∈ B then 1 / ((m : ℝ) + 1) else 0) := by
            simp [T', Finset.sum_filter]
          rw [hT_eq]; linarith
        linarith
      have hle_tail (N : ℕ) : combENorm ℱ (coordProj (Ici N) (coordProj (B ∩ A) τ)) ≤
          ENNReal.ofReal (∑' m : ℕ,
            if N ≤ a m then (if a m ∈ B then 1 / ((m : ℝ) + 1) else 0) else 0) := by
        rw [combENorm_eq_iSup_of_forall_finite (fun _ hH ↦ IsFHC.finite hH)]
        refine iSup₂_le fun F _ ↦ ENNReal.ofReal_le_ofReal ?_
        let G := F.filter (fun k ↦ N ≤ k ∧ k ∈ B ∩ A)
        have hsum_F : (∑ k ∈ F, |coordProj (Ici N) (coordProj (B ∩ A) τ) k|) =
            ∑ k ∈ G, τ k := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          by_cases hkN : N ≤ k
          · by_cases hkBA : k ∈ B ∩ A
            · simp [hkN, hkBA, abs_of_pos (hτ_pos k)]
            · simp [hkN, hkBA, coordProj_apply_of_notMem]
          · simp [hkN, coordProj_apply_of_notMem]
        rw [hsum_F]
        let S : Finset ℕ := G.image invA
        have hGS : G = S.image a := by
          ext k
          simp only [S, Finset.mem_image]
          refine ⟨fun hkG ↦ ⟨invA k, ⟨k, hkG, rfl⟩, ?_⟩, ?_⟩
          · exact hinvA k (ha_range.symm ▸ (Finset.mem_filter.mp hkG).2.2.2)
          · rintro ⟨m, ⟨j, hjG, rfl⟩, rfl⟩
            rwa [hinvA j (ha_range.symm ▸ (Finset.mem_filter.mp hjG).2.2.2)]
        have hS : ∀ m ∈ S, N ≤ a m ∧ a m ∈ B := by
          intro m hm
          rcases Finset.mem_image.mp hm with ⟨k, hkG, rfl⟩
          have hspec := hinvA k (ha_range.symm ▸ (Finset.mem_filter.mp hkG).2.2.2)
          rcases Finset.mem_filter.mp hkG with ⟨_, hkN, hkB, _⟩
          exact ⟨hspec.symm ▸ hkN, hspec.symm ▸ hkB⟩
        rw [hGS, Finset.sum_image (fun _ _ _ _ h ↦ ha_mono.injective h)]
        have hsum_term : Summable (fun m : ℕ ↦
            if N ≤ a m then (if a m ∈ B then 1 / ((m : ℝ) + 1) else 0) else 0) :=
          Summable.of_nonneg_of_le (fun m ↦ by split_ifs <;> positivity)
            (fun m ↦ by
              by_cases hmN : N ≤ a m
              · simp [hmN]
              · simp only [hmN, ↓reduceIte]; split_ifs <;> positivity) hsum
        refine (Finset.sum_le_sum fun m hm ↦ ?_).trans
          (hsum_term.sum_le_tsum S fun _ _ ↦ by split_ifs <;> positivity)
        rcases hS m hm with ⟨hmN, hmB⟩
        rw [hτ_a]; simp [hmN, hmB]
      rw [ENNReal.tendsto_nhds_zero]
      intro ε hε
      by_cases htop : ε = ⊤
      · subst htop
        exact Filter.Eventually.of_forall fun N ↦ (hle_tail N).trans ENNReal.ofReal_lt_top.le
      have hpos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' htop
      obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (htend_tail.eventually (Iic_mem_nhds hpos))
      let N₀ := (Finset.range M).sup a + 1
      filter_upwards [eventually_ge_atTop N₀] with N hN
      have htsum_le : (∑' m : ℕ,
          if N ≤ a m then (if a m ∈ B then 1 / ((m : ℝ) + 1) else 0) else 0) ≤ ε.toReal := by
        have hsub_sum : ∀ m : ℕ,
            (if N ≤ a m then (if a m ∈ B then 1 / ((m : ℝ) + 1) else 0) else 0) ≤
            (if M ≤ m then (if a m ∈ B then 1 / ((m : ℝ) + 1) else 0) else 0) := fun m ↦ by
          by_cases hmM : M ≤ m
          · by_cases hmN : N ≤ a m
            · simp [hmM, hmN]
            · simp only [hmN, hmM, ↓reduceIte]; split_ifs <;> positivity
          · have ham : a m < N₀ := Nat.lt_succ_of_le (Finset.le_sup (f := a)
              (Finset.mem_range.mpr (not_le.mp hmM)))
            have hnotN : ¬ N ≤ a m := by omega
            simp [hnotN, hmM]
        have hs1 : Summable (fun m : ℕ ↦
            if N ≤ a m then (if a m ∈ B then 1 / ((m : ℝ) + 1) else 0) else 0) :=
          Summable.of_nonneg_of_le (fun m ↦ by split_ifs <;> positivity)
            (fun m ↦ by
              by_cases hmN : N ≤ a m
              · simp [hmN]
              · simp only [hmN, ↓reduceIte]; split_ifs <;> positivity) hsum
        have hs2 : Summable (fun m : ℕ ↦
            if M ≤ m then (if a m ∈ B then 1 / ((m : ℝ) + 1) else 0) else 0) :=
          Summable.of_nonneg_of_le (fun m ↦ by split_ifs <;> positivity)
            (fun m ↦ by
              by_cases hmM : M ≤ m
              · simp [hmM]
              · simp only [hmM, ↓reduceIte]; split_ifs <;> positivity) hsum
        exact (hs1.tsum_le_tsum hsub_sum hs2).trans (mem_Iic.mp (hM M le_rfl))
      exact (hle_tail N).trans ((ENNReal.ofReal_le_ofReal htsum_le).trans_eq
        (ENNReal.ofReal_toReal htop))
  refine ⟨τ, hτ_pos, ?_, ?_⟩
  · rintro ⟨X, hX⟩
    have hA_not_mem : A ∉ fIdeal ℱ τ := by
      rw [hchar]
      simp only [ha_mem, ↓reduceIte]
      intro hs
      have hs' : Summable (fun n : ℕ ↦ (n : ℝ)⁻¹) := by
        rw [← summable_nat_add_iff 1]
        simpa [one_div] using hs
      exact Real.not_summable_natCast_inv hs'
    have hAX_inf : (A ∩ X).Infinite := fun hfin ↦ hA_not_mem (by rw [hX]; exact hfin)
    have haX_inf : (Set.ofPred (fun m : ℕ ↦ a m ∈ X)).Infinite := by
      have himg : a '' {m : ℕ | a m ∈ X} = A ∩ X := by
        ext k; simp only [mem_image, mem_inter_iff]
        refine ⟨?_, fun ⟨hkA, hkX⟩ ↦ ?_⟩
        · rintro ⟨m, hmX, rfl⟩
          exact ⟨ha_mem m, hmX⟩
        · obtain ⟨m, hm⟩ := ha_range.symm ▸ hkA
          subst hm
          exact ⟨m, hkX, rfl⟩
      exact Infinite.of_image a (himg.symm ▸ hAX_inf)
    let b : ℕ → ℕ := fun j ↦ Nat.nth (fun m ↦ a m ∈ X) (2 ^ j)
    have hb_mono : StrictMono b := fun i j hij ↦
      Nat.nth_strictMono haX_inf (Nat.pow_lt_pow_right one_lt_two hij)
    have hb_memX : ∀ j, a (b j) ∈ X := fun j ↦ Nat.nth_mem_of_infinite haX_inf (2 ^ j)
    have hb_ge : ∀ j, 2 ^ j ≤ b j := fun j ↦ (Nat.nth_strictMono haX_inf).id_le (2 ^ j)
    let B : Set ℕ := Set.range (fun j ↦ a (b j))
    have hB_inf : (B ∩ X).Infinite := by
      have hBX : B ∩ X = B := inter_eq_left.mpr (by rintro _ ⟨j, rfl⟩; exact hb_memX j)
      rw [hBX]
      exact Set.infinite_range_of_injective (ha_mono.injective.comp hb_mono.injective)
    have hB_mem : B ∈ fIdeal ℱ τ := by
      rw [hchar]
      have hex_ib : ∀ m : ℕ, ∃ j : ℕ, m ∈ Set.range b → b j = m := fun m ↦ by
        by_cases hm : m ∈ Set.range b
        · obtain ⟨j, hj⟩ := hm; exact ⟨j, fun _ ↦ hj⟩
        · exact ⟨0, fun h ↦ absurd h hm⟩
      choose invB hinvB using hex_ib
      refine summable_of_sum_le (c := 2) (fun _ ↦ by split_ifs <;> positivity) fun s ↦ ?_
      let s' := s.filter (fun m ↦ a m ∈ B)
      have hsum_s : (∑ m ∈ s, if a m ∈ B then 1 / ((m : ℝ) + 1) else 0) =
          ∑ m ∈ s', 1 / ((m : ℝ) + 1) := by simp [s', Finset.sum_filter]
      rw [hsum_s]
      let J' : Finset ℕ := s'.image invB
      have hs'_eq : s' = J'.image b := by
        ext m; simp only [J', Finset.mem_image]
        refine ⟨fun hm ↦ ?_, ?_⟩
        · rcases (Finset.mem_filter.mp hm).2 with ⟨j, hj⟩
          have hmb : m ∈ Set.range b := ⟨j, ha_mono.injective hj⟩
          exact ⟨invB m, ⟨m, hm, rfl⟩, hinvB m hmb⟩
        · rintro ⟨j, ⟨m₀, hm₀, rfl⟩, rfl⟩
          rcases (Finset.mem_filter.mp hm₀).2 with ⟨j₀, hj₀⟩
          rwa [hinvB m₀ ⟨j₀, ha_mono.injective hj₀⟩]
      rw [hs'_eq, Finset.sum_image (fun _ _ _ _ h ↦ hb_mono.injective h)]
      calc ∑ j ∈ J', 1 / ((b j : ℝ) + 1)
          ≤ ∑ j ∈ J', (1 / 2 : ℝ) ^ j := Finset.sum_le_sum fun j _ ↦ by
            rw [one_div_pow]
            refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
            have := hb_ge j
            exact_mod_cast (show 2 ^ j ≤ b j + 1 by omega)
        _ ≤ ∑ j ∈ Finset.range (J'.sup id + 1), (1 / 2 : ℝ) ^ j :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (fun j hj ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hj)))
              (fun _ _ _ ↦ by positivity)
        _ ≤ 2 := by
            let R := J'.sup id + 1
            rw [geom_sum_eq (by norm_num)]
            have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ R := by positivity
            have hring : ((1 / 2 : ℝ) ^ R - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ R := by ring
            rw [hring]; linarith
    rw [hX] at hB_mem
    exact hB_inf hB_mem
  · rw [isCantorFSigma_iff_exists_cantorClosed]
    let C : ℕ → Set (Set ℕ) := fun K ↦
      {B : Set ℕ | ∀ M : ℕ, (∑ m ∈ Finset.range M, if a m ∈ B then 1 / ((m : ℝ) + 1) else 0) ≤ K}
    refine ⟨C, fun K ↦ ?_, ?_⟩
    · rw [isCantorClosed_iff]
      have heq : setToCantor '' C K = ⋂ M : ℕ,
          {x : ℕ → Bool | (∑ m ∈ Finset.range M,
            if x (a m) = true then 1 / ((m : ℝ) + 1) else 0) ≤ K} := by
        ext x
        simp only [C, mem_image, mem_iInter]
        refine ⟨fun ⟨B, hB, hBx⟩ M ↦ ?_, fun hx ↦ ⟨setToCantor.symm x, fun M ↦ ?_,
            setToCantor.apply_symm_apply x⟩⟩
        · subst hBx; simpa [setToCantor_apply_eq_true_iff] using hB M
        · simpa [mem_setToCantor_symm_iff] using hx M
      rw [heq]
      refine isClosed_iInter fun M ↦ ?_
      have hcont : ∀ S : Finset ℕ, Continuous (fun x : ℕ → Bool ↦
          ∑ m ∈ S, if x (a m) = true then 1 / ((m : ℝ) + 1) else 0) := fun S ↦ by
        induction S using Finset.induction_on with
        | empty => simpa using continuous_const
        | insert m s hms ih =>
          simp only [Finset.sum_insert hms]
          have hc : Continuous (fun b : Bool ↦ if b = true then 1 / ((m : ℝ) + 1) else 0) :=
            continuous_of_discreteTopology
          exact (hc.comp (continuous_apply (a m))).add ih
      exact isClosed_le (hcont (Finset.range M)) continuous_const
    · ext B
      rw [hchar, mem_iUnion]
      refine ⟨fun hs ↦ ?_, fun ⟨K, hK⟩ ↦ ?_⟩
      · obtain ⟨K, hK⟩ := exists_nat_ge (∑' m : ℕ, if a m ∈ B then 1 / ((m : ℝ) + 1) else 0)
        exact ⟨K, fun M ↦ (hs.sum_le_tsum (Finset.range M)
          (fun _ _ ↦ by split_ifs <;> positivity)).trans hK⟩
      · exact summable_of_sum_range_le (fun _ ↦ by split_ifs <;> positivity) hK

/-- Finset-family ideal presentation used for Cantor–Bendixson `lexRank` induction. -/
private def finsetFIdeal (F : Set (Finset ℕ)) (τ : ℕ → ℝ) : Set (Set ℕ) :=
  {A : Set ℕ | ∀ ε > 0, ∃ K : ℕ, ∀ S ∈ F, (S : Set ℕ) ⊆ A ∩ Ici K → ∑ k ∈ S, τ k ≤ ε}

private theorem mem_fIdeal_iff_finsetFIdeal {ℱ : Set (Set ℕ)} [IsFHC ℱ] (τ : ℕ → ℝ)
    (hτ : ∀ k, 0 < τ k) (A : Set ℕ) :
    A ∈ fIdeal ℱ τ ↔ A ∈ finsetFIdeal {S : Finset ℕ | (S : Set ℕ) ∈ ℱ} τ := by
  rw [mem_fIdeal_iff, isExhMem_nat_iff_tendsto_Ici, ENNReal.tendsto_nhds_zero]
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (h (ENNReal.ofReal ε) (ENNReal.ofReal_pos.mpr hε))
    refine ⟨K, fun S hS hSA ↦ ?_⟩
    have hle : ENNReal.ofReal (∑ k ∈ S, τ k) ≤ combENorm ℱ (coordProj (Ici K) (coordProj A τ)) := by
      rw [combENorm_eq_iSup_of_forall_finite (fun _ hF ↦ IsFHC.finite hF)]
      refine le_iSup₂_of_le S hS (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rcases hSA hk with ⟨hkA, hkK⟩
      rw [coordProj_apply_of_mem hkK, coordProj_apply_of_mem hkA, abs_of_pos (hτ k)]
    exact (ENNReal.ofReal_le_ofReal_iff hε.le).mp (hle.trans (hK K le_rfl))
  · let δ : ℝ := if ε = ⊤ then 1 else ε.toReal / 2
    have hδ : 0 < δ := by
      dsimp only [δ]; split_ifs with htop
      · exact one_pos
      · exact half_pos (ENNReal.toReal_pos hε.ne' htop)
    obtain ⟨K₀, hK₀⟩ := h δ hδ
    filter_upwards [eventually_ge_atTop K₀] with K hK
    have hle : combENorm ℱ (coordProj (Ici K) (coordProj A τ)) ≤ ENNReal.ofReal δ := by
      rw [combENorm_eq_iSup_of_forall_finite (fun _ hF ↦ IsFHC.finite hF)]
      refine iSup₂_le fun S hS ↦ ENNReal.ofReal_le_ofReal ?_
      classical
      let S' := S.filter (fun k ↦ k ∈ A ∧ K ≤ k)
      have hS'_mem : (S' : Set ℕ) ∈ ℱ :=
        IsHereditary.subset_mem (fun _ hk ↦ (Finset.mem_filter.mp hk).1) hS
      have hS'_sub : (S' : Set ℕ) ⊆ A ∩ Ici K₀ := fun k hk ↦ by
        rcases Finset.mem_filter.mp hk with ⟨_, hkA, hkK⟩
        exact ⟨hkA, hK.trans hkK⟩
      have hsum_eq : (∑ k ∈ S, |coordProj (Ici K) (coordProj A τ) k|) = ∑ k ∈ S', τ k := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases hkK : K ≤ k
        · by_cases hkA : k ∈ A
          · simp [hkK, hkA, abs_of_pos (hτ k)]
          · simp [hkK, hkA, coordProj_apply_of_notMem]
        · simp [hkK, coordProj_apply_of_notMem]
      rw [hsum_eq]
      exact hK₀ S' hS'_mem hS'_sub
    refine hle.trans ?_
    dsimp only [δ]
    split_ifs with htop
    · subst htop; exact ENNReal.ofReal_lt_top.le
    · exact (ENNReal.ofReal_le_ofReal (half_lt_self (ENNReal.toReal_pos hε.ne' htop)).le).trans_eq
        (ENNReal.ofReal_toReal htop)

private theorem finsetFIdeal_mono {F G : Set (Finset ℕ)} (hGF : G ⊆ F) (τ : ℕ → ℝ) :
    finsetFIdeal F τ ⊆ finsetFIdeal G τ := fun _ hA ε hε ↦
  let ⟨K, hK⟩ := hA ε hε; ⟨K, fun S hS ↦ hK S (hGF hS)⟩

private theorem finsetFIdeal_inter_Ici {F : Set (Finset ℕ)} {τ : ℕ → ℝ}
    {A : Set ℕ} (hnot : A ∉ finsetFIdeal F τ) (K₀ : ℕ) :
    A ∩ Ici K₀ ∉ finsetFIdeal F τ := fun hmem ↦ hnot fun ε hε ↦ by
  obtain ⟨K, hK⟩ := hmem ε hε
  refine ⟨max K K₀, fun S hS hSA ↦ hK S hS fun k hk ↦ ?_⟩
  rcases hSA hk with ⟨hkA, hkMax⟩
  exact ⟨⟨hkA, (le_max_right K K₀).trans hkMax⟩, (le_max_left K K₀).trans hkMax⟩

private theorem exists_min_finset_sum_between {τ : ℕ → ℝ}
    {S : Finset ℕ} {c : ℝ} (hc_pos : 0 < c) (hτ_ub : ∀ k ∈ S, τ k < c)
    (hsum : c ≤ ∑ k ∈ S, τ k) :
    ∃ D ⊆ S, c ≤ ∑ k ∈ D, τ k ∧ ∑ k ∈ D, τ k ≤ 2 * c := by
  classical
  let P : Finset (Finset ℕ) := S.powerset.filter (fun D ↦ c ≤ ∑ k ∈ D, τ k)
  have hP_ne : P.Nonempty := ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Subset.rfl, hsum⟩⟩
  obtain ⟨D, hD_P, hD_min⟩ := P.exists_min_image Finset.card hP_ne
  rcases Finset.mem_filter.mp hD_P with ⟨hDS_pow, hD_ge⟩
  have hDS : D ⊆ S := Finset.mem_powerset.mp hDS_pow
  have hD_ne : D.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty] at hD_ge
    linarith
  obtain ⟨k₀, hk₀⟩ := hD_ne
  have hk₀_not : D.erase k₀ ∉ P := fun hmem ↦ by
    have hle := hD_min (D.erase k₀) hmem
    have hlt := Finset.card_erase_lt_of_mem hk₀
    omega
  have hlt_erase : ∑ k ∈ D.erase k₀, τ k < c := by
    by_contra hge
    exact hk₀_not (Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr ((Finset.erase_subset k₀ D).trans hDS), not_lt.mp hge⟩)
  have hadd := Finset.add_sum_erase D τ hk₀
  have hk₀_ub : τ k₀ < c := hτ_ub k₀ (hDS hk₀)
  exact ⟨D, hDS, hD_ge, by linarith⟩

/-- Transfinite Cantor–Bendixson `lexRank` lemma: for any compact hereditary `F : Set (Finset ℕ)`
such that `{k | τ k < θ} ∉ finsetFIdeal F τ` for every `θ > 0`, every tail `[N₀, ∞)` and threshold
`θ₀ > 0` contain a subset `B` of bounded `F`-sum (`≤ ε`) outside `finsetFIdeal F τ`. -/
private theorem exists_subset_sum_le_and_notMem_finsetFIdeal {τ : ℕ → ℝ} (hτ : ∀ k, 0 < τ k) :
    ∀ {F : Set (Finset ℕ)}, Descriptive.FinsetFamily.IsCompactHereditary F →
      (∀ θ > 0, {k : ℕ | τ k < θ} ∉ finsetFIdeal F τ) →
      ∀ (N₀ : ℕ) {ε θ₀ : ℝ}, 0 < ε → 0 < θ₀ →
        ∃ B : Set ℕ, B ⊆ {k : ℕ | N₀ ≤ k ∧ τ k < θ₀} ∧
          (∀ S ∈ F, (S : Set ℕ) ⊆ B → ∑ k ∈ S, τ k ≤ ε) ∧
          B ∉ finsetFIdeal F τ := by
  classical
  have hwf : WellFounded (fun G F : Set (Finset ℕ) ↦
      Descriptive.FinsetFamily.lexRank G < Descriptive.FinsetFamily.lexRank F) :=
    InvImage.wf Descriptive.FinsetFamily.lexRank wellFounded_lt
  intro F
  induction F using hwf.induction with
  | h F ih =>
    intro hF hsmall N₀ ε θ₀ hε hθ₀
    by_contra hcontra
    push Not at hcontra
    let θ_star : ℝ := min θ₀ (ε / 4)
    have hθ_star : 0 < θ_star := lt_min hθ₀ (by positivity)
    have hex_large : ∀ {θ : ℝ}, 0 < θ → θ ≤ θ_star → ∀ K ≥ N₀,
        ∃ S ∈ F, (S : Set ℕ) ⊆ {k : ℕ | K ≤ k ∧ τ k < θ} ∧ ε < ∑ k ∈ S, τ k := by
      intro θ hθ hθ_le K hK
      let Y : Set ℕ := {k : ℕ | K ≤ k ∧ τ k < θ}
      have hY_sub : Y ⊆ {k : ℕ | N₀ ≤ k ∧ τ k < θ₀} := fun k ⟨hkK, hkτ⟩ ↦
        ⟨hK.trans hkK, hkτ.trans_le (hθ_le.trans (min_le_left _ _))⟩
      have hY_not : Y ∉ finsetFIdeal F τ := by
        have hY_eq : Y = {k : ℕ | τ k < θ} ∩ Ici K := by ext k; simp [Y, and_comm]
        rw [hY_eq]
        exact finsetFIdeal_inter_Ici (hsmall θ hθ) K
      by_contra hall
      push Not at hall
      exact hY_not (hcontra Y hY_sub hall)
    let resFam (M : ℕ) : Set (Finset ℕ) :=
      ⋃ S ∈ {S ∈ F | S.Nonempty ∧ ∀ k ∈ S, k < M},
        {T ∈ F | (∀ k ∈ T, M ≤ k) ∧ S ∪ T ∈ F}
    have hstep : ∀ (M : ℕ), N₀ < M →
        {S ∈ F | S.Nonempty ∧ ∀ k ∈ S, k < M}.Nonempty →
        ∀ {η : ℝ}, 0 < η →
          ∃ D : Finset ℕ, (D : Set ℕ) ⊆ {k : ℕ | M ≤ k ∧ τ k < θ_star} ∧
            D ∈ F ∧ (ε / 4 ≤ ∑ k ∈ D, τ k) ∧ (∑ k ∈ D, τ k ≤ ε / 2) ∧
            (∀ T ∈ resFam M, ∑ k ∈ T ∩ D, τ k ≤ η) := by
      intro M hNM hS0 η hη
      have hres := Descriptive.FinsetFamily.lexRank_residual_lt hF hS0
      rcases hres with ⟨hG_ch, _, hG_lt⟩
      by_cases hG_small : ∀ θ > 0, {k : ℕ | τ k < θ} ∉ finsetFIdeal (resFam M) τ
      · obtain ⟨Z, hZ_sub, hZ_sum, hZ_notG⟩ :=
          ih (resFam M) hG_lt hG_ch hG_small M hη hθ_star
        have hGF : resFam M ⊆ F := iUnion₂_subset fun _ _ _ hT ↦ hT.1
        have hZ_notF : Z ∉ finsetFIdeal F τ := fun hZF ↦ hZ_notG (finsetFIdeal_mono hGF τ hZF)
        have hZ_sub₀ : Z ⊆ {k : ℕ | N₀ ≤ k ∧ τ k < θ₀} := fun k hkZ ↦ by
          rcases hZ_sub hkZ with ⟨hkM, hkτ⟩
          exact ⟨(le_of_lt hNM).trans hkM, hkτ.trans_le (min_le_left _ _)⟩
        have hex_Z : ∃ S₁ ∈ F, (S₁ : Set ℕ) ⊆ Z ∧ ε < ∑ k ∈ S₁, τ k := by
          by_contra hall
          push Not at hall
          exact hZ_notF (hcontra Z hZ_sub₀ hall)
        obtain ⟨S₁, hS₁F, hS₁Z, hS₁_gt⟩ := hex_Z
        obtain ⟨D, hDS₁, hD_lo, hD_hi⟩ := exists_min_finset_sum_between
          (c := ε / 4) (by positivity)
          (fun k hk ↦ ((hZ_sub (hS₁Z hk)).2).trans_le (min_le_right _ _))
          (by linarith)
        refine ⟨D, (Finset.coe_subset.mpr hDS₁).trans (hS₁Z.trans hZ_sub),
          hF.1 hDS₁ hS₁F, hD_lo, by linarith, fun T hT ↦ ?_⟩
        have hTD_mem : T ∩ D ∈ resFam M := hG_ch.1 Finset.inter_subset_left hT
        have hTD_sub : ((T ∩ D : Finset ℕ) : Set ℕ) ⊆ Z :=
          (Finset.coe_subset.mpr Finset.inter_subset_right).trans
            ((Finset.coe_subset.mpr hDS₁).trans hS₁Z)
        exact hZ_sum (T ∩ D) hTD_mem hTD_sub
      · push Not at hG_small
        obtain ⟨θ₁, hθ₁_pos, hθ₁_mem⟩ := hG_small
        let θ := min θ₁ θ_star
        have hθ_pos : 0 < θ := lt_min hθ₁_pos hθ_star
        obtain ⟨K₁, hK₁⟩ := hθ₁_mem η hη
        let K := max M K₁
        obtain ⟨S₁, hS₁F, hS₁Y, hS₁_gt⟩ := hex_large hθ_pos (min_le_right _ _)
          K (hNM.le.trans (le_max_left _ _))
        obtain ⟨D, hDS₁, hD_lo, hD_hi⟩ := exists_min_finset_sum_between
          (c := ε / 4) (by positivity)
          (fun k hk ↦ (hS₁Y hk).2.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
          (by linarith)
        have hDY : (D : Set ℕ) ⊆ {k : ℕ | K ≤ k ∧ τ k < θ} :=
          (Finset.coe_subset.mpr hDS₁).trans hS₁Y
        refine ⟨D, fun k hk ↦ ⟨(le_max_left M K₁).trans (hDY hk).1,
            (hDY hk).2.trans_le (min_le_right _ _)⟩,
          hF.1 hDS₁ hS₁F, hD_lo, by linarith, fun T hT ↦ ?_⟩
        have hTD_mem : T ∩ D ∈ resFam M := hG_ch.1 Finset.inter_subset_left hT
        refine hK₁ (T ∩ D) hTD_mem fun k hk ↦ ?_
        have hkD : k ∈ (D : Set ℕ) := (Finset.mem_inter.mp hk).2
        exact ⟨(hDY hkD).2.trans_le (min_le_left _ _), (le_max_right M K₁).trans (hDY hkD).1⟩
    obtain ⟨S₀_init, hS₀F, hS₀Y, hS₀_gt⟩ := hex_large hθ_star le_rfl N₀ le_rfl
    obtain ⟨D₀, hD₀S, hD₀_lo, hD₀_hi⟩ := exists_min_finset_sum_between
      (c := ε / 4) (by positivity)
      (fun k hk ↦ (hS₀Y hk).2.trans_le (min_le_right _ _)) (by linarith)
    have hD₀_sub : (D₀ : Set ℕ) ⊆ {k : ℕ | N₀ ≤ k ∧ τ k < θ_star} :=
      (Finset.coe_subset.mpr hD₀S).trans hS₀Y
    have hD₀F : D₀ ∈ F := hF.1 hD₀S hS₀F
    let State := {p : ℕ × Finset ℕ // N₀ < p.1 ∧
      (p.2 : Set ℕ) ⊆ {k : ℕ | N₀ ≤ k ∧ k < p.1 ∧ τ k < θ_star} ∧
      p.2 ∈ F ∧ ε / 4 ≤ ∑ k ∈ p.2, τ k ∧ ∑ k ∈ p.2, τ k ≤ ε / 2}
    have hD₀_ne : D₀.Nonempty := by
      by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty] at hD₀_lo
      linarith
    let M₁ : ℕ := max (N₀ + 1) (D₀.sup id + 1)
    let st₀ : State := ⟨(M₁, D₀), lt_of_lt_of_le (Nat.lt_succ_self N₀) (le_max_left _ _),
      fun k hk ↦ ⟨(hD₀_sub hk).1, lt_of_lt_of_le (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk))
        (le_max_right _ _), (hD₀_sub hk).2⟩,
      hD₀F, hD₀_lo, by linarith⟩
    have hrec : ∀ (j : ℕ) (st : State), ∃ st' : State,
        st.1.1 < st'.1.1 ∧ (∀ k ∈ st'.1.2, st.1.1 ≤ k) ∧
        (∀ T ∈ resFam st.1.1, ∑ k ∈ T ∩ st'.1.2, τ k ≤ (1 / 2 : ℝ) ^ (j + 3) * ε) := by
      intro j st
      have hst_ne : st.1.2.Nonempty := by
        by_contra hemp
        have hlo := st.2.2.2.2.1
        rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty] at hlo; linarith
      have hS0_st : {S ∈ F | S.Nonempty ∧ ∀ k ∈ S, k < st.1.1}.Nonempty :=
        ⟨st.1.2, st.2.2.2.1, hst_ne, fun k hk ↦ (st.2.2.1 hk).2.1⟩
      obtain ⟨D', hD'_sub, hD'F, hD'_lo, hD'_hi, hD'_res⟩ :=
        hstep st.1.1 st.2.1 hS0_st (η := (1 / 2 : ℝ) ^ (j + 3) * ε) (by positivity)
      let M' := max (st.1.1 + 1) (D'.sup id + 1)
      refine ⟨⟨(M', D'), lt_of_lt_of_le (st.2.1.trans (Nat.lt_succ_self _)) (le_max_left _ _),
        fun k hk ↦ ⟨(le_of_lt st.2.1).trans (hD'_sub hk).1,
          lt_of_lt_of_le (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk)) (le_max_right _ _),
          (hD'_sub hk).2⟩, hD'F, hD'_lo, hD'_hi⟩,
        lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _),
        fun k hk ↦ (hD'_sub hk).1, hD'_res⟩
    choose nextFn hnext_lt hnext_ge hnext_res using hrec
    let seq : ℕ → State := fun j ↦ Nat.rec st₀ nextFn j
    have hM_mono : StrictMono (fun j ↦ (seq j).1.1) :=
      strictMono_nat_of_lt_succ fun j ↦ hnext_lt j (seq j)
    let Dseq : ℕ → Finset ℕ := fun j ↦ (seq j).1.2
    have hD_lt (j : ℕ) : ∀ k ∈ Dseq j, k < (seq j).1.1 := fun k hk ↦ ((seq j).2.2.1 hk).2.1
    have hD_ge_prev (j : ℕ) : ∀ k ∈ Dseq (j + 1), (seq j).1.1 ≤ k := hnext_ge j (seq j)
    have hD_ge_all {i j : ℕ} (hij : i < j) : ∀ k ∈ Dseq j, (seq i).1.1 ≤ k := by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hij
      intro k hk
      have h1 : (seq i).1.1 ≤ (seq (i + d)).1.1 := hM_mono.monotone (Nat.le_add_right i d)
      have h2 : (seq (i + d)).1.1 ≤ k := hD_ge_prev (i + d) k (by simpa [Nat.add_assoc] using hk)
      exact h1.trans h2
    have hD_disj : Pairwise (fun i j ↦ Disjoint (Dseq i) (Dseq j)) := fun i j hij ↦ by
      wlog hlt : i < j generalizing i j
      · exact (this j i hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
      exact Finset.disjoint_left.mpr fun k hki hkj ↦
        Nat.lt_irrefl k ((hD_lt i k hki).trans_le (hD_ge_all hlt k hkj))
    let B : Set ℕ := ⋃ j : ℕ, (Dseq j : Set ℕ)
    have hB_sub : B ⊆ {k : ℕ | N₀ ≤ k ∧ τ k < θ₀} := by
      rintro k ⟨_, ⟨j, rfl⟩, hkj⟩
      rcases (seq j).2.2.1 hkj with ⟨hkN, -, hkτ⟩
      exact ⟨hkN, hkτ.trans_le (min_le_left _ _)⟩
    have hB_sum : ∀ U ∈ F, (U : Set ℕ) ⊆ B → ∑ k ∈ U, τ k ≤ ε := by
      intro U hUF hUB
      by_cases hUne : U.Nonempty
      · have hex_idxB : ∀ k, ∃ j, k ∈ B → k ∈ Dseq j := fun k ↦ by
          by_cases hk : k ∈ B
          · obtain ⟨j, hj⟩ := mem_iUnion.mp hk
            exact ⟨j, fun _ ↦ hj⟩
          · exact ⟨0, fun h ↦ absurd h hk⟩
        choose idxB hidxB using hex_idxB
        let J : Finset ℕ := U.image idxB
        have hJ_ne : J.Nonempty := hUne.image idxB
        let j₀ : ℕ := J.min' hJ_ne
        have hj₀_mem : j₀ ∈ J := Finset.min'_mem J hJ_ne
        have hk_in_idx {k : ℕ} (hkU : k ∈ U) : k ∈ Dseq (idxB k) := hidxB k (hUB hkU)
        have hU_in_ge : ∀ k ∈ U, ∃ j ≥ j₀, k ∈ Dseq j := fun k hkU ↦
          ⟨idxB k, Finset.min'_le J _ (Finset.mem_image_of_mem idxB hkU), hk_in_idx hkU⟩
        have hUD_ne : (U ∩ Dseq j₀).Nonempty := by
          rcases Finset.mem_image.mp hj₀_mem with ⟨k₀, hk₀U, hchoose⟩
          exact ⟨k₀, Finset.mem_inter.mpr ⟨hk₀U, hchoose ▸ hk_in_idx hk₀U⟩⟩
        let S_left := U ∩ Dseq j₀
        let T_right := U \ Dseq j₀
        have hpart_U : U = S_left ∪ T_right := by
          ext k; by_cases hk : k ∈ Dseq j₀ <;> simp [S_left, T_right]
        have hS_in_S0 : S_left ∈ {S ∈ F | S.Nonempty ∧ ∀ k ∈ S, k < (seq j₀).1.1} :=
          ⟨hF.1 Finset.inter_subset_left hUF, hUD_ne,
            fun k hk ↦ hD_lt j₀ k (Finset.mem_inter.mp hk).2⟩
        have hT_ge : ∀ k ∈ T_right, (seq j₀).1.1 ≤ k := fun k hk ↦ by
          rcases Finset.mem_sdiff.mp hk with ⟨hkU, hknot⟩
          obtain ⟨j, hjj₀, hkj⟩ := hU_in_ge k hkU
          have hlt : j₀ < j := lt_of_le_of_ne hjj₀ fun heq ↦ hknot (heq ▸ hkj)
          exact hD_ge_all hlt k hkj
        have hT_res : T_right ∈ resFam (seq j₀).1.1 :=
          mem_iUnion₂.mpr ⟨S_left, hS_in_S0, hF.1 Finset.sdiff_subset hUF, hT_ge,
            by rwa [← hpart_U]⟩
        obtain ⟨N_max, hN_max⟩ : ∃ N_max : ℕ, T_right ⊆
            (Finset.Ico (j₀ + 1) (j₀ + 1 + N_max)).biUnion Dseq := by
          let jTop := J.max' hJ_ne + 1
          refine ⟨jTop, fun k hk ↦ ?_⟩
          rcases Finset.mem_sdiff.mp hk with ⟨hkU, hknot⟩
          let j := idxB k
          have hkj : k ∈ Dseq j := hk_in_idx hkU
          have hjJ : j ∈ J := Finset.mem_image_of_mem idxB hkU
          have hj_gt : j₀ < j := lt_of_le_of_ne (Finset.min'_le J j hjJ) fun h ↦ hknot (h ▸ hkj)
          have hj_le : j ≤ J.max' hJ_ne := Finset.le_max' J j hjJ
          exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_Ico.mpr ⟨hj_gt, by omega⟩, hkj⟩
        have hdisj_ST : Disjoint S_left T_right := Finset.disjoint_left.mpr fun k h₁ h₂ ↦
          (Finset.mem_sdiff.mp h₂).2 (Finset.mem_inter.mp h₁).2
        have hT_sum : ∑ k ∈ T_right, τ k ≤ ε / 4 := by
          have hsub_bi : T_right = (Finset.Ico (j₀ + 1) (j₀ + 1 + N_max)).biUnion
              (fun j ↦ T_right ∩ Dseq j) := by
            ext k
            simp only [Finset.mem_biUnion, Finset.mem_inter]
            refine ⟨fun hk ↦ ?_, ?_⟩
            · rcases Finset.mem_biUnion.mp (hN_max hk) with ⟨j, hjI, hkj⟩
              exact ⟨j, hjI, hk, hkj⟩
            · rintro ⟨_, -, hkT, -⟩; exact hkT
          have hpw : Set.PairwiseDisjoint
              (↑(Finset.Ico (j₀ + 1) (j₀ + 1 + N_max)) : Set ℕ)
              (fun j ↦ T_right ∩ Dseq j) := fun i _ j _ hij ↦
            (hD_disj hij).mono Finset.inter_subset_right Finset.inter_subset_right
          rw [hsub_bi, Finset.sum_biUnion hpw]
          calc ∑ j ∈ Finset.Ico (j₀ + 1) (j₀ + 1 + N_max), ∑ k ∈ T_right ∩ Dseq j, τ k
              ≤ ∑ j ∈ Finset.Ico (j₀ + 1) (j₀ + 1 + N_max), (1 / 2 : ℝ) ^ (j + 2) * ε := by
                refine Finset.sum_le_sum fun j hj ↦ ?_
                have hj_pos : j₀ + 1 ≤ j := (Finset.mem_Ico.mp hj).1
                obtain ⟨r, rfl⟩ : ∃ r, j = r + 1 := ⟨j - 1, by omega⟩
                let Tr := T_right ∩ Dseq (r + 1)
                have hTr_res : Tr ∈ resFam (seq r).1.1 := by
                  have hr_ge : (seq j₀).1.1 ≤ (seq r).1.1 := hM_mono.monotone (by omega)
                  have hSTr_sub : S_left ∪ Tr ⊆ U := Finset.union_subset
                    Finset.inter_subset_left
                    (Finset.inter_subset_left.trans Finset.sdiff_subset)
                  exact mem_iUnion₂.mpr ⟨S_left,
                    ⟨hS_in_S0.1, hS_in_S0.2.1, fun k hk ↦ (hS_in_S0.2.2 k hk).trans_le hr_ge⟩,
                    hF.1 (Finset.inter_subset_left.trans Finset.sdiff_subset) hUF,
                    fun k hk ↦ hD_ge_prev r k (Finset.mem_inter.mp hk).2,
                    hF.1 hSTr_sub hUF⟩
                have hTr_eq : Tr ∩ (nextFn r (seq r)).1.2 = Tr :=
                  Finset.inter_eq_left.mpr Finset.inter_subset_right
                have hres_r := hnext_res r (seq r) Tr hTr_res
                rwa [hTr_eq, show r + 3 = r + 1 + 2 by omega] at hres_r
            _ ≤ ε / 4 := by
                rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left, ← Finset.sum_mul]
                have hgeom : ∑ t ∈ Finset.range N_max, (1 / 2 : ℝ) ^ (j₀ + 1 + t + 2) ≤ 1 / 4 := by
                  have hle_t : ∀ t ∈ Finset.range N_max,
                      (1 / 2 : ℝ) ^ (j₀ + 1 + t + 2) ≤ (1 / 2 : ℝ) ^ 3 * (1 / 2 : ℝ) ^ t := by
                    intro t _
                    rw [← pow_add]
                    exact pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
                  calc ∑ t ∈ Finset.range N_max, (1 / 2 : ℝ) ^ (j₀ + 1 + t + 2)
                      ≤ ∑ t ∈ Finset.range N_max, (1 / 2 : ℝ) ^ 3 * (1 / 2 : ℝ) ^ t :=
                        Finset.sum_le_sum hle_t
                    _ = (1 / 8 : ℝ) * ∑ t ∈ Finset.range N_max, (1 / 2 : ℝ) ^ t := by
                        rw [← Finset.mul_sum]; norm_num
                    _ ≤ 1 / 4 := by
                        rw [geom_sum_eq (by norm_num)]
                        have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ N_max := by positivity
                        have hring : (1 / 8 : ℝ) * (((1 / 2 : ℝ) ^ N_max - 1) / (1 / 2 - 1)) =
                            1 / 4 - (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ N_max := by ring
                        rw [hring]; linarith
                calc (∑ t ∈ Finset.range N_max, (1 / 2 : ℝ) ^ (j₀ + 1 + t + 2)) * ε
                    ≤ (1 / 4 : ℝ) * ε := mul_le_mul_of_nonneg_right hgeom hε.le
                  _ = ε / 4 := by ring
        have hS_sum : ∑ k ∈ S_left, τ k ≤ ε / 2 :=
          (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
            (fun k _ _ ↦ (hτ k).le)).trans (seq j₀).2.2.2.2.2
        rw [hpart_U, Finset.sum_union hdisj_ST]
        linarith
      · rw [Finset.not_nonempty_iff_eq_empty.mp hUne, Finset.sum_empty]; exact hε.le
    have hB_mem : B ∈ finsetFIdeal F τ := hcontra B hB_sub hB_sum
    obtain ⟨K, hK⟩ := hB_mem (ε / 8) (by positivity)
    have hDK_sub : (Dseq (K + 1) : Set ℕ) ⊆ B ∩ Ici K := fun k hk ↦
      ⟨mem_iUnion.mpr ⟨K + 1, hk⟩,
        (hM_mono.id_le K).trans (hD_ge_prev K k hk)⟩
    have hle := hK (Dseq (K + 1)) (seq (K + 1)).2.2.2.1 hDK_sub
    have hge := (seq (K + 1)).2.2.2.2.1
    linarith

/-- `(i) → (iv)` of Theorem 1.1 (`\label{noell1}`, `BNF20` Theorem 6.3, `ZOO-fin.tex:183, 186`):
if $\mathcal{F} \in \mathrm{FHC}(\mathbb{N})$ is compact, then no non-trivial $\mathcal{F}$-ideal
$\mathcal{I}_{\mathcal{F}, \tau}$ is $F_\sigma$. -/
theorem not_isCantorFSigma_fIdeal_of_isCantorCompact
    {ℱ : Set (Set ℕ)} [IsFHC ℱ] (hcomp : IsCantorCompact ℱ)
    (τ : ℕ → ℝ) (hτ : ∀ n, 0 < τ n) (hnt : ¬ IsTrivialIdeal (fIdeal ℱ τ)) :
    ¬ IsCantorFSigma (fIdeal ℱ τ) := by
  classical
  intro hfs
  let F₀ : Set (Finset ℕ) := {S : Finset ℕ | (S : Set ℕ) ∈ ℱ}
  have hF₀_ch : Descriptive.FinsetFamily.IsCompactHereditary F₀ := by
    refine ⟨fun S T hST hT ↦ IsHereditary.subset_mem (Finset.coe_subset.mpr hST) hT, fun A hA ↦ ?_⟩
    have hA_cl : A ∈ cantorClosure ℱ := mem_cantorClosure_iff_forall_finite_subset.mpr
      fun E hEA hEfin ↦ by
        have hmem : hEfin.toFinset ∈ F₀ := hA hEfin.toFinset (by simpa using hEA)
        simpa [F₀] using hmem
    exact mem_finiteSubsets_iff.mp
      ((isCantorCompact_iff_cantorClosure_subset_finiteSubsets.mp hcomp) hA_cl)
  have hsmall : ∀ θ > 0, {k : ℕ | τ k < θ} ∉ finsetFIdeal F₀ τ := by
    intro θ hθ hmem_fin
    have hY_mem : {k : ℕ | τ k < θ} ∈ fIdeal ℱ τ :=
      (mem_fIdeal_iff_finsetFIdeal τ hτ _).mpr hmem_fin
    apply hnt
    refine ⟨{k : ℕ | θ ≤ τ k}, ?_⟩
    ext B
    refine ⟨fun hB ↦ ?_, fun hfin ↦ ?_⟩
    · by_contra hinf
      have hB_fin := (mem_fIdeal_iff_finsetFIdeal τ hτ B).mp hB
      obtain ⟨K, hK⟩ := hB_fin (θ / 2) (half_pos hθ)
      have hex_ge : ∃ k ∈ B ∩ {k : ℕ | θ ≤ τ k}, K ≤ k := by
        by_contra hall; push Not at hall
        exact hinf ((finite_lt_nat K).subset fun k hk ↦ hall k hk)
      obtain ⟨k₁, ⟨hk₁B, hk₁θ⟩, hk₁K⟩ := hex_ge
      have hk₁_ge : θ ≤ τ k₁ := hk₁θ
      have h1 : ({k₁} : Finset ℕ) ∈ F₀ := by
        simpa [F₀] using IsFHC.singleton_mem ℱ k₁
      have hle := hK {k₁} h1 fun u hu ↦ by
        have hu' : u = k₁ := Finset.mem_singleton.mp hu
        subst hu'; exact ⟨hk₁B, hk₁K⟩
      simp only [Finset.sum_singleton] at hle
      linarith
    · have hpart : B = (B ∩ {k : ℕ | θ ≤ τ k}) ∪ (B ∩ {k : ℕ | τ k < θ}) := by
        ext k; simp only [mem_union, mem_inter_iff]
        exact ⟨fun hk ↦ (le_or_gt θ (τ k)).imp (fun h ↦ ⟨hk, h⟩) (fun h ↦ ⟨hk, h⟩),
          fun h ↦ h.elim And.left And.left⟩
      rw [hpart]
      exact union_mem_fIdeal (finite_mem_fIdeal ℱ τ hfin)
        (subset_mem_fIdeal inter_subset_right hY_mem)
  obtain ⟨L, hIL, hL_closed, hL_her, _⟩ := Descriptive.mazur_exists_closed_hereditary_filtration hfs
    (fun x y hxy hy ↦ by
      rcases hy with ⟨B, hB, rfl⟩
      refine ⟨setToCantor.symm x, subset_mem_fIdeal (fun k hk ↦ ?_) hB,
        setToCantor.apply_symm_apply x⟩
      have hx : x k = true := (mem_setToCantor_symm_iff x k).mp hk
      exact (setToCantor_apply_eq_true_iff B k).mp (hxy k hx))
    (fun x y hx hy ↦ by
      rcases hx with ⟨A, hA, rfl⟩; rcases hy with ⟨B, hB, rfl⟩
      exact ⟨A ∪ B, union_mem_fIdeal hA hB, setToCantor_union A B⟩)
  have hex_fin : ∀ (n N₀ : ℕ), ∃ E : Finset ℕ,
      (∀ k ∈ E, N₀ ≤ k) ∧ setToCantor (E : Set ℕ) ∉ L n ∧
      ∀ S ∈ F₀, ∑ k ∈ S ∩ E, τ k ≤ (1 / 2 : ℝ) ^ (n + 1) := by
    intro n N₀
    by_contra hall
    push Not at hall
    obtain ⟨B, hB_sub, hB_sum, hB_not⟩ :=
      exists_subset_sum_le_and_notMem_finsetFIdeal hτ hF₀_ch hsmall N₀
        (ε := (1 / 2 : ℝ) ^ (n + 1)) (θ₀ := 1) (by positivity) one_pos
    let Bm : ℕ → Finset ℕ := fun m ↦ (Finset.range m).filter (· ∈ B)
    have hBm_in (m : ℕ) : setToCantor (Bm m : Set ℕ) ∈ L n := by
      by_contra hnotL
      obtain ⟨S, hS, hgt⟩ :=
        hall (Bm m) (fun k hk ↦ (hB_sub (Finset.mem_filter.mp hk).2).1) hnotL
      have hSB_mem : S ∩ Bm m ∈ F₀ := hF₀_ch.1 Finset.inter_subset_left hS
      have hSB_sub : ((S ∩ Bm m : Finset ℕ) : Set ℕ) ⊆ B := fun k hk ↦
        (Finset.mem_filter.mp (Finset.mem_inter.mp hk).2).2
      linarith [hB_sum (S ∩ Bm m) hSB_mem hSB_sub]
    have htend_Bm : Tendsto (fun m : ℕ ↦ setToCantor (Bm m : Set ℕ)) atTop
        (𝓝 (setToCantor B)) := by
      rw [tendsto_pi_nhds]
      intro k
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop k] with m hm
      exact Bool.eq_iff_iff.mpr (by
        simp [Bm, setToCantor_apply_eq_true_iff, hm])
    have hB_in_L : setToCantor B ∈ L n := (hL_closed n).mem_of_tendsto htend_Bm
      (Filter.Eventually.of_forall hBm_in)
    have hB_in_I : setToCantor B ∈ setToCantor '' fIdeal ℱ τ :=
      hIL ▸ mem_iUnion.mpr ⟨n, hB_in_L⟩
    rcases hB_in_I with ⟨B', hB', hEq⟩
    have hBB' : B' = B := setToCantor.injective hEq
    subst hBB'
    exact hB_not ((mem_fIdeal_iff_finsetFIdeal τ hτ B').mp hB')
  let EState := {p : ℕ × Finset ℕ // (∀ k ∈ p.2, k < p.1)}
  obtain ⟨E₀, -, hE₀_not, hE₀_sum⟩ := hex_fin 0 0
  let est₀ : EState := ⟨(E₀.sup id + 1, E₀),
    fun k hk ↦ Nat.lt_succ_of_le (Finset.le_sup (f := id) hk)⟩
  have herec : ∀ (n : ℕ) (st : EState), ∃ st' : EState,
      st.1.1 < st'.1.1 ∧ (∀ k ∈ st'.1.2, st.1.1 ≤ k) ∧
      setToCantor (st'.1.2 : Set ℕ) ∉ L (n + 1) ∧
      ∀ S ∈ F₀, ∑ k ∈ S ∩ st'.1.2, τ k ≤ (1 / 2 : ℝ) ^ (n + 2) := by
    intro n st
    obtain ⟨E', hE'_ge, hE'_not, hE'_sum⟩ := hex_fin (n + 1) st.1.1
    let N' := max (st.1.1 + 1) (E'.sup id + 1)
    exact ⟨⟨(N', E'), fun k hk ↦ lt_of_lt_of_le
        (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk)) (le_max_right _ _)⟩,
      lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _), hE'_ge, hE'_not, hE'_sum⟩
  choose enext he_lt he_ge he_not he_sum using herec
  let eseq : ℕ → EState := fun n ↦ Nat.rec est₀ enext n
  let Eseq : ℕ → Finset ℕ := fun n ↦ (eseq n).1.2
  have hN_mono : StrictMono (fun n ↦ (eseq n).1.1) :=
    strictMono_nat_of_lt_succ fun n ↦ he_lt n (eseq n)
  have hE_not : ∀ n, setToCantor (Eseq n : Set ℕ) ∉ L n := fun n ↦ by
    cases n with
    | zero => exact hE₀_not
    | succ n => exact he_not n (eseq n)
  have hE_sum : ∀ n, ∀ S ∈ F₀, ∑ k ∈ S ∩ Eseq n, τ k ≤ (1 / 2 : ℝ) ^ (n + 1) := fun n ↦ by
    cases n with
    | zero => exact hE₀_sum
    | succ n => exact he_sum n (eseq n)
  have hE_ge_all {i j : ℕ} (hij : i < j) : ∀ k ∈ Eseq j, (eseq i).1.1 ≤ k := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hij
    intro k hk
    have hk_step : k ∈ (enext (i + d) (eseq (i + d))).1.2 := by
      change k ∈ Eseq (i + d + 1); rwa [Nat.add_assoc]
    exact (hN_mono.monotone (Nat.le_add_right i d)).trans (he_ge (i + d) (eseq (i + d)) k hk_step)
  have hE_disj : Pairwise (fun i j ↦ Disjoint (Eseq i) (Eseq j)) := fun i j hij ↦ by
    wlog hlt : i < j generalizing i j
    · exact (this j i hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
    exact Finset.disjoint_left.mpr fun k hki hkj ↦
      Nat.lt_irrefl k (((eseq i).2 k hki).trans_le (hE_ge_all hlt k hkj))
  let A : Set ℕ := ⋃ n : ℕ, (Eseq n : Set ℕ)
  have hA_not_I : A ∉ fIdeal ℱ τ := by
    intro hA_mem
    have hA_in : setToCantor A ∈ ⋃ n, L n := hIL ▸ mem_image_of_mem setToCantor hA_mem
    rcases mem_iUnion.mp hA_in with ⟨n, hn⟩
    refine hE_not n (hL_her n (setToCantor (Eseq n : Set ℕ)) (setToCantor A) (fun k hk ↦ ?_) hn)
    have hkE : k ∈ (Eseq n : Set ℕ) := (setToCantor_apply_eq_true_iff _ k).mp hk
    exact (setToCantor_apply_eq_true_iff A k).mpr (mem_iUnion.mpr ⟨n, hkE⟩)
  have hA_mem_I : A ∈ fIdeal ℱ τ := by
    rw [mem_fIdeal_iff_finsetFIdeal τ hτ]
    intro ε hε
    obtain ⟨m, hm⟩ : ∃ m : ℕ, (1 / 2 : ℝ) ^ m ≤ ε := by
      have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
        (by positivity : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      obtain ⟨m, hm⟩ := Filter.eventually_atTop.mp (ht.eventually (Iic_mem_nhds hε))
      exact ⟨m, hm m le_rfl⟩
    refine ⟨(eseq m).1.1, fun S hS hSA ↦ ?_⟩
    by_cases hSne : S.Nonempty
    · have hex_idxA : ∀ k, ∃ n, k ∈ A → k ∈ Eseq n := fun k ↦ by
        by_cases hk : k ∈ A
        · obtain ⟨n, hn⟩ := mem_iUnion.mp hk
          exact ⟨n, fun _ ↦ hn⟩
        · exact ⟨0, fun h ↦ absurd h hk⟩
      choose idxA hidxA using hex_idxA
      have hk_in_idxA {k : ℕ} (hkS : k ∈ S) : k ∈ Eseq (idxA k) := hidxA k (hSA hkS).1
      let J : Finset ℕ := S.image idxA
      have hJ_ne : J.Nonempty := hSne.image idxA
      let R : ℕ := J.max' hJ_ne + 1
      have hS_bi : S = (Finset.Ico (m + 1) (m + 1 + R)).biUnion (fun n ↦ S ∩ Eseq n) := by
        ext k
        simp only [Finset.mem_biUnion, Finset.mem_inter]
        refine ⟨fun hkS ↦ ?_, ?_⟩
        · let n := idxA k
          have hkn : k ∈ Eseq n := hk_in_idxA hkS
          have hk_ge : (eseq m).1.1 ≤ k := (hSA hkS).2
          have hm_lt_n : m < n := by
            by_contra hle; push Not at hle
            have hlt : k < (eseq m).1.1 :=
              ((eseq n).2 k hkn).trans_le (hN_mono.monotone hle)
            omega
          have hnJ : n ∈ J := Finset.mem_image_of_mem idxA hkS
          have hn_le : n ≤ J.max' hJ_ne := Finset.le_max' J n hnJ
          exact ⟨n, Finset.mem_Ico.mpr ⟨hm_lt_n, by omega⟩, hkS, hkn⟩
        · rintro ⟨_, -, hkS, -⟩; exact hkS
      have hpw : Set.PairwiseDisjoint (↑(Finset.Ico (m + 1) (m + 1 + R)) : Set ℕ)
          (fun n ↦ S ∩ Eseq n) := fun i _ j _ hij ↦
        (hE_disj hij).mono Finset.inter_subset_right Finset.inter_subset_right
      rw [hS_bi, Finset.sum_biUnion hpw]
      calc ∑ n ∈ Finset.Ico (m + 1) (m + 1 + R), ∑ k ∈ S ∩ Eseq n, τ k
          ≤ ∑ n ∈ Finset.Ico (m + 1) (m + 1 + R), (1 / 2 : ℝ) ^ (n + 1) :=
            Finset.sum_le_sum fun n _ ↦ hE_sum n S hS
        _ ≤ (1 / 2 : ℝ) ^ m := by
            rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
            have hfac : ∑ t ∈ Finset.range R, (1 / 2 : ℝ) ^ (m + 1 + t + 1) =
                (1 / 2 : ℝ) ^ (m + 2) * ∑ t ∈ Finset.range R, (1 / 2 : ℝ) ^ t := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun t _ ↦ ?_
              rw [← pow_add, show m + 1 + t + 1 = m + 2 + t by omega]
            rw [hfac, geom_sum_eq (by norm_num)]
            have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ R := by positivity
            have hring : (1 / 2 : ℝ) ^ (m + 2) * (((1 / 2 : ℝ) ^ R - 1) / (1 / 2 - 1)) =
                (1 / 2 : ℝ) ^ m / 2 - (1 / 2 : ℝ) ^ m / 2 * (1 / 2 : ℝ) ^ R := by
              rw [pow_add]; norm_num; ring
            have hnn2 : 0 ≤ (1 / 2 : ℝ) ^ m / 2 * (1 / 2 : ℝ) ^ R := by positivity
            have hpos_m : 0 ≤ (1 / 2 : ℝ) ^ m := by positivity
            rw [hring]; linarith
        _ ≤ ε := hm
    · rw [Finset.not_nonempty_iff_eq_empty.mp hSne, Finset.sum_empty]; exact hε.le
  exact hA_not_I hA_mem_I

/-- **Theorem 1.1 (`\label{noell1}`, `ZOO-fin.tex:180–188`)**: for any hereditary family
$\mathcal{F} \subseteq [\mathbb{N}]^{<\infty}$ covering $\mathbb{N}$, compactness of $\mathcal{F}$,
absence of copies of $\ell_1$ in $X_{\mathcal{F}}$, $c_0$-saturation of $X_{\mathcal{F}}$, and
non-$F_\sigma$-ness of all non-trivial $\mathcal{F}$-ideals are equivalent. -/
theorem tfae_noell1 (ℱ : Set (Set ℕ)) [IsFHC ℱ] :
    [IsCantorCompact ℱ,
      ¬ NormedSpace.ContainsCopy ℝ ℓ^1(ℕ, ℝ) (CombSpace ℱ),
      NormedSpace.IsSaturatedBy ℝ C₀(ℕ, ℝ) (CombSpace ℱ),
      ∀ τ : ℕ → ℝ, (∀ n, 0 < τ n) →
        ¬ IsTrivialIdeal (fIdeal ℱ τ) → ¬ IsCantorFSigma (fIdeal ℱ τ)].TFAE := by
  tfae_have 1 → 3 := isSaturatedBy_zeroAtInfty_of_isCantorCompact
  tfae_have 3 → 2 := not_containsCopy_lp_one_of_isSaturatedBy_zeroAtInfty
  tfae_have 2 → 1 := fun hno ↦ by
    by_contra hncomp
    exact hno (containsCopy_lp_one_of_not_isCantorCompact hncomp)
  tfae_have 1 → 4 := not_isCantorFSigma_fIdeal_of_isCantorCompact
  tfae_have 4 → 1 := fun hall ↦ by
    by_contra hncomp
    obtain ⟨τ, hτ, hnt, hfs⟩ := exists_nontrivial_fSigma_fIdeal_of_not_isCantorCompact hncomp
    exact hall τ hτ hnt hfs
  tfae_finish

theorem isCantorCompact_iff_not_containsCopy_lp_one {Ω : Type*} [Countable Ω]
    (ℱ : Set (Set Ω)) [IsFHC ℱ] :
    IsCantorCompact ℱ ↔ ¬ NormedSpace.ContainsCopy ℝ ℓ^1(ℕ, ℝ) (CombSpace ℱ) :=
  ⟨fun h ↦ not_containsCopy_lp_one_of_isSaturatedBy_zeroAtInfty
      (isSaturatedBy_zeroAtInfty_of_isCantorCompact h),
    fun hno ↦ by by_contra hn; exact hno (containsCopy_lp_one_of_not_isCantorCompact hn)⟩

theorem isCantorCompact_iff_isSaturatedBy_zeroAtInfty {Ω : Type*} [Countable Ω]
    (ℱ : Set (Set Ω)) [IsFHC ℱ] :
    IsCantorCompact ℱ ↔ NormedSpace.IsSaturatedBy ℝ C₀(ℕ, ℝ) (CombSpace ℱ) :=
  ⟨isSaturatedBy_zeroAtInfty_of_isCantorCompact, fun hsat ↦
    (isCantorCompact_iff_not_containsCopy_lp_one ℱ).mpr
      (not_containsCopy_lp_one_of_isSaturatedBy_zeroAtInfty hsat)⟩

end Theorem11Ideals

/-! ### 4. Remark 2.2 (`ZOO-fin.tex:282–283`): shrinking basis and dual norm convergence -/

section Remark22

private theorem comp_proj_eq_sum_dualToSeq (ℱ : Set (Set ℕ)) [IsFHC ℱ]
    (f : StrongDual ℝ (CombSpace ℱ)) (N : ℕ) :
    f.comp ((CombSpace.basis ℱ).toSchauderBasis.proj N) =
      ∑ n ∈ Finset.range N, dualToSeq ℱ f n • CombSpace.coordCLM ℱ n := by
  ext x
  rw [ContinuousLinearMap.comp_apply, SchauderBasis.proj_apply, map_sum,
    FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  simp [UnconditionalSchauderBasis.coe_toSchauderBasis,
    UnconditionalSchauderBasis.toSchauderBasis_coord, CombSpace.basis_apply,
    CombSpace.basis_coord, dualToSeq_apply, mul_comm]

/-- Weak$^*$ convergence of the partial dual coordinate expansions
$\sum_{n=0}^{N-1} f(e_n) e_n^* \xrightarrow{w^*} f$ in $X_{\mathcal{F}}^*$ (`ZOO-fin.tex:282`). -/
theorem tendsto_toWeakDual_sum_dualToSeq (ℱ : Set (Set ℕ)) [IsFHC ℱ]
    (f : StrongDual ℝ (CombSpace ℱ)) :
    Tendsto (fun N : ℕ ↦ StrongDual.toWeakDual
      (∑ n ∈ Finset.range N, dualToSeq ℱ f n • CombSpace.coordCLM ℱ n))
      atTop (𝓝 (StrongDual.toWeakDual f)) := by
  rw [tendsto_iff_forall_eval_tendsto_topDualPairing]
  intro x
  have htend := SchauderBasis.tendsto_proj (CombSpace.basis ℱ).toSchauderBasis x
  have hf_sum := (f.continuous.tendsto x).comp htend
  refine hf_sum.congr fun N ↦ ?_
  have hcomp := congrArg (fun g : StrongDual ℝ (CombSpace ℱ) ↦ g x)
    (comp_proj_eq_sum_dualToSeq ℱ f N)
  change f (((CombSpace.basis ℱ).toSchauderBasis.proj N) x) =
    (∑ n ∈ Finset.range N, dualToSeq ℱ f n • CombSpace.coordCLM ℱ n) x
  exact hcomp

/-- Equivalence of shrinkingness of $(e_n)$ in $X_{\mathcal{F}}$ and norm convergence of
$\sum_{n=0}^{N-1} f(e_n) e_n^*$ for all $f \in X_{\mathcal{F}}^*$ (`ZOO-fin.tex:282–283`). -/
theorem isShrinking_basis_iff_tendsto_sum_dualToSeq (ℱ : Set (Set ℕ)) [IsFHC ℱ] :
    (CombSpace.basis ℱ).toSchauderBasis.IsShrinking ↔
      ∀ f : StrongDual ℝ (CombSpace ℱ),
        Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, dualToSeq ℱ f n • CombSpace.coordCLM ℱ n)
          atTop (𝓝 f) := by
  rw [SchauderBasis.isShrinking_iff_tendsto_comp_proj]
  exact forall_congr' fun f ↦ by simp_rw [comp_proj_eq_sum_dualToSeq]

/-- Remark 2.2 (`ZOO-fin.tex:282–283`): $\mathcal{F} \in \mathrm{FHC}(\mathbb{N})$ is compact if
and only if $(e_n)$ is a shrinking basis of $X_{\mathcal{F}}$. -/
theorem isCantorCompact_iff_isShrinking_basis (ℱ : Set (Set ℕ)) [IsFHC ℱ] :
    IsCantorCompact ℱ ↔ (CombSpace.basis ℱ).toSchauderBasis.IsShrinking := by
  refine ⟨fun hcomp ↦ ?_, fun hsh ↦ ?_⟩
  · by_contra hns
    obtain ⟨N, -, ⟨e⟩⟩ :=
      (CombSpace.basis ℱ).exists_closedComplemented_equiv_lp_one_of_not_isShrinking hns
    have hcopy : NormedSpace.ContainsCopy ℝ ℓ^1(ℕ, ℝ) (CombSpace ℱ) :=
      (NormedSpace.ContainsCopy.of_continuousLinearEquiv e.symm).of_submodule
    exact (isCantorCompact_iff_not_containsCopy_lp_one ℱ).mp hcomp hcopy
  · by_contra hncomp
    classical
    rw [isCantorCompact_iff_cantorClosure_subset_finiteSubsets, Set.not_subset] at hncomp
    obtain ⟨A, hA_cl, hA_not_fin⟩ := hncomp
    have hA_inf : A.Infinite := fun hfin ↦ hA_not_fin (mem_finiteSubsets_iff.mpr hfin)
    let σ : ℕ → ℝ := fun k ↦ if k ∈ A then 1 else 0
    have hσ_val : ∀ k, σ k ∈ ({-1, 0, 1} : Set ℝ) := fun k ↦ by
      dsimp only [σ]; split_ifs <;> simp
    have hσ_supp : Function.support σ = A := by ext k; simp [σ]
    let f : StrongDual ℝ (CombSpace ℱ) := signedFunc ℱ σ hσ_val (hσ_supp ▸ hA_cl)
    have htend := (isShrinking_basis_iff_tendsto_sum_dualToSeq ℱ).mp hsh f
    rw [Metric.tendsto_atTop] at htend
    obtain ⟨N₀, hN₀⟩ := htend (1 / 2) (by positivity)
    have hex_ge : ∃ k ∈ A, N₀ ≤ k := by
      by_contra hall; push Not at hall
      exact hA_inf ((finite_lt_nat N₀).subset fun k hk ↦ hall k hk)
    obtain ⟨k, hkA, hkN₀⟩ := hex_ge
    have hdist := hN₀ N₀ le_rfl
    rw [dist_eq_norm'] at hdist
    have heval : ‖f - ∑ n ∈ Finset.range N₀, dualToSeq ℱ f n • CombSpace.coordCLM ℱ n‖ ≥
        |(f - ∑ n ∈ Finset.range N₀, dualToSeq ℱ f n • CombSpace.coordCLM ℱ n)
          (CombSpace.basisVec ℱ k)| := by
      simpa [CombSpace.norm_basisVec] using ContinuousLinearMap.le_opNorm
        (f - ∑ n ∈ Finset.range N₀, dualToSeq ℱ f n • CombSpace.coordCLM ℱ n)
        (CombSpace.basisVec ℱ k)
    have hval1 : f (CombSpace.basisVec ℱ k) = 1 := by
      rw [← dualToSeq_apply ℱ f k, dualToSeq_signedFunc]
      simp [σ, hkA]
    have hval0 : (∑ n ∈ Finset.range N₀, dualToSeq ℱ f n • CombSpace.coordCLM ℱ n)
        (CombSpace.basisVec ℱ k) = 0 := by
      rw [FunLike.coe_sum, Finset.sum_apply]
      refine Finset.sum_eq_zero fun n hn ↦ ?_
      have hnk : n ≠ k := by have := Finset.mem_range.mp hn; omega
      simp [CombSpace.coordCLM_apply, CombSpace.basisVec_apply_of_ne ℱ hnk]
    rw [FunLike.coe_sub, Pi.sub_apply, hval1, hval0, sub_zero, abs_one] at heval
    linarith

end Remark22

end Papers.arxiv_2404_01733


