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

public import Papers.arxiv_2404_01733.L2Prerequisite
public import Papers.arxiv_2404_01733.NoEllOne
public import Papers.arxiv_2404_01733.SpoiledFarahRepair

import Mathlib.Logic.Equiv.Finset

/-!
# Section 4.G: Universal Families and Pełczyński's Universal Space (`ZOO-fin.tex:753–800`)

This module formalizes Section 4.G (*Universal families and spaces*) of *The zoo of combinatorial
Banach spaces* (`arXiv:2404.01733`) under standard Lean axioms:

1. **Universal families (`IsUniversalFHC`, `ZOO-fin.tex:756`)**: families $\mathcal{P} \in
   \mathrm{FHC}(\mathbb{N})$ into which every $\mathcal{G} \in \mathrm{FHC}(\mathbb{N})$ embeds as a
   restriction, together with $1$-complemented isometric embeddings $X_{\mathcal{G}}
   \hookrightarrow_c X_{\mathcal{P}}$.
2. **Extension property EP (`HasExtensionProperty`, Definition 4.15, `ZOO-fin.tex:758–760`)** and
   **Proposition 4.16 (`\label{fraise}`, `ZOO-fin.tex:762–777`)**:
   - `(a)` explicit Fraïssé construction `fraisseFamily` satisfying `HasExtensionProperty`;
   - `(b)` `HasExtensionProperty.isUniversalFHC`: EP implies universality;
   - `(c)` `HasExtensionProperty.exists_equiv`: any two families with EP are isomorphic via a
     permutation $\pi : \mathbb{N} \simeq \mathbb{N}$ (hence $X_{\mathcal{P}} \simeq_{\mathrm{isom}}
     X_{\mathcal{G}}$).
3. **Corollary 4.17 (`ZOO-fin.tex:781–785`)**: for any universal $\mathcal{P}$, $X_{\mathcal{P}}$
   contains complemented copies of all Banach spaces with an $\mathbb{N}$-indexed unconditional
   Schauder basis (`IsUniversalFHC.isComplementedSubspaceIso_of_unconditionalBasis`), is
   $c_0$-stable (`IsUniversalFHC.nonempty_continuousLinearEquiv_c0DirectSum`), and is isomorphic to
   every Pełczyński complementably-universal unconditional space
   (`IsUniversalFHC.nonempty_continuousLinearEquiv_of_pelczynskiUniversal`).
4. **Remark 4.19 (`ZOO-fin.tex:792–796`)**: for every $\mathcal{F} \in \mathrm{FHC}(\mathbb{N})$
   (in particular every universal $\mathcal{P}$), the canonical basis $(e_n)$ of $X_{\mathcal{F}}$
   is **not** permutatively equivalent to any universal unconditional basis
   (`not_isPermutativelyEquivalent_combSpace_basis_of_isUniversal`).

## Main declarations

- `Papers.arxiv_2404_01733.IsUniversalFHC`,
  `Papers.arxiv_2404_01733.IsUniversalFHC.isComplementedSubspaceIso_combSpace`
- `Papers.arxiv_2404_01733.HasExtensionProperty`,
  `Papers.arxiv_2404_01733.fraisseFamily`,
  `Papers.arxiv_2404_01733.hasExtensionProperty_fraisseFamily`,
  `Papers.arxiv_2404_01733.HasExtensionProperty.isUniversalFHC`,
  `Papers.arxiv_2404_01733.HasExtensionProperty.exists_equiv`
- `Papers.arxiv_2404_01733.IsUniversalFHC.isComplementedSubspaceIso_of_unconditionalBasis`,
  `Papers.arxiv_2404_01733.IsUniversalFHC.nonempty_continuousLinearEquiv_c0DirectSum`,
  `Papers.arxiv_2404_01733.IsUniversalFHC.nonempty_continuousLinearEquiv_of_pelczynskiUniversal`
- `Papers.arxiv_2404_01733.not_isPermutativelyEquivalent_combSpace_basis_of_isUniversal`

## Source correspondence

- `ZOO-fin.tex`, lines 753–800 (`arXiv:2404.01733`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2404_01733

open Filter Function Set Topology
open scoped BigOperators ENNReal NNReal lp ZeroAtInfty

/-! ### 1. Embeddings Induced by Injective Maps and Universal Families (`ZOO-fin.tex:756`) -/

section InjEmbedding

private def pushZeroSeq (e : ℕ → ℕ) (y : ℕ → ℝ) (k : ℕ) : ℝ := by
  classical exact if h : ∃ n : ℕ, e n = k then y h.choose else 0

private theorem pushZeroSeq_apply_image {e : ℕ → ℕ} (he : Injective e) (y : ℕ → ℝ) (n : ℕ) :
    pushZeroSeq e y (e n) = y n := by
  classical
  have hex : ∃ m : ℕ, e m = e n := ⟨n, rfl⟩
  have hch : hex.choose = n := he hex.choose_spec
  simp [pushZeroSeq, hex, hch]

private theorem pushZeroSeq_apply_of_notMem {e : ℕ → ℕ} (y : ℕ → ℝ) {k : ℕ}
    (hk : k ∉ Set.range e) : pushZeroSeq e y k = 0 := by
  classical
  have hnot : ¬ ∃ n : ℕ, e n = k := hk
  simp [pushZeroSeq, hnot]

/-- Linear isometric embedding $X_{\mathcal{G}} \hookrightarrow X_{\mathcal{P}}$ induced by an
injective map $e : \mathbb{N} \to \mathbb{N}$ satisfying $G \in \mathcal{G} \iff e[G] \in
\mathcal{P}$. -/
def CombSpace.embedOfInjLI {𝒢 𝒬 : Set (Set ℕ)} [IsFHC 𝒢] [IsFHC 𝒬] {e : ℕ → ℕ}
    (he : Injective e) (hiff : ∀ G : Set ℕ, G ∈ 𝒢 ↔ e '' G ∈ 𝒬) :
    CombSpace 𝒢 →ₗᵢ[ℝ] CombSpace 𝒬 := by
  classical
  have hnorm_eq (y : ℕ → ℝ) (E₀ : Finset ℕ) :
      combENorm 𝒬 (coordProj ((E₀.image e : Finset ℕ) : Set ℕ)ᶜ (pushZeroSeq e y)) =
        combENorm 𝒢 (coordProj (E₀ : Set ℕ)ᶜ y) := by
    let E : Finset ℕ := E₀.image e
    rw [combENorm_eq_iSup_of_forall_finite (fun _ hP ↦ IsFHC.finite hP),
      combENorm_eq_iSup_of_forall_finite (fun _ hG ↦ IsFHC.finite hG)]
    refine le_antisymm (iSup₂_le fun P hP ↦ ?_) (iSup₂_le fun G hG ↦ ?_)
    · let Gf : Finset ℕ := P.preimage e he.injOn
      have himg_sub : e '' (Gf : Set ℕ) ⊆ (P : Set ℕ) := by
        rintro _ ⟨n, hn, rfl⟩
        exact Finset.mem_preimage.mp hn
      have hGf_mem : (Gf : Set ℕ) ∈ 𝒢 :=
        (hiff _).mpr (IsHereditary.subset_mem himg_sub hP)
      have hsum : ∑ k ∈ P, |coordProj (E : Set ℕ)ᶜ (pushZeroSeq e y) k| =
          ∑ n ∈ Gf, |coordProj (E₀ : Set ℕ)ᶜ y n| := by
        have hfilt : ∑ k ∈ P, |coordProj (E : Set ℕ)ᶜ (pushZeroSeq e y) k| =
            ∑ k ∈ P.filter (· ∈ Set.range e),
              |coordProj (E : Set ℕ)ᶜ (pushZeroSeq e y) k| := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          split_ifs with hkr
          · rfl
          · by_cases hkE : k ∈ (E : Set ℕ)ᶜ
            · rw [coordProj_apply_of_mem hkE, pushZeroSeq_apply_of_notMem y hkr, abs_zero]
            · rw [coordProj_apply_of_notMem hkE, abs_zero]
        rw [hfilt]
        have hbij : P.filter (· ∈ Set.range e) = Gf.image e := by
          ext k
          simp only [Gf, Finset.mem_filter, Set.mem_range, Finset.mem_image, Finset.mem_preimage]
          exact ⟨fun ⟨hkP, n, hne⟩ ↦ ⟨n, hne ▸ hkP, hne⟩,
            fun ⟨n, hnP, hne⟩ ↦ ⟨hne ▸ hnP, n, hne⟩⟩
        rw [hbij, Finset.sum_image he.injOn]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        by_cases hnE₀ : n ∈ E₀
        · have heE : e n ∉ (E : Set ℕ)ᶜ :=
            not_not.mpr (Finset.mem_coe.mpr (Finset.mem_image_of_mem e hnE₀))
          have hnE₀' : n ∉ (E₀ : Set ℕ)ᶜ := not_not.mpr (Finset.mem_coe.mpr hnE₀)
          rw [coordProj_apply_of_notMem heE, coordProj_apply_of_notMem hnE₀']
        · have heE : e n ∈ (E : Set ℕ)ᶜ := by
            rw [mem_compl_iff, Finset.mem_coe]
            intro hmem
            rcases Finset.mem_image.mp hmem with ⟨m, hmE₀, hme⟩
            exact hnE₀ (he hme ▸ hmE₀)
          have hnE₀' : n ∈ (E₀ : Set ℕ)ᶜ := Finset.mem_coe.not.mpr hnE₀
          rw [coordProj_apply_of_mem heE, pushZeroSeq_apply_image he, coordProj_apply_of_mem hnE₀']
      rw [hsum]
      exact le_iSup₂_of_le Gf hGf_mem le_rfl
    · let P : Finset ℕ := G.image e
      have hP_mem : (P : Set ℕ) ∈ 𝒬 := by
        rw [Finset.coe_image]
        exact (hiff (G : Set ℕ)).mp hG
      have hsum : ∑ n ∈ G, |coordProj (E₀ : Set ℕ)ᶜ y n| =
          ∑ k ∈ P, |coordProj (E : Set ℕ)ᶜ (pushZeroSeq e y) k| := by
        rw [Finset.sum_image he.injOn]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        by_cases hnE₀ : n ∈ E₀
        · have heE : e n ∉ (E : Set ℕ)ᶜ :=
            not_not.mpr (Finset.mem_coe.mpr (Finset.mem_image_of_mem e hnE₀))
          have hnE₀' : n ∉ (E₀ : Set ℕ)ᶜ := not_not.mpr (Finset.mem_coe.mpr hnE₀)
          rw [coordProj_apply_of_notMem hnE₀', coordProj_apply_of_notMem heE]
        · have heE : e n ∈ (E : Set ℕ)ᶜ := by
            rw [mem_compl_iff, Finset.mem_coe]
            intro hmem
            rcases Finset.mem_image.mp hmem with ⟨m, hmE₀, hme⟩
            exact hnE₀ (he hme ▸ hmE₀)
          have hnE₀' : n ∈ (E₀ : Set ℕ)ᶜ := Finset.mem_coe.not.mpr hnE₀
          rw [coordProj_apply_of_mem hnE₀', coordProj_apply_of_mem heE, pushZeroSeq_apply_image he]
      rw [hsum]
      exact le_iSup₂_of_le P hP_mem le_rfl
  refine
    { toFun := fun y ↦ ⟨pushZeroSeq e y, isExhMem_iff_forall_pos.mpr fun ε hε ↦ by
        obtain ⟨E₀, hE₀⟩ := isExhMem_iff_forall_pos.mp y.isExhMem ε hε
        exact ⟨E₀.image e, (hnorm_eq y E₀).trans_lt hE₀⟩⟩
      map_add' := fun x y ↦ by
        ext k
        by_cases hk : k ∈ Set.range e
        · rcases hk with ⟨n, rfl⟩
          simp [pushZeroSeq_apply_image he]
        · simp [pushZeroSeq_apply_of_notMem _ hk]
      map_smul' := fun c x ↦ by
        ext k
        by_cases hk : k ∈ Set.range e
        · rcases hk with ⟨n, rfl⟩
          simp [pushZeroSeq_apply_image he]
        · simp [pushZeroSeq_apply_of_notMem _ hk]
      norm_map' := fun y ↦ by
        rw [CombSpace.norm_def, CombSpace.norm_def]
        congr 1
        simpa using hnorm_eq y ∅ }

@[simp]
theorem CombSpace.embedOfInjLI_apply_image {𝒢 𝒬 : Set (Set ℕ)} [IsFHC 𝒢] [IsFHC 𝒬] {e : ℕ → ℕ}
    (he : Injective e) (hiff : ∀ G : Set ℕ, G ∈ 𝒢 ↔ e '' G ∈ 𝒬) (y : CombSpace 𝒢) (n : ℕ) :
    CombSpace.embedOfInjLI he hiff y (e n) = y n :=
  pushZeroSeq_apply_image he y n

theorem CombSpace.embedOfInjLI_apply_of_notMem {𝒢 𝒬 : Set (Set ℕ)} [IsFHC 𝒢] [IsFHC 𝒬]
    {e : ℕ → ℕ} (he : Injective e) (hiff : ∀ G : Set ℕ, G ∈ 𝒢 ↔ e '' G ∈ 𝒬)
    (y : CombSpace 𝒢) {k : ℕ} (hk : k ∉ Set.range e) :
    CombSpace.embedOfInjLI he hiff y k = 0 :=
  pushZeroSeq_apply_of_notMem y hk

@[simp]
theorem CombSpace.embedOfInjLI_basisVec {𝒢 𝒬 : Set (Set ℕ)} [IsFHC 𝒢] [IsFHC 𝒬] {e : ℕ → ℕ}
    (he : Injective e) (hiff : ∀ G : Set ℕ, G ∈ 𝒢 ↔ e '' G ∈ 𝒬) (n : ℕ) :
    CombSpace.embedOfInjLI he hiff (CombSpace.basisVec 𝒢 n) = CombSpace.basisVec 𝒬 (e n) := by
  ext k
  by_cases hk : k ∈ Set.range e
  · rcases hk with ⟨m, rfl⟩
    rw [CombSpace.embedOfInjLI_apply_image he hiff]
    by_cases hmn : m = n
    · subst hmn; simp
    · rw [CombSpace.basisVec_apply_of_ne _ hmn, CombSpace.basisVec_apply_of_ne _ (he.ne hmn)]
  · rw [CombSpace.embedOfInjLI_apply_of_notMem he hiff _ hk]
    have hne : k ≠ e n := fun h ↦ hk ⟨n, h.symm⟩
    rw [CombSpace.basisVec_apply_of_ne _ hne]

/-- Norm-$1$ coordinate pullback $X_{\mathcal{P}} \toL[\mathbb{R}] X_{\mathcal{G}}$ left-inverse to
`CombSpace.embedOfInjLI`. -/
def CombSpace.retractOfInjCLM {𝒢 𝒬 : Set (Set ℕ)} [IsFHC 𝒢] [IsFHC 𝒬] {e : ℕ → ℕ}
    (he : Injective e) (hiff : ∀ G : Set ℕ, G ∈ 𝒢 ↔ e '' G ∈ 𝒬) :
    CombSpace 𝒬 →L[ℝ] CombSpace 𝒢 := by
  classical
  have hle_tail (x : CombSpace 𝒬) (E₀ : Finset ℕ) :
      combENorm 𝒢 (coordProj ((E₀.preimage e he.injOn : Finset ℕ) : Set ℕ)ᶜ (fun n ↦ x (e n))) ≤
        combENorm 𝒬 (coordProj (E₀ : Set ℕ)ᶜ x) := by
    let E : Finset ℕ := E₀.preimage e he.injOn
    rw [combENorm_eq_iSup_of_forall_finite (fun _ hG ↦ IsFHC.finite hG),
      combENorm_eq_iSup_of_forall_finite (fun _ hP ↦ IsFHC.finite hP)]
    refine iSup₂_le fun G hG ↦ ?_
    let P : Finset ℕ := G.image e
    have hP_mem : (P : Set ℕ) ∈ 𝒬 := by
      rw [Finset.coe_image]; exact (hiff (G : Set ℕ)).mp hG
    have hsum : ∑ n ∈ G, |coordProj (E : Set ℕ)ᶜ (fun m ↦ x (e m)) n| =
        ∑ k ∈ P, |coordProj (E₀ : Set ℕ)ᶜ x k| := by
      rw [Finset.sum_image he.injOn]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      by_cases hnE : n ∈ E
      · have hnE' : n ∉ (E : Set ℕ)ᶜ := not_not.mpr (Finset.mem_coe.mpr hnE)
        have heE₀ : e n ∉ (E₀ : Set ℕ)ᶜ :=
          not_not.mpr (Finset.mem_coe.mpr (Finset.mem_preimage.mp hnE))
        rw [coordProj_apply_of_notMem hnE', coordProj_apply_of_notMem heE₀]
      · have hnE' : n ∈ (E : Set ℕ)ᶜ := Finset.mem_coe.not.mpr hnE
        have heE₀ : e n ∈ (E₀ : Set ℕ)ᶜ := by
          rw [mem_compl_iff, Finset.mem_coe]
          intro hmem
          exact hnE (Finset.mem_preimage.mpr hmem)
        rw [coordProj_apply_of_mem hnE', coordProj_apply_of_mem heE₀]
    rw [hsum]
    exact le_iSup₂_of_le P hP_mem le_rfl
  exact LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨fun n ↦ x (e n), isExhMem_iff_forall_pos.mpr fun ε hε ↦ by
        obtain ⟨E₀, hE₀⟩ := isExhMem_iff_forall_pos.mp x.isExhMem ε hε
        exact ⟨E₀.preimage e he.injOn, (hle_tail x E₀).trans_lt hE₀⟩⟩
      map_add' := fun _ _ ↦ by ext n; rfl
      map_smul' := fun _ _ ↦ by ext n; rfl }
    1
    fun x ↦ by
      rw [one_mul, CombSpace.norm_def, CombSpace.norm_def]
      exact ENNReal.toReal_mono x.combENorm_ne_top (by simpa using hle_tail x ∅)

@[simp]
theorem CombSpace.retractOfInjCLM_comp_embedOfInjLI {𝒢 𝒬 : Set (Set ℕ)} [IsFHC 𝒢] [IsFHC 𝒬]
    {e : ℕ → ℕ} (he : Injective e) (hiff : ∀ G : Set ℕ, G ∈ 𝒢 ↔ e '' G ∈ 𝒬) :
    (CombSpace.retractOfInjCLM he hiff).comp
      (CombSpace.embedOfInjLI he hiff).toContinuousLinearMap =
      ContinuousLinearMap.id ℝ (CombSpace 𝒢) := by
  ext y n
  exact CombSpace.embedOfInjLI_apply_image he hiff y n

/-- **Universal hereditary finite cover (`ZOO-fin.tex:756`)**: $\mathcal{P} \in \mathrm{FHC}$ such
that every $\mathcal{G} \in \mathrm{FHC}(\mathbb{N})$ embeds as an induced restriction via an
injective map $e : \mathbb{N} \to \mathbb{N}$. -/
def IsUniversalFHC (𝒬 : Set (Set ℕ)) : Prop :=
  IsFHC 𝒬 ∧ ∀ 𝒢 : Set (Set ℕ), IsFHC 𝒢 →
    ∃ e : ℕ → ℕ, Injective e ∧ ∀ G : Set ℕ, G ∈ 𝒢 ↔ e '' G ∈ 𝒬

theorem isUniversalFHC_def (𝒬 : Set (Set ℕ)) :
    IsUniversalFHC 𝒬 = (IsFHC 𝒬 ∧ ∀ 𝒢 : Set (Set ℕ), IsFHC 𝒢 →
      ∃ e : ℕ → ℕ, Injective e ∧ ∀ G : Set ℕ, G ∈ 𝒢 ↔ e '' G ∈ 𝒬) := by rfl

theorem IsUniversalFHC.isFHC {𝒬 : Set (Set ℕ)} (h𝒬 : IsUniversalFHC 𝒬) : IsFHC 𝒬 :=
  And.left h𝒬

/-- If $\mathcal{P}$ is universal, then $X_{\mathcal{P}}$ contains a complemented isometric copy of
$X_{\mathcal{G}}$ for every $\mathcal{G} \in \mathrm{FHC}(\mathbb{N})$ (`ZOO-fin.tex:756`). -/
theorem IsUniversalFHC.isComplementedSubspaceIso_combSpace {𝒬 : Set (Set ℕ)}
    (h𝒬 : IsUniversalFHC 𝒬) (𝒢 : Set (Set ℕ)) [h𝒢 : IsFHC 𝒢] :
    let _ : IsCover 𝒬 := h𝒬.isFHC.toIsCover
    ContinuousLinearMap.IsComplementedSubspaceIso ℝ (CombSpace 𝒢) (CombSpace 𝒬) := by
  let _ : IsFHC 𝒬 := h𝒬.isFHC
  obtain ⟨e, he, hiff⟩ := And.right h𝒬 𝒢 h𝒢
  exact ContinuousLinearMap.isComplementedSubspaceIso_iff.mpr
    ⟨(CombSpace.embedOfInjLI he hiff).toContinuousLinearMap,
      CombSpace.retractOfInjCLM he hiff,
      CombSpace.retractOfInjCLM_comp_embedOfInjLI he hiff⟩

end InjEmbedding

/-! ### 2. Definition 4.15 & Proposition 4.16 (`\label{fraise}`, `ZOO-fin.tex:758–777`) -/

section FraisseEP

/-- **Definition 4.15 (`ZOO-fin.tex:758–760`)**: $\mathcal{P} \in \mathrm{FHC}(\mathbb{N})$
satisfies the **extension property (EP)** if for every finite set $E \subseteq \mathbb{N}$, every
hereditary cover $\mathcal{H}$ of $E$, every subset $E_0 \subseteq E$, and every injective
isomorphism $\alpha_0 : E_0 \to \mathbb{N}$ between $\mathcal{H} \upharpoonright E_0$ and
$\mathcal{P} \upharpoonright \alpha_0[E_0]$, there is an injective isomorphism $\alpha : E \to
\mathbb{N}$ between $\mathcal{H}$ and $\mathcal{P} \upharpoonright \alpha[E]$ extending
$\alpha_0$. -/
def HasExtensionProperty (𝒬 : Set (Set ℕ)) : Prop :=
  IsFHC 𝒬 ∧ ∀ (E : Finset ℕ) (ℋ : Set (Set E)), IsFHC ℋ →
    ∀ (E₀ : Finset E) (α₀ : E₀ → ℕ), Injective α₀ →
      (∀ S : Set E₀, Subtype.val '' S ∈ ℋ ↔ α₀ '' S ∈ 𝒬) →
      ∃ α : E → ℕ, Injective α ∧ (∀ z : E₀, α z.1 = α₀ z) ∧
        ∀ S : Set E, S ∈ ℋ ↔ α '' S ∈ 𝒬

theorem hasExtensionProperty_def (𝒬 : Set (Set ℕ)) :
    HasExtensionProperty 𝒬 = (IsFHC 𝒬 ∧ ∀ (E : Finset ℕ) (ℋ : Set (Set E)), IsFHC ℋ →
      ∀ (E₀ : Finset E) (α₀ : E₀ → ℕ), Injective α₀ →
        (∀ S : Set E₀, Subtype.val '' S ∈ ℋ ↔ α₀ '' S ∈ 𝒬) →
        ∃ α : E → ℕ, Injective α ∧ (∀ z : E₀, α z.1 = α₀ z) ∧
          ∀ S : Set E, S ∈ ℋ ↔ α '' S ∈ 𝒬) := by rfl

/-- One-point extension property (`ZOO-fin.tex:769`): given $S_0 \in [\mathbb{N}]^{<\infty}$ and a
downward-closed neighborhood family $C \subseteq \mathcal{P} \cap \mathcal{P}(S_0)$ containing
$\emptyset$, there exists $w \notin S_0$ such that for all $A \subseteq S_0$,
$\mathrm{insert}\;w\;A \in \mathcal{P} \iff A \in C$. -/
private def HasOnePointEP (𝒬 : Set (Set ℕ)) : Prop :=
  IsFHC 𝒬 ∧ ∀ (S₀ : Finset ℕ) (C : Finset (Finset ℕ)),
    ∅ ∈ C → (∀ A ∈ C, A ⊆ S₀ ∧ (A : Set ℕ) ∈ 𝒬 ∧ ∀ B ⊆ A, B ∈ C) →
    ∃ w : ℕ, w ∉ S₀ ∧ ∀ A ⊆ S₀, ((insert w A : Finset ℕ) : Set ℕ) ∈ 𝒬 ↔ A ∈ C

/-- Reduction of general finite extensions to one-point extensions (`ZOO-fin.tex:769`). -/
private theorem hasExtensionProperty_of_hasOnePointEP {𝒬 : Set (Set ℕ)} (h1 : HasOnePointEP 𝒬) :
    HasExtensionProperty 𝒬 := by
  let _ : IsFHC 𝒬 := h1.1
  refine ⟨h1.1, fun E ℋ hℋ ↦ ?_⟩
  suffices hind : ∀ (k : ℕ) (E₀ : Finset E) (_ : (Finset.univ \ E₀).card = k) (α₀ : E₀ → ℕ),
      Injective α₀ → (∀ S : Set E₀, Subtype.val '' S ∈ ℋ ↔ α₀ '' S ∈ 𝒬) →
      ∃ α : E → ℕ, Injective α ∧ (∀ z : E₀, α z.1 = α₀ z) ∧ ∀ S : Set E, S ∈ ℋ ↔ α '' S ∈ 𝒬 by
    intro E₀ α₀ hα₀ hrel
    exact hind (Finset.univ \ E₀).card E₀ rfl α₀ hα₀ hrel
  intro k
  induction k with
  | zero =>
    intro E₀ hcard α₀ hα₀ hrel
    have hall : ∀ x : E, x ∈ E₀ := by
      intro x
      by_contra hx
      have hne : (Finset.univ \ E₀).Nonempty := ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩⟩
      exact ( hne.card_pos.ne' ) hcard
    let α : E → ℕ := fun x ↦ α₀ ⟨x, hall x⟩
    refine ⟨α, fun x y hxy ↦ congrArg Subtype.val (hα₀ hxy), fun z ↦ rfl, fun S ↦ ?_⟩
    let S₀ : Set E₀ := {z : E₀ | z.1 ∈ S}
    have hS_eq : Subtype.val '' S₀ = S := by
      ext x
      exact ⟨fun ⟨z, hzS, hzx⟩ ↦ hzx ▸ hzS, fun hxS ↦ ⟨⟨x, hall x⟩, hxS, rfl⟩⟩
    have hα_eq : α₀ '' S₀ = α '' S := by
      ext m
      exact ⟨fun ⟨z, hzS, hmz⟩ ↦ ⟨z.1, hzS, hmz⟩, fun ⟨x, hxS, hmx⟩ ↦ ⟨⟨x, hall x⟩, hxS, hmx⟩⟩
    have hgoal := hrel S₀
    rwa [hS_eq, hα_eq] at hgoal
  | succ m ih =>
    classical
    intro E₀ hcard α₀ hα₀ hrel
    have hne : (Finset.univ \ E₀).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨x₀, hx₀_diff⟩ := hne
    have hx₀_not : x₀ ∉ E₀ := (Finset.mem_sdiff.mp hx₀_diff).2
    let S₀ : Finset ℕ := Finset.univ.image α₀
    let inv₀ (n : ℕ) (hn : n ∈ S₀) : E₀ := (Finset.mem_image.mp hn).choose
    have hinv₀_spec (n : ℕ) (hn : n ∈ S₀) : α₀ (inv₀ n hn) = n :=
      (Finset.mem_image.mp hn).choose_spec.2
    let preSet (A : Finset ℕ) : Set E :=
      insert x₀ {y : E | ∃ hy : y ∈ E₀, α₀ ⟨y, hy⟩ ∈ A}
    let C : Finset (Finset ℕ) :=
      S₀.powerset.filter (fun A ↦ preSet A ∈ ℋ)
    have hempty_C : ∅ ∈ C := by
      rw [Finset.mem_filter]
      refine ⟨Finset.empty_mem_powerset S₀, ?_⟩
      have hp : preSet ∅ = ({x₀} : Set E) := by ext y; simp [preSet]
      rw [hp]
      exact @IsFHC.singleton_mem _ _ hℋ x₀
    have hC_props : ∀ A ∈ C, A ⊆ S₀ ∧ (A : Set ℕ) ∈ 𝒬 ∧ ∀ B ⊆ A, B ∈ C := by
      intro A hAC
      rcases Finset.mem_filter.mp hAC with ⟨hAS₀_pow, hpreA⟩
      have hAS₀ : A ⊆ S₀ := Finset.mem_powerset.mp hAS₀_pow
      have hA_mem : (A : Set ℕ) ∈ 𝒬 := by
        let SA : Set E₀ := {z : E₀ | α₀ z ∈ A}
        have hα_SA : α₀ '' SA = (A : Set ℕ) := by
          ext n
          simp only [SA, mem_image, Finset.mem_coe]
          refine ⟨fun ⟨z, hz, hzn⟩ ↦ hzn ▸ hz, fun hnA ↦ ?_⟩
          have hnS₀ : n ∈ S₀ := hAS₀ hnA
          refine ⟨inv₀ n hnS₀, ?_, hinv₀_spec n hnS₀⟩
          change α₀ (inv₀ n hnS₀) ∈ A
          rwa [hinv₀_spec n hnS₀]
        have hsub_pre : Subtype.val '' SA ⊆ preSet A := by
          rintro _ ⟨z, hz, rfl⟩
          exact mem_insert_of_mem x₀ ⟨z.2, hz⟩
        rw [← hα_SA, ← hrel SA]
        exact hℋ.toIsHereditary.subset_mem hsub_pre hpreA
      refine ⟨hAS₀, hA_mem, fun B hBA ↦ Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
        (hBA.trans hAS₀), hℋ.toIsHereditary.subset_mem ?_ hpreA⟩⟩
      intro y hy
      rcases mem_insert_iff.mp hy with hyx | ⟨hyE₀, hyB⟩
      · rw [hyx]
        exact mem_insert x₀ _
      · exact mem_insert_of_mem x₀ ⟨hyE₀, hBA hyB⟩
    obtain ⟨w, hw_not_S₀, hw_iff⟩ := h1.2 S₀ C hempty_C hC_props
    let E₁ : Finset E := insert x₀ E₀
    have hcard₁ : (Finset.univ \ E₁).card = m := by
      have hsdiff : Finset.univ \ E₁ = (Finset.univ \ E₀).erase x₀ := by
        ext y
        simp only [E₁, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert, Finset.mem_univ,
          true_and, not_or]
      rw [hsdiff, Finset.card_erase_of_mem hx₀_diff, hcard]
      rfl
    let α₁ : E₁ → ℕ := fun z ↦ if hz : z.1 ∈ E₀ then α₀ ⟨z.1, hz⟩ else w
    have hα₁_inj : Injective α₁ := by
      intro z₁ z₂ heq
      dsimp only [α₁] at heq
      by_cases h₁ : z₁.1 ∈ E₀ <;> by_cases h₂ : z₂.1 ∈ E₀ <;>
        simp only [h₁, h₂, ↓reduceDIte] at heq
      · have hval : z₁.1 = z₂.1 := congrArg (Subtype.val : E₀ → E) (hα₀ heq)
        exact Subtype.ext hval
      · exact absurd (heq ▸ Finset.mem_image_of_mem α₀ (Finset.mem_univ (⟨z₁.1, h₁⟩ : E₀)))
          hw_not_S₀
      · exact absurd (heq.symm ▸ Finset.mem_image_of_mem α₀ (Finset.mem_univ (⟨z₂.1, h₂⟩ : E₀)))
          hw_not_S₀
      · have hz₁ : z₁.1 = x₀ := (Finset.mem_insert.mp z₁.2).resolve_right h₁
        have hz₂ : z₂.1 = x₀ := (Finset.mem_insert.mp z₂.2).resolve_right h₂
        exact Subtype.ext (hz₁.trans hz₂.symm)
    have hrel₁ (T : Set E₁) : Subtype.val '' T ∈ ℋ ↔ α₁ '' T ∈ 𝒬 := by
      let T₀ : Set E₀ := {z : E₀ | (⟨z.1, Finset.mem_insert_of_mem z.2⟩ : E₁) ∈ T}
      by_cases hxT : (⟨x₀, Finset.mem_insert_self x₀ E₀⟩ : E₁) ∈ T
      · let A : Finset ℕ := (T₀.toFinset).image α₀
        have hAS₀ : A ⊆ S₀ := fun n hn ↦ by
          rcases Finset.mem_image.mp hn with ⟨z, _, rfl⟩
          exact Finset.mem_image_of_mem α₀ (Finset.mem_univ z)
        have hT_eq : Subtype.val '' T = preSet A := by
          ext y
          simp only [preSet, A, T₀, mem_image, mem_insert_iff, Finset.mem_image, Set.mem_toFinset]
          constructor
          · rintro ⟨w, hwT, rfl⟩
            rcases Finset.mem_insert.mp w.2 with hwx | hy'E₀
            · exact Or.inl hwx
            · exact Or.inr ⟨hy'E₀, ⟨w.1, hy'E₀⟩, hwT, rfl⟩
          · rintro (hyx | ⟨hyE₀, z, hzT, hzy⟩)
            · exact ⟨⟨x₀, Finset.mem_insert_self x₀ E₀⟩, hxT, hyx.symm⟩
            · have hzeq : z = ⟨y, hyE₀⟩ := hα₀ hzy
              subst hzeq
              exact ⟨⟨y, Finset.mem_insert_of_mem hyE₀⟩, hzT, rfl⟩
        have hα₁_eq : α₁ '' T = ((insert w A : Finset ℕ) : Set ℕ) := by
          ext n
          simp only [A, T₀, Finset.coe_insert, mem_insert_iff, Finset.mem_coe, Finset.mem_image,
            Set.mem_toFinset, mem_image]
          constructor
          · rintro ⟨z, hzT, rfl⟩
            dsimp only [α₁]
            split_ifs with hzE₀
            · exact Or.inr ⟨⟨z.1, hzE₀⟩, hzT, rfl⟩
            · exact Or.inl rfl
          · rintro (rfl | ⟨z, hzT, rfl⟩)
            · refine ⟨⟨x₀, Finset.mem_insert_self x₀ E₀⟩, hxT, ?_⟩
              simp [α₁, hx₀_not]
            · refine ⟨⟨z.1, Finset.mem_insert_of_mem z.2⟩, hzT, ?_⟩
              simp [α₁, z.2]
        rw [hT_eq, hα₁_eq, hw_iff A hAS₀]
        simp only [C, Finset.mem_filter, Finset.mem_powerset]
        exact ⟨fun h ↦ ⟨hAS₀, h⟩, fun h ↦ h.2⟩
      · have hT_eq : Subtype.val '' T = Subtype.val '' T₀ := by
          ext y
          simp only [T₀, mem_image]
          constructor
          · rintro ⟨u, huT, rfl⟩
            rcases Finset.mem_insert.mp u.2 with hux | hy'E₀
            · have hu_eq : u = ⟨x₀, Finset.mem_insert_self x₀ E₀⟩ := Subtype.ext hux
              exact absurd (hu_eq ▸ huT) hxT
            · exact ⟨⟨u.1, hy'E₀⟩, huT, rfl⟩
          · rintro ⟨z, hzT, rfl⟩
            exact ⟨⟨z.1, Finset.mem_insert_of_mem z.2⟩, hzT, rfl⟩
        have hα₁_eq : α₁ '' T = α₀ '' T₀ := by
          ext n
          simp only [T₀, mem_image]
          constructor
          · rintro ⟨u, huT, rfl⟩
            rcases Finset.mem_insert.mp u.2 with hux | hy'E₀
            · have hu_eq : u = ⟨x₀, Finset.mem_insert_self x₀ E₀⟩ := Subtype.ext hux
              exact absurd (hu_eq ▸ huT) hxT
            · refine ⟨⟨u.1, hy'E₀⟩, huT, ?_⟩
              simp [α₁, hy'E₀]
          · rintro ⟨z, hzT, rfl⟩
            refine ⟨⟨z.1, Finset.mem_insert_of_mem z.2⟩, hzT, ?_⟩
            simp [α₁, z.2]
        rw [hT_eq, hα₁_eq]
        exact hrel T₀
    obtain ⟨α, hα_inj, hα_ext, hα_iff⟩ := ih E₁ hcard₁ α₁ hα₁_inj hrel₁
    refine ⟨α, hα_inj, fun z ↦ ?_, hα_iff⟩
    have hz₁ := hα_ext ⟨z.1, Finset.mem_insert_of_mem z.2⟩
    simpa [α₁, z.2] using hz₁

private def fraisseEnum : ℕ → Finset ℕ × Finset (Finset ℕ) :=
  let _ : Nonempty (Finset ℕ × Finset (Finset ℕ)) := ⟨(∅, ∅)⟩
  (exists_surjective_nat (Finset ℕ × Finset (Finset ℕ))).choose

private theorem surjective_fraisseEnum : Surjective fraisseEnum := by
  let _ : Nonempty (Finset ℕ × Finset (Finset ℕ)) := ⟨(∅, ∅)⟩
  exact (exists_surjective_nat (Finset ℕ × Finset (Finset ℕ))).choose_spec

private def isAdmissibleOnePt (r : ℕ) (P : Finset (Finset ℕ)) (S₀ : Finset ℕ)
    (C : Finset (Finset ℕ)) : Prop :=
  S₀ ⊆ Finset.range r ∧ ∅ ∈ C ∧ ∀ A ∈ C, A ⊆ S₀ ∧ A ∈ P ∧ ∀ B ⊆ A, B ∈ C

private def fraisseStage : ℕ → Finset (Finset ℕ)
  | 0 => {∅}
  | r + 1 => by
    classical
    let P := fraisseStage r
    let p := fraisseEnum r.unpair.1
    exact if isAdmissibleOnePt r P p.1 p.2 then
      P ∪ p.2.image (insert r)
    else
      P ∪ {{r}}

private theorem fraisseStage_subset_range :
    ∀ (r : ℕ) {F : Finset ℕ}, F ∈ fraisseStage r → F ⊆ Finset.range r
  | 0, F, hF => by
    rw [fraisseStage, Finset.mem_singleton] at hF
    subst hF; exact Finset.empty_subset _
  | r + 1, F, hF => by
    classical
    dsimp only [fraisseStage] at hF
    split_ifs at hF with hadm
    · rcases Finset.mem_union.mp hF with hFP | hFC
      · exact (fraisseStage_subset_range r hFP).trans (Finset.range_mono (Nat.le_succ r))
      · rcases Finset.mem_image.mp hFC with ⟨A, hAC, rfl⟩
        intro k hk
        rcases Finset.mem_insert.mp hk with hkr | hkA
        · rw [hkr]
          exact Finset.mem_range.mpr (Nat.lt_succ_self r)
        · exact Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp
            (hadm.1 ((hadm.2.2 A hAC).1 hkA))))
    · rcases Finset.mem_union.mp hF with hFP | hsingle
      · exact (fraisseStage_subset_range r hFP).trans (Finset.range_mono (Nat.le_succ r))
      · rw [Finset.mem_singleton] at hsingle
        subst hsingle
        intro k hk
        rw [Finset.mem_singleton.mp hk]
        exact Finset.mem_range.mpr (Nat.lt_succ_self r)

private theorem fraisseStage_mono {r : ℕ} : fraisseStage r ⊆ fraisseStage (r + 1) := by
  classical
  dsimp only [fraisseStage]
  split_ifs <;> exact Finset.subset_union_left

private theorem fraisseStage_mono_le {r s : ℕ} (hrs : r ≤ s) :
    fraisseStage r ⊆ fraisseStage s := by
  induction hrs with
  | refl => exact Subset.rfl
  | step _ ih => exact ih.trans fraisseStage_mono

private theorem fraisseStage_mem_iff_of_subset_range {r : ℕ} {F : Finset ℕ}
    (hF : F ⊆ Finset.range r) : F ∈ fraisseStage (r + 1) ↔ F ∈ fraisseStage r := by
  classical
  refine ⟨fun hmem ↦ ?_, fun hmem ↦ fraisseStage_mono hmem⟩
  have hr_not : r ∉ F := fun hrF ↦ (Finset.mem_range.mp (hF hrF)).ne rfl
  dsimp only [fraisseStage] at hmem
  split_ifs at hmem with hadm
  · rcases Finset.mem_union.mp hmem with hFP | hFC
    · exact hFP
    · rcases Finset.mem_image.mp hFC with ⟨A, _, hAF⟩
      exact absurd (hAF ▸ Finset.mem_insert_self r A) hr_not
  · rcases Finset.mem_union.mp hmem with hFP | hsingle
    · exact hFP
    · rw [Finset.mem_singleton] at hsingle
      exact absurd (hsingle ▸ Finset.mem_singleton_self r) hr_not

private theorem fraisseStage_mem_iff_of_le {r s : ℕ} (hrs : r ≤ s) {F : Finset ℕ}
    (hF : F ⊆ Finset.range r) : F ∈ fraisseStage s ↔ F ∈ fraisseStage r := by
  induction hrs with
  | refl => exact Iff.rfl
  | @step m hrm ih =>
    rw [fraisseStage_mem_iff_of_subset_range (hF.trans (Finset.range_mono hrm)), ih]

private theorem fraisseStage_hereditary :
    ∀ (r : ℕ) {G F : Finset ℕ}, G ⊆ F → F ∈ fraisseStage r → G ∈ fraisseStage r
  | 0, G, F, hGF, hF => by
    rw [fraisseStage, Finset.mem_singleton] at hF
    subst hF
    rw [Finset.subset_empty.mp hGF]
    exact Finset.mem_singleton_self ∅
  | r + 1, G, F, hGF, hF => by
    classical
    dsimp only [fraisseStage] at hF ⊢
    split_ifs at hF ⊢ with hadm
    · rcases Finset.mem_union.mp hF with hFP | hFC
      · exact Finset.mem_union_left _ (fraisseStage_hereditary r hGF hFP)
      · rcases Finset.mem_image.mp hFC with ⟨A, hAC, rfl⟩
        by_cases hrG : r ∈ G
        · have hsubA : G.erase r ⊆ A := fun k hk ↦ by
            rcases Finset.mem_erase.mp hk with ⟨hkr, hkG⟩
            exact (Finset.mem_insert.mp (hGF hkG)).resolve_left hkr
          have herase_C : G.erase r ∈ (fraisseEnum r.unpair.1).2 :=
            (hadm.2.2 A hAC).2.2 (G.erase r) hsubA
          refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨G.erase r, herase_C, ?_⟩)
          exact Finset.insert_erase hrG
        · have hsubA : G ⊆ A := fun k hkG ↦
            (Finset.mem_insert.mp (hGF hkG)).resolve_left (fun hkr ↦ hrG (hkr ▸ hkG))
          exact Finset.mem_union_left _
            (fraisseStage_hereditary r hsubA (hadm.2.2 A hAC).2.1)
    · rcases Finset.mem_union.mp hF with hFP | hsingle
      · exact Finset.mem_union_left _ (fraisseStage_hereditary r hGF hFP)
      · rw [Finset.mem_singleton] at hsingle
        subst hsingle
        rcases Finset.subset_singleton_iff.mp hGF with rfl | rfl
        · exact Finset.mem_union_left _ (fraisseStage_mono_le (Nat.zero_le r)
            (Finset.mem_singleton_self ∅))
        · exact Finset.mem_union_right _ (Finset.mem_singleton_self {r})

private theorem singleton_mem_fraisseStage (k : ℕ) : {k} ∈ fraisseStage (k + 1) := by
  classical
  dsimp only [fraisseStage]
  split_ifs with hadm
  · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨∅, hadm.2.1, rfl⟩)
  · exact Finset.mem_union_right _ (Finset.mem_singleton_self {k})

/-- **The Fraïssé universal family $\mathcal{P} \in \mathrm{FHC}(\mathbb{N})$** (`ZOO-fin.tex:769,
788`). -/
def fraisseFamily : Set (Set ℕ) :=
  ⋃ r : ℕ, (fun F : Finset ℕ ↦ (F : Set ℕ)) '' (fraisseStage r : Set (Finset ℕ))

private theorem mem_fraisseFamily_finset_iff {F : Finset ℕ} :
    (F : Set ℕ) ∈ fraisseFamily ↔ ∃ r : ℕ, F ∈ fraisseStage r := by
  dsimp only [fraisseFamily]
  simp only [mem_iUnion, mem_image, Finset.mem_coe, Finset.coe_inj, exists_eq_right]

private theorem mem_fraisseFamily_finset_iff_stage {F : Finset ℕ} {r : ℕ}
    (hF : F ⊆ Finset.range r) :
    (F : Set ℕ) ∈ fraisseFamily ↔ F ∈ fraisseStage r := by
  rw [mem_fraisseFamily_finset_iff]
  refine ⟨fun ⟨s, hs⟩ ↦ ?_, fun h ↦ ⟨r, h⟩⟩
  rcases le_total s r with hsr | hrs
  · exact fraisseStage_mono_le hsr hs
  · exact (fraisseStage_mem_iff_of_le hrs hF).mp hs

instance instIsFHCFraisseFamily : IsFHC fraisseFamily where
  empty_mem := by
    rw [← Finset.coe_empty, mem_fraisseFamily_finset_iff]
    exact ⟨0, Finset.mem_singleton_self ∅⟩
  finite F hF := by
    dsimp only [fraisseFamily] at hF
    rcases mem_iUnion.mp hF with ⟨r, F₀, _, rfl⟩
    exact F₀.finite_toSet
  subset_mem G F hGF hF := by
    dsimp only [fraisseFamily] at hF
    rcases mem_iUnion.mp hF with ⟨r, F₀, hF₀, rfl⟩
    have hGfin : G.Finite := F₀.finite_toSet.subset hGF
    have hsub : hGfin.toFinset ⊆ F₀ := fun k hk ↦ hGF (hGfin.mem_toFinset.mp hk)
    rw [← hGfin.coe_toFinset, mem_fraisseFamily_finset_iff]
    exact ⟨r, fraisseStage_hereditary r hsub hF₀⟩
  covers k := by
    refine ⟨({k} : Set ℕ), ?_, mem_singleton k⟩
    rw [← Finset.coe_singleton, mem_fraisseFamily_finset_iff]
    exact ⟨k + 1, singleton_mem_fraisseStage k⟩

instance instIsCoverFraisseFamily : IsCover fraisseFamily :=
  instIsFHCFraisseFamily.toIsCover

instance instIsHereditaryFraisseFamily : IsHereditary fraisseFamily :=
  instIsFHCFraisseFamily.toIsHereditary

/-- **Proposition 4.16(a) (`\label{fraise}`, `ZOO-fin.tex:764, 769`)**: `fraisseFamily` satisfies
the extension property `HasExtensionProperty`. -/
theorem hasExtensionProperty_fraisseFamily : HasExtensionProperty fraisseFamily := by
  refine hasExtensionProperty_of_hasOnePointEP ⟨instIsFHCFraisseFamily, fun S₀ C hempty hC ↦ ?_⟩
  obtain ⟨c, hc⟩ := surjective_fraisseEnum (S₀, C)
  let t : ℕ := S₀.sup id + 1
  let r : ℕ := Nat.pair c t
  have hunpair : r.unpair = (c, t) := Nat.unpair_pair c t
  have ht_le_r : t ≤ r := Nat.right_le_pair c t
  have hS₀_range : S₀ ⊆ Finset.range r := fun x hx ↦ by
    have hx_le : x ≤ S₀.sup id := Finset.le_sup (f := id) hx
    exact Finset.mem_range.mpr (by dsimp only [t] at ht_le_r; omega)
  have hr_not_S₀ : r ∉ S₀ := fun hr ↦ (Finset.mem_range.mp (hS₀_range hr)).ne rfl
  have hadm : isAdmissibleOnePt r (fraisseStage r) (fraisseEnum r.unpair.1).1
      (fraisseEnum r.unpair.1).2 := by
    rw [hunpair, hc]
    refine ⟨hS₀_range, hempty, fun A hAC ↦ ?_⟩
    rcases hC A hAC with ⟨hAS₀, hA_mem, hdown⟩
    exact ⟨hAS₀, (mem_fraisseFamily_finset_iff_stage (hAS₀.trans hS₀_range)).mp hA_mem, hdown⟩
  refine ⟨r, hr_not_S₀, fun A hAS₀ ↦ ?_⟩
  have hins_range : insert r A ⊆ Finset.range (r + 1) := fun k hk ↦ by
    rcases Finset.mem_insert.mp hk with rfl | hkA
    · exact Finset.mem_range.mpr (Nat.lt_succ_self r)
    · exact Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp (hS₀_range (hAS₀ hkA))))
  rw [mem_fraisseFamily_finset_iff_stage hins_range]
  classical
  have hbr : fraisseStage (r + 1) =
      fraisseStage r ∪ (fraisseEnum r.unpair.1).2.image (insert r) := by
    dsimp only [fraisseStage]; simp [hadm]
  rw [hbr, hunpair, hc, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro (hPr | ⟨B, hBC, hBA⟩)
    · exfalso
      exact (Finset.mem_range.mp (fraisseStage_subset_range r hPr (Finset.mem_insert_self r A))).ne
        rfl
    · have hBeq : B = A := by
        have hrB : r ∉ B := fun hrB ↦ hr_not_S₀ ((hC B hBC).1 hrB)
        have h1 : (insert r B).erase r = (insert r A).erase r := congrArg (Finset.erase · r) hBA
        rwa [Finset.erase_insert hrB, Finset.erase_insert (fun hrA ↦ hr_not_S₀ (hAS₀ hrA))] at h1
      exact hBeq ▸ hBC
  · intro hAC
    exact Or.inr ⟨A, hAC, rfl⟩

/-- **Proposition 4.16(b) (`\label{fraise}`, `ZOO-fin.tex:765, 773`)**: every family $\mathcal{P}$
satisfying `HasExtensionProperty` is universal (`IsUniversalFHC`). -/
theorem HasExtensionProperty.isUniversalFHC {𝒬 : Set (Set ℕ)} (h𝒬 : HasExtensionProperty 𝒬) :
    IsUniversalFHC 𝒬 := by
  let _ : IsFHC 𝒬 := h𝒬.1
  refine ⟨h𝒬.1, fun 𝒢 h𝒢 ↦ ?_⟩
  let EmbState (n : ℕ) :=
    {f : Finset.range n → ℕ // Injective f ∧
      ∀ S : Set (Finset.range n),
        Subtype.val '' S ∈ 𝒢 ↔ f '' S ∈ 𝒬}
  have h0 : EmbState 0 := ⟨fun z ↦ absurd z.2 (by simp),
    fun z ↦ absurd z.2 (by simp),
    fun S ↦ by
      have hS : S = ∅ := eq_empty_iff_forall_notMem.mpr fun z _ ↦ absurd z.2 (by simp)
      subst hS; simp [h𝒢.empty_mem, h𝒬.1.empty_mem]⟩
  have hstep (n : ℕ) (st : EmbState n) :
      {st' : EmbState (n + 1) // ∀ k (hk : k < n),
        st'.1 ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_lt hk)⟩ =
          st.1 ⟨k, Finset.mem_range.mpr hk⟩} := by
    classical
    let E : Finset ℕ := Finset.range (n + 1)
    let ℋ : Set (Set E) := @restrictFamily ℕ 𝒢 E
    have hℋ : IsFHC ℋ := @instIsFHCRestrictFamily ℕ 𝒢 E h𝒢
    let E₀ : Finset E := Finset.univ.filter (fun z : E ↦ z.1 < n)
    let α₀ : E₀ → ℕ := fun z ↦ st.1 ⟨z.1.1, Finset.mem_range.mpr (Finset.mem_filter.mp z.2).2⟩
    have hα₀_inj : Injective α₀ := fun z₁ z₂ heq ↦ by
      have hval : z₁.1.1 = z₂.1.1 := congrArg (Subtype.val : Finset.range n → ℕ) (st.2.1 heq)
      exact Subtype.ext (Subtype.ext hval)
    have hrel (S : Set E₀) : Subtype.val '' S ∈ ℋ ↔ α₀ '' S ∈ 𝒬 := by
      let S' : Set (Finset.range n) :=
        {w : Finset.range n |
          (⟨⟨w.1, Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp w.2))⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp w.2⟩⟩ : E₀) ∈ S}
      have h1 : Subtype.val '' (Subtype.val '' S) = Subtype.val '' S' := by
        ext k
        constructor
        · rintro ⟨_, ⟨z, hzS, rfl⟩, rfl⟩
          exact ⟨⟨z.1.1, Finset.mem_range.mpr (Finset.mem_filter.mp z.2).2⟩, hzS, rfl⟩
        · rintro ⟨w, hwS, rfl⟩
          exact ⟨⟨w.1, Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp w.2))⟩,
            ⟨⟨⟨w.1, Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp w.2))⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp w.2⟩⟩, hwS, rfl⟩, rfl⟩
      have h2 : α₀ '' S = st.1 '' S' := by
        ext k
        constructor
        · rintro ⟨z, hzS, rfl⟩
          exact ⟨⟨z.1.1, Finset.mem_range.mpr (Finset.mem_filter.mp z.2).2⟩, hzS, rfl⟩
        · rintro ⟨w, hwS, rfl⟩
          exact ⟨⟨⟨w.1, Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp w.2))⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp w.2⟩⟩, hwS, rfl⟩
      rw [mem_restrictFamily_iff]
      have hst := st.2.2 S'
      rwa [← h1, ← h2] at hst
    have hex := h𝒬.2 E ℋ hℋ E₀ α₀ hα₀_inj hrel
    let α := hex.choose
    obtain ⟨hα_inj, hα_ext, hα_iff⟩ := hex.choose_spec
    refine ⟨⟨α, hα_inj, fun S ↦ by rw [← mem_restrictFamily_iff]; exact hα_iff S⟩, fun k hk ↦ ?_⟩
    have hkE₀ : (⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_lt hk)⟩ : E) ∈ E₀ :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩
    exact hα_ext ⟨⟨k, _⟩, hkE₀⟩
  let seq : ∀ n : ℕ, EmbState n := fun n ↦ Nat.rec h0 (fun m st ↦ (hstep m st).1) n
  have hcoh : ∀ {k m : ℕ} (hkm : k < m),
      (seq m).1 ⟨k, Finset.mem_range.mpr hkm⟩ =
        (seq (k + 1)).1 ⟨k, Finset.mem_range.mpr (Nat.lt_succ_self k)⟩ := by
    intro k m hkm
    induction hkm with
    | refl => rfl
    | @step r hkr ih =>
      exact ((hstep r (seq r)).2 k hkr).trans ih
  let e : ℕ → ℕ := fun k ↦ (seq (k + 1)).1 ⟨k, Finset.mem_range.mpr (Nat.lt_succ_self k)⟩
  have he_eq : ∀ {k N : ℕ} (hkN : k < N), e k = (seq N).1 ⟨k, Finset.mem_range.mpr hkN⟩ :=
    fun h ↦ (hcoh h).symm
  have he_inj : Injective e := by
    intro i j hij
    let N := max i j + 1
    have hiN : i < N := by omega
    have hjN : j < N := by omega
    rw [he_eq hiN, he_eq hjN] at hij
    exact congrArg Subtype.val ((seq N).2.1 hij)
  refine ⟨e, he_inj, fun G ↦ ?_⟩
  by_cases hGfin : G.Finite
  · let N := hGfin.toFinset.sup id + 1
    have hGN : ∀ k ∈ G, k < N := fun k hk ↦ by
      have hle : k ≤ hGfin.toFinset.sup id := Finset.le_sup (f := id) (hGfin.mem_toFinset.mpr hk)
      omega
    let S : Set (Finset.range N) := {z : Finset.range N | z.1 ∈ G}
    have hG_eq : Subtype.val '' S = G := by
      ext k; simp only [S, mem_image, Subtype.exists, Finset.mem_range]
      exact ⟨fun ⟨m, _, hmG, hmk⟩ ↦ hmk ▸ hmG, fun hkG ↦ ⟨k, hGN k hkG, hkG, rfl⟩⟩
    have he_img : (seq N).1 '' S = e '' G := by
      ext m; simp only [S, mem_image, Subtype.exists, Finset.mem_range]
      exact ⟨fun ⟨k, hkN, hkG, hkm⟩ ↦ ⟨k, hkG, (he_eq hkN).trans hkm⟩,
        fun ⟨k, hkG, hkm⟩ ↦ ⟨k, hGN k hkG, hkG, (he_eq (hGN k hkG)).symm.trans hkm⟩⟩
    have hseq := (seq N).2.2 S
    rwa [hG_eq, he_img] at hseq
  · have hnotG : G ∉ 𝒢 := fun hG ↦ hGfin (h𝒢.finite hG)
    have hnotP : e '' G ∉ 𝒬 := fun hP ↦
      hGfin ((h𝒬.1.finite hP).of_finite_image he_inj.injOn)
    exact iff_of_false hnotG hnotP

/-- **Proposition 4.16(c) (`\label{fraise}`, `ZOO-fin.tex:766, 776`)**: back-and-forth uniqueness —
any two families $\mathcal{P}, \mathcal{G}$ satisfying `HasExtensionProperty` are isomorphic via a
bijection $\pi : \mathbb{N} \simeq \mathbb{N}$ (`reindexFamily π.symm 𝒬 = 𝒢`), hence
$X_{\mathcal{P}} \simeq_{\mathrm{isom}} X_{\mathcal{G}}$. -/
theorem HasExtensionProperty.exists_equiv {𝒬 𝒢 : Set (Set ℕ)}
    (h𝒬 : HasExtensionProperty 𝒬) (h𝒢 : HasExtensionProperty 𝒢) :
    ∃ π : ℕ ≃ ℕ, ∀ S : Set ℕ, S ∈ 𝒬 ↔ π '' S ∈ 𝒢 := by
  classical
  let _ : IsFHC 𝒬 := h𝒬.1
  let _ : IsFHC 𝒢 := h𝒢.1
  let PartIso :=
    Σ D : Finset ℕ, {f : D → ℕ // Injective f ∧ ∀ S : Set D, Subtype.val '' S ∈ 𝒬 ↔ f '' S ∈ 𝒢}
  let p₀ : PartIso := ⟨∅, ⟨fun z ↦ absurd z.2 (Finset.notMem_empty z.1),
    fun z ↦ absurd z.2 (Finset.notMem_empty z.1),
    fun S ↦ by
      have hS : S = ∅ := eq_empty_iff_forall_notMem.mpr fun z _ ↦ Finset.notMem_empty z.1 z.2
      subst hS; simp [h𝒬.1.empty_mem, h𝒢.1.empty_mem]⟩⟩
  have hfwd (m : ℕ) (p : PartIso) :
      {p' : PartIso // p.1 ⊆ p'.1 ∧ m ∈ p'.1 ∧
        ∀ x (hx : x ∈ p.1) (hx' : x ∈ p'.1), p'.2.1 ⟨x, hx'⟩ = p.2.1 ⟨x, hx⟩} := by
    by_cases hm : m ∈ p.1
    · exact ⟨p, Subset.rfl, hm, fun _ _ _ ↦ rfl⟩
    · let E : Finset ℕ := insert m p.1
      let ℋ : Set (Set E) := @restrictFamily ℕ 𝒬 E
      have hℋ : IsFHC ℋ := @instIsFHCRestrictFamily ℕ 𝒬 E h𝒬.1
      let E₀ : Finset E := Finset.univ.filter (fun z : E ↦ z.1 ∈ p.1)
      let α₀ : E₀ → ℕ := fun z ↦ p.2.1 ⟨z.1.1, (Finset.mem_filter.mp z.2).2⟩
      have hα₀_inj : Injective α₀ := fun z₁ z₂ heq ↦ by
        have hval : z₁.1.1 = z₂.1.1 := congrArg (Subtype.val : p.1 → ℕ) (p.2.2.1 heq)
        exact Subtype.ext (Subtype.ext hval)
      have hrel (S : Set E₀) : Subtype.val '' S ∈ ℋ ↔ α₀ '' S ∈ 𝒢 := by
        let S' : Set p.1 := {w : p.1 |
          (⟨⟨w.1, Finset.mem_insert_of_mem w.2⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.2⟩⟩ : E₀) ∈ S}
        have h1 : Subtype.val '' (Subtype.val '' S) = Subtype.val '' S' := by
          ext k
          constructor
          · rintro ⟨_, ⟨z, hzS, rfl⟩, rfl⟩
            exact ⟨⟨z.1.1, (Finset.mem_filter.mp z.2).2⟩, hzS, rfl⟩
          · rintro ⟨w, hwS, rfl⟩
            exact ⟨⟨w.1, Finset.mem_insert_of_mem w.2⟩,
              ⟨⟨⟨w.1, Finset.mem_insert_of_mem w.2⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.2⟩⟩, hwS, rfl⟩, rfl⟩
        have h2 : α₀ '' S = p.2.1 '' S' := by
          ext k
          constructor
          · rintro ⟨z, hzS, rfl⟩
            exact ⟨⟨z.1.1, (Finset.mem_filter.mp z.2).2⟩, hzS, rfl⟩
          · rintro ⟨w, hwS, rfl⟩
            exact ⟨⟨⟨w.1, Finset.mem_insert_of_mem w.2⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.2⟩⟩, hwS, rfl⟩
        rw [mem_restrictFamily_iff]
        have hp := p.2.2.2 S'
        rwa [← h1, ← h2] at hp
      have hex := h𝒢.2 E ℋ hℋ E₀ α₀ hα₀_inj hrel
      let α := hex.choose
      obtain ⟨hα_inj, hα_ext, hα_iff⟩ := hex.choose_spec
      refine ⟨⟨E, ⟨α, hα_inj, fun S ↦ by rw [← mem_restrictFamily_iff]; exact hα_iff S⟩⟩,
        Finset.subset_insert m p.1, Finset.mem_insert_self m p.1, fun x hx _ ↦ ?_⟩
      exact hα_ext ⟨⟨x, Finset.mem_insert_of_mem hx⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
  have hbwd (m : ℕ) (p : PartIso) :
      {p' : PartIso // p.1 ⊆ p'.1 ∧ (∃ z : p'.1, p'.2.1 z = m) ∧
        ∀ x (hx : x ∈ p.1) (hx' : x ∈ p'.1), p'.2.1 ⟨x, hx'⟩ = p.2.1 ⟨x, hx⟩} := by
    let R₀ : Finset ℕ := Finset.univ.image p.2.1
    by_cases hm : m ∈ R₀
    · exact ⟨p, Subset.rfl,
        ⟨(Finset.mem_image.mp hm).choose, (Finset.mem_image.mp hm).choose_spec.2⟩,
        fun _ _ _ ↦ rfl⟩
    · let E : Finset ℕ := insert m R₀
      let ℋ : Set (Set E) := @restrictFamily ℕ 𝒢 E
      have hℋ : IsFHC ℋ := @instIsFHCRestrictFamily ℕ 𝒢 E h𝒢.1
      let E₀ : Finset E := Finset.univ.filter (fun z : E ↦ z.1 ∈ R₀)
      let invf (y : ℕ) (hy : y ∈ R₀) : p.1 := (Finset.mem_image.mp hy).choose
      have hinvf (y : ℕ) (hy : y ∈ R₀) : p.2.1 (invf y hy) = y :=
        (Finset.mem_image.mp hy).choose_spec.2
      let β₀ : E₀ → ℕ := fun z ↦ (invf z.1.1 (Finset.mem_filter.mp z.2).2).1
      have hβ₀_inj : Injective β₀ := fun z₁ z₂ heq ↦ by
        have hz₁R : z₁.1.1 ∈ R₀ := (Finset.mem_filter.mp z₁.2).2
        have hz₂R : z₂.1.1 ∈ R₀ := (Finset.mem_filter.mp z₂.2).2
        have hsub : invf z₁.1.1 hz₁R = invf z₂.1.1 hz₂R := Subtype.ext heq
        have hy : z₁.1.1 = z₂.1.1 :=
          (hinvf z₁.1.1 hz₁R).symm.trans ((congrArg p.2.1 hsub).trans (hinvf z₂.1.1 hz₂R))
        exact Subtype.ext (Subtype.ext hy)
      have hrel (S : Set E₀) : Subtype.val '' S ∈ ℋ ↔ β₀ '' S ∈ 𝒬 := by
        let S' : Set p.1 := {w : p.1 |
          (⟨⟨p.2.1 w, Finset.mem_insert_of_mem (Finset.mem_image_of_mem p.2.1 (Finset.mem_univ w))⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              Finset.mem_image_of_mem p.2.1 (Finset.mem_univ w)⟩⟩ : E₀) ∈ S}
        have h1 : Subtype.val '' (Subtype.val '' S) = p.2.1 '' S' := by
          ext y
          constructor
          · rintro ⟨_, ⟨z, hzS, rfl⟩, rfl⟩
            have hyR : z.1.1 ∈ R₀ := (Finset.mem_filter.mp z.2).2
            let w := invf z.1.1 hyR
            have hw : p.2.1 w = z.1.1 := hinvf z.1.1 hyR
            have hweq : (⟨⟨p.2.1 w, Finset.mem_insert_of_mem
                (Finset.mem_image_of_mem p.2.1 (Finset.mem_univ w))⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                Finset.mem_image_of_mem p.2.1 (Finset.mem_univ w)⟩⟩ : E₀) = z :=
              Subtype.ext (Subtype.ext hw)
            have hwS : w ∈ S' := by
              change (⟨⟨p.2.1 w, _⟩, _⟩ : E₀) ∈ S
              rwa [hweq]
            exact ⟨w, hwS, hw⟩
          · rintro ⟨w, hwS, rfl⟩
            exact ⟨⟨p.2.1 w, Finset.mem_insert_of_mem
                (Finset.mem_image_of_mem p.2.1 (Finset.mem_univ w))⟩,
              ⟨⟨⟨p.2.1 w, Finset.mem_insert_of_mem
                  (Finset.mem_image_of_mem p.2.1 (Finset.mem_univ w))⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  Finset.mem_image_of_mem p.2.1 (Finset.mem_univ w)⟩⟩, hwS, rfl⟩, rfl⟩
        have h2 : β₀ '' S = Subtype.val '' S' := by
          ext x
          constructor
          · rintro ⟨z, hzS, rfl⟩
            have hyR : z.1.1 ∈ R₀ := (Finset.mem_filter.mp z.2).2
            let w := invf z.1.1 hyR
            have hw : p.2.1 w = z.1.1 := hinvf z.1.1 hyR
            have hweq : (⟨⟨p.2.1 w, Finset.mem_insert_of_mem
                (Finset.mem_image_of_mem p.2.1 (Finset.mem_univ w))⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                Finset.mem_image_of_mem p.2.1 (Finset.mem_univ w)⟩⟩ : E₀) = z :=
              Subtype.ext (Subtype.ext hw)
            have hwS : w ∈ S' := by
              change (⟨⟨p.2.1 w, _⟩, _⟩ : E₀) ∈ S
              rwa [hweq]
            exact ⟨w, hwS, rfl⟩
          · rintro ⟨w, hwS, rfl⟩
            have hyR : p.2.1 w ∈ R₀ := Finset.mem_image_of_mem p.2.1 (Finset.mem_univ w)
            have hinv_eq : invf (p.2.1 w) hyR = w := p.2.2.1 (hinvf _ hyR)
            exact ⟨⟨⟨p.2.1 w, Finset.mem_insert_of_mem hyR⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyR⟩⟩, hwS,
              congrArg (Subtype.val : p.1 → ℕ) hinv_eq⟩
        rw [mem_restrictFamily_iff]
        have hp := (p.2.2.2 S').symm
        rwa [← h1, ← h2] at hp
      let β : E → ℕ := (h𝒬.2 E ℋ hℋ E₀ β₀ hβ₀_inj hrel).choose
      have hβ_spec : Injective β ∧ (∀ z : E₀, β z.1 = β₀ z) ∧ (∀ S : Set E, S ∈ ℋ ↔ β '' S ∈ 𝒬) :=
        (h𝒬.2 E ℋ hℋ E₀ β₀ hβ₀_inj hrel).choose_spec
      rcases hβ_spec with ⟨hβ_inj, hβ_ext, hβ_iff⟩
      let D' : Finset ℕ := Finset.univ.image β
      let invβ (x : ℕ) (hx : x ∈ D') : E := (Finset.mem_image.mp hx).choose
      have hinvβ (x : ℕ) (hx : x ∈ D') : β (invβ x hx) = x :=
        (Finset.mem_image.mp hx).choose_spec.2
      let f' : D' → ℕ := fun x ↦ (invβ x.1 x.2).1
      have hf'_inj : Injective f' := fun x₁ x₂ heq ↦ by
        have hsub : invβ x₁.1 x₁.2 = invβ x₂.1 x₂.2 := Subtype.ext heq
        exact Subtype.ext ((hinvβ x₁.1 x₁.2).symm.trans
          (congrArg β hsub |>.trans (hinvβ x₂.1 x₂.2)))
      have hp_sub : p.1 ⊆ D' := fun x hx ↦ by
        let xP : p.1 := ⟨x, hx⟩
        let y := p.2.1 xP
        have hyR : y ∈ R₀ := Finset.mem_image_of_mem p.2.1 (Finset.mem_univ xP)
        let z : E₀ := ⟨⟨y, Finset.mem_insert_of_mem hyR⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyR⟩⟩
        have hβz : β z.1 = x := by
          rw [hβ_ext z]
          change (invf y hyR).1 = x
          exact congrArg (Subtype.val : p.1 → ℕ) (p.2.2.1 (hinvf y hyR))
        exact hβz ▸ Finset.mem_image_of_mem β (Finset.mem_univ z.1)
      have hf'_iff (S : Set D') : Subtype.val '' S ∈ 𝒬 ↔ f' '' S ∈ 𝒢 := by
        let SE : Set E := {e : E | (⟨β e, Finset.mem_image_of_mem β (Finset.mem_univ e)⟩ : D') ∈ S}
        have h1 : β '' SE = Subtype.val '' S := by
          ext x
          constructor
          · rintro ⟨e, heS, rfl⟩
            exact ⟨⟨β e, Finset.mem_image_of_mem β (Finset.mem_univ e)⟩, heS, rfl⟩
          · rintro ⟨w, hwS, rfl⟩
            let e := invβ w.1 w.2
            have he : β e = w.1 := hinvβ w.1 w.2
            have heq : (⟨β e, Finset.mem_image_of_mem β (Finset.mem_univ e)⟩ : D') = w :=
              Subtype.ext he
            have heS : e ∈ SE := by
              change (⟨β e, _⟩ : D') ∈ S
              rwa [heq]
            exact ⟨e, heS, he⟩
        have h2 : Subtype.val '' SE = f' '' S := by
          ext y
          constructor
          · rintro ⟨e, heS, rfl⟩
            have hxD : β e ∈ D' := Finset.mem_image_of_mem β (Finset.mem_univ e)
            have hinv_eq : invβ (β e) hxD = e := hβ_inj (hinvβ _ hxD)
            exact ⟨⟨β e, hxD⟩, heS, congrArg (Subtype.val : E → ℕ) hinv_eq⟩
          · rintro ⟨w, hwS, rfl⟩
            let e := invβ w.1 w.2
            have he : β e = w.1 := hinvβ w.1 w.2
            have heq : (⟨β e, Finset.mem_image_of_mem β (Finset.mem_univ e)⟩ : D') = w :=
              Subtype.ext he
            have heS : e ∈ SE := by
              change (⟨β e, _⟩ : D') ∈ S
              rwa [heq]
            exact ⟨e, heS, rfl⟩
        have hSE_iff : SE ∈ ℋ ↔ Subtype.val '' SE ∈ 𝒢 := mem_restrictFamily_iff
        have hb : β '' SE ∈ 𝒬 ↔ Subtype.val '' SE ∈ 𝒢 := (hβ_iff SE).symm.trans hSE_iff
        rwa [h1, h2] at hb
      let mE : E := ⟨m, Finset.mem_insert_self m R₀⟩
      have hmD' : β mE ∈ D' := Finset.mem_image_of_mem β (Finset.mem_univ mE)
      have hfm : f' ⟨β mE, hmD'⟩ = m :=
        congrArg (Subtype.val : E → ℕ) (hβ_inj (hinvβ (β mE) hmD'))
      refine ⟨⟨D', ⟨f', hf'_inj, hf'_iff⟩⟩, hp_sub, ⟨⟨β mE, hmD'⟩, hfm⟩, fun x hx _ ↦ ?_⟩
      let xP : p.1 := ⟨x, hx⟩
      let y := p.2.1 xP
      have hyR : y ∈ R₀ := Finset.mem_image_of_mem p.2.1 (Finset.mem_univ xP)
      let z : E₀ := ⟨⟨y, Finset.mem_insert_of_mem hyR⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyR⟩⟩
      have hβz : β z.1 = x := by
        rw [hβ_ext z]
        exact congrArg (Subtype.val : p.1 → ℕ) (p.2.2.1 (hinvf y hyR))
      have hinv_eq : invβ x (hp_sub hx) = z.1 := hβ_inj ((hinvβ x (hp_sub hx)).trans hβz.symm)
      exact congrArg (Subtype.val : E → ℕ) hinv_eq
  let step (n : ℕ) (p : PartIso) := hbwd n (hfwd n p).1
  let chain : ℕ → PartIso := fun n ↦ Nat.rec p₀ (fun m p ↦ (step m p).1) n
  have hchain_sub {i j : ℕ} (hij : i ≤ j) : (chain i).1 ⊆ (chain j).1 := by
    induction hij with
    | refl => exact Subset.rfl
    | @step m _ ih =>
      exact ih.trans (((hfwd m (chain m)).2.1).trans (hbwd m (hfwd m (chain m)).1).2.1)
  have hchain_coh : ∀ {i j : ℕ} (hij : i ≤ j) (x : ℕ) (hx : x ∈ (chain i).1),
      (chain j).2.1 ⟨x, hchain_sub hij hx⟩ = (chain i).2.1 ⟨x, hx⟩ := by
    intro i j hij
    induction hij with
    | refl => intro _ _; rfl
    | @step m him ih =>
      intro x hx
      have hxm : x ∈ (chain m).1 := hchain_sub him hx
      have hxf : x ∈ (hfwd m (chain m)).1.1 := (hfwd m (chain m)).2.1 hxm
      have h1 := (hbwd m (hfwd m (chain m)).1).2.2.2 x hxf (hchain_sub (Nat.le.step him) hx)
      have h2 := (hfwd m (chain m)).2.2.2 x hxm hxf
      exact (h1.trans h2).trans (ih x hx)
  have hmem_dom (k : ℕ) : k ∈ (chain (k + 1)).1 :=
    (hbwd k (hfwd k (chain k)).1).2.1 (hfwd k (chain k)).2.2.1
  let π_fun : ℕ → ℕ := fun k ↦ (chain (k + 1)).2.1 ⟨k, hmem_dom k⟩
  have hπ_eq {k N : ℕ} (hkN : k + 1 ≤ N) (hk : k ∈ (chain N).1) :
      π_fun k = (chain N).2.1 ⟨k, hk⟩ :=
    (hchain_coh hkN k (hmem_dom k)).symm
  have hπ_inj : Injective π_fun := by
    intro a b hab
    let N := max a b + 1
    have haN : a + 1 ≤ N := by omega
    have hbN : b + 1 ≤ N := by omega
    have ha_mem : a ∈ (chain N).1 := hchain_sub haN (hmem_dom a)
    have hb_mem : b ∈ (chain N).1 := hchain_sub hbN (hmem_dom b)
    rw [hπ_eq haN ha_mem, hπ_eq hbN hb_mem] at hab
    exact congrArg Subtype.val ((chain N).2.2.1 hab)
  have hπ_surj : Surjective π_fun := by
    intro m
    obtain ⟨z, hzm⟩ := (hbwd m (hfwd m (chain m)).1).2.2.1
    let N := max (m + 1) (z.1 + 1)
    have hmN : m + 1 ≤ N := le_max_left _ _
    have hzN : z.1 + 1 ≤ N := le_max_right _ _
    refine ⟨z.1, ?_⟩
    rw [hπ_eq hzN (hchain_sub hzN (hmem_dom z.1)), hchain_coh hmN z.1 z.2]
    exact hzm
  let π : ℕ ≃ ℕ := Equiv.ofBijective π_fun ⟨hπ_inj, hπ_surj⟩
  refine ⟨π, fun S ↦ ?_⟩
  by_cases hSfin : S.Finite
  · let N := hSfin.toFinset.sup id + 1
    have hSN : ∀ k ∈ S, k + 1 ≤ N := fun k hk ↦ by
      have hle : k ≤ hSfin.toFinset.sup id := Finset.le_sup (f := id) (hSfin.mem_toFinset.mpr hk)
      omega
    have hS_dom : ∀ k ∈ S, k ∈ (chain N).1 := fun k hk ↦
      hchain_sub (hSN k hk) (hmem_dom k)
    let SD : Set (chain N).1 := {z : (chain N).1 | z.1 ∈ S}
    have h1 : Subtype.val '' SD = S := by
      ext k; simp only [SD, mem_image, Subtype.exists]
      exact ⟨fun ⟨x, _, hxS, hxk⟩ ↦ hxk ▸ hxS, fun hkS ↦ ⟨k, hS_dom k hkS, hkS, rfl⟩⟩
    have h2 : (chain N).2.1 '' SD = π '' S := by
      ext y; simp only [SD, π, mem_image, Subtype.exists]
      exact ⟨fun ⟨k, hkD, hkS, hky⟩ ↦ ⟨k, hkS, (hπ_eq (hSN k hkS) hkD).trans hky⟩,
        fun ⟨k, hkS, hky⟩ ↦
          ⟨k, hS_dom k hkS, hkS, (hπ_eq (hSN k hkS) (hS_dom k hkS)).symm.trans hky⟩⟩
    have hch := (chain N).2.2.2 SD
    rwa [h1, h2] at hch
  · have hnotP : S ∉ 𝒬 := fun hS ↦ hSfin (h𝒬.1.finite hS)
    have hnotG : π '' S ∉ 𝒢 := fun hG ↦
      hSfin ((h𝒢.1.finite hG).of_finite_image π.injective.injOn)
    exact iff_of_false hnotP hnotG

/-- `fraisseFamily` is a universal hereditary finite cover (`IsUniversalFHC`). -/
theorem isUniversalFHC_fraisseFamily : IsUniversalFHC fraisseFamily :=
  hasExtensionProperty_fraisseFamily.isUniversalFHC

end FraisseEP

/-! ### 3. Corollary 4.17 & Remark 4.19 (`ZOO-fin.tex:781–796`) -/

section PelczynskiUniversal

/-- Countable disjoint-copy family $\bigoplus_{n \in \mathbb{N}} \mathcal{P}$ on $\mathbb{N}$ via
`Nat.pair`, whose combinatorial space is isometric to $(\bigoplus_{n \in \mathbb{N}}
X_{\mathcal{P}})_{c_0}$. -/
def c0CopiesFamily (𝒬 : Set (Set ℕ)) : Set (Set ℕ) :=
  {F : Set ℕ | ∃ n : ℕ, F ⊆ Set.range (Nat.pair n) ∧ (Nat.pair n ⁻¹' F) ∈ 𝒬}

theorem mem_c0CopiesFamily_iff {𝒬 : Set (Set ℕ)} {F : Set ℕ} :
    F ∈ c0CopiesFamily 𝒬 ↔ ∃ n : ℕ, F ⊆ Set.range (Nat.pair n) ∧ (Nat.pair n ⁻¹' F) ∈ 𝒬 :=
  Iff.rfl

instance instIsFHCC0CopiesFamily (𝒬 : Set (Set ℕ)) [h𝒬 : IsFHC 𝒬] :
    IsFHC (c0CopiesFamily 𝒬) where
  empty_mem := ⟨0, empty_subset _, by simpa using h𝒬.empty_mem⟩
  finite F hF := by
    rcases hF with ⟨n, hsub, hpre⟩
    have himg : F = Nat.pair n '' (Nat.pair n ⁻¹' F) := by
      ext m; simp only [mem_image, mem_preimage]
      refine ⟨fun hmF ↦ ?_, fun ⟨k, hkF, hkm⟩ ↦ hkm ▸ hkF⟩
      rcases hsub hmF with ⟨k, rfl⟩
      exact ⟨k, hmF, rfl⟩
    rw [himg]
    exact (h𝒬.finite hpre).image _
  subset_mem G F hGF hF := by
    rcases hF with ⟨n, hsub, hpre⟩
    exact ⟨n, hGF.trans hsub, h𝒬.toIsHereditary.subset_mem (preimage_mono hGF) hpre⟩
  covers m := by
    let n := m.unpair.1
    let k := m.unpair.2
    have hpair : Nat.pair n k = m := Nat.pair_unpair m
    refine ⟨{m}, ⟨n, ?_, ?_⟩, mem_singleton m⟩
    · intro x hx
      rw [mem_singleton_iff.mp hx, ← hpair]
      exact ⟨k, rfl⟩
    · have hpre : Nat.pair n ⁻¹' ({m} : Set ℕ) = {k} := by
        ext j; simp only [mem_preimage, mem_singleton_iff, ← hpair]
        exact ⟨fun h ↦ by
          have hu := congrArg Nat.unpair h
          simpa [Nat.unpair_pair] using congrArg Prod.snd hu, fun h ↦ h ▸ rfl⟩
      rw [hpre]
      exact IsFHC.singleton_mem 𝒬 k

instance instIsCoverC0CopiesFamily (𝒬 : Set (Set ℕ)) [IsFHC 𝒬] :
    IsCover (c0CopiesFamily 𝒬) :=
  (instIsFHCC0CopiesFamily 𝒬).toIsCover

private theorem combENorm_c0CopiesFamily {𝒬 : Set (Set ℕ)} [IsFHC 𝒬] (x : ℕ → ℝ) :
    combENorm (c0CopiesFamily 𝒬) x = ⨆ n : ℕ, combENorm 𝒬 (fun k ↦ x (Nat.pair n k)) := by
  have hinj (n : ℕ) : Injective (Nat.pair n) := fun a b h ↦ by
    have hu := congrArg Nat.unpair h
    simpa [Nat.unpair_pair] using congrArg Prod.snd hu
  rw [combENorm_eq_iSup_of_forall_finite (fun _ hF ↦ IsFHC.finite hF)]
  refine le_antisymm (iSup₂_le fun F hF ↦ ?_) (iSup_le fun n ↦ ?_)
  · rcases hF with ⟨n, hsub, hpre⟩
    let G : Finset ℕ := F.preimage (Nat.pair n) (hinj n).injOn
    have hG_mem : (G : Set ℕ) ∈ 𝒬 := by simpa [G] using hpre
    have hFG : F = G.image (Nat.pair n) := by
      ext m; simp only [G, Finset.mem_image, Finset.mem_preimage]
      refine ⟨fun hmF ↦ ?_, fun ⟨k, hkF, hkm⟩ ↦ hkm ▸ hkF⟩
      rcases hsub hmF with ⟨k, rfl⟩
      exact ⟨k, hmF, rfl⟩
    have hsum : ∑ m ∈ F, |x m| = ∑ k ∈ G, |x (Nat.pair n k)| := by
      rw [hFG, Finset.sum_image (hinj n).injOn]
    rw [hsum]
    refine le_iSup_of_le n ?_
    rw [combENorm_eq_iSup_of_forall_finite (fun _ hA ↦ IsFHC.finite hA)]
    exact le_iSup₂_of_le G hG_mem le_rfl
  · rw [combENorm_eq_iSup_of_forall_finite (fun _ hA ↦ IsFHC.finite hA)]
    refine iSup₂_le fun G hG ↦ ?_
    let F : Finset ℕ := G.image (Nat.pair n)
    have hF_mem : (F : Set ℕ) ∈ c0CopiesFamily 𝒬 := by
      refine ⟨n, ?_, ?_⟩
      · intro m hmF
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hmF) with ⟨k, _, rfl⟩
        exact ⟨k, rfl⟩
      · have hpre : Nat.pair n ⁻¹' (F : Set ℕ) = (G : Set ℕ) := by
          ext k; simp only [F, Finset.coe_image, mem_preimage, mem_image, Finset.mem_coe]
          exact ⟨fun ⟨j, hjG, hjk⟩ ↦ hinj n hjk ▸ hjG, fun hkG ↦ ⟨k, hkG, rfl⟩⟩
        rw [hpre]; exact hG
    have hsum : ∑ k ∈ G, |x (Nat.pair n k)| = ∑ m ∈ F, |x m| :=
      (Finset.sum_image (f := fun m ↦ |x m|) (hinj n).injOn).symm
    rw [hsum]
    exact le_iSup₂_of_le F hF_mem le_rfl

/-- Linear isometric equivalence $X_{\bigoplus_n \mathcal{P}} \simeq_{\mathrm{isom}}
(\bigoplus_{n \in \mathbb{N}} X_{\mathcal{P}})_{c_0}$. -/
def CombSpace.c0CopiesEquivC0DirectSum (𝒬 : Set (Set ℕ)) [IsFHC 𝒬] :
    CombSpace (c0CopiesFamily 𝒬) ≃ₗᵢ[ℝ] C0DirectSum ℝ (fun _ : ℕ ↦ CombSpace 𝒬) := by
  classical
  have hinj (n : ℕ) : Injective (Nat.pair n) := fun a b h ↦ by
    have hu := congrArg Nat.unpair h
    simpa [Nat.unpair_pair] using congrArg Prod.snd hu
  have hslice_exh (x : CombSpace (c0CopiesFamily 𝒬)) (n : ℕ) :
      IsExhMem 𝒬 (fun k ↦ x (Nat.pair n k)) := by
    refine isExhMem_iff_forall_pos.mpr fun ε hε ↦ ?_
    obtain ⟨E₀, hE₀⟩ := isExhMem_iff_forall_pos.mp x.isExhMem ε hε
    let E : Finset ℕ := E₀.preimage (Nat.pair n) (hinj n).injOn
    refine ⟨E, ?_⟩
    have hle : combENorm 𝒬 (coordProj (E : Set ℕ)ᶜ (fun k ↦ x (Nat.pair n k))) ≤
        combENorm (c0CopiesFamily 𝒬) (coordProj (E₀ : Set ℕ)ᶜ x) := by
      rw [combENorm_c0CopiesFamily]
      refine le_trans ?_ (le_iSup (fun m ↦
        combENorm 𝒬 (fun k ↦ coordProj (E₀ : Set ℕ)ᶜ x (Nat.pair m k))) n)
      refine combENorm_mono_pointwise 𝒬 fun k ↦ ?_
      by_cases hkE : k ∈ E
      · have hkE' : k ∉ (E : Set ℕ)ᶜ := not_not.mpr (Finset.mem_coe.mpr hkE)
        have hpE₀ : Nat.pair n k ∉ (E₀ : Set ℕ)ᶜ :=
          not_not.mpr (Finset.mem_coe.mpr (Finset.mem_preimage.mp hkE))
        rw [coordProj_apply_of_notMem hkE', coordProj_apply_of_notMem hpE₀]
      · have hkE' : k ∈ (E : Set ℕ)ᶜ := Finset.mem_coe.not.mpr hkE
        have hpE₀ : Nat.pair n k ∈ (E₀ : Set ℕ)ᶜ := by
          rw [mem_compl_iff, Finset.mem_coe]
          exact fun h ↦ hkE (Finset.mem_preimage.mpr h)
        rw [coordProj_apply_of_mem hkE', coordProj_apply_of_mem hpE₀]
    exact hle.trans_lt hE₀
  have htend_slice (x : CombSpace (c0CopiesFamily 𝒬)) :
      Tendsto (fun n : ℕ ↦ ‖(⟨fun k ↦ x (Nat.pair n k), hslice_exh x n⟩ : CombSpace 𝒬)‖)
        cofinite (𝓝 0) := by
    rw [Nat.cofinite_eq_atTop, Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨E₀, hE₀⟩ := isExhMem_iff_forall_pos.mp x.isExhMem (ε / 2) (half_pos hε)
    let N : ℕ := (E₀.image (fun m ↦ m.unpair.1)).sup id + 1
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    have hle : ‖(⟨fun k ↦ x (Nat.pair n k), hslice_exh x n⟩ : CombSpace 𝒬)‖ ≤ ε / 2 := by
      rw [CombSpace.norm_le_iff (half_pos hε).le]
      refine le_trans ?_ hE₀.le
      rw [combENorm_c0CopiesFamily]
      refine le_trans ?_ (le_iSup (fun m ↦
        combENorm 𝒬 (fun k ↦ coordProj (E₀ : Set ℕ)ᶜ x (Nat.pair m k))) n)
      refine combENorm_mono_pointwise 𝒬 fun k ↦ ?_
      have hp_not : Nat.pair n k ∈ (E₀ : Set ℕ)ᶜ := by
        rw [mem_compl_iff, Finset.mem_coe]
        intro hp
        have h1 : (Nat.pair n k).unpair.1 ≤ (E₀.image (fun m ↦ m.unpair.1)).sup id :=
          Finset.le_sup (f := id) (Finset.mem_image_of_mem _ hp)
        rw [Nat.unpair_pair] at h1
        dsimp only [id, N] at h1 hn
        omega
      rw [coordProj_apply_of_mem hp_not]
    exact hle.trans_lt (half_lt_self hε)
  refine
    { toFun := fun x ↦ ⟨fun n ↦ ⟨fun k ↦ x (Nat.pair n k), hslice_exh x n⟩, htend_slice x⟩
      invFun := fun y ↦ ⟨fun m ↦ y m.unpair.1 m.unpair.2, by
        refine isExhMem_iff_forall_pos.mpr fun ε hε ↦ ?_
        have ht : Tendsto (fun n : ℕ ↦ ‖y n‖) atTop (𝓝 0) := by
          rw [← Nat.cofinite_eq_atTop]; exact y.tendsto_norm_cofinite
        obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ht (ε / 2) (half_pos hε)
        choose Bn hBn using fun n ↦ isExhMem_iff_forall_pos.mp (y n).isExhMem (ε / 2) (half_pos hε)
        let E : Finset ℕ := (Finset.range N).biUnion (fun n ↦ (Bn n).image (Nat.pair n))
        refine ⟨E, ?_⟩
        rw [combENorm_c0CopiesFamily]
        refine lt_of_le_of_lt (iSup_le (a := ENNReal.ofReal (ε / 2)) fun n ↦ ?_)
          ((ENNReal.ofReal_lt_ofReal_iff hε).mpr (half_lt_self hε))
        by_cases hn : n < N
        · refine (combENorm_mono_pointwise 𝒬 fun k ↦ ?_).trans (hBn n).le
          by_cases hkB : k ∈ Bn n
          · have hpE : Nat.pair n k ∉ (E : Set ℕ)ᶜ :=
              not_not.mpr (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr
                ⟨n, Finset.mem_range.mpr hn, Finset.mem_image_of_mem _ hkB⟩))
            have hkB' : k ∉ (Bn n : Set ℕ)ᶜ := not_not.mpr (Finset.mem_coe.mpr hkB)
            rw [coordProj_apply_of_notMem hpE, coordProj_apply_of_notMem hkB']
          · have hkB' : k ∈ (Bn n : Set ℕ)ᶜ := Finset.mem_coe.not.mpr hkB
            rw [coordProj_apply_of_mem hkB']
            by_cases hpE : Nat.pair n k ∈ (E : Set ℕ)ᶜ
            · rw [coordProj_apply_of_mem hpE, Nat.unpair_pair]
            · rw [coordProj_apply_of_notMem hpE, abs_zero]; exact abs_nonneg _
        · have hle_n : ‖y n‖ ≤ ε / 2 := by
            have hlt := hN n (not_lt.mp hn)
            rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hlt
            exact hlt.le
          calc combENorm 𝒬 (fun k ↦ coordProj (E : Set ℕ)ᶜ
                (fun m ↦ y m.unpair.1 m.unpair.2) (Nat.pair n k))
              ≤ combENorm 𝒬 (y n) := combENorm_mono_pointwise 𝒬 fun k ↦ by
                refine (abs_coordProj_le (E : Set ℕ)ᶜ _ (Nat.pair n k)).trans_eq ?_
                rw [Nat.unpair_pair]
            _ = ENNReal.ofReal ‖y n‖ := (CombSpace.ofReal_norm 𝒬 (y n)).symm
            _ ≤ ENNReal.ofReal (ε / 2) := ENNReal.ofReal_le_ofReal hle_n⟩
      left_inv := fun x ↦ by ext m; simp [Nat.pair_unpair]
      right_inv := fun y ↦ by ext n k; simp [Nat.unpair_pair]
      map_add' := fun _ _ ↦ by ext n k; rfl
      map_smul' := fun _ _ ↦ by ext n k; rfl
      norm_map' := fun x ↦ by
        let y : C0DirectSum ℝ (fun _ : ℕ ↦ CombSpace 𝒬) :=
          ⟨fun n ↦ ⟨fun k ↦ x (Nat.pair n k), hslice_exh x n⟩, htend_slice x⟩
        change ‖y‖ = ‖x‖
        refine le_antisymm ?_ ?_
        · rw [C0DirectSum.norm_le_iff (norm_nonneg x)]
          intro n
          rw [CombSpace.norm_le_iff (norm_nonneg x), CombSpace.ofReal_norm _ x,
            combENorm_c0CopiesFamily]
          exact le_iSup (fun m ↦ combENorm 𝒬 (fun k ↦ x (Nat.pair m k))) n
        · rw [CombSpace.norm_le_iff (norm_nonneg y), combENorm_c0CopiesFamily]
          refine iSup_le fun n ↦ ?_
          have hyn : (fun k ↦ x (Nat.pair n k)) = (y n : ℕ → ℝ) := rfl
          rw [hyn, ← CombSpace.ofReal_norm 𝒬 (y n)]
          exact ENNReal.ofReal_le_ofReal (C0DirectSum.norm_apply_le_norm y n) }

/-- **Corollary 4.17 (Part 1, `ZOO-fin.tex:781–785`)**: if $\mathcal{P}$ is a universal family,
then $X_{\mathcal{P}}$ contains a complemented isomorphic copy of every Banach space $Z$ with an
$\mathbb{N}$-indexed unconditional Schauder basis. -/
theorem IsUniversalFHC.isComplementedSubspaceIso_of_unconditionalBasis {𝒬 : Set (Set ℕ)}
    (h𝒬 : IsUniversalFHC 𝒬) {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    (u : UnconditionalSchauderBasis ℕ ℝ Z) :
    let _ : IsCover 𝒬 := h𝒬.isFHC.toIsCover
    ContinuousLinearMap.IsComplementedSubspaceIso ℝ Z (CombSpace 𝒬) := by
  let _ : IsFHC 𝒬 := h𝒬.isFHC
  obtain ⟨ℱ, hℱ, hZℱ⟩ := exists_prereqFamily_isComplementedSubspaceIso u
  exact hZℱ.trans (@IsUniversalFHC.isComplementedSubspaceIso_combSpace 𝒬 h𝒬 ℱ hℱ)

/-- **$c_0$-stability of $X_{\mathcal{P}}$ (`ZOO-fin.tex:781–785`)**: for every universal family
$\mathcal{P}$, $X_{\mathcal{P}}$ is isomorphic to $(\bigoplus_{n \in \mathbb{N}}
X_{\mathcal{P}})_{c_0}$. -/
theorem IsUniversalFHC.nonempty_continuousLinearEquiv_c0DirectSum {𝒬 : Set (Set ℕ)}
    (h𝒬 : IsUniversalFHC 𝒬) :
    let _ : IsCover 𝒬 := h𝒬.isFHC.toIsCover
    Nonempty (CombSpace 𝒬 ≃L[ℝ] C0DirectSum ℝ (fun _ : ℕ ↦ CombSpace 𝒬)) := by
  let _ : IsFHC 𝒬 := h𝒬.isFHC
  have hXY : ContinuousLinearMap.IsComplementedSubspaceIso ℝ (CombSpace 𝒬)
      (C0DirectSum ℝ (fun _ : ℕ ↦ CombSpace 𝒬)) := by
    refine ContinuousLinearMap.isComplementedSubspaceIso_iff.mpr
      ⟨C0DirectSum.single (𝕜 := ℝ) (X := fun _ : ℕ ↦ CombSpace 𝒬) 0,
        C0DirectSum.proj (𝕜 := ℝ) (X := fun _ : ℕ ↦ CombSpace 𝒬) 0, ?_⟩
    ext x k
    change (C0DirectSum.single (𝕜 := ℝ) (X := fun _ : ℕ ↦ CombSpace 𝒬) 0 x) 0 k = x k
    simp
  have hYX : ContinuousLinearMap.IsComplementedSubspaceIso ℝ
      (C0DirectSum ℝ (fun _ : ℕ ↦ CombSpace 𝒬)) (CombSpace 𝒬) :=
    (ContinuousLinearMap.IsComplementedSubspaceIso.of_continuousLinearEquiv
      (CombSpace.c0CopiesEquivC0DirectSum 𝒬).symm.toContinuousLinearEquiv).trans
      (h𝒬.isComplementedSubspaceIso_combSpace (c0CopiesFamily 𝒬))
  have hstab : Nonempty (C0DirectSum ℝ (fun _ : ℕ ↦ CombSpace 𝒬) ≃L[ℝ]
      C0DirectSum ℝ (fun _ : ℕ ↦ C0DirectSum ℝ (fun _ : ℕ ↦ CombSpace 𝒬))) :=
    ⟨(C0DirectSum.natStabilizeEquiv (𝕜 := ℝ) (CombSpace 𝒬)).symm.toContinuousLinearEquiv⟩
  exact ContinuousLinearMap.nonempty_continuousLinearEquiv_of_complemented_universal hXY hYX hstab

/-- **Corollary 4.17 (Part 2 — Pełczyński universal space isomorphism, `ZOO-fin.tex:781–785`)**:
for any universal family $\mathcal{P}$ and any Banach space $U$ with an $\mathbb{N}$-indexed
unconditional Schauder basis that contains complemented copies of all Banach spaces (in `Type`)
admitting an $\mathbb{N}$-indexed unconditional Schauder basis, $U \simeqL[\mathbb{R}]
X_{\mathcal{P}}$. -/
theorem IsUniversalFHC.nonempty_continuousLinearEquiv_of_pelczynskiUniversal {𝒬 : Set (Set ℕ)}
    (h𝒬 : IsUniversalFHC 𝒬) {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]
    (u : UnconditionalSchauderBasis ℕ ℝ U)
    (hU_univ : ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X],
      UnconditionalSchauderBasis ℕ ℝ X → ContinuousLinearMap.IsComplementedSubspaceIso ℝ X U) :
    let _ : IsCover 𝒬 := h𝒬.isFHC.toIsCover
    Nonempty (U ≃L[ℝ] CombSpace 𝒬) := by
  let _ : IsFHC 𝒬 := h𝒬.isFHC
  have hUP : ContinuousLinearMap.IsComplementedSubspaceIso ℝ U (CombSpace 𝒬) :=
    h𝒬.isComplementedSubspaceIso_of_unconditionalBasis u
  have hPU : ContinuousLinearMap.IsComplementedSubspaceIso ℝ (CombSpace 𝒬) U :=
    hU_univ (CombSpace 𝒬) (CombSpace.basis 𝒬)
  exact ContinuousLinearMap.nonempty_continuousLinearEquiv_of_complemented_universal hUP hPU
    h𝒬.nonempty_continuousLinearEquiv_c0DirectSum

/-- **Remark 4.19 (`ZOO-fin.tex:792–796`, answering Pełczyński's Problem 4)**: for every
$\mathcal{F} \in \mathrm{FHC}(\mathbb{N})$ — in particular for every universal family $\mathcal{P}$
— the canonical unconditional basis $(e_n)$ of $X_{\mathcal{F}}$ is **not** permutatively equivalent
to any universal unconditional Schauder basis $u$. -/
theorem not_isPermutativelyEquivalent_combSpace_basis_of_isUniversal (ℱ : Set (Set ℕ)) [IsFHC ℱ]
    {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (u : UnconditionalSchauderBasis ℕ ℝ U) (hu : u.IsUniversal) :
    ¬ (CombSpace.basis ℱ).IsPermutativelyEquivalent u := by
  refine UnconditionalSchauderBasis.not_isPermutativelyEquivalent_of_forall_subseq_copy_or_saturated
    (CombSpace.basis ℱ) u hu fun φ hφ ↦ ?_
  let 𝒢 : Set (Set ℕ) := {G : Set ℕ | φ '' G ∈ ℱ}
  have h𝒢 : IsFHC 𝒢 :=
    { empty_mem := by simpa [𝒢] using IsFHC.empty_mem (ℱ := ℱ)
      finite := fun G hG ↦ (IsFHC.finite (ℱ := ℱ) hG).of_finite_image hφ.injective.injOn
      subset_mem := fun A B hAB hB ↦ IsHereditary.subset_mem (𝒞 := ℱ) (image_mono hAB) hB
      covers := fun n ↦ ⟨{n}, by simpa [𝒢] using IsFHC.singleton_mem ℱ (φ n), mem_singleton n⟩ }
  let _ : IsFHC 𝒢 := h𝒢
  let J : CombSpace 𝒢 →ₗᵢ[ℝ] CombSpace ℱ :=
    CombSpace.embedOfInjLI hφ.injective (fun _ ↦ Iff.rfl)
  let M : Submodule ℝ (CombSpace ℱ) :=
    (Submodule.span ℝ (Set.range (CombSpace.basis ℱ ∘ φ))).topologicalClosure
  have hbasis_eq (n : ℕ) : J (CombSpace.basisVec 𝒢 n) = (CombSpace.basis ℱ ∘ φ) n := by
    change CombSpace.embedOfInjLI hφ.injective _ (CombSpace.basisVec 𝒢 n) =
      CombSpace.basis ℱ (φ n)
    rw [CombSpace.embedOfInjLI_basisVec, CombSpace.basis_apply]
  have hrange_eq : Set.range J = (M : Set (CombSpace ℱ)) := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨y, rfl⟩
      have hy_cl := CombSpace.dense_span_basisVec 𝒢 y
      rw [mem_closure_iff_nhds] at hy_cl
      change J y ∈ (M : Set (CombSpace ℱ))
      rw [Submodule.topologicalClosure_coe, mem_closure_iff_nhds]
      intro V hV
      obtain ⟨w, hwV, hw_span⟩ := hy_cl _ (J.continuous.continuousAt.preimage_mem_nhds hV)
      refine ⟨J w, hwV, ?_⟩
      clear hwV
      induction hw_span using Submodule.span_induction with
      | mem _ hx =>
        rcases hx with ⟨n, rfl⟩
        rw [hbasis_eq]
        exact Submodule.subset_span ⟨n, rfl⟩
      | zero => simp
      | add _ _ _ _ ih₁ ih₂ => rw [map_add]; exact Submodule.add_mem _ ih₁ ih₂
      | smul c _ _ ih => rw [map_smul]; exact Submodule.smul_mem _ c ih
    · have hclosed : IsClosed (Set.range J) := by
        rw [← Set.image_univ]
        exact (J.isometry.isUniformInducing.isComplete_iff.mpr isComplete_univ).isClosed
      change (M : Set (CombSpace ℱ)) ⊆ Set.range J
      rw [Submodule.topologicalClosure_coe]
      refine closure_minimal ?_ hclosed
      change ((Submodule.span ℝ (Set.range (CombSpace.basis ℱ ∘ φ)) :
        Submodule ℝ (CombSpace ℱ)) : Set (CombSpace ℱ)) ⊆ (J.toLinearMap.range : Set (CombSpace ℱ))
      rw [SetLike.coe_subset_coe, Submodule.span_le]
      rintro _ ⟨n, rfl⟩
      exact LinearMap.mem_range.mpr ⟨CombSpace.basisVec 𝒢 n, hbasis_eq n⟩
  have hJM (y : CombSpace 𝒢) : J y ∈ M := by
    rw [← SetLike.mem_coe, ← hrange_eq]; exact ⟨y, rfl⟩
  let R := CombSpace.retractOfInjCLM (𝒢 := 𝒢) (𝒬 := ℱ) hφ.injective (fun _ ↦ Iff.rfl)
  have hRJ (y : CombSpace 𝒢) : R (J y) = y :=
    congrFun (congrArg DFunLike.coe
      (CombSpace.retractOfInjCLM_comp_embedOfInjLI hφ.injective (fun _ ↦ Iff.rfl))) y
  have hJR (x : M) : J (R x.1) = x.1 := by
    have hx : x.1 ∈ Set.range J := by rw [hrange_eq]; exact x.2
    rcases hx with ⟨y, hy⟩
    rw [← hy, hRJ]
  let eGM : CombSpace 𝒢 ≃L[ℝ] M :=
    ContinuousLinearEquiv.equivOfInverse
      (J.toContinuousLinearMap.codRestrict M hJM)
      (R.comp M.subtypeL)
      hRJ
      (fun x ↦ Subtype.ext (hJR x))
  by_cases hcp : IsCantorCompact 𝒢
  · exact Or.inr ((NormedSpace.IsSaturatedBy.congr
      (ContinuousLinearEquiv.refl ℝ C₀(ℕ, ℝ)) eGM).mp
      (isSaturatedBy_zeroAtInfty_of_isCantorCompact hcp))
  · exact Or.inl ((NormedSpace.ContainsCopy.congr
      (ContinuousLinearEquiv.refl ℝ ℓ^1(ℕ, ℝ)) eGM).mp
      (containsCopy_lp_one_of_not_isCantorCompact hcp))

end PelczynskiUniversal

end Papers.arxiv_2404_01733
