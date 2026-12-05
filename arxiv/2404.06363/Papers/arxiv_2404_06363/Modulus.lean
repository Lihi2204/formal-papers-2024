/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathan Albin, Joan Lind, Anna Melikyan,
   Pietro Poggi‐Corradini, "Minimizing the Determinant of the Graph Laplacian",
   arXiv:2404.06363, https://arxiv.org/abs/2404.06363v1, DOI: https://doi.org/10.1002/jgt.23275.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_06363.KLProjection
public import Papers.arxiv_2404_06363.Entropy

/-!
# Spanning-Tree Modulus, Minimum Expected Overlap, and `MEO`-Fair Trees

This module formalizes the spanning-tree $2$-modulus dual optimization problem (Minimum Expected
Overlap, $\mathrm{MEO}$), uniqueness of the optimal marginal edge usage $\eta^*$, first-order KKT
and complementary-slackness optimality conditions, and the family $\Gamma_G^f$ of
$\mathrm{MEO}$-fair spanning trees on finite multigraphs (`Graph α β`) from `arXiv:2404.06363`
(`main.tex`), proved unconditionally under standard Lean axioms.

## Main declarations

* `expectedOverlap`, `expectedOverlap_def`, `expectedOverlap_nonneg_of_nonneg`,
  `finsum_edgeUsage_mul_eq_finsum_treeLength`, `expectedOverlap_eq_finsum_sq_edgeUsage`,
  `expectedOverlap_eq_finsum_mul_treeLength`, `bddBelow_image_expectedOverlap_isTreePMF`:
  Minimum Expected Overlap objective and its quadratic edge-usage and tree-length identities.
* `meoInf`, `meoInf_def`, `meoInf_nonneg`, `meoInf_le_of_isTreePMF`,
  `IsMEOOptimal`, `isMEOOptimal_iff`, `isMEOOptimal_iff_eq_meoInf`,
  `exists_isMEOOptimal`, `edgeUsage_eq_of_isMEOOptimal`,
  `optimalEdgeUsage`, `optimalEdgeUsage_def`, `optimalEdgeUsage_eq_of_isMEOOptimal`,
  `isMEOOptimal_iff_forall_treeLength_ge`, `IsMEOOptimal.treeLength_eq_of_pos`:
  optimal $\mathrm{MEO}$ value, existence of optimal spanning-tree PMFs, uniqueness of $\eta^*$,
  and first-order KKT / complementary-slackness characterizations.
* `meoFairTrees`, `meoFairTrees_def`, `mem_meoFairTrees_iff`,
  `meoFairTrees_subset_spanningTreeSets`, `meoFairTrees_nonempty`,
  `isMEOOptimal_iff_of_isHomogeneous`, `IsHomogeneous.edgeUsage_eq_inv_oneDensity_of_isMEOOptimal`,
  `meoFairTrees_eq_fairTrees_of_isHomogeneous`:
  $\mathrm{MEO}$-fair spanning trees $\Gamma_G^f$, constant optimal edge usage $\theta(G)^{-1}$ on
  homogeneous multigraphs, and consistency with $\beta$-fair trees under uniform edge weights.

## Source correspondence

Source file: `main.tex` (`arXiv:2404.06363`):

* `\label{sec:connections-to-sptmod}` (lines 1169--1178): `expectedOverlap`,
  `expectedOverlap_eq_finsum_sq_edgeUsage`, `meoInf`, `IsMEOOptimal`,
  `exists_isMEOOptimal`, `edgeUsage_eq_of_isMEOOptimal`, `optimalEdgeUsage`,
  `isMEOOptimal_iff_forall_treeLength_ge`, `IsMEOOptimal.treeLength_eq_of_pos`, `meoFairTrees`,
  `isMEOOptimal_iff_of_isHomogeneous`, `IsHomogeneous.edgeUsage_eq_inv_oneDensity_of_isMEOOptimal`,
  `meoFairTrees_eq_fairTrees_of_isHomogeneous`.

## Formalization Notes

None.
-/

public section

open Graph Set
open scoped Graph

universe u v

namespace Papers.arxiv_2404_06363

/-! ### 1. Minimum Expected Overlap (`MEO`), Optimal Edge Usage, and `MEO`-Fair Trees -/

section MEO
variable {α : Type u} {β : Type v} {G : Graph α β}

private lemma dite_eq_left {P : Prop} {γ : Sort*} {inst : Decidable P} {f : P → γ} {g : ¬ P → γ}
    (h : P) : @dite γ P inst f g = f h :=
  @dite_eq_left_of_eq_true γ P inst f g (eq_true h)

/-- Expected overlap `∑_{γ ∈ Γ} ∑_{γ' ∈ Γ} μ(γ) μ(γ') |γ ∩ γ'|` of two independent spanning trees
drawn from `μ`. -/
noncomputable def expectedOverlap (G : Graph α β) (μ : Set β → ℝ) : ℝ :=
  ∑ᶠ γ ∈ G.spanningTreeSets, ∑ᶠ γ' ∈ G.spanningTreeSets, μ γ * μ γ' * ((γ ∩ γ').ncard : ℝ)

/-- Definitional expansion of `expectedOverlap`. -/
theorem expectedOverlap_def (G : Graph α β) (μ : Set β → ℝ) :
    expectedOverlap G μ =
      ∑ᶠ γ ∈ G.spanningTreeSets, ∑ᶠ γ' ∈ G.spanningTreeSets, μ γ * μ γ' * ((γ ∩ γ').ncard : ℝ) := by
  rfl

/-- Expected overlap is nonnegative whenever `μ` is nonnegative on `G.spanningTreeSets`. -/
theorem expectedOverlap_nonneg_of_nonneg {μ : Set β → ℝ}
    (hμ : ∀ γ ∈ G.spanningTreeSets, 0 ≤ μ γ) : 0 ≤ expectedOverlap G μ :=
  finsum_nonneg fun γ ↦ finsum_nonneg fun hγ ↦ finsum_nonneg fun γ' ↦ finsum_nonneg fun hγ' ↦
    mul_nonneg (mul_nonneg (hμ γ hγ) (hμ γ' hγ')) (Nat.cast_nonneg _)

/-- Bilinear edge-usage / tree-length identity:
`∑_{e ∈ E(G)} η_ν(e) η_μ(e) = ∑_{γ ∈ Γ} ν(γ) ℓ_{η_μ}(γ)`. -/
theorem finsum_edgeUsage_mul_eq_finsum_treeLength [Finite E(G)] (ν μ : Set β → ℝ) :
    ∑ᶠ e ∈ E(G), edgeUsage G ν e * edgeUsage G μ e =
      ∑ᶠ γ ∈ G.spanningTreeSets, ν γ * treeLength G (edgeUsage G μ) γ := by
  have hEfin : E(G).Finite := Set.toFinite E(G)
  have hΓfin := G.finite_spanningTreeSets
  rw [finsum_mem_eq_finite_toFinset_sum _ hEfin, finsum_mem_eq_finite_toFinset_sum _ hΓfin]
  simp_rw [edgeUsage_def G ν, treeLength_def G (edgeUsage G μ),
    finsum_mem_eq_finite_toFinset_sum _ hΓfin, finsum_mem_eq_finite_toFinset_sum _ hEfin,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun γ _ ↦ Finset.sum_congr rfl fun e _ ↦ by ring

/-- **Usage-matrix quadratic identity (`μᵀ 𝒩 𝒩ᵀ μ`)**: on any finite-edge multigraph `G`,
`expectedOverlap G μ = ∑_{e ∈ E(G)} (edgeUsage G μ e) ^ 2`. -/
theorem expectedOverlap_eq_finsum_sq_edgeUsage [Finite E(G)] (μ : Set β → ℝ) :
    expectedOverlap G μ = ∑ᶠ e ∈ E(G), (edgeUsage G μ e) ^ 2 := by
  have hEfin : E(G).Finite := Set.toFinite E(G)
  have hΓfin := G.finite_spanningTreeSets
  have hinter_eq : ∀ γ ∈ hΓfin.toFinset, ∀ γ' ∈ hΓfin.toFinset, ((γ ∩ γ').ncard : ℝ) =
      ∑ e ∈ hEfin.toFinset, edgeUsageMatrix G γ e * edgeUsageMatrix G γ' e := fun γ hγ γ' _ ↦ by
    have hγE : γ ⊆ E(G) := (mem_spanningTreeSets_iff.mp (hΓfin.mem_toFinset.mp hγ)).1
    have hIfin : (γ ∩ γ').Finite := hEfin.subset (inter_subset_left.trans hγE)
    have h1 : ((γ ∩ γ').ncard : ℝ) = ∑ _e ∈ hIfin.toFinset, (1 : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one, Set.ncard_eq_toFinset_card _ hIfin]
    rw [h1, ← Finset.sum_subset
      (fun e he ↦ hEfin.mem_toFinset.mpr (hγE (hIfin.mem_toFinset.mp he).1)) fun e _ hn ↦ by
        by_cases heγ : e ∈ γ
        · simp [heγ, show e ∉ γ' from fun h ↦ hn (hIfin.mem_toFinset.mpr ⟨heγ, h⟩)]
        · simp [heγ]]
    exact Finset.sum_congr rfl fun e he ↦ by
      obtain ⟨ha, hb⟩ := hIfin.mem_toFinset.mp he; simp [ha, hb]
  rw [expectedOverlap_def, finsum_mem_eq_finite_toFinset_sum _ hΓfin,
    finsum_mem_eq_finite_toFinset_sum _ hEfin]
  have hinner : ∀ γ ∈ hΓfin.toFinset,
      ∑ᶠ γ' ∈ G.spanningTreeSets, μ γ * μ γ' * ((γ ∩ γ').ncard : ℝ) =
        ∑ e ∈ hEfin.toFinset, (edgeUsageMatrix G γ e * μ γ) * edgeUsage G μ e := fun γ hγ ↦ by
    rw [finsum_mem_eq_finite_toFinset_sum _ hΓfin]
    have hstep : ∑ γ' ∈ hΓfin.toFinset, μ γ * μ γ' * ((γ ∩ γ').ncard : ℝ) =
        ∑ γ' ∈ hΓfin.toFinset, ∑ e ∈ hEfin.toFinset,
          (edgeUsageMatrix G γ e * μ γ) * (edgeUsageMatrix G γ' e * μ γ') :=
      Finset.sum_congr rfl fun γ' hγ' ↦ by
        rw [hinter_eq γ hγ γ' hγ', Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hstep, Finset.sum_comm]
    exact Finset.sum_congr rfl fun e _ ↦ by
      rw [← Finset.mul_sum, ← finsum_mem_eq_finite_toFinset_sum _ hΓfin, ← edgeUsage_def]
  rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
  exact Finset.sum_congr rfl fun e _ ↦ by
    rw [← Finset.sum_mul, ← finsum_mem_eq_finite_toFinset_sum _ hΓfin, ← edgeUsage_def, sq]

/-- Tree-length representation `expectedOverlap G μ = ∑_{γ ∈ Γ} μ(γ) ℓ_{η_μ}(γ)`. -/
theorem expectedOverlap_eq_finsum_mul_treeLength [Finite E(G)] (μ : Set β → ℝ) :
    expectedOverlap G μ = ∑ᶠ γ ∈ G.spanningTreeSets, μ γ * treeLength G (edgeUsage G μ) γ := by
  rw [expectedOverlap_eq_finsum_sq_edgeUsage (G := G) μ,
    ← finsum_edgeUsage_mul_eq_finsum_treeLength (G := G) μ μ]
  exact finsum_mem_congr rfl fun e _ ↦ sq (edgeUsage G μ e)

/-- The image of `{μ | IsTreePMF G μ}` under `expectedOverlap G` is bounded below by `0`. -/
theorem bddBelow_image_expectedOverlap_isTreePMF (G : Graph α β) :
    BddBelow (expectedOverlap G '' {μ | IsTreePMF G μ}) :=
  ⟨0, by
    rintro _ ⟨μ, hμ, rfl⟩
    exact expectedOverlap_nonneg_of_nonneg ((isTreePMF_iff G μ).mp hμ).1⟩

/-- Optimal value `inf_{μ ∈ 𝒫(Γ)} E_μ |γ ∩ γ'|` of the Minimum Expected Overlap (`MEO`) problem. -/
noncomputable def meoInf (G : Graph α β) : ℝ :=
  sInf (expectedOverlap G '' {μ | IsTreePMF G μ})

/-- Definitional expansion of `meoInf`. -/
theorem meoInf_def (G : Graph α β) :
    meoInf G = sInf (expectedOverlap G '' {μ | IsTreePMF G μ}) := by rfl

/-- The Minimum Expected Overlap value `meoInf G` is always nonnegative. -/
theorem meoInf_nonneg (G : Graph α β) : 0 ≤ meoInf G := by
  rw [meoInf_def]
  by_cases hne : {μ | IsTreePMF G μ}.Nonempty
  · refine le_csInf (hne.image (expectedOverlap G)) ?_
    rintro _ ⟨μ, hμ, rfl⟩
    exact expectedOverlap_nonneg_of_nonneg ((isTreePMF_iff G μ).mp hμ).1
  · rw [not_nonempty_iff_eq_empty.mp hne, image_empty, Real.sInf_empty]

/-- Every spanning-tree PMF bounds `meoInf G` from above. -/
theorem meoInf_le_of_isTreePMF {μ : Set β → ℝ} (hμ : IsTreePMF G μ) :
    meoInf G ≤ expectedOverlap G μ :=
  csInf_le (bddBelow_image_expectedOverlap_isTreePMF G) ⟨μ, hμ, rfl⟩

/-- `μ` is an optimal spanning-tree PMF for the Minimum Expected Overlap (`MEO`) problem on `G`. -/
def IsMEOOptimal (G : Graph α β) (μ : Set β → ℝ) : Prop :=
  IsTreePMF G μ ∧ ∀ ν, IsTreePMF G ν → expectedOverlap G μ ≤ expectedOverlap G ν

@[simp, grind =] theorem isMEOOptimal_iff (G : Graph α β) (μ : Set β → ℝ) :
    IsMEOOptimal G μ ↔
      IsTreePMF G μ ∧ ∀ ν, IsTreePMF G ν → expectedOverlap G μ ≤ expectedOverlap G ν := by rfl

/-- `μ` is `MEO`-optimal if and only if `μ` is a spanning-tree PMF achieving `meoInf G`. -/
theorem isMEOOptimal_iff_eq_meoInf {μ : Set β → ℝ} :
    IsMEOOptimal G μ ↔ IsTreePMF G μ ∧ expectedOverlap G μ = meoInf G := by
  refine ⟨fun ⟨hμ, hle⟩ ↦ ⟨hμ, le_antisymm ?_ (meoInf_le_of_isTreePMF hμ)⟩,
    fun ⟨hμ, heq⟩ ↦ ⟨hμ, fun ν hν ↦ heq ▸ meoInf_le_of_isTreePMF hν⟩⟩
  refine le_csInf (Set.Nonempty.image (expectedOverlap G) ⟨μ, hμ⟩) ?_
  rintro _ ⟨ν, hν, rfl⟩; exact hle ν hν

private lemma isTreePMF_and_edgeUsage_convex [Finite E(G)] {μ₁ μ₂ : Set β → ℝ}
    (h₁ : IsTreePMF G μ₁) (h₂ : IsTreePMF G μ₂) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    let ν : Set β → ℝ := fun γ ↦ (1 - t) * μ₁ γ + t * μ₂ γ
    IsTreePMF G ν ∧
      ∀ e : β, edgeUsage G ν e = (1 - t) * edgeUsage G μ₁ e + t * edgeUsage G μ₂ e := by
  intro ν
  have hΓfin := G.finite_spanningTreeSets
  obtain ⟨hnn₁, hsum₁⟩ := (isTreePMF_iff G μ₁).mp h₁
  obtain ⟨hnn₂, hsum₂⟩ := (isTreePMF_iff G μ₂).mp h₂
  refine ⟨(isTreePMF_iff G ν).mpr ⟨fun γ hγ ↦ add_nonneg (mul_nonneg (by linarith) (hnn₁ γ hγ))
      (mul_nonneg ht0 (hnn₂ γ hγ)), by
    rw [finsum_mem_eq_finite_toFinset_sum _ hΓfin]; dsimp only [ν]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← finsum_mem_eq_finite_toFinset_sum _ hΓfin, ← finsum_mem_eq_finite_toFinset_sum _ hΓfin,
      hsum₁, hsum₂]; ring⟩, fun e ↦ ?_⟩
  rw [edgeUsage_def, edgeUsage_def, edgeUsage_def, finsum_mem_eq_finite_toFinset_sum _ hΓfin,
    finsum_mem_eq_finite_toFinset_sum _ hΓfin, finsum_mem_eq_finite_toFinset_sum _ hΓfin,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by dsimp only [ν]; ring

/-- **Existence of `MEO`-optimal spanning-tree PMFs**: every connected finite-edge multigraph `G`
admits at least one `MEO`-optimal spanning-tree PMF. -/
theorem exists_isMEOOptimal [Finite E(G)] (hG : G.Connected) : ∃ μ, IsMEOOptimal G μ := by
  classical
  have hEfin : E(G).Finite := Set.toFinite E(G)
  have hΓfin := G.finite_spanningTreeSets
  let ι := hΓfin.toFinset
  have hpos := hG.spanningTreeCount_pos
  rw [spanningTreeCount_def, Set.ncard_pos hΓfin] at hpos
  obtain ⟨γ₀, hγ₀⟩ := hpos
  let i₀ : ι := ⟨γ₀, hΓfin.mem_toFinset.mpr hγ₀⟩
  let Δ : Set (ι → ℝ) := Set.Icc 0 1 ∩ {m | ∑ γ : ι, m γ = 1}
  have hΔ_compact : IsCompact Δ := isCompact_Icc.of_isClosed_subset
    (isClosed_Icc.inter (isClosed_eq
      (continuous_finsetSum Finset.univ fun γ _ ↦ continuous_apply γ) continuous_const))
    inter_subset_left
  have hΔ_ne : Δ.Nonempty := ⟨Pi.single i₀ 1,
    ⟨fun γ ↦ by by_cases h : γ = i₀ <;> simp [h],
     fun γ ↦ by by_cases h : γ = i₀ <;> simp [h]⟩, by simp⟩
  let μOf : (ι → ℝ) → Set β → ℝ := fun m γ ↦ if h : γ ∈ ι then m ⟨γ, h⟩ else 0
  have heu_μOf : ∀ (m : ι → ℝ) (e : β),
      edgeUsage G (μOf m) e = ∑ γ : ι, edgeUsageMatrix G γ.1 e * m γ := fun m e ↦ by
    rw [edgeUsage_def, finsum_mem_eq_finite_toFinset_sum _ hΓfin, ← Finset.sum_attach ι]
    exact Finset.sum_congr rfl fun γ _ ↦ by simp [μOf, γ.2]
  let obj : (ι → ℝ) → ℝ := fun m ↦ expectedOverlap G (μOf m)
  have hcont : Continuous obj := by
    have heq : obj =
        fun m ↦ ∑ e ∈ hEfin.toFinset, (∑ γ : ι, edgeUsageMatrix G γ.1 e * m γ) ^ 2 := by
      ext m; dsimp only [obj]
      rw [expectedOverlap_eq_finsum_sq_edgeUsage, finsum_mem_eq_finite_toFinset_sum _ hEfin]
      exact Finset.sum_congr rfl fun e _ ↦ by rw [heu_μOf]
    rw [heq]
    exact continuous_finsetSum hEfin.toFinset fun e _ ↦
      ((continuous_finsetSum Finset.univ fun γ _ ↦
        continuous_const.mul (continuous_apply γ)).pow 2)
  obtain ⟨mStar, hmStar_Δ, hmStar_min⟩ := hΔ_compact.exists_isMinOn hΔ_ne hcont.continuousOn
  have hμStar_pmf : IsTreePMF G (μOf mStar) := (isTreePMF_iff G _).mpr
    ⟨fun γ hγ ↦ by
      have hγ' := hΓfin.mem_toFinset.mpr hγ
      dsimp only [μOf]; rw [dite_eq_left hγ']; exact hmStar_Δ.1.1 ⟨γ, hγ'⟩,
     by
      rw [finsum_mem_eq_finite_toFinset_sum _ hΓfin, ← Finset.sum_attach ι]
      simpa [μOf, Subtype.coe_prop] using hmStar_Δ.2⟩
  refine ⟨μOf mStar, (isMEOOptimal_iff G _).mpr ⟨hμStar_pmf, fun ν hν ↦ ?_⟩⟩
  obtain ⟨hν_nn, hν_sum⟩ := (isTreePMF_iff G ν).mp hν
  let mν : ι → ℝ := fun γ ↦ ν γ.1
  have hmν_Δ : mν ∈ Δ := ⟨⟨fun γ ↦ hν_nn γ.1 (hΓfin.mem_toFinset.mp γ.2), fun γ ↦ by
      change ν γ.1 ≤ 1; rw [← hν_sum, finsum_mem_eq_finite_toFinset_sum _ hΓfin]
      exact Finset.single_le_sum (fun γ' hγ' ↦ hν_nn γ' (hΓfin.mem_toFinset.mp hγ')) γ.2⟩,
    by
      change ∑ γ : ι, ν γ.1 = 1
      rw [Finset.sum_coe_sort ι ν, ← finsum_mem_eq_finite_toFinset_sum _ hΓfin, hν_sum]⟩
  have hobj_eq : obj mν = expectedOverlap G ν := by
    dsimp only [obj]
    rw [expectedOverlap_eq_finsum_sq_edgeUsage, expectedOverlap_eq_finsum_sq_edgeUsage]
    refine finsum_mem_congr rfl fun e _ ↦ ?_
    rw [heu_μOf mν e, edgeUsage_def, finsum_mem_eq_finite_toFinset_sum _ hΓfin,
      ← Finset.sum_coe_sort ι]
  exact hobj_eq ▸ hmStar_min hmν_Δ

/-- **Uniqueness of optimal marginal edge usage `η*`**: any two `MEO`-optimal spanning-tree PMFs
induce identical marginal edge usage probabilities on every edge. -/
theorem edgeUsage_eq_of_isMEOOptimal [Finite E(G)] {μ₁ μ₂ : Set β → ℝ}
    (h₁ : IsMEOOptimal G μ₁) (h₂ : IsMEOOptimal G μ₂) (e : β) :
    edgeUsage G μ₁ e = edgeUsage G μ₂ e := by
  by_cases heG : e ∈ E(G)
  · have hEfin : E(G).Finite := Set.toFinite E(G)
    obtain ⟨hpmf₁, hmin₁⟩ := (isMEOOptimal_iff G μ₁).mp h₁
    obtain ⟨hpmf₂, hmin₂⟩ := (isMEOOptimal_iff G μ₂).mp h₂
    obtain ⟨hMid_pmf, heu_mid⟩ :=
      isTreePMF_and_edgeUsage_convex hpmf₁ hpmf₂ (t := 1 / 2) (by norm_num) (by norm_num)
    have heq_val : expectedOverlap G μ₁ = expectedOverlap G μ₂ :=
      le_antisymm (hmin₁ μ₂ hpmf₂) (hmin₂ μ₁ hpmf₁)
    have hle_mid := hmin₁ _ hMid_pmf
    have hpara : expectedOverlap G (fun γ ↦ (1 - 1 / 2) * μ₁ γ + 1 / 2 * μ₂ γ) =
        (expectedOverlap G μ₁ + expectedOverlap G μ₂) / 2 -
          (∑ f ∈ hEfin.toFinset, (edgeUsage G μ₁ f - edgeUsage G μ₂ f) ^ 2) / 4 := by
      rw [expectedOverlap_eq_finsum_sq_edgeUsage, expectedOverlap_eq_finsum_sq_edgeUsage,
        expectedOverlap_eq_finsum_sq_edgeUsage, finsum_mem_eq_finite_toFinset_sum _ hEfin,
        finsum_mem_eq_finite_toFinset_sum _ hEfin, finsum_mem_eq_finite_toFinset_sum _ hEfin,
        ← Finset.sum_add_distrib, Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun f _ ↦ by rw [heu_mid f]; ring
    have hsum_sq_zero : ∑ f ∈ hEfin.toFinset, (edgeUsage G μ₁ f - edgeUsage G μ₂ f) ^ 2 = 0 :=
      le_antisymm (by linarith) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg
      fun _ _ ↦ sq_nonneg _).mp hsum_sq_zero e (hEfin.mem_toFinset.mpr heG)))
  · rw [edgeUsage_eq_zero_of_notMem_edgeSet μ₁ heG, edgeUsage_eq_zero_of_notMem_edgeSet μ₂ heG]

/-- Canonical optimal marginal edge usage `η*` for the Minimum Expected Overlap problem on `G`
(equal to `0` when `E(G)` is infinite or `G` is disconnected). -/
noncomputable def optimalEdgeUsage (G : Graph α β) : β → ℝ :=
  @dite (β → ℝ) (E(G).Finite ∧ G.Connected) (Classical.propDecidable _)
    (fun h ↦ edgeUsage G (Classical.choose (@exists_isMEOOptimal α β G h.1.to_subtype h.2)))
    (fun _ ↦ 0)

/-- Definitional expansion of `optimalEdgeUsage`. -/
theorem optimalEdgeUsage_def (G : Graph α β) :
    optimalEdgeUsage G =
      @dite (β → ℝ) (E(G).Finite ∧ G.Connected) (Classical.propDecidable _)
        (fun h ↦ edgeUsage G (Classical.choose (@exists_isMEOOptimal α β G h.1.to_subtype h.2)))
        (fun _ ↦ 0) := by rfl

/-- For every `MEO`-optimal spanning-tree PMF `μ` on a finite-edge multigraph `G`,
`optimalEdgeUsage G = edgeUsage G μ`. -/
theorem optimalEdgeUsage_eq_of_isMEOOptimal [Finite E(G)] {μ : Set β → ℝ}
    (hμ : IsMEOOptimal G μ) : optimalEdgeUsage G = edgeUsage G μ := by
  have h : E(G).Finite ∧ G.Connected :=
    ⟨Set.toFinite E(G), ((isMEOOptimal_iff G μ).mp hμ).1.connected⟩
  rw [optimalEdgeUsage_def, dite_eq_left h]; funext e
  exact edgeUsage_eq_of_isMEOOptimal
    (Classical.choose_spec (@exists_isMEOOptimal α β G h.1.to_subtype h.2)) hμ e

private lemma expectedOverlap_sub_eq [Finite E(G)] (ν μ : Set β → ℝ) :
    expectedOverlap G ν - expectedOverlap G μ =
      (∑ e ∈ (Set.toFinite E(G)).toFinset, (edgeUsage G ν e - edgeUsage G μ e) ^ 2) +
        2 * ((∑ᶠ e ∈ E(G), edgeUsage G ν e * edgeUsage G μ e) - expectedOverlap G μ) := by
  have hEfin : E(G).Finite := Set.toFinite E(G)
  rw [expectedOverlap_eq_finsum_sq_edgeUsage (G := G) ν,
    expectedOverlap_eq_finsum_sq_edgeUsage (G := G) μ,
    finsum_mem_eq_finite_toFinset_sum _ hEfin, finsum_mem_eq_finite_toFinset_sum _ hEfin,
    finsum_mem_eq_finite_toFinset_sum _ hEfin, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun e _ ↦ by ring

/-- **First-order KKT optimality characterization for `MEO`**: on a finite-edge multigraph `G`, a
function `μ` is `MEO`-optimal if and only if `IsTreePMF G μ` and every spanning tree
`γ ∈ G.spanningTreeSets` satisfies `expectedOverlap G μ ≤ treeLength G (edgeUsage G μ) γ`. -/
theorem isMEOOptimal_iff_forall_treeLength_ge [Finite E(G)] {μ : Set β → ℝ} :
    IsMEOOptimal G μ ↔ IsTreePMF G μ ∧
      ∀ γ ∈ G.spanningTreeSets, expectedOverlap G μ ≤ treeLength G (edgeUsage G μ) γ := by
  classical
  have hEfin : E(G).Finite := Set.toFinite E(G)
  have hΓfin := G.finite_spanningTreeSets
  refine ⟨fun hopt ↦ ?_, fun ⟨hμ, hge⟩ ↦ (isMEOOptimal_iff G μ).mpr ⟨hμ, fun ν hν ↦ ?_⟩⟩
  · obtain ⟨hμ, hmin⟩ := (isMEOOptimal_iff G μ).mp hopt
    refine ⟨hμ, fun γ₀ hγ₀ ↦ ?_⟩
    by_contra hlt; push Not at hlt
    let δ : Set β → ℝ := fun γ ↦ if γ = γ₀ then 1 else 0
    have hδ_pmf : IsTreePMF G δ := (isTreePMF_iff G δ).mpr
      ⟨fun γ _ ↦ by dsimp only [δ]; split_ifs <;> norm_num, by
        rw [finsum_mem_eq_finite_toFinset_sum _ hΓfin,
          Finset.sum_eq_single γ₀ (fun γ _ hne ↦ by simp [δ, hne])
            (fun h ↦ (h (hΓfin.mem_toFinset.mpr hγ₀)).elim)]; simp [δ]⟩
    have heu_δ : ∀ e : β, edgeUsage G δ e = edgeUsageMatrix G γ₀ e := fun e ↦ by
      rw [edgeUsage_def, finsum_mem_eq_finite_toFinset_sum _ hΓfin,
        Finset.sum_eq_single γ₀ (fun γ _ hne ↦ by simp [δ, hne])
          (fun h ↦ (h (hΓfin.mem_toFinset.mpr hγ₀)).elim)]; simp [δ]
    let D : ℝ := expectedOverlap G μ - treeLength G (edgeUsage G μ) γ₀
    have hD_pos : 0 < D := sub_pos.mpr hlt
    let S : ℝ := ∑ e ∈ hEfin.toFinset, (edgeUsage G δ e - edgeUsage G μ e) ^ 2
    have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    let t : ℝ := min 1 (D / (S + 1))
    have ht_pos : 0 < t := lt_min zero_lt_one (div_pos hD_pos (by linarith))
    have ht_bound : t * (S + 1) ≤ D := (le_div_iff₀ (by linarith)).mp (min_le_right 1 _)
    obtain ⟨hνt_pmf, heu_lin⟩ :=
      isTreePMF_and_edgeUsage_convex hμ hδ_pmf ht_pos.le (min_le_left _ _)
    let νt : Set β → ℝ := fun γ ↦ (1 - t) * μ γ + t * δ γ
    have heu_νt : ∀ e : β, edgeUsage G νt e - edgeUsage G μ e =
        t * (edgeUsage G δ e - edgeUsage G μ e) := fun e ↦ by rw [heu_lin e]; ring
    have hlin_term : (∑ᶠ e ∈ E(G), edgeUsage G νt e * edgeUsage G μ e) - expectedOverlap G μ =
        - (t * D) := by
      rw [expectedOverlap_eq_finsum_sq_edgeUsage (G := G) μ,
        finsum_mem_eq_finite_toFinset_sum _ hEfin,
        finsum_mem_eq_finite_toFinset_sum _ hEfin, ← Finset.sum_sub_distrib]
      have hcongr : ∑ e ∈ hEfin.toFinset,
          (edgeUsage G νt e * edgeUsage G μ e - edgeUsage G μ e ^ 2) =
          t * ((∑ e ∈ hEfin.toFinset, edgeUsageMatrix G γ₀ e * edgeUsage G μ e) -
            ∑ e ∈ hEfin.toFinset, edgeUsage G μ e ^ 2) := by
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        have hdiff := heu_νt e; rw [heu_δ e] at hdiff
        linear_combination edgeUsage G μ e * hdiff
      rw [hcongr, ← finsum_mem_eq_finite_toFinset_sum _ hEfin, ← treeLength_def,
        ← finsum_mem_eq_finite_toFinset_sum _ hEfin,
        ← expectedOverlap_eq_finsum_sq_edgeUsage (G := G) μ]
      dsimp only [D]; ring
    have hquad_term : ∑ e ∈ hEfin.toFinset, (edgeUsage G νt e - edgeUsage G μ e) ^ 2 =
        t ^ 2 * S := by
      dsimp only [S]; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun e _ ↦ by rw [heu_νt e]; ring
    have hdiff := expectedOverlap_sub_eq (G := G) νt μ
    rw [hquad_term, hlin_term] at hdiff
    nlinarith [hmin νt hνt_pmf]
  · obtain ⟨hν_nn, hν_sum⟩ := (isTreePMF_iff G ν).mp hν
    have hcross : expectedOverlap G μ ≤ ∑ᶠ e ∈ E(G), edgeUsage G ν e * edgeUsage G μ e := by
      rw [finsum_edgeUsage_mul_eq_finsum_treeLength (G := G) ν μ,
        finsum_mem_eq_finite_toFinset_sum _ hΓfin]
      calc expectedOverlap G μ
          = (∑ γ ∈ hΓfin.toFinset, ν γ) * expectedOverlap G μ := by
              rw [← finsum_mem_eq_finite_toFinset_sum _ hΓfin, hν_sum, one_mul]
        _ = ∑ γ ∈ hΓfin.toFinset, ν γ * expectedOverlap G μ := Finset.sum_mul ..
        _ ≤ ∑ γ ∈ hΓfin.toFinset, ν γ * treeLength G (edgeUsage G μ) γ :=
              Finset.sum_le_sum fun γ hγ ↦ mul_le_mul_of_nonneg_left
                (hge γ (hΓfin.mem_toFinset.mp hγ)) (hν_nn γ (hΓfin.mem_toFinset.mp hγ))
    have hdiff := expectedOverlap_sub_eq (G := G) ν μ
    linarith [Finset.sum_nonneg fun (e : β) (_ : e ∈ hEfin.toFinset) ↦
      sq_nonneg (edgeUsage G ν e - edgeUsage G μ e)]

/-- **Complementary slackness for `MEO`**: every spanning tree `γ` in the positive support of an
`MEO`-optimal PMF `μ` achieves minimum `η_μ`-length
`treeLength G (edgeUsage G μ) γ = expectedOverlap G μ`. -/
theorem IsMEOOptimal.treeLength_eq_of_pos [Finite E(G)] {μ : Set β → ℝ} (hμ : IsMEOOptimal G μ)
    {γ : Set β} (hγ : γ ∈ G.spanningTreeSets) (hpos : 0 < μ γ) :
    treeLength G (edgeUsage G μ) γ = expectedOverlap G μ := by
  have hΓfin := G.finite_spanningTreeSets
  obtain ⟨hpmf, hge⟩ := (isMEOOptimal_iff_forall_treeLength_ge (G := G)).mp hμ
  obtain ⟨hμ_nn, hμ_sum⟩ := (isTreePMF_iff G μ).mp hpmf
  have hsum_zero : ∑ γ' ∈ hΓfin.toFinset,
      μ γ' * (treeLength G (edgeUsage G μ) γ' - expectedOverlap G μ) = 0 := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← finsum_mem_eq_finite_toFinset_sum _ hΓfin,
      ← expectedOverlap_eq_finsum_mul_treeLength (G := G) μ, ← Finset.sum_mul,
      ← finsum_mem_eq_finite_toFinset_sum _ hΓfin, hμ_sum, one_mul, sub_self]
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun γ' hγ' ↦
    mul_nonneg (hμ_nn γ' (hΓfin.mem_toFinset.mp hγ'))
      (sub_nonneg.mpr (hge γ' (hΓfin.mem_toFinset.mp hγ')))).mp hsum_zero γ
    (hΓfin.mem_toFinset.mpr hγ)
  exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hpos.ne')

/-- The family `Γ_G^f` of `MEO`-fair spanning trees `{γ ∈ Γ | ∃ μ, IsMEOOptimal G μ ∧ 0 < μ(γ)}`. -/
def meoFairTrees (G : Graph α β) : Set (Set β) :=
  {γ ∈ G.spanningTreeSets | ∃ μ, IsMEOOptimal G μ ∧ 0 < μ γ}

/-- Definitional expansion of `meoFairTrees`. -/
theorem meoFairTrees_def (G : Graph α β) :
    meoFairTrees G = {γ ∈ G.spanningTreeSets | ∃ μ, IsMEOOptimal G μ ∧ 0 < μ γ} := by rfl

@[simp, grind =] theorem mem_meoFairTrees_iff (G : Graph α β) (γ : Set β) :
    γ ∈ meoFairTrees G ↔ γ ∈ G.spanningTreeSets ∧ ∃ μ, IsMEOOptimal G μ ∧ 0 < μ γ := by rfl

/-- Every `MEO`-fair tree is a spanning tree of `G`. -/
theorem meoFairTrees_subset_spanningTreeSets (G : Graph α β) :
    meoFairTrees G ⊆ G.spanningTreeSets := fun _ h ↦ h.1

/-- On any finite-edge connected multigraph, the set of `MEO`-fair trees `meoFairTrees G` is
nonempty. -/
theorem meoFairTrees_nonempty [Finite E(G)] (hG : G.Connected) : (meoFairTrees G).Nonempty := by
  have hΓfin := G.finite_spanningTreeSets
  obtain ⟨μ, hμ⟩ := exists_isMEOOptimal hG
  obtain ⟨hμ_nn, hμ_sum⟩ := (isTreePMF_iff G μ).mp ((isMEOOptimal_iff G μ).mp hμ).1
  by_contra hempty
  have h0 : ∑ᶠ γ ∈ G.spanningTreeSets, μ γ = 0 := by
    rw [finsum_mem_eq_finite_toFinset_sum _ hΓfin]
    refine Finset.sum_eq_zero fun γ hγ ↦ ?_
    have hγG := hΓfin.mem_toFinset.mp hγ
    exact le_antisymm (not_lt.mp fun hpos ↦ hempty ⟨γ, hγG, μ, hμ, hpos⟩) (hμ_nn γ hγG)
  exact zero_ne_one (h0 ▸ hμ_sum)

private lemma expectedOverlap_sub_const_sq_of_isTreePMF [Finite V(G)] [Finite E(G)]
    {μ : Set β → ℝ} (hμ : IsTreePMF G μ) (hE : E(G).Nonempty) :
    expectedOverlap G μ =
      (E(G).ncard : ℝ) * ((oneDensity G)⁻¹) ^ 2 +
        ∑ e ∈ (Set.toFinite E(G)).toFinset, (edgeUsage G μ e - (oneDensity G)⁻¹) ^ 2 := by
  have hEfin : E(G).Finite := Set.toFinite E(G)
  have hEpos : (0 : ℝ) < (E(G).ncard : ℝ) := Nat.cast_pos.mpr ((Set.ncard_pos hEfin).mpr hE)
  set c : ℝ := (oneDensity G)⁻¹
  have hc_mul : (E(G).ncard : ℝ) * c = (V(G).ncard : ℝ) - 1 := by
    dsimp only [c]; rw [oneDensity_def, inv_div, mul_div_cancel₀ _ hEpos.ne']
  have hsum_eu : ∑ e ∈ hEfin.toFinset, edgeUsage G μ e = (E(G).ncard : ℝ) * c := by
    rw [← finsum_mem_eq_finite_toFinset_sum _ hEfin, sum_edgeUsage_eq_ncard_sub_one hμ, hc_mul]
  have hexp : ∑ e ∈ hEfin.toFinset, (edgeUsage G μ e - c) ^ 2 =
      (∑ e ∈ hEfin.toFinset, edgeUsage G μ e ^ 2) -
        2 * c * (∑ e ∈ hEfin.toFinset, edgeUsage G μ e) + (E(G).ncard : ℝ) * c ^ 2 := by
    have h1 : ∀ e ∈ hEfin.toFinset, (edgeUsage G μ e - c) ^ 2 =
        edgeUsage G μ e ^ 2 - 2 * c * edgeUsage G μ e + c ^ 2 := fun _ _ ↦ by ring
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, nsmul_eq_mul, ← Set.ncard_eq_toFinset_card E(G) hEfin]
  rw [hsum_eu] at hexp
  rw [expectedOverlap_eq_finsum_sq_edgeUsage (G := G) μ, finsum_mem_eq_finite_toFinset_sum _ hEfin]
  linear_combination -hexp

/-- On a finite connected loopless homogeneous multigraph `G`, a function `μ` is `MEO`-optimal if
and only if `IsTreePMF G μ` and `edgeUsage G μ e = (oneDensity G)⁻¹` for every `e ∈ E(G)`. -/
theorem isMEOOptimal_iff_of_isHomogeneous [Finite V(G)] [Finite E(G)] [G.Loopless]
    (hG : G.Connected) (hhom : IsHomogeneous G) {μ : Set β → ℝ} :
    IsMEOOptimal G μ ↔ IsTreePMF G μ ∧ ∀ e ∈ E(G), edgeUsage G μ e = (oneDensity G)⁻¹ := by
  have hEfin : E(G).Finite := Set.toFinite E(G)
  obtain ⟨hβ, μ₀, hμ₀, heq₀⟩ := (isBetaHomogeneous_iff G (uniformEdgePMF G)).mp
    ((isHomogeneous_iff G).mp hhom)
  have hE : E(G).Nonempty := hβ.edgeSet_nonempty
  have hVG_pos : (0 : ℝ) < (V(G).ncard : ℝ) - 1 := hβ.ncard_vertexSet_sub_one_pos hG
  have hc_eq : ((V(G).ncard : ℝ) - 1) * (E(G).ncard : ℝ)⁻¹ = (oneDensity G)⁻¹ := by
    rw [oneDensity_def, inv_div, div_eq_mul_inv]
  have hμ₀_eu : ∀ e ∈ E(G), edgeUsage G μ₀ e = (oneDensity G)⁻¹ := fun e he ↦ by
    have h := (div_eq_iff hVG_pos.ne').mp (heq₀ e he)
    rwa [uniformEdgePMF_apply, mul_comm, hc_eq] at h
  have hμ₀_val : expectedOverlap G μ₀ = (E(G).ncard : ℝ) * ((oneDensity G)⁻¹) ^ 2 := by
    rw [expectedOverlap_sub_const_sq_of_isTreePMF hμ₀ hE,
      Finset.sum_eq_zero fun e he ↦ by rw [hμ₀_eu e (hEfin.mem_toFinset.mp he), sub_self, sq]; ring,
      add_zero]
  refine ⟨fun hopt ↦ ?_, fun ⟨hμ, heu⟩ ↦ (isMEOOptimal_iff G μ).mpr ⟨hμ, fun ν hν ↦ ?_⟩⟩
  · obtain ⟨hμ, hmin⟩ := (isMEOOptimal_iff G μ).mp hopt
    refine ⟨hμ, fun e he ↦ ?_⟩
    have hle := hmin μ₀ hμ₀
    rw [expectedOverlap_sub_const_sq_of_isTreePMF hμ hE, hμ₀_val] at hle
    have h0 : ∑ f ∈ hEfin.toFinset, (edgeUsage G μ f - (oneDensity G)⁻¹) ^ 2 = 0 :=
      le_antisymm (by linarith) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg
      fun _ _ ↦ sq_nonneg _).mp h0 e (hEfin.mem_toFinset.mpr he)))
  · rw [expectedOverlap_sub_const_sq_of_isTreePMF hμ hE,
      Finset.sum_eq_zero fun e he ↦ by rw [heu e (hEfin.mem_toFinset.mp he), sub_self, sq]; ring,
      add_zero, expectedOverlap_sub_const_sq_of_isTreePMF hν hE]
    linarith [Finset.sum_nonneg fun (e : β) (_ : e ∈ hEfin.toFinset) ↦
      sq_nonneg (edgeUsage G ν e - (oneDensity G)⁻¹)]

/-- On a finite connected loopless homogeneous multigraph `G`, every `MEO`-optimal PMF `μ` has
constant marginal edge usage `(oneDensity G)⁻¹` on `E(G)` and expected overlap
`|E(G)| * (oneDensity G)⁻¹ ^ 2`. -/
theorem IsHomogeneous.edgeUsage_eq_inv_oneDensity_of_isMEOOptimal [Finite V(G)] [Finite E(G)]
    [G.Loopless] (hG : G.Connected) (hhom : IsHomogeneous G) {μ : Set β → ℝ}
    (hμ : IsMEOOptimal G μ) :
    (∀ e ∈ E(G), edgeUsage G μ e = (oneDensity G)⁻¹) ∧
      expectedOverlap G μ = (E(G).ncard : ℝ) * ((oneDensity G)⁻¹) ^ 2 := by
  obtain ⟨_, heu⟩ := (isMEOOptimal_iff_of_isHomogeneous hG hhom).mp hμ
  have hEfin : E(G).Finite := Set.toFinite E(G)
  refine ⟨heu, ?_⟩
  rw [expectedOverlap_eq_finsum_sq_edgeUsage (G := G) μ, finsum_mem_eq_finite_toFinset_sum _ hEfin,
    Finset.sum_congr rfl fun e he ↦ by rw [heu e (hEfin.mem_toFinset.mp he)],
    Finset.sum_const, nsmul_eq_mul, ← Set.ncard_eq_toFinset_card E(G) hEfin]

/-- **Consistency of `MEO`-fair trees and `β`-fair trees on homogeneous multigraphs**: when `G` is
homogeneous, `meoFairTrees G = fairTrees G (uniformEdgePMF G)`. -/
theorem meoFairTrees_eq_fairTrees_of_isHomogeneous [Finite V(G)] [Finite E(G)] [G.Loopless]
    (hG : G.Connected) (hhom : IsHomogeneous G) :
    meoFairTrees G = fairTrees G (uniformEdgePMF G) := by
  have hΓfin := G.finite_spanningTreeSets
  have hc_eq : ((V(G).ncard : ℝ) - 1) * (E(G).ncard : ℝ)⁻¹ = (oneDensity G)⁻¹ := by
    rw [oneDensity_def, inv_div, div_eq_mul_inv]
  ext γ; rw [mem_meoFairTrees_iff, mem_fairTrees_iff]
  refine ⟨fun ⟨hγ, μ, hμ, hpos⟩ ↦ ⟨hγ, μ, ?_, hpos⟩, fun ⟨hγ, u, hu, hpos⟩ ↦ ⟨hγ, ?_⟩⟩
  · obtain ⟨hpmf, heu⟩ := (isMEOOptimal_iff_of_isHomogeneous hG hhom).mp hμ
    obtain ⟨hnn, hsum⟩ := (isTreePMF_iff G μ).mp hpmf
    refine (mem_usageCone_iff G (uniformEdgePMF G) μ).mpr ⟨hnn, fun e he ↦ ?_⟩
    rw [heu e he, hsum, mul_one, uniformEdgePMF_apply, hc_eq]
  · obtain ⟨hu_nn, hu_eu⟩ := (mem_usageCone_iff G (uniformEdgePMF G) u).mp hu
    set S : ℝ := ∑ᶠ γ' ∈ G.spanningTreeSets, u γ'
    have hS_pos : 0 < S := by
      dsimp only [S]; rw [finsum_mem_eq_finite_toFinset_sum _ hΓfin]
      exact lt_of_lt_of_le hpos (Finset.single_le_sum
        (fun γ' hγ' ↦ hu_nn γ' (hΓfin.mem_toFinset.mp hγ')) (hΓfin.mem_toFinset.mpr hγ))
    let μ : Set β → ℝ := S⁻¹ • u
    have hμ_pmf : IsTreePMF G μ := (isTreePMF_iff G μ).mpr
      ⟨fun γ' hγ' ↦ mul_nonneg (inv_nonneg.mpr hS_pos.le) (hu_nn γ' hγ'), by
        dsimp only [μ]; rw [finsum_mem_eq_finite_toFinset_sum _ hΓfin]
        simp_rw [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum,
          ← finsum_mem_eq_finite_toFinset_sum _ hΓfin]
        exact inv_mul_cancel₀ hS_pos.ne'⟩
    have hμ_opt : IsMEOOptimal G μ := (isMEOOptimal_iff_of_isHomogeneous hG hhom).mpr
      ⟨hμ_pmf, fun e he ↦ by
        have heu_smul : edgeUsage G μ e = S⁻¹ * edgeUsage G u e := by
          dsimp only [μ]
          rw [edgeUsage_def, edgeUsage_def, finsum_mem_eq_finite_toFinset_sum _ hΓfin,
            finsum_mem_eq_finite_toFinset_sum _ hΓfin, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by simp [Pi.smul_apply, smul_eq_mul]; ring
        rw [heu_smul, hu_eu e he, uniformEdgePMF_apply,
          show S⁻¹ * (((V(G).ncard : ℝ) - 1) * S * (E(G).ncard : ℝ)⁻¹) =
            (S⁻¹ * S) * (((V(G).ncard : ℝ) - 1) * (E(G).ncard : ℝ)⁻¹) by ring,
          inv_mul_cancel₀ hS_pos.ne', one_mul, hc_eq]⟩
    exact ⟨μ, hμ_opt, mul_pos (inv_pos.mpr hS_pos) hpos⟩

end MEO

end Papers.arxiv_2404_06363

end
