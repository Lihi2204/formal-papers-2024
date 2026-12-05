module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeev Nutov, "Improved approximation ratio
   for covering pliable set families", arXiv:2404.00683, https://arxiv.org/abs/2404.00683.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Semiring
public import Papers.arxiv_2404_00683.CoreDegreeBound
public import Papers.arxiv_2404_00683.PrimalDual

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Applications (Table 1) and Non-Degenerate Joint Witnesses

This module formalizes the two self-contained applications from Table 1 (`main.tex:173-202,
254-271`) of Zeev Nutov, *"Improved approximation ratio for covering pliable set families"*
(`arXiv:2404.00683`):

1. **Near Min-Cuts Cover**: weighted and unweighted near min-cut families are symmetric and
   $\gamma$-pliable, yielding a `10`-approximation via Theorem `t:main`.
2. **Capacitated $k$-Edge Connected Spanning Subgraph (`Cap-k-ECSS`)**: iterating the
   `10`-approximation for Near Min-Cuts Cover over `⌈k / u_min⌉` rounds yields a
   `10 * ⌈k / u_min⌉`-approximation, and Near Min-Cuts Cover embeds as a special case.

The module also provides explicit non-degenerate joint non-vacuity witnesses on finite graphs
and trees inhabiting the hypotheses of the main theorems (`wgmv_approx_ratio_ten`,
`nearMinCutsCover_ten_approx`, `capKECSS_approx`, `sum_cutDeg_cores_le`,
`sum_cutDeg_cores_le_of_isSymmetric`, `HollowChain.main_structure`, and
`tree_card_edgeFinset_le_of_two_children_root`).

## Main definitions

* `Papers.arxiv_2404_00683.weightedCutDeg`: total capacity $u(\delta_J(S))$ of edges in `J`
  crossing `S`.
* `Papers.arxiv_2404_00683.weightedNearMinCutsFamily`,
  `Papers.arxiv_2404_00683.nearMinCutsFamily`: the family
  $\{\emptyset \neq S \subsetneq V : u(\delta_{E_0}(S)) < k\}$ and its unweighted specialization.
* `Papers.arxiv_2404_00683.IsCapKECSS`, `Papers.arxiv_2404_00683.capKECSSCover`:
  feasibility and iterated primal-dual cover for `Cap-k-ECSS`.

## Main results

* `Papers.arxiv_2404_00683.isSymmetric_weightedNearMinCutsFamily`,
  `Papers.arxiv_2404_00683.isGammaPliable_weightedNearMinCutsFamily`:
  symmetry and $\gamma$-pliability of weighted near min-cut families.
* `Papers.arxiv_2404_00683.nearMinCutsCover_ten_approx`:
  `10`-approximation for Near Min-Cuts Cover (Table 1).
* `Papers.arxiv_2404_00683.capKECSS_approx`:
  `10 * ⌈k / u_min⌉`-approximation for `Cap-k-ECSS` (Table 1).
* `Papers.arxiv_2404_00683.nearMinCutsCover_as_capKECSS`:
  reduction embedding Near Min-Cuts Cover into `Cap-k-ECSS` (`main.tex:199-200`).
-/

public section

namespace Papers.arxiv_2404_00683

open Finset

/-! ### Weighted Cut Function: Symmetry, Submodularity, and Posimodularity -/

section WeightedCut

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- Total capacity $u(\delta_J(S)) = \sum_{e \in \delta_J(S)} u_e$ of edges in `J` crossing `S`. -/
def weightedCutDeg (ends : E → Sym2 V) (u : E → ℝ) (J : Finset E) (S : Finset V) : ℝ :=
  ∑ e ∈ cutEdges ends J S, u e

theorem weightedCutDeg_empty_right (ends : E → Sym2 V) (u : E → ℝ) (J : Finset E) :
    weightedCutDeg ends u J ∅ = 0 := by
  simp [weightedCutDeg]

theorem weightedCutDeg_empty_left (ends : E → Sym2 V) (u : E → ℝ) (S : Finset V) :
    weightedCutDeg ends u ∅ S = 0 := by
  simp [weightedCutDeg]

theorem weightedCutDeg_univ_right (ends : E → Sym2 V) (u : E → ℝ) (J : Finset E) :
    weightedCutDeg ends u J Finset.univ = 0 := by
  simp [weightedCutDeg]

theorem weightedCutDeg_nonneg {ends : E → Sym2 V} {u : E → ℝ} (hu : ∀ e, 0 ≤ u e)
    (J : Finset E) (S : Finset V) :
    0 ≤ weightedCutDeg ends u J S :=
  Finset.sum_nonneg fun e _ ↦ hu e

theorem weightedCutDeg_mono {ends : E → Sym2 V} {u : E → ℝ} (hu : ∀ e, 0 ≤ u e)
    {J₁ J₂ : Finset E} (hsub : J₁ ⊆ J₂) (S : Finset V) :
    weightedCutDeg ends u J₁ S ≤ weightedCutDeg ends u J₂ S :=
  Finset.sum_le_sum_of_subset_of_nonneg
    (fun _ he ↦ mem_cutEdges.mpr ⟨hsub (mem_cutEdges.mp he).1, (mem_cutEdges.mp he).2⟩)
    fun e _ _ ↦ hu e

theorem weightedCutDeg_union_of_disjoint (ends : E → Sym2 V) (u : E → ℝ)
    {J₁ J₂ : Finset E} (hdisj : Disjoint J₁ J₂) (S : Finset V) :
    weightedCutDeg ends u (J₁ ∪ J₂) S =
      weightedCutDeg ends u J₁ S + weightedCutDeg ends u J₂ S := by
  unfold weightedCutDeg
  have heq : cutEdges ends (J₁ ∪ J₂) S = cutEdges ends J₁ S ∪ cutEdges ends J₂ S := by
    ext e
    simp only [mem_cutEdges, mem_union]
    tauto
  have hdisj' : Disjoint (cutEdges ends J₁ S) (cutEdges ends J₂ S) := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    exact Finset.disjoint_left.mp hdisj (mem_cutEdges.mp h1).1 (mem_cutEdges.mp h2).1
  rw [heq, Finset.sum_union hdisj']

theorem weightedCutDeg_ones (ends : E → Sym2 V) (J : Finset E) (S : Finset V) :
    weightedCutDeg ends (fun _ ↦ (1 : ℝ)) J S = (cutDeg ends J S : ℝ) := by
  simp [weightedCutDeg, cutDeg_eq_card]

theorem weightedCutDeg_compl (ends : E → Sym2 V) (u : E → ℝ) (J : Finset E) (S : Finset V) :
    weightedCutDeg ends u J Sᶜ = weightedCutDeg ends u J S := by
  simp [weightedCutDeg]

/-- Rewrite `weightedCutDeg` as an indicator sum over `J`. -/
private theorem weightedCutDeg_eq_sum_ite (ends : E → Sym2 V) (u : E → ℝ)
    (J : Finset E) (S : Finset V) :
    weightedCutDeg ends u J S =
      ∑ e ∈ J, if e ∈ Cslib.Multigraph.edgeCut ends S then u e else 0 := by
  unfold weightedCutDeg
  rw [← Finset.sum_filter]
  congr 1
  ext e
  simp [mem_cutEdges, mem_filter]

/-- Single-edge submodularity of the cut indicator. -/
private theorem single_edge_submodular (ends : E → Sym2 V) (e : E) (A B : Finset V) :
    (if e ∈ Cslib.Multigraph.edgeCut ends (A ∩ B) then (1 : ℝ) else 0) +
      (if e ∈ Cslib.Multigraph.edgeCut ends (A ∪ B) then (1 : ℝ) else 0) ≤
    (if e ∈ Cslib.Multigraph.edgeCut ends A then (1 : ℝ) else 0) +
      (if e ∈ Cslib.Multigraph.edgeCut ends B then (1 : ℝ) else 0) := by
  obtain ⟨x, y, hxy⟩ : ∃ x y, ends e = s(x, y) := by
    obtain ⟨x, y⟩ := ends e
    exact ⟨x, y, rfl⟩
  simp only [mem_edgeCut_of_ends_eq hxy, mem_inter, mem_union]
  by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B <;>
    by_cases hyA : y ∈ A <;> by_cases hyB : y ∈ B <;>
    simp [hxA, hxB, hyA, hyB]

/-- Single-edge posimodularity of the cut indicator. -/
private theorem single_edge_posimodular (ends : E → Sym2 V) (e : E) (A B : Finset V) :
    (if e ∈ Cslib.Multigraph.edgeCut ends (A \ B) then (1 : ℝ) else 0) +
      (if e ∈ Cslib.Multigraph.edgeCut ends (B \ A) then (1 : ℝ) else 0) ≤
    (if e ∈ Cslib.Multigraph.edgeCut ends A then (1 : ℝ) else 0) +
      (if e ∈ Cslib.Multigraph.edgeCut ends B then (1 : ℝ) else 0) := by
  obtain ⟨x, y, hxy⟩ : ∃ x y, ends e = s(x, y) := by
    obtain ⟨x, y⟩ := ends e
    exact ⟨x, y, rfl⟩
  simp only [mem_edgeCut_of_ends_eq hxy, mem_sdiff]
  by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B <;>
    by_cases hyA : y ∈ A <;> by_cases hyB : y ∈ B <;>
    simp [hxA, hxB, hyA, hyB]

/-- Weighted cut function is submodular for nonnegative capacities. -/
theorem weightedCutDeg_submodular {ends : E → Sym2 V} {u : E → ℝ} (hu : ∀ e, 0 ≤ u e)
    (J : Finset E) (A B : Finset V) :
    weightedCutDeg ends u J (A ∩ B) + weightedCutDeg ends u J (A ∪ B) ≤
      weightedCutDeg ends u J A + weightedCutDeg ends u J B := by
  simp only [weightedCutDeg_eq_sum_ite, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun e _ ↦ ?_
  have h1 := mul_le_mul_of_nonneg_left (single_edge_submodular ends e A B) (hu e)
  have hrw : ∀ P : Prop, [Decidable P] →
      (if P then u e else 0) = u e * (if P then (1 : ℝ) else 0) := by
    intro P _
    split_ifs <;> ring
  simpa only [hrw, ← mul_add] using h1

/-- Weighted cut function is posimodular for nonnegative capacities. -/
theorem weightedCutDeg_posimodular {ends : E → Sym2 V} {u : E → ℝ} (hu : ∀ e, 0 ≤ u e)
    (J : Finset E) (A B : Finset V) :
    weightedCutDeg ends u J (A \ B) + weightedCutDeg ends u J (B \ A) ≤
      weightedCutDeg ends u J A + weightedCutDeg ends u J B := by
  simp only [weightedCutDeg_eq_sum_ite, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun e _ ↦ ?_
  have h1 := mul_le_mul_of_nonneg_left (single_edge_posimodular ends e A B) (hu e)
  have hrw : ∀ P : Prop, [Decidable P] →
      (if P then u e else 0) = u e * (if P then (1 : ℝ) else 0) := by
    intro P _
    split_ifs <;> ring
  simpa only [hrw, ← mul_add] using h1

end WeightedCut

/-! ### Near Min-Cuts Cover (Table 1, Row 1) -/

section NearMinCuts

variable {V E₀ : Type*} [Fintype V] [DecidableEq V] [Fintype E₀] [DecidableEq E₀]

/-- Weighted near min-cuts family
$\{\emptyset \neq S \subsetneq V : u(\delta_{E_0}(S)) < k\}$. -/
noncomputable def weightedNearMinCutsFamily (ends₀ : E₀ → Sym2 V) (u : E₀ → ℝ) (k : ℝ) :
    Finset (Finset V) :=
  @Finset.filter (Finset V)
    (fun S ↦ S.Nonempty ∧ S ≠ Finset.univ ∧ weightedCutDeg ends₀ u Finset.univ S < k)
    (Classical.decPred _) Finset.univ

/-- Unweighted near min-cuts family (`main.tex:178`):
$\{\emptyset \neq S \subsetneq V : d_{E_0}(S) < k\}$. -/
def nearMinCutsFamily (ends₀ : E₀ → Sym2 V) (k : ℕ) : Finset (Finset V) :=
  Finset.univ.filter fun S ↦ S.Nonempty ∧ S ≠ Finset.univ ∧ cutDeg ends₀ Finset.univ S < k

theorem mem_weightedNearMinCutsFamily {ends₀ : E₀ → Sym2 V} {u : E₀ → ℝ} {k : ℝ} {S : Finset V} :
    S ∈ weightedNearMinCutsFamily ends₀ u k ↔
      S.Nonempty ∧ S ≠ Finset.univ ∧ weightedCutDeg ends₀ u Finset.univ S < k := by
  classical
  simp [weightedNearMinCutsFamily]

theorem mem_nearMinCutsFamily {ends₀ : E₀ → Sym2 V} {k : ℕ} {S : Finset V} :
    S ∈ nearMinCutsFamily ends₀ k ↔
      S.Nonempty ∧ S ≠ Finset.univ ∧ cutDeg ends₀ Finset.univ S < k := by
  simp [nearMinCutsFamily]

theorem nearMinCutsFamily_eq_weighted (ends₀ : E₀ → Sym2 V) (k : ℕ) :
    nearMinCutsFamily ends₀ k = weightedNearMinCutsFamily ends₀ (fun _ ↦ (1 : ℝ)) (k : ℝ) := by
  ext S
  rw [mem_nearMinCutsFamily, mem_weightedNearMinCutsFamily, weightedCutDeg_ones, Nat.cast_lt]

/-- Weighted near min-cut families are symmetric (`A ∈ F → Aᶜ ∈ F`). -/
theorem isSymmetric_weightedNearMinCutsFamily (ends₀ : E₀ → Sym2 V) (u : E₀ → ℝ) (k : ℝ) :
    IsSymmetric (weightedNearMinCutsFamily ends₀ u k) := by
  rw [isSymmetric_iff]
  intro S hS
  rw [mem_weightedNearMinCutsFamily] at hS ⊢
  refine ⟨?_, ?_, ?_⟩
  · rw [nonempty_iff_ne_empty]
    intro hc
    have hSu : S = Finset.univ := by
      have := congrArg (·ᶜ) hc
      simpa using this
    exact hS.2.1 hSu
  · intro hc
    have hSe : S = ∅ := by
      have := congrArg (·ᶜ) hc
      simpa using this
    exact hS.1.ne_empty hSe
  · rw [weightedCutDeg_compl]
    exact hS.2.2

/-- Unweighted near min-cut families are symmetric. -/
theorem isSymmetric_nearMinCutsFamily (ends₀ : E₀ → Sym2 V) (k : ℕ) :
    IsSymmetric (nearMinCutsFamily ends₀ k) := by
  rw [nearMinCutsFamily_eq_weighted]
  exact isSymmetric_weightedNearMinCutsFamily ends₀ _ _

/-- Weighted near min-cut families are pliable (`main.tex:183`). -/
theorem isPliable_weightedNearMinCutsFamily {ends₀ : E₀ → Sym2 V} {u : E₀ → ℝ}
    (hu : ∀ e, 0 ≤ u e) (k : ℝ) :
    IsPliable (weightedNearMinCutsFamily ends₀ u k) := by
  rw [isPliable_iff]
  intro A hA B hB
  have hsym := isSymmetric_weightedNearMinCutsFamily ends₀ u k
  by_cases hAB : A ⊆ B
  · left
    exact ⟨by rwa [Finset.inter_eq_left.mpr hAB], by rwa [Finset.union_eq_right.mpr hAB]⟩
  by_cases hBA : B ⊆ A
  · left
    exact ⟨by rwa [Finset.inter_eq_right.mpr hBA], by rwa [Finset.union_eq_left.mpr hBA]⟩
  by_cases hdisj : Disjoint A B
  · right; right; right; right; right
    exact ⟨by rwa [Finset.sdiff_eq_self_of_disjoint hdisj],
      by rwa [Finset.sdiff_eq_self_of_disjoint hdisj.symm]⟩
  by_cases huniv : A ∪ B = Finset.univ
  · right; right; right; right; right
    have hs1 : A \ B = Bᶜ := by
      ext x
      simp only [mem_sdiff, mem_compl]
      constructor
      · exact fun h ↦ h.2
      · intro hxB
        have : x ∈ A ∪ B := huniv ▸ mem_univ x
        exact ⟨(mem_union.mp this).resolve_right hxB, hxB⟩
    have hs2 : B \ A = Aᶜ := by
      ext x
      simp only [mem_sdiff, mem_compl]
      constructor
      · exact fun h ↦ h.2
      · intro hxA
        have : x ∈ A ∪ B := huniv ▸ mem_univ x
        exact ⟨(mem_union.mp this).resolve_left hxA, hxA⟩
    rw [hs1, hs2]
    exact ⟨hsym.compl_mem hB, hsym.compl_mem hA⟩
  -- Remaining case: `A` and `B` cross, so all four sets are proper nonempty subsets of `V`.
  have hA' := mem_weightedNearMinCutsFamily.mp hA
  have hB' := mem_weightedNearMinCutsFamily.mp hB
  have hAB_ne : (A ∩ B).Nonempty := Finset.not_disjoint_iff_nonempty_inter.mp hdisj
  have hAB_nu : A ∩ B ≠ Finset.univ := fun h ↦ hA'.2.1 (eq_univ_iff_forall.mpr fun x ↦
    (mem_inter.mp (h ▸ mem_univ x)).1)
  have hAuB_ne : (A ∪ B).Nonempty := hA'.1.mono subset_union_left
  have hAsB_ne : (A \ B).Nonempty := by
    rw [Finset.sdiff_nonempty]
    exact hAB
  have hAsB_nu : A \ B ≠ Finset.univ := fun h ↦ hA'.2.1 (eq_univ_iff_forall.mpr fun x ↦
    (mem_sdiff.mp (h ▸ mem_univ x)).1)
  have hBsA_ne : (B \ A).Nonempty := by
    rw [Finset.sdiff_nonempty]
    exact hBA
  have hBsA_nu : B \ A ≠ Finset.univ := fun h ↦ hB'.2.1 (eq_univ_iff_forall.mpr fun x ↦
    (mem_sdiff.mp (h ▸ mem_univ x)).1)
  have hsub := weightedCutDeg_submodular (ends := ends₀) hu Finset.univ A B
  have hpos := weightedCutDeg_posimodular (ends := ends₀) hu Finset.univ A B
  have hor1 : A ∩ B ∈ weightedNearMinCutsFamily ends₀ u k ∨
      A ∪ B ∈ weightedNearMinCutsFamily ends₀ u k := by
    by_cases h1 : weightedCutDeg ends₀ u Finset.univ (A ∩ B) < k
    · exact Or.inl (mem_weightedNearMinCutsFamily.mpr ⟨hAB_ne, hAB_nu, h1⟩)
    · exact Or.inr (mem_weightedNearMinCutsFamily.mpr
        ⟨hAuB_ne, huniv, by linarith [hA'.2.2, hB'.2.2]⟩)
  have hor2 : A \ B ∈ weightedNearMinCutsFamily ends₀ u k ∨
      B \ A ∈ weightedNearMinCutsFamily ends₀ u k := by
    by_cases h2 : weightedCutDeg ends₀ u Finset.univ (A \ B) < k
    · exact Or.inl (mem_weightedNearMinCutsFamily.mpr ⟨hAsB_ne, hAsB_nu, h2⟩)
    · exact Or.inr (mem_weightedNearMinCutsFamily.mpr
        ⟨hBsA_ne, hBsA_nu, by linarith [hA'.2.2, hB'.2.2]⟩)
  rcases hor1 with h1 | h1 <;> rcases hor2 with h2 | h2
  · exact Or.inr (Or.inl ⟨h1, h2⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h1, h2⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2⟩))))

/-- Weighted near min-cut families satisfy Property $(\gamma)$ (`main.tex:183-184`). -/
theorem hasPropertyGamma_weightedNearMinCutsFamily {E : Type*} [Fintype E] [DecidableEq E]
    {ends₀ : E₀ → Sym2 V} {u : E₀ → ℝ} (hu : ∀ e, 0 ≤ u e) (k : ℝ) (ends : E → Sym2 V) :
    HasPropertyGamma ends (weightedNearMinCutsFamily ends₀ u k) := by
  rw [hasPropertyGamma_iff]
  intro I S₁ hS₁ S₂ hS₂ hS₁₂ C hC hCS₁ hCS₂
  by_cases hT : (S₂ \ (S₁ ∪ C)).Nonempty
  · right
    have hS₁_res := mem_residualFamily.mp hS₁
    have hS₂_res := mem_residualFamily.mp hS₂
    have hC_res := mem_residualFamily.mp (cores_subset _ hC)
    have hS₁F := mem_weightedNearMinCutsFamily.mp hS₁_res.1
    have hS₂F := mem_weightedNearMinCutsFamily.mp hS₂_res.1
    have hCF := mem_weightedNearMinCutsFamily.mp hC_res.1
    rw [Finset.crosses_iff] at hCS₁ hCS₂
    -- Step 1: `C ∩ S₁ ∉ F^I`, hence `k ≤ w(C ∩ S₁)`.
    have hCS₁_ssub : C ∩ S₁ ⊂ C := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨inter_subset_left, fun h ↦ ?_⟩
      obtain ⟨v, hv⟩ := hCS₁.2.1
      rw [mem_sdiff] at hv
      have : v ∈ C ∩ S₁ := h.symm ▸ hv.1
      exact hv.2 (mem_inter.mp this).2
    have hCS₁_not : C ∩ S₁ ∉ residualFamily ends (weightedNearMinCutsFamily ends₀ u k) I :=
      fun hmem ↦ hCS₁_ssub.ne ((mem_cores.mp hC).2 (C ∩ S₁) hmem hCS₁_ssub.subset)
    have hCS₁_nu : C ∩ S₁ ≠ Finset.univ := fun h ↦ hCF.2.1 (eq_univ_iff_forall.mpr fun x ↦
      (mem_inter.mp (h ▸ mem_univ x)).1)
    have hCS₁_uncov : cutDeg ends I (C ∩ S₁) = 0 :=
      cutDeg_inter_eq_zero hC_res.2 hS₁_res.2
    have hw_inter : k ≤ weightedCutDeg ends₀ u Finset.univ (C ∩ S₁) := by
      by_contra hlt
      push Not at hlt
      exact hCS₁_not (mem_residualFamily.mpr
        ⟨mem_weightedNearMinCutsFamily.mpr ⟨hCS₁.1, hCS₁_nu, hlt⟩, hCS₁_uncov⟩)
    -- Step 2: By submodularity, `w(C ∪ S₁) < k`.
    have hw_union : weightedCutDeg ends₀ u Finset.univ (C ∪ S₁) < k := by
      have hsub := weightedCutDeg_submodular (ends := ends₀) hu Finset.univ C S₁
      linarith [hCF.2.2, hS₁F.2.2]
    -- Step 3: `C \ S₂ ∉ F^I`, hence `k ≤ w(C \ S₂)`.
    have hCS₂_ssub : C \ S₂ ⊂ C := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨sdiff_subset, fun h ↦ ?_⟩
      obtain ⟨v, hv⟩ := hCS₂.1
      rw [mem_inter] at hv
      have : v ∈ C \ S₂ := h.symm ▸ hv.1
      exact (mem_sdiff.mp this).2 hv.2
    have hCS₂_not : C \ S₂ ∉ residualFamily ends (weightedNearMinCutsFamily ends₀ u k) I :=
      fun hmem ↦ hCS₂_ssub.ne ((mem_cores.mp hC).2 (C \ S₂) hmem hCS₂_ssub.subset)
    have hCS₂_nu : C \ S₂ ≠ Finset.univ := fun h ↦ hCF.2.1 (eq_univ_iff_forall.mpr fun x ↦
      (mem_sdiff.mp (h ▸ mem_univ x)).1)
    have hCS₂_uncov : cutDeg ends I (C \ S₂) = 0 :=
      cutDeg_sdiff_eq_zero hC_res.2 hS₂_res.2
    have hw_sdiff : k ≤ weightedCutDeg ends₀ u Finset.univ (C \ S₂) := by
      by_contra hlt
      push Not at hlt
      exact hCS₂_not (mem_residualFamily.mpr
        ⟨mem_weightedNearMinCutsFamily.mpr ⟨hCS₂.2.1, hCS₂_nu, hlt⟩, hCS₂_uncov⟩)
    -- Step 4: `(C ∪ S₁) \ S₂ = C \ S₂`, so posimodularity yields `w(S₂ \ (S₁ ∪ C)) < k`.
    have hsdiff_eq : (C ∪ S₁) \ S₂ = C \ S₂ := by
      ext x
      simp only [mem_sdiff, mem_union]
      exact ⟨fun ⟨h, h2⟩ ↦ ⟨h.elim id fun h1 ↦ absurd (hS₁₂.subset h1) h2, h2⟩,
        fun ⟨hC', h2⟩ ↦ ⟨Or.inl hC', h2⟩⟩
    have hw_T : weightedCutDeg ends₀ u Finset.univ (S₂ \ (S₁ ∪ C)) < k := by
      have hpos := weightedCutDeg_posimodular (ends := ends₀) hu Finset.univ S₂ (C ∪ S₁)
      rw [hsdiff_eq, Finset.union_comm C S₁] at hpos
      rw [Finset.union_comm C S₁] at hw_union
      linarith [hS₂F.2.2]
    have hT_nu : S₂ \ (S₁ ∪ C) ≠ Finset.univ := fun h ↦ hS₂F.2.1 (eq_univ_iff_forall.mpr fun x ↦
      (mem_sdiff.mp (h ▸ mem_univ x)).1)
    have hT_uncov : cutDeg ends I (S₂ \ (S₁ ∪ C)) = 0 :=
      cutDeg_sdiff_eq_zero hS₂_res.2 (cutDeg_union_eq_zero hS₁_res.2 hC_res.2)
    exact mem_residualFamily.mpr
      ⟨mem_weightedNearMinCutsFamily.mpr ⟨hT, hT_nu, hw_T⟩, hT_uncov⟩
  · left
    exact not_nonempty_iff_eq_empty.mp hT

/-- Weighted near min-cut families are $\gamma$-pliable. -/
theorem isGammaPliable_weightedNearMinCutsFamily {E : Type*} [Fintype E] [DecidableEq E]
    {ends₀ : E₀ → Sym2 V} {u : E₀ → ℝ} (hu : ∀ e, 0 ≤ u e) (k : ℝ) (ends : E → Sym2 V) :
    IsGammaPliable ends (weightedNearMinCutsFamily ends₀ u k) :=
  isGammaPliable_iff.mpr ⟨isPliable_weightedNearMinCutsFamily hu k,
    hasPropertyGamma_weightedNearMinCutsFamily hu k ends⟩

/-- Unweighted near min-cut families are $\gamma$-pliable. -/
theorem isGammaPliable_nearMinCutsFamily {E : Type*} [Fintype E] [DecidableEq E]
    (ends₀ : E₀ → Sym2 V) (k : ℕ) (ends : E → Sym2 V) :
    IsGammaPliable ends (nearMinCutsFamily ends₀ k) := by
  rw [nearMinCutsFamily_eq_weighted]
  exact isGammaPliable_weightedNearMinCutsFamily (fun _ ↦ zero_le_one) (k : ℝ) ends

/-- Table 1, Row 1 (`main.tex:173-184, 261`, weighted generalization):
the WGMV primal-dual algorithm achieves approximation ratio `10` for covering a weighted
near min-cuts family. -/
theorem weightedNearMinCutsCover_ten_approx {E : Type*} [Fintype E] [DecidableEq E]
    {ends₀ : E₀ → Sym2 V} {u : E₀ → ℝ} (hu : ∀ e, 0 ≤ u e) (k : ℝ)
    {ends : E → Sym2 V} {c : E → ℝ}
    (hfeas : IsCover ends (weightedNearMinCutsFamily ends₀ u k) Finset.univ)
    (hc : ∀ e, 0 ≤ c e) :
    let F := weightedNearMinCutsFamily ends₀ u k
    IsMinimalCover ends F (wgmvCover ends F c) ∧
    IsDualFeasible ends F c (wgmvDual ends F c) ∧
    edgeCost c (wgmvCover ends F c) ≤ 10 * dualObj F (wgmvDual ends F c) ∧
    (∀ J : Finset E, IsCover ends F J →
      edgeCost c (wgmvCover ends F c) ≤ 10 * edgeCost c J) := by
  have h := wgmv_approx_ratio_ten
    (isGammaPliable_weightedNearMinCutsFamily hu k ends) hfeas hc
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.1⟩

/-- Table 1, Row 1 (`main.tex:173-184, 261`):
the WGMV primal-dual algorithm achieves approximation ratio `10` for Near Min-Cuts Cover. -/
theorem nearMinCutsCover_ten_approx {E : Type*} [Fintype E] [DecidableEq E]
    (ends₀ : E₀ → Sym2 V) (k : ℕ) {ends : E → Sym2 V} {c : E → ℝ}
    (hfeas : IsCover ends (nearMinCutsFamily ends₀ k) Finset.univ)
    (hc : ∀ e, 0 ≤ c e) :
    let F := nearMinCutsFamily ends₀ k
    IsMinimalCover ends F (wgmvCover ends F c) ∧
    IsDualFeasible ends F c (wgmvDual ends F c) ∧
    edgeCost c (wgmvCover ends F c) ≤ 10 * dualObj F (wgmvDual ends F c) ∧
    (∀ J : Finset E, IsCover ends F J →
      edgeCost c (wgmvCover ends F c) ≤ 10 * edgeCost c J) := by
  have h := wgmv_approx_ratio_ten (isGammaPliable_nearMinCutsFamily ends₀ k ends) hfeas hc
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.1⟩

end NearMinCuts

/-! ### Capacitated $k$-Edge Connected Spanning Subgraph (Table 1, Row 2) -/

section CapKECSS

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- Feasibility predicate for `Cap-k-ECSS` (`main.tex:190-195`):
$u(\delta_J(S)) \ge k$ for every proper nonempty cut $\emptyset \neq S \subsetneq V$. -/
def IsCapKECSS (ends : E → Sym2 V) (u : E → ℝ) (k : ℝ) (J : Finset E) : Prop :=
  ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ → k ≤ weightedCutDeg ends u J S

theorem isCapKECSS_iff {ends : E → Sym2 V} {u : E → ℝ} {k : ℝ} {J : Finset E} :
    IsCapKECSS ends u k J ↔
      ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ → k ≤ weightedCutDeg ends u J S := by
  rfl

/-- Mask edge capacities `u` to the current subset `J`. -/
private def maskCap (u : E → ℝ) (J : Finset E) (e : E) : ℝ :=
  if e ∈ J then u e else 0

private theorem weightedCutDeg_maskCap (ends : E → Sym2 V) (u : E → ℝ)
    (J : Finset E) (S : Finset V) :
    weightedCutDeg ends (maskCap u J) Finset.univ S = weightedCutDeg ends u J S := by
  unfold weightedCutDeg maskCap
  rw [← Finset.sum_filter]
  congr 1
  ext e
  simp only [mem_filter, mem_cutEdges, mem_univ, true_and]
  exact ⟨fun ⟨hcut, hJ⟩ ↦ ⟨hJ, hcut⟩, fun ⟨hJ, hcut⟩ ↦ ⟨hcut, hJ⟩⟩

omit [DecidableEq E] in
/-- Transfer `Cslib.Multigraph.edgeCut` membership across a subtype restriction of edges. -/
private theorem mem_edgeCut_subtype_iff {p : E → Prop} [DecidablePred p]
    {ends : E → Sym2 V} {S : Finset V} (x : {e : E // p e}) :
    x ∈ Cslib.Multigraph.edgeCut (fun y : {e : E // p e} ↦ ends y.1) S ↔
      x.1 ∈ Cslib.Multigraph.edgeCut ends S := by
  simp only [Cslib.Multigraph.mem_edgeCut]

/-- One augmentation round for `Cap-k-ECSS`: apply the `10`-approximation `wgmvCover` on the
remaining edges `E \ J` to cover all cuts with current capacity strictly below `k`. -/
noncomputable def capKECSSStep (ends : E → Sym2 V) (u c : E → ℝ) (k : ℝ)
    (J : Finset E) : Finset E :=
  let endsRem : {e : E // e ∉ J} → Sym2 V := fun e ↦ ends e.1
  let cRem : {e : E // e ∉ J} → ℝ := fun e ↦ c e.1
  let F := weightedNearMinCutsFamily ends (maskCap u J) k
  J ∪ (wgmvCover endsRem F cRem).map ⟨Subtype.val, Subtype.val_injective⟩

/-- Iterated `t`-round `Cap-k-ECSS` algorithm starting from `∅`. -/
noncomputable def capKECSSIter (ends : E → Sym2 V) (u c : E → ℝ) (k : ℝ) : ℕ → Finset E
  | 0 => ∅
  | t + 1 => capKECSSStep ends u c k (capKECSSIter ends u c k t)

/-- The `⌈k / u_min⌉`-round `Cap-k-ECSS` algorithm (`main.tex:200-202, 263`). -/
noncomputable def capKECSSCover (ends : E → Sym2 V) (u c : E → ℝ) (k uMin : ℝ) : Finset E :=
  capKECSSIter ends u c k (Nat.ceil (k / uMin))

/-- Any feasible `Cap-k-ECSS` solution `J*`, restricted to `E \ J`, covers all cuts whose
capacity under `J` is strictly below `k`. -/
private theorem sdiff_isCover_of_isCapKECSS {ends : E → Sym2 V} {u : E → ℝ} {k : ℝ}
    (hu : ∀ e, 0 ≤ u e) {J Jstar : Finset E} (hJstar : IsCapKECSS ends u k Jstar) :
    let endsRem : {e : E // e ∉ J} → Sym2 V := fun e ↦ ends e.1
    let F := weightedNearMinCutsFamily ends (maskCap u J) k
    IsCover endsRem F ((Finset.univ : Finset {e : E // e ∉ J}).filter fun e ↦ e.1 ∈ Jstar) := by
  rw [isCover_iff]
  intro S hS
  rw [mem_weightedNearMinCutsFamily, weightedCutDeg_maskCap] at hS
  obtain ⟨hSne, hSnu, hlt⟩ := hS
  have hge := hJstar S hSne hSnu
  by_contra h0
  have hsub : cutEdges ends Jstar S ⊆ cutEdges ends J S := by
    intro e he
    obtain ⟨heJstar, hecut⟩ := mem_cutEdges.mp he
    by_cases heJ : e ∈ J
    · exact mem_cutEdges.mpr ⟨heJ, hecut⟩
    · exfalso
      have hmem : (⟨e, heJ⟩ : {e : E // e ∉ J}) ∈
          cutEdges (fun x : {e : E // e ∉ J} ↦ ends x.1)
            ((Finset.univ : Finset {e : E // e ∉ J}).filter fun x ↦ x.1 ∈ Jstar) S := by
        rw [mem_cutEdges, mem_filter, mem_edgeCut_subtype_iff]
        exact ⟨⟨mem_univ _, heJstar⟩, hecut⟩
      have hpos : 0 < cutDeg (fun x : {e : E // e ∉ J} ↦ ends x.1)
          ((Finset.univ : Finset {e : E // e ∉ J}).filter fun x ↦ x.1 ∈ Jstar) S := by
        rw [cutDeg_eq_card]
        exact card_pos.mpr ⟨⟨e, heJ⟩, hmem⟩
      omega
  have hle : weightedCutDeg ends u Jstar S ≤ weightedCutDeg ends u J S :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun e _ _ ↦ hu e
  linarith

/-- One round of `capKECSSStep` increases every deficient cut by at least `uMin` and adds cost
at most `10 * edgeCost c Jstar`. -/
private theorem capKECSSStep_spec {ends : E → Sym2 V} {u c : E → ℝ} {k uMin : ℝ}
    (huMin : 0 < uMin) (hu : ∀ e, uMin ≤ u e) (hc : ∀ e, 0 ≤ c e)
    (hfeas : IsCapKECSS ends u k Finset.univ) (J : Finset E) :
    (∀ S : Finset V, S.Nonempty → S ≠ Finset.univ →
      min k (weightedCutDeg ends u J S + uMin) ≤
        weightedCutDeg ends u (capKECSSStep ends u c k J) S) ∧
    (∀ Jstar : Finset E, IsCapKECSS ends u k Jstar →
      edgeCost c (capKECSSStep ends u c k J) ≤
        edgeCost c J + 10 * edgeCost c Jstar) := by
  have hu0 : ∀ e, 0 ≤ u e := fun e ↦ le_trans (le_of_lt huMin) (hu e)
  have hmask0 : ∀ e, 0 ≤ maskCap u J e := fun e ↦ by
    unfold maskCap
    split_ifs
    · exact hu0 e
    · exact le_rfl
  let endsRem : {e : E // e ∉ J} → Sym2 V := fun e ↦ ends e.1
  let cRem : {e : E // e ∉ J} → ℝ := fun e ↦ c e.1
  let F := weightedNearMinCutsFamily ends (maskCap u J) k
  have hfeasRem : IsCover endsRem F Finset.univ :=
    (sdiff_isCover_of_isCapKECSS hu0 hfeas).mono (subset_univ _)
  have h10 := weightedNearMinCutsCover_ten_approx hmask0 k hfeasRem (fun e ↦ hc e.1)
  let A : Finset E := (wgmvCover endsRem F cRem).map ⟨Subtype.val, Subtype.val_injective⟩
  have hdisj : Disjoint J A := by
    rw [Finset.disjoint_left]
    intro e heJ heA
    rw [mem_map] at heA
    obtain ⟨x, _, hx⟩ := heA
    have hx' : x.1 = e := hx
    exact x.2 (hx' ▸ heJ)
  have hstep_eq : capKECSSStep ends u c k J = J ∪ A := rfl
  constructor
  · intro S hSne hSnu
    rw [hstep_eq, weightedCutDeg_union_of_disjoint ends u hdisj S]
    by_cases hlt : weightedCutDeg ends u J S < k
    · have hSF : S ∈ F := by
        rw [mem_weightedNearMinCutsFamily, weightedCutDeg_maskCap]
        exact ⟨hSne, hSnu, hlt⟩
      have hpos : 0 < cutDeg endsRem (wgmvCover endsRem F cRem) S :=
        (isCover_iff.mp h10.1.isCover) S hSF
      rw [cutDeg_eq_card, card_pos] at hpos
      obtain ⟨x, hx⟩ := hpos
      obtain ⟨hxA, hxcut⟩ := mem_cutEdges.mp hx
      have hx_in : x.1 ∈ cutEdges ends A S := by
        rw [mem_cutEdges]
        exact ⟨mem_map.mpr ⟨x, hxA, rfl⟩, (mem_edgeCut_subtype_iff x).mp hxcut⟩
      have huA : uMin ≤ weightedCutDeg ends u A S := by
        unfold weightedCutDeg
        exact (hu x.1).trans (Finset.single_le_sum (fun e _ ↦ hu0 e) hx_in)
      exact (min_le_right _ _).trans (by linarith)
    · push Not at hlt
      have hA0 : 0 ≤ weightedCutDeg ends u A S := weightedCutDeg_nonneg hu0 A S
      exact (min_le_left _ _).trans (by linarith)
  · intro Jstar hJstar
    let Jrem : Finset {e : E // e ∉ J} := Finset.univ.filter fun e ↦ e.1 ∈ Jstar
    have hcovJ : IsCover endsRem F Jrem := sdiff_isCover_of_isCapKECSS hu0 hJstar
    have hcostA : edgeCost c A ≤ 10 * edgeCost cRem Jrem := by
      have hAeq : edgeCost c A = edgeCost cRem (wgmvCover endsRem F cRem) := by
        rw [edgeCost_eq_sum, edgeCost_eq_sum]
        simp [A, cRem]
      rw [hAeq]
      exact h10.2.2.2 Jrem hcovJ
    have hcostJrem : edgeCost cRem Jrem ≤ edgeCost c Jstar := by
      have hmap_sub : Jrem.map ⟨Subtype.val, Subtype.val_injective⟩ ⊆ Jstar := by
        intro e he
        rw [mem_map] at he
        obtain ⟨x, hx, rfl⟩ := he
        exact (mem_filter.mp hx).2
      rw [edgeCost_eq_sum, edgeCost_eq_sum]
      calc
        ∑ e ∈ Jrem, cRem e
            = ∑ e ∈ Jrem.map ⟨Subtype.val, Subtype.val_injective⟩, c e := by
              simp [cRem]
        _ ≤ ∑ e ∈ Jstar, c e := Finset.sum_le_sum_of_subset_of_nonneg hmap_sub fun e _ _ ↦ hc e
    have hunion_cost : edgeCost c (J ∪ A) = edgeCost c J + edgeCost c A := by
      rw [edgeCost_eq_sum, edgeCost_eq_sum, edgeCost_eq_sum]
      exact Finset.sum_union hdisj
    rw [hstep_eq, hunion_cost]
    linarith

/-- Table 1, Row 2 (`main.tex:188-202, 263`):
iterating the `10`-approximation for Near Min-Cuts Cover over `⌈k / u_min⌉` rounds yields a
`10 * ⌈k / u_min⌉`-approximation for Capacitated $k$-Edge Connected Spanning Subgraph. -/
theorem capKECSS_approx {ends : E → Sym2 V} {u c : E → ℝ} {k uMin : ℝ}
    (hk : 0 ≤ k) (huMin : 0 < uMin) (hu : ∀ e, uMin ≤ u e) (hc : ∀ e, 0 ≤ c e)
    (hfeas : IsCapKECSS ends u k Finset.univ) :
    IsCapKECSS ends u k (capKECSSCover ends u c k uMin) ∧
    (∀ J : Finset E, IsCapKECSS ends u k J →
      edgeCost c (capKECSSCover ends u c k uMin) ≤
        10 * (Nat.ceil (k / uMin) : ℝ) * edgeCost c J) := by
  have hiter : ∀ t : ℕ,
      (∀ S : Finset V, S.Nonempty → S ≠ Finset.univ →
        min k ((t : ℝ) * uMin) ≤ weightedCutDeg ends u (capKECSSIter ends u c k t) S) ∧
      (∀ J : Finset E, IsCapKECSS ends u k J →
        edgeCost c (capKECSSIter ends u c k t) ≤ 10 * (t : ℝ) * edgeCost c J) := by
    intro t
    induction t with
    | zero =>
      refine ⟨fun S _ _ ↦ ?_, fun J _ ↦ ?_⟩
      · simp [capKECSSIter, weightedCutDeg_empty_left, hk]
      · simp [capKECSSIter, edgeCost_eq_sum]
    | succ t ih =>
      have hst := capKECSSStep_spec huMin hu hc hfeas (capKECSSIter ends u c k t)
      constructor
      · intro S hSne hSnu
        have hprev := ih.1 S hSne hSnu
        have hnext := hst.1 S hSne hSnu
        have hmin : min k (((t + 1 : ℕ) : ℝ) * uMin) ≤
            min k (weightedCutDeg ends u (capKECSSIter ends u c k t) S + uMin) := by
          rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
          rcases le_total k ((t : ℝ) * uMin) with hkt | htk
          · have hle : k ≤ weightedCutDeg ends u (capKECSSIter ends u c k t) S := by
              rwa [min_eq_left hkt] at hprev
            exact le_min (min_le_left _ _) ((min_le_left _ _).trans (by linarith))
          · have hle : (t : ℝ) * uMin ≤ weightedCutDeg ends u (capKECSSIter ends u c k t) S := by
              rwa [min_eq_right htk] at hprev
            exact le_min (min_le_left _ _) ((min_le_right _ _).trans (by linarith))
        exact hmin.trans hnext
      · intro J hJ
        have hprev := ih.2 J hJ
        have hnext := hst.2 J hJ
        simp only [capKECSSIter, Nat.cast_add, Nat.cast_one]
        linarith
  have hm := hiter (Nat.ceil (k / uMin))
  refine ⟨fun S hSne hSnu ↦ ?_, hm.2⟩
  have hceil : k ≤ (Nat.ceil (k / uMin) : ℝ) * uMin := by
    have h1 : k / uMin ≤ (Nat.ceil (k / uMin) : ℝ) := Nat.le_ceil (k / uMin)
    have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt huMin)
    rwa [div_mul_cancel₀ k (ne_of_gt huMin)] at h2
  have hmin_eq : min k ((Nat.ceil (k / uMin) : ℝ) * uMin) = k := min_eq_left hceil
  have hcut := hm.1 S hSne hSnu
  rwa [hmin_eq] at hcut

/-- Observation at `main.tex:199-200`: Near Min-Cuts Cover on `(G₀, E, c, k)` embeds into
`Cap-k-ECSS` on `E₀ ⊕ E` where edges in `E₀` have cost `0` and capacity `1` and edges in `E`
have cost `c` and capacity `k`. -/
theorem nearMinCutsCover_as_capKECSS {E₀ : Type*} [Fintype E₀] [DecidableEq E₀]
    (ends₀ : E₀ → Sym2 V) (ends : E → Sym2 V) (c : E → ℝ) (k : ℕ) (J : Finset E) :
    let endsSum : E₀ ⊕ E → Sym2 V := Sum.elim ends₀ ends
    let uSum : E₀ ⊕ E → ℝ := Sum.elim (fun _ ↦ 1) (fun _ ↦ (k : ℝ))
    let cSum : E₀ ⊕ E → ℝ := Sum.elim (fun _ ↦ 0) c
    let Jsum : Finset (E₀ ⊕ E) := Finset.univ.disjSum J
    (IsCover ends (nearMinCutsFamily ends₀ k) J ↔ IsCapKECSS endsSum uSum (k : ℝ) Jsum) ∧
    edgeCost cSum Jsum = edgeCost c J := by
  intro endsSum uSum cSum Jsum
  have hdisj : Disjoint
      (Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ : Finset (E₀ ⊕ E))
      (J.map ⟨Sum.inr, Sum.inr_injective⟩) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [mem_map] at hx1 hx2
    obtain ⟨_, _, rfl⟩ := hx1
    obtain ⟨_, _, h⟩ := hx2
    exact Sum.inr_ne_inl h
  have hJsum : Jsum =
      Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ J.map ⟨Sum.inr, Sum.inr_injective⟩ := by
    ext x
    rcases x with e | e <;> simp [Jsum]
  have hcut_split : ∀ S : Finset V,
      weightedCutDeg endsSum uSum Jsum S =
        (cutDeg ends₀ Finset.univ S : ℝ) + (cutDeg ends J S : ℝ) * (k : ℝ) := by
    intro S
    rw [hJsum, weightedCutDeg_union_of_disjoint endsSum uSum hdisj S]
    congr 1
    · have hmap : cutEdges endsSum (Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩) S =
          (cutEdges ends₀ Finset.univ S).map ⟨Sum.inl, Sum.inl_injective⟩ := by
        ext x
        rcases x with e | e
        · simp [mem_cutEdges, Cslib.Multigraph.mem_edgeCut, endsSum]
        · simp [mem_cutEdges]
      rw [weightedCutDeg, hmap, Finset.sum_map]
      simp [uSum, cutDeg_eq_card]
    · have hmap : cutEdges endsSum (J.map ⟨Sum.inr, Sum.inr_injective⟩) S =
          (cutEdges ends J S).map ⟨Sum.inr, Sum.inr_injective⟩ := by
        ext x
        rcases x with e | e
        · simp [mem_cutEdges]
        · simp [mem_cutEdges, Cslib.Multigraph.mem_edgeCut, endsSum]
      rw [weightedCutDeg, hmap, Finset.sum_map]
      simp [uSum, cutDeg_eq_card]
  constructor
  · rw [isCover_iff, isCapKECSS_iff]
    constructor
    · intro hcov S hSne hSnu
      rw [hcut_split S]
      by_cases hlt : cutDeg ends₀ Finset.univ S < k
      · have hpos : 1 ≤ cutDeg ends J S :=
          hcov S (mem_nearMinCutsFamily.mpr ⟨hSne, hSnu, hlt⟩)
        have h1 : (1 : ℝ) ≤ (cutDeg ends J S : ℝ) := by exact_mod_cast hpos
        have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        have hdeg0 : (0 : ℝ) ≤ (cutDeg ends₀ Finset.univ S : ℝ) := Nat.cast_nonneg _
        nlinarith
      · push Not at hlt
        have hle : (k : ℝ) ≤ (cutDeg ends₀ Finset.univ S : ℝ) := by exact_mod_cast hlt
        have hprod0 : (0 : ℝ) ≤ (cutDeg ends J S : ℝ) * (k : ℝ) := by positivity
        linarith
    · intro hcap S hS
      rw [mem_nearMinCutsFamily] at hS
      have hge := hcap S hS.1 hS.2.1
      rw [hcut_split S] at hge
      by_contra h0
      have hdeg0 : cutDeg ends J S = 0 := by omega
      have hlt : (cutDeg ends₀ Finset.univ S : ℝ) < (k : ℝ) := by exact_mod_cast hS.2.2
      rw [hdeg0, Nat.cast_zero, zero_mul, add_zero] at hge
      linarith
  · rw [edgeCost_eq_sum, edgeCost_eq_sum, hJsum, Finset.sum_union hdisj]
    simp [cSum]

end CapKECSS

/-! ### Non-Degenerate Joint Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- Computable characterization of `cutEdges` for finite witness evaluation. -/
private theorem cutEdges_eq_filter {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] (ends : E → Sym2 V) (J : Finset E) (S : Finset V) :
    cutEdges ends J S = J.filter fun e ↦ ∃ u ∈ S, ∃ v ∉ S, ends e = s(u, v) := by
  ext e
  rw [mem_cutEdges_iff_exists, mem_filter]

/-- Computable characterization of `cutDeg` for finite witness evaluation. -/
private theorem cutDeg_eq_filter_card {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] (ends : E → Sym2 V) (J : Finset E) (S : Finset V) :
    cutDeg ends J S = (J.filter fun e ↦ ∃ u ∈ S, ∃ v ∉ S, ends e = s(u, v)).card := by
  rw [cutDeg_eq_card, cutEdges_eq_filter]

/-- Computable characterization of `cores` for finite witness evaluation. -/
private theorem cores_eq_filter {V : Type*} [DecidableEq V] (F : Finset (Finset V)) :
    cores F = F.filter fun C ↦ ∀ S ∈ F, S ⊆ C → S = C := by
  ext C
  rw [mem_cores, mem_filter]

/-- Concrete 4-vertex base graph `G₀` (`0-1-2` path plus isolated vertex `3`) used to inhabit
the hypotheses of Theorem `t:main`, Lemma `l:2C`, Lemma `l:main`, and Near Min-Cuts Cover. -/
private def witnessBaseEnds : Fin 2 → Sym2 (Fin 4)
  | ⟨0, _⟩ => s(0, 1)
  | ⟨1, _⟩ => s(1, 2)

/-- Spanning 3-edge path `0-1-2-3` augmenting `witnessBaseEnds`. -/
private def witnessAugEnds : Fin 3 → Sym2 (Fin 4)
  | ⟨0, _⟩ => s(0, 1)
  | ⟨1, _⟩ => s(1, 2)
  | ⟨2, _⟩ => s(2, 3)

private def witnessAugCosts : Fin 3 → ℝ
  | ⟨0, _⟩ => 2
  | ⟨1, _⟩ => 3
  | ⟨2, _⟩ => 5

private theorem witnessFamily_eq :
    nearMinCutsFamily witnessBaseEnds 2 =
      Finset.univ.filter fun S : Finset (Fin 4) ↦
        S.Nonempty ∧ S ≠ Finset.univ ∧
        (Finset.univ.filter fun e : Fin 2 ↦
          ∃ u ∈ S, ∃ v ∉ S, witnessBaseEnds e = s(u, v)).card < 2 := by
  ext S
  rw [mem_nearMinCutsFamily, mem_filter, cutDeg_eq_filter_card]
  simp only [mem_univ, true_and]
  convert Iff.rfl

private theorem witnessCores_eq :
    cores (nearMinCutsFamily witnessBaseEnds 2) = {{0}, {2}, {3}} := by
  rw [cores_eq_filter, witnessFamily_eq]
  decide

private theorem witnessAugEnds_isCover :
    IsCover witnessAugEnds (nearMinCutsFamily witnessBaseEnds 2) Finset.univ := by
  rw [isCover_iff, witnessFamily_eq]
  intro S hS
  rw [cutDeg_eq_filter_card]
  revert S hS
  decide

private theorem witnessAugEnds_isMinimalCover :
    IsMinimalCover witnessAugEnds (nearMinCutsFamily witnessBaseEnds 2) Finset.univ := by
  rw [isMinimalCover_iff]
  refine ⟨witnessAugEnds_isCover, fun e _ ↦ ?_⟩
  rw [isCover_iff, witnessFamily_eq]
  push Not
  fin_cases e
  · refine ⟨{0}, by decide, ?_⟩
    rw [cutDeg_eq_filter_card]
    decide
  · refine ⟨{0, 1}, by decide, ?_⟩
    rw [cutDeg_eq_filter_card]
    decide
  · refine ⟨{3}, by decide, ?_⟩
    rw [cutDeg_eq_filter_card]
    decide

private theorem witnessAugEnds_covers_core :
    ∀ e ∈ (Finset.univ : Finset (Fin 3)),
      ∃ C ∈ cores (nearMinCutsFamily witnessBaseEnds 2),
        e ∈ Cslib.Multigraph.edgeCut witnessAugEnds C := by
  intro e _
  rw [witnessCores_eq]
  fin_cases e
  · exact ⟨{0}, by decide, by rw [Cslib.Multigraph.mem_edgeCut]; decide⟩
  · exact ⟨{2}, by decide, by rw [Cslib.Multigraph.mem_edgeCut]; decide⟩
  · exact ⟨{3}, by decide, by rw [Cslib.Multigraph.mem_edgeCut]; decide⟩

/-- Non-degenerate joint non-vacuity witness for Theorem `t:main` (`wgmv_approx_ratio_ten`),
Near Min-Cuts Cover (`nearMinCutsCover_ten_approx`), and Lemma `l:2C` (`sum_cutDeg_cores_le`,
`sum_cutDeg_cores_le_of_isSymmetric`) on a 4-vertex graph with `10` near min-cuts, `3` cores
(`{0}`, `{2}`, `{3}`), strictly positive edge costs, and a minimal 3-edge cover. -/
theorem witness_main_and_coreDegreeBound :
    ∃ (ends₀ : Fin 2 → Sym2 (Fin 4)) (ends : Fin 3 → Sym2 (Fin 4)) (c : Fin 3 → ℝ),
      let F := nearMinCutsFamily ends₀ 2
      IsGammaPliable ends F ∧
      IsSymmetric F ∧
      F.Nonempty ∧
      3 = (cores F).card ∧
      IsCover ends F Finset.univ ∧
      IsMinimalCover ends F Finset.univ ∧
      (∀ e : Fin 3, 0 < c e) ∧
      (∀ e ∈ (Finset.univ : Finset (Fin 3)),
        ∃ C ∈ cores F, e ∈ Cslib.Multigraph.edgeCut ends C) := by
  refine ⟨witnessBaseEnds, witnessAugEnds, witnessAugCosts,
    isGammaPliable_nearMinCutsFamily witnessBaseEnds 2 witnessAugEnds,
    isSymmetric_nearMinCutsFamily witnessBaseEnds 2,
    ?_, ?_, witnessAugEnds_isCover, witnessAugEnds_isMinimalCover, ?_,
    witnessAugEnds_covers_core⟩
  · rw [witnessFamily_eq]; decide
  · rw [witnessCores_eq]; decide
  · intro e
    fin_cases e <;> norm_num [witnessAugCosts]

/-- Non-degenerate joint non-vacuity witness for Definition `d:chain` (`HollowChain`,
`HasWitnessEdges`) and Lemma `l:main` (`HollowChain.main_structure`,
`HollowChain.sum_coreCoverCount_le_five`): on the 4-vertex instance above, the laminar witness
family `L = {{0}, {0, 1}, {3}}` contains a genuine hollow chain `({0}, {0, 1})` of length `1`
with witness edges `s(0, 1)` and `s(1, 2)` and hollow top node `{0, 1}`. -/
theorem witness_hollowChain_main_structure :
    ∃ (ends₀ : Fin 2 → Sym2 (Fin 4)) (ends : Fin 3 → Sym2 (Fin 4))
      (L : Finset (Finset (Fin 4))) (hc : HollowChain (nearMinCutsFamily ends₀ 2) L)
      (e : Fin (hc.len + 1) → Fin 3) (a b : Fin (hc.len + 1) → Fin 4),
      let F := nearMinCutsFamily ends₀ 2
      IsGammaPliable ends F ∧
      IsCover ends F Finset.univ ∧
      IsWitnessFamily ends F Finset.univ L ∧
      IsLaminar L ∧
      (∀ x ∈ (Finset.univ : Finset (Fin 3)),
        ∃ C ∈ cores F, x ∈ Cslib.Multigraph.edgeCut ends C) ∧
      hc.HasWitnessEdges ends Finset.univ e a b ∧
      hc.len = 1 := by
  let F := nearMinCutsFamily witnessBaseEnds 2
  let L : Finset (Finset (Fin 4)) := {{0}, {0, 1}, {3}}
  have haug : augmentedFamily L = {Finset.univ, {0}, {0, 1}, {3}} := by
    ext X
    rw [mem_augmentedFamily]
    simp [L]
  have hmem0 : ({0} : Finset (Fin 4)) ∈ L := by decide
  have hmem1 : ({0, 1} : Finset (Fin 4)) ∈ L := by decide
  have hchild : IsLaminarChild (augmentedFamily L) {0, 1} {0} := by
    rw [isLaminarChild_iff, haug]
    refine ⟨by decide, by decide, by decide, fun X hX hsub1 hsub2 ↦ ?_⟩
    have hX' : X = Finset.univ ∨ X = {0} ∨ X = {0, 1} ∨ X = {3} := by simpa using hX
    rcases hX' with rfl | rfl | rfl | rfl <;> revert hsub1 hsub2 <;> decide
  have huniq_child : ∀ C, IsLaminarChild (augmentedFamily L) {0, 1} C → C = {0} := by
    intro C hC
    rw [isLaminarChild_iff, haug] at hC
    have hC' : C = Finset.univ ∨ C = {0} ∨ C = {0, 1} ∨ C = {3} := by simpa using hC.1
    rcases hC' with rfl | rfl | rfl | rfl
    · exact absurd hC.2.2.1 (by decide)
    · rfl
    · exact absurd hC.2.2.1 (by decide)
    · exact absurd hC.2.2.1 (by decide)
  have hhollow : IsHollow F (augmentedFamily L) {0, 1} := by
    rw [isHollow_iff]
    refine ⟨by rw [haug]; decide, fun C hC howns ↦ ?_⟩
    rw [ownsCore_iff] at howns
    have hC' : C = {0} ∨ C = {2} ∨ C = {3} := by
      have : C ∈ ({({0} : Finset (Fin 4)), {2}, {3}} : Finset (Finset (Fin 4))) := by
        simpa [F, witnessCores_eq] using hC
      simpa using this
    rcases hC' with rfl | rfl | rfl
    · have hsub0 : ({0, 1} : Finset (Fin 4)) ⊆ {0} :=
        howns.2.2 {0} (by rw [haug]; decide) Subset.rfl
      revert hsub0
      decide
    · exact absurd howns.2.1 (by decide)
    · exact absurd howns.2.1 (by decide)
  let hc : HollowChain F L :=
    { len := 1
      sets := fun i ↦ match i with | ⟨0, _⟩ => {0} | ⟨1, _⟩ => {0, 1}
      mem_L := fun i ↦ by fin_cases i <;> assumption
      ne_univ := by decide
      isHollow_succ := fun i ↦ by fin_cases i; exact hhollow
      unique_child := fun i A ↦ by
        fin_cases i
        exact ⟨fun h ↦ huniq_child A h, fun h ↦ h ▸ hchild⟩ }
  have hw0 : IsWitnessSet witnessAugEnds Finset.univ 0 {0} := by
    rw [isWitnessSet_iff, cutEdges_eq_filter]
    decide
  have hw1 : IsWitnessSet witnessAugEnds Finset.univ 1 {0, 1} := by
    rw [isWitnessSet_iff, cutEdges_eq_filter]
    decide
  have hw2 : IsWitnessSet witnessAugEnds Finset.univ 2 {3} := by
    rw [isWitnessSet_iff, cutEdges_eq_filter]
    decide
  have hLsub : L ⊆ F := by
    change L ⊆ nearMinCutsFamily witnessBaseEnds 2
    rw [witnessFamily_eq]
    decide
  have hL : IsWitnessFamily witnessAugEnds F Finset.univ L := by
    rw [isWitnessFamily_iff]
    refine ⟨hLsub, by decide, fun x _ ↦ ?_⟩
    fin_cases x
    · exact ⟨{0}, by decide, hw0⟩
    · exact ⟨{0, 1}, by decide, hw1⟩
    · exact ⟨{3}, by decide, hw2⟩
  have hlam : IsLaminar L := by
    rw [isLaminar_iff]
    intro A hA B hB
    have hA' : A = {0} ∨ A = {0, 1} ∨ A = {3} := by simpa [L] using hA
    have hB' : B = {0} ∨ B = {0, 1} ∨ B = {3} := by simpa [L] using hB
    rw [Finset.nestedOrDisjoint_def]
    rcases hA' with rfl | rfl | rfl <;> rcases hB' with rfl | rfl | rfl <;> decide
  obtain ⟨e, a, b, hw⟩ := hc.exists_hasWitnessEdges hL
  exact ⟨witnessBaseEnds, witnessAugEnds, L, hc, e, a, b,
    isGammaPliable_nearMinCutsFamily witnessBaseEnds 2 witnessAugEnds,
    witnessAugEnds_isCover, hL, hlam, witnessAugEnds_covers_core, hw, rfl⟩

/-- Concrete 4-cycle on `Fin 4` with heterogeneous capacities `u ≥ 2` and costs for `Cap-k-ECSS`. -/
private def witnessCycleEnds : Fin 4 → Sym2 (Fin 4)
  | ⟨0, _⟩ => s(0, 1)
  | ⟨1, _⟩ => s(1, 2)
  | ⟨2, _⟩ => s(2, 3)
  | ⟨3, _⟩ => s(3, 0)

private def witnessCycleCap : Fin 4 → ℝ
  | ⟨0, _⟩ => 2
  | ⟨1, _⟩ => 2
  | ⟨2, _⟩ => 3
  | ⟨3, _⟩ => 2

private def witnessCycleCost : Fin 4 → ℝ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 2
  | ⟨2, _⟩ => 3
  | ⟨3, _⟩ => 4

/-- Non-degenerate joint non-vacuity witness for `capKECSS_approx` (Table 1, Row 2) on a
4-cycle with `k = 3`, `u_min = 2` (`⌈k / u_min⌉ = 2` rounds), and strictly positive costs. -/
theorem witness_capKECSS_approx :
    ∃ (ends : Fin 4 → Sym2 (Fin 4)) (u c : Fin 4 → ℝ),
      (0 : ℝ) ≤ 3 ∧
      (0 : ℝ) < 2 ∧
      (∀ e : Fin 4, (2 : ℝ) ≤ u e) ∧
      (∀ e : Fin 4, 0 < c e) ∧
      IsCapKECSS ends u 3 Finset.univ ∧
      Nat.ceil ((3 : ℝ) / 2) = 2 := by
  refine ⟨witnessCycleEnds, witnessCycleCap, witnessCycleCost,
    by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩
  · intro e; fin_cases e <;> norm_num [witnessCycleCap]
  · intro e; fin_cases e <;> norm_num [witnessCycleCost]
  · intro S hSne hSnu
    have h2 : 2 ≤ cutDeg witnessCycleEnds Finset.univ S := by
      rw [cutDeg_eq_filter_card]
      revert S hSne hSnu
      decide
    have hle : (2 : ℝ) * (cutDeg witnessCycleEnds Finset.univ S : ℝ) ≤
        weightedCutDeg witnessCycleEnds witnessCycleCap Finset.univ S := by
      unfold weightedCutDeg
      rw [cutDeg_eq_card]
      calc
        (2 : ℝ) * ((cutEdges witnessCycleEnds Finset.univ S).card : ℝ)
            = ∑ _e ∈ cutEdges witnessCycleEnds Finset.univ S, (2 : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ e ∈ cutEdges witnessCycleEnds Finset.univ S, witnessCycleCap e :=
              Finset.sum_le_sum fun e _ ↦ by fin_cases e <;> norm_num [witnessCycleCap]
    have h2r : (2 : ℝ) ≤ (cutDeg witnessCycleEnds Finset.univ S : ℝ) := by exact_mod_cast h2
    linarith
  · rw [Nat.ceil_eq_iff (by norm_num)]
    norm_num

/-- Concrete 5-vertex full binary tree (`0-1`, `0-2`, `1-3`, `1-4`) witnessing sharpness of
Lemma `l:no-chain` (`tree_card_edgeFinset_le_of_partition` and
`tree_card_edgeFinset_le_of_two_children_root`): `R = {2, 3, 4}`, `W = {0, 1}`, and
`|E_T| = 4 = 2(|R| - 1)`. -/
private def witnessTree : SimpleGraph (Fin 5) :=
  SimpleGraph.fromEdgeSet ({s(0, 1), s(0, 2), s(1, 3), s(1, 4)} : Set (Sym2 (Fin 5)))

/-- Non-degenerate sharpness witness for Lemma `l:no-chain`
(`tree_card_edgeFinset_le_of_partition` and `tree_card_edgeFinset_le_of_two_children_root`):
on a 5-vertex rooted tree `(T, 0)` with leaves `R = {2, 3, 4}` and internal nodes `W = {0, 1}`,
every vertex in `W` has `2` children and `|E_T| = 4 = 2(|R| - 1)`. -/
theorem witness_tree_no_chain :
    ∃ (T : SimpleGraph (Fin 5)) (_ : DecidableRel T.Adj) (hT : T.IsTree)
      (R W : Finset (Fin 5)),
      Disjoint R W ∧
      R ∪ W = Finset.univ ∧
      R.Nonempty ∧
      (∀ w ∈ W, w ≠ (0 : Fin 5) → 2 ≤ (hT.childrenFinset 0 w).card) ∧
      2 ≤ (hT.childrenFinset 0 0).card ∧
      T.edgeFinset.card = 2 * (R.card - 1) := by
  let _instDec : DecidableRel witnessTree.Adj := fun u v ↦ by
    unfold witnessTree
    rw [SimpleGraph.fromEdgeSet_adj]
    infer_instance
  have hadj01 : witnessTree.Adj 0 1 := by decide
  have hadj02 : witnessTree.Adj 0 2 := by decide
  have hadj13 : witnessTree.Adj 1 3 := by decide
  have hadj14 : witnessTree.Adj 1 4 := by decide
  have hT : witnessTree.IsTree := by
    rw [SimpleGraph.isTree_iff_connected_and_card]
    refine ⟨⟨fun u v ↦ ?_⟩, ?_⟩
    · have h0 : ∀ w : Fin 5, witnessTree.Reachable 0 w := fun w ↦ by
        fin_cases w
        · exact SimpleGraph.Reachable.refl 0
        · exact hadj01.reachable
        · exact hadj02.reachable
        · exact hadj01.reachable.trans hadj13.reachable
        · exact hadj01.reachable.trans hadj14.reachable
      exact (h0 u).symm.trans (h0 v)
    · have hcard : witnessTree.edgeFinset.card = 4 := by decide
      have h1 : Nat.card ↑witnessTree.edgeSet = witnessTree.edgeFinset.card := by
        rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]
        rfl
      rw [h1, hcard, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hch01 : hT.IsChild 0 0 1 :=
    (hT.isChild_def 0 0 1).mpr ⟨hadj01, hT.isAncestor_root 0 1⟩
  have hch02 : hT.IsChild 0 0 2 :=
    (hT.isChild_def 0 0 2).mpr ⟨hadj02, hT.isAncestor_root 0 2⟩
  have h1_anc_3 : hT.IsAncestor 0 1 3 := by
    have hpath := hT.uniquePath_eq_of_isPath (p := SimpleGraph.Walk.cons hadj01
      (SimpleGraph.Walk.cons hadj13 SimpleGraph.Walk.nil)) (by
      simp [SimpleGraph.Walk.isPath_def])
    rw [hT.isAncestor_def, ← hpath]
    simp
  have h1_anc_4 : hT.IsAncestor 0 1 4 := by
    have hpath := hT.uniquePath_eq_of_isPath (p := SimpleGraph.Walk.cons hadj01
      (SimpleGraph.Walk.cons hadj14 SimpleGraph.Walk.nil)) (by
      simp [SimpleGraph.Walk.isPath_def])
    rw [hT.isAncestor_def, ← hpath]
    simp
  have hch13 : hT.IsChild 0 1 3 :=
    (hT.isChild_def 0 1 3).mpr ⟨hadj13, h1_anc_3⟩
  have hch14 : hT.IsChild 0 1 4 :=
    (hT.isChild_def 0 1 4).mpr ⟨hadj14, h1_anc_4⟩
  refine ⟨witnessTree, inferInstance, hT, {2, 3, 4}, {0, 1},
    by decide, by decide, by decide, ?_, ?_, by decide⟩
  · intro w hw hne
    have hw1 : w = 1 := by
      have : w = 0 ∨ w = 1 := by simpa using hw
      exact this.resolve_left hne
    subst hw1
    have hsub : ({3, 4} : Finset (Fin 5)) ⊆ hT.childrenFinset 0 1 := by
      intro x hx
      rw [hT.mem_childrenFinset_iff]
      have : x = 3 ∨ x = 4 := by simpa using hx
      rcases this with rfl | rfl
      · exact hch13
      · exact hch14
    calc
      2 = ({3, 4} : Finset (Fin 5)).card := by decide
      _ ≤ (hT.childrenFinset 0 1).card := card_le_card hsub
  · have hsub : ({1, 2} : Finset (Fin 5)) ⊆ hT.childrenFinset 0 0 := by
      intro x hx
      rw [hT.mem_childrenFinset_iff]
      have : x = 1 ∨ x = 2 := by simpa using hx
      rcases this with rfl | rfl
      · exact hch01
      · exact hch02
    calc
      2 = ({1, 2} : Finset (Fin 5)).card := by decide
      _ ≤ (hT.childrenFinset 0 0).card := card_le_card hsub

end NonVacuityWitnesses

end Papers.arxiv_2404_00683
