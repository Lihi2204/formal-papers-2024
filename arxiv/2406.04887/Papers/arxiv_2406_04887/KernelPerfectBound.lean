module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangdong Ai, Xiangzhou Liu, Fei Peng, "A
   variable version of the quasi-kernel conjecture", arXiv:2406.04887,
   https://arxiv.org/abs/2406.04887. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2406_04887.SharpLarge

/-!
# Kernel-Perfect Quasi-Kernel Bounds, Dichromatic Corollaries, and Iterated C₃-Blowups

This module formalizes Section 1 (Definitions 1.7–1.8, Theorem 1.9, Corollary 1.10, Remark 1.11,
Questions 1.12–1.13, `v2.tex` lines 161–202) and Section 3 (Lemma 3.1 and proof of Theorem 1.9,
`v2.tex` lines 231–251) of Jiangdong Ai, Xiangzhou Liu, and Fei Peng, *"A variable version of the
quasi-kernel conjecture"* (`v2.tex`), directly on genuine `Digraph V` carriers under standard
Lean axioms:

1. **Kernel-perfect quasi-kernel localization (Lemma 3.1)**:
   - Re-exposes `Digraph.IsLoopless.exists_isQuasiKernel_of_isKernelPerfectSet` (proved in
     `PaperLib.Combinatorics.Digraph.KernelPerfect`) together with its independent-set and
     finite-acyclic specializations
     (`Papers.arxiv_2406_04887.IsLoopless.exists_isQuasiKernel_of_isIndepSet` and
     `Papers.arxiv_2406_04887.IsLoopless.exists_isQuasiKernel_of_isAcyclic_induce`).
2. **Kernel-perfect quasi-kernel bounds (Theorem 1.9)**:
   - `Papers.arxiv_2406_04887.KernelPerfectColorable.hasLargeQuasiKernel_inv` and
     `Papers.arxiv_2406_04887.IsLoopless.hasLargeQuasiKernel_inv_max_kernelPerfectNumber`
     (Theorem 1.9(III)): every finite loopless digraph satisfies
     `HasLargeQuasiKernel (1 / (max D.kernelPerfectNumber 2 : ℝ))`.
   - `Papers.arxiv_2406_04887.IsLoopless.hasSourceSmallQuasiKernel_inv_max_kernelPerfectNumber`
     (Theorem 1.9(II)): proved via
     `Papers.arxiv_2406_04887.hasSourceSmallQuasiKernel_of_weightedBlowup` and weighted-blowup
     monotonicity of `kernelPerfectNumber`.
   - `Papers.arxiv_2406_04887.IsLoopless.hasSmallQuasiKernel_inv_max_kernelPerfectNumber`
     (Theorem 1.9(I)): proved via maximal kernel-perfect extension `V₁`, minimal spanning kernel
     subset `K₀ ⊆ K_V`, and the two-case density dichotomy on `W = (N⁻(K_V) ∪ K₀)ᶜ`.
   - Combined conjunction
     `Papers.arxiv_2406_04887.IsLoopless.quasiKernelBounds_of_kernelPerfectNumber`.
3. **Dichromatic and chromatic corollaries (Corollary 1.10) and `kp ≤ 2` / `kp = 1` remarks
   (Remark 1.11)**:
   - `Papers.arxiv_2406_04887.IsLoopless.quasiKernelBounds_of_chromaticNumber_le`,
     `Papers.arxiv_2406_04887.IsLoopless.quasiKernelBounds_of_indepChromaticNumber_le_two_mul`, and
     `IsLoopless.quasiKernelBounds_of_toSimpleGraphInclusive_chromaticNumber_le_two_mul`.
   - `Papers.arxiv_2406_04887.IsLoopless.hasSmallQuasiKernel_half_of_kernelPerfectNumber_le_two`,
     `IsLoopless.hasSourceSmall_and_hasLarge_one_of_kernelPerfectNumber_eq_one`,
     and `Papers.arxiv_2406_04887.fourCycleFinFour_kernelPerfectNumber_one_failures`.
4. **Sharp-large kernel-perfect question (Question 1.12), linear `kp` question (Question 1.13),
   and iterated `C₃`-blowups**:
   - `Papers.arxiv_2406_04887.SharpLargeKernelPerfectQuestion` (Question 1.12),
     `Papers.arxiv_2406_04887.largeQuasiKernelConjecture_imp_sharpLargeKernelPerfectQuestion`, and
     `Papers.arxiv_2406_04887.smallQuasiKernelConjecture_imp_sharpLargeKernelPerfectQuestion`.
   - `Papers.arxiv_2406_04887.LinearKernelPerfectNumberQuestion` (Question 1.13) and the
     asymptotic bounds on `iterCycThreeBlowup`:
     `Papers.arxiv_2406_04887.card_iterCycThreeBlowup`,
     `Papers.arxiv_2406_04887.kernelPerfectNumber_iterCycThreeBlowup_succ_ceil`,
     `Papers.arxiv_2406_04887.pow_log_le_kernelPerfectNumber_iterCycThreeBlowup`, and
     `Papers.arxiv_2406_04887.kernelPerfectNumber_iterCycThreeBlowup_le_two_mul_pow_log`.

## Main declarations

- `Papers.arxiv_2406_04887.IsLoopless.exists_isQuasiKernel_of_isIndepSet`,
  `Papers.arxiv_2406_04887.IsLoopless.exists_isQuasiKernel_of_isAcyclic_induce`
- `Papers.arxiv_2406_04887.KernelPerfectColorable.hasLargeQuasiKernel_inv`,
  `Papers.arxiv_2406_04887.IsLoopless.hasLargeQuasiKernel_inv_max_kernelPerfectNumber`,
  `Papers.arxiv_2406_04887.IsLoopless.hasSourceSmallQuasiKernel_inv_max_kernelPerfectNumber`,
  `Papers.arxiv_2406_04887.IsLoopless.hasSmallQuasiKernel_inv_max_kernelPerfectNumber`,
  `Papers.arxiv_2406_04887.IsLoopless.quasiKernelBounds_of_kernelPerfectNumber`
- `Papers.arxiv_2406_04887.IsLoopless.quasiKernelBounds_of_chromaticNumber_le`,
  `Papers.arxiv_2406_04887.IsLoopless.quasiKernelBounds_of_indepChromaticNumber_le_two_mul`,
  `IsLoopless.quasiKernelBounds_of_toSimpleGraphInclusive_chromaticNumber_le_two_mul`
- `Papers.arxiv_2406_04887.IsLoopless.hasSmallQuasiKernel_half_of_kernelPerfectNumber_le_two`,
  `IsLoopless.hasSourceSmall_and_hasLarge_one_of_kernelPerfectNumber_eq_one`,
  `Papers.arxiv_2406_04887.fourCycleFinFour_kernelPerfectNumber_one_failures`
- `Papers.arxiv_2406_04887.SharpLargeKernelPerfectQuestion`,
  `Papers.arxiv_2406_04887.largeQuasiKernelConjecture_imp_sharpLargeKernelPerfectQuestion`,
  `Papers.arxiv_2406_04887.smallQuasiKernelConjecture_imp_sharpLargeKernelPerfectQuestion`,
  `Papers.arxiv_2406_04887.LinearKernelPerfectNumberQuestion`,
  `Papers.arxiv_2406_04887.card_iterCycThreeBlowup`,
  `Papers.arxiv_2406_04887.kernelPerfectNumber_iterCycThreeBlowup_succ_ceil`,
  `Papers.arxiv_2406_04887.pow_log_le_kernelPerfectNumber_iterCycThreeBlowup`,
  `Papers.arxiv_2406_04887.kernelPerfectNumber_iterCycThreeBlowup_le_two_mul_pow_log`

## Source correspondence

- `v2.tex`:
  - Section 3 (Lemma 3.1, lines 233–239):
    `Digraph.IsLoopless.exists_isQuasiKernel_of_isKernelPerfectSet` (exported from
    `PaperLib.Combinatorics.Digraph.KernelPerfect`),
    `Papers.arxiv_2406_04887.IsLoopless.exists_isQuasiKernel_of_isIndepSet`,
    `Papers.arxiv_2406_04887.IsLoopless.exists_isQuasiKernel_of_isAcyclic_induce`.
  - Section 1 (Theorem 1.9, lines 176–178) & Section 3 (proofs of Theorem 1.9(III), 1.9(II), and
    1.9(I), lines 241–251):
    `Papers.arxiv_2406_04887.KernelPerfectColorable.hasLargeQuasiKernel_inv`,
    `Papers.arxiv_2406_04887.IsLoopless.hasLargeQuasiKernel_inv_max_kernelPerfectNumber`,
    `Papers.arxiv_2406_04887.IsLoopless.hasSourceSmallQuasiKernel_inv_max_kernelPerfectNumber`,
    `Papers.arxiv_2406_04887.IsLoopless.hasSmallQuasiKernel_inv_max_kernelPerfectNumber`,
    `Papers.arxiv_2406_04887.IsLoopless.quasiKernelBounds_of_kernelPerfectNumber`.
  - Section 1 (Corollary 1.10 & Remark 1.11, lines 179–191):
    `Papers.arxiv_2406_04887.IsLoopless.quasiKernelBounds_of_chromaticNumber_le`,
    `Papers.arxiv_2406_04887.IsLoopless.quasiKernelBounds_of_indepChromaticNumber_le_two_mul`,
    `IsLoopless.quasiKernelBounds_of_toSimpleGraphInclusive_chromaticNumber_le_two_mul`,
    `Papers.arxiv_2406_04887.IsLoopless.hasSmallQuasiKernel_half_of_kernelPerfectNumber_le_two`,
    `IsLoopless.hasSourceSmall_and_hasLarge_one_of_kernelPerfectNumber_eq_one`,
    `Papers.arxiv_2406_04887.fourCycleFinFour_kernelPerfectNumber_one_failures`.
  - Section 1 (Question 1.12, Question 1.13, and iterated `C₃`-blowup observation, lines 195–202):
    `Papers.arxiv_2406_04887.SharpLargeKernelPerfectQuestion`,
    `Papers.arxiv_2406_04887.largeQuasiKernelConjecture_imp_sharpLargeKernelPerfectQuestion`,
    `Papers.arxiv_2406_04887.smallQuasiKernelConjecture_imp_sharpLargeKernelPerfectQuestion`,
    `Papers.arxiv_2406_04887.LinearKernelPerfectNumberQuestion`,
    `Papers.arxiv_2406_04887.card_iterCycThreeBlowup`,
    `Papers.arxiv_2406_04887.kernelPerfectNumber_iterCycThreeBlowup_succ_ceil`,
    `Papers.arxiv_2406_04887.pow_log_le_kernelPerfectNumber_iterCycThreeBlowup`,
    `Papers.arxiv_2406_04887.kernelPerfectNumber_iterCycThreeBlowup_le_two_mul_pow_log`.
-/

@[expose] public section

open Finset Function Digraph

namespace Papers.arxiv_2406_04887

/-! ### 1. Kernel-Perfect Quasi-Kernel Localization Specializations -/

section KernelPerfectLocalization
variable {V : Type*}

/-- Every independent set `I` in a finite loopless digraph `D` admits a quasi-kernel `Q` of `D`
covering `I` in its closed in-neighborhood (`I ⊆ D.closedInNeighborSet Q`) and disjoint from
`D.openInNeighborSet I`. -/
theorem IsLoopless.exists_isQuasiKernel_of_isIndepSet [Finite V] {D : Digraph V}
    (hD : D.IsLoopless) {I : Set V} (hI : D.IsIndepSet I) :
    ∃ Q : Set V, D.IsQuasiKernel Q ∧ I ⊆ D.closedInNeighborSet Q ∧
      Disjoint Q (D.openInNeighborSet I) :=
  hD.exists_isQuasiKernel_of_isKernelPerfectSet hI.isKernelPerfectSet

/-- Every vertex subset `S` inducing an acyclic subdigraph in a finite loopless digraph `D` admits
a quasi-kernel `Q` of `D` satisfying `S ⊆ D.closedInNeighborSet Q` and
`Disjoint Q (D.openInNeighborSet S)`. -/
theorem IsLoopless.exists_isQuasiKernel_of_isAcyclic_induce [Finite V] {D : Digraph V}
    (hD : D.IsLoopless) {S : Set V} (hS : (D.induce S).IsAcyclic) :
    ∃ Q : Set V, D.IsQuasiKernel Q ∧ S ⊆ D.closedInNeighborSet Q ∧
      Disjoint Q (D.openInNeighborSet S) :=
  hD.exists_isQuasiKernel_of_isKernelPerfectSet (IsAcyclic.isKernelPerfectSet_induce hS)

end KernelPerfectLocalization

/-! ### 2. Kernel-Perfect Quasi-Kernel Bounds (Parts III, II, and I) -/

section KernelPerfectBounds
variable {V : Type*}

/-- Any finite `k`-kernel-perfectly colorable digraph (`1 ≤ k`) satisfies
`D.HasLargeQuasiKernel (1 / (k : ℝ))`. -/
theorem KernelPerfectColorable.hasLargeQuasiKernel_inv [Finite V] {D : Digraph V} {k : ℕ}
    (hk : 1 ≤ k) (hcol : D.KernelPerfectColorable k) :
    D.HasLargeQuasiKernel (1 / (k : ℝ)) := by
  classical
  cases nonempty_fintype V
  have hD : D.IsLoopless := hcol.isLoopless
  obtain ⟨P, -, hcov, hkp⟩ := kernelPerfectColorable_iff_exists_partition.mp hcol
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  obtain ⟨i, -, himax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin k))
    (fun j ↦ (P j).ncard) hne
  have hcard_le : Nat.card V ≤ k * (P i).ncard := by
    have huniv : (Finset.univ : Finset V) ⊆
        (Finset.univ : Finset (Fin k)).biUnion fun j ↦ Finset.univ.filter (· ∈ P j) := by
      intro v _
      have hv : v ∈ ⋃ j, P j := hcov ▸ Set.mem_univ v
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hv
      exact Finset.mem_biUnion.mpr
        ⟨j, Finset.mem_univ j, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hj⟩⟩
    have hsum : (Finset.univ : Finset V).card ≤
        ∑ j : Fin k, (Finset.univ.filter (· ∈ P j)).card :=
      (Finset.card_le_card huniv).trans Finset.card_biUnion_le
    have hsum_le : ∑ j : Fin k, (Finset.univ.filter (· ∈ P j)).card ≤
        ∑ _j : Fin k, (P i).ncard := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have heq : (Finset.univ.filter (· ∈ P j) : Set V) = P j := by ext v; simp
      rw [← Set.ncard_coe_finset, heq]
      exact himax j (Finset.mem_univ j)
    have hfin : ∑ _j : Fin k, (P i).ncard = k * (P i).ncard := by simp
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
    exact hsum.trans (hsum_le.trans_eq hfin)
  obtain ⟨Q, hQ, hPQ, -⟩ := hD.exists_isQuasiKernel_of_isKernelPerfectSet (hkp i)
  have hPQ_card : (P i).ncard ≤ (D.closedInNeighborSet Q).ncard :=
    Set.ncard_le_ncard hPQ (Set.toFinite _)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hcardR : (Nat.card V : ℝ) ≤ (k : ℝ) * ((P i).ncard : ℝ) := by exact_mod_cast hcard_le
  have hPQ_R : ((P i).ncard : ℝ) ≤ ((D.closedInNeighborSet Q).ncard : ℝ) := by
    exact_mod_cast hPQ_card
  refine ⟨Q, hQ, ?_⟩
  have h1 : (1 / (k : ℝ)) * (Nat.card V : ℝ) ≤ (1 / (k : ℝ)) * ((k : ℝ) * ((P i).ncard : ℝ)) :=
    mul_le_mul_of_nonneg_left hcardR (by positivity)
  have h2 : (1 / (k : ℝ)) * ((k : ℝ) * ((P i).ncard : ℝ)) = ((P i).ncard : ℝ) := by
    field_simp
  linarith

/-- Every finite loopless digraph `D` satisfies the `(1 / max D.kernelPerfectNumber 2)`-large
quasi-kernel bound. -/
theorem IsLoopless.hasLargeQuasiKernel_inv_max_kernelPerfectNumber [Finite V] {D : Digraph V}
    (hD : D.IsLoopless) :
    D.HasLargeQuasiKernel (1 / (max D.kernelPerfectNumber 2 : ℝ)) := by
  let k : ℕ := max D.kernelPerfectNumber 2
  have hk1 : 1 ≤ k := le_trans (by decide : 1 ≤ 2) (le_max_right D.kernelPerfectNumber 2)
  have hcol : D.KernelPerfectColorable k :=
    (kernelPerfectNumber_le_iff_kernelPerfectColorable hD).mp
      (le_max_left D.kernelPerfectNumber 2)
  have hk_eq : (k : ℝ) = max (D.kernelPerfectNumber : ℝ) 2 := by
    dsimp [k]; push_cast; rfl
  simpa [hk_eq] using KernelPerfectColorable.hasLargeQuasiKernel_inv hk1 hcol

/-- Every finite loopless digraph `D` satisfies the `(1 / max D.kernelPerfectNumber 2)`-source-small
quasi-kernel bound. -/
theorem IsLoopless.hasSourceSmallQuasiKernel_inv_max_kernelPerfectNumber [Finite V] {D : Digraph V}
    (hD : D.IsLoopless) :
    D.HasSourceSmallQuasiKernel (1 / (max D.kernelPerfectNumber 2 : ℝ)) := by
  refine hasSourceSmallQuasiKernel_of_weightedBlowup hD fun w _ ↦ ?_
  let D_A := D.induce D.nonSinkSourceSetᶜ
  let B := D_A.weightedBlowup w
  have hD_A : D_A.IsLoopless := hD.induce _
  have hB : B.IsLoopless := hD_A.weightedBlowup w
  have hkp_B : B.kernelPerfectNumber ≤ D.kernelPerfectNumber :=
    (kernelPerfectNumber_weightedBlowup_le hD_A w).trans (kernelPerfectNumber_induce_le hD _)
  have hmax_le : max B.kernelPerfectNumber 2 ≤ max D.kernelPerfectNumber 2 :=
    max_le ((hkp_B).trans (le_max_left _ _)) (le_max_right _ _)
  have hmax_pos : (0 : ℝ) < (max B.kernelPerfectNumber 2 : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) (le_max_right B.kernelPerfectNumber 2)
  have hmax_leR : (max B.kernelPerfectNumber 2 : ℝ) ≤ (max D.kernelPerfectNumber 2 : ℝ) := by
    exact_mod_cast hmax_le
  have hmono : 1 / (max D.kernelPerfectNumber 2 : ℝ) ≤ 1 / (max B.kernelPerfectNumber 2 : ℝ) :=
    one_div_le_one_div_of_le hmax_pos hmax_leR
  exact (IsLoopless.hasLargeQuasiKernel_inv_max_kernelPerfectNumber hB).mono hmono

private lemma exists_maximal_isKernelPerfectSet_superset [Finite V] {D : Digraph V}
    (hD : D.IsLoopless) (P₀ : Set V) (hP₀ : D.IsKernelPerfectSet P₀) :
    ∃ V₁ : Set V, P₀ ⊆ V₁ ∧ D.IsKernelPerfectSet V₁ ∧
      ∀ v : V, v ∉ V₁ → ∃ w ∈ V₁, D.Adj v w := by
  classical
  cases nonempty_fintype V
  let family : Finset (Finset V) :=
    Finset.univ.filter fun S ↦ P₀ ⊆ (S : Set V) ∧ D.IsKernelPerfectSet (S : Set V)
  have hfam : family.Nonempty := by
    obtain ⟨F₀, hF₀⟩ := P₀.toFinite.exists_finset_coe
    exact ⟨F₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hF₀ ▸ Set.Subset.rfl, hF₀ ▸ hP₀⟩⟩
  obtain ⟨S, hS, hmax⟩ := Finset.exists_max_image family Finset.card hfam
  rw [Finset.mem_filter] at hS
  refine ⟨(S : Set V), hS.2.1, hS.2.2, fun v hv ↦ ?_⟩
  by_contra hno
  push Not at hno
  have hkp_ins : D.IsKernelPerfectSet (insert v S : Finset V) := by
    rw [Finset.coe_insert]
    exact hS.2.2.insert_no_outAdj (hD v) hno
  have hmem_ins : insert v S ∈ family := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    hS.2.1.trans (by simp [Finset.coe_insert]), hkp_ins⟩
  have hvS : v ∉ S := hv
  have hcard_lt : S.card < (insert v S).card := by simp [Finset.card_insert_of_notMem hvS]
  exact (Nat.not_lt_of_ge (hmax (insert v S) hmem_ins)) hcard_lt

private lemma exists_minimal_openInNeighborSet_subset [Finite V] {D : Digraph V}
    {K_V : Set V} (hK_ind : D.IsIndepSet K_V) :
    ∃ K₀ : Set V, K₀ ⊆ K_V ∧ D.openInNeighborSet K₀ = D.openInNeighborSet K_V ∧
      K₀.ncard ≤ (D.openInNeighborSet K_V).ncard := by
  classical
  cases nonempty_fintype V
  have hsub_open : ∀ F : Set V, F ⊆ K_V → D.openInNeighborSet F ⊆ D.openInNeighborSet K_V := by
    intro F hF u hu
    rw [mem_openInNeighborSet_iff] at hu ⊢
    obtain ⟨-, v, hv, huv⟩ := hu
    exact ⟨fun huK ↦ hK_ind huK (hF hv) huv, v, hF hv, huv⟩
  let family : Finset (Finset V) :=
    Finset.univ.filter fun F ↦ (F : Set V) ⊆ K_V ∧
      D.openInNeighborSet (F : Set V) = D.openInNeighborSet K_V
  have hfam : family.Nonempty := by
    obtain ⟨F_all, hF_all⟩ := K_V.toFinite.exists_finset_coe
    exact ⟨F_all, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hF_all ▸ Set.Subset.rfl, by rw [hF_all]⟩⟩
  obtain ⟨F₀, hF₀, hmin⟩ := Finset.exists_min_image family Finset.card hfam
  rw [Finset.mem_filter] at hF₀
  let K₀ : Set V := (F₀ : Set V)
  have hpriv : ∀ v : K₀,
      ∃ u ∈ D.openInNeighborSet K_V, D.Adj u v.1 ∧ ∀ w ∈ K₀, D.Adj u w → w = v.1 := by
    intro ⟨v, hv⟩
    let F' : Finset V := F₀.erase v
    have hvF₀ : v ∈ F₀ := hv
    have hF'_sub : (F' : Set V) ⊆ K_V := by
      intro x hx
      exact hF₀.2.1 (Finset.erase_subset v F₀ hx)
    have hF'_lt : F'.card < F₀.card := Finset.card_erase_lt_of_mem hvF₀
    have hF'_not : F' ∉ family := fun hmem ↦ (Nat.not_lt_of_ge (hmin F' hmem)) hF'_lt
    have hne_open : D.openInNeighborSet (F' : Set V) ≠ D.openInNeighborSet K_V := by
      intro heq
      exact hF'_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hF'_sub, heq⟩)
    have hsub_F' : D.openInNeighborSet (F' : Set V) ⊆ D.openInNeighborSet K_V :=
      hsub_open (F' : Set V) hF'_sub
    have hex_u : ∃ u ∈ D.openInNeighborSet K_V, u ∉ D.openInNeighborSet (F' : Set V) := by
      by_contra hno
      push Not at hno
      exact hne_open (Set.Subset.antisymm hsub_F' hno)
    obtain ⟨u, huN, hu_not⟩ := hex_u
    have huN₀ : u ∈ D.openInNeighborSet K₀ := hF₀.2.2 ▸ huN
    rw [mem_openInNeighborSet_iff] at huN₀
    obtain ⟨huK₀, w₀, hw₀, huw₀⟩ := huN₀
    have huniq : ∀ w ∈ K₀, D.Adj u w → w = v := by
      intro w hw huw
      by_contra hne
      have hwF' : w ∈ (F' : Set V) := Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hne, hw⟩)
      have huF' : u ∉ (F' : Set V) := fun hmem ↦ huK₀ (Finset.erase_subset v F₀ hmem)
      exact hu_not (mem_openInNeighborSet_iff.mpr ⟨huF', w, hwF', huw⟩)
    have hw₀_eq : w₀ = v := huniq w₀ hw₀ huw₀
    exact ⟨u, huN, hw₀_eq ▸ huw₀, huniq⟩
  choose u hu_mem hadj_v huniq using hpriv
  let f : K₀ → D.openInNeighborSet K_V := fun v ↦ ⟨u v, hu_mem v⟩
  have hf_inj : Injective f := by
    intro v₁ v₂ hfeq
    have hueq : u v₁ = u v₂ := congrArg Subtype.val hfeq
    have hadj : D.Adj (u v₁) v₂.1 := hueq ▸ hadj_v v₂
    exact Subtype.ext (huniq v₁ v₂.1 v₂.2 hadj).symm
  have hnat : Nat.card K₀ ≤ Nat.card (D.openInNeighborSet K_V) :=
    Nat.card_le_card_of_injective f hf_inj
  rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq] at hnat
  exact ⟨K₀, hF₀.2.1, hF₀.2.2, hnat⟩

private lemma bound_add_half_le_one_sub_inv [Finite V] {V₁' W : Set V} {k : ℕ} (hk : 2 ≤ k)
    (hW : W = V₁'ᶜ) {m : ℕ} (hm : 2 * m ≤ V₁'.ncard) :
    (1 - 1 / (k : ℝ)) * (W.ncard : ℝ) + (m : ℝ) ≤ (1 - 1 / (k : ℝ)) * (Nat.card V : ℝ) := by
  have hpart : V₁'.ncard + W.ncard = Nat.card V := by
    rw [hW, ← Set.ncard_union_eq disjoint_compl_right (Set.toFinite _) (Set.toFinite _),
      Set.union_compl_self, Set.ncard_univ]
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) hk
  have hk_ge : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hinv_le : 1 / (k : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hk_ge
  have hm_R : (m : ℝ) ≤ (V₁'.ncard : ℝ) / 2 := by
    have hcast : (2 : ℝ) * (m : ℝ) ≤ (V₁'.ncard : ℝ) := by exact_mod_cast hm
    linarith
  have hV₁'_nonneg : (0 : ℝ) ≤ (V₁'.ncard : ℝ) := Nat.cast_nonneg _
  have hmul_V₁' : (V₁'.ncard : ℝ) / 2 ≤ (1 - 1 / (k : ℝ)) * (V₁'.ncard : ℝ) := by
    nlinarith
  have hpartR : (V₁'.ncard : ℝ) + (W.ncard : ℝ) = (Nat.card V : ℝ) := by exact_mod_cast hpart
  rw [← hpartR, mul_add]
  linarith

private lemma ncard_biUnion_finset_le {α β : Type*} (s : Finset α)
    (f : α → Set β) : (⋃ i ∈ s, f i).ncard ≤ ∑ i ∈ s, (f i).ncard := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert has]
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left ih _)

private lemma hasSmallQuasiKernel_case_one [Finite V] {D : Digraph V} (hD : D.IsLoopless)
    {k : ℕ} (hk : 2 ≤ k) {K_V K₀ V' : Set V} (hK_ind : D.IsIndepSet K_V)
    (hK₀_sub : K₀ ⊆ K_V) (hK₀_open : D.openInNeighborSet K₀ = D.openInNeighborSet K_V)
    (hK₀_card : 2 * K₀.ncard ≤ (D.openInNeighborSet K_V ∪ K₀).ncard)
    (hV'_kp : D.IsKernelPerfectSet V')
    (hV'_sub : V' ⊆ (D.openInNeighborSet K_V ∪ K₀)ᶜ)
    (hcase : (((D.openInNeighborSet K_V ∪ K₀)ᶜ : Set V).ncard : ℝ) / (k : ℝ) ≤
      ((D.openInNeighborSet V' ∩ (K_V \ K₀)).ncard : ℝ)) :
    ∃ Q : Set V, D.IsQuasiKernel Q ∧ (Q.ncard : ℝ) ≤ (1 - 1 / (k : ℝ)) * (Nat.card V : ℝ) := by
  let V₁' : Set V := D.openInNeighborSet K_V ∪ K₀
  let W : Set V := V₁'ᶜ
  let V₀' : Set V := K_V \ K₀
  let P_W : Set W := Subtype.val ⁻¹' V'
  obtain ⟨Q_W, hQ_W, -, hQ_W_disj⟩ :=
    (hD.induce W).exists_isQuasiKernel_of_isKernelPerfectSet (hV'_kp.preimage_val W)
  let Q_W_V : Set V := Subtype.val '' Q_W
  let Q : Set V := Q_W_V ∪ (K₀ \ D.openInNeighborSet Q_W_V)
  have hQ_W_V_sub : Q_W_V ⊆ W := by rintro _ ⟨x, -, rfl⟩; exact x.2
  have hno_adj_W_K : ∀ x ∈ W, ∀ y ∈ K_V, ¬ D.Adj x y := by
    intro x hxW y hyK hxy
    by_cases hxK : x ∈ K_V
    · exact hK_ind hxK hyK hxy
    · exact hxW (.inl (mem_openInNeighborSet_iff.mpr ⟨hxK, y, hyK, hxy⟩))
  have hQ_indep : D.IsIndepSet Q := by
    intro x hx y hy hxy
    rcases hx with hxW | ⟨hxK₀, hxN⟩ <;> rcases hy with hyW | ⟨hyK₀, hyN⟩
    · obtain ⟨x', hx', rfl⟩ := hxW
      obtain ⟨y', hy', rfl⟩ := hyW
      exact hQ_W.isIndepSet hx' hy' (induce_adj.mpr hxy)
    · exact hno_adj_W_K x (hQ_W_V_sub hxW) y (hK₀_sub hyK₀) hxy
    · have hx_not : x ∉ Q_W_V := fun hxQ ↦ hQ_W_V_sub hxQ (.inr hxK₀)
      exact hxN (mem_openInNeighborSet_iff.mpr ⟨hx_not, y, hyW, hxy⟩)
    · exact hK_ind (hK₀_sub hxK₀) (hK₀_sub hyK₀) hxy
  have hQ_qk : D.IsQuasiKernel Q := by
    refine isQuasiKernel_iff_forall.mpr ⟨hQ_indep, fun u ↦ ?_⟩
    by_cases huW : u ∈ W
    · have hmem := subtype_val_mem_closedTwoStepInNeighborSet_of_induce
        (hQ_W.mem_closedTwoStepInNeighborSet ⟨u, huW⟩)
      have hmem' := D.closedTwoStepInNeighborSet_mono
        (Set.subset_union_left (t := K₀ \ D.openInNeighborSet Q_W_V)) hmem
      rwa [mem_closedTwoStepInNeighborSet_iff] at hmem'
    · have huV₁' : u ∈ D.openInNeighborSet K_V ∪ K₀ := not_not.mp huW
      rcases huV₁' with huN | huK₀
      · have huN₀ : u ∈ D.openInNeighborSet K₀ := hK₀_open ▸ huN
        obtain ⟨-, v, hvK₀, huv⟩ := mem_openInNeighborSet_iff.mp huN₀
        by_cases hvN : v ∈ D.openInNeighborSet Q_W_V
        · obtain ⟨-, q, hqW, hvq⟩ := mem_openInNeighborSet_iff.mp hvN
          exact .inr (.inr ⟨v, huv, q, .inl hqW, hvq⟩)
        · exact .inr (.inl ⟨v, .inr ⟨hvK₀, hvN⟩, huv⟩)
      · by_cases huN : u ∈ D.openInNeighborSet Q_W_V
        · obtain ⟨-, q, hqW, huq⟩ := mem_openInNeighborSet_iff.mp huN
          exact .inr (.inl ⟨q, .inl hqW, huq⟩)
        · exact .inl (.inr ⟨huK₀, huN⟩)
  let B : Set V := D.openInNeighborSet V' ∩ V₀'
  have hB_sub_W : B ⊆ W := by
    rintro x ⟨-, hxK, hxK₀⟩ (hxN | hxK₀')
    · exact (D.disjoint_openInNeighborSet K_V).notMem_of_mem_left hxK hxN
    · exact hxK₀ hxK₀'
  have hQ_W_V_sub_diff : Q_W_V ⊆ W \ B := by
    rintro _ ⟨y, hyQ, rfl⟩
    refine ⟨y.2, fun ⟨hyV', _⟩ ↦ ?_⟩
    rw [mem_openInNeighborSet_iff] at hyV'
    obtain ⟨hy_not, z, hzV', hyz⟩ := hyV'
    have hzW : z ∈ W := hV'_sub hzV'
    have hy_in_open : y ∈ (D.induce W).openInNeighborSet P_W :=
      mem_openInNeighborSet_iff.mpr ⟨hy_not, ⟨z, hzW⟩, hzV', induce_adj.mpr hyz⟩
    exact hQ_W_disj.notMem_of_mem_left hyQ hy_in_open
  have hdiff_card : (W \ B).ncard + B.ncard = W.ncard := by
    rw [← Set.ncard_union_eq disjoint_sdiff_self_left (Set.toFinite _) (Set.toFinite _),
      Set.sdiff_union_of_subset hB_sub_W]
  have hQ_W_V_le : Q_W_V.ncard ≤ W.ncard - B.ncard := by
    have h1 := Set.ncard_le_ncard hQ_W_V_sub_diff (Set.toFinite _)
    omega
  have hK₀_diff_le : (K₀ \ D.openInNeighborSet Q_W_V).ncard ≤ K₀.ncard :=
    Set.ncard_le_ncard Set.sdiff_subset (Set.toFinite _)
  have hQ_le : Q.ncard ≤ W.ncard - B.ncard + K₀.ncard :=
    (Set.ncard_union_le _ _).trans (Nat.add_le_add hQ_W_V_le hK₀_diff_le)
  have hB_le_W : B.ncard ≤ W.ncard := Set.ncard_le_ncard hB_sub_W (Set.toFinite _)
  have hQ_leR : (Q.ncard : ℝ) ≤ (W.ncard : ℝ) - (B.ncard : ℝ) + (K₀.ncard : ℝ) := by
    have hcast : (Q.ncard : ℝ) ≤ ((W.ncard - B.ncard + K₀.ncard : ℕ) : ℝ) := by
      exact_mod_cast hQ_le
    rwa [Nat.cast_add, Nat.cast_sub hB_le_W] at hcast
  have hbound : (W.ncard : ℝ) - (B.ncard : ℝ) + (K₀.ncard : ℝ) ≤
      (1 - 1 / (k : ℝ)) * (W.ncard : ℝ) + (K₀.ncard : ℝ) := by
    have hcase' : (W.ncard : ℝ) / (k : ℝ) ≤ (B.ncard : ℝ) := hcase
    have hring :
        (1 - 1 / (k : ℝ)) * (W.ncard : ℝ) = (W.ncard : ℝ) - (W.ncard : ℝ) / (k : ℝ) := by
      ring
    linarith
  exact ⟨Q, hQ_qk, hQ_leR.trans (hbound.trans (bound_add_half_le_one_sub_inv hk rfl hK₀_card))⟩

private lemma hasSmallQuasiKernel_case_two [Finite V] {D : Digraph V} (hs : D.IsSinkFree)
    {k : ℕ} [NeZero k] (hk : 2 ≤ k) {V₁ K_V K₀ : Set V} {V'_ : Fin k → Set V}
    (hV₁_out : ∀ v : V, v ∉ V₁ → ∃ w ∈ V₁, D.Adj v w)
    (hK_V_sub : K_V ⊆ V₁) (hV₁_cov : V₁ ⊆ D.closedInNeighborSet K_V)
    (hK_ind : D.IsIndepSet K_V) (hK₀_sub : K₀ ⊆ K_V)
    (hK₀_open : D.openInNeighborSet K₀ = D.openInNeighborSet K_V)
    (hK₀_card : 2 * K₀.ncard ≤ (D.openInNeighborSet K_V ∪ K₀).ncard)
    (hV'_disj : ∀ i : Fin k, i ≠ 0 → Disjoint (K_V \ K₀) (V'_ i))
    (hW_sub : (D.openInNeighborSet K_V ∪ K₀)ᶜ ⊆
      (K_V \ K₀) ∪ ⋃ (i : Fin k) (_ : i ≠ 0), V'_ i)
    (hV'_not_V₁ : ∀ i : Fin k, i ≠ 0 → Disjoint (V'_ i) V₁)
    (hcase : ∀ i : Fin k, i ≠ 0 →
      ((D.openInNeighborSet (V'_ i) ∩ (K_V \ K₀)).ncard : ℝ) ≤
        (((D.openInNeighborSet K_V ∪ K₀)ᶜ : Set V).ncard : ℝ) / (k : ℝ)) :
    ∃ Q : Set V, D.IsQuasiKernel Q ∧ (Q.ncard : ℝ) ≤ (1 - 1 / (k : ℝ)) * (Nat.card V : ℝ) := by
  let V₁' : Set V := D.openInNeighborSet K_V ∪ K₀
  let W : Set V := V₁'ᶜ
  let V₀' : Set V := K_V \ K₀
  let U₀ : Set V := ⋃ (i : Fin k) (_ : i ≠ 0), (D.openInNeighborSet (V'_ i) ∩ V₀')
  let Q : Set V := U₀ ∪ K₀
  have hQ_sub : Q ⊆ K_V := by
    rintro x (hx | hx)
    · simp only [U₀, Set.mem_iUnion, Set.mem_inter_iff] at hx
      obtain ⟨_, _, -, hxV₀⟩ := hx
      exact hxV₀.1
    · exact hK₀_sub hx
  have hQ_indep : D.IsIndepSet Q := hK_ind.mono hQ_sub
  have hQ_qk : D.IsQuasiKernel Q := by
    refine isQuasiKernel_iff_forall.mpr ⟨hQ_indep, fun u ↦ ?_⟩
    by_cases huW : u ∈ W
    · rcases hW_sub huW with huV₀ | hu_union
      · by_cases hexW : ∃ w ∈ W, D.Adj u w
        · obtain ⟨w, hwW, huw⟩ := hexW
          rcases hW_sub hwW with hwV₀ | hw_union
          · exact (hK_ind huV₀.1 hwV₀.1 huw).elim
          · simp only [Set.mem_iUnion] at hw_union
            obtain ⟨i, hi0, hwi⟩ := hw_union
            have hu_not_Vi : u ∉ V'_ i := (hV'_disj i hi0).notMem_of_mem_left huV₀
            have huU₀ : u ∈ U₀ := by
              simp only [U₀, Set.mem_iUnion, Set.mem_inter_iff]
              exact ⟨i, hi0, mem_openInNeighborSet_iff.mpr ⟨hu_not_Vi, w, hwi, huw⟩, huV₀⟩
            exact .inl (.inl huU₀)
        · push Not at hexW
          obtain ⟨w, huw⟩ := isSinkFree_iff.mp hs u
          have hwV₁' : w ∈ D.openInNeighborSet K_V ∪ K₀ := by
            by_contra hwW
            exact hexW w hwW huw
          rcases hwV₁' with hwN | hwK₀
          · have hwN₀ : w ∈ D.openInNeighborSet K₀ := hK₀_open ▸ hwN
            obtain ⟨-, v, hvK₀, hwv⟩ := mem_openInNeighborSet_iff.mp hwN₀
            exact .inr (.inr ⟨w, huw, v, .inr hvK₀, hwv⟩)
          · exact .inr (.inl ⟨w, .inr hwK₀, huw⟩)
      · simp only [Set.mem_iUnion] at hu_union
        obtain ⟨i, hi0, hui⟩ := hu_union
        have hu_not_V₁ : u ∉ V₁ := (hV'_not_V₁ i hi0).notMem_of_mem_left hui
        have hu_not_KV : u ∉ K_V := fun huK ↦ hu_not_V₁ (hK_V_sub huK)
        obtain ⟨x, hxV₁, hux⟩ := hV₁_out u hu_not_V₁
        have hx_cl : x ∈ D.closedInNeighborSet K_V := hV₁_cov hxV₁
        rw [mem_closedInNeighborSet_iff] at hx_cl
        rcases hx_cl with hxK | ⟨y, hyK, hxy⟩
        · exfalso
          exact huW (.inl (mem_openInNeighborSet_iff.mpr ⟨hu_not_KV, x, hxK, hux⟩))
        · have hx_not_K : x ∉ K_V := by
            intro hxK
            exact hK_ind hxK hyK hxy
          have hxN₀ : x ∈ D.openInNeighborSet K₀ :=
            hK₀_open ▸ mem_openInNeighborSet_iff.mpr ⟨hx_not_K, y, hyK, hxy⟩
          obtain ⟨-, v, hvK₀, hxv⟩ := mem_openInNeighborSet_iff.mp hxN₀
          exact .inr (.inr ⟨x, hux, v, .inr hvK₀, hxv⟩)
    · have huV₁' : u ∈ D.openInNeighborSet K_V ∪ K₀ := not_not.mp huW
      rcases huV₁' with huN | huK₀
      · have huN₀ : u ∈ D.openInNeighborSet K₀ := hK₀_open ▸ huN
        obtain ⟨-, v, hvK₀, huv⟩ := mem_openInNeighborSet_iff.mp huN₀
        exact .inr (.inl ⟨v, .inr hvK₀, huv⟩)
      · exact .inl (.inr huK₀)
  let s : Finset (Fin k) := Finset.univ.erase 0
  have hs_eq : U₀ = ⋃ i ∈ s, (D.openInNeighborSet (V'_ i) ∩ V₀') := by
    ext x
    simp only [U₀, s, Set.mem_iUnion, Finset.mem_erase, Finset.mem_univ, and_true, ne_eq]
  have hs_card : s.card = k - 1 := by
    have h0 : (0 : Fin k) ∈ (Finset.univ : Finset (Fin k)) := Finset.mem_univ _
    rw [Finset.card_erase_of_mem h0, Finset.card_fin]
  have hU₀_le : U₀.ncard ≤ ∑ i ∈ s, (D.openInNeighborSet (V'_ i) ∩ V₀').ncard := by
    rw [hs_eq]
    exact ncard_biUnion_finset_le s fun i ↦ D.openInNeighborSet (V'_ i) ∩ V₀'
  have hQ_le : Q.ncard ≤ (∑ i ∈ s, (D.openInNeighborSet (V'_ i) ∩ V₀').ncard) + K₀.ncard :=
    (Set.ncard_union_le U₀ K₀).trans (Nat.add_le_add_right hU₀_le K₀.ncard)
  have hsum_R : (∑ i ∈ s, ((D.openInNeighborSet (V'_ i) ∩ V₀').ncard : ℝ)) ≤
      ((k - 1 : ℕ) : ℝ) * ((W.ncard : ℝ) / (k : ℝ)) := by
    have h1 : (∑ i ∈ s, ((D.openInNeighborSet (V'_ i) ∩ V₀').ncard : ℝ)) ≤
        ∑ _i ∈ s, ((W.ncard : ℝ) / (k : ℝ)) := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      exact hcase i (Finset.mem_erase.mp hi).1
    have h2 : ∑ _i ∈ s, ((W.ncard : ℝ) / (k : ℝ)) =
        ((k - 1 : ℕ) : ℝ) * ((W.ncard : ℝ) / (k : ℝ)) := by
      rw [Finset.sum_const, nsmul_eq_mul, hs_card]
    exact h1.trans_eq h2
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) hk
  have hsub_eq :
      ((k - 1 : ℕ) : ℝ) * ((W.ncard : ℝ) / (k : ℝ)) = (1 - 1 / (k : ℝ)) * (W.ncard : ℝ) := by
    have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (le_trans (by decide : 1 ≤ 2) hk), Nat.cast_one]
    rw [hcast]
    field_simp
  have hQ_leR : (Q.ncard : ℝ) ≤ (1 - 1 / (k : ℝ)) * (W.ncard : ℝ) + (K₀.ncard : ℝ) := by
    have hcast : (Q.ncard : ℝ) ≤
        (∑ i ∈ s, ((D.openInNeighborSet (V'_ i) ∩ V₀').ncard : ℝ)) + (K₀.ncard : ℝ) := by
      exact_mod_cast hQ_le
    linarith
  exact ⟨Q, hQ_qk, hQ_leR.trans (bound_add_half_le_one_sub_inv hk rfl hK₀_card)⟩

/-- Every finite loopless digraph `D` satisfies the `(1 / max D.kernelPerfectNumber 2)`-small
quasi-kernel bound. -/
theorem IsLoopless.hasSmallQuasiKernel_inv_max_kernelPerfectNumber [Finite V] {D : Digraph V}
    (hD : D.IsLoopless) :
    D.HasSmallQuasiKernel (1 / (max D.kernelPerfectNumber 2 : ℝ)) := by
  by_cases hem : IsEmpty V
  · exact hasSmallQuasiKernel_of_isEmpty D _
  · intro hs
    let k : ℕ := max D.kernelPerfectNumber 2
    have hk : 2 ≤ k := le_max_right D.kernelPerfectNumber 2
    have : NeZero k := ⟨by omega⟩
    have hcol : D.KernelPerfectColorable k :=
      (kernelPerfectNumber_le_iff_kernelPerfectColorable hD).mp
        (le_max_left D.kernelPerfectNumber 2)
    obtain ⟨P, -, hP_cov, hP_kp⟩ := kernelPerfectColorable_iff_exists_partition.mp hcol
    obtain ⟨V₁, hP₀_V₁, hV₁_kp, hV₁_out⟩ :=
      exists_maximal_isKernelPerfectSet_superset hD (P 0) (hP_kp 0)
    obtain ⟨K, hK⟩ := hV₁_kp.exists_isKernelSet
    let K_V : Set V := Subtype.val '' K
    have hK_ind : D.IsIndepSet K_V := IsIndepSet.induce_iff.mp hK.isIndepSet
    have hK_V_sub : K_V ⊆ V₁ := by rintro _ ⟨x, -, rfl⟩; exact x.2
    have hV₁_cov : V₁ ⊆ D.closedInNeighborSet K_V := fun v hv ↦ by
      rw [mem_closedInNeighborSet_iff]
      rcases (isKernelSet_iff_forall.mp hK).2 ⟨v, hv⟩ with hvK | ⟨w, hwK, hvw⟩
      · exact .inl ⟨⟨v, hv⟩, hvK, rfl⟩
      · exact .inr ⟨w.1, ⟨w, hwK, rfl⟩, induce_adj.mp hvw⟩
    obtain ⟨K₀, hK₀_sub, hK₀_open, hK₀_le⟩ := exists_minimal_openInNeighborSet_subset hK_ind
    let V₁' : Set V := D.openInNeighborSet K_V ∪ K₀
    let W : Set V := V₁'ᶜ
    let V₀' : Set V := K_V \ K₀
    let V'_ : Fin k → Set V := fun i ↦ (P i \ V₁) \ D.openInNeighborSet K_V
    have hK₀_card : 2 * K₀.ncard ≤ V₁'.ncard := by
      have hdisj : Disjoint (D.openInNeighborSet K_V) K₀ :=
        (D.disjoint_openInNeighborSet K_V).symm.mono_right hK₀_sub
      rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)]
      omega
    have hV'_sub_W : ∀ i : Fin k, i ≠ 0 → V'_ i ⊆ W := by
      rintro i _ x ⟨⟨-, hxV₁⟩, hxN⟩ (hxN' | hxK₀)
      · exact hxN hxN'
      · exact hxV₁ (hK_V_sub (hK₀_sub hxK₀))
    have hk_eq : (k : ℝ) = max (D.kernelPerfectNumber : ℝ) 2 := by
      dsimp [k]; push_cast; rfl
    by_cases hcase : ∃ i : Fin k, i ≠ 0 ∧
        (W.ncard : ℝ) / (k : ℝ) ≤ ((D.openInNeighborSet (V'_ i) ∩ V₀').ncard : ℝ)
    · obtain ⟨i, hi0, hi_bound⟩ := hcase
      have hV'_kp : D.IsKernelPerfectSet (V'_ i) :=
        (hP_kp i).mono (Set.sdiff_subset.trans Set.sdiff_subset)
      simpa [hk_eq] using hasSmallQuasiKernel_case_one hD hk hK_ind hK₀_sub hK₀_open hK₀_card
        hV'_kp (hV'_sub_W i hi0) hi_bound
    · push Not at hcase
      have hV'_disj : ∀ i : Fin k, i ≠ 0 → Disjoint V₀' (V'_ i) := fun i _ ↦
        Set.disjoint_left.mpr fun x hxV₀ hxVi ↦ hxVi.1.2 (hK_V_sub hxV₀.1)
      have hV'_not_V₁ : ∀ i : Fin k, i ≠ 0 → Disjoint (V'_ i) V₁ := fun i _ ↦
        Set.disjoint_left.mpr fun _ hxVi hxV₁ ↦ hxVi.1.2 hxV₁
      have hW_sub : W ⊆ V₀' ∪ ⋃ (i : Fin k) (_ : i ≠ 0), V'_ i := by
        intro x hxW
        by_cases hxK : x ∈ K_V
        · exact .inl ⟨hxK, fun hxK₀ ↦ hxW (.inr hxK₀)⟩
        · have hxN : x ∉ D.openInNeighborSet K_V := fun hxN ↦ hxW (.inl hxN)
          have hx_not_V₁ : x ∉ V₁ := fun hxV₁ ↦ by
            rcases mem_closedInNeighborSet_iff.mp (hV₁_cov hxV₁) with hxK' | ⟨y, hyK, hxy⟩
            · exact hxK hxK'
            · exact hxN (mem_openInNeighborSet_iff.mpr ⟨hxK, y, hyK, hxy⟩)
          obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hP_cov ▸ Set.mem_univ x)
          have hi0 : i ≠ 0 := by
            rintro rfl
            exact hx_not_V₁ (hP₀_V₁ hi)
          exact .inr (Set.mem_iUnion.mpr
            ⟨i, Set.mem_iUnion.mpr ⟨hi0, ⟨⟨hi, hx_not_V₁⟩, hxN⟩⟩⟩)
      simpa [hk_eq] using hasSmallQuasiKernel_case_two hs hk hV₁_out hK_V_sub hV₁_cov hK_ind
        hK₀_sub hK₀_open hK₀_card hV'_disj hW_sub hV'_not_V₁ fun i hi0 ↦ (hcase i hi0).le

/-- Combined kernel-perfect quasi-kernel bounds for every finite loopless digraph `D`:
all three bounds (`HasSmallQuasiKernel`, `HasSourceSmallQuasiKernel`, and
`HasLargeQuasiKernel`) hold at `α = 1 / max D.kernelPerfectNumber 2`. -/
theorem IsLoopless.quasiKernelBounds_of_kernelPerfectNumber [Finite V] {D : Digraph V}
    (hD : D.IsLoopless) :
    let k := max D.kernelPerfectNumber 2
    D.HasSmallQuasiKernel (1 / (k : ℝ)) ∧
      D.HasSourceSmallQuasiKernel (1 / (k : ℝ)) ∧
      D.HasLargeQuasiKernel (1 / (k : ℝ)) := by
  dsimp only
  have hk_eq : ((max D.kernelPerfectNumber 2 : ℕ) : ℝ) = max (D.kernelPerfectNumber : ℝ) 2 := by
    push_cast; rfl
  rw [hk_eq]
  exact ⟨IsLoopless.hasSmallQuasiKernel_inv_max_kernelPerfectNumber hD,
    IsLoopless.hasSourceSmallQuasiKernel_inv_max_kernelPerfectNumber hD,
    IsLoopless.hasLargeQuasiKernel_inv_max_kernelPerfectNumber hD⟩

end KernelPerfectBounds

/-! ### 3. Dichromatic and Chromatic Corollaries and `kp ≤ 2` / `kp = 1` Remarks -/

section CorollariesAndRemarks
variable {V : Type*}

private lemma quasiKernelBounds_of_kernelPerfectNumber_le [Finite V] {D : Digraph V}
    (hD : D.IsLoopless) {k : ℕ} (hk : 2 ≤ k) (hkp : D.kernelPerfectNumber ≤ k) :
    D.HasSmallQuasiKernel (1 / (k : ℝ)) ∧
      D.HasSourceSmallQuasiKernel (1 / (k : ℝ)) ∧
      D.HasLargeQuasiKernel (1 / (k : ℝ)) := by
  have hmax : max D.kernelPerfectNumber 2 ≤ k := max_le hkp hk
  have hpos : (0 : ℝ) < ((max D.kernelPerfectNumber 2 : ℕ) : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) (le_max_right D.kernelPerfectNumber 2)
  have hmaxR : ((max D.kernelPerfectNumber 2 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hmax
  have hmono : 1 / (k : ℝ) ≤ 1 / ((max D.kernelPerfectNumber 2 : ℕ) : ℝ) :=
    one_div_le_one_div_of_le hpos hmaxR
  have hbounds := IsLoopless.quasiKernelBounds_of_kernelPerfectNumber hD
  dsimp only at hbounds
  exact ⟨hbounds.1.mono hmono, hbounds.2.1.mono hmono, hbounds.2.2.mono hmono⟩

/-- If a finite loopless digraph `D` has dichromatic number `D.chromaticNumber ≤ k` (`2 ≤ k`),
then `HasSmallQuasiKernel (1 / k)`, `HasSourceSmallQuasiKernel (1 / k)`, and
`HasLargeQuasiKernel (1 / k)` all hold for `D`. -/
theorem IsLoopless.quasiKernelBounds_of_chromaticNumber_le [Finite V] {D : Digraph V}
    (hD : D.IsLoopless) {k : ℕ} (hk : 2 ≤ k) (hχ : D.chromaticNumber ≤ k) :
    D.HasSmallQuasiKernel (1 / (k : ℝ)) ∧
      D.HasSourceSmallQuasiKernel (1 / (k : ℝ)) ∧
      D.HasLargeQuasiKernel (1 / (k : ℝ)) :=
  quasiKernelBounds_of_kernelPerfectNumber_le hD hk
    ((kernelPerfectNumber_le_chromaticNumber hD).trans hχ)

/-- If a finite loopless digraph `D` has independent chromatic number
`D.indepChromaticNumber ≤ 2 * k` (`2 ≤ k`), then `HasSmallQuasiKernel (1 / k)`,
`HasSourceSmallQuasiKernel (1 / k)`, and `HasLargeQuasiKernel (1 / k)` all hold for `D`. -/
theorem IsLoopless.quasiKernelBounds_of_indepChromaticNumber_le_two_mul [Finite V] {D : Digraph V}
    (hD : D.IsLoopless) {k : ℕ} (hk : 2 ≤ k) (hχ : D.indepChromaticNumber ≤ 2 * k) :
    D.HasSmallQuasiKernel (1 / (k : ℝ)) ∧
      D.HasSourceSmallQuasiKernel (1 / (k : ℝ)) ∧
      D.HasLargeQuasiKernel (1 / (k : ℝ)) := by
  have h2kp := two_mul_kernelPerfectNumber_le_indepChromaticNumber_add_one hD
  exact quasiKernelBounds_of_kernelPerfectNumber_le hD hk (by omega)

/-- If a finite loopless digraph `D` has underlying inclusive simple-graph chromatic number
`D.toSimpleGraphInclusive.chromaticNumber ≤ ((2 * k : ℕ) : ℕ∞)` (`2 ≤ k`), then
`HasSmallQuasiKernel (1 / k)`, `HasSourceSmallQuasiKernel (1 / k)`, and
`HasLargeQuasiKernel (1 / k)` all hold for `D`. -/
theorem IsLoopless.quasiKernelBounds_of_toSimpleGraphInclusive_chromaticNumber_le_two_mul
    [Finite V] {D : Digraph V} (hD : D.IsLoopless) {k : ℕ} (hk : 2 ≤ k)
    (hχ : D.toSimpleGraphInclusive.chromaticNumber ≤ ((2 * k : ℕ) : ℕ∞)) :
    D.HasSmallQuasiKernel (1 / (k : ℝ)) ∧
      D.HasSourceSmallQuasiKernel (1 / (k : ℝ)) ∧
      D.HasLargeQuasiKernel (1 / (k : ℝ)) := by
  have hle_e : (D.indepChromaticNumber : ℕ∞) ≤ ((2 * k : ℕ) : ℕ∞) := by
    rw [natCast_indepChromaticNumber_eq_eindepChromaticNumber hD,
      hD.eindepChromaticNumber_eq_chromaticNumber]
    exact hχ
  exact IsLoopless.quasiKernelBounds_of_indepChromaticNumber_le_two_mul hD hk (Nat.cast_le.mp hle_e)

/-- Every finite loopless digraph with `D.kernelPerfectNumber ≤ 2` satisfies
`D.HasSmallQuasiKernel (1 / 2)`. -/
theorem IsLoopless.hasSmallQuasiKernel_half_of_kernelPerfectNumber_le_two [Finite V] {D : Digraph V}
    (hD : D.IsLoopless) (hkp : D.kernelPerfectNumber ≤ 2) :
    D.HasSmallQuasiKernel (1 / 2) := by
  have hmax : max (D.kernelPerfectNumber : ℝ) 2 = 2 := max_eq_right (by exact_mod_cast hkp)
  have h := IsLoopless.hasSmallQuasiKernel_inv_max_kernelPerfectNumber hD
  simpa [hmax] using h

/-- Every finite loopless digraph with `D.kernelPerfectNumber = 1` satisfies both
`D.HasSourceSmallQuasiKernel 1` and `D.HasLargeQuasiKernel 1`. -/
theorem IsLoopless.hasSourceSmall_and_hasLarge_one_of_kernelPerfectNumber_eq_one [Finite V]
    {D : Digraph V} (hD : D.IsLoopless) (hkp : D.kernelPerfectNumber = 1) :
    D.HasSourceSmallQuasiKernel 1 ∧ D.HasLargeQuasiKernel 1 := by
  have hcol : D.KernelPerfectColorable 1 :=
    (kernelPerfectNumber_le_iff_kernelPerfectColorable hD).mp hkp.le
  have hkp' : D.IsKernelPerfect := kernelPerfectColorable_one_iff.mp hcol
  exact ⟨hkp'.hasSourceSmallQuasiKernel_one, hkp'.hasLargeQuasiKernel_one⟩

/-- Sharpness witness for `kp(D) = 1`: `fourCycleFinFour` is loopless, sink-free, and satisfies
`fourCycleFinFour.kernelPerfectNumber = 1`, yet fails both `HasSmallQuasiKernel 1` and
`HasSharpLargeQuasiKernel 1`. -/
theorem fourCycleFinFour_kernelPerfectNumber_one_failures :
    fourCycleFinFour.IsLoopless ∧
      fourCycleFinFour.IsSinkFree ∧
      fourCycleFinFour.kernelPerfectNumber = 1 ∧
      ¬ fourCycleFinFour.HasSmallQuasiKernel 1 ∧
      ¬ fourCycleFinFour.HasSharpLargeQuasiKernel 1 :=
  ⟨isLoopless_fourCycleFinFour, isSinkFree_fourCycleFinFour,
    kernelPerfectNumber_eq_one_iff.mpr ⟨isKernelPerfect_fourCycleFinFour, inferInstance⟩,
    not_hasSmallQuasiKernel_fourCycleFinFour_one,
    not_hasSharpLargeQuasiKernel_fourCycleFinFour_one⟩

end CorollariesAndRemarks

/-! ### 4. Open Questions and Iterated `C₃`-Blowup Observation -/

section QuestionsAndIteratedBlowup

/-- Open question: does every finite loopless digraph `D` satisfy the sharp large quasi-kernel
bound at `1 / max D.kernelPerfectNumber 2`? -/
def SharpLargeKernelPerfectQuestion : Prop :=
  ∀ (n : ℕ) (D : Digraph (Fin n)), D.IsLoopless →
    D.HasSharpLargeQuasiKernel (1 / (max D.kernelPerfectNumber 2 : ℝ))

/-- Definitional unfolding of `SharpLargeKernelPerfectQuestion`. -/
lemma sharpLargeKernelPerfectQuestion_def :
    SharpLargeKernelPerfectQuestion =
      (∀ (n : ℕ) (D : Digraph (Fin n)), D.IsLoopless →
        D.HasSharpLargeQuasiKernel (1 / (max D.kernelPerfectNumber 2 : ℝ))) := rfl

/-- Characterization of `SharpLargeKernelPerfectQuestion`. -/
theorem sharpLargeKernelPerfectQuestion_iff :
    SharpLargeKernelPerfectQuestion ↔
      ∀ (n : ℕ) (D : Digraph (Fin n)), D.IsLoopless →
        D.HasSharpLargeQuasiKernel (1 / (max D.kernelPerfectNumber 2 : ℝ)) := .rfl

/-- Spiro's Large Quasi-Kernel Conjecture implies `SharpLargeKernelPerfectQuestion` (so a negative
answer to the latter would refute the former). -/
theorem largeQuasiKernelConjecture_imp_sharpLargeKernelPerfectQuestion :
    LargeQuasiKernelConjecture → SharpLargeKernelPerfectQuestion := by
  intro h n D hD
  have hsharp : SharpLargeQuasiKernelConjectureAt (1 / 2) :=
    largeQuasiKernelConjecture_iff_sharpLargeQuasiKernelConjectureAt_half.mp h
  have hmax : (2 : ℝ) ≤ (max D.kernelPerfectNumber 2 : ℝ) := by
    exact_mod_cast le_max_right D.kernelPerfectNumber 2
  have hmono : 1 / (max D.kernelPerfectNumber 2 : ℝ) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) hmax
  exact (hsharp n D hD).mono hmono

/-- The Erdős–Székely Small Quasi-Kernel Conjecture implies `SharpLargeKernelPerfectQuestion`
(so a negative answer to the latter would refute the former). -/
theorem smallQuasiKernelConjecture_imp_sharpLargeKernelPerfectQuestion :
    SmallQuasiKernelConjecture → SharpLargeKernelPerfectQuestion := by
  intro h
  have hlarge : LargeQuasiKernelConjecture :=
    (largeQuasiKernelConjecture_iff).mpr
      (smallQuasiKernelConjectureAt_imp_largeQuasiKernelConjectureAt (1 / 2)
        (smallQuasiKernelConjecture_iff.mp h))
  exact largeQuasiKernelConjecture_imp_sharpLargeKernelPerfectQuestion hlarge

/-- Open question: can the kernel-perfect number of finite loopless digraphs grow linearly in the
number of vertices `n`? -/
def LinearKernelPerfectNumberQuestion : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ∃ D : Digraph (Fin n),
    D.IsLoopless ∧ c * (n : ℝ) ≤ (D.kernelPerfectNumber : ℝ)

/-- Definitional unfolding of `LinearKernelPerfectNumberQuestion`. -/
lemma linearKernelPerfectNumberQuestion_def :
    LinearKernelPerfectNumberQuestion =
      (∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ∃ D : Digraph (Fin n),
        D.IsLoopless ∧ c * (n : ℝ) ≤ (D.kernelPerfectNumber : ℝ)) := rfl

/-- Characterization of `LinearKernelPerfectNumberQuestion`. -/
theorem linearKernelPerfectNumberQuestion_iff :
    LinearKernelPerfectNumberQuestion ↔
      ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ∃ D : Digraph (Fin n),
        D.IsLoopless ∧ c * (n : ℝ) ≤ (D.kernelPerfectNumber : ℝ) := .rfl

/-- The `k`-fold iterated `C₃`-blowup `iterCycThreeBlowup k` has `3 ^ k` vertices. -/
theorem card_iterCycThreeBlowup (k : ℕ) : Nat.card (Fin k → Fin 3) = 3 ^ k := by
  rw [Nat.card_fun, Nat.card_fin, Nat.card_fin]

/-- Exact ceiling recurrence for the kernel-perfect number of `iterCycThreeBlowup (k + 1)`. -/
theorem kernelPerfectNumber_iterCycThreeBlowup_succ_ceil (k : ℕ) :
    ((iterCycThreeBlowup (k + 1)).kernelPerfectNumber : ℤ) =
      Int.ceil ((3 / 2 : ℝ) * ((iterCycThreeBlowup k).kernelPerfectNumber : ℝ)) := by
  let m : ℕ := (iterCycThreeBlowup k).kernelPerfectNumber
  let q : ℕ := (3 * m + 1) / 2
  have hq : (iterCycThreeBlowup (k + 1)).kernelPerfectNumber = q :=
    kernelPerfectNumber_iterCycThreeBlowup_succ k
  have h1 : 3 * m ≤ 2 * q := by dsimp [q]; omega
  have h2 : 2 * q ≤ 3 * m + 1 := by dsimp [q]; omega
  have h1R : (3 : ℝ) * (m : ℝ) ≤ 2 * (q : ℝ) := by exact_mod_cast h1
  have h2R : 2 * (q : ℝ) ≤ (3 : ℝ) * (m : ℝ) + 1 := by exact_mod_cast h2
  rw [hq]
  symm
  rw [Int.ceil_eq_iff]
  push_cast
  exact ⟨by linarith, by linarith⟩

private lemma rpow_log_card_iterCycThreeBlowup (k : ℕ) :
    (Nat.card (Fin k → Fin 3) : ℝ) ^ (Real.log (3 / 2) / Real.log 3) = (3 / 2 : ℝ) ^ k := by
  rw [card_iterCycThreeBlowup k, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (3 : ℝ) k,
    ← Real.rpow_mul (by norm_num), mul_comm (k : ℝ), Real.rpow_mul (by norm_num),
    Real.rpow_natCast]
  congr 1
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3),
    mul_div_cancel₀ _ (Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num)),
    Real.exp_log (by norm_num)]

/-- Exponential lower bound on `(iterCycThreeBlowup k).kernelPerfectNumber` in terms of its
vertex count `n = 3 ^ k`: `n ^ (log (3 / 2) / log 3) ≤ kp(C₃^{\odot k})`. -/
theorem pow_log_le_kernelPerfectNumber_iterCycThreeBlowup (k : ℕ) :
    (Nat.card (Fin k → Fin 3) : ℝ) ^ (Real.log (3 / 2) / Real.log 3) ≤
      ((iterCycThreeBlowup k).kernelPerfectNumber : ℝ) := by
  rw [rpow_log_card_iterCycThreeBlowup]
  exact pow_three_div_two_le_kernelPerfectNumber_iterCycThreeBlowup k

/-- Exponential upper bound on `(iterCycThreeBlowup k).kernelPerfectNumber` in terms of its
vertex count `n = 3 ^ k`: `kp(C₃^{\odot k}) ≤ 2 * n ^ (log (3 / 2) / log 3)`. -/
theorem kernelPerfectNumber_iterCycThreeBlowup_le_two_mul_pow_log (k : ℕ) :
    ((iterCycThreeBlowup k).kernelPerfectNumber : ℝ) ≤
      2 * (Nat.card (Fin k → Fin 3) : ℝ) ^ (Real.log (3 / 2) / Real.log 3) := by
  rw [rpow_log_card_iterCycThreeBlowup]
  exact kernelPerfectNumber_iterCycThreeBlowup_le k

end QuestionsAndIteratedBlowup

end Papers.arxiv_2406_04887
