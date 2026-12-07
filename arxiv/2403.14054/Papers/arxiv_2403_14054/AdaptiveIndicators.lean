module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Santiago Badia, Wei Li, Alberto F. Martín,
   "Adaptive Finite Element Interpolated Neural Networks", arXiv:2403.14054 (v2),
   https://arxiv.org/abs/2403.14054v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.AdaptiveMarking
public import PaperLib.NumericalAnalysis.NeuralNetwork.PhysicsInformed
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Papers.arxiv_2403_14054.NeuralSpaces

/-!
# Adaptive FEINN Marking Loop, Gradient-Conforming Poisson Model, and Error Indicators

This module formalizes Sections 2.5–2.7, Section 4.1, and the global $L^2(\Omega)$ and
$H^1(\Omega)$ error norms and elementwise partition identities of Section 5 of Badia, Li, and
Martín (`arXiv:2403.14054v2`), covering the four-stage `TRAIN → ESTIMATE → MARK → ADAPT` loop,
top/bottom quantile marking and its Dörfler bulk-marking guarantee, the forest-of-octrees
`1 : 2^d` split/collapse leaf-cardinality law, the stage-coupled Algorithm 1 trajectory invariants,
the gradient-conforming Poisson weak formulation on `gradient` and linearised test-space DOF
identity, the Kelly normal-derivative jump, Euclidean `Laplacian.laplacian` neural network, and
exact $L^2$ error indicators, smooth `Real.tanh` network realizations, and global $L^2(\Omega)$ and
$H^1(\Omega)$ error decompositions.

## Main declarations

- `Papers.arxiv_2403_14054.afeinnTrainStage`, `Papers.arxiv_2403_14054.afeinnEstimateStage`,
  `Papers.arxiv_2403_14054.afeinnMarkStage`, `Papers.arxiv_2403_14054.afeinnAdaptStage`,
  `Papers.arxiv_2403_14054.afeinnStage_cycle`, `Papers.arxiv_2403_14054.afeinnLoop`:
  canonical `FiniteElement.AFEMStage` loop identification and bounded adaptive FEINN runner.
- `Papers.arxiv_2403_14054.IsTopBottomMarked`,
  `Papers.arxiv_2403_14054.exists_isTopBottomMarked`,
  `Papers.arxiv_2403_14054.isDorflerMarked_of_topMarked`,
  `Papers.arxiv_2403_14054.IsOctreeAdaptStep`,
  `Papers.arxiv_2403_14054.IsAFEINNStep`,
  `Papers.arxiv_2403_14054.afeinnEstimateMarkAdapt`,
  `Papers.arxiv_2403_14054.afeinnLoop_octree_dorfler_invariants`: quantile marking,
  cardinality-fraction Dörfler bound, `1 : 2^d` forest-of-octrees adaptation law, stage-coupled
  `TRAIN → ESTIMATE → MARK → ADAPT` wiring, and loop trajectory invariants.
- `Papers.arxiv_2403_14054.poissonGradForm`, `Papers.arxiv_2403_14054.poissonLoad`,
  `Papers.arxiv_2403_14054.lagrangeGridTotalDofs`,
  `Papers.arxiv_2403_14054.lagrangeGridInteriorDofs`: Poisson weak operators on `gradient` and
  trial/test DOF identities under `1 : k_U^d` subdivision.
- `Papers.arxiv_2403_14054.normalDerivJump`, `Papers.arxiv_2403_14054.kellyIndicator`,
  `Papers.arxiv_2403_14054.kellyIndicator_add_lifting_ae_zero`,
  `Papers.arxiv_2403_14054.networkIndicator`,
  `Papers.arxiv_2403_14054.contDiff_evalHiddenLast_tanh`,
  `Papers.arxiv_2403_14054.afeinnLoop_networkIndicator_invariants`,
  `Papers.arxiv_2403_14054.realIndicator`, `Papers.arxiv_2403_14054.h1ErrorNorm`,
  `Papers.arxiv_2403_14054.realIndicator_le_h1ErrorNorm`,
  `Papers.arxiv_2403_14054.sum_realIndicator_sq_eq_setIntegral_biUnion`,
  `Papers.arxiv_2403_14054.sum_h1ErrorNorm_sq_eq_setIntegral_biUnion`: elementwise error
  indicators, Dirichlet-lifting jump invariance, smooth `Real.tanh` realizations, and global $L^2$
  and $H^1$ error decompositions.

## Source correspondence

- `method.tex` (`arXiv:2403.14054v2`):
  `\label{subsec:method-afeinn}`, Section 2.6 (`method.tex:140-151`), `\label{eq:nn_error}`.
- `implmt.tex`: Section 4.1.
- `numexp.tex`: Section 5 (`\label{sec:experiments}`,
  `numexp.tex:24-36`).

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2403_14054

open MeasureTheory
open scoped InnerProductSpace

/-! ### 1. `h`-Adaptive FEINN Marking, Octrees, and Loop (`subsec:method-afeinn`, `alg:afeinn`) -/

section AdaptiveLoop

/-- `TRAIN` stage of the `h`-adaptive FEINN loop on `FiniteElement.AFEMStage`. -/
abbrev afeinnTrainStage : FiniteElement.AFEMStage := .solve
/-- `ESTIMATE` stage of the `h`-adaptive FEINN loop. -/
abbrev afeinnEstimateStage : FiniteElement.AFEMStage := .estimate
/-- `MARK` stage of the `h`-adaptive FEINN loop. -/
abbrev afeinnMarkStage : FiniteElement.AFEMStage := .mark
/-- `ADAPT` stage of the `h`-adaptive FEINN loop. -/
abbrev afeinnAdaptStage : FiniteElement.AFEMStage := .refine

/-- Cyclic `TRAIN → ESTIMATE → MARK → ADAPT → TRAIN` transition law under
`FiniteElement.afemNextStage`. -/
theorem afeinnStage_cycle :
    FiniteElement.afemNextStage afeinnTrainStage = afeinnEstimateStage ∧
      FiniteElement.afemNextStage afeinnEstimateStage = afeinnMarkStage ∧
      FiniteElement.afemNextStage afeinnMarkStage = afeinnAdaptStage ∧
      FiniteElement.afemNextStage afeinnAdaptStage = afeinnTrainStage :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Four consecutive `FiniteElement.afemNextStage` transitions complete one full
`TRAIN → ESTIMATE → MARK → ADAPT` cycle. -/
theorem afeinnStage_iterate_four (s : FiniteElement.AFEMStage) :
    FiniteElement.afemNextStage^[4] s = s :=
  FiniteElement.afemNextStage_iterate_four s

/-- Simultaneous top/bottom quantile marking on a finite partition `T`: `M_r, M_c ⊆ T` are disjoint,
every `K ∈ M_r` dominates `T \ M_r` under `ζ`, and every `K ∈ M_c` is dominated by `T \ M_c`. -/
def IsTopBottomMarked {α : Type*} [DecidableEq α] (T M_r M_c : Finset α) (ζ : α → ℝ) : Prop :=
  M_r ⊆ T ∧ M_c ⊆ T ∧ Disjoint M_r M_c ∧
    (∀ K ∈ M_r, ∀ K' ∈ T \ M_r, ζ K' ≤ ζ K) ∧ (∀ K ∈ M_c, ∀ K' ∈ T \ M_c, ζ K ≤ ζ K')

lemma isTopBottomMarked_def {α : Type*} [DecidableEq α] (T M_r M_c : Finset α) (ζ : α → ℝ) :
    IsTopBottomMarked T M_r M_c ζ = (M_r ⊆ T ∧ M_c ⊆ T ∧ Disjoint M_r M_c ∧
      (∀ K ∈ M_r, ∀ K' ∈ T \ M_r, ζ K' ≤ ζ K) ∧ (∀ K ∈ M_c, ∀ K' ∈ T \ M_c, ζ K ≤ ζ K')) := by rfl

@[simp] lemma isTopBottomMarked_iff {α : Type*} [DecidableEq α] {T M_r M_c : Finset α} {ζ : α → ℝ} :
    IsTopBottomMarked T M_r M_c ζ ↔ M_r ⊆ T ∧ M_c ⊆ T ∧ Disjoint M_r M_c ∧
      (∀ K ∈ M_r, ∀ K' ∈ T \ M_r, ζ K' ≤ ζ K) ∧ (∀ K ∈ M_c, ∀ K' ∈ T \ M_c, ζ K ≤ ζ K') := by rfl

private lemma exists_topMarked_of_le_card {α : Type*} [DecidableEq α] (f : α → ℝ) :
    ∀ (k : ℕ) (S : Finset α), k ≤ S.card →
      ∃ M : Finset α, M ⊆ S ∧ M.card = k ∧ ∀ K ∈ M, ∀ K' ∈ S \ M, f K' ≤ f K
  | 0, S, _ =>
    ⟨∅, Finset.empty_subset S, Finset.card_empty, fun _ hK ↦ (Finset.notMem_empty _ hK).elim⟩
  | k + 1, S, hk => by
    obtain ⟨x, hxS, hmax⟩ := Finset.exists_max_image S f (Finset.card_pos.mp (by omega))
    have hk' : k ≤ (S.erase x).card := by rw [Finset.card_erase_of_mem hxS]; omega
    obtain ⟨M', hM'sub, hM'card, hM'top⟩ := exists_topMarked_of_le_card f k (S.erase x) hk'
    have hxM' : x ∉ M' := fun hx ↦ (Finset.mem_erase.mp (hM'sub hx)).1 rfl
    refine ⟨insert x M', Finset.insert_subset hxS (hM'sub.trans (Finset.erase_subset x S)),
      by rw [Finset.card_insert_of_notMem hxM', hM'card], fun K hK K' hK' ↦ ?_⟩
    rw [Finset.mem_sdiff, Finset.mem_insert, not_or] at hK'
    rcases Finset.mem_insert.mp hK with rfl | hKM'
    · exact hmax K' hK'.1
    · exact hM'top K hKM' K'
        (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hK'.2.1, hK'.1⟩, hK'.2.2⟩)

/-- For any finite partition `T`, indicator `ζ : α → ℝ`, and target counts `k_r + k_c ≤ T.card`,
there exist `M_r, M_c ⊆ T` of cardinalities `k_r` and `k_c` satisfying
`IsTopBottomMarked T M_r M_c ζ`. -/
theorem exists_isTopBottomMarked {α : Type*} [DecidableEq α] (T : Finset α) (ζ : α → ℝ)
    {k_r k_c : ℕ} (hk : k_r + k_c ≤ T.card) :
    ∃ M_r M_c : Finset α, M_r.card = k_r ∧ M_c.card = k_c ∧ IsTopBottomMarked T M_r M_c ζ := by
  obtain ⟨M_r, hMr_sub, hMr_card, hMr_top⟩ := exists_topMarked_of_le_card ζ k_r T (by omega)
  have hkc : k_c ≤ (T \ M_r).card := by rw [Finset.card_sdiff_of_subset hMr_sub, hMr_card]; omega
  obtain ⟨M_c, hMc_sub, hMc_card, hMc_bot⟩ :=
    exists_topMarked_of_le_card (fun K ↦ -ζ K) k_c (T \ M_r) hkc
  refine ⟨M_r, M_c, hMr_card, hMc_card, hMr_sub, hMc_sub.trans Finset.sdiff_subset,
    Finset.disjoint_left.mpr fun K hKr hKc ↦ (Finset.mem_sdiff.mp (hMc_sub hKc)).2 hKr,
    hMr_top, fun K hKc K' hK' ↦ ?_⟩
  rw [Finset.mem_sdiff] at hK'
  by_cases hK'r : K' ∈ M_r
  · exact hMr_top K' hK'r K (hMc_sub hKc)
  · linarith [hMc_bot K hKc K'
      (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hK'.1, hK'r⟩, hK'.2⟩)]

/-- Quantile-ratio existence: for `0 ≤ δ_r`, `0 ≤ δ_c`, and `δ_r + δ_c ≤ 1`, counts
`⌊δ_r * T.card⌋₊` and `⌊δ_c * T.card⌋₊` admit `IsTopBottomMarked`. -/
theorem exists_isTopBottomMarked_floor {α : Type*} [DecidableEq α] (T : Finset α) (ζ : α → ℝ)
    {δ_r δ_c : ℝ} (hδr : 0 ≤ δ_r) (hδc : 0 ≤ δ_c) (hsum : δ_r + δ_c ≤ 1) :
    ∃ M_r M_c : Finset α, M_r.card = ⌊δ_r * (T.card : ℝ)⌋₊ ∧
      M_c.card = ⌊δ_c * (T.card : ℝ)⌋₊ ∧ IsTopBottomMarked T M_r M_c ζ := by
  apply exists_isTopBottomMarked T ζ
  have hr := Nat.floor_le (mul_nonneg hδr (Nat.cast_nonneg T.card))
  have hc := Nat.floor_le (mul_nonneg hδc (Nat.cast_nonneg T.card))
  have hcast : ((⌊δ_r * (T.card : ℝ)⌋₊ + ⌊δ_c * (T.card : ℝ)⌋₊ : ℕ) : ℝ) ≤ (T.card : ℝ) := by
    push_cast
    calc (⌊δ_r * (T.card : ℝ)⌋₊ : ℝ) + (⌊δ_c * (T.card : ℝ)⌋₊ : ℝ)
        ≤ (δ_r + δ_c) * (T.card : ℝ) := by linarith
      _ ≤ 1 * (T.card : ℝ) := mul_le_mul_of_nonneg_right hsum (Nat.cast_nonneg T.card)
      _ = (T.card : ℝ) := one_mul _
  exact Nat.cast_le.mp hcast

/-- Selecting any top-quantile subset `M_r ⊆ T` of nonnegative indicators `ζ` guarantees Dörfler
bulk marking with bulk parameter `M_r.card / T.card`. -/
theorem isDorflerMarked_of_topMarked {α : Type*} [DecidableEq α] {T M_r : Finset α} {ζ : α → ℝ}
    (hsub : M_r ⊆ T) (hnonneg : ∀ K ∈ T, 0 ≤ ζ K)
    (htop : ∀ K ∈ M_r, ∀ K' ∈ T \ M_r, ζ K' ≤ ζ K) :
    FiniteElement.IsDorflerMarked T M_r ζ ((M_r.card : ℝ) / (T.card : ℝ)) := by
  rw [FiniteElement.isDorflerMarked_iff]
  refine ⟨hsub, ?_⟩
  by_cases hT : T.Nonempty
  · have hTpos : (0 : ℝ) < (T.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hT)
    have hinner : ∀ K ∈ M_r,
        ∑ K' ∈ T \ M_r, (ζ K') ^ 2 ≤ ((T \ M_r).card : ℝ) * (ζ K) ^ 2 := fun K hK ↦ by
      calc ∑ K' ∈ T \ M_r, (ζ K') ^ 2
          ≤ ∑ _ ∈ T \ M_r, (ζ K) ^ 2 := Finset.sum_le_sum fun K' hK' ↦
              pow_le_pow_left₀ (hnonneg K' (Finset.sdiff_subset hK')) (htop K hK K' hK') 2
        _ = ((T \ M_r).card : ℝ) * (ζ K) ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
    have hcross : (M_r.card : ℝ) * ∑ K' ∈ T \ M_r, (ζ K') ^ 2 ≤
        ((T \ M_r).card : ℝ) * ∑ K ∈ M_r, (ζ K) ^ 2 := by
      calc (M_r.card : ℝ) * ∑ K' ∈ T \ M_r, (ζ K') ^ 2
          = ∑ _ ∈ M_r, ∑ K' ∈ T \ M_r, (ζ K') ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ K ∈ M_r, ((T \ M_r).card : ℝ) * (ζ K) ^ 2 := Finset.sum_le_sum hinner
        _ = ((T \ M_r).card : ℝ) * ∑ K ∈ M_r, (ζ K) ^ 2 := (Finset.mul_sum _ _ _).symm
    have hcard : ((T \ M_r).card : ℝ) + (M_r.card : ℝ) = (T.card : ℝ) := by
      exact_mod_cast Finset.card_sdiff_add_card_eq_card hsub
    have hsplit : ∑ K ∈ T, (ζ K) ^ 2 = ∑ K' ∈ T \ M_r, (ζ K') ^ 2 + ∑ K ∈ M_r, (ζ K) ^ 2 :=
      (Finset.sum_sdiff hsub).symm
    rw [div_mul_eq_mul_div, div_le_iff₀ hTpos]
    calc (M_r.card : ℝ) * ∑ K ∈ T, (ζ K) ^ 2
        = (M_r.card : ℝ) * ∑ K' ∈ T \ M_r, (ζ K') ^ 2 +
            (M_r.card : ℝ) * ∑ K ∈ M_r, (ζ K) ^ 2 := by rw [hsplit, mul_add]
      _ ≤ ((T \ M_r).card : ℝ) * ∑ K ∈ M_r, (ζ K) ^ 2 +
            (M_r.card : ℝ) * ∑ K ∈ M_r, (ζ K) ^ 2 := by linarith [hcross]
      _ = (∑ K ∈ M_r, (ζ K) ^ 2) * (T.card : ℝ) := by rw [← add_mul, hcard, mul_comm]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hT] at hsub ⊢
    rw [Finset.subset_empty.mp hsub]; simp

/-- Top/bottom marked refinement sets satisfy Dörfler bulk marking with `M_r.card / T.card`. -/
theorem IsTopBottomMarked.isDorflerMarked {α : Type*} [DecidableEq α] {T M_r M_c : Finset α}
    {ζ : α → ℝ} (h : IsTopBottomMarked T M_r M_c ζ) (hnonneg : ∀ K ∈ T, 0 ≤ ζ K) :
    FiniteElement.IsDorflerMarked T M_r ζ ((M_r.card : ℝ) / (T.card : ℝ)) :=
  isDorflerMarked_of_topMarked h.1 hnonneg h.2.2.2.1

/-- Micro-level `1 : 2^d` forest-of-octrees mesh adaptation step: refined leaf cells `M_r ⊆ T` each
split into `2^d` fresh child leaves (`C_r`), while `p_c` sibling `2^d`-groups `M_c ⊆ T`
(`Disjoint M_r M_c`, `M_c.card = 2^d * p_c`) collapse into `p_c` parent cells (`P_c`). -/
def IsOctreeAdaptStep {α : Type*} [DecidableEq α] (d : ℕ) (T T' M_r M_c : Finset α)
    (p_c : ℕ) : Prop :=
  M_r ⊆ T ∧ M_c ⊆ T ∧ Disjoint M_r M_c ∧ M_c.card = 2 ^ d * p_c ∧
    ∃ C_r P_c : Finset α, Disjoint T C_r ∧ Disjoint T P_c ∧ Disjoint C_r P_c ∧
      C_r.card = 2 ^ d * M_r.card ∧ P_c.card = p_c ∧ T' = (T \ (M_r ∪ M_c)) ∪ C_r ∪ P_c

lemma isOctreeAdaptStep_def {α : Type*} [DecidableEq α] (d : ℕ) (T T' M_r M_c : Finset α)
    (p_c : ℕ) :
    IsOctreeAdaptStep d T T' M_r M_c p_c =
      (M_r ⊆ T ∧ M_c ⊆ T ∧ Disjoint M_r M_c ∧ M_c.card = 2 ^ d * p_c ∧
        ∃ C_r P_c : Finset α, Disjoint T C_r ∧ Disjoint T P_c ∧ Disjoint C_r P_c ∧
          C_r.card = 2 ^ d * M_r.card ∧ P_c.card = p_c ∧
          T' = (T \ (M_r ∪ M_c)) ∪ C_r ∪ P_c) := by rfl

/-- Exact leaf-cardinality balance under `1 : 2^d` octree cell splitting and sibling collapse:
`T'.card + (2 ^ d - 1) * p_c = T.card + (2 ^ d - 1) * M_r.card`. -/
theorem IsOctreeAdaptStep.card_eq {α : Type*} [DecidableEq α] {d : ℕ}
    {T T' M_r M_c : Finset α} {p_c : ℕ} (h : IsOctreeAdaptStep d T T' M_r M_c p_c) :
    T'.card + (2 ^ d - 1) * p_c = T.card + (2 ^ d - 1) * M_r.card := by
  rcases h with ⟨hMr, hMc, hdisj_rc, hMc_card, C_r, P_c, hdTC, hdTP, hdCP, hCr, hPc, rfl⟩
  have hsub : M_r ∪ M_c ⊆ T := Finset.union_subset hMr hMc
  have hunion_card : (M_r ∪ M_c).card = M_r.card + 2 ^ d * p_c := by
    rw [Finset.card_union_of_disjoint hdisj_rc, hMc_card]
  have hle_T : M_r.card + 2 ^ d * p_c ≤ T.card := hunion_card ▸ Finset.card_le_card hsub
  have hd1 : Disjoint (T \ (M_r ∪ M_c)) C_r := hdTC.mono_left Finset.sdiff_subset
  have hd2 : Disjoint ((T \ (M_r ∪ M_c)) ∪ C_r) P_c :=
    Finset.disjoint_union_left.mpr ⟨hdTP.mono_left Finset.sdiff_subset, hdCP⟩
  rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
    Finset.card_sdiff_of_subset hsub, hunion_card, hCr, hPc]
  have hpow : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  have hmul_c : (2 ^ d - 1) * p_c = 2 ^ d * p_c - p_c := by simpa using Nat.sub_mul (2 ^ d) 1 p_c
  have hmul_r : (2 ^ d - 1) * M_r.card = 2 ^ d * M_r.card - M_r.card := by
    simpa using Nat.sub_mul (2 ^ d) 1 M_r.card
  have hpc_le : p_c ≤ 2 ^ d * p_c := by simpa using Nat.mul_le_mul_right p_c hpow
  have hmr_le : M_r.card ≤ 2 ^ d * M_r.card := by simpa using Nat.mul_le_mul_right M_r.card hpow
  omega

/-- Pure octree refinement (`M_c = ∅`, hence `p_c = 0`) in spatial dimension `1 ≤ d` satisfies
`FiniteElement.IsConformingRefinementStep T T' M_r`. -/
theorem IsOctreeAdaptStep.isConformingRefinementStep_of_empty_coarsen {α : Type*} [DecidableEq α]
    {d : ℕ} {T T' M_r M_c : Finset α} {p_c : ℕ} (h : IsOctreeAdaptStep d T T' M_r M_c p_c)
    (hMc : M_c = ∅) (hd : 1 ≤ d) :
    FiniteElement.IsConformingRefinementStep T T' M_r := by
  subst hMc
  rcases h with ⟨hMr, _, _, hMc_card, C_r, P_c, hdTC, _, _, hCr, hPc, hT'⟩
  have hpow2 : 2 ≤ 2 ^ d := (pow_one 2).symm.le.trans (Nat.pow_le_pow_right (by omega) hd)
  have hpc0 : p_c = 0 := by
    rw [Finset.card_empty] at hMc_card
    rcases Nat.mul_eq_zero.mp hMc_card.symm with hpow0 | hpc0 <;> omega
  have hPc_empty : P_c = ∅ := Finset.card_eq_zero.mp (hPc.trans hpc0)
  have hT'_eq : T' = (T \ M_r) ∪ C_r := by simp [hT', hPc_empty]
  exact FiniteElement.isConformingRefinementStep_of_bisection Finset.Subset.rfl hMr hdTC hT'_eq
    (hCr ▸ Nat.mul_le_mul_right M_r.card hpow2)

/-- Concrete `1 : 2^d` octree cell-index adaptation on `Finset ℕ`, allocating fresh child leaf
indices above `T.sup id` for `M_r` and fresh collapsed parent indices for `M_c`. -/
def octreeCellIdAdapt (d : ℕ) (T M_r M_c : Finset ℕ) : Finset ℕ :=
  let base := T.sup id + 1
  let C_r := Finset.Ico base (base + 2 ^ d * M_r.card)
  let P_c := Finset.Ico (base + 2 ^ d * M_r.card) (base + 2 ^ d * M_r.card + M_c.card / 2 ^ d)
  (T \ (M_r ∪ M_c)) ∪ C_r ∪ P_c

/-- Whenever `M_r, M_c ⊆ T` are disjoint and `M_c.card = 2^d * p_c`, `octreeCellIdAdapt` realizes
`IsOctreeAdaptStep d T (octreeCellIdAdapt d T M_r M_c) M_r M_c p_c`. -/
theorem isOctreeAdaptStep_octreeCellIdAdapt {d : ℕ} {T M_r M_c : Finset ℕ} {p_c : ℕ}
    (hMr : M_r ⊆ T) (hMc : M_c ⊆ T) (hdisj : Disjoint M_r M_c)
    (hMc_card : M_c.card = 2 ^ d * p_c) :
    IsOctreeAdaptStep d T (octreeCellIdAdapt d T M_r M_c) M_r M_c p_c := by
  let base := T.sup id + 1
  let C_r := Finset.Ico base (base + 2 ^ d * M_r.card)
  let P_c := Finset.Ico (base + 2 ^ d * M_r.card) (base + 2 ^ d * M_r.card + M_c.card / 2 ^ d)
  have hdiv : M_c.card / 2 ^ d = p_c := by
    rw [hMc_card, Nat.mul_div_cancel_left p_c (Nat.pos_of_neZero (2 ^ d))]
  refine ⟨hMr, hMc, hdisj, hMc_card, C_r, P_c, ?_, ?_, ?_, ?_, ?_, rfl⟩
  · refine Finset.disjoint_left.mpr fun x hxT hxC ↦ ?_
    have hle : x ≤ T.sup id := Finset.le_sup (f := id) hxT
    have hge : base ≤ x := (Finset.mem_Ico.mp hxC).1
    omega
  · refine Finset.disjoint_left.mpr fun x hxT hxP ↦ ?_
    have hle : x ≤ T.sup id := Finset.le_sup (f := id) hxT
    have hge : base + 2 ^ d * M_r.card ≤ x := (Finset.mem_Ico.mp hxP).1
    omega
  · exact Finset.disjoint_left.mpr fun x hxC hxP ↦
      lt_irrefl x (lt_of_lt_of_le (Finset.mem_Ico.mp hxC).2 (Finset.mem_Ico.mp hxP).1)
  · simp [C_r]
  · simp [P_c, hdiv]

/-- Canonical selector choosing a top/bottom quantile-marked pair `(M_r, M_c)` of cardinalities
`⌊δ_r * T.card⌋₊` and `⌊δ_c * T.card⌋₊` on `T`. -/
def topBottomFloorMark {α : Type*} [DecidableEq α] (T : Finset α) (ζ : α → ℝ) {δ_r δ_c : ℝ}
    (hδr : 0 ≤ δ_r) (hδc : 0 ≤ δ_c) (hsum : δ_r + δ_c ≤ 1) : Finset α × Finset α :=
  let h := exists_isTopBottomMarked_floor T ζ hδr hδc hsum
  (h.choose, h.choose_spec.choose)

/-- Refinement cardinality of `topBottomFloorMark`. -/
theorem card_fst_topBottomFloorMark {α : Type*} [DecidableEq α] (T : Finset α) (ζ : α → ℝ)
    {δ_r δ_c : ℝ} (hδr : 0 ≤ δ_r) (hδc : 0 ≤ δ_c) (hsum : δ_r + δ_c ≤ 1) :
    (topBottomFloorMark T ζ hδr hδc hsum).1.card = ⌊δ_r * (T.card : ℝ)⌋₊ :=
  (exists_isTopBottomMarked_floor T ζ hδr hδc hsum).choose_spec.choose_spec.1

/-- Coarsening cardinality of `topBottomFloorMark`. -/
theorem card_snd_topBottomFloorMark {α : Type*} [DecidableEq α] (T : Finset α) (ζ : α → ℝ)
    {δ_r δ_c : ℝ} (hδr : 0 ≤ δ_r) (hδc : 0 ≤ δ_c) (hsum : δ_r + δ_c ≤ 1) :
    (topBottomFloorMark T ζ hδr hδc hsum).2.card = ⌊δ_c * (T.card : ℝ)⌋₊ :=
  (exists_isTopBottomMarked_floor T ζ hδr hδc hsum).choose_spec.choose_spec.2.1

/-- `topBottomFloorMark` satisfies `IsTopBottomMarked`. -/
theorem isTopBottomMarked_topBottomFloorMark {α : Type*} [DecidableEq α] (T : Finset α) (ζ : α → ℝ)
    {δ_r δ_c : ℝ} (hδr : 0 ≤ δ_r) (hδc : 0 ≤ δ_c) (hsum : δ_r + δ_c ≤ 1) :
    IsTopBottomMarked T (topBottomFloorMark T ζ hδr hδc hsum).1
      (topBottomFloorMark T ζ hδr hδc hsum).2 ζ :=
  (exists_isTopBottomMarked_floor T ζ hδr hδc hsum).choose_spec.choose_spec.2.2

/-- Stage-coupled single-iteration relation for the `TRAIN → ESTIMATE → MARK → ADAPT` loop:
`θ_next = trainStep T θ` updates the neural parameters on `T`, `(M_r, M_c)` top/bottom marks `T`
with respect to `estimateElem (realizeParam θ_next)`, and `T'` adapts `T` via `1 : 2^d` octree
refinement of `M_r` and collapse of `p_c` sibling groups `M_c`. -/
def IsAFEINNStep {α Param : Type*} [DecidableEq α] {d : ℕ} (trainStep : Finset α → Param → Param)
    (realizeParam : Param → EuclideanSpace ℝ (Fin d) → ℝ)
    (estimateElem : (EuclideanSpace ℝ (Fin d) → ℝ) → α → ℝ)
    (T T' : Finset α) (θ θ_next : Param) (M_r M_c : Finset α) (p_c : ℕ) : Prop :=
  θ_next = trainStep T θ ∧ IsTopBottomMarked T M_r M_c (estimateElem (realizeParam θ_next)) ∧
    IsOctreeAdaptStep d T T' M_r M_c p_c

lemma isAFEINNStep_def {α Param : Type*} [DecidableEq α] {d : ℕ}
    (trainStep : Finset α → Param → Param) (realizeParam : Param → EuclideanSpace ℝ (Fin d) → ℝ)
    (estimateElem : (EuclideanSpace ℝ (Fin d) → ℝ) → α → ℝ)
    (T T' : Finset α) (θ θ_next : Param) (M_r M_c : Finset α) (p_c : ℕ) :
    IsAFEINNStep trainStep realizeParam estimateElem T T' θ θ_next M_r M_c p_c =
      (θ_next = trainStep T θ ∧ IsTopBottomMarked T M_r M_c (estimateElem (realizeParam θ_next)) ∧
        IsOctreeAdaptStep d T T' M_r M_c p_c) := by rfl

@[simp] lemma isAFEINNStep_iff {α Param : Type*} [DecidableEq α] {d : ℕ}
    {trainStep : Finset α → Param → Param} {realizeParam : Param → EuclideanSpace ℝ (Fin d) → ℝ}
    {estimateElem : (EuclideanSpace ℝ (Fin d) → ℝ) → α → ℝ}
    {T T' : Finset α} {θ θ_next : Param} {M_r M_c : Finset α} {p_c : ℕ} :
    IsAFEINNStep trainStep realizeParam estimateElem T T' θ θ_next M_r M_c p_c ↔
      θ_next = trainStep T θ ∧ IsTopBottomMarked T M_r M_c (estimateElem (realizeParam θ_next)) ∧
        IsOctreeAdaptStep d T T' M_r M_c p_c := by rfl

/-- Composed `ESTIMATE → MARK → ADAPT` operator computing `ζ = estimateElem (realizeParam θ_next)`
on `T`, selecting quantile mark sets `(M_r, M_c)` via `topBottomFloorMark`, and applying
`octreeAdapt T M_r M_c`. -/
def afeinnEstimateMarkAdapt {α Param : Type*} [DecidableEq α] {d : ℕ}
    (realizeParam : Param → EuclideanSpace ℝ (Fin d) → ℝ)
    (estimateElem : (EuclideanSpace ℝ (Fin d) → ℝ) → α → ℝ)
    (octreeAdapt : Finset α → Finset α → Finset α → Finset α) {δ_r δ_c : ℝ}
    (hδr : 0 ≤ δ_r) (hδc : 0 ≤ δ_c) (hsum : δ_r + δ_c ≤ 1) (T : Finset α) (θ_next : Param) :
    Finset α :=
  let marks := topBottomFloorMark T (estimateElem (realizeParam θ_next)) hδr hδc hsum
  octreeAdapt T marks.1 marks.2

/-- Pairing `trainStep` with `afeinnEstimateMarkAdapt` satisfies `IsAFEINNStep` whenever
`octreeAdapt` executes a valid `1 : 2^d` octree step on the floor-quantile mark sets. -/
theorem isAFEINNStep_afeinnEstimateMarkAdapt {α Param : Type*} [DecidableEq α] {d : ℕ}
    (trainStep : Finset α → Param → Param) (realizeParam : Param → EuclideanSpace ℝ (Fin d) → ℝ)
    (estimateElem : (EuclideanSpace ℝ (Fin d) → ℝ) → α → ℝ)
    (octreeAdapt : Finset α → Finset α → Finset α → Finset α) {δ_r δ_c : ℝ}
    (hδr : 0 ≤ δ_r) (hδc : 0 ≤ δ_c) (hsum : δ_r + δ_c ≤ 1) (T : Finset α) (θ : Param) {p_c : ℕ}
    (hadapt :
      let marks := topBottomFloorMark T (estimateElem (realizeParam (trainStep T θ))) hδr hδc hsum
      IsOctreeAdaptStep d T (octreeAdapt T marks.1 marks.2) marks.1 marks.2 p_c) :
    let marks := topBottomFloorMark T (estimateElem (realizeParam (trainStep T θ))) hδr hδc hsum
    IsAFEINNStep trainStep realizeParam estimateElem T
      (afeinnEstimateMarkAdapt realizeParam estimateElem octreeAdapt hδr hδc hsum T (trainStep T θ))
      θ (trainStep T θ) marks.1 marks.2 p_c :=
  ⟨rfl, isTopBottomMarked_topBottomFloorMark T
    (estimateElem (realizeParam (trainStep T θ))) hδr hδc hsum, hadapt⟩

/-- Unrolled mesh/parameter sequence `(T_i, θ_i)` of the adaptive FEINN loop under
`θ_{i+1} = trainStep i T_i θ_i` and `T_{i+1} = adaptStep i T_i θ_{i+1}`. -/
def afeinnTrajectory {Mesh Param : Type*} (trainStep : ℕ → Mesh → Param → Param)
    (adaptStep : ℕ → Mesh → Param → Mesh) (T₀ : Mesh) (θ₀ : Param) : ℕ → Mesh × Param
  | 0 => (T₀, θ₀)
  | i + 1 =>
    let cur := afeinnTrajectory trainStep adaptStep T₀ θ₀ i
    let θ_next := trainStep i cur.1 cur.2
    (adaptStep i cur.1 θ_next, θ_next)

@[simp] lemma afeinnTrajectory_zero {Mesh Param : Type*} (trainStep : ℕ → Mesh → Param → Param)
    (adaptStep : ℕ → Mesh → Param → Mesh) (T₀ : Mesh) (θ₀ : Param) :
    afeinnTrajectory trainStep adaptStep T₀ θ₀ 0 = (T₀, θ₀) := by rfl

lemma afeinnTrajectory_succ {Mesh Param : Type*} (trainStep : ℕ → Mesh → Param → Param)
    (adaptStep : ℕ → Mesh → Param → Mesh) (T₀ : Mesh) (θ₀ : Param) (i : ℕ) :
    afeinnTrajectory trainStep adaptStep T₀ θ₀ (i + 1) =
      let cur := afeinnTrajectory trainStep adaptStep T₀ θ₀ i
      let θ_next := trainStep i cur.1 cur.2
      (adaptStep i cur.1 θ_next, θ_next) := by rfl

@[simp] lemma snd_afeinnTrajectory_succ {Mesh Param : Type*} (trainStep : ℕ → Mesh → Param → Param)
    (adaptStep : ℕ → Mesh → Param → Mesh) (T₀ : Mesh) (θ₀ : Param) (i : ℕ) :
    (afeinnTrajectory trainStep adaptStep T₀ θ₀ (i + 1)).2 =
      trainStep i (afeinnTrajectory trainStep adaptStep T₀ θ₀ i).1
        (afeinnTrajectory trainStep adaptStep T₀ θ₀ i).2 := by rfl

@[simp] lemma fst_afeinnTrajectory_succ {Mesh Param : Type*} (trainStep : ℕ → Mesh → Param → Param)
    (adaptStep : ℕ → Mesh → Param → Mesh) (T₀ : Mesh) (θ₀ : Param) (i : ℕ) :
    (afeinnTrajectory trainStep adaptStep T₀ θ₀ (i + 1)).1 =
      adaptStep i (afeinnTrajectory trainStep adaptStep T₀ θ₀ i).1
        (trainStep i (afeinnTrajectory trainStep adaptStep T₀ θ₀ i).1
          (afeinnTrajectory trainStep adaptStep T₀ θ₀ i).2) := by rfl

private def afeinnLoopAux {Mesh Param : Type*} (trainStep : ℕ → Mesh → Param → Param)
    (stopCrit : ℕ → Mesh → Param → Bool) (adaptStep : ℕ → Mesh → Param → Mesh) :
    ℕ → ℕ → Mesh → Param → Param × Mesh
  | 0, i, T, θ => (trainStep i T θ, T)
  | fuel + 1, i, T, θ =>
    let θ' := trainStep i T θ
    if stopCrit i T θ' then (θ', T)
    else afeinnLoopAux trainStep stopCrit adaptStep fuel (i + 1) (adaptStep i T θ') θ'

/-- Bounded runner for the `h`-adaptive FEINN procedure: at iteration `i`, `θ` is updated via
`trainStep` before testing `stopCrit`, returning `(θ_{I+1}, T_I)` upon stopping or reaching
`maxIter` adaptation steps. -/
def afeinnLoop {Mesh Param : Type*} (trainStep : ℕ → Mesh → Param → Param)
    (stopCrit : ℕ → Mesh → Param → Bool) (adaptStep : ℕ → Mesh → Param → Mesh)
    (maxIter : ℕ) (T₀ : Mesh) (θ₀ : Param) : Param × Mesh :=
  afeinnLoopAux trainStep stopCrit adaptStep maxIter 0 T₀ θ₀

@[simp] lemma afeinnLoop_zero {Mesh Param : Type*} (trainStep : ℕ → Mesh → Param → Param)
    (stopCrit : ℕ → Mesh → Param → Bool) (adaptStep : ℕ → Mesh → Param → Mesh)
    (T₀ : Mesh) (θ₀ : Param) :
    afeinnLoop trainStep stopCrit adaptStep 0 T₀ θ₀ = (trainStep 0 T₀ θ₀, T₀) := by rfl

private lemma afeinnLoopAux_advance {Mesh Param : Type*} (trainStep : ℕ → Mesh → Param → Param)
    (stopCrit : ℕ → Mesh → Param → Bool) (adaptStep : ℕ → Mesh → Param → Mesh)
    (T₀ : Mesh) (θ₀ : Param) :
    ∀ (k i fuel : ℕ), k ≤ fuel →
      (∀ j, i ≤ j → j < i + k →
        stopCrit j (afeinnTrajectory trainStep adaptStep T₀ θ₀ j).1
          (afeinnTrajectory trainStep adaptStep T₀ θ₀ (j + 1)).2 = false) →
      afeinnLoopAux trainStep stopCrit adaptStep fuel i
          (afeinnTrajectory trainStep adaptStep T₀ θ₀ i).1
          (afeinnTrajectory trainStep adaptStep T₀ θ₀ i).2 =
        afeinnLoopAux trainStep stopCrit adaptStep (fuel - k) (i + k)
          (afeinnTrajectory trainStep adaptStep T₀ θ₀ (i + k)).1
          (afeinnTrajectory trainStep adaptStep T₀ θ₀ (i + k)).2
  | 0, _, _, _, _ => by simp
  | _ + 1, _, 0, hk, _ => by omega
  | k + 1, i, fuel + 1, hk, hfalse => by
    have hi_false : stopCrit i (afeinnTrajectory trainStep adaptStep T₀ θ₀ i).1
        (trainStep i (afeinnTrajectory trainStep adaptStep T₀ θ₀ i).1
          (afeinnTrajectory trainStep adaptStep T₀ θ₀ i).2) = false := hfalse i le_rfl (by omega)
    simp only [afeinnLoopAux, hi_false]
    change afeinnLoopAux trainStep stopCrit adaptStep fuel (i + 1)
        (afeinnTrajectory trainStep adaptStep T₀ θ₀ (i + 1)).1
        (afeinnTrajectory trainStep adaptStep T₀ θ₀ (i + 1)).2 = _
    rw [afeinnLoopAux_advance trainStep stopCrit adaptStep T₀ θ₀ k (i + 1) fuel (by omega)
      (fun j _ _ ↦ hfalse j (by omega) (by omega))]
    have hadd : i + 1 + k = i + (k + 1) := by omega
    have hsub : fuel - k = fuel + 1 - (k + 1) := by omega
    rw [hadd, hsub]

/-- Fixed adaptation-budget evaluation: when `stopCrit` remains `false` across all `j < maxIter`,
`afeinnLoop` executes `maxIter` adaptations and returns `(θ_{maxIter + 1}, T_{maxIter})`. -/
theorem afeinnLoop_eq_of_no_stop {Mesh Param : Type*} (trainStep : ℕ → Mesh → Param → Param)
    (stopCrit : ℕ → Mesh → Param → Bool) (adaptStep : ℕ → Mesh → Param → Mesh)
    (maxIter : ℕ) (T₀ : Mesh) (θ₀ : Param)
    (hnone : ∀ j < maxIter, stopCrit j (afeinnTrajectory trainStep adaptStep T₀ θ₀ j).1
      (afeinnTrajectory trainStep adaptStep T₀ θ₀ (j + 1)).2 = false) :
    afeinnLoop trainStep stopCrit adaptStep maxIter T₀ θ₀ =
      ((afeinnTrajectory trainStep adaptStep T₀ θ₀ (maxIter + 1)).2,
       (afeinnTrajectory trainStep adaptStep T₀ θ₀ maxIter).1) := by
  change afeinnLoopAux trainStep stopCrit adaptStep maxIter 0 T₀ θ₀ = _
  have hadv := afeinnLoopAux_advance trainStep stopCrit adaptStep T₀ θ₀ maxIter 0 maxIter le_rfl
    (fun j _ hj ↦ hnone j (by omega))
  simp only [afeinnTrajectory_zero, zero_add, Nat.sub_self] at hadv
  rw [hadv]; rfl

/-- Termination theorem for the bounded adaptive FEINN runner: if `stopCrit i T_i θ_{i+1}` first
evaluates to `true` at step `I ≤ maxIter`, `afeinnLoop` terminates at step `I` and returns
`(θ_{I+1}, T_I)`. -/
theorem afeinnLoop_eq_of_first_stop {Mesh Param : Type*} (trainStep : ℕ → Mesh → Param → Param)
    (stopCrit : ℕ → Mesh → Param → Bool) (adaptStep : ℕ → Mesh → Param → Mesh)
    {maxIter I : ℕ} (T₀ : Mesh) (θ₀ : Param) (hI : I ≤ maxIter)
    (hbefore : ∀ j < I, stopCrit j (afeinnTrajectory trainStep adaptStep T₀ θ₀ j).1
      (afeinnTrajectory trainStep adaptStep T₀ θ₀ (j + 1)).2 = false)
    (hstop : stopCrit I (afeinnTrajectory trainStep adaptStep T₀ θ₀ I).1
      (afeinnTrajectory trainStep adaptStep T₀ θ₀ (I + 1)).2 = true) :
    afeinnLoop trainStep stopCrit adaptStep maxIter T₀ θ₀ =
      ((afeinnTrajectory trainStep adaptStep T₀ θ₀ (I + 1)).2,
       (afeinnTrajectory trainStep adaptStep T₀ θ₀ I).1) := by
  change afeinnLoopAux trainStep stopCrit adaptStep maxIter 0 T₀ θ₀ = _
  have hadv := afeinnLoopAux_advance trainStep stopCrit adaptStep T₀ θ₀ I 0 maxIter hI
    (fun j _ hj ↦ hbefore j (by omega))
  simp only [afeinnTrajectory_zero, zero_add] at hadv
  rw [hadv]
  rcases maxIter - I with _ | rem
  · rfl
  · simp only [afeinnLoopAux]
    change (if stopCrit I (afeinnTrajectory trainStep adaptStep T₀ θ₀ I).1
        (afeinnTrajectory trainStep adaptStep T₀ θ₀ (I + 1)).2 then _ else _) = _
    rw [hstop]; simp

/-- Stage-coupled trajectory invariants of `afeinnLoop`: when `afeinnLoop` stops at iteration
`I ≤ maxIter` and each pre-termination step `i < I` satisfies `IsAFEINNStep` with nonnegative
element estimator `estimateElem`, `afeinnLoop` outputs `(θ_{I+1}, T_I)`, every refinement set
`M_r i` satisfies Dörfler bulk marking with fraction `(M_r i).card / (T_i).card`, and every adapted
mesh `T_{i+1}` satisfies the `1 : 2^d` octree leaf-cardinality balance. -/
theorem afeinnLoop_octree_dorfler_invariants {α Param : Type*} [DecidableEq α] {d : ℕ}
    (trainStep : ℕ → Finset α → Param → Param) (stopCrit : ℕ → Finset α → Param → Bool)
    (adaptStep : ℕ → Finset α → Param → Finset α)
    (realizeParam : Param → EuclideanSpace ℝ (Fin d) → ℝ)
    {estimateElem : (EuclideanSpace ℝ (Fin d) → ℝ) → α → ℝ} (hest : ∀ w K, 0 ≤ estimateElem w K)
    {maxIter I : ℕ} (T₀ : Finset α) (θ₀ : Param) (M_r M_c : ℕ → Finset α) (p_c : ℕ → ℕ)
    (hI : I ≤ maxIter)
    (hbefore : ∀ i < I, stopCrit i (afeinnTrajectory trainStep adaptStep T₀ θ₀ i).1
      (afeinnTrajectory trainStep adaptStep T₀ θ₀ (i + 1)).2 = false)
    (hstop : I = maxIter ∨ stopCrit I (afeinnTrajectory trainStep adaptStep T₀ θ₀ I).1
      (afeinnTrajectory trainStep adaptStep T₀ θ₀ (I + 1)).2 = true)
    (hstep : ∀ i < I, IsAFEINNStep (trainStep i) realizeParam estimateElem
      (afeinnTrajectory trainStep adaptStep T₀ θ₀ i).1
      (afeinnTrajectory trainStep adaptStep T₀ θ₀ (i + 1)).1
      (afeinnTrajectory trainStep adaptStep T₀ θ₀ i).2
      (afeinnTrajectory trainStep adaptStep T₀ θ₀ (i + 1)).2 (M_r i) (M_c i) (p_c i)) :
    afeinnLoop trainStep stopCrit adaptStep maxIter T₀ θ₀ =
        ((afeinnTrajectory trainStep adaptStep T₀ θ₀ (I + 1)).2,
         (afeinnTrajectory trainStep adaptStep T₀ θ₀ I).1) ∧
      ∀ i < I,
        FiniteElement.IsDorflerMarked (afeinnTrajectory trainStep adaptStep T₀ θ₀ i).1 (M_r i)
          (estimateElem (realizeParam (afeinnTrajectory trainStep adaptStep T₀ θ₀ (i + 1)).2))
          (((M_r i).card : ℝ) / (((afeinnTrajectory trainStep adaptStep T₀ θ₀ i).1).card : ℝ)) ∧
        ((afeinnTrajectory trainStep adaptStep T₀ θ₀ (i + 1)).1).card + (2 ^ d - 1) * p_c i =
          ((afeinnTrajectory trainStep adaptStep T₀ θ₀ i).1).card + (2 ^ d - 1) * (M_r i).card := by
  refine ⟨?_, fun i hi ↦ ?_⟩
  · rcases hstop with rfl | hstop_true
    · exact afeinnLoop_eq_of_no_stop trainStep stopCrit adaptStep I T₀ θ₀ hbefore
    · exact afeinnLoop_eq_of_first_stop trainStep stopCrit adaptStep T₀ θ₀ hI hbefore hstop_true
  · obtain ⟨_, hmark, hoct⟩ := hstep i hi
    exact ⟨hmark.isDorflerMarked fun K _ ↦ hest _ K, hoct.card_eq⟩

end AdaptiveLoop

/-! ### 2. Gradient-Conforming Poisson Model and Linearised Test Space (`method.tex:140-151`) -/

section GradientConformingPoisson

private lemma gradient_add_of_differentiableAt {d : ℕ}
    {u₁ u₂ : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hu₁ : DifferentiableAt ℝ u₁ x) (hu₂ : DifferentiableAt ℝ u₂ x) :
    gradient (u₁ + u₂) x = gradient u₁ x + gradient u₂ x := by
  apply HasGradientAt.gradient
  rw [hasGradientAt_iff_hasFDerivAt, map_add]
  exact hu₁.hasGradientAt.hasFDerivAt.add hu₂.hasGradientAt.hasFDerivAt

private lemma gradient_smul_of_differentiableAt {d : ℕ} (c : ℝ)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hu : DifferentiableAt ℝ u x) :
    gradient (c • u) x = c • gradient u x := by
  apply HasGradientAt.gradient
  rw [hasGradientAt_iff_hasFDerivAt, map_smul]
  exact hu.hasGradientAt.hasFDerivAt.const_smul c

private lemma gradient_smul {d : ℕ} (c : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    gradient (c • u) x = c • gradient u x := by
  by_cases hc : c = 0
  · subst hc
    have hzero : (0 : ℝ) • u = fun _ ↦ (0 : ℝ) := by ext; simp
    rw [hzero, gradient_fun_const, zero_smul]
  · by_cases hu : DifferentiableAt ℝ u x
    · exact gradient_smul_of_differentiableAt c hu
    · have hncu : ¬ DifferentiableAt ℝ (c • u) x := fun hcu ↦
        hu (by simpa [inv_smul_smul₀ hc] using hcu.const_smul c⁻¹)
      rw [gradient_eq_zero_of_not_differentiableAt hncu,
        gradient_eq_zero_of_not_differentiableAt hu, smul_zero]

/-- Weak gradient bilinear form `a(u, v) = ∫ x in Ω, ⟪gradient u x, gradient v x⟫_ℝ ∂μ` on scalar
functions `u v : EuclideanSpace ℝ (Fin d) → ℝ`. -/
def poissonGradForm {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (u v : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∫ x in Ω, ⟪gradient u x, gradient v x⟫_ℝ ∂μ

lemma poissonGradForm_def {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (u v : EuclideanSpace ℝ (Fin d) → ℝ) :
    poissonGradForm μ Ω u v = ∫ x in Ω, ⟪gradient u x, gradient v x⟫_ℝ ∂μ := by rfl

/-- Right-hand side load functional `ℓ(v) = ∫ x in Ω, f x * v x ∂μ`. -/
def poissonLoad {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (f v : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∫ x in Ω, f x * v x ∂μ

lemma poissonLoad_def {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (f v : EuclideanSpace ℝ (Fin d) → ℝ) :
    poissonLoad μ Ω f v = ∫ x in Ω, f x * v x ∂μ := by rfl

/-- Symmetry of the Poisson weak gradient form `poissonGradForm`. -/
theorem poissonGradForm_comm {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (u v : EuclideanSpace ℝ (Fin d) → ℝ) :
    poissonGradForm μ Ω u v = poissonGradForm μ Ω v u := by
  simp only [poissonGradForm_def, real_inner_comm]

/-- Nonnegativity `0 ≤ poissonGradForm μ Ω u u` of the Dirichlet energy form. -/
theorem poissonGradForm_self_nonneg {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    0 ≤ poissonGradForm μ Ω u u := by
  rw [poissonGradForm_def]; exact integral_nonneg fun _ ↦ real_inner_self_nonneg

/-- Diagonal identity `poissonGradForm μ Ω u u = ∫ x in Ω, ‖gradient u x‖ ^ 2 ∂μ`. -/
theorem poissonGradForm_self_eq_norm_sq {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    poissonGradForm μ Ω u u = ∫ x in Ω, ‖gradient u x‖ ^ 2 ∂μ := by
  simp only [poissonGradForm_def, real_inner_self_eq_norm_sq]

/-- Left additivity of `poissonGradForm` on differentiable scalar functions with integrable
gradient inner products on `Ω`. -/
theorem poissonGradForm_add_left {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (Ω : Set (EuclideanSpace ℝ (Fin d))) {u₁ u₂ v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu₁ : Differentiable ℝ u₁) (hu₂ : Differentiable ℝ u₂)
    (hint₁ : IntegrableOn (fun x ↦ ⟪gradient u₁ x, gradient v x⟫_ℝ) Ω μ)
    (hint₂ : IntegrableOn (fun x ↦ ⟪gradient u₂ x, gradient v x⟫_ℝ) Ω μ) :
    poissonGradForm μ Ω (u₁ + u₂) v = poissonGradForm μ Ω u₁ v + poissonGradForm μ Ω u₂ v := by
  have hfun : (fun x ↦ ⟪gradient (u₁ + u₂) x, gradient v x⟫_ℝ) =
      fun x ↦ ⟪gradient u₁ x, gradient v x⟫_ℝ + ⟪gradient u₂ x, gradient v x⟫_ℝ := by
    ext x; rw [gradient_add_of_differentiableAt (hu₁ x) (hu₂ x), inner_add_left]
  rw [poissonGradForm_def, hfun, integral_add hint₁ hint₂, ← poissonGradForm_def,
    ← poissonGradForm_def]

/-- Right additivity of `poissonGradForm` on differentiable scalar functions with integrable
gradient inner products on `Ω`. -/
theorem poissonGradForm_add_right {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (Ω : Set (EuclideanSpace ℝ (Fin d))) {u v₁ v₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hv₁ : Differentiable ℝ v₁) (hv₂ : Differentiable ℝ v₂)
    (hint₁ : IntegrableOn (fun x ↦ ⟪gradient u x, gradient v₁ x⟫_ℝ) Ω μ)
    (hint₂ : IntegrableOn (fun x ↦ ⟪gradient u x, gradient v₂ x⟫_ℝ) Ω μ) :
    poissonGradForm μ Ω u (v₁ + v₂) = poissonGradForm μ Ω u v₁ + poissonGradForm μ Ω u v₂ := by
  have hfun : (fun x ↦ ⟪gradient u x, gradient (v₁ + v₂) x⟫_ℝ) =
      fun x ↦ ⟪gradient u x, gradient v₁ x⟫_ℝ + ⟪gradient u x, gradient v₂ x⟫_ℝ := by
    ext x; rw [gradient_add_of_differentiableAt (hv₁ x) (hv₂ x), inner_add_right]
  rw [poissonGradForm_def, hfun, integral_add hint₁ hint₂, ← poissonGradForm_def,
    ← poissonGradForm_def]

/-- Left homogeneity of `poissonGradForm`. -/
theorem poissonGradForm_smul_left {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (c : ℝ) (u₁ u₂ : EuclideanSpace ℝ (Fin d) → ℝ) :
    poissonGradForm μ Ω (c • u₁) u₂ = c * poissonGradForm μ Ω u₁ u₂ := by
  simp only [poissonGradForm_def, gradient_smul, real_inner_smul_left, integral_const_mul]

/-- Right homogeneity of `poissonGradForm`. -/
theorem poissonGradForm_smul_right {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (c : ℝ) (u₁ u₂ : EuclideanSpace ℝ (Fin d) → ℝ) :
    poissonGradForm μ Ω u₁ (c • u₂) = c * poissonGradForm μ Ω u₁ u₂ := by
  rw [poissonGradForm_comm, poissonGradForm_smul_left, poissonGradForm_comm]

/-- Additivity of `poissonLoad` in the test function `v`. -/
theorem poissonLoad_add_right {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (Ω : Set (EuclideanSpace ℝ (Fin d))) {f v₁ v₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hv₁ : IntegrableOn (fun x ↦ f x * v₁ x) Ω μ)
    (hv₂ : IntegrableOn (fun x ↦ f x * v₂ x) Ω μ) :
    poissonLoad μ Ω f (v₁ + v₂) = poissonLoad μ Ω f v₁ + poissonLoad μ Ω f v₂ := by
  simp only [poissonLoad_def, Pi.add_apply, mul_add]; exact integral_add hv₁ hv₂

/-- Homogeneity of `poissonLoad` in the test function `v`. -/
theorem poissonLoad_smul_right {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (c : ℝ) (f v : EuclideanSpace ℝ (Fin d) → ℝ) :
    poissonLoad μ Ω f (c • v) = c * poissonLoad μ Ω f v := by
  have hfun : (fun x ↦ f x * (c * v x)) = fun x ↦ c * (f x * v x) := by ext x; ring
  simp only [poissonLoad_def, Pi.smul_apply, smul_eq_mul, hfun, integral_const_mul]

/-- Uniformly `1 : subdiv^d` subdivided Cartesian cell grid `a ↦ subdiv * cells a`. -/
def uniformSubdividedGrid {d : ℕ} (subdiv : ℕ) (cells : Fin d → ℕ) : Fin d → ℕ :=
  fun a ↦ subdiv * cells a

@[simp] lemma uniformSubdividedGrid_apply {d : ℕ} (subdiv : ℕ) (cells : Fin d → ℕ) (a : Fin d) :
    uniformSubdividedGrid subdiv cells a = subdiv * cells a := by rfl

/-- Total nodal DOF count `∏ a, (k * cells a + 1)` of an order-`k` Lagrangian grid space. -/
def lagrangeGridTotalDofs {d : ℕ} (order : ℕ) (cells : Fin d → ℕ) : ℕ :=
  ∏ a : Fin d, (order * cells a + 1)

lemma lagrangeGridTotalDofs_def {d : ℕ} (order : ℕ) (cells : Fin d → ℕ) :
    lagrangeGridTotalDofs order cells = ∏ a : Fin d, (order * cells a + 1) := by rfl

/-- Interior homogeneous-Dirichlet nodal DOF count `∏ a, (k * cells a - 1)` on `cells`. -/
def lagrangeGridInteriorDofs {d : ℕ} (order : ℕ) (cells : Fin d → ℕ) : ℕ :=
  ∏ a : Fin d, (order * cells a - 1)

lemma lagrangeGridInteriorDofs_def {d : ℕ} (order : ℕ) (cells : Fin d → ℕ) :
    lagrangeGridInteriorDofs order cells = ∏ a : Fin d, (order * cells a - 1) := by rfl

/-- Under `1 : k_U^d` uniform cell subdivision, total cell count scales by `k_U ^ d`. -/
theorem prod_uniformSubdividedGrid {d : ℕ} (k_U : ℕ) (cells : Fin d → ℕ) :
    (∏ a : Fin d, uniformSubdividedGrid k_U cells a) = k_U ^ d * ∏ a : Fin d, cells a := by
  simp [uniformSubdividedGrid_apply, Finset.prod_mul_distrib]

/-- Order-`k_U` Lagrangian total DOF count on `cells` equals the linear (`k_V = 1`) Lagrangian
total DOF count on the `1 : k_U^d` subdivided grid. -/
theorem lagrangeGridTotalDofs_eq_linear_subdivided {d : ℕ} (k_U : ℕ) (cells : Fin d → ℕ) :
    lagrangeGridTotalDofs k_U cells =
      lagrangeGridTotalDofs 1 (uniformSubdividedGrid k_U cells) := by
  simp [lagrangeGridTotalDofs_def, uniformSubdividedGrid_apply]

/-- Order-`k_U` homogeneous-Dirichlet interior DOF count on `cells` equals the linear (`k_V = 1`)
interior DOF count on the `1 : k_U^d` subdivided grid. -/
theorem lagrangeGridInteriorDofs_eq_linear_subdivided {d : ℕ} (k_U : ℕ) (cells : Fin d → ℕ) :
    lagrangeGridInteriorDofs k_U cells =
      lagrangeGridInteriorDofs 1 (uniformSubdividedGrid k_U cells) := by
  simp [lagrangeGridInteriorDofs_def, uniformSubdividedGrid_apply]

/-- Non-underflowing 1D-factor relation `(k_U * cells a - 1) + 2 = k_U * cells a + 1` between
interior and total nodal counts when `1 ≤ k_U` and `1 ≤ cells a`. -/
theorem interiorAxisNodes_add_two {d : ℕ} {k_U : ℕ} {cells : Fin d → ℕ} (hk : 1 ≤ k_U)
    (hcells : ∀ a : Fin d, 1 ≤ cells a) (a : Fin d) :
    (k_U * cells a - 1) + 2 = k_U * cells a + 1 := by
  have := Nat.mul_pos hk (hcells a); omega

end GradientConformingPoisson

/-! ### 3. Error Indicators and Global $L^2$ / $H^1$ Norms
(`subsec:method-errorind`, `sec:experiments`) -/

section ErrorIndicators

/-- Ainsworth–Oden Kelly face scale factor `c_F = h_K / 24`. -/
def kellyScaleFactor (h_K : ℝ) : ℝ := h_K / 24

lemma kellyScaleFactor_def (h_K : ℝ) : kellyScaleFactor h_K = h_K / 24 := by rfl

lemma kellyScaleFactor_nonneg {h_K : ℝ} (hh : 0 ≤ h_K) : 0 ≤ kellyScaleFactor h_K := by
  rw [kellyScaleFactor_def]; linarith

/-- Jump `⟦∂_n w⟧ = ⟪gradient (wPlus F) x - gradient (wMinus F) x, normalVec F x⟫_ℝ` of the normal
derivative across face `F` between adjacent element-side scalar functions `wPlus F` and
`wMinus F`. -/
def normalDerivJump {Face : Type*} {d : ℕ}
    (normalVec : Face → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (wPlus wMinus : Face → EuclideanSpace ℝ (Fin d) → ℝ) (F : Face)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ⟪gradient (wPlus F) x - gradient (wMinus F) x, normalVec F x⟫_ℝ

lemma normalDerivJump_def {Face : Type*} {d : ℕ}
    (normalVec : Face → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (wPlus wMinus : Face → EuclideanSpace ℝ (Fin d) → ℝ) (F : Face)
    (x : EuclideanSpace ℝ (Fin d)) :
    normalDerivJump normalVec wPlus wMinus F x =
      ⟪gradient (wPlus F) x - gradient (wMinus F) x, normalVec F x⟫_ℝ := by rfl

/-- Additivity of `normalDerivJump` across sums of differentiable element-side functions. -/
theorem normalDerivJump_add {Face : Type*} {d : ℕ}
    (normalVec : Face → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {wPlus wMinus ubarPlus ubarMinus : Face → EuclideanSpace ℝ (Fin d) → ℝ} {F : Face}
    (hwP : Differentiable ℝ (wPlus F)) (hwM : Differentiable ℝ (wMinus F))
    (huP : Differentiable ℝ (ubarPlus F)) (huM : Differentiable ℝ (ubarMinus F))
    (x : EuclideanSpace ℝ (Fin d)) :
    normalDerivJump normalVec (fun F' ↦ wPlus F' + ubarPlus F')
        (fun F' ↦ wMinus F' + ubarMinus F') F x =
      normalDerivJump normalVec wPlus wMinus F x +
        normalDerivJump normalVec ubarPlus ubarMinus F x := by
  simp only [normalDerivJump_def]
  rw [gradient_add_of_differentiableAt (hwP x) (huP x),
    gradient_add_of_differentiableAt (hwM x) (huM x), add_sub_add_comm, inner_add_left]

/-- Elementwise Kelly error indicator integrating the squared face normal-derivative jump scaled by
`h_K / 24` across `faces`. -/
def kellyIndicator {Face : Type*} {d : ℕ} (μ_F : Face → Measure (EuclideanSpace ℝ (Fin d)))
    (faces : Finset Face) (h_K : ℝ)
    (normalVec : Face → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (wPlus wMinus : Face → EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  Real.sqrt (∑ F ∈ faces, kellyScaleFactor h_K *
    ∫ x, (normalDerivJump normalVec wPlus wMinus F x) ^ 2 ∂(μ_F F))

lemma kellyIndicator_def {Face : Type*} {d : ℕ} (μ_F : Face → Measure (EuclideanSpace ℝ (Fin d)))
    (faces : Finset Face) (h_K : ℝ)
    (normalVec : Face → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (wPlus wMinus : Face → EuclideanSpace ℝ (Fin d) → ℝ) :
    kellyIndicator μ_F faces h_K normalVec wPlus wMinus =
      Real.sqrt (∑ F ∈ faces, kellyScaleFactor h_K *
        ∫ x, (normalDerivJump normalVec wPlus wMinus F x) ^ 2 ∂(μ_F F)) := by rfl

/-- Nonnegativity of `kellyIndicator`. -/
theorem kellyIndicator_nonneg {Face : Type*} {d : ℕ}
    (μ_F : Face → Measure (EuclideanSpace ℝ (Fin d))) (faces : Finset Face) (h_K : ℝ)
    (normalVec : Face → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (wPlus wMinus : Face → EuclideanSpace ℝ (Fin d) → ℝ) :
    0 ≤ kellyIndicator μ_F faces h_K normalVec wPlus wMinus := by
  rw [kellyIndicator_def]; exact Real.sqrt_nonneg _

/-- Squared Kelly indicator identity for nonnegative element size `0 ≤ h_K`. -/
theorem kellyIndicator_sq {Face : Type*} {d : ℕ} (μ_F : Face → Measure (EuclideanSpace ℝ (Fin d)))
    (faces : Finset Face) {h_K : ℝ} (hh : 0 ≤ h_K)
    (normalVec : Face → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (wPlus wMinus : Face → EuclideanSpace ℝ (Fin d) → ℝ) :
    (kellyIndicator μ_F faces h_K normalVec wPlus wMinus) ^ 2 =
      ∑ F ∈ faces, kellyScaleFactor h_K *
        ∫ x, (normalDerivJump normalVec wPlus wMinus F x) ^ 2 ∂(μ_F F) := by
  rw [kellyIndicator_def]
  exact Real.sq_sqrt (Finset.sum_nonneg fun F _ ↦
    mul_nonneg (kellyScaleFactor_nonneg hh) (integral_nonneg fun _ ↦ sq_nonneg _))

/-- Offset invariance of `kellyIndicator`: when the element-side trial functions and Dirichlet
lifting functions are differentiable and the lifting normal-derivative jump vanishes `μ_F F`-a.e.
on every `F ∈ faces`, omitting the lifting leaves `kellyIndicator` unchanged. -/
theorem kellyIndicator_add_lifting_ae_zero {Face : Type*} {d : ℕ}
    (μ_F : Face → Measure (EuclideanSpace ℝ (Fin d))) (faces : Finset Face) (h_K : ℝ)
    (normalVec : Face → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {wPlus wMinus ubarPlus ubarMinus : Face → EuclideanSpace ℝ (Fin d) → ℝ}
    (hwPlus : ∀ F ∈ faces, Differentiable ℝ (wPlus F))
    (hwMinus : ∀ F ∈ faces, Differentiable ℝ (wMinus F))
    (hubarPlus : ∀ F ∈ faces, Differentiable ℝ (ubarPlus F))
    (hubarMinus : ∀ F ∈ faces, Differentiable ℝ (ubarMinus F))
    (hubar : ∀ F ∈ faces, normalDerivJump normalVec ubarPlus ubarMinus F =ᵐ[μ_F F] 0) :
    kellyIndicator μ_F faces h_K normalVec
        (fun F ↦ wPlus F + ubarPlus F) (fun F ↦ wMinus F + ubarMinus F) =
      kellyIndicator μ_F faces h_K normalVec wPlus wMinus := by
  simp only [kellyIndicator_def]; congr 1; refine Finset.sum_congr rfl fun F hF ↦ ?_; congr 1
  refine integral_congr_ae ?_; filter_upwards [hubar F hF] with x hx
  rw [Pi.zero_apply] at hx
  rw [normalDerivJump_add normalVec (hwPlus F hF) (hwMinus F hF) (hubarPlus F hF)
    (hubarMinus F hF) x, hx, add_zero]

/-- Strong-form neural network PDE residual indicator
`ζ_K^n = √(∫ x in K, (Laplacian.laplacian u_N x + f x) ^ 2 ∂μ)` on `EuclideanSpace ℝ (Fin d)`. -/
def networkIndicator {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (K : Set (EuclideanSpace ℝ (Fin d))) (u_N f : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  Real.sqrt (∫ x in K, (Laplacian.laplacian u_N x + f x) ^ 2 ∂μ)

lemma networkIndicator_def {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (K : Set (EuclideanSpace ℝ (Fin d))) (u_N f : EuclideanSpace ℝ (Fin d) → ℝ) :
    networkIndicator μ K u_N f =
      Real.sqrt (∫ x in K, (Laplacian.laplacian u_N x + f x) ^ 2 ∂μ) := by rfl

/-- Nonnegativity of `networkIndicator`. -/
theorem networkIndicator_nonneg {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (K : Set (EuclideanSpace ℝ (Fin d))) (u_N f : EuclideanSpace ℝ (Fin d) → ℝ) :
    0 ≤ networkIndicator μ K u_N f := by
  rw [networkIndicator_def]; exact Real.sqrt_nonneg _

/-- Squared identity `(networkIndicator μ K u_N f) ^ 2 = ∫ x in K, (Δ u_N x + f x) ^ 2 ∂μ`. -/
theorem networkIndicator_sq {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (K : Set (EuclideanSpace ℝ (Fin d))) (u_N f : EuclideanSpace ℝ (Fin d) → ℝ) :
    (networkIndicator μ K u_N f) ^ 2 = ∫ x in K, (Laplacian.laplacian u_N x + f x) ^ 2 ∂μ := by
  rw [networkIndicator_def]; exact Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)

/-- Under square-integrability of `Laplacian.laplacian u_N + f` on `K`, `networkIndicator` vanishes
if and only if `Laplacian.laplacian u_N x + f x = 0` holds `μ.restrict K`-almost everywhere. -/
theorem networkIndicator_eq_zero_iff_ae {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {K : Set (EuclideanSpace ℝ (Fin d))} {u_N f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hint : IntegrableOn (fun x ↦ (Laplacian.laplacian u_N x + f x) ^ 2) K μ) :
    networkIndicator μ K u_N f = 0 ↔
      ∀ᵐ x ∂(μ.restrict K), Laplacian.laplacian u_N x + f x = 0 := by
  rw [networkIndicator_def, Real.sqrt_eq_zero (integral_nonneg fun _ ↦ sq_nonneg _),
    setIntegral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) hint,
    Filter.EventuallyEq]
  exact Filter.eventually_congr (Filter.Eventually.of_forall fun _ ↦ sq_eq_zero_iff)

/-- If the scalar activation `ρ : ℝ → ℝ` is `ContDiff ℝ k`, then every hidden/last-layer neural
network realization `evalHiddenLast ρ θ_hl θ_ll` is `ContDiff ℝ k` on `EuclideanSpace ℝ (Fin d)`. -/
theorem contDiff_evalHiddenLast {d : ℕ} {ws : List ℕ} {k : WithTop ℕ∞} {ρ : ℝ → ℝ}
    (hρ : ContDiff ℝ k ρ) (θ_hl : HiddenParams d ws)
    (θ_ll : NeuralNetwork.AffineLayer θ_hl.lastDim 1) :
    ContDiff ℝ k (evalHiddenLast ρ θ_hl θ_ll) := by
  have hfun : evalHiddenLast ρ θ_hl θ_ll =
      (assembleANN θ_hl θ_ll).realizeEuclidScalar ρ
        (inDim_assembleANN θ_hl θ_ll) (outDim_assembleANN θ_hl θ_ll) :=
    funext fun x ↦ (realizeEuclidScalar_assembleANN θ_hl θ_ll ρ x).symm
  rw [hfun]
  exact (assembleANN θ_hl θ_ll).contDiff_realizeEuclidScalar hρ
    (inDim_assembleANN θ_hl θ_ll) (outDim_assembleANN θ_hl θ_ll)

/-- Every `Real.tanh`-activated neural network realization `evalHiddenLast Real.tanh θ_hl θ_ll` is
smooth (`ContDiff ℝ ⊤`), ensuring classical second differentiability for `networkIndicator`. -/
theorem contDiff_evalHiddenLast_tanh {d : ℕ} {ws : List ℕ} (θ_hl : HiddenParams d ws)
    (θ_ll : NeuralNetwork.AffineLayer θ_hl.lastDim 1) :
    ContDiff ℝ ⊤ (evalHiddenLast Real.tanh θ_hl θ_ll) := by
  have hfun : evalHiddenLast Real.tanh θ_hl θ_ll =
      (assembleANN θ_hl θ_ll).realizeEuclidScalar Real.tanh
        (inDim_assembleANN θ_hl θ_ll) (outDim_assembleANN θ_hl θ_ll) :=
    funext fun x ↦ (realizeEuclidScalar_assembleANN θ_hl θ_ll Real.tanh x).symm
  rw [hfun]
  exact (assembleANN θ_hl θ_ll).contDiff_realizeEuclidScalar_tanh
    (inDim_assembleANN θ_hl θ_ll) (outDim_assembleANN θ_hl θ_ll)

/-- Specialization of `afeinnLoop_octree_dorfler_invariants` to the strong-form PDE residual
estimator `fun w K ↦ networkIndicator μ (elemSet K) w f`: every pre-termination iteration `i < I`
automatically satisfies Dörfler bulk marking and `1 : 2^d` octree leaf-cardinality balance. -/
theorem afeinnLoop_networkIndicator_invariants {α Param : Type*} [DecidableEq α] {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (elemSet : α → Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (trainStep : ℕ → Finset α → Param → Param)
    (stopCrit : ℕ → Finset α → Param → Bool) (adaptStep : ℕ → Finset α → Param → Finset α)
    (realizeParam : Param → EuclideanSpace ℝ (Fin d) → ℝ) {maxIter I : ℕ}
    (T₀ : Finset α) (θ₀ : Param) (M_r M_c : ℕ → Finset α) (p_c : ℕ → ℕ) (hI : I ≤ maxIter)
    (hbefore : ∀ i < I, stopCrit i (afeinnTrajectory trainStep adaptStep T₀ θ₀ i).1
      (afeinnTrajectory trainStep adaptStep T₀ θ₀ (i + 1)).2 = false)
    (hstop : I = maxIter ∨ stopCrit I (afeinnTrajectory trainStep adaptStep T₀ θ₀ I).1
      (afeinnTrajectory trainStep adaptStep T₀ θ₀ (I + 1)).2 = true)
    (hstep : ∀ i < I,
      IsAFEINNStep (trainStep i) realizeParam (fun w K ↦ networkIndicator μ (elemSet K) w f)
        (afeinnTrajectory trainStep adaptStep T₀ θ₀ i).1
        (afeinnTrajectory trainStep adaptStep T₀ θ₀ (i + 1)).1
        (afeinnTrajectory trainStep adaptStep T₀ θ₀ i).2
        (afeinnTrajectory trainStep adaptStep T₀ θ₀ (i + 1)).2 (M_r i) (M_c i) (p_c i)) :
    afeinnLoop trainStep stopCrit adaptStep maxIter T₀ θ₀ =
        ((afeinnTrajectory trainStep adaptStep T₀ θ₀ (I + 1)).2,
         (afeinnTrajectory trainStep adaptStep T₀ θ₀ I).1) ∧
      ∀ i < I,
        FiniteElement.IsDorflerMarked (afeinnTrajectory trainStep adaptStep T₀ θ₀ i).1 (M_r i)
          (fun K ↦ networkIndicator μ (elemSet K)
            (realizeParam (afeinnTrajectory trainStep adaptStep T₀ θ₀ (i + 1)).2) f)
          (((M_r i).card : ℝ) / (((afeinnTrajectory trainStep adaptStep T₀ θ₀ i).1).card : ℝ)) ∧
        ((afeinnTrajectory trainStep adaptStep T₀ θ₀ (i + 1)).1).card + (2 ^ d - 1) * p_c i =
          ((afeinnTrajectory trainStep adaptStep T₀ θ₀ i).1).card + (2 ^ d - 1) * (M_r i).card :=
  afeinnLoop_octree_dorfler_invariants trainStep stopCrit adaptStep realizeParam
    (fun w K ↦ networkIndicator_nonneg μ (elemSet K) w f) T₀ θ₀ M_r M_c p_c hI hbefore hstop hstep

/-- Exact elementwise $L^2(K)$ error indicator `ζ_K^r = √(∫_K |u_approx - u_true|² dμ)`. -/
def realIndicator {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (K : Set (EuclideanSpace ℝ (Fin d))) (u_approx u_true : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  Real.sqrt (∫ x in K, (u_approx x - u_true x) ^ 2 ∂μ)

lemma realIndicator_def {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (K : Set (EuclideanSpace ℝ (Fin d))) (u_approx u_true : EuclideanSpace ℝ (Fin d) → ℝ) :
    realIndicator μ K u_approx u_true =
      Real.sqrt (∫ x in K, (u_approx x - u_true x) ^ 2 ∂μ) := by rfl

/-- Nonnegativity of `realIndicator`. -/
theorem realIndicator_nonneg {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (K : Set (EuclideanSpace ℝ (Fin d))) (u_approx u_true : EuclideanSpace ℝ (Fin d) → ℝ) :
    0 ≤ realIndicator μ K u_approx u_true := by
  rw [realIndicator_def]; exact Real.sqrt_nonneg _

/-- Symmetry of `realIndicator` between `u_approx - u_true` and `u_true - u_approx`. -/
theorem realIndicator_comm {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (K : Set (EuclideanSpace ℝ (Fin d))) (u_approx u_true : EuclideanSpace ℝ (Fin d) → ℝ) :
    realIndicator μ K u_approx u_true = realIndicator μ K u_true u_approx := by
  have hsq : (fun x ↦ (u_approx x - u_true x) ^ 2) = fun x ↦ (u_true x - u_approx x) ^ 2 := by
    ext x; ring
  simp only [realIndicator_def, hsq]

/-- Squared identity `(realIndicator μ K u_approx u_true) ^ 2 = ∫_K (u_approx - u_true)² dμ`. -/
theorem realIndicator_sq {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (K : Set (EuclideanSpace ℝ (Fin d))) (u_approx u_true : EuclideanSpace ℝ (Fin d) → ℝ) :
    (realIndicator μ K u_approx u_true) ^ 2 = ∫ x in K, (u_approx x - u_true x) ^ 2 ∂μ := by
  rw [realIndicator_def]; exact Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)

/-- Under square-integrability on `K`, `realIndicator` vanishes if and only if `u_approx = u_true`
a.e. on `K`. -/
theorem realIndicator_eq_zero_iff_ae {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {K : Set (EuclideanSpace ℝ (Fin d))} {u_approx u_true : EuclideanSpace ℝ (Fin d) → ℝ}
    (hint : IntegrableOn (fun x ↦ (u_approx x - u_true x) ^ 2) K μ) :
    realIndicator μ K u_approx u_true = 0 ↔ ∀ᵐ x ∂(μ.restrict K), u_approx x = u_true x := by
  rw [realIndicator_def, Real.sqrt_eq_zero (integral_nonneg fun _ ↦ sq_nonneg _),
    setIntegral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) hint,
    Filter.EventuallyEq]
  exact Filter.eventually_congr (Filter.Eventually.of_forall fun _ ↦ by
    rw [Pi.zero_apply, sq_eq_zero_iff, sub_eq_zero])

private lemma setIntegral_biUnion_finset_ae {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (T : Finset (Set X)) (g : X → ℝ) (hmeas : ∀ K ∈ T, MeasurableSet K)
    (hdisj : (T : Set (Set X)).Pairwise (AEDisjoint μ)) (hint : ∀ K ∈ T, IntegrableOn g K μ) :
    ∫ x in (⋃ K ∈ T, K), g x ∂μ = ∑ K ∈ T, ∫ x in K, g x ∂μ := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert K₀ S hK₀ ih =>
    rw [Finset.coe_insert, Set.pairwise_insert] at hdisj
    have hmeas₀ : MeasurableSet K₀ := hmeas K₀ (Finset.mem_insert_self K₀ S)
    have hmeasS : ∀ K ∈ S, MeasurableSet K := fun K hK ↦ hmeas K (Finset.mem_insert_of_mem hK)
    have hint₀ : IntegrableOn g K₀ μ := hint K₀ (Finset.mem_insert_self K₀ S)
    have hintS : ∀ K ∈ S, IntegrableOn g K μ := fun K hK ↦ hint K (Finset.mem_insert_of_mem hK)
    have hae_union : AEDisjoint μ K₀ (⋃ K ∈ S, K) := by
      change μ (K₀ ∩ ⋃ K ∈ S, K) = 0; rw [Set.inter_iUnion₂]
      exact (measure_biUnion_null_iff S.countable_toSet).mpr fun K hK ↦
        (hdisj.2 K hK (ne_of_mem_of_not_mem hK hK₀).symm).1
    rw [Finset.set_biUnion_insert, setIntegral_union₀ hae_union
        (S.measurableSet_biUnion hmeasS).nullMeasurableSet hint₀
        (integrableOn_finset_iUnion.2 hintS),
      Finset.sum_insert hK₀, ih hmeasS hdisj.1 hintS]

/-- Global squared-$L^2$ error decomposition across pairwise a.e.-disjoint measurable elements:
`∑_{K ∈ T} (ζ_K^r)² = ∫_{⋃_{K ∈ T} K} (u_approx - u_true)² dμ`. -/
theorem sum_realIndicator_sq_eq_setIntegral_biUnion {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (T : Finset (Set (EuclideanSpace ℝ (Fin d))))
    (u_approx u_true : EuclideanSpace ℝ (Fin d) → ℝ) (hmeas : ∀ K ∈ T, MeasurableSet K)
    (hdisj : (T : Set (Set (EuclideanSpace ℝ (Fin d)))).Pairwise (AEDisjoint μ))
    (hint : ∀ K ∈ T, IntegrableOn (fun x ↦ (u_approx x - u_true x) ^ 2) K μ) :
    ∑ K ∈ T, (realIndicator μ K u_approx u_true) ^ 2 =
      ∫ x in (⋃ K ∈ T, K), (u_approx x - u_true x) ^ 2 ∂μ := by
  simp_rw [realIndicator_sq]
  exact (setIntegral_biUnion_finset_ae μ T _ hmeas hdisj hint).symm

/-- Root-sum-of-squares identity recovering the global $L^2(\bigcup_{K \in T} K)$ error norm
from elementwise `realIndicator` values. -/
theorem sqrt_sum_realIndicator_sq_eq_realIndicator {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (T : Finset (Set (EuclideanSpace ℝ (Fin d))))
    (u_approx u_true : EuclideanSpace ℝ (Fin d) → ℝ) (hmeas : ∀ K ∈ T, MeasurableSet K)
    (hdisj : (T : Set (Set (EuclideanSpace ℝ (Fin d)))).Pairwise (AEDisjoint μ))
    (hint : ∀ K ∈ T, IntegrableOn (fun x ↦ (u_approx x - u_true x) ^ 2) K μ) :
    Real.sqrt (∑ K ∈ T, (realIndicator μ K u_approx u_true) ^ 2) =
      realIndicator μ (⋃ K ∈ T, K) u_approx u_true := by
  rw [sum_realIndicator_sq_eq_setIntegral_biUnion μ T u_approx u_true hmeas hdisj hint,
    realIndicator_def]

/-- Full $H^1(\Omega)$ error norm
`e_{H^1(Ω)}(u_id) = √(∫ x in Ω, ((u x - u_id x) ^ 2 + ‖gradient (u - u_id) x‖ ^ 2) ∂μ)`. -/
def h1ErrorNorm {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (u u_id : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  Real.sqrt (∫ x in Ω, ((u x - u_id x) ^ 2 + ‖gradient (u - u_id) x‖ ^ 2) ∂μ)

lemma h1ErrorNorm_def {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (u u_id : EuclideanSpace ℝ (Fin d) → ℝ) :
    h1ErrorNorm μ Ω u u_id =
      Real.sqrt (∫ x in Ω, ((u x - u_id x) ^ 2 + ‖gradient (u - u_id) x‖ ^ 2) ∂μ) := by rfl

/-- Nonnegativity of `h1ErrorNorm`. -/
theorem h1ErrorNorm_nonneg {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (u u_id : EuclideanSpace ℝ (Fin d) → ℝ) :
    0 ≤ h1ErrorNorm μ Ω u u_id := by
  rw [h1ErrorNorm_def]; exact Real.sqrt_nonneg _

/-- Squared $H^1(\Omega)$ error norm identity
`(h1ErrorNorm μ Ω u u_id) ^ 2 = ∫ x in Ω, ((u x - u_id x) ^ 2 + ‖gradient (u - u_id) x‖ ^ 2) ∂μ`. -/
theorem h1ErrorNorm_sq {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (u u_id : EuclideanSpace ℝ (Fin d) → ℝ) :
    (h1ErrorNorm μ Ω u u_id) ^ 2 =
      ∫ x in Ω, ((u x - u_id x) ^ 2 + ‖gradient (u - u_id) x‖ ^ 2) ∂μ := by
  rw [h1ErrorNorm_def]
  exact Real.sq_sqrt (integral_nonneg fun _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _))

/-- Decomposition of the squared $H^1(\Omega)$ error norm into the squared $L^2(\Omega)$ error
and the Dirichlet gradient energy `poissonGradForm μ Ω (u - u_id) (u - u_id)`. -/
theorem h1ErrorNorm_sq_eq_realIndicator_sq_add_poissonGradForm {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {u u_id : EuclideanSpace ℝ (Fin d) → ℝ} (hu : IntegrableOn (fun x ↦ (u x - u_id x) ^ 2) Ω μ)
    (hgrad : IntegrableOn (fun x ↦ ‖gradient (u - u_id) x‖ ^ 2) Ω μ) :
    (h1ErrorNorm μ Ω u u_id) ^ 2 =
      (realIndicator μ Ω u u_id) ^ 2 + poissonGradForm μ Ω (u - u_id) (u - u_id) := by
  rw [h1ErrorNorm_sq, integral_add hu hgrad, realIndicator_sq, poissonGradForm_self_eq_norm_sq]

/-- Under integrability of `(u - u_id) ^ 2` and `‖gradient (u - u_id)‖ ^ 2` on `Ω`, the
$L^2(\Omega)$ error `realIndicator μ Ω u u_id` is bounded above by `h1ErrorNorm μ Ω u u_id`. -/
theorem realIndicator_le_h1ErrorNorm {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {u u_id : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : IntegrableOn (fun x ↦ (u x - u_id x) ^ 2) Ω μ)
    (hgrad : IntegrableOn (fun x ↦ ‖gradient (u - u_id) x‖ ^ 2) Ω μ) :
    realIndicator μ Ω u u_id ≤ h1ErrorNorm μ Ω u u_id := by
  rw [realIndicator_def, h1ErrorNorm_def]
  exact Real.sqrt_le_sqrt (setIntegral_mono hu (hu.add hgrad) fun x ↦
    le_add_of_nonneg_right (sq_nonneg (‖gradient (u - u_id) x‖)))

/-- Elementwise squared-$H^1$ error partition identity across pairwise a.e.-disjoint measurable
elements `T`. -/
theorem sum_h1ErrorNorm_sq_eq_setIntegral_biUnion {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (T : Finset (Set (EuclideanSpace ℝ (Fin d))))
    (u u_id : EuclideanSpace ℝ (Fin d) → ℝ) (hmeas : ∀ K ∈ T, MeasurableSet K)
    (hdisj : (T : Set (Set (EuclideanSpace ℝ (Fin d)))).Pairwise (AEDisjoint μ))
    (hint : ∀ K ∈ T,
      IntegrableOn (fun x ↦ (u x - u_id x) ^ 2 + ‖gradient (u - u_id) x‖ ^ 2) K μ) :
    ∑ K ∈ T, (h1ErrorNorm μ K u u_id) ^ 2 =
      ∫ x in (⋃ K ∈ T, K), ((u x - u_id x) ^ 2 + ‖gradient (u - u_id) x‖ ^ 2) ∂μ := by
  simp_rw [h1ErrorNorm_sq]
  exact (setIntegral_biUnion_finset_ae μ T _ hmeas hdisj hint).symm

/-- Root-sum-of-squares identity recovering the global $H^1(\bigcup_{K \in T} K)$ error norm from
elementwise `h1ErrorNorm` values. -/
theorem sqrt_sum_h1ErrorNorm_sq_eq_h1ErrorNorm {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (T : Finset (Set (EuclideanSpace ℝ (Fin d))))
    (u u_id : EuclideanSpace ℝ (Fin d) → ℝ) (hmeas : ∀ K ∈ T, MeasurableSet K)
    (hdisj : (T : Set (Set (EuclideanSpace ℝ (Fin d)))).Pairwise (AEDisjoint μ))
    (hint : ∀ K ∈ T,
      IntegrableOn (fun x ↦ (u x - u_id x) ^ 2 + ‖gradient (u - u_id) x‖ ^ 2) K μ) :
    Real.sqrt (∑ K ∈ T, (h1ErrorNorm μ K u u_id) ^ 2) =
      h1ErrorNorm μ (⋃ K ∈ T, K) u u_id := by
  rw [sum_h1ErrorNorm_sq_eq_setIntegral_biUnion μ T u u_id hmeas hdisj hint, h1ErrorNorm_def]

end ErrorIndicators

end Papers.arxiv_2403_14054
