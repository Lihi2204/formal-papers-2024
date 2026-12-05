module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saak Gabriyelyan, "Limited type subsets of
   locally convex spaces", arXiv:2403.02016v1, https://arxiv.org/abs/2403.02016. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2403_02016/README.md.
-/

public import PaperLib.Analysis.LocallyConvex.DirectSum
public import PaperLib.Analysis.LocallyConvex.MackeyTopology
public import Papers.arxiv_2403_02016.OperatorsAndPolars

import Mathlib.Analysis.LocallyConvex.HahnBanach
import Mathlib.Analysis.PSeries
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Elementary Permanence, Duality, and Product/Direct-Sum Theory of `(p, q)`-Limited Sets

Elementary permanence properties, dual-pair invariance, parameter monotonicity, `q < p` degeneracy,
set-family notations, and product / locally convex direct-sum characterizations of `(p, q)`-limited
and `(p, q)`-`ℰ`-limited subsets from Saak Gabriyelyan, *Limited type subsets of locally convex
spaces*, `arXiv:2403.02016v1`:

1. **Permanence, monotonicity, boundedness, degeneracy, and duality**: `p`-barrelled equivalence,
   relations with `(p, q)`-`(V*)`, `(p, q)`-`(EV*)`, and `(p, q)`-`(V)` sets (including the
   semi-reflexive converse), von Neumann boundedness, closure under subsets, finite unions,
   Minkowski sums, scalings, (closed) absolutely convex hulls, and continuous linear images,
   countable-subset and diagonal-sequence criteria, `(p, q)`-monotonicity, dual-pair invariance,
   collapse to `{0}` when `q < p`, and `(p, q)`-limitedness of finite sets when `p ≤ q`.
2. **Set families and products / direct sums**: `pqLimitedSets`, `pLimitedSets`, `limitedSets`,
   `pqELimitedSets`, `pELimitedSets`, `eLimitedSets`, and characterizations on `Π i, E i` and
   `LocallyConvex.LCVSDirectSum ι E`.

## Main declarations

- `Papers.arxiv_2403_02016.isPQLimited_iff_isPQELimited_of_isPBarrelled`,
  `Papers.arxiv_2403_02016.IsPQEVStarSet.isVonNBounded`,
  `Papers.arxiv_2403_02016.IsPQELimited.isVonNBounded`,
  `Papers.arxiv_2403_02016.IsPQLimited.closedAbsConvexHull`,
  `Papers.arxiv_2403_02016.IsPQLimited.image`,
  `Papers.arxiv_2403_02016.isPQLimited_iff_forall_countable`,
  `Papers.arxiv_2403_02016.IsPQLimited.mono_params`,
  `Papers.arxiv_2403_02016.isPQLimited_iff_of_same_dual`,
  `Papers.arxiv_2403_02016.isPQVStarSet_iff_isPQLimited_of_isSemiReflexive`,
  `Papers.arxiv_2403_02016.IsPQLimited.isPQVSet`,
  `Papers.arxiv_2403_02016.IsPQELimited.eq_singleton_zero_of_lt`,
  `Papers.arxiv_2403_02016.isPQLimited_of_finite`,
  `Papers.arxiv_2403_02016.isPQLimited_iff_forall_seq_of_isVonNBounded`
- `Papers.arxiv_2403_02016.pqLimitedSets`, `Papers.arxiv_2403_02016.pqELimitedSets`,
  `Papers.arxiv_2403_02016.isPQLimited_pi_iff`,
  `Papers.arxiv_2403_02016.isPQLimited_locallyConvexDirectSum_iff`

## Source correspondence

`main.tex` (`arXiv:2403.02016v1`):
- Section 1 diagram (`main.tex:365–368`): `IsLimited.isPQLimited_top`,
  `IsPQLimited.isPQLimited_top`, `IsPQLimited.isPQLimited_one_top`, `IsLimited.isPQLimited_one_top`
- `\label{l:limited-set-1}`: `isPQLimited_iff_isPQELimited_of_isPBarrelled`,
  `IsPQELimited.isVonNBounded`, `IsPQLimited.mono`, `IsPQLimited.union`, `IsPQLimited.add`,
  `IsPQLimited.closedAbsConvexHull`, `IsPQLimited.image`, `isPQLimited_iff_forall_countable`,
  `IsPQLimited.mono_params`, `isPQLimited_iff_of_isCompatibleTopology`,
  `isPQVStarSet_iff_isPQLimited_of_isSemiReflexive`, `IsPQLimited.isPQVSet`,
  `IsPQELimited.eq_singleton_zero_of_lt`, `isPQLimited_of_finite`,
  `isPQLimited_iff_forall_seq_of_isVonNBounded`
- `\label{n:limited-set}`: `pqLimitedSets`, `pLimitedSets`, `limitedSets`, `pqELimitedSets`,
  `pELimitedSets`, `eLimitedSets`
- `\label{p:product-sum-limited-set}`: `isPQLimited_pi_iff`, `isPQELimited_pi_iff`,
  `isPQLimited_locallyConvexDirectSum_iff`, `isPQELimited_locallyConvexDirectSum_iff`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2403_02016

open Bornology Filter Function LocallyConvex Metric Set TopologicalSpace Topology
open scoped BigOperators ComplexOrder ENNReal NNReal Pointwise UniformConvergenceCLM ZeroAtInfty

/-! ### 1. Dual Supremum Seminorm Inequalities and Sequence Helpers -/

section DualSupHelpers
section SeminormedRing
variable {𝕜 E : Type*} [SeminormedRing 𝕜] [AddCommMonoid E] [Module 𝕜 E] [TopologicalSpace E]

/-- The extended dual supremum seminorm of `{0}` vanishes. -/
theorem dualSupENorm_singleton_zero (χ : StrongDual 𝕜 E) :
    dualSupENorm ({(0 : E)} : Set E) χ = 0 := by simp
/-- The real dual supremum seminorm of `{0}` vanishes. -/
theorem dualSupNorm_singleton_zero (χ : StrongDual 𝕜 E) :
    dualSupNorm ({(0 : E)} : Set E) χ = 0 := by simp

/-- Subadditivity of `dualSupENorm` over Minkowski sums `A + B`. -/
theorem dualSupENorm_add_le (A B : Set E) (χ : StrongDual 𝕜 E) :
    dualSupENorm (A + B) χ ≤ dualSupENorm A χ + dualSupENorm B χ := by
  rw [dualSupENorm_le_iff]; rintro _ ⟨a, ha, b, hb, rfl⟩
  calc (‖χ (a + b)‖₊ : ℝ≥0∞) = (‖χ a + χ b‖₊ : ℝ≥0∞) := by rw [map_add]
    _ ≤ (‖χ a‖₊ : ℝ≥0∞) + (‖χ b‖₊ : ℝ≥0∞) := by exact_mod_cast nnNorm_add_le (χ a) (χ b)
    _ ≤ dualSupENorm A χ + dualSupENorm B χ := add_le_add (le_dualSupENorm ha) (le_dualSupENorm hb)

/-- Subadditivity of `dualSupNorm` over Minkowski sums `A + B` under finite dual suprema. -/
theorem dualSupNorm_add_le {A B : Set E} {χ : StrongDual 𝕜 E} (hA : dualSupENorm A χ ≠ ⊤)
    (hB : dualSupENorm B χ ≠ ⊤) : dualSupNorm (A + B) χ ≤ dualSupNorm A χ + dualSupNorm B χ := by
  rw [dualSupNorm_def, dualSupNorm_def, dualSupNorm_def, ← ENNReal.toReal_add hA hB]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hA, hB⟩) (dualSupENorm_add_le A B χ)

/-- Submultiplicativity of `dualSupENorm` under scalar multiples `c • A`. -/
theorem dualSupENorm_smul_le (c : 𝕜) (A : Set E) (χ : StrongDual 𝕜 E) :
    dualSupENorm (c • A) χ ≤ (‖c‖₊ : ℝ≥0∞) * dualSupENorm A χ := by
  rw [dualSupENorm_le_iff]; rintro _ ⟨a, ha, rfl⟩
  calc (‖χ (c • a)‖₊ : ℝ≥0∞) = (‖c • χ a‖₊ : ℝ≥0∞) := by rw [map_smul]
    _ ≤ (‖c‖₊ : ℝ≥0∞) * (‖χ a‖₊ : ℝ≥0∞) := by exact_mod_cast nnNorm_smul_le c (χ a)
    _ ≤ (‖c‖₊ : ℝ≥0∞) * dualSupENorm A χ := mul_le_mul_of_nonneg_left (le_dualSupENorm ha) zero_le

/-- Submultiplicativity of `dualSupNorm` under scalar multiples `c • A`. -/
theorem dualSupNorm_smul_le (c : 𝕜) {A : Set E} {χ : StrongDual 𝕜 E} (hA : dualSupENorm A χ ≠ ⊤) :
    dualSupNorm (c • A) χ ≤ ‖c‖ * dualSupNorm A χ := by
  rw [dualSupNorm_def, dualSupNorm_def]
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hA)
    (dualSupENorm_smul_le c A χ)
  rwa [ENNReal.toReal_mul, ENNReal.coe_toReal, coe_nnNorm] at h
end SeminormedRing

@[simp] theorem dualSupENorm_evalStrongDual {𝕜 E : Type*} [NormedField 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [TopologicalSpace E] [ContinuousSMul 𝕜 E] (B : Set (StrongDual 𝕜 E)) (x : E) :
    dualSupENorm B (evalStrongDual 𝕜 E x) = dualEvalSupENorm B x := by
  rw [dualSupENorm_def, dualEvalSupENorm_def]; rfl
@[simp] theorem dualSupNorm_evalStrongDual {𝕜 E : Type*} [NormedField 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [TopologicalSpace E] [ContinuousSMul 𝕜 E] (B : Set (StrongDual 𝕜 E)) (x : E) :
    dualSupNorm B (evalStrongDual 𝕜 E x) = dualEvalSupNorm B x := by
  rw [dualSupNorm_def, dualSupENorm_evalStrongDual, dualEvalSupNorm_def]

private lemma isSeqInLpOrC0_of_nonneg_le {q : ℝ≥0∞} {f g : ℕ → ℝ} (hg : lp.IsSeqInLpOrC0 q g)
    (hf0 : ∀ n, 0 ≤ f n) (hfg : ∀ n, f n ≤ g n) : lp.IsSeqInLpOrC0 q f :=
  hg.norm_le fun n ↦ by
    rw [Real.norm_of_nonneg (hf0 n), Real.norm_of_nonneg ((hf0 n).trans (hfg n))]; exact hfg n

private lemma isSeqInLpOrC0_finset_sum {ι 𝕜 : Type*} [NormedAddCommGroup 𝕜] {q : ℝ≥0∞}
    (s : Finset ι) {f : ι → ℕ → 𝕜} (hf : ∀ i ∈ s, lp.IsSeqInLpOrC0 q (f i)) :
    lp.IsSeqInLpOrC0 q (fun n ↦ ∑ i ∈ s, f i n) := by
  classical
  induction s using Finset.induction with
  | empty => simpa only [Finset.sum_empty, ← Pi.zero_def] using lp.IsSeqInLpOrC0.zero (𝕜 := 𝕜) q
  | insert a s ha ih =>
    exact (funext fun n ↦ Finset.sum_insert ha :
      (fun n ↦ ∑ i ∈ insert a s, f i n) = f a + fun n ↦ ∑ i ∈ s, f i n) ▸
      (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma equicontinuous_comp_clm {𝕜 E F : Type*} [SeminormedRing 𝕜] [AddCommMonoid E]
    [Module 𝕜 E] [TopologicalSpace E] [AddCommMonoid F] [Module 𝕜 F] [TopologicalSpace F]
    {χ : ℕ → StrongDual 𝕜 F} (hχ : Equicontinuous (fun (n : ℕ) (y : F) ↦ χ n y)) (T : E →L[𝕜] F) :
    Equicontinuous (fun (n : ℕ) (x : E) ↦ (χ n).comp T x) := fun x₀ ↦ by
  rw [Metric.equicontinuousAt_iff_right]
  exact fun ε hε ↦ T.continuous.continuousAt.preimage_mem_nhds
    ((Metric.equicontinuousAt_iff_right.1 (hχ (T x₀))) ε hε)

private def DualSeqBound {𝕜 E : Type*} [SeminormedRing 𝕜] [AddCommMonoid E] [Module 𝕜 E]
    [TopologicalSpace E] (q : ℝ≥0∞) (A : Set E) (χ : ℕ → StrongDual 𝕜 E) : Prop :=
  (∀ n, dualSupENorm A (χ n) ≠ ⊤) ∧ lp.IsSeqInLpOrC0 q (fun n ↦ dualSupNorm A (χ n))

section DualSeqBoundAPI
variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  {q : ℝ≥0∞} {A B : Set E} {χ : ℕ → StrongDual 𝕜 E}

private lemma dualSeqBound_empty : DualSeqBound q (∅ : Set E) χ :=
  ⟨fun _ ↦ by simp, by
    simpa only [dualSupNorm_empty, ← Pi.zero_def] using lp.IsSeqInLpOrC0.zero (𝕜 := ℝ) q⟩
private lemma dualSeqBound_singleton_zero : DualSeqBound q ({(0 : E)} : Set E) χ :=
  ⟨fun _ ↦ by simp, by
    simpa only [dualSupNorm_singleton_zero, ← Pi.zero_def] using lp.IsSeqInLpOrC0.zero (𝕜 := ℝ) q⟩
private lemma DualSeqBound.mono (hB : DualSeqBound q B χ) (hAB : A ⊆ B) : DualSeqBound q A χ :=
  ⟨fun n ↦ ne_top_of_le_ne_top (hB.1 n) (dualSupENorm_mono hAB (χ n)),
    isSeqInLpOrC0_of_nonneg_le hB.2 (fun _ ↦ dualSupNorm_nonneg _ _)
      fun n ↦ dualSupNorm_mono hAB (hB.1 n)⟩
private lemma DualSeqBound.union (hA : DualSeqBound q A χ) (hB : DualSeqBound q B χ) :
    DualSeqBound q (A ∪ B) χ :=
  ⟨fun n ↦ by rw [dualSupENorm_union]; exact (sup_lt_iff.2 ⟨(hA.1 n).lt_top, (hB.1 n).lt_top⟩).ne,
    isSeqInLpOrC0_of_nonneg_le (hA.2.add hB.2) (fun _ ↦ dualSupNorm_nonneg _ _) fun n ↦ by
      rw [Pi.add_apply, dualSupNorm_def, dualSupENorm_union, ENNReal.toReal_max (hA.1 n) (hB.1 n),
        ← dualSupNorm_def, ← dualSupNorm_def]
      exact max_le (le_add_of_nonneg_right (dualSupNorm_nonneg _ _))
        (le_add_of_nonneg_left (dualSupNorm_nonneg _ _))⟩
private lemma DualSeqBound.add (hA : DualSeqBound q A χ) (hB : DualSeqBound q B χ) :
    DualSeqBound q (A + B) χ :=
  ⟨fun n ↦ ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hA.1 n, hB.1 n⟩)
      (dualSupENorm_add_le A B (χ n)),
    isSeqInLpOrC0_of_nonneg_le (hA.2.add hB.2) (fun _ ↦ dualSupNorm_nonneg _ _) fun n ↦
      dualSupNorm_add_le (hA.1 n) (hB.1 n)⟩
private lemma DualSeqBound.smul (c : 𝕜) (hA : DualSeqBound q A χ) : DualSeqBound q (c • A) χ :=
  ⟨fun n ↦ ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top (hA.1 n))
      (dualSupENorm_smul_le c A (χ n)),
    isSeqInLpOrC0_of_nonneg_le (hA.2.smul ‖c‖) (fun _ ↦ dualSupNorm_nonneg _ _) fun n ↦
      dualSupNorm_smul_le c (hA.1 n)⟩
private lemma DualSeqBound.closedAbsConvexHull (hA : DualSeqBound q A χ) :
    DualSeqBound q (closedAbsConvexHull 𝕜 A) χ := by
  simpa only [DualSeqBound, dualSupENorm_closedAbsConvexHull, dualSupNorm_closedAbsConvexHull]
    using hA
private lemma DualSeqBound.absConvexHull (hA : DualSeqBound q A χ) :
    DualSeqBound q (absConvexHull 𝕜 A) χ :=
  hA.closedAbsConvexHull.mono absConvexHull_subset_closedAbsConvexHull
private lemma dualSeqBound_biUnion_finset {ι : Type*} (s : Finset ι) {f : ι → Set E}
    (hf : ∀ i ∈ s, DualSeqBound q (f i) χ) : DualSeqBound q (⋃ i ∈ s, f i) χ := by
  classical
  induction s using Finset.induction with
  | empty => simpa using dualSeqBound_empty
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert]
    exact (hf a (Finset.mem_insert_self a s)).union
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
private lemma dualSeqBound_sum_finset {ι : Type*} (s : Finset ι) {f : ι → Set E}
    (hf : ∀ i ∈ s, DualSeqBound q (f i) χ) : DualSeqBound q (∑ i ∈ s, f i) χ := by
  classical
  induction s using Finset.induction with
  | empty => simpa only [Finset.sum_empty, ← Set.singleton_zero] using dualSeqBound_singleton_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
private lemma DualSeqBound.seq_apply (hA : DualSeqBound q A χ) {x : ℕ → E} (hx : ∀ n, x n ∈ A) :
    lp.IsSeqInLpOrC0 q (fun n ↦ ‖χ n (x n)‖) :=
  isSeqInLpOrC0_of_nonneg_le hA.2 (fun _ ↦ norm_nonneg _) fun n ↦
    norm_apply_le_dualSupNorm (hA.1 n) (hx n)

private lemma exists_seq_half_dualSupNorm (hAne : A.Nonempty)
    (hfin : ∀ n, dualSupENorm A (χ n) ≠ ⊤) :
    ∃ x : ℕ → E, (∀ n, x n ∈ A) ∧ ∀ n, (1 / 2 : ℝ) * dualSupNorm A (χ n) ≤ ‖χ n (x n)‖ := by
  obtain ⟨a₀, ha₀⟩ := hAne
  have hex : ∀ n : ℕ, ∃ x ∈ A, (1 / 2 : ℝ) * dualSupNorm A (χ n) ≤ ‖χ n x‖ := fun n ↦ by
    rcases eq_or_lt_of_le (dualSupNorm_nonneg A (χ n)) with h0 | hpos
    · exact ⟨a₀, ha₀, by rw [← h0, mul_zero]; exact norm_nonneg _⟩
    · by_contra! hlt
      linarith [(dualSupNorm_le_iff (hfin n) (by positivity)).2 fun x hx ↦ (hlt x hx).le]
  choose x hx_mem hx_ge using hex; exact ⟨x, hx_mem, hx_ge⟩

private lemma exists_countable_subset_not_dualSeqBound (h : ¬ DualSeqBound q A χ) :
    ∃ C ⊆ A, C.Countable ∧ ¬ DualSeqBound q C χ := by
  have hAne : A.Nonempty := A.eq_empty_or_nonempty.resolve_left fun h0 ↦
    h (h0 ▸ dualSeqBound_empty)
  by_cases hfin : ∀ n, dualSupENorm A (χ n) ≠ ⊤
  · have hnotlp : ¬ lp.IsSeqInLpOrC0 q (fun n ↦ dualSupNorm A (χ n)) := fun hlp ↦ h ⟨hfin, hlp⟩
    obtain ⟨x, hx_mem, hx_ge⟩ := exists_seq_half_dualSupNorm hAne hfin
    refine ⟨Set.range x, Set.range_subset_iff.2 hx_mem, Set.countable_range x, fun ⟨hCfin, hClp⟩ ↦
      hnotlp (isSeqInLpOrC0_of_nonneg_le (hClp.smul (2 : ℝ)) (fun _ ↦ dualSupNorm_nonneg _ _)
        fun n ↦ ?_)⟩
    have hleC := norm_apply_le_dualSupNorm (hCfin n) (Set.mem_range_self n)
    rw [Pi.smul_apply, smul_eq_mul]; linarith [hx_ge n]
  · push Not at hfin; obtain ⟨n₀, hn₀⟩ := hfin
    have hex : ∀ k : ℕ, ∃ x ∈ A, (k : ℝ≥0∞) < (‖χ n₀ x‖₊ : ℝ≥0∞) := fun k ↦ by
      by_contra! hle
      exact ENNReal.natCast_ne_top k (top_le_iff.1 (hn₀ ▸ dualSupENorm_le_iff.2 hle))
    choose x hx_mem hx_gt using hex
    refine ⟨Set.range x, Set.range_subset_iff.2 hx_mem, Set.countable_range x, fun ⟨hCfin, _⟩ ↦ ?_⟩
    obtain ⟨k, hk⟩ := ENNReal.exists_nat_gt (hCfin n₀)
    exact ((hx_gt k).trans_le (le_dualSupENorm (Set.mem_range_self k))).not_gt hk
end DualSeqBoundAPI
end DualSupHelpers

/-! ### 2. Permanence, Parameter Monotonicity, Boundedness, Degeneracy, and Duality -/

section PermanenceAndDuality
section GeneralTVS
variable {𝕜 E F : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] {p p' q q' : ℝ≥0∞} {A B : Set E}

/-- In a `p`-barrelled space, every `(p, q)`-`ℰ`-limited set is `(p, q)`-limited. -/
theorem IsPQELimited.isPQLimited_of_isPBarrelled [IsPBarrelled 𝕜 p E]
    (hA : IsPQELimited 𝕜 p q A) : IsPQLimited 𝕜 p q A :=
  isPQLimited_iff.2 fun χ hχ ↦
    isPQELimited_iff.1 hA χ (IsPBarrelled.equicontinuous_of_isWeakStarPSummable χ hχ) hχ
/-- In a `p`-barrelled space, `(p, q)`-limitedness and `(p, q)`-`ℰ`-limitedness coincide. -/
theorem isPQLimited_iff_isPQELimited_of_isPBarrelled [IsPBarrelled 𝕜 p E] :
    IsPQLimited 𝕜 p q A ↔ IsPQELimited 𝕜 p q A :=
  ⟨IsPQLimited.isPQELimited, IsPQELimited.isPQLimited_of_isPBarrelled⟩
/-- In a `c₀`-barrelled space, limitedness and `ℰ`-limitedness coincide. -/
theorem isLimited_iff_isELimited_of_isC0Barrelled [IsC0Barrelled 𝕜 E] :
    IsLimited 𝕜 A ↔ IsELimited 𝕜 A := by
  rw [isLimited_iff, isELimited_iff]; exact isPQLimited_iff_isPQELimited_of_isPBarrelled
/-- Every `(p, q)`-`(V*)` set is a `(p, q)`-`(EV*)` set. -/
theorem IsPQVStarSet.isPQEVStarSet (hA : IsPQVStarSet 𝕜 p q A) : IsPQEVStarSet 𝕜 p q A :=
  isPQEVStarSet_iff.2 fun χ _ hχ ↦ isPQVStarSet_iff.1 hA χ hχ
/-- Under continuous scalar multiplication, every `(p, q)`-limited set is `(p, q)`-`(V*)`. -/
theorem IsPQLimited.isPQVStarSet [ContinuousSMul 𝕜 E] (hA : IsPQLimited 𝕜 p q A) :
    IsPQVStarSet 𝕜 p q A := isPQVStarSet_iff.2 fun χ hχ ↦
  isPQLimited_iff.1 hA χ (isWeakStarPSummable_of_isWeaklyPSummable_strongDual hχ)
/-- Under continuous scalar multiplication, every `(p, q)`-`ℰ`-limited set is `(p, q)`-`(EV*)`. -/
theorem IsPQELimited.isPQEVStarSet [ContinuousSMul 𝕜 E] (hA : IsPQELimited 𝕜 p q A) :
    IsPQEVStarSet 𝕜 p q A := isPQEVStarSet_iff.2 fun χ heq hχ ↦
  isPQELimited_iff.1 hA χ heq (isWeakStarPSummable_of_isWeaklyPSummable_strongDual hχ)

/-- On a semi-reflexive space with continuous scalar multiplication, weak and weak-`*`
`p`-summability in `StrongDual 𝕜 E` coincide. -/
theorem isWeaklyPSummable_strongDual_iff_isWeakStarPSummable [ContinuousSMul 𝕜 E]
    [IsSemiReflexive 𝕜 E] {χ : ℕ → StrongDual 𝕜 E} :
    WeakSpace.IsWeaklyPSummable 𝕜 p χ ↔ WeakDual.IsWeakStarPSummable 𝕜 p χ := by
  refine ⟨isWeakStarPSummable_of_isWeaklyPSummable_strongDual, fun hχ Φ ↦ ?_⟩
  obtain ⟨x, hx⟩ := IsSemiReflexive.surjective_evalStrongDual (𝕜 := 𝕜) (E := E) Φ
  simpa only [← hx, evalStrongDual_apply] using hχ x
/-- In a semi-reflexive space, every `(p, q)`-`(V*)` set is `(p, q)`-limited. -/
theorem IsPQVStarSet.isPQLimited_of_isSemiReflexive [ContinuousSMul 𝕜 E] [IsSemiReflexive 𝕜 E]
    (hA : IsPQVStarSet 𝕜 p q A) : IsPQLimited 𝕜 p q A := isPQLimited_iff.2 fun χ hχ ↦
  isPQVStarSet_iff.1 hA χ (isWeaklyPSummable_strongDual_iff_isWeakStarPSummable.2 hχ)
/-- In a semi-reflexive space, `(p, q)`-`(V*)` and `(p, q)`-limited sets coincide. -/
theorem isPQVStarSet_iff_isPQLimited_of_isSemiReflexive [ContinuousSMul 𝕜 E] [IsSemiReflexive 𝕜 E] :
    IsPQVStarSet 𝕜 p q A ↔ IsPQLimited 𝕜 p q A :=
  ⟨IsPQVStarSet.isPQLimited_of_isSemiReflexive, IsPQLimited.isPQVStarSet⟩
/-- In a semi-reflexive space, `(p, q)`-`(EV*)` and `(p, q)`-`ℰ`-limited sets coincide. -/
theorem isPQEVStarSet_iff_isPQELimited_of_isSemiReflexive [ContinuousSMul 𝕜 E]
    [IsSemiReflexive 𝕜 E] : IsPQEVStarSet 𝕜 p q A ↔ IsPQELimited 𝕜 p q A :=
  ⟨fun hA ↦ isPQELimited_iff.2 fun χ heq hχ ↦
      isPQEVStarSet_iff.1 hA χ heq (isWeaklyPSummable_strongDual_iff_isWeakStarPSummable.2 hχ),
    IsPQELimited.isPQEVStarSet⟩

@[simp] theorem isPQLimited_singleton_zero : IsPQLimited 𝕜 p q ({(0 : E)} : Set E) :=
  isPQLimited_iff.2 fun _ _ ↦ dualSeqBound_singleton_zero
@[simp] theorem isPQELimited_singleton_zero : IsPQELimited 𝕜 p q ({(0 : E)} : Set E) :=
  isPQELimited_iff.2 fun _ _ _ ↦ dualSeqBound_singleton_zero
/-- `(p, q)`-limitedness is hereditary under subsets. -/
theorem IsPQLimited.mono (hB : IsPQLimited 𝕜 p q B) (hAB : A ⊆ B) : IsPQLimited 𝕜 p q A :=
  isPQLimited_iff.2 fun χ hχ ↦ DualSeqBound.mono (isPQLimited_iff.1 hB χ hχ) hAB
/-- `(p, q)`-`ℰ`-limitedness is hereditary under subsets. -/
theorem IsPQELimited.mono (hB : IsPQELimited 𝕜 p q B) (hAB : A ⊆ B) : IsPQELimited 𝕜 p q A :=
  isPQELimited_iff.2 fun χ heq hχ ↦ DualSeqBound.mono (isPQELimited_iff.1 hB χ heq hχ) hAB
/-- `(p, q)`-limited sets are closed under binary unions. -/
theorem IsPQLimited.union (hA : IsPQLimited 𝕜 p q A) (hB : IsPQLimited 𝕜 p q B) :
    IsPQLimited 𝕜 p q (A ∪ B) := isPQLimited_iff.2 fun χ hχ ↦
  DualSeqBound.union (isPQLimited_iff.1 hA χ hχ) (isPQLimited_iff.1 hB χ hχ)
/-- `(p, q)`-`ℰ`-limited sets are closed under binary unions. -/
theorem IsPQELimited.union (hA : IsPQELimited 𝕜 p q A) (hB : IsPQELimited 𝕜 p q B) :
    IsPQELimited 𝕜 p q (A ∪ B) := isPQELimited_iff.2 fun χ heq hχ ↦
  DualSeqBound.union (isPQELimited_iff.1 hA χ heq hχ) (isPQELimited_iff.1 hB χ heq hχ)
/-- `(p, q)`-limited sets are closed under `Finset`-indexed unions. -/
theorem isPQLimited_biUnion_finset {ι : Type*} (s : Finset ι) {f : ι → Set E}
    (hf : ∀ i ∈ s, IsPQLimited 𝕜 p q (f i)) : IsPQLimited 𝕜 p q (⋃ i ∈ s, f i) :=
  isPQLimited_iff.2 fun χ hχ ↦ dualSeqBound_biUnion_finset s fun i hi ↦
    isPQLimited_iff.1 (hf i hi) χ hχ
/-- `(p, q)`-`ℰ`-limited sets are closed under `Finset`-indexed unions. -/
theorem isPQELimited_biUnion_finset {ι : Type*} (s : Finset ι) {f : ι → Set E}
    (hf : ∀ i ∈ s, IsPQELimited 𝕜 p q (f i)) : IsPQELimited 𝕜 p q (⋃ i ∈ s, f i) :=
  isPQELimited_iff.2 fun χ heq hχ ↦ dualSeqBound_biUnion_finset s fun i hi ↦
    isPQELimited_iff.1 (hf i hi) χ heq hχ
/-- `(p, q)`-limited sets are closed under `Set.Finite`-indexed unions. -/
theorem isPQLimited_biUnion {ι : Type*} {s : Set ι} (hs : s.Finite) {f : ι → Set E}
    (hf : ∀ i ∈ s, IsPQLimited 𝕜 p q (f i)) : IsPQLimited 𝕜 p q (⋃ i ∈ s, f i) := by
  simpa only [Set.Finite.mem_toFinset] using
    isPQLimited_biUnion_finset hs.toFinset fun i hi ↦ hf i (hs.mem_toFinset.1 hi)
/-- `(p, q)`-`ℰ`-limited sets are closed under `Set.Finite`-indexed unions. -/
theorem isPQELimited_biUnion {ι : Type*} {s : Set ι} (hs : s.Finite) {f : ι → Set E}
    (hf : ∀ i ∈ s, IsPQELimited 𝕜 p q (f i)) : IsPQELimited 𝕜 p q (⋃ i ∈ s, f i) := by
  simpa only [Set.Finite.mem_toFinset] using
    isPQELimited_biUnion_finset hs.toFinset fun i hi ↦ hf i (hs.mem_toFinset.1 hi)
/-- `(p, q)`-limited sets are closed under Minkowski addition `A + B`. -/
theorem IsPQLimited.add (hA : IsPQLimited 𝕜 p q A) (hB : IsPQLimited 𝕜 p q B) :
    IsPQLimited 𝕜 p q (A + B) := isPQLimited_iff.2 fun χ hχ ↦
  DualSeqBound.add (isPQLimited_iff.1 hA χ hχ) (isPQLimited_iff.1 hB χ hχ)
/-- `(p, q)`-`ℰ`-limited sets are closed under Minkowski addition `A + B`. -/
theorem IsPQELimited.add (hA : IsPQELimited 𝕜 p q A) (hB : IsPQELimited 𝕜 p q B) :
    IsPQELimited 𝕜 p q (A + B) := isPQELimited_iff.2 fun χ heq hχ ↦
  DualSeqBound.add (isPQELimited_iff.1 hA χ heq hχ) (isPQELimited_iff.1 hB χ heq hχ)
/-- `(p, q)`-limited sets are closed under finite Minkowski sums. -/
theorem isPQLimited_sum_finset {ι : Type*} (s : Finset ι) {f : ι → Set E}
    (hf : ∀ i ∈ s, IsPQLimited 𝕜 p q (f i)) : IsPQLimited 𝕜 p q (∑ i ∈ s, f i) :=
  isPQLimited_iff.2 fun χ hχ ↦ dualSeqBound_sum_finset s fun i hi ↦ isPQLimited_iff.1 (hf i hi) χ hχ
/-- `(p, q)`-`ℰ`-limited sets are closed under finite Minkowski sums. -/
theorem isPQELimited_sum_finset {ι : Type*} (s : Finset ι) {f : ι → Set E}
    (hf : ∀ i ∈ s, IsPQELimited 𝕜 p q (f i)) : IsPQELimited 𝕜 p q (∑ i ∈ s, f i) :=
  isPQELimited_iff.2 fun χ heq hχ ↦ dualSeqBound_sum_finset s fun i hi ↦
    isPQELimited_iff.1 (hf i hi) χ heq hχ
/-- `(p, q)`-limited sets are closed under scalar multiples `c • A`. -/
theorem IsPQLimited.smul (c : 𝕜) (hA : IsPQLimited 𝕜 p q A) : IsPQLimited 𝕜 p q (c • A) :=
  isPQLimited_iff.2 fun χ hχ ↦ DualSeqBound.smul c (isPQLimited_iff.1 hA χ hχ)
/-- `(p, q)`-`ℰ`-limited sets are closed under scalar multiples `c • A`. -/
theorem IsPQELimited.smul (c : 𝕜) (hA : IsPQELimited 𝕜 p q A) : IsPQELimited 𝕜 p q (c • A) :=
  isPQELimited_iff.2 fun χ heq hχ ↦ DualSeqBound.smul c (isPQELimited_iff.1 hA χ heq hχ)
/-- `(p, q)`-limited sets are closed under `closedAbsConvexHull 𝕜`. -/
theorem IsPQLimited.closedAbsConvexHull (hA : IsPQLimited 𝕜 p q A) :
    IsPQLimited 𝕜 p q (closedAbsConvexHull 𝕜 A) :=
  isPQLimited_iff.2 fun χ hχ ↦ DualSeqBound.closedAbsConvexHull (isPQLimited_iff.1 hA χ hχ)
/-- `(p, q)`-`ℰ`-limited sets are closed under `closedAbsConvexHull 𝕜`. -/
theorem IsPQELimited.closedAbsConvexHull (hA : IsPQELimited 𝕜 p q A) :
    IsPQELimited 𝕜 p q (closedAbsConvexHull 𝕜 A) := isPQELimited_iff.2 fun χ heq hχ ↦
  DualSeqBound.closedAbsConvexHull (isPQELimited_iff.1 hA χ heq hχ)
/-- `(p, q)`-limited sets are closed under `absConvexHull 𝕜`. -/
theorem IsPQLimited.absConvexHull (hA : IsPQLimited 𝕜 p q A) :
    IsPQLimited 𝕜 p q (absConvexHull 𝕜 A) :=
  isPQLimited_iff.2 fun χ hχ ↦ DualSeqBound.absConvexHull (isPQLimited_iff.1 hA χ hχ)
/-- `(p, q)`-`ℰ`-limited sets are closed under `absConvexHull 𝕜`. -/
theorem IsPQELimited.absConvexHull (hA : IsPQELimited 𝕜 p q A) :
    IsPQELimited 𝕜 p q (absConvexHull 𝕜 A) :=
  isPQELimited_iff.2 fun χ heq hχ ↦ DualSeqBound.absConvexHull (isPQELimited_iff.1 hA χ heq hχ)
/-- Continuous linear images of `(p, q)`-limited sets are `(p, q)`-limited. -/
theorem IsPQLimited.image (hA : IsPQLimited 𝕜 p q A) (T : E →L[𝕜] F) :
    IsPQLimited 𝕜 p q (T '' A) := isPQLimited_iff.2 fun χ hχ ↦ by
  simpa only [dualSupENorm_image_clm, dualSupNorm_image_clm] using
    isPQLimited_iff.1 hA _ (hχ.comp_clm T)
/-- Continuous linear images of `(p, q)`-`ℰ`-limited sets are `(p, q)`-`ℰ`-limited. -/
theorem IsPQELimited.image (hA : IsPQELimited 𝕜 p q A) (T : E →L[𝕜] F) :
    IsPQELimited 𝕜 p q (T '' A) := isPQELimited_iff.2 fun χ heq hχ ↦ by
  simpa only [dualSupENorm_image_clm, dualSupNorm_image_clm] using
    isPQELimited_iff.1 hA _ (equicontinuous_comp_clm heq T) (hχ.comp_clm T)
/-- Every `(p, q)`-limited subset of a `𝕜`-submodule `H ≤ E` has `(p, q)`-limited image in `E`. -/
theorem IsPQLimited.image_subtypeVal {H : Submodule 𝕜 E} {S : Set H}
    (hS : IsPQLimited 𝕜 p q S) : IsPQLimited 𝕜 p q ((Subtype.val : H → E) '' S) :=
  hS.image H.subtypeL
/-- Every `(p, q)`-`ℰ`-limited subset of `H ≤ E` has `(p, q)`-`ℰ`-limited image in `E`. -/
theorem IsPQELimited.image_subtypeVal {H : Submodule 𝕜 E} {S : Set H}
    (hS : IsPQELimited 𝕜 p q S) : IsPQELimited 𝕜 p q ((Subtype.val : H → E) '' S) :=
  hS.image H.subtypeL

/-- A subset `A ⊆ E` is `(p, q)`-limited iff every countable subset of `A` is `(p, q)`-limited. -/
theorem isPQLimited_iff_forall_countable :
    IsPQLimited 𝕜 p q A ↔ ∀ C ⊆ A, C.Countable → IsPQLimited 𝕜 p q C := by
  refine ⟨fun hA _ hCA _ ↦ hA.mono hCA, fun h ↦ isPQLimited_iff.2 fun χ hχ ↦ ?_⟩
  by_contra hnot; obtain ⟨C, hCA, hCcnt, hCnot⟩ := exists_countable_subset_not_dualSeqBound hnot
  exact hCnot (isPQLimited_iff.1 (h C hCA hCcnt) χ hχ)
/-- `A ⊆ E` is `(p, q)`-`ℰ`-limited iff every countable subset of `A` is `(p, q)`-`ℰ`-limited. -/
theorem isPQELimited_iff_forall_countable :
    IsPQELimited 𝕜 p q A ↔ ∀ C ⊆ A, C.Countable → IsPQELimited 𝕜 p q C := by
  refine ⟨fun hA _ hCA _ ↦ hA.mono hCA, fun h ↦ isPQELimited_iff.2 fun χ heq hχ ↦ ?_⟩
  by_contra hnot; obtain ⟨C, hCA, hCcnt, hCnot⟩ := exists_countable_subset_not_dualSeqBound hnot
  exact hCnot (isPQELimited_iff.1 (h C hCA hCcnt) χ heq hχ)

/-- If `p' ≤ p` and `q ≤ q'`, every `(p, q)`-limited set is `(p', q')`-limited. -/
theorem IsPQLimited.mono_params (hA : IsPQLimited 𝕜 p q A) (hp : p' ≤ p) (hq : q ≤ q') :
    IsPQLimited 𝕜 p' q' A := isPQLimited_iff.2 fun χ hχ ↦
  let ⟨hfin, hlp⟩ := isPQLimited_iff.1 hA χ (hχ.mono hp); ⟨hfin, hlp.mono hq⟩
/-- If `p' ≤ p` and `q ≤ q'`, every `(p, q)`-`ℰ`-limited set is `(p', q')`-`ℰ`-limited. -/
theorem IsPQELimited.mono_params (hA : IsPQELimited 𝕜 p q A) (hp : p' ≤ p) (hq : q ≤ q') :
    IsPQELimited 𝕜 p' q' A := isPQELimited_iff.2 fun χ heq hχ ↦
  let ⟨hfin, hlp⟩ := isPQELimited_iff.1 hA χ heq (hχ.mono hp); ⟨hfin, hlp.mono hq⟩
/-- Every limited set is `(p, ∞)`-limited for all `p`. -/
theorem IsLimited.isPQLimited_top (hA : IsLimited 𝕜 A) (p : ℝ≥0∞) : IsPQLimited 𝕜 p ∞ A :=
  (isLimited_iff.1 hA).mono_params le_top le_rfl
/-- Every `ℰ`-limited set is `(p, ∞)`-`ℰ`-limited for all `p`. -/
theorem IsELimited.isPQELimited_top (hA : IsELimited 𝕜 A) (p : ℝ≥0∞) : IsPQELimited 𝕜 p ∞ A :=
  (isELimited_iff.1 hA).mono_params le_top le_rfl
/-- Every `(p, q)`-limited set is `(p, ∞)`-limited. -/
theorem IsPQLimited.isPQLimited_top (hA : IsPQLimited 𝕜 p q A) : IsPQLimited 𝕜 p ∞ A :=
  hA.mono_params le_rfl le_top
/-- Every `(p, q)`-`ℰ`-limited set is `(p, ∞)`-`ℰ`-limited. -/
theorem IsPQELimited.isPQELimited_top (hA : IsPQELimited 𝕜 p q A) : IsPQELimited 𝕜 p ∞ A :=
  hA.mono_params le_rfl le_top
/-- For `1 ≤ p`, every `(p, q)`-limited set is `(1, ∞)`-limited. -/
theorem IsPQLimited.isPQLimited_one_top (hp : 1 ≤ p) (hA : IsPQLimited 𝕜 p q A) :
    IsPQLimited 𝕜 1 ∞ A := hA.mono_params hp le_top
/-- For `1 ≤ p`, every `(p, q)`-`ℰ`-limited set is `(1, ∞)`-`ℰ`-limited. -/
theorem IsPQELimited.isPQELimited_one_top (hp : 1 ≤ p) (hA : IsPQELimited 𝕜 p q A) :
    IsPQELimited 𝕜 1 ∞ A := hA.mono_params hp le_top
/-- Every limited set is `(1, ∞)`-limited. -/
theorem IsLimited.isPQLimited_one_top (hA : IsLimited 𝕜 A) : IsPQLimited 𝕜 1 ∞ A :=
  hA.isPQLimited_top 1
/-- Every `ℰ`-limited set is `(1, ∞)`-`ℰ`-limited. -/
theorem IsELimited.isPQELimited_one_top (hA : IsELimited 𝕜 A) : IsPQELimited 𝕜 1 ∞ A :=
  hA.isPQELimited_top 1

/-- Every `(p, q)`-limited subset of `StrongDual 𝕜 E` is a `(p, q)`-`(V)` set. -/
theorem IsPQLimited.isPQVSet [ContinuousSMul 𝕜 E] {S : Set (StrongDual 𝕜 E)}
    (hS : IsPQLimited 𝕜 p q S) : IsPQVSet 𝕜 p q S := isPQVSet_iff.2 fun x hx ↦ by
  simpa only [dualSupENorm_evalStrongDual, dualSupNorm_evalStrongDual] using
    isPQLimited_iff.1 hS (fun n ↦ evalStrongDual 𝕜 E (x n)) fun φ ↦ hx φ
/-- Every limited subset of `StrongDual 𝕜 E` is a `(V)` set. -/
theorem IsLimited.isVSet [ContinuousSMul 𝕜 E] {S : Set (StrongDual 𝕜 E)} (hS : IsLimited 𝕜 S) :
    IsVSet 𝕜 S := isVSet_iff.2 hS.isPQLimited_one_top.isPQVSet

/-- If `p ≤ q`, every singleton `{x}` is `(p, q)`-limited. -/
theorem isPQLimited_singleton (hpq : p ≤ q) (x : E) : IsPQLimited 𝕜 p q ({x} : Set E) :=
  isPQLimited_iff.2 fun _ hχ ↦ ⟨fun _ ↦ by simp, by
    simpa only [dualSupNorm_singleton] using lp.isSeqInLpOrC0_norm_iff.2 ((hχ x).mono hpq)⟩
/-- If `p ≤ q`, every singleton `{x}` is `(p, q)`-`ℰ`-limited. -/
theorem isPQELimited_singleton (hpq : p ≤ q) (x : E) : IsPQELimited 𝕜 p q ({x} : Set E) :=
  (isPQLimited_singleton hpq x).isPQELimited
/-- If `p ≤ q`, every finite subset `A ⊆ E` is `(p, q)`-limited. -/
theorem isPQLimited_of_finite (hpq : p ≤ q) (hA : A.Finite) : IsPQLimited 𝕜 p q A :=
  Set.biUnion_of_singleton A ▸ isPQLimited_biUnion hA fun x _ ↦ isPQLimited_singleton hpq x
/-- If `p ≤ q`, every finite subset `A ⊆ E` is `(p, q)`-`ℰ`-limited. -/
theorem isPQELimited_of_finite (hpq : p ≤ q) (hA : A.Finite) : IsPQELimited 𝕜 p q A :=
  (isPQLimited_of_finite hpq hA).isPQELimited

private lemma dualSeqBound_of_forall_seq (hAne : A.Nonempty) (hAbdd : IsVonNBounded 𝕜 A)
    {χ : ℕ → StrongDual 𝕜 E}
    (h : ∀ x : ℕ → E, (∀ n, x n ∈ A) → lp.IsSeqInLpOrC0 q (fun n ↦ ‖χ n (x n)‖)) :
    DualSeqBound q A χ := by
  have hfin : ∀ n, dualSupENorm A (χ n) ≠ ⊤ :=
    fun n ↦ dualSupENorm_ne_top_of_isVonNBounded hAbdd (χ n)
  obtain ⟨x, hx_mem, hx_ge⟩ := exists_seq_half_dualSupNorm hAne hfin
  refine ⟨hfin, isSeqInLpOrC0_of_nonneg_le ((h x hx_mem).smul (2 : ℝ))
    (fun _ ↦ dualSupNorm_nonneg _ _) fun n ↦ ?_⟩
  rw [Pi.smul_apply, smul_eq_mul]; linarith [hx_ge n]

/-- A von Neumann bounded subset `A ⊆ E` is `(p, q)`-limited iff `(‖χ n (x n)‖) ∈ ℓ_q / c₀` for
every sequence `x` in `A` and weak-`*` `p`-summable sequence `χ`. -/
theorem isPQLimited_iff_forall_seq_of_isVonNBounded (hAbdd : IsVonNBounded 𝕜 A) :
    IsPQLimited 𝕜 p q A ↔ ∀ x : ℕ → E, (∀ n, x n ∈ A) → ∀ χ : ℕ → StrongDual 𝕜 E,
      WeakDual.IsWeakStarPSummable 𝕜 p χ → lp.IsSeqInLpOrC0 q (fun n ↦ ‖χ n (x n)‖) := by
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · exact ⟨fun _ x hx ↦ False.elim (hx 0), fun _ ↦ isPQLimited_empty⟩
  · exact ⟨fun hA _ hx χ hχ ↦ DualSeqBound.seq_apply (isPQLimited_iff.1 hA χ hχ) hx,
      fun h ↦ isPQLimited_iff.2 fun χ hχ ↦
        dualSeqBound_of_forall_seq hAne hAbdd fun x hx ↦ h x hx χ hχ⟩
/-- A von Neumann bounded subset `A ⊆ E` is `(p, q)`-`ℰ`-limited iff `(‖χ n (x n)‖) ∈ ℓ_q / c₀` for
every sequence `x` in `A` and equicontinuous weak-`*` `p`-summable `χ`. -/
theorem isPQELimited_iff_forall_seq_of_isVonNBounded (hAbdd : IsVonNBounded 𝕜 A) :
    IsPQELimited 𝕜 p q A ↔ ∀ x : ℕ → E, (∀ n, x n ∈ A) → ∀ χ : ℕ → StrongDual 𝕜 E,
      Equicontinuous (fun (n : ℕ) (y : E) ↦ χ n y) → WeakDual.IsWeakStarPSummable 𝕜 p χ →
        lp.IsSeqInLpOrC0 q (fun n ↦ ‖χ n (x n)‖) := by
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · exact ⟨fun _ x hx ↦ False.elim (hx 0), fun _ ↦ isPQELimited_empty⟩
  · exact ⟨fun hA _ hx χ heq hχ ↦ DualSeqBound.seq_apply (isPQELimited_iff.1 hA χ heq hχ) hx,
      fun h ↦ isPQELimited_iff.2 fun χ heq hχ ↦
        dualSeqBound_of_forall_seq hAne hAbdd fun x hx ↦ h x hx χ heq hχ⟩
end GeneralTVS

private lemma equicontinuous_and_isWeaklyPSummable_smul {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E]
    {p : ℝ≥0∞} (χ : StrongDual 𝕜 E) {r : ℕ → ℝ} (hr0 : ∀ n, 0 ≤ r n) (hr1 : ∀ n, r n ≤ 1)
    (hrp : lp.IsSeqInLpOrC0 p r) :
    Equicontinuous (fun (n : ℕ) (x : E) ↦ ((r n : 𝕜) • χ) x) ∧
      WeakSpace.IsWeaklyPSummable 𝕜 p (fun n ↦ (r n : 𝕜) • χ) := by
  refine ⟨equicontinuous_seq_iff_exists_mem_nhds_polar.2 ⟨χ ⁻¹' Metric.closedBall (0 : 𝕜) 1,
    χ.continuous.continuousAt.preimage_mem_nhds
      (by simpa only [map_zero] using Metric.closedBall_mem_nhds (0 : 𝕜) one_pos),
    fun n x hx ↦ ?_⟩, fun Φ ↦ ?_⟩
  · have hx1 : ‖χ x‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
    change ‖(r n : 𝕜) • χ x‖ ≤ 1; rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (hr0 n)]
    exact (mul_le_mul (hr1 n) hx1 (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  · refine (hrp.smul ‖Φ χ‖).norm_le fun n ↦ ?_
    rw [Pi.smul_apply, smul_eq_mul, Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (hr0 n)),
      map_smul, smul_eq_mul, norm_mul, RCLike.norm_ofReal, abs_of_nonneg (hr0 n), mul_comm]

section LocallyConvexClauses
variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
  [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E] [LocallyConvexSpace ℝ E]
  {p q : ℝ≥0∞} {A : Set E}

/-- For `1 ≤ p`, every `(p, q)`-`(EV*)` subset of a locally convex space is von Neumann bounded. -/
theorem IsPQEVStarSet.isVonNBounded (hp : 1 ≤ p) (hA : IsPQEVStarSet 𝕜 p q A) :
    IsVonNBounded 𝕜 A := by
  rw [Bornology.isVonNBounded_iff_forall_strongDual_isBounded]; intro χ; by_contra hunb
  have hex : ∀ n : ℕ, ∃ a ∈ A, ((n : ℝ) + 1) ^ 3 < ‖χ a‖ := fun n ↦ by
    by_contra! hle; exact hunb (isBounded_iff_forall_norm_le.2
      ⟨((n : ℝ) + 1) ^ 3, by rintro _ ⟨a, ha, rfl⟩; exact hle a ha⟩)
  choose a ha_mem ha_gt using hex
  let r : ℕ → ℝ := fun n ↦ (((n : ℝ) + 1) ^ 2)⁻¹
  have hr0 (n : ℕ) : 0 ≤ r n := by positivity
  have hr1 (n : ℕ) : r n ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
  have hr_lp1 : lp.IsSeqInLpOrC0 1 r := lp.IsSeqInLpOrC0.of_ne_top ENNReal.one_ne_top (memℓp_gen
    (((summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)).congr fun n ↦ by
      rw [ENNReal.toReal_one, Real.rpow_one, Real.norm_of_nonneg (hr0 n), Nat.cast_add,
        Nat.cast_one, one_div]))
  obtain ⟨heq, hweak⟩ := equicontinuous_and_isWeaklyPSummable_smul χ hr0 hr1 (hr_lp1.mono hp)
  obtain ⟨hfin, hlp⟩ := isPQEVStarSet_iff.1 hA _ heq hweak
  obtain ⟨M, hM⟩ := hlp.bddAbove; obtain ⟨N, hNM⟩ := exists_nat_gt M
  have hleM : dualSupNorm A ((r N : 𝕜) • χ) ≤ M := by
    simpa only [Real.norm_of_nonneg (dualSupNorm_nonneg _ _)] using hM ⟨N, rfl⟩
  have hpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hgeN : (N : ℝ) + 1 < dualSupNorm A ((r N : 𝕜) • χ) :=
    calc (N : ℝ) + 1 = r N * ((N : ℝ) + 1) ^ 3 := by dsimp only [r]; field_simp [hpos.ne']
      _ < r N * ‖χ (a N)‖ := mul_lt_mul_of_pos_left (ha_gt N) (by positivity)
      _ = ‖((r N : 𝕜) • χ) (a N)‖ := by
          change _ = ‖(r N : 𝕜) • χ (a N)‖
          rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (hr0 N)]
      _ ≤ dualSupNorm A ((r N : 𝕜) • χ) := norm_apply_le_dualSupNorm (hfin N) (ha_mem N)
  linarith
/-- For `1 ≤ p`, every `(p, q)`-`(V*)` subset of a locally convex space is von Neumann bounded. -/
theorem IsPQVStarSet.isVonNBounded (hp : 1 ≤ p) (hA : IsPQVStarSet 𝕜 p q A) :
    IsVonNBounded 𝕜 A := hA.isPQEVStarSet.isVonNBounded hp
/-- For `1 ≤ p`, every `(p, q)`-`ℰ`-limited subset of an LCS is von Neumann bounded. -/
theorem IsPQELimited.isVonNBounded (hp : 1 ≤ p) (hA : IsPQELimited 𝕜 p q A) :
    IsVonNBounded 𝕜 A := hA.isPQEVStarSet.isVonNBounded hp
/-- For `1 ≤ p`, every `(p, q)`-limited subset of a locally convex space is von Neumann bounded. -/
theorem IsPQLimited.isVonNBounded (hp : 1 ≤ p) (hA : IsPQLimited 𝕜 p q A) :
    IsVonNBounded 𝕜 A := hA.isPQELimited.isVonNBounded hp

/-- In a Hausdorff LCS, if `1 ≤ q < p`, every `(p, q)`-`(EV*)` subset `A` satisfies `A ⊆ {0}`. -/
theorem IsPQEVStarSet.subset_singleton_zero_of_lt [T2Space E] (hq : 1 ≤ q) (hqp : q < p)
    (hA : IsPQEVStarSet 𝕜 p q A) : A ⊆ {(0 : E)} := by
  have : SeparatingDual 𝕜 E := LocallyConvex.separatingDual_of_locallyConvex_t1
  intro x hxA; rw [Set.mem_singleton_iff]; by_contra hx0
  obtain ⟨ψ, hψ⟩ := SeparatingDual.exists_ne_zero (R := 𝕜) hx0
  let χ : StrongDual 𝕜 E := (ψ x)⁻¹ • ψ
  have hχx : χ x = 1 := by simp [χ, inv_mul_cancel₀ hψ]
  have hq_ne_top : q ≠ ∞ := hqp.ne_top
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hq).ne' hq_ne_top
  let r : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1) ^ (-(1 / q.toReal))
  have hr_pos (n : ℕ) : 0 < r n := Real.rpow_pos_of_pos (by positivity) _
  have hr_le_one (n : ℕ) : r n ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Nat.cast_nonneg (α := ℝ) n])
      (neg_nonpos.2 (div_nonneg zero_le_one hq_pos.le))
  have hr_not_q : ¬ lp.IsSeqInLpOrC0 q r := by
    rw [lp.isSeqInLpOrC0_of_ne_top hq_ne_top]; intro hmem
    refine Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).1
      ((hmem.summable hq_pos).congr fun n ↦ ?_))
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [Real.norm_of_nonneg (hr_pos n).le]; dsimp only [r]
    rw [← Real.rpow_mul hn.le, neg_mul, one_div_mul_cancel hq_pos.ne', Real.rpow_neg_one,
      Nat.cast_add, Nat.cast_one, one_div]
  have hr_in_p : lp.IsSeqInLpOrC0 p r := by
    rcases eq_or_ne p ∞ with rfl | hp_ne_top
    · exact lp.IsSeqInLpOrC0.of_top ((tendsto_rpow_neg_atTop (div_pos one_pos hq_pos)).comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    · have hgt1 : 1 < p.toReal / q.toReal :=
        (one_lt_div hq_pos).2 (ENNReal.toReal_strict_mono hp_ne_top hqp)
      refine lp.IsSeqInLpOrC0.of_ne_top hp_ne_top (memℓp_gen
        (((summable_nat_add_iff 1).2 (Real.summable_one_div_nat_rpow.2 hgt1)).congr fun n ↦ ?_))
      have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      rw [Real.norm_of_nonneg (hr_pos n).le]; dsimp only [r]
      rw [← Real.rpow_mul hn.le, show -(1 / q.toReal) * p.toReal = -(p.toReal / q.toReal) by ring,
        Real.rpow_neg hn.le, Nat.cast_add, Nat.cast_one, one_div]
  obtain ⟨heq, hweak⟩ :=
    equicontinuous_and_isWeaklyPSummable_smul χ (fun n ↦ (hr_pos n).le) hr_le_one hr_in_p
  obtain ⟨hfin, hlp⟩ := isPQEVStarSet_iff.1 hA _ heq hweak
  refine hr_not_q (isSeqInLpOrC0_of_nonneg_le hlp (fun n ↦ (hr_pos n).le) fun n ↦ ?_)
  calc r n = ‖((r n : 𝕜) • χ) x‖ := by
        change r n = ‖(r n : 𝕜) • χ x‖
        rw [hχx, smul_eq_mul, mul_one, RCLike.norm_ofReal, abs_of_nonneg (hr_pos n).le]
    _ ≤ dualSupNorm A ((r n : 𝕜) • χ) := norm_apply_le_dualSupNorm (hfin n) hxA
/-- In a Hausdorff LCS, if `1 ≤ q < p`, every nonempty `(p, q)`-`(EV*)` subset equals `{0}`. -/
theorem IsPQEVStarSet.eq_singleton_zero_of_lt [T2Space E] (hq : 1 ≤ q) (hqp : q < p)
    (hAne : A.Nonempty) (hA : IsPQEVStarSet 𝕜 p q A) : A = {(0 : E)} :=
  hAne.subset_singleton_iff.1 (hA.subset_singleton_zero_of_lt hq hqp)
/-- In a Hausdorff LCS, if `1 ≤ q < p`, every `(p, q)`-`ℰ`-limited subset satisfies `A ⊆ {0}`. -/
theorem IsPQELimited.subset_singleton_zero_of_lt [T2Space E] (hq : 1 ≤ q) (hqp : q < p)
    (hA : IsPQELimited 𝕜 p q A) : A ⊆ {(0 : E)} :=
  hA.isPQEVStarSet.subset_singleton_zero_of_lt hq hqp
/-- In a Hausdorff LCS, if `1 ≤ q < p`, every nonempty `(p, q)`-`ℰ`-limited subset equals `{0}`. -/
theorem IsPQELimited.eq_singleton_zero_of_lt [T2Space E] (hq : 1 ≤ q) (hqp : q < p)
    (hAne : A.Nonempty) (hA : IsPQELimited 𝕜 p q A) : A = {(0 : E)} :=
  hA.isPQEVStarSet.eq_singleton_zero_of_lt hq hqp hAne
/-- In a Hausdorff LCS, if `1 ≤ q < p`, every `(p, q)`-limited subset `A` satisfies `A ⊆ {0}`. -/
theorem IsPQLimited.subset_singleton_zero_of_lt [T2Space E] (hq : 1 ≤ q) (hqp : q < p)
    (hA : IsPQLimited 𝕜 p q A) : A ⊆ {(0 : E)} :=
  hA.isPQELimited.subset_singleton_zero_of_lt hq hqp
/-- In a Hausdorff LCS, if `1 ≤ q < p`, every nonempty `(p, q)`-limited subset equals `{0}`. -/
theorem IsPQLimited.eq_singleton_zero_of_lt [T2Space E] (hq : 1 ≤ q) (hqp : q < p)
    (hAne : A.Nonempty) (hA : IsPQLimited 𝕜 p q A) : A = {(0 : E)} :=
  hA.isPQELimited.eq_singleton_zero_of_lt hq hqp hAne
end LocallyConvexClauses

section DualPairInvariance
private def mkStrongDual {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    (τ : TopologicalSpace E) (φ : E →ₗ[𝕜] 𝕜) (hφ : Continuous φ) : StrongDual 𝕜 E := ⟨φ, hφ⟩
private def strongDualToLinear {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    (τ : TopologicalSpace E) (χ : StrongDual 𝕜 E) : E →ₗ[𝕜] 𝕜 := χ.toLinearMap
private lemma strongDual_cont {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    (τ : TopologicalSpace E) (χ : StrongDual 𝕜 E) : Continuous (strongDualToLinear τ χ) := χ.cont
private lemma dualSup_eq_of_apply_eq {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    {τ₁ τ₂ : TopologicalSpace E} (A : Set E) (χ₁ : @StrongDual 𝕜 _ _ E τ₁ _ _)
    (χ₂ : @StrongDual 𝕜 _ _ E τ₂ _ _)
    (h : ∀ x, @DFunLike.coe (@StrongDual 𝕜 _ _ E τ₁ _ _) E (fun _ ↦ 𝕜) _ χ₁ x =
      @DFunLike.coe (@StrongDual 𝕜 _ _ E τ₂ _ _) E (fun _ ↦ 𝕜) _ χ₂ x) :
    @dualSupENorm 𝕜 E _ _ _ τ₁ A χ₁ = @dualSupENorm 𝕜 E _ _ _ τ₂ A χ₂ ∧
      @dualSupNorm 𝕜 E _ _ _ τ₁ A χ₁ = @dualSupNorm 𝕜 E _ _ _ τ₂ A χ₂ := by
  have hE : @dualSupENorm 𝕜 E _ _ _ τ₁ A χ₁ = @dualSupENorm 𝕜 E _ _ _ τ₂ A χ₂ := by
    rw [@dualSupENorm_def 𝕜 E _ _ _ τ₁, @dualSupENorm_def 𝕜 E _ _ _ τ₂]; simp_rw [h]
  exact ⟨hE, by rw [@dualSupNorm_def 𝕜 E _ _ _ τ₁, hE, @dualSupNorm_def 𝕜 E _ _ _ τ₂]⟩

private lemma isPQLimited_of_dual_le {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    {τ₁ τ₂ : TopologicalSpace E}
    (hdual : ∀ φ : E →ₗ[𝕜] 𝕜, @Continuous E 𝕜 τ₂ _ φ → @Continuous E 𝕜 τ₁ _ φ)
    {p q : ℝ≥0∞} {A : Set E} (h₁ : @IsPQLimited 𝕜 _ E _ _ τ₁ p q A) :
    @IsPQLimited 𝕜 _ E _ _ τ₂ p q A := by
  let to₁ (ψ : @StrongDual 𝕜 _ _ E τ₂ _ _) : @StrongDual 𝕜 _ _ E τ₁ _ _ :=
    mkStrongDual τ₁ (strongDualToLinear τ₂ ψ) (hdual _ (strongDual_cont τ₂ ψ))
  have happ (ψ : @StrongDual 𝕜 _ _ E τ₂ _ _) (x : E) :
      @DFunLike.coe (@StrongDual 𝕜 _ _ E τ₁ _ _) E (fun _ ↦ 𝕜) _ (to₁ ψ) x =
      @DFunLike.coe (@StrongDual 𝕜 _ _ E τ₂ _ _) E (fun _ ↦ 𝕜) _ ψ x := rfl
  rw [@isPQLimited_iff 𝕜 E _ _ _ τ₂]; intro ψ hψ
  have hψ₁ : @WeakDual.IsWeakStarPSummable 𝕜 E _ _ _ τ₁ p (fun n ↦ to₁ (ψ n)) := fun x ↦ by
    simpa only [happ] using hψ x
  simpa only [fun n ↦ (dualSup_eq_of_apply_eq A (to₁ (ψ n)) (ψ n) (happ (ψ n))).1,
    fun n ↦ (dualSup_eq_of_apply_eq A (to₁ (ψ n)) (ψ n) (happ (ψ n))).2] using
    (@isPQLimited_iff 𝕜 E _ _ _ τ₁).1 h₁ (fun n ↦ to₁ (ψ n)) hψ₁

/-- Two topologies `τ₁, τ₂` on `E` having the same continuous `𝕜`-linear functionals admit the same
`(p, q)`-limited subsets. -/
theorem isPQLimited_iff_of_same_dual {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    {τ₁ τ₂ : TopologicalSpace E}
    (hdual : ∀ φ : E →ₗ[𝕜] 𝕜, @Continuous E 𝕜 τ₁ _ φ ↔ @Continuous E 𝕜 τ₂ _ φ)
    {p q : ℝ≥0∞} {A : Set E} :
    @IsPQLimited 𝕜 _ E _ _ τ₁ p q A ↔ @IsPQLimited 𝕜 _ E _ _ τ₂ p q A :=
  ⟨isPQLimited_of_dual_le fun φ ↦ (hdual φ).2, isPQLimited_of_dual_le fun φ ↦ (hdual φ).1⟩
/-- Two topologies `τ₁, τ₂` on `E` compatible with the same pairing `B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜` admit
the same `(p, q)`-limited subsets. -/
theorem isPQLimited_iff_of_isCompatibleTopology {𝕜 E F : Type*} [RCLike 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [Module ℝ E] [AddCommMonoid F] [Module 𝕜 F] {B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜}
    {τ₁ τ₂ : TopologicalSpace E} (hτ₁ : B.IsCompatibleTopology τ₁)
    (hτ₂ : B.IsCompatibleTopology τ₂) {p q : ℝ≥0∞} {A : Set E} :
    @IsPQLimited 𝕜 _ E _ _ τ₁ p q A ↔ @IsPQLimited 𝕜 _ E _ _ τ₂ p q A :=
  isPQLimited_iff_of_same_dual fun φ ↦ (hτ₁.continuous_iff φ).trans (hτ₂.continuous_iff φ).symm
/-- Any topology `τ'` on `E` compatible with the dual pairing `(E, StrongDual 𝕜 E)` of `(E, τ)` has
the same `(p, q)`-limited subsets as `(E, τ)`. -/
theorem isPQLimited_iff_of_topDualPairing_compatible {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [Module ℝ E] [τ : TopologicalSpace E] {τ' : TopologicalSpace E}
    (hτ' : (@topDualPairing 𝕜 E _ _ _ _ _ τ _).flip.IsCompatibleTopology τ') {p q : ℝ≥0∞}
    {A : Set E} : @IsPQLimited 𝕜 _ E _ _ τ' p q A ↔ @IsPQLimited 𝕜 _ E _ _ τ p q A := by
  refine isPQLimited_iff_of_same_dual fun φ ↦ (hτ'.continuous_iff φ).trans
    ⟨?_, fun hφ ↦ ⟨mkStrongDual τ φ hφ, fun _ ↦ rfl⟩⟩
  rintro ⟨y, hy⟩
  have heq : (φ : E → 𝕜) = @DFunLike.coe (@StrongDual 𝕜 _ _ E τ _ _) E (fun _ ↦ 𝕜) _ y := funext hy
  exact heq ▸ strongDual_cont τ y

private lemma isPQVStarSet_of_same_dual_aux {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [Module ℝ E] [IsScalarTower ℝ 𝕜 E] {τ₁ τ₂ : TopologicalSpace E}
    (hadd₁ : @IsTopologicalAddGroup E τ₁ _) (hsmul₁ : @ContinuousSMul 𝕜 E _ _ τ₁)
    (hlc₁ : @LocallyConvexSpace ℝ E _ _ _ _ τ₁)
    (hadd₂ : @IsTopologicalAddGroup E τ₂ _) (hsmul₂ : @ContinuousSMul 𝕜 E _ _ τ₂)
    (hlc₂ : @LocallyConvexSpace ℝ E _ _ _ _ τ₂)
    (hdual : ∀ φ : E →ₗ[𝕜] 𝕜, @Continuous E 𝕜 τ₁ _ φ ↔ @Continuous E 𝕜 τ₂ _ φ)
    {p q : ℝ≥0∞} {A : Set E} (h₁ : @IsPQVStarSet 𝕜 _ E _ _ τ₁ p q A) :
    @IsPQVStarSet 𝕜 _ E _ _ τ₂ p q A := by
  let D₁ := @StrongDual 𝕜 _ _ E τ₁ _ _; let D₂ := @StrongDual 𝕜 _ _ E τ₂ _ _
  let tD₁ : TopologicalSpace D₁ := @ContinuousLinearMap.topologicalSpace 𝕜 𝕜 _ _ (RingHom.id 𝕜)
    E 𝕜 _ _ _ _ τ₁ _ _
  let gD₁ : @IsTopologicalAddGroup D₁ tD₁ _ := @ContinuousLinearMap.isTopologicalAddGroup 𝕜 𝕜 _ _
    (RingHom.id 𝕜) E 𝕜 _ _ _ _ τ₁ _ _
  let tD₂ : TopologicalSpace D₂ := @ContinuousLinearMap.topologicalSpace 𝕜 𝕜 _ _ (RingHom.id 𝕜)
    E 𝕜 _ _ _ _ τ₂ _ _
  let gD₂ : @IsTopologicalAddGroup D₂ tD₂ _ := @ContinuousLinearMap.isTopologicalAddGroup 𝕜 𝕜 _ _
    (RingHom.id 𝕜) E 𝕜 _ _ _ _ τ₂ _ _
  let jₗ : D₂ →ₗ[𝕜] D₁ :=
    { toFun ψ := mkStrongDual τ₁ (strongDualToLinear τ₂ ψ) ((hdual _).2 (strongDual_cont τ₂ ψ))
      map_add' _ _ := rfl, map_smul' _ _ := rfl }
  have happ (ψ : D₂) (x : E) :
      @DFunLike.coe D₁ E (fun _ ↦ 𝕜) _ (jₗ ψ) x = @DFunLike.coe D₂ E (fun _ ↦ 𝕜) _ ψ x := rfl
  have hj_cont : @Continuous D₂ D₁ tD₂ tD₁ jₗ := by
    refine @continuous_of_continuousAt_zero D₂ tD₂ _ gD₂ D₁ (D₂ →ₗ[𝕜] D₁) _ tD₁
      (@IsTopologicalAddGroup.toContinuousAdd D₁ tD₁ _ gD₁) _ _ jₗ ?_
    change Tendsto jₗ (@nhds D₂ tD₂ 0) (@nhds D₁ tD₁ (jₗ 0))
    rw [map_zero, (@ContinuousLinearMap.hasBasis_nhds_zero 𝕜 𝕜 _ _
      (RingHom.id 𝕜) E 𝕜 _ _ _ _ τ₁ _ _).tendsto_right_iff]
    rintro ⟨S, V⟩ ⟨hS₁, hV⟩
    have hS₂ : @IsVonNBounded 𝕜 E _ _ _ τ₂ S :=
      (@Bornology.isVonNBounded_iff_forall_strongDual_isBounded 𝕜 E _ _ _ _ _ τ₂ hadd₂ hsmul₂
        hlc₂).2 fun ψ ↦ by
        simpa only [Set.image_congr' (happ ψ)] using
          (@Bornology.isVonNBounded_iff_forall_strongDual_isBounded 𝕜 E _ _ _ _ _ τ₁ hadd₁ hsmul₁
            hlc₁).1 hS₁ (jₗ ψ)
    refine Filter.mem_of_superset
      (@ContinuousLinearMap.eventually_nhds_zero_mapsTo 𝕜 𝕜 _ _ (RingHom.id 𝕜) E 𝕜 _ _ _ _ τ₂ _ _
        S hS₂ V hV) fun ψ hψ x hx ↦ ?_
    simpa only [happ ψ x] using hψ hx
  let j : @ContinuousLinearMap 𝕜 𝕜 _ _ (RingHom.id 𝕜) D₂ tD₂ _ D₁ tD₁ _ _ _ :=
    @ContinuousLinearMap.mk 𝕜 𝕜 _ _ (RingHom.id 𝕜) D₂ tD₂ _ D₁ tD₁ _ _ _ jₗ hj_cont
  rw [@isPQVStarSet_iff 𝕜 E _ _ _ τ₂]; intro ψ hψ
  have hjw : @WeakSpace.IsWeaklyPSummable 𝕜 D₁ _ _ _ tD₁ p (j ∘ ψ) :=
    @WeakSpace.IsWeaklyPSummable.comp_clm 𝕜 D₂ D₁ _ _ _ tD₂ _ _ tD₁ p ψ hψ j
  simpa only [Function.comp_apply,
    fun n ↦ (dualSup_eq_of_apply_eq A (j (ψ n)) (ψ n) (happ (ψ n))).1,
    fun n ↦ (dualSup_eq_of_apply_eq A (j (ψ n)) (ψ n) (happ (ψ n))).2] using
    (@isPQVStarSet_iff 𝕜 E _ _ _ τ₁).1 h₁ (j ∘ ψ) hjw

/-- Two locally convex vector topologies `τ₁, τ₂` on `E` having the same continuous `𝕜`-linear
functionals admit the same `(p, q)`-`(V*)` subsets. -/
theorem isPQVStarSet_iff_of_same_dual {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [Module ℝ E] [IsScalarTower ℝ 𝕜 E] {τ₁ τ₂ : TopologicalSpace E}
    (hadd₁ : @IsTopologicalAddGroup E τ₁ _) (hsmul₁ : @ContinuousSMul 𝕜 E _ _ τ₁)
    (hlc₁ : @LocallyConvexSpace ℝ E _ _ _ _ τ₁)
    (hadd₂ : @IsTopologicalAddGroup E τ₂ _) (hsmul₂ : @ContinuousSMul 𝕜 E _ _ τ₂)
    (hlc₂ : @LocallyConvexSpace ℝ E _ _ _ _ τ₂)
    (hdual : ∀ φ : E →ₗ[𝕜] 𝕜, @Continuous E 𝕜 τ₁ _ φ ↔ @Continuous E 𝕜 τ₂ _ φ)
    {p q : ℝ≥0∞} {A : Set E} :
    @IsPQVStarSet 𝕜 _ E _ _ τ₁ p q A ↔ @IsPQVStarSet 𝕜 _ E _ _ τ₂ p q A :=
  ⟨isPQVStarSet_of_same_dual_aux hadd₁ hsmul₁ hlc₁ hadd₂ hsmul₂ hlc₂ hdual,
    isPQVStarSet_of_same_dual_aux hadd₂ hsmul₂ hlc₂ hadd₁ hsmul₁ hlc₁ fun φ ↦ (hdual φ).symm⟩
/-- Two topologies `τ₁, τ₂` on `E` compatible with the same pairing `B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜` admit
the same `(p, q)`-`(V*)` subsets. -/
theorem isPQVStarSet_iff_of_isCompatibleTopology {𝕜 E F : Type*} [RCLike 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [AddCommMonoid F] [Module 𝕜 F]
    {B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜} {τ₁ τ₂ : TopologicalSpace E} (hτ₁ : B.IsCompatibleTopology τ₁)
    (hτ₂ : B.IsCompatibleTopology τ₂) {p q : ℝ≥0∞} {A : Set E} :
    @IsPQVStarSet 𝕜 _ E _ _ τ₁ p q A ↔ @IsPQVStarSet 𝕜 _ E _ _ τ₂ p q A :=
  isPQVStarSet_iff_of_same_dual hτ₁.isTopologicalAddGroup hτ₁.continuousSMul hτ₁.locallyConvexSpace
    hτ₂.isTopologicalAddGroup hτ₂.continuousSMul hτ₂.locallyConvexSpace
    fun φ ↦ (hτ₁.continuous_iff φ).trans (hτ₂.continuous_iff φ).symm
end DualPairInvariance
end PermanenceAndDuality

/-! ### 3. Set Families `L_{(p,q)}(E)` and `EL_{(p,q)}(E)` -/

section SetFamilies
section Defs
variable (𝕜 : Type*) [RCLike 𝕜] (p q : ℝ≥0∞) (E : Type*) [AddCommGroup E] [Module 𝕜 E]
  [TopologicalSpace E]

/-- The family `\mathsf{L}_{(p,q)}(E)` of `(p, q)`-limited subsets of `E`. -/
def pqLimitedSets : Set (Set E) := {A | IsPQLimited 𝕜 p q A}
/-- The family `\mathsf{L}_p(E)` of `p`-limited subsets of `E`. -/
def pLimitedSets : Set (Set E) := {A | IsPLimited 𝕜 p A}
/-- The family `\mathsf{L}(E)` of limited subsets of `E`. -/
def limitedSets : Set (Set E) := {A | IsLimited 𝕜 A}
/-- The family `\mathsf{EL}_{(p,q)}(E)` of `(p, q)`-`ℰ`-limited subsets of `E`. -/
def pqELimitedSets : Set (Set E) := {A | IsPQELimited 𝕜 p q A}
/-- The family `\mathsf{EL}_p(E)` of `p`-`ℰ`-limited subsets of `E`. -/
def pELimitedSets : Set (Set E) := {A | IsPELimited 𝕜 p A}
/-- The family `\mathsf{EL}(E)` of `ℰ`-limited subsets of `E`. -/
def eLimitedSets : Set (Set E) := {A | IsELimited 𝕜 A}

theorem pqLimitedSets_def : pqLimitedSets 𝕜 p q E = {A | IsPQLimited 𝕜 p q A} := by rfl
theorem pLimitedSets_def : pLimitedSets 𝕜 p E = {A | IsPLimited 𝕜 p A} := by rfl
theorem limitedSets_def : limitedSets 𝕜 E = {A | IsLimited 𝕜 A} := by rfl
theorem pqELimitedSets_def : pqELimitedSets 𝕜 p q E = {A | IsPQELimited 𝕜 p q A} := by rfl
theorem pELimitedSets_def : pELimitedSets 𝕜 p E = {A | IsPELimited 𝕜 p A} := by rfl
theorem eLimitedSets_def : eLimitedSets 𝕜 E = {A | IsELimited 𝕜 A} := by rfl
end Defs

section API
variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  {p q : ℝ≥0∞} {A : Set E}

@[simp, grind =] theorem mem_pqLimitedSets :
    A ∈ pqLimitedSets 𝕜 p q E ↔ IsPQLimited 𝕜 p q A := by rfl
@[simp, grind =] theorem mem_pLimitedSets : A ∈ pLimitedSets 𝕜 p E ↔ IsPLimited 𝕜 p A := by rfl
@[simp, grind =] theorem mem_limitedSets : A ∈ limitedSets 𝕜 E ↔ IsLimited 𝕜 A := by rfl
@[simp, grind =] theorem mem_pqELimitedSets :
    A ∈ pqELimitedSets 𝕜 p q E ↔ IsPQELimited 𝕜 p q A := by rfl
@[simp, grind =] theorem mem_pELimitedSets : A ∈ pELimitedSets 𝕜 p E ↔ IsPELimited 𝕜 p A := by rfl
@[simp, grind =] theorem mem_eLimitedSets : A ∈ eLimitedSets 𝕜 E ↔ IsELimited 𝕜 A := by rfl

/-- In a Hausdorff locally convex space, `pqELimitedSets 𝕜 p q E = {∅, {0}}` when `1 ≤ q < p`. -/
theorem pqELimitedSets_eq_of_lt [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [IsTopologicalAddGroup E]
    [ContinuousSMul 𝕜 E] [LocallyConvexSpace ℝ E] [T2Space E] (hq : 1 ≤ q) (hqp : q < p) :
    pqELimitedSets 𝕜 p q E = {∅, {(0 : E)}} := by
  ext S; rw [mem_pqELimitedSets, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun hS ↦ Set.subset_singleton_iff_eq.1 (hS.subset_singleton_zero_of_lt hq hqp), ?_⟩
  rintro (rfl | rfl); exacts [isPQELimited_empty, isPQELimited_singleton_zero]
/-- In a Hausdorff locally convex space, `pqLimitedSets 𝕜 p q E = {∅, {0}}` when `1 ≤ q < p`. -/
theorem pqLimitedSets_eq_of_lt [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [IsTopologicalAddGroup E]
    [ContinuousSMul 𝕜 E] [LocallyConvexSpace ℝ E] [T2Space E] (hq : 1 ≤ q) (hqp : q < p) :
    pqLimitedSets 𝕜 p q E = {∅, {(0 : E)}} := by
  ext S; rw [mem_pqLimitedSets, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun hS ↦ Set.subset_singleton_iff_eq.1 (hS.subset_singleton_zero_of_lt hq hqp), ?_⟩
  rintro (rfl | rfl); exacts [isPQLimited_empty, isPQLimited_singleton_zero]
end API
end SetFamilies

/-! ### 4. `(p, q)`-Limited Sets in Products and Locally Convex Direct Sums -/

section ProductAndDirectSum
section Products
variable {ι 𝕜 : Type*} [RCLike 𝕜] {E : ι → Type*} [∀ i, AddCommGroup (E i)]
  [∀ i, Module 𝕜 (E i)] [∀ i, TopologicalSpace (E i)] {p q : ℝ≥0∞} {K : Set (Π i, E i)}

private lemma dualSeqBound_of_finset_decomp {X : Type*} [AddCommGroup X] [Module 𝕜 X]
    [TopologicalSpace X] {S : Set X} {F : Finset ι} {proj : ∀ i, X → E i}
    {incl : ∀ i, E i →L[𝕜] X} {χ : ℕ → StrongDual 𝕜 X}
    (hdecomp : ∀ n : ℕ, ∀ x ∈ S, χ n x = ∑ i ∈ F, ((χ n).comp (incl i)) (proj i x))
    (hcoord : ∀ i ∈ F, DualSeqBound q (proj i '' S) (fun n ↦ (χ n).comp (incl i))) :
    DualSeqBound q S χ := by
  have hleE (n : ℕ) :
      dualSupENorm S (χ n) ≤ ∑ i ∈ F, dualSupENorm (proj i '' S) ((χ n).comp (incl i)) := by
    refine dualSupENorm_le_iff.2 fun x hx ↦ ?_; rw [hdecomp n x hx]
    calc (‖∑ i ∈ F, ((χ n).comp (incl i)) (proj i x)‖₊ : ℝ≥0∞)
        ≤ ∑ i ∈ F, (‖((χ n).comp (incl i)) (proj i x)‖₊ : ℝ≥0∞) := by
          exact_mod_cast nnNorm_sum_le F fun i ↦ ((χ n).comp (incl i)) (proj i x)
      _ ≤ ∑ i ∈ F, dualSupENorm (proj i '' S) ((χ n).comp (incl i)) :=
          Finset.sum_le_sum fun i _ ↦ le_dualSupENorm (Set.mem_image_of_mem (proj i) hx)
  have hsum_ne_top (n : ℕ) :
      (∑ i ∈ F, dualSupENorm (proj i '' S) ((χ n).comp (incl i))) ≠ ⊤ :=
    ENNReal.sum_ne_top.2 fun i hi ↦ (hcoord i hi).1 n
  refine ⟨fun n ↦ ne_top_of_le_ne_top (hsum_ne_top n) (hleE n),
    isSeqInLpOrC0_of_nonneg_le (isSeqInLpOrC0_finset_sum F fun i hi ↦ (hcoord i hi).2)
      (fun _ ↦ dualSupNorm_nonneg _ _) fun n ↦ ?_⟩
  rw [dualSupNorm_def]
  refine (ENNReal.toReal_mono (hsum_ne_top n) (hleE n)).trans_eq ?_
  rw [ENNReal.toReal_sum fun i hi ↦ (hcoord i hi).1 n]
  exact Finset.sum_congr rfl fun i _ ↦ (dualSupNorm_def _ _).symm

private lemma pi_eval_eq_sum_of_vanish [DecidableEq ι] {F : Finset ι}
    {χ : ℕ → StrongDual 𝕜 (Π i, E i)}
    (hF : ∀ (n : ℕ) (y : Π i, E i), (∀ i ∈ F, y i = 0) → χ n y = 0) (n : ℕ) (x : Π i, E i) :
    χ n x = ∑ i ∈ F, ((χ n).comp (ContinuousLinearMap.single 𝕜 E i)) (x i) := by
  let xTrunc : Π i, E i := ∑ i ∈ F, ContinuousLinearMap.single 𝕜 E i (x i)
  have hdiff : ∀ i ∈ F, (x - xTrunc) i = 0 := fun i hi ↦ by
    rw [Pi.sub_apply, sub_eq_zero]
    simp only [xTrunc, Finset.sum_apply, ContinuousLinearMap.single_apply]
    rw [Finset.sum_eq_single i (fun j _ hji ↦ Pi.single_eq_of_ne hji.symm (x j))
      (fun hnot ↦ absurd hi hnot), Pi.single_eq_same]
  have heq : χ n x = χ n xTrunc := sub_eq_zero.1 (by rw [← map_sub]; exact hF n _ hdiff)
  rw [heq]; simp only [xTrunc, map_sum]; rfl

/-- A subset `K ⊆ Π i, E i` is `(p, q)`-limited iff every coordinate projection
`Function.eval i '' K` is `(p, q)`-limited in `E i`. -/
theorem isPQLimited_pi_iff :
    IsPQLimited 𝕜 p q K ↔ ∀ i, IsPQLimited 𝕜 p q (Function.eval i '' K) := by
  classical
  refine ⟨fun hK i ↦ hK.image (ContinuousLinearMap.proj (R := 𝕜) (φ := E) i),
    fun hK ↦ isPQLimited_iff.2 fun χ hχ ↦ ?_⟩
  obtain ⟨F, hF⟩ := Pi.exists_finset_support_of_tendsto_weakDual
    (WeakDual.isWeakStarPSummable_top_iff.1 (hχ.mono le_top))
  exact dualSeqBound_of_finset_decomp (F := F) (proj := Function.eval)
    (incl := ContinuousLinearMap.single 𝕜 E) (fun n x _ ↦ pi_eval_eq_sum_of_vanish hF n x)
    (fun i _ ↦ isPQLimited_iff.1 (hK i) _ (hχ.comp_clm (ContinuousLinearMap.single 𝕜 E i)))
/-- A subset `K ⊆ Π i, E i` is `(p, q)`-`ℰ`-limited iff every coordinate projection
`Function.eval i '' K` is `(p, q)`-`ℰ`-limited in `E i`. -/
theorem isPQELimited_pi_iff :
    IsPQELimited 𝕜 p q K ↔ ∀ i, IsPQELimited 𝕜 p q (Function.eval i '' K) := by
  classical
  refine ⟨fun hK i ↦ hK.image (ContinuousLinearMap.proj (R := 𝕜) (φ := E) i),
    fun hK ↦ isPQELimited_iff.2 fun χ heq hχ ↦ ?_⟩
  obtain ⟨F, hF⟩ := Pi.exists_finset_support_of_tendsto_weakDual
    (WeakDual.isWeakStarPSummable_top_iff.1 (hχ.mono le_top))
  exact dualSeqBound_of_finset_decomp (F := F) (proj := Function.eval)
    (incl := ContinuousLinearMap.single 𝕜 E) (fun n x _ ↦ pi_eval_eq_sum_of_vanish hF n x)
    (fun i _ ↦ isPQELimited_iff.1 (hK i) _
      (equicontinuous_comp_clm heq (ContinuousLinearMap.single 𝕜 E i))
      (hχ.comp_clm (ContinuousLinearMap.single 𝕜 E i)))
end Products

section DirectSums
variable {ι 𝕜 : Type*} [RCLike 𝕜] {E : ι → Type*} [∀ i, AddCommGroup (E i)]
  [∀ i, Module 𝕜 (E i)] [∀ i, Module ℝ (E i)] [∀ i, IsScalarTower ℝ 𝕜 (E i)]
  [∀ i, TopologicalSpace (E i)] [∀ i, IsTopologicalAddGroup (E i)]
  [∀ i, ContinuousSMul ℝ (E i)] [∀ i, LocallyConvexSpace ℝ (E i)]
  {p q : ℝ≥0∞} {K : Set (LCVSDirectSum ι E)}

private lemma directSum_eval_eq_sum (hfin : {i : ι | ∃ x ∈ K, x i ≠ 0}.Finite)
    (φ : StrongDual 𝕜 (LCVSDirectSum ι E)) {x : LCVSDirectSum ι E} (hx : x ∈ K) :
    φ x = ∑ i ∈ hfin.toFinset, (φ.comp (LCVSDirectSum.iotaCLM (E := E) 𝕜 i))
      (LCVSDirectSum.projCLM (E := E) 𝕜 i x) := by
  have hsum : ∑ i ∈ hfin.toFinset, LCVSDirectSum.iotaCLM (E := E) 𝕜 i (x i) = x :=
    LCVSDirectSum.sum_iotaLinear_of_subset (R := 𝕜) fun i hxi ↦
      hfin.mem_toFinset.2 ⟨x, hx, hxi⟩
  conv_lhs => rw [← hsum, map_sum]
  rfl

variable [∀ i, ContinuousSMul 𝕜 (E i)] [∀ i, T2Space (E i)]

/-- For `1 ≤ p`, a subset `K` of `LCVSDirectSum ι E` is `(p, q)`-limited iff every
coordinate projection `projCLM 𝕜 i '' K` is `(p, q)`-limited and `K` has finite support. -/
theorem isPQLimited_locallyConvexDirectSum_iff (hp : 1 ≤ p) :
    IsPQLimited 𝕜 p q K ↔
      (∀ i, IsPQLimited 𝕜 p q (LCVSDirectSum.projCLM (E := E) 𝕜 i '' K)) ∧
        {i : ι | ∃ x ∈ K, x i ≠ 0}.Finite :=
  ⟨fun hK ↦ ⟨fun i ↦ hK.image (LCVSDirectSum.projCLM (E := E) 𝕜 i),
      LCVSDirectSum.finite_support_of_isVonNBounded (hK.isVonNBounded hp)⟩,
    fun ⟨hproj, hfin⟩ ↦ isPQLimited_iff.2 fun χ hχ ↦
      dualSeqBound_of_finset_decomp (F := hfin.toFinset)
        (proj := fun i ↦ LCVSDirectSum.projCLM (E := E) 𝕜 i)
        (incl := fun i ↦ LCVSDirectSum.iotaCLM (E := E) 𝕜 i)
        (fun n _ hx ↦ directSum_eval_eq_sum hfin (χ n) hx)
        (fun i _ ↦ isPQLimited_iff.1 (hproj i) _
          (hχ.comp_clm (LCVSDirectSum.iotaCLM (E := E) 𝕜 i)))⟩
/-- For `1 ≤ p`, a subset `K` of `LCVSDirectSum ι E` is `(p, q)`-`ℰ`-limited iff every
coordinate projection `projCLM 𝕜 i '' K` is `(p, q)`-`ℰ`-limited and `K` has finite support. -/
theorem isPQELimited_locallyConvexDirectSum_iff (hp : 1 ≤ p) :
    IsPQELimited 𝕜 p q K ↔
      (∀ i, IsPQELimited 𝕜 p q (LCVSDirectSum.projCLM (E := E) 𝕜 i '' K)) ∧
        {i : ι | ∃ x ∈ K, x i ≠ 0}.Finite :=
  ⟨fun hK ↦ ⟨fun i ↦ hK.image (LCVSDirectSum.projCLM (E := E) 𝕜 i),
      LCVSDirectSum.finite_support_of_isVonNBounded (hK.isVonNBounded hp)⟩,
    fun ⟨hproj, hfin⟩ ↦ isPQELimited_iff.2 fun χ heq hχ ↦
      dualSeqBound_of_finset_decomp (F := hfin.toFinset)
        (proj := fun i ↦ LCVSDirectSum.projCLM (E := E) 𝕜 i)
        (incl := fun i ↦ LCVSDirectSum.iotaCLM (E := E) 𝕜 i)
        (fun n _ hx ↦ directSum_eval_eq_sum hfin (χ n) hx)
        (fun i _ ↦ isPQELimited_iff.1 (hproj i) _
          (equicontinuous_comp_clm heq (LCVSDirectSum.iotaCLM (E := E) 𝕜 i))
          (hχ.comp_clm (LCVSDirectSum.iotaCLM (E := E) 𝕜 i)))⟩
end DirectSums
end ProductAndDirectSum

end Papers.arxiv_2403_02016
