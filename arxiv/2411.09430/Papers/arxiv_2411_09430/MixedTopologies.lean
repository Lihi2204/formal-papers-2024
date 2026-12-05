module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Kiwerski, Paweł Kolwicz, "Direct
   sums and abstract Kadets--Klee properties", arXiv:2411.09430,
   https://arxiv.org/abs/2411.09430, DOI: https://doi.org/10.1016/j.bulsci.2025.103587. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.LocallyConvex.Bounded
public import Mathlib.Topology.Algebra.FilterBasis
public import Papers.arxiv_2411_09430.AbstractFramework

import Mathlib.Analysis.LocallyConvex.BalancedCoreHull

/-!
# Mixed `⊕`-Compatible Topologies

Section 4.d (`main.tex` lines 1909--2013) of `arXiv:2411.09430`: Cooper's convex bornologies
(`IsBallSet`, `IsConvexBornology`, `IsBornologyBasis`, `IsCountableTypeBornology`), Example 4.d.1
(`vonNeumannBornology`), Construction 4.d.2 (`wiwegerMixedTopology`, properties `(W1)--(W3*)`),
and Lemma 4.d.3 (`isDirectSumCompatibleAt_wiwegerMixedTopology_same`,
`isDirectSumCompatibleAt_wiwegerMixedTopology`).
-/

public noncomputable section
namespace Papers.arxiv_2411_09430
open Bornology Filter Metric Set TopologicalSpace Topology
open scoped Pointwise

private lemma seqContinuousWRT_of_continuous {X Y : Type*} {τX : TopologicalSpace X}
    {τY : TopologicalSpace Y} {f : X → Y} (hf : @Continuous X Y τX τY f) :
    IsSeqContinuousWRT τX τY f := by
  let _ := τX; let _ := τY; exact isSeqContinuousWRT_iff.mpr fun _ _ h ↦ (hf.tendsto _).comp h

/-- A Cooper ball in `X` (`main.tex` lines 1913--1914): convex, balanced, and line-free. -/
def IsBallSet (X : Type*) [AddCommGroup X] [Module ℝ X] (B : Set X) : Prop :=
  Convex ℝ B ∧ Balanced ℝ B ∧ ∀ S : Submodule ℝ X, (S : Set X) ⊆ B → S = ⊥

/-- Cooper's convex bornology `(B1)--(B4)` (`main.tex` lines 1912--1923, Cooper Def. 1.3). -/
def IsConvexBornology (X : Type*) [AddCommGroup X] [Module ℝ X] (𝓑 : Set (Set X)) : Prop :=
  (∀ B ∈ 𝓑, IsBallSet X B) ∧ ⋃₀ 𝓑 = univ ∧ (∀ B ∈ 𝓑, ∀ C ∈ 𝓑, ∃ D ∈ 𝓑, B ∪ C ⊆ D) ∧
    (∀ B ∈ 𝓑, ∀ C, IsBallSet X C → C ⊆ B → C ∈ 𝓑) ∧ ∀ B ∈ 𝓑, ∀ c : ℝ, 0 < c → c • B ∈ 𝓑

/-- A basis `𝓑₀` for a convex bornology `𝓑` (`main.tex` lines 1924--1925). -/
def IsBornologyBasis {X : Type*} (𝓑 𝓑₀ : Set (Set X)) : Prop :=
  𝓑₀ ⊆ 𝓑 ∧ ∀ B ∈ 𝓑, ∃ C ∈ 𝓑₀, B ⊆ C

/-- A convex bornology of countable type (`main.tex` lines 1926--1927). -/
def IsCountableTypeBornology (X : Type*) [AddCommGroup X] [Module ℝ X] (𝓑 : Set (Set X)) : Prop :=
  IsConvexBornology X 𝓑 ∧ ∃ 𝓑₀ : Set (Set X), 𝓑₀.Countable ∧ IsBornologyBasis 𝓑 𝓑₀

/-- **Example 4.d.1** (`main.tex` lines 1928--1935): the von Neumann bornology of `τ`-bounded
absolutely convex sets on `(X, τ)`. -/
def vonNeumannBornology (X : Type*) [AddCommGroup X] [Module ℝ X]
    (τ : TopologicalSpace X) : Set (Set X) :=
  {B : Set X | Convex ℝ B ∧ Balanced ℝ B ∧ @IsVonNBounded ℝ X _ _ _ τ B}

theorem isConvexBornology_vonNeumannBornology {X : Type*} [AddCommGroup X] [Module ℝ X]
    (τ : TopologicalSpace X) (hgrp : @IsTopologicalAddGroup X τ _)
    (hsmul : @ContinuousSMul ℝ X _ _ τ) (ht2 : @T2Space X τ) :
    IsConvexBornology X (vonNeumannBornology X τ) := by
  let _ : TopologicalSpace X := τ
  have hline : ∀ B : Set X, IsVonNBounded ℝ B → ∀ S : Submodule ℝ X, (S : Set X) ⊆ B → S = ⊥ :=
    fun B hB S hSB ↦ (Submodule.eq_bot_iff S).mpr fun x hxS ↦ by_contra fun hx0 ↦ by
      have hU : {y : X | y ≠ x} ∈ 𝓝 (0 : X) := isOpen_ne.mem_nhds (Ne.symm hx0)
      obtain ⟨r, hr_pos, hr⟩ := ((isVonNBounded_iff B).mp hB _ hU).exists_pos
      obtain ⟨y, hyU, hEq⟩ := hr r (by rw [Real.norm_of_nonneg hr_pos.le]) (hSB (S.smul_mem r hxS))
      exact hyU (smul_right_inj hr_pos.ne' |>.mp hEq)
  refine ⟨fun B ⟨hc, hb, hbdd⟩ ↦ ⟨hc, hb, hline B hbdd⟩, eq_univ_of_forall fun x ↦ ?_,
    fun B ⟨hBc, hBb, hBd⟩ C ⟨hCc, hCb, hCd⟩ ↦ ?_,
    fun B ⟨_, _, hBd⟩ C ⟨hCc, hCb, _⟩ hCB ↦ ⟨hCc, hCb, hBd.subset hCB⟩,
    fun B ⟨hBc, hBb, hBd⟩ c _ ↦ ⟨hBc.smul c, fun a ha ↦ ?_,
      hBd.image (c • ContinuousLinearMap.id ℝ X)⟩⟩
  · let seg : Set X := (LinearMap.toSpanSingleton ℝ X x) '' Icc (-1 : ℝ) 1
    refine ⟨seg, ⟨(convex_Icc (-1) 1).linear_image _, ?_,
      (isCompact_Icc.image (continuous_id.smul continuous_const)).isVonNBounded ℝ⟩,
      ⟨1, ⟨by norm_num, le_rfl⟩, one_smul ℝ x⟩⟩
    rintro a ha _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    rw [Real.norm_eq_abs, abs_le] at ha
    exact ⟨a * t, ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩,
      by simp [LinearMap.toSpanSingleton_apply, mul_smul]⟩
  · rcases B.eq_empty_or_nonempty with rfl | hBne
    · exact ⟨C, ⟨hCc, hCb, hCd⟩, by simp⟩
    · rcases C.eq_empty_or_nonempty with rfl | hCne
      · exact ⟨B, ⟨hBc, hBb, hBd⟩, by simp⟩
      · refine ⟨B + C, ⟨hBc.add hCc, hBb.add hCb, hBd.add hCd⟩, union_subset ?_ ?_⟩
        · intro b hb; simpa using add_mem_add hb (hCb.zero_mem hCne)
        · intro c hc; simpa using add_mem_add (hBb.zero_mem hBne) hc
  · rw [smul_comm]; exact smul_set_mono (hBb a ha)

/-- **Example 4.d.1** (`main.tex` lines 1933--1934): the von Neumann bornology of a normed space is
of countable type, with basis `{closedBall 0 (n + 1)}_{n : ℕ}`. -/
theorem isCountableTypeBornology_vonNeumannBornology_norm (X : Type*) [NormedAddCommGroup X]
    [NormedSpace ℝ X] :
    IsCountableTypeBornology X (vonNeumannBornology X UniformSpace.toTopologicalSpace) := by
  refine ⟨isConvexBornology_vonNeumannBornology _ inferInstance inferInstance inferInstance,
    range fun n : ℕ ↦ Metric.closedBall (0 : X) (n + 1 : ℝ), countable_range _, ?_, ?_⟩
  · rintro _ ⟨n, rfl⟩
    refine ⟨convex_closedBall 0 _, ?_, NormedSpace.isVonNBounded_closedBall ℝ X _⟩
    rintro a ha _ ⟨y, hy, rfl⟩; simp only [mem_closedBall_zero_iff] at hy ⊢
    exact (norm_smul a y).trans_le ((mul_le_of_le_one_left (norm_nonneg y) ha).trans hy)
  · rintro B ⟨_, _, hBd⟩
    obtain ⟨r, hr⟩ := (NormedSpace.isVonNBounded_iff' ℝ).mp hBd
    obtain ⟨n, hn⟩ := exists_nat_ge r
    exact ⟨Metric.closedBall 0 (n + 1 : ℝ), ⟨n, rfl⟩, fun x hx ↦ mem_closedBall_zero_iff.mpr <|
      (hr x hx).trans (hn.trans (by linarith))⟩

/-- Wiweger's basic neighborhood `⋃ N, ∑_{k < N} (U k ∩ (k + 1) • V)` (`main.tex` eq. (4.7)). -/
def wiwegerBasisSet {X : Type*} [AddCommGroup X] [Module ℝ X] (U : ℕ → Set X) (V : Set X) : Set X :=
  ⋃ N : ℕ, (Finset.range N).sum fun k ↦ U k ∩ ((k + 1 : ℝ) • V)

private lemma sum_range_mono_of_zero_mem {X : Type*} [AddCommGroup X] (A : ℕ → Set X)
    (h0 : ∀ k, (0 : X) ∈ A k) {M N : ℕ} (hMN : M ≤ N) :
    (Finset.range M).sum A ⊆ (Finset.range N).sum A := by
  induction hMN with
  | refl => exact Subset.rfl
  | @step m _ ih =>
    rw [Finset.sum_range_succ]; intro x hx; simpa using add_mem_add (ih hx) (h0 m)

private lemma sum_range_subset_sum_range {X : Type*} [AddCommGroup X] {A B : ℕ → Set X}
    (h : ∀ k, A k ⊆ B k) : ∀ N : ℕ, (Finset.range N).sum A ⊆ (Finset.range N).sum B
  | 0 => Subset.rfl
  | N + 1 => by
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    exact add_subset_add (sum_range_subset_sum_range h N) (h N)

private lemma smul_sum_range_subset {X : Type*} [AddCommGroup X] [Module ℝ X] (a : ℝ)
    (A : ℕ → Set X) : ∀ N : ℕ, a • (Finset.range N).sum A ⊆ (Finset.range N).sum fun k ↦ a • A k
  | 0 => by simp
  | N + 1 => by
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    rintro _ ⟨w, hw, hEq⟩; obtain ⟨x, hx, y, hy, rfl⟩ := hw; rw [← hEq]; change a • (x + y) ∈ _
    rw [smul_add]
    exact add_mem_add (smul_sum_range_subset a A N (smul_mem_smul_set hx)) (smul_mem_smul_set hy)

private lemma sum_range_interleave_subset {X : Type*} [AddCommGroup X] (A B : ℕ → Set X)
    (h0 : ∀ k, A k ⊆ B (2 * k)) (h1 : ∀ k, A k ⊆ B (2 * k + 1)) :
    ∀ M : ℕ, (Finset.range M).sum A + (Finset.range M).sum A ⊆ (Finset.range (2 * M)).sum B
  | 0 => by simp
  | M + 1 => by
    rw [Finset.sum_range_succ, Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ]
    have hcomm : ((Finset.range M).sum A + A M) + ((Finset.range M).sum A + A M) =
        ((Finset.range M).sum A + (Finset.range M).sum A) + A M + A M := by
      simp only [add_assoc, add_left_comm]
    rw [hcomm]
    exact add_subset_add (add_subset_add (sum_range_interleave_subset A B h0 h1 M) (h0 M)) (h1 M)

private lemma smul_wiwegerBasisSet_subset {X : Type*} [AddCommGroup X] [Module ℝ X] (a : ℝ)
    (U : ℕ → Set X) (V : Set X) :
    a • wiwegerBasisSet U V ⊆ wiwegerBasisSet (fun k ↦ a • U k) (a • V) := by
  rintro _ ⟨w, hw, rfl⟩; obtain ⟨N, hN⟩ := mem_iUnion.mp hw
  refine mem_iUnion.mpr ⟨N, sum_range_subset_sum_range (fun k ↦ ?_) N
    (smul_sum_range_subset a _ N (smul_mem_smul_set hN))⟩
  rintro _ ⟨y, ⟨hyU, v, hv, hvy⟩, rfl⟩
  exact ⟨smul_mem_smul_set hyU, a • v, smul_mem_smul_set hv,
    by change (k + 1 : ℝ) • (a • v) = a • y; rw [← hvy]; exact (smul_comm a (k + 1 : ℝ) v).symm⟩

private def wiwegerSets {X : Type*} [AddCommGroup X] [Module ℝ X] (τ υ : TopologicalSpace X) :
    Set (Set X) :=
  {W | ∃ (U : ℕ → Set X) (V : Set X),
    (∀ k, U k ∈ @nhds X υ 0) ∧ V ∈ @nhds X τ 0 ∧ W = wiwegerBasisSet U V}

private lemma wiweger_zero_mem_term {X : Type*} [AddCommGroup X] [Module ℝ X]
    {τ υ : TopologicalSpace X} {U : ℕ → Set X} {V : Set X} (hU : ∀ k, U k ∈ @nhds X υ 0)
    (hV : V ∈ @nhds X τ 0) (k : ℕ) : (0 : X) ∈ U k ∩ ((k + 1 : ℝ) • V) :=
  ⟨by let _ := υ; exact mem_of_mem_nhds (hU k),
   0, by let _ := τ; exact mem_of_mem_nhds hV, smul_zero _⟩

/-- `ModuleFilterBasis` generating Wiweger's mixed topology `γ[τ, υ]`. -/
def wiwegerModuleFilterBasis {X : Type*} [AddCommGroup X] [Module ℝ X]
    (τ υ : TopologicalSpace X) (hτg : @IsTopologicalAddGroup X τ _)
    (hτs : @ContinuousSMul ℝ X _ _ τ) (hυg : @IsTopologicalAddGroup X υ _)
    (hυs : @ContinuousSMul ℝ X _ _ υ) : ModuleFilterBasis ℝ X :=
  { toAddGroupFilterBasis := @addGroupFilterBasisOfComm X _ (wiwegerSets τ υ)
      ⟨wiwegerBasisSet (fun _ ↦ univ) univ, fun _ ↦ univ, univ,
        fun _ ↦ univ_mem, univ_mem, rfl⟩
      (fun _ _ ⟨U₁, V₁, hU₁, hV₁, hE₁⟩ ⟨U₂, V₂, hU₂, hV₂, hE₂⟩ ↦ by
        subst hE₁ hE₂
        exact ⟨wiwegerBasisSet (fun k ↦ U₁ k ∩ U₂ k) (V₁ ∩ V₂),
          ⟨fun k ↦ U₁ k ∩ U₂ k, V₁ ∩ V₂, fun k ↦ Filter.inter_mem (hU₁ k) (hU₂ k),
            Filter.inter_mem hV₁ hV₂, rfl⟩,
          subset_inter
            (iUnion_mono fun N ↦ sum_range_subset_sum_range
              (fun k ↦ inter_subset_inter inter_subset_left (smul_set_mono inter_subset_left)) N)
            (iUnion_mono fun N ↦ sum_range_subset_sum_range
              (fun k ↦ inter_subset_inter inter_subset_right
                (smul_set_mono inter_subset_right)) N)⟩)
      (fun _ ⟨U, V, _, _, hE⟩ ↦ by subst hE; exact mem_iUnion.mpr ⟨0, by simp⟩)
      (fun _ ⟨U, V, hU, hV, hE⟩ ↦ by
        subst hE; let V' : Set X := balancedCore ℝ V
        have hV'_nhds : V' ∈ @nhds X τ 0 := by let _ := τ; exact balancedCore_mem_nhds_zero hV
        have hV'_bal : Balanced ℝ V' := balancedCore.balanced V
        have hV'_sub : V' ⊆ V := balancedCore_subset V
        let U' : ℕ → Set X := fun k ↦ U (2 * k) ∩ U (2 * k + 1)
        have hU' : ∀ k, U' k ∈ @nhds X υ 0 := fun k ↦ Filter.inter_mem (hU _) (hU _)
        refine ⟨wiwegerBasisSet U' V', ⟨U', V', hU', hV'_nhds, rfl⟩, ?_⟩
        rintro _ ⟨x, hx, y, hy, rfl⟩
        obtain ⟨N₁, hxN⟩ := mem_iUnion.mp hx; obtain ⟨N₂, hyN⟩ := mem_iUnion.mp hy
        let M := max N₁ N₂
        have hxM := sum_range_mono_of_zero_mem _ (wiweger_zero_mem_term hU' hV'_nhds)
          (le_max_left N₁ N₂) hxN
        have hyM := sum_range_mono_of_zero_mem _ (wiweger_zero_mem_term hU' hV'_nhds)
          (le_max_right N₁ N₂) hyN
        refine mem_iUnion.mpr ⟨2 * M, sum_range_interleave_subset _ _ (fun k ↦ ?_) (fun k ↦ ?_) M
          (add_mem_add hxM hyM)⟩
        · refine inter_subset_inter inter_subset_left ?_
          rintro _ ⟨v, hv, hEq⟩; rw [← hEq]; have hpos : (0 : ℝ) < 2 * (k : ℝ) + 1 := by positivity
          refine ⟨((k + 1 : ℝ) / (2 * (k : ℝ) + 1)) • v,
            hV'_sub (hV'_bal ((k + 1 : ℝ) / (2 * (k : ℝ) + 1)) ?_ (smul_mem_smul_set hv)), ?_⟩
          · rw [Real.norm_of_nonneg (by positivity), div_le_one hpos]; linarith
          · have h2k : ((2 * k : ℕ) : ℝ) + 1 = 2 * (k : ℝ) + 1 := by push_cast; rfl
            change (((2 * k : ℕ) : ℝ) + 1) • (((k + 1 : ℝ) / (2 * (k : ℝ) + 1)) • v) =
              (k + 1 : ℝ) • v
            rw [h2k, smul_smul, mul_div_cancel₀ _ hpos.ne']
        · refine inter_subset_inter inter_subset_right ?_
          rintro _ ⟨v, hv, hEq⟩; rw [← hEq]; have hpos : (0 : ℝ) < 2 * (k : ℝ) + 1 + 1 := by
            positivity
          refine ⟨((k + 1 : ℝ) / (2 * (k : ℝ) + 1 + 1)) • v,
            hV'_sub (hV'_bal ((k + 1 : ℝ) / (2 * (k : ℝ) + 1 + 1)) ?_ (smul_mem_smul_set hv)), ?_⟩
          · rw [Real.norm_of_nonneg (by positivity), div_le_one hpos]; linarith
          · have h2k : ((2 * k + 1 : ℕ) + 1 : ℝ) = 2 * (k : ℝ) + 1 + 1 := by push_cast; rfl
            change ((2 * k + 1 : ℕ) + 1 : ℝ) • (((k + 1 : ℝ) / (2 * (k : ℝ) + 1 + 1)) • v) =
              (k + 1 : ℝ) • v
            rw [h2k, smul_smul, mul_div_cancel₀ _ hpos.ne'])
      (fun _ ⟨U, V, hU, hV, hE⟩ ↦ by
        subst hE
        have hUn : ∀ k, -U k ∈ @nhds X υ 0 := fun k ↦ by
          let _ := υ; exact neg_mem_nhds_zero _ (hU k)
        have hVn : -V ∈ @nhds X τ 0 := by let _ := τ; exact neg_mem_nhds_zero _ hV
        refine ⟨wiwegerBasisSet (fun k ↦ -U k) (-V), ⟨_, _, hUn, hVn, rfl⟩, fun x hx ↦ ?_⟩
        have hmem := smul_wiwegerBasisSet_subset (-1 : ℝ) (fun k ↦ -U k) (-V) (smul_mem_smul_set hx)
        simpa [neg_one_smul] using hmem)
    smul' := fun {_} ⟨U, V, hU, hV, hE⟩ ↦ by
      subst hE
      let U' : ℕ → Set X := fun k ↦ balancedCore ℝ (U k)
      let V' : Set X := balancedCore ℝ V
      have hU' : ∀ k, U' k ∈ @nhds X υ 0 := fun k ↦ by
        let _ := υ; exact balancedCore_mem_nhds_zero (hU k)
      have hV' : V' ∈ @nhds X τ 0 := by let _ := τ; exact balancedCore_mem_nhds_zero hV
      refine ⟨Metric.closedBall (0 : ℝ) 1, Metric.closedBall_mem_nhds 0 zero_lt_one,
        wiwegerBasisSet U' V', ⟨U', V', hU', hV', rfl⟩, ?_⟩
      rintro _ ⟨c, hc, x, hx, rfl⟩; rw [mem_closedBall_zero_iff] at hc
      have hmem := smul_wiwegerBasisSet_subset c U' V' (smul_mem_smul_set hx)
      exact iUnion_mono (fun N ↦ sum_range_subset_sum_range (fun k ↦ inter_subset_inter
        (((balancedCore.balanced (U k)) c hc).trans (balancedCore_subset (U k)))
        (smul_set_mono (((balancedCore.balanced V) c hc).trans (balancedCore_subset V)))) N) hmem
    smul_left' := fun c {_} ⟨U, V, hU, hV, hE⟩ ↦ by
      subst hE; by_cases hc : c = 0
      · subst hc; refine ⟨wiwegerBasisSet U V, ⟨U, V, hU, hV, rfl⟩, fun x _ ↦ ?_⟩
        rw [mem_preimage, zero_smul]; exact mem_iUnion.mpr ⟨0, by simp⟩
      · have hUc : ∀ k, c⁻¹ • U k ∈ @nhds X υ 0 := fun k ↦ by
          let _ := υ
          have hpre : (c • · : X → X) ⁻¹' U k ∈ 𝓝 (0 : X) :=
            (continuous_const_smul c).tendsto 0 (by simpa [smul_zero] using hU k)
          refine Filter.mem_of_superset hpre fun x hx ↦ ⟨c • x, hx, inv_smul_smul₀ hc x⟩
        have hVc : c⁻¹ • V ∈ @nhds X τ 0 := by
          let _ := τ
          have hpre : (c • · : X → X) ⁻¹' V ∈ 𝓝 (0 : X) :=
            (continuous_const_smul c).tendsto 0 (by simpa [smul_zero] using hV)
          refine Filter.mem_of_superset hpre fun x hx ↦ ⟨c • x, hx, inv_smul_smul₀ hc x⟩
        refine ⟨wiwegerBasisSet (fun k ↦ c⁻¹ • U k) (c⁻¹ • V), ⟨_, _, hUc, hVc, rfl⟩, fun x hx ↦ ?_⟩
        have hmem := smul_wiwegerBasisSet_subset c (fun k ↦ c⁻¹ • U k) (c⁻¹ • V)
          (smul_mem_smul_set hx)
        have hsimp : ∀ S : Set X, c • (c⁻¹ • S) = S := fun S ↦ by
          rw [smul_smul, mul_inv_cancel₀ hc, one_smul]
        simpa [mem_preimage, hsimp] using hmem
    smul_right' := fun m₀ {_} ⟨U, V, hU, hV, hE⟩ ↦ by
      subst hE
      have h1 : ∀ᶠ c : ℝ in 𝓝 0, c • m₀ ∈ U 0 := by
        let _ := υ; exact ((continuous_id.smul continuous_const).tendsto 0).eventually
          (by simpa using hU 0)
      have h2 : ∀ᶠ c : ℝ in 𝓝 0, c • m₀ ∈ V := by
        let _ := τ; exact ((continuous_id.smul continuous_const).tendsto 0).eventually
          (by simpa using hV)
      filter_upwards [h1, h2] with c hcU hcV
      exact mem_iUnion.mpr ⟨1, by simpa using ⟨hcU, hcV⟩⟩ }

@[instance_reducible] private def wiwegerMixedTopologyAux {X : Type*} [AddCommGroup X]
    [Module ℝ X] (τ υ : TopologicalSpace X) : TopologicalSpace X := by
  classical
  exact if h : @IsTopologicalAddGroup X τ _ ∧ @ContinuousSMul ℝ X _ _ τ ∧
      @IsTopologicalAddGroup X υ _ ∧ @ContinuousSMul ℝ X _ _ υ then
    (wiwegerModuleFilterBasis τ υ h.1 h.2.1 h.2.2.1 h.2.2.2).topology
  else υ

/-- **Construction 4.d.2** (`main.tex` lines 1938--1952, Wiweger 1961): the mixed topology
`γ[τ, υ]` generated by `wiwegerBasisSet`. -/
@[instance_reducible] def wiwegerMixedTopology {X : Type*} [AddCommGroup X] [Module ℝ X]
    (τ υ : TopologicalSpace X) : TopologicalSpace X :=
  wiwegerMixedTopologyAux τ υ

private lemma addGroup_top_le_of_nhds_zero {X : Type*} [AddCommGroup X] {σ₁ σ₂ : TopologicalSpace X}
    (h₁ : @IsTopologicalAddGroup X σ₁ _) (h₂ : @IsTopologicalAddGroup X σ₂ _)
    (h0 : @nhds X σ₁ 0 ≤ @nhds X σ₂ 0) : σ₁ ≤ σ₂ := by
  rw [le_iff_nhds]; intro x
  have e₁ : @nhds X σ₁ x = comap (· - x) (@nhds X σ₁ 0) := by
    let _ := σ₁; exact (nhds_translation_sub x).symm
  have e₂ : @nhds X σ₂ x = comap (· - x) (@nhds X σ₂ 0) := by
    let _ := σ₂; exact (nhds_translation_sub x).symm
  rw [e₁, e₂]; exact comap_mono h0

private lemma exists_halve_seq {X : Type*} [AddCommGroup X] {σ : TopologicalSpace X}
    (hσ : @IsTopologicalAddGroup X σ _) {W : Set X} (hW : W ∈ @nhds X σ 0) :
    ∃ S : ℕ → Set X, (∀ k, S k ∈ @nhds X σ 0) ∧ ∀ N, (Finset.range N).sum S ⊆ W := by
  let _ := σ
  have step : ∀ A : {T : Set X // T ∈ 𝓝 (0 : X)},
      ∃ B : {T : Set X // T ∈ 𝓝 (0 : X)}, B.1 + B.1 ⊆ A.1 := fun A ↦ by
    obtain ⟨B, hBo, hB0, hBB⟩ := exists_open_nhds_zero_add_subset A.2
    exact ⟨⟨B, hBo.mem_nhds hB0⟩, hBB⟩
  choose nxt hnxt using step
  let seq : ℕ → {T : Set X // T ∈ 𝓝 (0 : X)} := fun k ↦ nxt^[k] ⟨W, hW⟩
  have hrec : ∀ N k, (Finset.range N).sum (fun j ↦ (seq (k + j + 1)).1) + (seq (k + N)).1 ⊆
      (seq k).1 := by
    intro N; induction N with
    | zero => intro k; simp
    | succ N ih =>
      intro k; rw [Finset.sum_range_succ, add_assoc]
      have heq1 : k + (N + 1) = k + N + 1 := by omega
      have heq2 : seq (k + N + 1) = nxt (seq (k + N)) := Function.iterate_succ_apply' nxt _ _
      rw [heq1, heq2]
      exact (add_subset_add Subset.rfl (hnxt (seq (k + N)))).trans (ih k)
  refine ⟨fun k ↦ (seq (k + 1)).1, fun k ↦ (seq (k + 1)).2, fun N x hx ↦ ?_⟩
  have h0 : (0 : X) ∈ (seq N).1 := mem_of_mem_nhds (seq N).2
  have hmem : x ∈ (Finset.range N).sum (fun j ↦ (seq (0 + j + 1)).1) + (seq (0 + N)).1 := by
    simpa [Nat.zero_add] using add_mem_add hx h0
  exact hrec N 0 hmem

section WiwegerProperties
variable {X : Type*} [AddCommGroup X] [Module ℝ X] {τ υ : TopologicalSpace X}

private lemma wiwegerMixedTopology_eq (hτg : @IsTopologicalAddGroup X τ _)
    (hτs : @ContinuousSMul ℝ X _ _ τ) (hυg : @IsTopologicalAddGroup X υ _)
    (hυs : @ContinuousSMul ℝ X _ _ υ) :
    wiwegerMixedTopology τ υ = (wiwegerModuleFilterBasis τ υ hτg hτs hυg hυs).topology := by
  have heq : wiwegerMixedTopology τ υ = wiwegerMixedTopologyAux τ υ := by rfl
  rw [heq, wiwegerMixedTopologyAux]
  exact dite_eq_left ⟨hτg, hτs, hυg, hυs⟩

theorem nhds_zero_wiwegerMixedTopology_hasBasis (hτg : @IsTopologicalAddGroup X τ _)
    (hτs : @ContinuousSMul ℝ X _ _ τ) (hυg : @IsTopologicalAddGroup X υ _)
    (hυs : @ContinuousSMul ℝ X _ _ υ) :
    HasBasis (@nhds X (wiwegerMixedTopology τ υ) 0)
      (fun p : (ℕ → Set X) × Set X ↦ (∀ k, p.1 k ∈ @nhds X υ 0) ∧ p.2 ∈ @nhds X τ 0)
      (fun p ↦ wiwegerBasisSet p.1 p.2) := by
  rw [wiwegerMixedTopology_eq hτg hτs hυg hυs]
  have hb := (wiwegerModuleFilterBasis τ υ hτg hτs hυg hυs).toAddGroupFilterBasis.nhds_zero_hasBasis
  refine ⟨fun W ↦ hb.mem_iff.trans ⟨?_, ?_⟩⟩
  · rintro ⟨_, ⟨U, V, hU, hV, hE⟩, hsub⟩; subst hE; exact ⟨(U, V), ⟨hU, hV⟩, hsub⟩
  · rintro ⟨⟨U, V⟩, ⟨hU, hV⟩, hsub⟩; exact ⟨wiwegerBasisSet U V, ⟨U, V, hU, hV, rfl⟩, hsub⟩

/-- **(W1)** (`main.tex` line 1956): `wiwegerMixedTopology τ υ` is a topological additive group. -/
theorem isTopologicalAddGroup_wiwegerMixedTopology (hτg : @IsTopologicalAddGroup X τ _)
    (hτs : @ContinuousSMul ℝ X _ _ τ) (hυg : @IsTopologicalAddGroup X υ _)
    (hυs : @ContinuousSMul ℝ X _ _ υ) :
    @IsTopologicalAddGroup X (wiwegerMixedTopology τ υ) _ := by
  rw [wiwegerMixedTopology_eq hτg hτs hυg hυs]
  exact (wiwegerModuleFilterBasis τ υ hτg hτs hυg hυs).toAddGroupFilterBasis.isTopologicalAddGroup

/-- **(W1)** (`main.tex` line 1956): `wiwegerMixedTopology τ υ` has continuous scalar action. -/
theorem continuousSMul_wiwegerMixedTopology (hτg : @IsTopologicalAddGroup X τ _)
    (hτs : @ContinuousSMul ℝ X _ _ τ) (hυg : @IsTopologicalAddGroup X υ _)
    (hυs : @ContinuousSMul ℝ X _ _ υ) :
    @ContinuousSMul ℝ X _ _ (wiwegerMixedTopology τ υ) := by
  rw [wiwegerMixedTopology_eq hτg hτs hυg hυs]
  exact (wiwegerModuleFilterBasis τ υ hτg hτs hυg hυs).continuousSMul

/-- **(W2)** (`main.tex` line 1957): `wiwegerMixedTopology τ υ` is coarser than `τ` when `τ ≤ υ`. -/
theorem le_wiwegerMixedTopology (hτg : @IsTopologicalAddGroup X τ _)
    (hτs : @ContinuousSMul ℝ X _ _ τ) (hυg : @IsTopologicalAddGroup X υ _)
    (hυs : @ContinuousSMul ℝ X _ _ υ) (hle : τ ≤ υ) : τ ≤ wiwegerMixedTopology τ υ := by
  refine addGroup_top_le_of_nhds_zero hτg
    (isTopologicalAddGroup_wiwegerMixedTopology hτg hτs hυg hυs) fun W hW ↦ ?_
  obtain ⟨⟨U, V⟩, ⟨hU, hV⟩, hsub⟩ :=
    (nhds_zero_wiwegerMixedTopology_hasBasis hτg hτs hυg hυs).mem_iff.mp hW
  refine Filter.mem_of_superset (Filter.inter_mem (nhds_mono hle (hU 0)) hV) fun x hx ↦ hsub ?_
  exact mem_iUnion.mpr ⟨1, by simpa using hx⟩

/-- **(W2)** (`main.tex` line 1957): `wiwegerMixedTopology τ υ` is finer than `υ`. -/
theorem wiwegerMixedTopology_le (hτg : @IsTopologicalAddGroup X τ _)
    (hτs : @ContinuousSMul ℝ X _ _ τ) (hυg : @IsTopologicalAddGroup X υ _)
    (hυs : @ContinuousSMul ℝ X _ _ υ) : wiwegerMixedTopology τ υ ≤ υ := by
  refine addGroup_top_le_of_nhds_zero
    (isTopologicalAddGroup_wiwegerMixedTopology hτg hτs hυg hυs) hυg fun W hW ↦ ?_
  obtain ⟨U, hU, hsum⟩ := exists_halve_seq hυg hW
  refine (nhds_zero_wiwegerMixedTopology_hasBasis hτg hτs hυg hυs).mem_iff.mpr
    ⟨(U, univ), ⟨hU, univ_mem⟩, iUnion_subset fun N ↦ ?_⟩
  exact (sum_range_subset_sum_range (fun _ ↦ inter_subset_left) N).trans (hsum N)

/-- **(W1)** (`main.tex` line 1956): `wiwegerMixedTopology τ υ` is Hausdorff when `υ` is. -/
theorem t2Space_wiwegerMixedTopology (hτg : @IsTopologicalAddGroup X τ _)
    (hτs : @ContinuousSMul ℝ X _ _ τ) (hυg : @IsTopologicalAddGroup X υ _)
    (hυs : @ContinuousSMul ℝ X _ _ υ) (hυt2 : @T2Space X υ) :
    @T2Space X (wiwegerMixedTopology τ υ) :=
  t2Space_antitone (wiwegerMixedTopology_le hτg hτs hυg hυs) hυt2

/-- **(W3)** (`main.tex` line 1958): `wiwegerMixedTopology τ υ` and `υ` induce the exact same
subspace topology on every `τ`-bounded subset `D ⊆ X`. -/
theorem instTopologicalSpaceSubtype_wiwegerMixedTopology_eq (hτg : @IsTopologicalAddGroup X τ _)
    (hτs : @ContinuousSMul ℝ X _ _ τ) (hυg : @IsTopologicalAddGroup X υ _)
    (hυs : @ContinuousSMul ℝ X _ _ υ) {D : Set X} (hD : @IsVonNBounded ℝ X _ _ _ τ D) :
    induced (Subtype.val : D → X) (wiwegerMixedTopology τ υ) =
      induced (Subtype.val : D → X) υ := by
  refine le_antisymm (induced_mono (wiwegerMixedTopology_le hτg hτs hυg hυs)) ?_
  rw [le_iff_nhds]; rintro ⟨x₀, hx₀⟩
  rw [@nhds_induced _ _ (wiwegerMixedTopology τ υ), @nhds_induced _ _ υ]
  intro S hS; obtain ⟨W, hW, hWS⟩ := mem_comap.mp hS
  have hW0 : (fun z ↦ z + x₀) ⁻¹' W ∈ @nhds X (wiwegerMixedTopology τ υ) 0 := by
    let _ := wiwegerMixedTopology τ υ
    have _ := isTopologicalAddGroup_wiwegerMixedTopology hτg hτs hυg hυs
    exact (continuous_id.add continuous_const).tendsto 0 (by simpa using hW)
  obtain ⟨⟨U, V⟩, ⟨hU, hV⟩, hsub⟩ :=
    (nhds_zero_wiwegerMixedTopology_hasBasis hτg hτs hυg hυs).mem_iff.mp hW0
  have hDsub : @IsVonNBounded ℝ X _ _ _ τ (D - {x₀}) := by
    let _ := τ; exact hD.sub (isVonNBounded_singleton x₀)
  obtain ⟨r, hr⟩ := absorbs_iff_norm.mp (hDsub hV)
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge r
  have habs : D - {x₀} ⊆ ((N₀ : ℝ) + 1) • V :=
    hr (N₀ + 1 : ℝ) (by rw [Real.norm_of_nonneg (by positivity)]; linarith)
  have hUx₀ : (fun z ↦ z - x₀) ⁻¹' U N₀ ∈ @nhds X υ x₀ := by
    let _ := υ; exact (continuous_id.sub continuous_const).tendsto x₀ (by simpa using hU N₀)
  refine ⟨(fun z ↦ z - x₀) ⁻¹' U N₀, hUx₀, fun ⟨d, hd⟩ hdU ↦ hWS ?_⟩
  have hzero (k : ℕ) : (0 : X) ∈ U k ∩ ((k + 1 : ℝ) • V) :=
    ⟨by let _ := υ; exact mem_of_mem_nhds (hU k), 0, by let _ := τ; exact mem_of_mem_nhds hV,
      smul_zero _⟩
  have h0sum : (0 : X) ∈ (Finset.range N₀).sum (fun k ↦ U k ∩ ((k + 1 : ℝ) • V)) :=
    sum_range_mono_of_zero_mem _ hzero (Nat.zero_le N₀) (by simp)
  have hd_mem : d - x₀ ∈ U N₀ ∩ ((N₀ + 1 : ℝ) • V) := ⟨hdU, habs (sub_mem_sub hd rfl)⟩
  have hsum : d - x₀ ∈ wiwegerBasisSet U V := mem_iUnion.mpr ⟨N₀ + 1, by
    rw [Finset.sum_range_succ]; simpa using add_mem_add h0sum hd_mem⟩
  simpa [sub_add_cancel] using hsub hsum

/-- **(W3\*)** (`main.tex` lines 1960--1966, Wiweger 2.2.2): when `τ` admits a `τ`-bounded
`0`-neighborhood, `wiwegerMixedTopology τ υ` is the finest vector topology agreeing with `υ` on
all `τ`-bounded subsets. -/
theorem wiwegerMixedTopology_le_of_exists_vonNBounded (hτg : @IsTopologicalAddGroup X τ _)
    (hτs : @ContinuousSMul ℝ X _ _ τ) (hυg : @IsTopologicalAddGroup X υ _)
    (hυs : @ContinuousSMul ℝ X _ _ υ)
    (hbdd : ∃ V₀ ∈ @nhds X τ 0, @IsVonNBounded ℝ X _ _ _ τ V₀)
    {σ : TopologicalSpace X} (hσg : @IsTopologicalAddGroup X σ _)
    (heq : ∀ D : Set X, @IsVonNBounded ℝ X _ _ _ τ D →
      induced (Subtype.val : D → X) σ = induced (Subtype.val : D → X) υ) :
    wiwegerMixedTopology τ υ ≤ σ := by
  obtain ⟨V₀, hV₀, hV₀_bdd⟩ := hbdd
  refine addGroup_top_le_of_nhds_zero
    (isTopologicalAddGroup_wiwegerMixedTopology hτg hτs hυg hυs) hσg fun W hW ↦ ?_
  obtain ⟨S, hS, hsum⟩ := exists_halve_seq hσg hW
  have hexU : ∀ k : ℕ, ∃ U ∈ @nhds X υ 0, U ∩ ((k + 1 : ℝ) • V₀) ⊆ S k := fun k ↦ by
    let D : Set X := ((k + 1 : ℝ) • V₀)
    have hD_bdd : @IsVonNBounded ℝ X _ _ _ τ D := by
      let _ := τ; exact hV₀_bdd.image ((k + 1 : ℝ) • ContinuousLinearMap.id ℝ X)
    have h0D : (0 : X) ∈ D := ⟨0, by let _ := τ; exact mem_of_mem_nhds hV₀, smul_zero _⟩
    have hmem_σ : ((Subtype.val : D → X) ⁻¹' S k) ∈
        @nhds D (induced (Subtype.val : D → X) σ) ⟨0, h0D⟩ := by
      rw [@nhds_induced _ _ σ]; exact ⟨S k, hS k, Subset.rfl⟩
    rw [heq D hD_bdd, @nhds_induced _ _ υ] at hmem_σ
    obtain ⟨U, hU, hUS⟩ := mem_comap.mp hmem_σ
    exact ⟨U, hU, fun x ⟨hxU, hxD⟩ ↦ hUS (a := ⟨x, hxD⟩) hxU⟩
  choose U hU hUS using hexU
  exact (nhds_zero_wiwegerMixedTopology_hasBasis hτg hτs hυg hυs).mem_iff.mpr
    ⟨(U, V₀), ⟨hU, hV₀⟩, iUnion_subset fun N ↦ (sum_range_subset_sum_range hUS N).trans (hsum N)⟩
end WiwegerProperties

theorem isLinearCoarserTopology_wiwegerMixedTopology {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {τ υ : TopologicalSpace X}
    (hτ : IsLinearCoarserTopology X τ) (hυ : IsLinearCoarserTopology X υ) (hle : τ ≤ υ) :
    IsLinearCoarserTopology X (wiwegerMixedTopology τ υ) := by
  obtain ⟨hτg, hτs, _, hτn⟩ := isLinearCoarserTopology_iff.mp hτ
  obtain ⟨hυg, hυs, hυt2, _⟩ := isLinearCoarserTopology_iff.mp hυ
  exact isLinearCoarserTopology_iff.mpr
    ⟨isTopologicalAddGroup_wiwegerMixedTopology hτg hτs hυg hυs,
      continuousSMul_wiwegerMixedTopology hτg hτs hυg hυs,
      t2Space_wiwegerMixedTopology hτg hτs hυg hυs hυt2,
      hτn.trans (le_wiwegerMixedTopology hτg hτs hυg hυs hle)⟩

theorem wiwegerMixedTopology_norm_le_of_eq_on_vonNBounded {Y : Type*} [SeminormedAddCommGroup Y]
    [NormedSpace ℝ Y] {υ σ : TopologicalSpace Y} (hυg : @IsTopologicalAddGroup Y υ _)
    (hυs : @ContinuousSMul ℝ Y _ _ υ) (hσg : @IsTopologicalAddGroup Y σ _)
    (heq : ∀ D : Set Y, @IsVonNBounded ℝ Y _ _ _ UniformSpace.toTopologicalSpace D →
      induced (Subtype.val : D → Y) σ = induced (Subtype.val : D → Y) υ) :
    wiwegerMixedTopology UniformSpace.toTopologicalSpace υ ≤ σ :=
  wiwegerMixedTopology_le_of_exists_vonNBounded inferInstance inferInstance hυg hυs
    ⟨Metric.closedBall 0 1, Metric.closedBall_mem_nhds 0 zero_lt_one,
      NormedSpace.isVonNBounded_closedBall ℝ Y 1⟩ hσg heq

/-- Functoriality of `wiwegerMixedTopology` under doubly continuous linear maps. -/
theorem continuous_wiwegerMixedTopology_of_continuous {X Y : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y] {τX υX : TopologicalSpace X} {τY υY : TopologicalSpace Y}
    (hτXg : @IsTopologicalAddGroup X τX _) (hτXs : @ContinuousSMul ℝ X _ _ τX)
    (hυXg : @IsTopologicalAddGroup X υX _) (hυXs : @ContinuousSMul ℝ X _ _ υX)
    (hτYg : @IsTopologicalAddGroup Y τY _) (hτYs : @ContinuousSMul ℝ Y _ _ τY)
    (hυYg : @IsTopologicalAddGroup Y υY _) (hυYs : @ContinuousSMul ℝ Y _ _ υY)
    {f : X → Y} (hf_lin : IsLinearMap ℝ f)
    (hfτ : @Continuous X Y τX τY f) (hfυ : @Continuous X Y υX υY f) :
    @Continuous X Y (wiwegerMixedTopology τX υX) (wiwegerMixedTopology τY υY) f := by
  have hsum_img : ∀ (A : ℕ → Set X) (N : ℕ),
      (Finset.range N).sum A ⊆ f ⁻¹' ((Finset.range N).sum fun k ↦ f '' A k) := by
    intro A N; induction N with
    | zero =>
      intro x hx; simp only [Finset.range_zero, Finset.sum_empty, Set.mem_zero] at hx
      simp [hx, hf_lin.map_zero]
    | succ N ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      rintro _ ⟨a, ha, b, hb, rfl⟩
      rw [mem_preimage, hf_lin.map_add]; exact add_mem_add (ih ha) ⟨b, hb, rfl⟩
  let τmX := wiwegerMixedTopology τX υX; let τmY := wiwegerMixedTopology τY υY
  have h0 : Tendsto f (@nhds X τmX 0) (@nhds Y τmY 0) := by
    rw [(nhds_zero_wiwegerMixedTopology_hasBasis hτYg hτYs hυYg hυYs).tendsto_right_iff]
    rintro ⟨U, V⟩ ⟨hU, hV⟩
    have hU' : ∀ k, f ⁻¹' U k ∈ @nhds X υX 0 := fun k ↦ by
      let _ := υX; let _ := υY; exact hfυ.tendsto 0 (by simpa [hf_lin.map_zero] using hU k)
    have hV' : f ⁻¹' V ∈ @nhds X τX 0 := by
      let _ := τX; let _ := τY; exact hfτ.tendsto 0 (by simpa [hf_lin.map_zero] using hV)
    refine Filter.mem_of_superset ((nhds_zero_wiwegerMixedTopology_hasBasis
      hτXg hτXs hυXg hυXs).mem_of_mem (i := (fun k ↦ f ⁻¹' U k, f ⁻¹' V)) ⟨hU', hV'⟩) ?_
    refine iUnion_subset fun N x hx ↦ mem_preimage.mpr (mem_iUnion.mpr ⟨N, ?_⟩)
    refine sum_range_subset_sum_range (fun k ↦ ?_) N (hsum_img _ N hx)
    rintro _ ⟨z, ⟨hzU, v, hvV, hzv⟩, rfl⟩
    exact ⟨hzU, f v, hvV, by change (k + 1 : ℝ) • f v = f z; rw [← hzv, hf_lin.map_smul]⟩
  have hgx := isTopologicalAddGroup_wiwegerMixedTopology hτXg hτXs hυXg hυXs
  have hgy := isTopologicalAddGroup_wiwegerMixedTopology hτYg hτYs hυYg hυYs
  let _ := τmX; let _ := τmY
  rw [continuous_iff_continuousAt]; intro x; change Tendsto f (@nhds X τmX x) (@nhds Y τmY (f x))
  rw [← @nhds_translation_sub X _ τmX hgx x, ← @nhds_translation_sub Y _ τmY hgy (f x)]
  refine tendsto_comap_iff.mpr ?_
  have hsub : ((fun y ↦ y - f x) ∘ f) = f ∘ (fun z ↦ z - x) := funext fun z ↦ by
    dsimp [Function.comp_def]; exact (hf_lin.map_sub z x).symm
  rw [hsub]; exact h0.comp tendsto_comap

/-- **Lemma 4.d.3** (`main.tex` lines 2003--2010): if `τ` and `υ` are both `⊕`-compatible with
`(τE, τX)` and `υ` is coarser than `τ` (`τ ≤ υ`), then `wiwegerMixedTopology τ υ` is also
`⊕`-compatible with `(τE, τX)`. -/
theorem isDirectSumCompatibleAt_wiwegerMixedTopology_same {Γ E : Type*} {X : Γ → Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [CoeFun E (fun _ ↦ Γ → ℝ)] [IsBanachSequenceSpace Γ E]
    [∀ γ, NormedAddCommGroup (X γ)] [∀ γ, NormedSpace ℝ (X γ)]
    {τE : TopologicalSpace E} {τX : ∀ γ, TopologicalSpace (X γ)}
    {τ υ : TopologicalSpace (DirectSumSeq Γ E X)} {u : ∀ γ, X γ} {hu : ∀ γ, ‖u γ‖ = 1}
    (hτ : IsDirectSumCompatibleAt τE τX τ u hu) (hυ : IsDirectSumCompatibleAt τE τX υ u hu)
    (hle : τ ≤ υ) :
    IsDirectSumCompatibleAt τE τX (wiwegerMixedTopology τ υ) u hu := by
  obtain ⟨hτ1, _, hτ3, hτ4⟩ := isDirectSumCompatibleAt_iff.mp hτ
  obtain ⟨hυ1, hυ2, _, _⟩ := isDirectSumCompatibleAt_iff.mp hυ
  obtain ⟨hτg, hτs, _, _⟩ := isLinearCoarserTopology_iff.mp hτ1
  obtain ⟨hυg, hυs, _, _⟩ := isLinearCoarserTopology_iff.mp hυ1
  have hW2_left := le_wiwegerMixedTopology hτg hτs hυg hυs hle
  have hW2_right := wiwegerMixedTopology_le hτg hτs hυg hυs
  exact isDirectSumCompatibleAt_iff.mpr
    ⟨isLinearCoarserTopology_wiwegerMixedTopology hτ1 hυ1 hle,
      fun γ ↦ isSeqContinuousWRT_iff.mpr fun _ _ hxs ↦
        isSeqContinuousWRT_iff.mp (hυ2 γ) (hxs.mono_right (nhds_mono hW2_right)),
      fun γ ↦ isSeqContinuousWRT_iff.mpr fun _ _ hvs ↦
        (isSeqContinuousWRT_iff.mp (hτ3 γ) hvs).mono_right (nhds_mono hW2_left),
      isSeqContinuousWRT_iff.mpr fun _ _ has ↦
        (isSeqContinuousWRT_iff.mp hτ4 has).mono_right (nhds_mono hW2_left)⟩

/-- Componentwise mixed version of **Lemma 4.d.3**: if `π_γ`, `j_γ`, `j_E` are continuous for
both `(τE, τX, τ)` and `(υE, υX, υ)` with `τ ≤ υ`, then `wiwegerMixedTopology τ υ` is
`⊕`-compatible with `(wiwegerMixedTopology τE υE, fun γ ↦ wiwegerMixedTopology (τX γ) (υX γ))`. -/
theorem isDirectSumCompatibleAt_wiwegerMixedTopology {Γ E : Type*} {X : Γ → Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [CoeFun E (fun _ ↦ Γ → ℝ)] [IsBanachSequenceSpace Γ E]
    [∀ γ, NormedAddCommGroup (X γ)] [∀ γ, NormedSpace ℝ (X γ)]
    {τE υE : TopologicalSpace E} {τX υX : ∀ γ, TopologicalSpace (X γ)}
    {τ υ : TopologicalSpace (DirectSumSeq Γ E X)} {u : ∀ γ, X γ} {hu : ∀ γ, ‖u γ‖ = 1}
    (hτE : IsLinearCoarserTopology E τE) (hυE : IsLinearCoarserTopology E υE)
    (hτX : ∀ γ, IsLinearCoarserTopology (X γ) (τX γ))
    (hυX : ∀ γ, IsLinearCoarserTopology (X γ) (υX γ))
    (hτ : IsLinearCoarserTopology (DirectSumSeq Γ E X) τ)
    (hυ : IsLinearCoarserTopology (DirectSumSeq Γ E X) υ) (hle : τ ≤ υ)
    (hπτ : ∀ γ, @Continuous _ _ τ (τX γ) (coordProj (E := E) (X := X) γ))
    (hπυ : ∀ γ, @Continuous _ _ υ (υX γ) (coordProj (E := E) (X := X) γ))
    (hjτ : ∀ γ, @Continuous _ _ (τX γ) τ (coordEmbed (E := E) (X := X) γ))
    (hjυ : ∀ γ, @Continuous _ _ (υX γ) υ (coordEmbed (E := E) (X := X) γ))
    (heτ : @Continuous _ _ τE τ (seqEmbed (E := E) u hu))
    (heυ : @Continuous _ _ υE υ (seqEmbed (E := E) u hu)) :
    IsDirectSumCompatibleAt (wiwegerMixedTopology τE υE)
      (fun γ ↦ wiwegerMixedTopology (τX γ) (υX γ))
      (wiwegerMixedTopology τ υ) u hu := by
  have hπ_lin (γ : Γ) : IsLinearMap ℝ (coordProj (E := E) (X := X) γ) :=
    ⟨fun x y ↦ by simp, fun c x ↦ by simp⟩
  have hj_lin (γ : Γ) : IsLinearMap ℝ (coordEmbed (E := E) (X := X) γ) :=
    ⟨fun x y ↦ DirectSumSeq.ext (funext fun γ' ↦ by
        classical rw [DirectSumSeq.add_apply, coordEmbed_apply, coordEmbed_apply, coordEmbed_apply]
        split_ifs with h <;> [subst h; skip] <;> simp),
      fun c x ↦ DirectSumSeq.ext (funext fun γ' ↦ by
        classical rw [DirectSumSeq.smul_apply, coordEmbed_apply, coordEmbed_apply]
        split_ifs with h <;> [subst h; skip] <;> simp)⟩
  have he_lin : IsLinearMap ℝ (seqEmbed (E := E) u hu) :=
    ⟨fun a b ↦ DirectSumSeq.ext (funext fun γ ↦ by
        rw [DirectSumSeq.add_apply, seqEmbed_apply, seqEmbed_apply, seqEmbed_apply,
          coe_add, add_smul]),
      fun c a ↦ DirectSumSeq.ext (funext fun γ ↦ by
        rw [DirectSumSeq.smul_apply, seqEmbed_apply, seqEmbed_apply, coe_smul, mul_smul])⟩
  obtain ⟨hτg, hτs, _, _⟩ := isLinearCoarserTopology_iff.mp hτ
  obtain ⟨hυg, hυs, _, _⟩ := isLinearCoarserTopology_iff.mp hυ
  obtain ⟨hτEg, hτEs, _, _⟩ := isLinearCoarserTopology_iff.mp hτE
  obtain ⟨hυEg, hυEs, _, _⟩ := isLinearCoarserTopology_iff.mp hυE
  refine isDirectSumCompatibleAt_iff.mpr ⟨isLinearCoarserTopology_wiwegerMixedTopology hτ hυ hle,
    fun γ ↦ ?_, fun γ ↦ ?_, ?_⟩
  · obtain ⟨hτXg, hτXs, _, _⟩ := isLinearCoarserTopology_iff.mp (hτX γ)
    obtain ⟨hυXg, hυXs, _, _⟩ := isLinearCoarserTopology_iff.mp (hυX γ)
    exact seqContinuousWRT_of_continuous <| continuous_wiwegerMixedTopology_of_continuous
      hτg hτs hυg hυs hτXg hτXs hυXg hυXs (hπ_lin γ) (hπτ γ) (hπυ γ)
  · obtain ⟨hτXg, hτXs, _, _⟩ := isLinearCoarserTopology_iff.mp (hτX γ)
    obtain ⟨hυXg, hυXs, _, _⟩ := isLinearCoarserTopology_iff.mp (hυX γ)
    exact seqContinuousWRT_of_continuous <| continuous_wiwegerMixedTopology_of_continuous
      hτXg hτXs hυXg hυXs hτg hτs hυg hυs (hj_lin γ) (hjτ γ) (hjυ γ)
  · exact seqContinuousWRT_of_continuous <| continuous_wiwegerMixedTopology_of_continuous
      hτEg hτEs hυEg hυEs hτg hτs hυg hυs he_lin heτ heυ

end Papers.arxiv_2411_09430
