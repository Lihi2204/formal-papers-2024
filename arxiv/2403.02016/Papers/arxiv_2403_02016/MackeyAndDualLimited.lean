module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saak Gabriyelyan, "Limited type subsets of
   locally convex spaces", arXiv:2403.02016v1, https://arxiv.org/abs/2403.02016. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2403_02016/README.md.
-/

public import Papers.arxiv_2403_02016.LimitedBasic
public import Papers.arxiv_2403_02016.FreeAndCpLimited
public import PaperLib.Analysis.LocallyConvex.MackeyTopology
public import PaperLib.Analysis.LocallyConvex.WeakAngelic

import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.Normed.Lp.Schur

/-!
# `(1, ∞)`-Limited Sets, Weakly `p`-Angelic Spaces, and Mackey Dual Limitedness

Characterizations of `(1, ∞)`-limited sets via `ℓ_1`-valued operators, weakly sequentially
`p`-compact vs. weakly `p`-summable criteria, and precompactness equivalences for `(p, ∞)`-limited
and limited sets in Mackey spaces and duals from Saak Gabriyelyan, *Limited type subsets of locally
convex spaces*, `arXiv:2403.02016v1` (Section 3):

1. **`(1, ∞)`-limited sets and `ℓ_1`-valued operators**: relative compactness of `T '' A` in `ℓ_1`
   for `(1, ∞)`-limited sets via Rudin's Lemma 6.3, the barrelled equivalence between
   `(1, ∞)`-limitedness, relative compactness of all `ℓ_1`-images, and uniform tail decay of
   weak-`*` `1`-summable dual sequences, and `(1, ∞)`-limitedness of weakly sequentially precompact
   and precompact sets via Schur's property of `ℓ_1`.
2. **Relatively weakly sequentially `p`-compact sets**: equivalence between `(q, ∞)`-limitedness
   (and `(q, ∞)`-`ℰ`-limitedness) of all relatively weakly sequentially `p`-compact subsets and of
   all weakly `p`-summable sequences.
3. **Mackey spaces and dual `(p, ∞)`-limitedness**: precompactness equivalence on
   `MackeySpace (topDualPairing 𝕜 E)` over weakly `p`-angelic locally complete spaces, its dual
   Mackey formulations under weak-`*` local completeness and `p`-barrelledness, and the `p = ∞`
   specializations (Mackey `c_0`-barrelled with weakly angelic `E'_{w*}`, reflexive with weakly
   angelic `E'_β`, and separable Mackey `c_0`-barrelled, including relative compactness under
   von Neumann completeness).

## Main declarations

- `Papers.arxiv_2403_02016.IsPQLimited.isCompact_closure_image_lp_one`,
  `Papers.arxiv_2403_02016.IsPQLimited.isCoarsePLimited_one`,
  `Papers.arxiv_2403_02016.weakStarOneSummableCLM`,
  `Papers.arxiv_2403_02016.char_one_top_limited_tfae`,
  `Papers.arxiv_2403_02016.isPQLimited_one_top_iff_forall_lp_one`,
  `Papers.arxiv_2403_02016.isPQLimited_one_top_iff_tendsto_tail_of_nonempty`,
  `Papers.arxiv_2403_02016.isPQLimited_one_top_of_isWeaklySeqPPrecompact`,
  `Papers.arxiv_2403_02016.isPQLimited_one_top_of_totallyBounded`
- `Papers.arxiv_2403_02016.forall_isRelWeaklySeqPCompact_isPQLimited_iff`,
  `Papers.arxiv_2403_02016.forall_isRelWeaklySeqPCompact_isPQELimited_iff`
- `Papers.arxiv_2403_02016.totallyBounded_mackeySpace_dual_iff_isPQLimited`,
  `Papers.arxiv_2403_02016.totallyBounded_iff_isPQLimited_of_mackey_isLocallyComplete_weakDual`,
  `Papers.arxiv_2403_02016.totallyBounded_iff_isPQLimited_of_mackey_isPBarrelled`,
  `Papers.arxiv_2403_02016.totallyBounded_iff_isLimited_of_mackey_isC0Barrelled`,
  `Papers.arxiv_2403_02016.totallyBounded_iff_isLimited_of_isReflexiveLCS`,
  `Papers.arxiv_2403_02016.totallyBounded_iff_isLimited_of_separable_mackey_isC0Barrelled`,
  `Papers.arxiv_2403_02016.isCompact_closure_iff_isLimited_of_mackey_or_reflexive_or_separable`

## Source correspondence

`main.tex` (`arXiv:2403.02016v1`):
- `\label{l:1-limited-l1}`: `IsPQLimited.isCompact_closure_image_lp_one`,
  `IsPQLimited.isCoarsePLimited_one`
- `\label{p:char-1-limited}`: `weakStarOneSummableCLM`,
  `summable_and_bddAbove_tail_of_isWeakStarPSummable_one`, `char_one_top_limited_tfae`,
  `isPQLimited_one_top_iff_forall_lp_one`, `isPQLimited_one_top_iff_isCoarsePLimited_one`,
  `isPQLimited_one_top_iff_tendsto_tail_insert_zero`,
  `isPQLimited_one_top_iff_tendsto_tail_of_nonempty`
- `\label{c:weakly-seq-V*}`: `isPQLimited_one_top_of_isWeaklySeqPPrecompact`,
  `isPQLimited_one_top_of_totallyBounded`
- `\label{p:ws-p-compact-q-limited}`: `isRelWeaklySeqPCompact_range_of_isWeaklyPSummable`,
  `forall_isRelWeaklySeqPCompact_isPQLimited_iff`,
  `forall_isRelWeaklySeqPCompact_isPQELimited_iff`
- `\label{t:weakly-mu-p-limited}`: `isPBarrelled_mackeySpace_topDualPairing`,
  `totallyBounded_mackeySpace_dual_iff_isPQLimited`,
  `totallyBounded_mackeySpace_dual_iff_isPQLimited_of_one_le`
- `\label{c:weakly-mu-p-limited-dual}`: `isPBarrelled_of_mackey_of_isLocallyComplete_weakDual`,
  `totallyBounded_iff_isPQLimited_of_mackey_isLocallyComplete_weakDual`,
  `totallyBounded_iff_isPQLimited_of_quasibarrelled_isLocallyComplete_weakDual`
- `\label{c:weakly-mu-p-ld}`: `totallyBounded_iff_isPQLimited_of_mackey_isPBarrelled`,
  `totallyBounded_iff_isPQLimited_of_barrelledSpace`
- `\label{c:weakly-mu-inf-limited}`: `weakDualEquivWeakSpace`, `weakDualEquivWeakSpaceStrongDual`,
  `totallyBounded_iff_isLimited_of_mackey_isC0Barrelled`,
  `totallyBounded_iff_isLimited_of_isReflexiveLCS`,
  `totallyBounded_iff_isLimited_of_separable_mackey_isC0Barrelled`,
  `totallyBounded_iff_isLimited_of_mackey_or_reflexive_or_separable`,
  `isCompact_closure_iff_isLimited_of_mackey_or_reflexive_or_separable`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2403_02016

open Bornology Filter Function LocallyConvex Metric Set TopologicalSpace Topology
open scoped BigOperators ComplexOrder ENNReal NNReal Pointwise UniformConvergenceCLM ZeroAtInfty

/-! ### 1. `(1, ∞)`-Limited Sets, `ℓ_1`-Operators, and Schur Precompactness -/

section OneTopLimited

private lemma bddAbove_lp_one_tail {𝕜 : Type*} [RCLike 𝕜]
    {S : Set (lp (fun _ : ℕ ↦ 𝕜) 1)} (hS : IsBounded S) (m : ℕ) :
    BddAbove ((fun y : lp (fun _ : ℕ ↦ 𝕜) 1 ↦ ∑' n : ℕ, ‖y (n + m)‖) '' S) := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 hS
  refine ⟨max C 0, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  have hsum : Summable fun n : ℕ ↦ ‖y (n + m)‖ :=
    (lp.hasSum_norm_one y).summable.comp_injective (add_left_injective m)
  calc ∑' n : ℕ, ‖y (n + m)‖ ≤ ∑' n : ℕ, ‖y n‖ :=
        hsum.tsum_le_tsum_of_inj (fun n ↦ n + m) (add_left_injective m)
          (fun _ _ ↦ norm_nonneg _) (fun _ ↦ le_rfl) (lp.hasSum_norm_one y).summable
    _ = ‖y‖ := (lp.hasSum_norm_one y).tsum_eq
    _ ≤ max C 0 := (hC y hy).trans (le_max_left C 0)

section Lemma312
variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
  [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E] [LocallyConvexSpace ℝ E]

/-- Every `(1, ∞)`-limited subset `A` of a locally convex space `E` has relatively compact image
`T '' A` under every continuous linear operator `T : E →L[𝕜] ℓ_1(ℕ, 𝕜)`. -/
theorem IsPQLimited.isCompact_closure_image_lp_one {A : Set E} (hA : IsPQLimited 𝕜 1 ∞ A)
    (T : E →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) 1) : IsCompact (closure (T '' A)) := by
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · simp
  have hAbdd : IsVonNBounded 𝕜 A := hA.isVonNBounded le_rfl
  have hTbdd : IsBounded (T '' A) := (NormedSpace.isVonNBounded_iff 𝕜).1 (hAbdd.image T)
  rw [isRelCompact_lp_iff ENNReal.one_ne_top hTbdd]
  simp_rw [ENNReal.toReal_one, Real.rpow_one]
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot; push Not at hnot
  obtain ⟨ε₀, hε₀_pos, hfreq⟩ := hnot
  set ε : ℝ := ε₀ / 2 with hε_def
  have hε_pos : 0 < ε := half_pos hε₀_pos
  have hex_block (R : ℕ) : ∃ rs : ℕ × ℕ, R ≤ rs.1 ∧ rs.1 ≤ rs.2 ∧
      ∃ a ∈ A, ε < ∑ k ∈ Finset.Icc rs.1 rs.2, ‖seqAdjointLp T k a‖ := by
    obtain ⟨m, hmR, hdist⟩ := hfreq R
    have hnn : 0 ≤ sSup ((fun y : lp (fun _ : ℕ ↦ 𝕜) 1 ↦ ∑' n : ℕ, ‖y (n + m)‖) '' (T '' A)) :=
      Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact tsum_nonneg fun _ ↦ norm_nonneg _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hdist
    have hlt : ε < sSup ((fun y : lp (fun _ : ℕ ↦ 𝕜) 1 ↦ ∑' n : ℕ, ‖y (n + m)‖) '' (T '' A)) := by
      linarith [hε_def]
    obtain ⟨_, ⟨_, ⟨a, ha, rfl⟩, rfl⟩, ha_gt⟩ :=
      (lt_csSup_iff (bddAbove_lp_one_tail hTbdd m) ((hAne.image T).image _)).1 hlt
    have hhas : HasSum (fun n : ℕ ↦ ‖T a (n + m)‖) (∑' n : ℕ, ‖T a (n + m)‖) :=
      ((lp.hasSum_norm_one (T a)).summable.comp_injective (add_left_injective m)).hasSum
    obtain ⟨K, hK⟩ := (hhas.tendsto_sum_nat.eventually (Ioi_mem_nhds ha_gt)).exists
    refine ⟨(m, m + K), hmR, Nat.le_add_right m K, a, ha, ?_⟩
    have hsum_eq : ∑ n ∈ Finset.range (K + 1), ‖T a (n + m)‖ =
        ∑ k ∈ Finset.Icc m (m + K), ‖seqAdjointLp T k a‖ :=
      Finset.sum_bij (fun n _ ↦ n + m)
        (fun n hn ↦ Finset.mem_Icc.2 ⟨by omega, by have := Finset.mem_range.1 hn; omega⟩)
        (fun _ _ _ _ h ↦ by omega)
        (fun k hk ↦ ⟨k - m, Finset.mem_range.2 (by have := Finset.mem_Icc.1 hk; omega),
          by have := Finset.mem_Icc.1 hk; omega⟩)
        (fun n _ ↦ by rw [seqAdjointLp_apply])
    have hle : ∑ n ∈ Finset.range K, ‖T a (n + m)‖ ≤
        ∑ n ∈ Finset.range (K + 1), ‖T a (n + m)‖ :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ K))
        fun _ _ _ ↦ norm_nonneg _
    exact hsum_eq ▸ lt_of_lt_of_le hK hle
  let step : ℕ → ℕ × ℕ := fun j ↦ Nat.rec (Classical.choose (hex_block 0))
    (fun _ prev ↦ Classical.choose (hex_block (prev.2 + 1))) j
  have hstep_le (j : ℕ) : (step j).1 ≤ (step j).2 := by
    cases j with
    | zero => exact (Classical.choose_spec (hex_block 0)).2.1
    | succ i => exact (Classical.choose_spec (hex_block ((step i).2 + 1))).2.1
  have hstep_lt (j : ℕ) : (step j).2 < (step (j + 1)).1 :=
    (Classical.choose_spec (hex_block ((step j).2 + 1))).1
  have hstep_ex (j : ℕ) : ∃ a ∈ A,
      ε < ∑ k ∈ Finset.Icc (step j).1 (step j).2, ‖seqAdjointLp T k a‖ := by
    cases j with
    | zero => exact (Classical.choose_spec (hex_block 0)).2.2
    | succ i => exact (Classical.choose_spec (hex_block ((step i).2 + 1))).2.2
  choose a ha_mem ha_sum using hstep_ex
  have hF_ex (j : ℕ) : ∃ F ⊆ Finset.Icc (step j).1 (step j).2,
      ε / 4 < ‖∑ k ∈ F, seqAdjointLp T k (a j)‖ := by
    obtain ⟨F, hF_sub, hF_ge⟩ := Finset.exists_sum_norm_ge
      (Finset.Icc (step j).1 (step j).2) (fun k ↦ seqAdjointLp T k (a j))
    exact ⟨F, hF_sub, by linarith [ha_sum j]⟩
  choose F hF_sub hF_gt using hF_ex
  have hstep_mono : ∀ ⦃i j : ℕ⦄, i < j → (step i).2 < (step j).1 := by
    intro i j hij
    induction hij with
    | refl => exact hstep_lt i
    | step _ ih => exact ih.trans (lt_of_le_of_lt (hstep_le _) (hstep_lt _))
  have hF_disj : Pairwise (Disjoint on F) := fun i j hij ↦ by
    rw [Function.onFun, Finset.disjoint_left]
    intro k hki hkj
    have hi := Finset.mem_Icc.1 (hF_sub i hki)
    have hj := Finset.mem_Icc.1 (hF_sub j hkj)
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact absurd (hstep_mono hlt) (by omega)
    · exact absurd (hstep_mono hgt) (by omega)
  let η : ℕ → StrongDual 𝕜 E := fun j ↦ ∑ k ∈ F j, seqAdjointLp T k
  have hη : WeakDual.IsWeakStarPSummable 𝕜 1 η := fun x ↦ by
    refine lp.IsSeqInLpOrC0.of_ne_top ENNReal.one_ne_top (memℓp_gen ?_)
    simp_rw [ENNReal.toReal_one, Real.rpow_one]
    refine summable_of_sum_le (fun _ ↦ norm_nonneg _) (c := ‖T x‖) fun S ↦ ?_
    calc ∑ j ∈ S, ‖η j x‖ = ∑ j ∈ S, ‖∑ k ∈ F j, T x k‖ :=
          Finset.sum_congr rfl fun j _ ↦ by simp [η]
      _ ≤ ∑ j ∈ S, ∑ k ∈ F j, ‖T x k‖ := Finset.sum_le_sum fun j _ ↦ norm_sum_le _ _
      _ = ∑ k ∈ S.biUnion F, ‖T x k‖ :=
          (Finset.sum_biUnion fun i _ j _ hij ↦ hF_disj hij).symm
      _ ≤ ‖T x‖ := by
          rw [← (lp.hasSum_norm_one (T x)).tsum_eq]
          exact (lp.hasSum_norm_one (T x)).summable.sum_le_tsum _ fun _ _ ↦ norm_nonneg _
  have hlim : Tendsto (fun j ↦ dualSupNorm A (η j)) atTop (𝓝 0) :=
    lp.isSeqInLpOrC0_top_iff.1 (isPQLimited_iff.1 hA η hη).2
  obtain ⟨N, hN⟩ :=
    (hlim.eventually (Iio_mem_nhds (by positivity : 0 < ε / 4))).exists_forall_of_atTop
  have hge : ε / 4 < dualSupNorm A (η N) :=
    lt_of_lt_of_le (by simpa [η] using hF_gt N)
      (norm_apply_le_dualSupNorm ((isPQLimited_iff.1 hA η hη).1 N) (ha_mem N))
  linarith [hN N le_rfl]

/-- Every `(1, ∞)`-limited subset `A` of a locally convex space `E` is coarse `1`-limited. -/
theorem IsPQLimited.isCoarsePLimited_one {A : Set E} (hA : IsPQLimited 𝕜 1 ∞ A) :
    IsCoarsePLimited 𝕜 1 A :=
  (isCoarsePLimited_of_ne_top ENNReal.one_ne_top).2 hA.isCompact_closure_image_lp_one

end Lemma312

section Prop313AndCor314
variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
  [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E] [LocallyConvexSpace ℝ E]

private noncomputable def lpSingleOneCLM (n : ℕ) :
    𝕜 →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) 1 :=
  LinearMap.mkContinuous
    { toFun := fun c ↦ lp.single 1 n c
      map_add' := fun a b ↦ by ext k; simp [lp.single_apply]
      map_smul' := fun r a ↦ by ext k; by_cases h : k = n <;> simp [lp.single_apply, h] }
    1 fun c ↦ by simp [lp.norm_single zero_lt_one]

/-- On a barrelled locally convex space `E`, every weak-`*` `1`-summable sequence
`χ : ℕ → StrongDual 𝕜 E` induces a continuous linear operator `E →L[𝕜] ℓ_1(ℕ, 𝕜)` sending `x` to
`(χ n x)_{n ∈ ℕ}`. -/
noncomputable def weakStarOneSummableCLM [BarrelledSpace 𝕜 E] (χ : ℕ → StrongDual 𝕜 E)
    (hχ : WeakDual.IsWeakStarPSummable 𝕜 1 χ) : E →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) 1 where
  toFun x := ⟨fun n ↦ χ n x, (lp.isSeqInLpOrC0_of_ne_top ENNReal.one_ne_top).1 (hχ x)⟩
  map_add' x y := by ext n; exact map_add (χ n) x y
  map_smul' c x := by ext n; exact map_smul (χ n) c x
  cont := by
    let _ : UniformSpace E := IsTopologicalAddGroup.rightUniformSpace E
    have _ : IsUniformAddGroup E := isUniformAddGroup_of_addCommGroup
    let Tlin : E →ₗ[𝕜] lp (fun _ : ℕ ↦ 𝕜) 1 :=
      { toFun := fun x ↦ ⟨fun n ↦ χ n x, (lp.isSeqInLpOrC0_of_ne_top ENNReal.one_ne_top).1 (hχ x)⟩
        map_add' := fun x y ↦ by ext n; exact map_add (χ n) x y
        map_smul' := fun c x ↦ by ext n; exact map_smul (χ n) c x }
    let TN : ℕ → E →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) 1 :=
      fun N ↦ ∑ n ∈ Finset.range N, (lpSingleOneCLM n).comp (χ n)
    have hTN_coord (N : ℕ) (x : E) (k : ℕ) : TN N x k = if k < N then χ k x else 0 := by
      simp only [TN, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.comp_apply,
        lpSingleOneCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
      rw [lp.coeFn_sum, Finset.sum_apply]
      by_cases hk : k < N
      · rw [Finset.sum_eq_single k
          (fun n _ hne ↦ by simp [lp.single_apply, Pi.single_eq_of_ne (Ne.symm hne)])
          (fun hnot ↦ False.elim (hnot (Finset.mem_range.2 hk)))]
        simp [lp.single_apply, hk]
      · simp only [hk, ↓reduceIte]
        exact Finset.sum_eq_zero fun n hn ↦ by
          have hne : k ≠ n := by have := Finset.mem_range.1 hn; omega
          simp [lp.single_apply, Pi.single_eq_of_ne hne]
    have hTN_norm (N : ℕ) (x : E) : ‖TN N x‖ ≤ ‖Tlin x‖ := by
      rw [← (lp.hasSum_norm_one (TN N x)).tsum_eq, ← (lp.hasSum_norm_one (Tlin x)).tsum_eq]
      refine (lp.hasSum_norm_one (TN N x)).summable.tsum_le_tsum (fun k ↦ ?_)
        (lp.hasSum_norm_one (Tlin x)).summable
      rw [hTN_coord]
      split_ifs <;> simp [Tlin]
    have hbdd : ∀ x : E, IsVonNBounded 𝕜 (Set.range fun N ↦ TN N x) := fun x ↦
      (NormedSpace.isVonNBounded_iff 𝕜).2
        (isBounded_iff_forall_norm_le.2 ⟨‖Tlin x‖, by rintro _ ⟨N, rfl⟩; exact hTN_norm N x⟩)
    have heq :=
      (PolynormableSpace.banach_steinhaus (σ₁₂ := RingHom.id 𝕜) hbdd).equicontinuous 0
    have htend (x : E) : Tendsto (fun N ↦ TN N x) atTop (𝓝 (Tlin x)) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      have hhas := lp.hasSum_norm_one (Tlin x)
      obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.1 hhas.tendsto_sum_nat ε hε)
      refine ⟨N₀, fun N hN ↦ ?_⟩
      rw [dist_eq_norm, ← (lp.hasSum_norm_one (TN N x - Tlin x)).tsum_eq]
      have hsplit := ((lp.hasSum_norm_one (Tlin x)).summable.sum_add_tsum_nat_add N)
      rw [hhas.tsum_eq] at hsplit
      have htail : (∑' k : ℕ, ‖(TN N x - Tlin x) k‖) = ∑' j : ℕ, ‖(Tlin x) (j + N)‖ := by
        have hzero : ∀ k < N, ‖(TN N x - Tlin x) k‖ = 0 := fun k hk ↦ by
          rw [lp.coeFn_sub, Pi.sub_apply, hTN_coord]; simp [hk, Tlin]
        rw [← (lp.hasSum_norm_one (TN N x - Tlin x)).summable.sum_add_tsum_nat_add N,
          Finset.sum_eq_zero fun k hk ↦ hzero k (Finset.mem_range.1 hk), zero_add]
        refine tsum_congr fun j ↦ ?_
        have hge : ¬ (j + N < N) := by omega
        rw [lp.coeFn_sub, Pi.sub_apply, hTN_coord]; simp [hge, Tlin]
      have hlt := hN₀ N hN
      rw [Real.dist_eq] at hlt
      linarith [hsplit, htail, (abs_lt.1 hlt).1]
    refine continuous_of_continuousAt_zero Tlin ?_
    rw [ContinuousAt, map_zero, Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [Metric.equicontinuousAt_iff_right.1 heq (ε / 2) (half_pos hε)] with x hx
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (htend x) (ε / 2) (half_pos hε)
    have h1 : dist (TN N x) 0 < ε / 2 := by simpa [map_zero, dist_comm] using hx N
    have h2 : dist (TN N x) (Tlin x) < ε / 2 := hN N le_rfl
    calc dist (Tlin x) 0 ≤ dist (Tlin x) (TN N x) + dist (TN N x) 0 := dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add (by rwa [dist_comm]) h1
      _ = ε := add_halves ε

omit [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [LocallyConvexSpace ℝ E] in
theorem weakStarOneSummableCLM_def [BarrelledSpace 𝕜 E] (χ : ℕ → StrongDual 𝕜 E)
    (hχ : WeakDual.IsWeakStarPSummable 𝕜 1 χ) (x : E) :
    (weakStarOneSummableCLM χ hχ x : ℕ → 𝕜) = fun n ↦ χ n x := by rfl

omit [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [LocallyConvexSpace ℝ E] in
@[simp] theorem weakStarOneSummableCLM_apply [BarrelledSpace 𝕜 E] (χ : ℕ → StrongDual 𝕜 E)
    (hχ : WeakDual.IsWeakStarPSummable 𝕜 1 χ) (x : E) (n : ℕ) :
    weakStarOneSummableCLM χ hχ x n = χ n x := by rfl

omit [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [LocallyConvexSpace ℝ E] in
/-- Totalization guard for Proposition 3.13(iii): on a barrelled locally convex space, every
weak-`*` `1`-summable sequence `χ` has summable norm tails at each `x : E` and bounded tail sums
across `insert 0 A` for every von Neumann bounded set `A`. -/
theorem summable_and_bddAbove_tail_of_isWeakStarPSummable_one [BarrelledSpace 𝕜 E] {A : Set E}
    (hA : IsVonNBounded 𝕜 A) {χ : ℕ → StrongDual 𝕜 E}
    (hχ : WeakDual.IsWeakStarPSummable 𝕜 1 χ) (m : ℕ) :
    (∀ x : E, Summable fun n : ℕ ↦ ‖χ (n + m) x‖) ∧
      BddAbove ((fun x : E ↦ ∑' n : ℕ, ‖χ (n + m) x‖) '' insert (0 : E) A) := by
  let T := weakStarOneSummableCLM χ hχ
  refine ⟨fun x ↦ (lp.hasSum_norm_one (T x)).summable.comp_injective (add_left_injective m), ?_⟩
  have hTbdd : IsBounded (T '' insert (0 : E) A) :=
    (NormedSpace.isVonNBounded_iff 𝕜).1 ((hA.insert 0).image T)
  obtain ⟨C, hC⟩ := bddAbove_lp_one_tail hTbdd m
  exact ⟨C, by rintro _ ⟨x, hx, rfl⟩; exact hC ⟨T x, mem_image_of_mem T hx, rfl⟩⟩

omit [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [LocallyConvexSpace ℝ E] in
private lemma sSup_tail_insert_zero_eq [BarrelledSpace 𝕜 E] {A : Set E} (hA : IsVonNBounded 𝕜 A)
    {χ : ℕ → StrongDual 𝕜 E} (hχ : WeakDual.IsWeakStarPSummable 𝕜 1 χ) (m : ℕ) :
    sSup ((fun x : E ↦ ∑' n : ℕ, ‖χ (n + m) x‖) '' insert (0 : E) A) =
      sSup ((fun x : E ↦ ∑' n : ℕ, ‖χ (n + m) x‖) '' A) := by
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · simp [Real.sSup_empty]
  · obtain ⟨_, hbdd⟩ := summable_and_bddAbove_tail_of_isWeakStarPSummable_one hA hχ m
    have hbddA : BddAbove ((fun x : E ↦ ∑' n : ℕ, ‖χ (n + m) x‖) '' A) :=
      hbdd.mono (image_mono (subset_insert 0 A))
    rw [image_insert_eq]
    have h0 : ∑' n : ℕ, ‖χ (n + m) (0 : E)‖ = 0 := by simp
    rw [h0, csSup_insert hbddA (hAne.image _), max_eq_right]
    exact Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact tsum_nonneg fun _ ↦ norm_nonneg _)

/-- **Proposition 3.13**: for a von Neumann bounded subset `A` of a barrelled locally convex space
`E`, `(1, ∞)`-limitedness, relative compactness of all `ℓ_1`-operator images, coarse
`1`-limitedness, and uniform `ℓ_1`-tail decay along weak-`*` `1`-summable dual sequences are
equivalent. -/
theorem char_one_top_limited_tfae [BarrelledSpace 𝕜 E] {A : Set E} (hA : IsVonNBounded 𝕜 A) :
    List.TFAE [
      IsPQLimited 𝕜 1 ∞ A,
      ∀ T : E →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) 1, IsCompact (closure (T '' A)),
      IsCoarsePLimited 𝕜 1 A,
      ∀ χ : ℕ → StrongDual 𝕜 E, WeakDual.IsWeakStarPSummable 𝕜 1 χ →
        Tendsto (fun m : ℕ ↦
          sSup ((fun x : E ↦ ∑' n : ℕ, ‖χ (n + m) x‖) '' insert (0 : E) A)) atTop (𝓝 0)] := by
  tfae_have 1 → 2 := fun h ↦ h.isCompact_closure_image_lp_one
  tfae_have 2 ↔ 3 := (isCoarsePLimited_of_ne_top ENNReal.one_ne_top).symm
  tfae_have 2 → 4 := by
    intro h χ hχ
    let T := weakStarOneSummableCLM χ hχ
    have hTbdd : IsBounded (T '' A) := (NormedSpace.isVonNBounded_iff 𝕜).1 (hA.image T)
    have htend := (isRelCompact_lp_iff ENNReal.one_ne_top hTbdd).1 (h T)
    simp_rw [ENNReal.toReal_one, Real.rpow_one] at htend
    refine htend.congr fun m ↦ ?_
    rw [sSup_tail_insert_zero_eq hA hχ m, ← image_comp]
    rfl
  tfae_have 4 → 1 := by
    intro h
    rw [isPQLimited_iff]; intro χ hχ
    refine ⟨fun m ↦ dualSupENorm_ne_top_of_isVonNBounded hA (χ m), lp.isSeqInLpOrC0_top_iff.2 ?_⟩
    refine squeeze_zero (fun m ↦ dualSupNorm_nonneg A (χ m)) (fun m ↦ ?_) (h χ hχ)
    obtain ⟨hsum, hbdd⟩ := summable_and_bddAbove_tail_of_isWeakStarPSummable_one hA hχ m
    have hnn : 0 ≤ sSup ((fun x : E ↦ ∑' n : ℕ, ‖χ (n + m) x‖) '' insert (0 : E) A) :=
      Real.sSup_nonneg fun _ ⟨_, _, heq⟩ ↦ heq ▸ tsum_nonneg fun _ ↦ norm_nonneg _
    refine (dualSupNorm_le_iff (dualSupENorm_ne_top_of_isVonNBounded hA (χ m)) hnn).2 fun x hx ↦ ?_
    calc ‖χ m x‖ = ∑ n ∈ ({0} : Finset ℕ), ‖χ (n + m) x‖ := by simp
      _ ≤ ∑' n : ℕ, ‖χ (n + m) x‖ := (hsum x).sum_le_tsum _ fun _ _ ↦ norm_nonneg _
      _ ≤ sSup ((fun y : E ↦ ∑' n : ℕ, ‖χ (n + m) y‖) '' insert (0 : E) A) :=
          le_csSup hbdd (mem_image_of_mem _ (mem_insert_of_mem 0 hx))
  tfae_finish

/-- On a barrelled locally convex space, a bounded set `A` is `(1, ∞)`-limited iff `T '' A` is
relatively compact for every `T : E →L[𝕜] ℓ_1(ℕ, 𝕜)`. -/
theorem isPQLimited_one_top_iff_forall_lp_one [BarrelledSpace 𝕜 E] {A : Set E}
    (hA : IsVonNBounded 𝕜 A) : IsPQLimited 𝕜 1 ∞ A ↔
      ∀ T : E →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) 1, IsCompact (closure (T '' A)) :=
  (char_one_top_limited_tfae hA).out 1 2

/-- On a barrelled locally convex space, a bounded set `A` is `(1, ∞)`-limited iff `A` is coarse
`1`-limited. -/
theorem isPQLimited_one_top_iff_isCoarsePLimited_one [BarrelledSpace 𝕜 E] {A : Set E}
    (hA : IsVonNBounded 𝕜 A) : IsPQLimited 𝕜 1 ∞ A ↔ IsCoarsePLimited 𝕜 1 A :=
  (char_one_top_limited_tfae hA).out 1 3

/-- On a barrelled locally convex space, a bounded set `A` is `(1, ∞)`-limited iff weak-`*`
`1`-summable dual sequences have uniform tail decay on `insert 0 A`. -/
theorem isPQLimited_one_top_iff_tendsto_tail_insert_zero [BarrelledSpace 𝕜 E] {A : Set E}
    (hA : IsVonNBounded 𝕜 A) : IsPQLimited 𝕜 1 ∞ A ↔
      ∀ χ : ℕ → StrongDual 𝕜 E, WeakDual.IsWeakStarPSummable 𝕜 1 χ →
        Tendsto (fun m : ℕ ↦
          sSup ((fun x : E ↦ ∑' n : ℕ, ‖χ (n + m) x‖) '' insert (0 : E) A)) atTop (𝓝 0) :=
  (char_one_top_limited_tfae hA).out 1 4

/-- On a barrelled locally convex space, a nonempty bounded set `A` is `(1, ∞)`-limited iff
`lim_{m → ∞} sup_{x ∈ A} ∑_{n ≥ 0} ‖χ (n + m) x‖ = 0` for every weak-`*` `1`-summable `χ`. -/
theorem isPQLimited_one_top_iff_tendsto_tail_of_nonempty [BarrelledSpace 𝕜 E] {A : Set E}
    (hAne : A.Nonempty) (hA : IsVonNBounded 𝕜 A) : IsPQLimited 𝕜 1 ∞ A ↔
      ∀ χ : ℕ → StrongDual 𝕜 E, WeakDual.IsWeakStarPSummable 𝕜 1 χ →
        Tendsto (fun m : ℕ ↦ sSup ((fun x : E ↦ ∑' n : ℕ, ‖χ (n + m) x‖) '' A)) atTop (𝓝 0) := by
  have _ := hAne
  rw [isPQLimited_one_top_iff_tendsto_tail_insert_zero hA]
  refine forall₂_congr fun χ hχ ↦ tendsto_congr fun m ↦ sSup_tail_insert_zero_eq hA hχ m

private lemma hasSchurProperty_lp_one :
    HasSchurProperty 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1) where
  tendsto_zero_of_tendsto_toWeakSpace _ hx :=
    lp.tendsto_of_tendsto_toWeakSpace_one (by simpa only [map_zero] using hx)

private lemma totallyBounded_of_isSeqPrecompact_metric {M : Type*} [PseudoMetricSpace M]
    {S : Set M} (hS : IsSeqPrecompact S) : TotallyBounded S := by
  classical
  rw [Metric.totallyBounded_iff]
  intro ε hε
  by_contra hnot
  push Not at hnot
  have hex (F : Finset M) : ∃ y ∈ S, ∀ z ∈ F, ε ≤ dist y z := by
    obtain ⟨y, hyS, hy_not⟩ := Set.not_subset.1 (hnot (F : Set M) F.finite_toSet)
    exact ⟨y, hyS, fun z hz ↦ le_of_not_gt fun hlt ↦
      hy_not (mem_iUnion₂.2 ⟨z, Finset.mem_coe.2 hz, by rwa [Metric.mem_ball]⟩)⟩
  let acc : ℕ → Finset M := Nat.rec ∅ fun _ F ↦ insert (Classical.choose (hex F)) F
  let seq : ℕ → M := fun n ↦ Classical.choose (hex (acc n))
  have hmem : ∀ n, seq n ∈ S := fun n ↦ (Classical.choose_spec (hex (acc n))).1
  have hsub_acc : ∀ ⦃i k : ℕ⦄, i < k → seq i ∈ acc k := by
    intro i k hik
    induction hik with
    | refl => exact Finset.mem_insert_self _ _
    | step _ ih => exact Finset.mem_insert_of_mem ih
  have hsep : ∀ ⦃i k : ℕ⦄, i < k → ε ≤ dist (seq k) (seq i) := fun _ _ hik ↦
    (Classical.choose_spec (hex (acc _))).2 _ (hsub_acc hik)
  obtain ⟨φ, hφ, hcauchy⟩ := hS seq hmem
  obtain ⟨N, hN⟩ := (Metric.cauchySeq_iff.1 hcauchy) ε hε
  have hlt : dist (seq (φ (N + 1))) (seq (φ N)) < ε := hN (N + 1) (Nat.le_succ N) N le_rfl
  linarith [hsep (hφ (Nat.lt_succ_self N))]

private lemma isVonNBounded_of_isWeaklySeqPPrecompact {p : ℝ≥0∞} {A : Set E}
    (hA : WeakSpace.IsWeaklySeqPPrecompact 𝕜 p A) : IsVonNBounded 𝕜 A := by
  rw [Bornology.isVonNBounded_iff_forall_strongDual_isBounded]
  intro ψ
  by_contra hunb
  have hex (n : ℕ) : ∃ x ∈ A, (n : ℝ) < ‖ψ x‖ := by
    by_contra! hle
    exact hunb (isBounded_iff_forall_norm_le.2 ⟨n, by rintro _ ⟨x, hx, rfl⟩; exact hle x hx⟩)
  choose x hx_mem hx_gt using hex
  obtain ⟨φ, hφ, hc⟩ := hA x hx_mem
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.1
    ((NormedSpace.isVonNBounded_iff 𝕜).1 (hc.isVonNBounded.image (ψ : E →L[𝕜] 𝕜)))
  obtain ⟨k, hk⟩ := exists_nat_gt (max M 0)
  have hle : ‖ψ (x (φ k))‖ ≤ max M 0 :=
    (hM _ (mem_image_of_mem ψ (mem_range_self k))).trans (le_max_left M 0)
  have hge : (k : ℝ) ≤ (φ k : ℝ) := by exact_mod_cast hφ.id_le k
  linarith [hx_gt (φ k)]

/-- **Corollary 3.14 (weakly sequentially precompact case)**: every weakly sequentially precompact
subset `A` of a barrelled locally convex space `E` is `(1, ∞)`-limited. -/
theorem isPQLimited_one_top_of_isWeaklySeqPPrecompact [BarrelledSpace 𝕜 E] {A : Set E}
    (hA : WeakSpace.IsWeaklySeqPPrecompact 𝕜 ∞ A) : IsPQLimited 𝕜 1 ∞ A := by
  rw [isPQLimited_one_top_iff_forall_lp_one (isVonNBounded_of_isWeaklySeqPPrecompact hA)]
  intro T
  have _ : HasSchurProperty 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1) := hasSchurProperty_lp_one
  have hTA_wsp : WeakSpace.IsWeaklySeqPPrecompact 𝕜 ∞ (T '' A) := by
    intro y hy
    choose x hxA hTx using hy
    obtain ⟨φ, hφ, hxc⟩ := hA x hxA
    exact ⟨φ, hφ, (funext fun k ↦ hTx (φ k) : (T ∘ x ∘ φ) = y ∘ φ) ▸ hxc.comp_clm T⟩
  have hTA_sp : IsSeqPrecompact (T '' A) := hTA_wsp.isSeqPrecompact_of_hasSchurProperty
  exact ((totallyBounded_of_isSeqPrecompact_metric hTA_sp).closure).isCompact_of_isComplete
    isClosed_closure.isComplete

/-- **Corollary 3.14 (precompact case)**: every precompact subset `A` of a barrelled locally convex
space `E` is `(1, ∞)`-limited. -/
theorem isPQLimited_one_top_of_totallyBounded [BarrelledSpace 𝕜 E] {A : Set E}
    (hA : @TotallyBounded E (IsTopologicalAddGroup.rightUniformSpace E) A) :
    IsPQLimited 𝕜 1 ∞ A := by
  let _ : UniformSpace E := IsTopologicalAddGroup.rightUniformSpace E
  have _ : IsUniformAddGroup E := isUniformAddGroup_of_addCommGroup
  have hAtb : TotallyBounded A := hA
  rw [isPQLimited_one_top_iff_forall_lp_one (hAtb.isVonNBounded 𝕜)]
  intro T
  exact ((hAtb.image T.uniformContinuous).closure).isCompact_of_isComplete
    isClosed_closure.isComplete

end Prop313AndCor314
end OneTopLimited

/-! ### 2. Relatively Weakly Sequentially `p`-Compact Sets and `(q, ∞)`-Limitedness -/

section WeakSeqPCompactLimited
variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  {p q : ℝ≥0∞}

/-- Every weakly `p`-summable sequence `x : ℕ → E` has relatively weakly sequentially `p`-compact
range `Set.range x`. -/
theorem isRelWeaklySeqPCompact_range_of_isWeaklyPSummable {x : ℕ → E}
    (hx : WeakSpace.IsWeaklyPSummable 𝕜 p x) :
    WeakSpace.IsRelWeaklySeqPCompact 𝕜 p (Set.range x) := by
  rw [WeakSpace.isRelWeaklySeqPCompact_iff]
  intro y hy
  choose idx hidx using hy
  by_cases hfib : ∃ n₀ : ℕ, {k : ℕ | idx k = n₀}.Infinite
  · obtain ⟨n₀, hinf⟩ := hfib
    have _ : Infinite {k : ℕ | idx k = n₀} := hinf.to_subtype
    let e := Nat.Subtype.orderIsoOfNat {k : ℕ | idx k = n₀}
    refine ⟨x n₀, fun r ↦ (e r).1, fun _ _ hlt ↦ e.strictMono hlt, ?_⟩
    rw [WeakSpace.isWeaklyPConvergent_iff]
    have hzero : (fun r ↦ (y ∘ fun s ↦ (e s).1) r - x n₀) = fun _ ↦ 0 := funext fun r ↦ by
      dsimp only [Function.comp_apply]
      rw [← hidx (e r).1, (e r).2, sub_self]
    exact hzero ▸ WeakSpace.isWeaklyPSummable_zero 𝕜 p
  · push Not at hfib
    have hfin_le (M : ℕ) : {k : ℕ | idx k ≤ M}.Finite := by
      have heq : {k : ℕ | idx k ≤ M} = ⋃ m ∈ Finset.range (M + 1), {k : ℕ | idx k = m} := by
        ext k; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range, exists_prop]
        exact ⟨fun h ↦ ⟨idx k, Nat.lt_succ_of_le h, rfl⟩,
          fun ⟨_, hm, hk⟩ ↦ hk ▸ Nat.le_of_lt_succ hm⟩
      rw [heq]
      exact Set.Finite.biUnion (Finset.finite_toSet _) fun m _ ↦ hfib m
    have hex (K M : ℕ) : ∃ k : ℕ, K < k ∧ M < idx k := by
      obtain ⟨B, hB⟩ := (hfin_le M).bddAbove
      refine ⟨max K B + 1, by omega, ?_⟩
      by_contra! hle
      exact absurd (hB hle) (by omega)
    let σ : ℕ → ℕ := fun r ↦ Nat.rec 0 (fun _ prev ↦ Classical.choose (hex prev (idx prev))) r
    have hσ : StrictMono σ := strictMono_nat_of_lt_succ fun r ↦
      (Classical.choose_spec (hex (σ r) (idx (σ r)))).1
    have hidxσ : StrictMono (idx ∘ σ) := strictMono_nat_of_lt_succ fun r ↦
      (Classical.choose_spec (hex (σ r) (idx (σ r)))).2
    refine ⟨0, σ, hσ, ?_⟩
    rw [WeakSpace.isWeaklyPConvergent_iff]
    have heq : (fun r ↦ (y ∘ σ) r - 0) = x ∘ (idx ∘ σ) := funext fun r ↦ by
      simp [Function.comp_apply, hidx (σ r)]
    exact heq ▸ hx.comp_strictMono hidxσ

private lemma dualSupENorm_ne_top_of_isRelWeaklySeqPCompact {A : Set E}
    (hA : WeakSpace.IsRelWeaklySeqPCompact 𝕜 p A) (φ : StrongDual 𝕜 E) :
    dualSupENorm A φ ≠ ⊤ := by
  by_contra htop
  have hex (k : ℕ) : ∃ x ∈ A, (k : ℝ≥0∞) < (‖φ x‖₊ : ℝ≥0∞) := by
    by_contra! hle
    exact ENNReal.natCast_ne_top k (top_le_iff.1 (htop ▸ dualSupENorm_le_iff.2 hle))
  choose x hxA hx_gt using hex
  obtain ⟨a, σ, hσ, hconv⟩ := WeakSpace.isRelWeaklySeqPCompact_iff.1 hA x hxA
  obtain ⟨M, hM⟩ := ((WeakSpace.isWeaklyPConvergent_iff.1 hconv) φ).bddAbove
  obtain ⟨r, hr⟩ := exists_nat_gt (max M 0 + ‖φ a‖)
  have hle : ‖φ (x (σ r))‖ ≤ max M 0 + ‖φ a‖ := by
    calc ‖φ (x (σ r))‖ = ‖φ (x (σ r) - a) + φ a‖ := by rw [← map_add, sub_add_cancel]
      _ ≤ ‖φ (x (σ r) - a)‖ + ‖φ a‖ := norm_add_le _ _
      _ ≤ max M 0 + ‖φ a‖ := add_le_add ((hM ⟨r, rfl⟩).trans (le_max_left M 0)) le_rfl
  have hgt : (σ r : ℝ) < ‖φ (x (σ r))‖ := by
    have h := hx_gt (σ r)
    rwa [← ENNReal.coe_natCast, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe, coe_nnNorm] at h
  have hge : (r : ℝ) ≤ (σ r : ℝ) := by exact_mod_cast hσ.id_le r
  linarith

/-- **Proposition 3.15 (`(q, ∞)`-limited case)**: all relatively weakly sequentially `p`-compact
subsets of `E` are `(q, ∞)`-limited if and only if every weakly `p`-summable sequence in `E` has
`(q, ∞)`-limited range. -/
theorem forall_isRelWeaklySeqPCompact_isPQLimited_iff :
    (∀ A : Set E, WeakSpace.IsRelWeaklySeqPCompact 𝕜 p A → IsPQLimited 𝕜 q ∞ A) ↔
      (∀ x : ℕ → E, WeakSpace.IsWeaklyPSummable 𝕜 p x → IsPQLimited 𝕜 q ∞ (Set.range x)) := by
  refine ⟨fun h x hx ↦ h _ (isRelWeaklySeqPCompact_range_of_isWeaklyPSummable hx),
    fun h A hA ↦ isPQLimited_iff.2 fun χ hχ ↦ ?_⟩
  have hfin : ∀ n, dualSupENorm A (χ n) ≠ ⊤ :=
    fun n ↦ dualSupENorm_ne_top_of_isRelWeaklySeqPCompact hA (χ n)
  refine ⟨hfin, lp.isSeqInLpOrC0_top_iff.2 ?_⟩
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · simp
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot; push Not at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  have hsub : ∃ τ : ℕ → ℕ, StrictMono τ ∧ ∀ m, ε ≤ dualSupNorm A (χ (τ m)) := by
    have hex (N : ℕ) : ∃ n ≥ N, ε ≤ dualSupNorm A (χ n) := by
      obtain ⟨n, hn, hd⟩ := hfreq N
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (dualSupNorm_nonneg _ _)] at hd
      exact ⟨n, hn, hd⟩
    let τ : ℕ → ℕ := fun m ↦ Nat.rec (Classical.choose (hex 0))
      (fun _ prev ↦ Classical.choose (hex (prev + 1))) m
    refine ⟨τ, strictMono_nat_of_lt_succ fun m ↦ (Classical.choose_spec (hex (τ m + 1))).1,
      fun m ↦ ?_⟩
    cases m with
    | zero => exact (Classical.choose_spec (hex 0)).2
    | succ i => exact (Classical.choose_spec (hex (τ i + 1))).2
  obtain ⟨τ, hτ, hτ_ge⟩ := hsub
  have hb_ex (m : ℕ) : ∃ b ∈ A, ε / 2 < ‖χ (τ m) b‖ := by
    by_contra! hle
    have hsup_le := (dualSupNorm_le_iff (hfin (τ m)) (half_pos hε).le).2 hle
    linarith [hτ_ge m]
  choose b hb_mem hb_gt using hb_ex
  obtain ⟨a, σ, hσ, hconv⟩ := WeakSpace.isRelWeaklySeqPCompact_iff.1 hA b hb_mem
  let y : ℕ → E := fun k ↦ b (σ k) - a
  have hy : WeakSpace.IsWeaklyPSummable 𝕜 p y := WeakSpace.isWeaklyPConvergent_iff.1 hconv
  let ψ : ℕ → StrongDual 𝕜 E := fun k ↦ χ (τ (σ k))
  have hψ : WeakDual.IsWeakStarPSummable 𝕜 q ψ := hχ.comp_strictMono (hτ.comp hσ)
  obtain ⟨hfin_y, hlp_y⟩ := isPQLimited_iff.1 (h y hy) ψ hψ
  have htend_y : Tendsto (fun k ↦ dualSupNorm (Set.range y) (ψ k)) atTop (𝓝 0) :=
    lp.isSeqInLpOrC0_top_iff.1 hlp_y
  have htend_a : Tendsto (fun k ↦ ‖ψ k a‖) atTop (𝓝 0) := by
    simpa using (lp.isSeqInLpOrC0_top_iff.1 ((hψ a).mono le_top)).norm
  have htend_sum := (add_zero (0 : ℝ)) ▸ htend_y.add htend_a
  obtain ⟨k, hk⟩ := (htend_sum.eventually (Iio_mem_nhds (half_pos hε))).exists
  have hle_k : ‖ψ k (b (σ k))‖ ≤ dualSupNorm (Set.range y) (ψ k) + ‖ψ k a‖ := by
    calc ‖ψ k (b (σ k))‖ = ‖ψ k (y k) + ψ k a‖ := by simp [y]
      _ ≤ ‖ψ k (y k)‖ + ‖ψ k a‖ := norm_add_le _ _
      _ ≤ dualSupNorm (Set.range y) (ψ k) + ‖ψ k a‖ :=
          add_le_add (norm_apply_le_dualSupNorm (hfin_y k) (mem_range_self k)) le_rfl
  linarith [hb_gt (σ k)]

/-- **Proposition 3.15 (`(q, ∞)`-`ℰ`-limited case)**: all relatively weakly sequentially
`p`-compact subsets of `E` are `(q, ∞)`-`ℰ`-limited if and only if every weakly `p`-summable
sequence in `E` has `(q, ∞)`-`ℰ`-limited range. -/
theorem forall_isRelWeaklySeqPCompact_isPQELimited_iff :
    (∀ A : Set E, WeakSpace.IsRelWeaklySeqPCompact 𝕜 p A → IsPQELimited 𝕜 q ∞ A) ↔
      (∀ x : ℕ → E, WeakSpace.IsWeaklyPSummable 𝕜 p x → IsPQELimited 𝕜 q ∞ (Set.range x)) := by
  refine ⟨fun h x hx ↦ h _ (isRelWeaklySeqPCompact_range_of_isWeaklyPSummable hx),
    fun h A hA ↦ isPQELimited_iff.2 fun χ heq hχ ↦ ?_⟩
  have hfin : ∀ n, dualSupENorm A (χ n) ≠ ⊤ :=
    fun n ↦ dualSupENorm_ne_top_of_isRelWeaklySeqPCompact hA (χ n)
  refine ⟨hfin, lp.isSeqInLpOrC0_top_iff.2 ?_⟩
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · simp
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot; push Not at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  have hsub : ∃ τ : ℕ → ℕ, StrictMono τ ∧ ∀ m, ε ≤ dualSupNorm A (χ (τ m)) := by
    have hex (N : ℕ) : ∃ n ≥ N, ε ≤ dualSupNorm A (χ n) := by
      obtain ⟨n, hn, hd⟩ := hfreq N
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (dualSupNorm_nonneg _ _)] at hd
      exact ⟨n, hn, hd⟩
    let τ : ℕ → ℕ := fun m ↦ Nat.rec (Classical.choose (hex 0))
      (fun _ prev ↦ Classical.choose (hex (prev + 1))) m
    refine ⟨τ, strictMono_nat_of_lt_succ fun m ↦ (Classical.choose_spec (hex (τ m + 1))).1,
      fun m ↦ ?_⟩
    cases m with
    | zero => exact (Classical.choose_spec (hex 0)).2
    | succ i => exact (Classical.choose_spec (hex (τ i + 1))).2
  obtain ⟨τ, hτ, hτ_ge⟩ := hsub
  have hb_ex (m : ℕ) : ∃ b ∈ A, ε / 2 < ‖χ (τ m) b‖ := by
    by_contra! hle
    have hsup_le := (dualSupNorm_le_iff (hfin (τ m)) (half_pos hε).le).2 hle
    linarith [hτ_ge m]
  choose b hb_mem hb_gt using hb_ex
  obtain ⟨a, σ, hσ, hconv⟩ := WeakSpace.isRelWeaklySeqPCompact_iff.1 hA b hb_mem
  let y : ℕ → E := fun k ↦ b (σ k) - a
  have hy : WeakSpace.IsWeaklyPSummable 𝕜 p y := WeakSpace.isWeaklyPConvergent_iff.1 hconv
  let ψ : ℕ → StrongDual 𝕜 E := fun k ↦ χ (τ (σ k))
  have hψ_eq : Equicontinuous (fun (k : ℕ) (x : E) ↦ ψ k x) := heq.comp (τ ∘ σ)
  have hψ : WeakDual.IsWeakStarPSummable 𝕜 q ψ := hχ.comp_strictMono (hτ.comp hσ)
  obtain ⟨hfin_y, hlp_y⟩ := isPQELimited_iff.1 (h y hy) ψ hψ_eq hψ
  have htend_y : Tendsto (fun k ↦ dualSupNorm (Set.range y) (ψ k)) atTop (𝓝 0) :=
    lp.isSeqInLpOrC0_top_iff.1 hlp_y
  have htend_a : Tendsto (fun k ↦ ‖ψ k a‖) atTop (𝓝 0) := by
    simpa using (lp.isSeqInLpOrC0_top_iff.1 ((hψ a).mono le_top)).norm
  have htend_sum := (add_zero (0 : ℝ)) ▸ htend_y.add htend_a
  obtain ⟨k, hk⟩ := (htend_sum.eventually (Iio_mem_nhds (half_pos hε))).exists
  have hle_k : ‖ψ k (b (σ k))‖ ≤ dualSupNorm (Set.range y) (ψ k) + ‖ψ k a‖ := by
    calc ‖ψ k (b (σ k))‖ = ‖ψ k (y k) + ψ k a‖ := by simp [y]
      _ ≤ ‖ψ k (y k)‖ + ‖ψ k a‖ := norm_add_le _ _
      _ ≤ dualSupNorm (Set.range y) (ψ k) + ‖ψ k a‖ :=
          add_le_add (norm_apply_le_dualSupNorm (hfin_y k) (mem_range_self k)) le_rfl
  linarith [hb_gt (σ k)]

end WeakSeqPCompactLimited

/-! ### 3. Mackey Spaces and Dual `(p, ∞)`-Limitedness -/

section MackeyDualLimited

private lemma totallyBounded_mackeySpace_of_forall_mackeyDisk {𝕜 X Y : Type*} [RCLike 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [AddCommGroup Y] [Module 𝕜 Y] [Module ℝ Y] [IsScalarTower ℝ 𝕜 Y]
    (P : X →ₗ[𝕜] Y →ₗ[𝕜] 𝕜) {B : Set (MackeySpace P)}
    (hbdd : ∀ (K : Set Y), P.IsMackeyDisk K → ∀ y ∈ K,
      ∃ M : ℝ, ∀ b ∈ B, ‖P ((toMackeySpace P).symm b) y‖ ≤ M)
    (hnet : ∀ (K : Set Y), P.IsMackeyDisk K → ∀ ε : ℝ, 0 < ε →
      ∃ G : Finset Y, (G : Set Y) ⊆ K ∧ ∀ z ∈ K, ∃ y ∈ G,
        ∀ b ∈ B, ‖P ((toMackeySpace P).symm b) (z - y)‖ ≤ ε) :
    @TotallyBounded (MackeySpace P)
      (IsTopologicalAddGroup.rightUniformSpace (MackeySpace P)) B := by
  classical
  let H := MackeySpace P
  let _ : UniformSpace H := IsTopologicalAddGroup.rightUniformSpace H
  have _ : IsUniformAddGroup H := isUniformAddGroup_of_addCommGroup
  rw [totallyBounded_iff_subset_finite_iUnion_nhds_zero]
  intro W hW
  obtain ⟨s, r, hr, hsW⟩ := (MackeySpace.withSeminorms P).mem_nhds_iff 0 W |>.1 hW
  obtain ⟨K, hK, hK_sup⟩ := P.exists_isMackeyDisk_superset_finset s
  set ε : ℝ := (r : ℝ) / 4
  have hε : 0 < ε := by
    have hr' : (0 : ℝ) < r := hr
    positivity
  obtain ⟨G, hGK, hG_cov⟩ := hnet K hK ε hε
  choose M hM using fun y : G ↦ hbdd K hK y.1 (hGK y.2)
  let ev : H → (G → 𝕜) := fun b y ↦ P ((toMackeySpace P).symm b) y.1
  have hev_sub : ev '' B ⊆ Set.univ.pi fun y : G ↦ Metric.closedBall (0 : 𝕜) (max (M y) 0) := by
    rintro _ ⟨b, hb, rfl⟩ y -
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (hM y b hb).trans (le_max_left _ _)
  have hev_tb : TotallyBounded (ev '' B) :=
    ((isCompact_univ_pi fun y : G ↦
      isCompact_closedBall (0 : 𝕜) (max (M y) 0)).totallyBounded).subset hev_sub
  obtain ⟨t, ht_fin, ht_cov⟩ := Metric.totallyBounded_iff.1 hev_tb (ε / 2) (half_pos hε)
  let t' : Set (G → 𝕜) := {c ∈ t | ∃ b ∈ B, ev b ∈ Metric.ball c (ε / 2)}
  have ht'_fin : t'.Finite := ht_fin.subset fun _ hc ↦ hc.1
  choose f hf_mem hf_ball using fun c : t' ↦ c.2.2
  have : Finite t' := ht'_fin
  refine ⟨Set.range f, Set.finite_range f, fun b hb ↦ ?_⟩
  obtain ⟨c, hct, hbc⟩ := mem_iUnion₂.1 (ht_cov (mem_image_of_mem ev hb))
  let c₀ : t' := ⟨c, hct, b, hb, hbc⟩
  refine mem_iUnion₂.2 ⟨f c₀, mem_range_self c₀, ?_⟩
  rw [mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
  have hsub_mem : b - f c₀ ∈ W := by
    refine hsW ((s.sup (MackeySpace.seminormFamily P)).mem_ball_zero.2
      (Seminorm.finset_sup_apply_lt hr fun J hJ ↦ ?_))
    rw [MackeySpace.seminormFamily_apply]
    have hle_K : P.mackeySeminorm J.1 J.2 ((toMackeySpace P).symm (b - f c₀)) ≤
        P.mackeySeminorm K hK ((toMackeySpace P).symm (b - f c₀)) :=
      (P.mackeySeminorm_le_iff J.2).2 fun z hz ↦
        P.norm_apply_le_mackeySeminorm hK _ (hK_sup J hJ hz)
    have hK_bound : P.mackeySeminorm K hK ((toMackeySpace P).symm (b - f c₀)) ≤ 3 * ε := by
      refine (P.mackeySeminorm_le_iff hK).2 fun z hz ↦ ?_
      obtain ⟨y, hyG, hyz⟩ := hG_cov z hz
      have hcoord : ‖P ((toMackeySpace P).symm (b - f c₀)) y‖ ≤ ε := by
        have hd1 : dist (ev b ⟨y, hyG⟩) (c ⟨y, hyG⟩) < ε / 2 :=
          (dist_le_pi_dist (ev b) c ⟨y, hyG⟩).trans_lt (Metric.mem_ball.1 hbc)
        have hd2 : dist (ev (f c₀) ⟨y, hyG⟩) (c ⟨y, hyG⟩) < ε / 2 :=
          (dist_le_pi_dist (ev (f c₀)) c ⟨y, hyG⟩).trans_lt (Metric.mem_ball.1 (hf_ball c₀))
        have hd : dist (ev b ⟨y, hyG⟩) (ev (f c₀) ⟨y, hyG⟩) < ε :=
          (dist_triangle_right _ _ _).trans_lt ((add_lt_add hd1 hd2).trans_eq (add_halves ε))
        rw [dist_eq_norm] at hd
        simpa [ev, map_sub, LinearMap.sub_apply] using hd.le
      have hdecomp : P ((toMackeySpace P).symm (b - f c₀)) z =
          P ((toMackeySpace P).symm (b - f c₀)) y +
            P ((toMackeySpace P).symm b) (z - y) -
            P ((toMackeySpace P).symm (f c₀)) (z - y) := by
        simp only [map_sub, LinearMap.sub_apply]; abel
      rw [hdecomp]
      calc ‖P ((toMackeySpace P).symm (b - f c₀)) y +
              P ((toMackeySpace P).symm b) (z - y) -
              P ((toMackeySpace P).symm (f c₀)) (z - y)‖
          ≤ ‖P ((toMackeySpace P).symm (b - f c₀)) y +
              P ((toMackeySpace P).symm b) (z - y)‖ +
              ‖P ((toMackeySpace P).symm (f c₀)) (z - y)‖ := norm_sub_le _ _
        _ ≤ ‖P ((toMackeySpace P).symm (b - f c₀)) y‖ +
              ‖P ((toMackeySpace P).symm b) (z - y)‖ +
              ‖P ((toMackeySpace P).symm (f c₀)) (z - y)‖ :=
            add_le_add (norm_add_le _ _) le_rfl
        _ ≤ ε + ε + ε := add_le_add (add_le_add hcoord (hyz b hb)) (hyz (f c₀) (hf_mem c₀))
        _ = 3 * ε := by ring
    have hlt_r : 3 * ε < (r : ℝ) := by dsimp only [ε]; linarith
    exact hle_K.trans_lt (hK_bound.trans_lt hlt_r)
  simpa [sub_eq_neg_add] using hsub_mem

/-- If `E` is a Hausdorff locally complete locally convex space, then
`MackeySpace (topDualPairing 𝕜 E)` is `p`-barrelled for every `p : ℝ≥0∞`. -/
theorem isPBarrelled_mackeySpace_topDualPairing {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul 𝕜 E] [LocallyConvexSpace ℝ E] [T2Space E] [IsLocallyComplete 𝕜 E]
    (p : ℝ≥0∞) : IsPBarrelled 𝕜 p (MackeySpace (topDualPairing 𝕜 E)) where
  equicontinuous_of_isWeakStarPSummable χ hχ := by
    have _ : ConvenientSpace E := IsLocallyComplete.convenientSpace (𝕜 := 𝕜)
    let P := topDualPairing 𝕜 E
    choose x hx using fun n ↦ mackeyEval_surjective P (χ n)
    have hx_sum : WeakSpace.IsWeaklyPSummable 𝕜 p x := fun φ ↦ by
      have hfun : (fun n ↦ φ (x n)) = fun n ↦ χ n (toMackeySpace P φ) :=
        funext fun n ↦ by rw [← hx n]; rfl
      rw [hfun]; exact hχ (toMackeySpace P φ)
    have hx_null : Tendsto (toWeakSpace 𝕜 E ∘ x) atTop (𝓝 0) :=
      WeakSpace.isWeaklyPSummable_top_iff.1 (hx_sum.mono le_top)
    let K : Set E := closedAbsConvexHull 𝕜 (Set.range x)
    have hK_disk : P.IsMackeyDisk K :=
      ⟨absConvexHull_subset_closedAbsConvexHull zero_mem_absConvexHull,
        absConvex_convexClosedHull.1, absConvex_convexClosedHull.2.lift ℝ,
        ConvenientSpace.isCompact_toWeakSpace_closedAbsConvexHull_range hx_null⟩
    have hU : (MackeySpace.seminormFamily P ⟨K, hK_disk⟩).ball 0 1 ∈ 𝓝 (0 : MackeySpace P) :=
      Seminorm.ball_mem_nhds ((MackeySpace.withSeminorms P).continuous_seminorm ⟨K, hK_disk⟩)
        one_pos
    refine equicontinuous_seq_iff_exists_mem_nhds_polar.2 ⟨_, hU, fun n z hz ↦ ?_⟩
    have hlt : P.mackeySeminorm K hK_disk ((toMackeySpace P).symm z) < 1 := by
      simpa only [Seminorm.mem_ball_zero, MackeySpace.seminormFamily_apply] using hz
    change ‖χ n z‖ ≤ 1
    rw [← hx n, mackeyEval_apply]
    exact (P.norm_apply_le_mackeySeminorm hK_disk ((toMackeySpace P).symm z)
      (subset_closedAbsConvexHull (mem_range_self n))).trans hlt.le

/-- **Theorem 3.16**: if `E` is a weakly `p`-angelic locally complete Hausdorff locally convex
space, then a bounded subset `B` of `H = MackeySpace (topDualPairing 𝕜 E)` (`(E', μ(E', E))`) is
precompact if and only if `B` is `(p, ∞)`-limited. -/
theorem totallyBounded_mackeySpace_dual_iff_isPQLimited {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul 𝕜 E] [LocallyConvexSpace ℝ E] [T2Space E] [IsLocallyComplete 𝕜 E]
    {p : ℝ≥0∞} [WeakSpace.IsWeaklyPAngelic 𝕜 p E]
    {B : Set (MackeySpace (topDualPairing 𝕜 E))} (hB : IsVonNBounded 𝕜 B) :
    @TotallyBounded (MackeySpace (topDualPairing 𝕜 E))
        (IsTopologicalAddGroup.rightUniformSpace (MackeySpace (topDualPairing 𝕜 E))) B ↔
      IsPQLimited 𝕜 p ∞ B := by
  let P := topDualPairing 𝕜 E
  have _ : IsPBarrelled 𝕜 p (MackeySpace P) := isPBarrelled_mackeySpace_topDualPairing p
  refine ⟨fun htb ↦ isPQLimited_top_of_totallyBounded htb, fun hBlim ↦ ?_⟩
  refine totallyBounded_mackeySpace_of_forall_mackeyDisk P
    (fun K _ y _ ↦ ⟨dualSupNorm B (mackeyEval P y), fun b hb ↦ by
      simpa only [mackeyEval_apply] using
        norm_apply_le_dualSupNorm (dualSupENorm_ne_top_of_isVonNBounded hB (mackeyEval P y)) hb⟩)
    fun K hK ε hε ↦ ?_
  classical
  by_contra hnot
  push Not at hnot
  have hex (G : Finset E) (hGK : (G : Set E) ⊆ K) :
      ∃ z ∈ K, ∀ y ∈ G, ε < dualSupNorm B (mackeyEval P (z - y)) := by
    obtain ⟨z, hzK, hz_bad⟩ := hnot G hGK
    refine ⟨z, hzK, fun y hyG ↦ ?_⟩
    obtain ⟨b, hbB, hgt⟩ := hz_bad y hyG
    exact hgt.trans_le (by
      simpa only [mackeyEval_apply] using
        norm_apply_le_dualSupNorm
          (dualSupENorm_ne_top_of_isVonNBounded hB (mackeyEval P (z - y))) hbB)
  let acc : ℕ → {G : Finset E // (G : Set E) ⊆ K} :=
    Nat.rec ⟨∅, by simp⟩ fun _ prev ↦
      let z := Classical.choose (hex prev.1 prev.2)
      have hzK : z ∈ K := (Classical.choose_spec (hex prev.1 prev.2)).1
      ⟨insert z prev.1, by
        rw [Finset.coe_insert]; exact Set.insert_subset hzK prev.2⟩
  let seq : ℕ → E := fun n ↦ Classical.choose (hex (acc n).1 (acc n).2)
  have hseqK : ∀ n, seq n ∈ K := fun n ↦ (Classical.choose_spec (hex (acc n).1 (acc n).2)).1
  have hsub_acc : ∀ ⦃i k : ℕ⦄, i < k → seq i ∈ (acc k).1 := by
    intro i k hik
    induction hik with
    | refl => exact Finset.mem_insert_self _ _
    | step _ ih => exact Finset.mem_insert_of_mem ih
  have hsep : ∀ ⦃i k : ℕ⦄, i < k → ε < dualSupNorm B (mackeyEval P (seq k - seq i)) :=
    fun _ _ hik ↦ (Classical.choose_spec (hex (acc _).1 (acc _).2)).2 _ (hsub_acc hik)
  obtain ⟨a, _, φ, hφ, hconv⟩ :=
    (WeakSpace.IsWeaklyPAngelic.isWeaklySeqPCompact_of_isCompact (p := p) inferInstance
      hK.isCompact) seq hseqK
  let ψ : ℕ → StrongDual 𝕜 (MackeySpace P) := fun m ↦ mackeyEval P (seq (φ m) - a)
  have hψ_sum : WeakDual.IsWeakStarPSummable 𝕜 p ψ := fun b ↦
    (WeakSpace.isWeaklyPConvergent_iff.1 hconv) ((toMackeySpace P).symm b)
  obtain ⟨hfin_ψ, hlp_ψ⟩ := isPQLimited_iff.1 hBlim ψ hψ_sum
  obtain ⟨M, hM⟩ := eventually_atTop.1
    ((lp.isSeqInLpOrC0_top_iff.1 hlp_ψ).eventually (Iio_mem_nhds (half_pos hε)))
  have hlt1 : dualSupNorm B (ψ M) < ε / 2 := hM M le_rfl
  have hlt2 : dualSupNorm B (ψ (M + 1)) < ε / 2 := hM (M + 1) (Nat.le_succ M)
  have hdiff_eq : mackeyEval P (seq (φ (M + 1)) - seq (φ M)) = ψ (M + 1) - ψ M := by
    ext b; simp [ψ]
  have htri : dualSupNorm B (mackeyEval P (seq (φ (M + 1)) - seq (φ M))) ≤
      dualSupNorm B (ψ (M + 1)) + dualSupNorm B (ψ M) := by
    rw [hdiff_eq]
    exact (dualSupNorm_le_iff (dualSupENorm_ne_top_of_isVonNBounded hB _)
      (add_nonneg (dualSupNorm_nonneg _ _) (dualSupNorm_nonneg _ _))).2 fun b hb ↦
      (norm_sub_le (ψ (M + 1) b) (ψ M b)).trans
        (add_le_add (norm_apply_le_dualSupNorm (hfin_ψ (M + 1)) hb)
          (norm_apply_le_dualSupNorm (hfin_ψ M) hb))
  linarith [hsep (hφ (Nat.lt_succ_self M))]

/-- Unbundled `1 ≤ p` form of Theorem 3.16 without an explicit boundedness hypothesis on `B`. -/
theorem totallyBounded_mackeySpace_dual_iff_isPQLimited_of_one_le {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E] [LocallyConvexSpace ℝ E] [T2Space E]
    [IsLocallyComplete 𝕜 E] {p : ℝ≥0∞} (hp : 1 ≤ p) [WeakSpace.IsWeaklyPAngelic 𝕜 p E]
    {B : Set (MackeySpace (topDualPairing 𝕜 E))} :
    @TotallyBounded (MackeySpace (topDualPairing 𝕜 E))
        (IsTopologicalAddGroup.rightUniformSpace (MackeySpace (topDualPairing 𝕜 E))) B ↔
      IsPQLimited 𝕜 p ∞ B := by
  let H := MackeySpace (topDualPairing 𝕜 E)
  let _ : UniformSpace H := IsTopologicalAddGroup.rightUniformSpace H
  have _ : IsUniformAddGroup H := isUniformAddGroup_of_addCommGroup
  exact ⟨fun htb ↦ (totallyBounded_mackeySpace_dual_iff_isPQLimited (htb.isVonNBounded 𝕜)).1 htb,
    fun hlim ↦ (totallyBounded_mackeySpace_dual_iff_isPQLimited (hlim.isVonNBounded hp)).2 hlim⟩

/-- If `E` carries its Mackey topology `μ(E, E')` and `WeakDual 𝕜 E` is locally complete, then `E`
is `p`-barrelled for every `p : ℝ≥0∞`. -/
theorem isPBarrelled_of_mackey_of_isLocallyComplete_weakDual {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E]
    (hmackey : (inferInstance : TopologicalSpace E) = ((topDualPairing 𝕜 E).flip).mackeyTopology)
    [IsLocallyComplete 𝕜 (WeakDual 𝕜 E)] (p : ℝ≥0∞) : IsPBarrelled 𝕜 p E where
  equicontinuous_of_isWeakStarPSummable χ hχ := by
    let P := (topDualPairing 𝕜 E).flip
    let u : ℕ → WeakDual 𝕜 E := fun n ↦ StrongDual.toWeakDual (χ n)
    have hu_null : Tendsto u atTop (𝓝 0) :=
      WeakDual.isWeakStarPSummable_top_iff.1 (hχ.mono le_top)
    let Kw : Set (WeakDual 𝕜 E) := closedAbsConvexHull 𝕜 (Set.range u)
    have hKw_cpt : IsCompact Kw :=
      IsLocallyComplete.isCompact_closedAbsConvexHull_range_of_tendsto_zero u hu_null
    let K : Set (StrongDual 𝕜 E) := StrongDual.toWeakDual ⁻¹' Kw
    have himgK : StrongDual.toWeakDual '' K = Kw :=
      Function.Surjective.image_preimage
        (fun φ ↦ ⟨WeakDual.toStrongDual φ, DFunLike.ext _ _ fun _ ↦ rfl⟩) Kw
    have hKw_abs : AbsConvex 𝕜 Kw :=
      absConvex_convexClosedHull (𝕜 := 𝕜) (E := WeakDual 𝕜 E) (s := Set.range u)
    have hK_disk : P.IsMackeyDisk K :=
      ⟨by change StrongDual.toWeakDual (0 : StrongDual 𝕜 E) ∈ Kw
          rw [map_zero]
          exact absConvexHull_subset_closedAbsConvexHull (𝕜 := 𝕜) (E := WeakDual 𝕜 E)
            (s := Set.range u) zero_mem_absConvexHull,
        balanced_iff_smul_mem.2 fun c hc φ hφ ↦ by
          change StrongDual.toWeakDual (c • φ) ∈ Kw
          rw [map_smul]; exact hKw_abs.1.smul_mem hc hφ,
        fun φ₁ hφ₁ φ₂ hφ₂ a b ha hb hab ↦ by
          change StrongDual.toWeakDual (a • φ₁ + b • φ₂) ∈ Kw
          rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), RCLike.real_smul_eq_coe_smul (K := 𝕜),
            map_add, map_smul, map_smul, ← RCLike.real_smul_eq_coe_smul (K := 𝕜),
            ← RCLike.real_smul_eq_coe_smul (K := 𝕜)]
          exact hKw_abs.2.lift ℝ hφ₁ hφ₂ ha hb hab,
        by change IsCompact (StrongDual.toWeakDual '' K); rwa [himgK]⟩
    have hcont_to : Continuous (toMackeySpace P) :=
      (@continuous_id_iff_le E inferInstance P.mackeyTopology).2 hmackey.le
    have hU : (toMackeySpace P) ⁻¹' (MackeySpace.seminormFamily P ⟨K, hK_disk⟩).ball 0 1 ∈
        𝓝 (0 : E) :=
      hcont_to.continuousAt.preimage_mem_nhds (by
        simpa only [map_zero] using
          Seminorm.ball_mem_nhds ((MackeySpace.withSeminorms P).continuous_seminorm ⟨K, hK_disk⟩)
            one_pos)
    refine equicontinuous_seq_iff_exists_mem_nhds_polar.2 ⟨_, hU, fun n x hx ↦ ?_⟩
    have hmemK : χ n ∈ K :=
      subset_closedAbsConvexHull (𝕜 := 𝕜) (E := WeakDual 𝕜 E) (s := Set.range u)
        (mem_range_self n)
    have hlt : P.mackeySeminorm K hK_disk x < 1 := by
      simpa only [Set.mem_preimage, Seminorm.mem_ball_zero, MackeySpace.seminormFamily_apply,
        toMackeySpace_symm_apply] using hx
    exact (P.norm_apply_le_mackeySeminorm hK_disk x hmemK).trans hlt.le

/-- **Corollary 3.18**: if `E` is a Mackey `p`-barrelled locally convex space and `WeakDual 𝕜 E` is
weakly `p`-angelic, then a bounded subset `A ⊆ E` is precompact if and only if `A` is
`(p, ∞)`-limited. -/
theorem totallyBounded_iff_isPQLimited_of_mackey_isPBarrelled {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E]
    (hmackey : (inferInstance : TopologicalSpace E) = ((topDualPairing 𝕜 E).flip).mackeyTopology)
    {p : ℝ≥0∞} [IsPBarrelled 𝕜 p E] [WeakSpace.IsWeaklyPAngelic 𝕜 p (WeakDual 𝕜 E)]
    {A : Set E} (hA : IsVonNBounded 𝕜 A) :
    @TotallyBounded E (IsTopologicalAddGroup.rightUniformSpace E) A ↔ IsPQLimited 𝕜 p ∞ A := by
  refine ⟨fun htb ↦ isPQLimited_top_of_totallyBounded htb, fun hAlim ↦ ?_⟩
  let P := (topDualPairing 𝕜 E).flip
  have htb_M : @TotallyBounded (MackeySpace P)
      (IsTopologicalAddGroup.rightUniformSpace (MackeySpace P)) (toMackeySpace P '' A) := by
    refine totallyBounded_mackeySpace_of_forall_mackeyDisk P
      (fun K _ φ _ ↦ ⟨dualSupNorm A φ, by
        rintro _ ⟨a, ha, rfl⟩
        exact norm_apply_le_dualSupNorm (dualSupENorm_ne_top_of_isVonNBounded hA φ) ha⟩)
      fun K hK ε hε ↦ ?_
    classical
    by_contra hnot
    push Not at hnot
    have hex (G : Finset (StrongDual 𝕜 E)) (hGK : (G : Set (StrongDual 𝕜 E)) ⊆ K) :
        ∃ ψ ∈ K, ∀ φ ∈ G, ε < dualSupNorm A (ψ - φ) := by
      obtain ⟨ψ, hψK, hψ_bad⟩ := hnot G hGK
      refine ⟨ψ, hψK, fun φ hφG ↦ ?_⟩
      obtain ⟨_, ⟨a, haA, rfl⟩, hgt⟩ := hψ_bad φ hφG
      exact hgt.trans_le
        (norm_apply_le_dualSupNorm (dualSupENorm_ne_top_of_isVonNBounded hA (ψ - φ)) haA)
    let acc : ℕ → {G : Finset (StrongDual 𝕜 E) // (G : Set (StrongDual 𝕜 E)) ⊆ K} :=
      Nat.rec ⟨∅, by simp⟩ fun _ prev ↦
        let ψ := Classical.choose (hex prev.1 prev.2)
        have hψK : ψ ∈ K := (Classical.choose_spec (hex prev.1 prev.2)).1
        ⟨insert ψ prev.1, by rw [Finset.coe_insert]; exact Set.insert_subset hψK prev.2⟩
    let seq : ℕ → StrongDual 𝕜 E := fun n ↦ Classical.choose (hex (acc n).1 (acc n).2)
    have hseqK : ∀ n, seq n ∈ K := fun n ↦ (Classical.choose_spec (hex (acc n).1 (acc n).2)).1
    have hsub_acc : ∀ ⦃i k : ℕ⦄, i < k → seq i ∈ (acc k).1 := by
      intro i k hik
      induction hik with
      | refl => exact Finset.mem_insert_self _ _
      | step _ ih => exact Finset.mem_insert_of_mem ih
    have hsep : ∀ ⦃i k : ℕ⦄, i < k → ε < dualSupNorm A (seq k - seq i) :=
      fun _ _ hik ↦ (Classical.choose_spec (hex (acc _).1 (acc _).2)).2 _ (hsub_acc hik)
    let Kw : Set (WeakDual 𝕜 E) := StrongDual.toWeakDual '' K
    have hKw_cpt : IsCompact (toWeakSpace 𝕜 (WeakDual 𝕜 E) '' Kw) :=
      hK.isCompact.image (toWeakSpaceCLM 𝕜 (WeakDual 𝕜 E)).continuous
    obtain ⟨w₀, _, σ, hσ, hconv⟩ :=
      (WeakSpace.IsWeaklyPAngelic.isWeaklySeqPCompact_of_isCompact (p := p) inferInstance hKw_cpt)
        (fun n ↦ StrongDual.toWeakDual (seq n)) (fun n ↦ mem_image_of_mem _ (hseqK n))
    let η : ℕ → StrongDual 𝕜 E := fun m ↦ seq (σ m) - WeakDual.toStrongDual w₀
    have hη_sum : WeakDual.IsWeakStarPSummable 𝕜 p η :=
      WeakDual.isWeakStarPSummable_iff_isWeaklyPSummable_toWeakDual.2
        (by
          have heq : (fun m ↦ StrongDual.toWeakDual (η m)) =
              fun m ↦ StrongDual.toWeakDual (seq (σ m)) - w₀ :=
            funext fun m ↦ DFunLike.ext _ _ fun _ ↦ rfl
          rw [heq]; exact WeakSpace.isWeaklyPConvergent_iff.1 hconv)
    obtain ⟨hfin_η, hlp_η⟩ := isPQLimited_iff.1 hAlim η hη_sum
    obtain ⟨M, hM⟩ := eventually_atTop.1
      ((lp.isSeqInLpOrC0_top_iff.1 hlp_η).eventually (Iio_mem_nhds (half_pos hε)))
    have hlt1 : dualSupNorm A (η M) < ε / 2 := hM M le_rfl
    have hlt2 : dualSupNorm A (η (M + 1)) < ε / 2 := hM (M + 1) (Nat.le_succ M)
    have hdiff_eq : seq (σ (M + 1)) - seq (σ M) = η (M + 1) - η M := by
      ext a; simp [η]
    have htri : dualSupNorm A (seq (σ (M + 1)) - seq (σ M)) ≤
        dualSupNorm A (η (M + 1)) + dualSupNorm A (η M) := by
      rw [hdiff_eq]
      exact (dualSupNorm_le_iff (dualSupENorm_ne_top_of_isVonNBounded hA _)
        (add_nonneg (dualSupNorm_nonneg _ _) (dualSupNorm_nonneg _ _))).2 fun a ha ↦
        (norm_sub_le (η (M + 1) a) (η M a)).trans
          (add_le_add (norm_apply_le_dualSupNorm (hfin_η (M + 1)) ha)
            (norm_apply_le_dualSupNorm (hfin_η M) ha))
    linarith [hsep (hσ (Nat.lt_succ_self M))]
  let _ : UniformSpace E := IsTopologicalAddGroup.rightUniformSpace E
  let _ : UniformSpace (MackeySpace P) := IsTopologicalAddGroup.rightUniformSpace (MackeySpace P)
  have _ : IsUniformAddGroup E := isUniformAddGroup_of_addCommGroup
  have _ : IsUniformAddGroup (MackeySpace P) := isUniformAddGroup_of_addCommGroup
  have hcont_symm : Continuous (toMackeySpace P).symm :=
    (@continuous_id_iff_le E P.mackeyTopology inferInstance).2 hmackey.symm.le
  rw [totallyBounded_iff_subset_finite_iUnion_nhds_zero] at htb_M ⊢
  intro U hU
  obtain ⟨t, ht_fin, ht_cov⟩ := htb_M ((toMackeySpace P).symm ⁻¹' U)
    (hcont_symm.continuousAt.preimage_mem_nhds (by simpa only [map_zero] using hU))
  refine ⟨(toMackeySpace P).symm '' t, ht_fin.image _, fun a ha ↦ ?_⟩
  obtain ⟨y, hyt, hya⟩ := mem_iUnion₂.1 (ht_cov (mem_image_of_mem _ ha))
  refine mem_iUnion₂.2 ⟨(toMackeySpace P).symm y, mem_image_of_mem _ hyt, ?_⟩
  rw [mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add] at hya ⊢
  simpa only [Set.mem_preimage, map_add, map_neg, LinearEquiv.symm_apply_apply] using hya

/-- Barrelled specialization of Corollary 3.18. -/
theorem totallyBounded_iff_isPQLimited_of_barrelledSpace {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E] [LocallyConvexSpace ℝ E] [BarrelledSpace 𝕜 E]
    {p : ℝ≥0∞} [WeakSpace.IsWeaklyPAngelic 𝕜 p (WeakDual 𝕜 E)]
    {A : Set E} (hA : IsVonNBounded 𝕜 A) :
    @TotallyBounded E (IsTopologicalAddGroup.rightUniformSpace E) A ↔ IsPQLimited 𝕜 p ∞ A :=
  totallyBounded_iff_isPQLimited_of_mackey_isPBarrelled (QuasibarrelledSpace.mackeySpace (𝕜 := 𝕜))
    hA

/-- **Corollary 3.17**: if `E` carries its Mackey topology `μ(E, E')` and `WeakDual 𝕜 E` is weakly
`p`-angelic and locally complete, then a bounded subset `A ⊆ E` is precompact if and only if `A` is
`(p, ∞)`-limited. -/
theorem totallyBounded_iff_isPQLimited_of_mackey_isLocallyComplete_weakDual {𝕜 E : Type*}
    [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E]
    (hmackey : (inferInstance : TopologicalSpace E) = ((topDualPairing 𝕜 E).flip).mackeyTopology)
    {p : ℝ≥0∞} [WeakSpace.IsWeaklyPAngelic 𝕜 p (WeakDual 𝕜 E)]
    [IsLocallyComplete 𝕜 (WeakDual 𝕜 E)] {A : Set E} (hA : IsVonNBounded 𝕜 A) :
    @TotallyBounded E (IsTopologicalAddGroup.rightUniformSpace E) A ↔ IsPQLimited 𝕜 p ∞ A := by
  have _ : IsPBarrelled 𝕜 p E := isPBarrelled_of_mackey_of_isLocallyComplete_weakDual hmackey p
  exact totallyBounded_iff_isPQLimited_of_mackey_isPBarrelled hmackey hA

/-- Quasibarrelled specialization of Corollary 3.17. -/
theorem totallyBounded_iff_isPQLimited_of_quasibarrelled_isLocallyComplete_weakDual {𝕜 E : Type*}
    [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E] [LocallyConvexSpace ℝ E]
    [QuasibarrelledSpace 𝕜 E] {p : ℝ≥0∞} [WeakSpace.IsWeaklyPAngelic 𝕜 p (WeakDual 𝕜 E)]
    [IsLocallyComplete 𝕜 (WeakDual 𝕜 E)] {A : Set E} (hA : IsVonNBounded 𝕜 A) :
    @TotallyBounded E (IsTopologicalAddGroup.rightUniformSpace E) A ↔ IsPQLimited 𝕜 p ∞ A :=
  totallyBounded_iff_isPQLimited_of_mackey_isLocallyComplete_weakDual
    (QuasibarrelledSpace.mackeySpace (𝕜 := 𝕜)) hA

/-- Homeomorphism identifying `WeakDual 𝕜 E` with its own weak space
`WeakSpace 𝕜 (WeakDual 𝕜 E)`. -/
noncomputable def weakDualEquivWeakSpace (𝕜 E : Type*) [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] : WeakDual 𝕜 E ≃ₜ WeakSpace 𝕜 (WeakDual 𝕜 E) where
  toEquiv := (toWeakSpace 𝕜 (WeakDual 𝕜 E)).toEquiv
  continuous_toFun := (toWeakSpaceCLM 𝕜 (WeakDual 𝕜 E)).continuous
  continuous_invFun := WeakDual.continuous_of_continuous_eval fun x ↦
    WeakBilin.eval_continuous (topDualPairing 𝕜 (WeakDual 𝕜 E)).flip
      ⟨⟨⟨fun φ ↦ φ x, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩, WeakDual.eval_continuous x⟩

/-- On a semi-reflexive space `E` with continuous scalar multiplication, `WeakDual 𝕜 E` is
homeomorphic to `WeakSpace 𝕜 (StrongDual 𝕜 E)` (`(E'_β)_w`). -/
noncomputable def weakDualEquivWeakSpaceStrongDual (𝕜 E : Type*) [RCLike 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [TopologicalSpace E] [ContinuousSMul 𝕜 E] [IsSemiReflexive 𝕜 E] :
    WeakDual 𝕜 E ≃ₜ WeakSpace 𝕜 (StrongDual 𝕜 E) where
  toFun φ := toWeakSpace 𝕜 (StrongDual 𝕜 E) (WeakDual.toStrongDual φ)
  invFun ψ := StrongDual.toWeakDual ((toWeakSpace 𝕜 (StrongDual 𝕜 E)).symm ψ)
  left_inv φ := DFunLike.ext _ _ fun _ ↦ rfl
  right_inv ψ := by apply (toWeakSpace 𝕜 (StrongDual 𝕜 E)).injective; simp
  continuous_toFun := WeakBilin.continuous_of_continuous_eval _ fun Φ ↦ by
    obtain ⟨x, rfl⟩ := IsSemiReflexive.surjective_evalStrongDual (𝕜 := 𝕜) (E := E) Φ
    exact WeakDual.eval_continuous x
  continuous_invFun := WeakDual.continuous_of_continuous_eval fun x ↦
    WeakBilin.eval_continuous (topDualPairing 𝕜 (StrongDual 𝕜 E)).flip (evalStrongDual 𝕜 E x)

/-- **Corollary 3.19(i)**: if `E` is a Mackey `c₀`-barrelled locally convex space whose weak-`*`
dual `WeakDual 𝕜 E` is weakly angelic, then a bounded subset `A ⊆ E` is precompact iff `A` is
limited. -/
theorem totallyBounded_iff_isLimited_of_mackey_isC0Barrelled {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E]
    (hmackey : (inferInstance : TopologicalSpace E) = ((topDualPairing 𝕜 E).flip).mackeyTopology)
    [IsC0Barrelled 𝕜 E] [AngelicSpace (WeakSpace 𝕜 (WeakDual 𝕜 E))]
    {A : Set E} (hA : IsVonNBounded 𝕜 A) :
    @TotallyBounded E (IsTopologicalAddGroup.rightUniformSpace E) A ↔ IsLimited 𝕜 A := by
  have _ : WeakSpace.IsWeaklyPAngelic 𝕜 ∞ (WeakDual 𝕜 E) :=
    WeakSpace.IsWeaklyPAngelic.of_angelicSpace_top
  exact (totallyBounded_iff_isPQLimited_of_mackey_isPBarrelled (p := ∞) hmackey hA).trans
    isLimited_iff.symm

/-- **Corollary 3.19(ii)**: if `E` is a reflexive locally convex space whose strong dual
`StrongDual 𝕜 E` is weakly angelic, then a bounded subset `A ⊆ E` is precompact iff `A` is
limited. -/
theorem totallyBounded_iff_isLimited_of_isReflexiveLCS {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E] [LocallyConvexSpace ℝ E] [IsReflexiveLCS 𝕜 E]
    [AngelicSpace (WeakSpace 𝕜 (StrongDual 𝕜 E))] {A : Set E} (hA : IsVonNBounded 𝕜 A) :
    @TotallyBounded E (IsTopologicalAddGroup.rightUniformSpace E) A ↔ IsLimited 𝕜 A := by
  have _ : BarrelledSpace 𝕜 E := IsReflexiveLCS.barrelledSpace (𝕜 := 𝕜)
  have _ : AngelicSpace (WeakDual 𝕜 E) :=
    (weakDualEquivWeakSpaceStrongDual 𝕜 E).angelicSpace_iff.2 inferInstance
  have _ : AngelicSpace (WeakSpace 𝕜 (WeakDual 𝕜 E)) :=
    (weakDualEquivWeakSpace 𝕜 E).angelicSpace_iff.1 inferInstance
  exact totallyBounded_iff_isLimited_of_mackey_isC0Barrelled
    (QuasibarrelledSpace.mackeySpace (𝕜 := 𝕜)) hA

/-- **Corollary 3.19(iii)**: if `E` is a separable Mackey `c₀`-barrelled locally convex space, then
a bounded subset `A ⊆ E` is precompact iff `A` is limited. -/
theorem totallyBounded_iff_isLimited_of_separable_mackey_isC0Barrelled {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E] [SeparableSpace E]
    (hmackey : (inferInstance : TopologicalSpace E) = ((topDualPairing 𝕜 E).flip).mackeyTopology)
    [IsC0Barrelled 𝕜 E] {A : Set E} (hA : IsVonNBounded 𝕜 A) :
    @TotallyBounded E (IsTopologicalAddGroup.rightUniformSpace E) A ↔ IsLimited 𝕜 A := by
  have _ : AngelicSpace (WeakSpace 𝕜 (WeakDual 𝕜 E)) :=
    (weakDualEquivWeakSpace 𝕜 E).angelicSpace_iff.1 inferInstance
  exact totallyBounded_iff_isLimited_of_mackey_isC0Barrelled hmackey hA

/-- Combined disjunctive statement of Corollary 3.19(i)–(iii) for precompactness. -/
theorem totallyBounded_iff_isLimited_of_mackey_or_reflexive_or_separable {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E] [LocallyConvexSpace ℝ E]
    (hcond :
      ((inferInstance : TopologicalSpace E) = ((topDualPairing 𝕜 E).flip).mackeyTopology ∧
          IsC0Barrelled 𝕜 E ∧ AngelicSpace (WeakSpace 𝕜 (WeakDual 𝕜 E))) ∨
        (IsReflexiveLCS 𝕜 E ∧ AngelicSpace (WeakSpace 𝕜 (StrongDual 𝕜 E))) ∨
        (SeparableSpace E ∧
          (inferInstance : TopologicalSpace E) = ((topDualPairing 𝕜 E).flip).mackeyTopology ∧
          IsC0Barrelled 𝕜 E))
    {A : Set E} (hA : IsVonNBounded 𝕜 A) :
    @TotallyBounded E (IsTopologicalAddGroup.rightUniformSpace E) A ↔ IsLimited 𝕜 A := by
  rcases hcond with ⟨hm, hbar, hang⟩ | ⟨hrefl, hang⟩ | ⟨hsep, hm, hbar⟩
  · have := hbar; have := hang
    exact totallyBounded_iff_isLimited_of_mackey_isC0Barrelled hm hA
  · have := hrefl; have := hang
    exact totallyBounded_iff_isLimited_of_isReflexiveLCS hA
  · have := hsep; have := hbar
    exact totallyBounded_iff_isLimited_of_separable_mackey_isC0Barrelled hm hA

/-- **Corollary 3.19 (von Neumann complete case)**: under any of conditions (i)–(iii) of Corollary
3.19, if `E` is also von Neumann complete (`[IsVonNComplete 𝕜 E]`), then a bounded subset `A ⊆ E`
is relatively compact (`IsCompact (closure A)`) if and only if `A` is limited. -/
theorem isCompact_closure_iff_isLimited_of_mackey_or_reflexive_or_separable {𝕜 E : Type*}
    [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E] [LocallyConvexSpace ℝ E]
    [IsVonNComplete 𝕜 E]
    (hcond :
      ((inferInstance : TopologicalSpace E) = ((topDualPairing 𝕜 E).flip).mackeyTopology ∧
          IsC0Barrelled 𝕜 E ∧ AngelicSpace (WeakSpace 𝕜 (WeakDual 𝕜 E))) ∨
        (IsReflexiveLCS 𝕜 E ∧ AngelicSpace (WeakSpace 𝕜 (StrongDual 𝕜 E))) ∨
        (SeparableSpace E ∧
          (inferInstance : TopologicalSpace E) = ((topDualPairing 𝕜 E).flip).mackeyTopology ∧
          IsC0Barrelled 𝕜 E))
    {A : Set E} (hA : IsVonNBounded 𝕜 A) :
    IsCompact (closure A) ↔ IsLimited 𝕜 A := by
  let _ : UniformSpace E := IsTopologicalAddGroup.rightUniformSpace E
  have _ : IsUniformAddGroup E := isUniformAddGroup_of_addCommGroup
  rw [← totallyBounded_iff_isLimited_of_mackey_or_reflexive_or_separable hcond hA]
  exact ⟨fun hcpt ↦ hcpt.totallyBounded.subset subset_closure,
    fun htb ↦ IsVonNComplete.isCompact_closure_of_totallyBounded_of_isVonNBounded htb hA⟩

end MackeyDualLimited

end Papers.arxiv_2403_02016
