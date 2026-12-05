module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduard Emelyanov, Nazife Erkurşun-Özcan,
   Svetlana Gorokhova, "d-Operators in Banach Lattices", arXiv:2401.08792,
   https://arxiv.org/abs/2401.08792. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_08792.AlmostDomination
public import Papers.arxiv_2401_08792.SequenceExamples

import TauCeti.Analysis.Normed.Lp.Dual
import TauCeti.Analysis.Normed.Lp.Reflexive

/-!
# Sequence-Space Operator Examples and Domination Counterexamples

Formalization of Examples 4, 5, 7, and 8 and the Section 4.3 Property `(d)` counterexample on `c`
from Emelyanov, Erkurşun-Özcan, and Gorokhova, *d-Operators in Banach Lattices*
(`arXiv:2401.08792`), under standard Lean axioms:

1. **Example 4**: `c0ToLpInftyCLM ∈ Lim(c₀, ℓ^∞) \ d-K(c₀, ℓ^∞)`.
2. **Example 5**: `I_{ℓ²} ∈ W(ℓ²) \ d-Lim(ℓ²)`.
3. **Examples 7 & 8**:
   `0 ≤ S ≤ T : ℓ¹ → c` with `T` compact (rank one),
   `S ∈ And(ℓ¹, c) \ (d-W(ℓ¹, c) ∪ d-Lim(ℓ¹, c))`.
4. **Section 4.3 Property `(d)` counterexample on `c`**: `¬ HasPropertyD (ConvergentSeq ℝ)`.

## Source correspondence (`main.tex`)

- `\label{example-d-L1}` (Example 4): `isLimitedOperator_c0ToLpInftyCLM`,
  `not_isDCompact_c0ToLpInftyCLM`
- `\label{example-d-L4}` (Example 5): `isWeaklyCompact_id_lp_two`, `not_isDLimited_id_lp_two`
- `\label{example-d-W5}` (Example 7) & `\label{example-d-LA1}` (Example 8):
  `dominationCounterexampleS`, `dominationCounterexampleT`,
  `isPositiveOperator_dominationCounterexampleS`, `operatorLe_dominationCounterexampleS_T`,
  `isCompactOperator_dominationCounterexampleT`,
  `not_isDWeaklyCompact_dominationCounterexampleS`,
  `not_isDLimited_dominationCounterexampleS`, `isAndrewsOperator_dominationCounterexampleS`
- Section 4.3 Property `(d)` counterexample on `c`: `not_hasPropertyD_convergentSeq`

## Formalization Notes

None.
-/

public section

open Filter Set Topology
open scoped ENNReal Pointwise ZeroAtInfty

namespace Papers.arxiv_2401_08792

private lemma tendsto_toWeakDual_zero_iff {Y : Type*} [SeminormedAddCommGroup Y]
    [NormedSpace ℝ Y] {f : ℕ → StrongDual ℝ Y} :
    Filter.Tendsto (fun n ↦ StrongDual.toWeakDual (f n)) Filter.atTop (nhds 0) ↔
      ∀ y : Y, Filter.Tendsto (fun n ↦ f n y) Filter.atTop (nhds 0) := by
  refine ⟨fun hf y ↦ ?_, fun h ↦ tendsto_iff_forall_eval_tendsto_topDualPairing.mpr h⟩
  change Filter.Tendsto (fun n ↦ StrongDual.toWeakDual (f n) y)
    Filter.atTop (nhds ((0 : WeakDual ℝ Y) y))
  exact ((WeakDual.eval_continuous y).tendsto 0).comp hf

/-! ### Section 5: Examples 4 & 5 (`c₀ → ℓ^∞` Embedding and `I_{ℓ²}`) -/

section Examples4And5

/-- Canonical continuous linear embedding `C₀(ℕ, ℝ) →L[ℝ] lp (fun _ : ℕ ↦ ℝ) ∞`. -/
noncomputable def c0ToLpInftyCLM : C₀(ℕ, ℝ) →L[ℝ] lp (fun _ : ℕ ↦ ℝ) ∞ :=
  (ZeroAtInftyContinuousMap.toLpInfty ℝ).toContinuousLinearMap

@[simp]
lemma c0ToLpInftyCLM_apply (f : C₀(ℕ, ℝ)) (k : ℕ) : c0ToLpInftyCLM f k = f k :=
  ZeroAtInftyContinuousMap.toLpInfty_apply (𝕜 := ℝ) f k

lemma c0ToLpInftyCLM_single (k : ℕ) (a : ℝ) :
    c0ToLpInftyCLM (ZeroAtInftyContinuousMap.single k a) =
      lp.single (E := fun _ : ℕ ↦ ℝ) ∞ k a := by
  ext j; by_cases h : j = k <;> simp [h]

private lemma tendsto_sum_single_zeroAtInfty_nat (f : C₀(ℕ, ℝ)) :
    Filter.Tendsto (fun K : ℕ ↦ ∑ k ∈ Finset.range K, ZeroAtInftyContinuousMap.single k (f k))
      Filter.atTop (nhds f) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hf_atTop : Filter.Tendsto (fun k : ℕ ↦ f k) Filter.atTop (nhds 0) := by
    rw [← Nat.cofinite_eq_atTop]; exact f.tendsto_cofinite
  obtain ⟨K₀, hK₀⟩ := Metric.tendsto_atTop.mp hf_atTop (ε / 2) (half_pos hε)
  refine ⟨K₀, fun K hK ↦ ?_⟩
  rw [dist_eq_norm]
  refine ((ZeroAtInftyContinuousMap.norm_le (half_pos hε).le).mpr fun j ↦ ?_).trans_lt
    (half_lt_self hε)
  rw [FunLike.coe_sub, Pi.sub_apply, ZeroAtInftyContinuousMap.sum_single_apply]
  by_cases hj : j < K
  · simp [hj, (half_pos hε).le]
  · have hj' : j ∉ Finset.range K := by simpa [Finset.mem_range] using hj
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj', zero_sub, norm_neg, Real.norm_eq_abs]
    have h1 := hK₀ j (hK.trans (not_lt.mp hj))
    rw [Real.dist_eq, sub_zero] at h1
    exact h1.le

/-- **Example 4**: the embedding `c₀ → ℓ^∞` is a limited operator
(by Phillips's lemma). -/
theorem isLimitedOperator_c0ToLpInftyCLM : IsLimitedOperator c0ToLpInftyCLM := by
  rw [isLimitedOperator_iff, isLimitedSet_iff]
  refine ⟨c0ToLpInftyCLM.lipschitzWith.isBounded_image Metric.isBounded_closedBall,
    fun φ hφ ↦ tendstoUniformlyZeroOn_iff.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (phillips_lemma hφ) ε hε
  refine ⟨N, ?_⟩
  rintro n hn _ ⟨f, hf, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hf
  have hsum_lt : (∑' k : ℕ, |φ n (lp.single (E := fun _ : ℕ ↦ ℝ) ∞ k 1)|) < ε := by
    have h1 := hN n hn
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun _ ↦ abs_nonneg _)] at h1
  have hpart_le : ∀ K : ℕ,
      |φ n (c0ToLpInftyCLM (∑ k ∈ Finset.range K, ZeroAtInftyContinuousMap.single k (f k)))| ≤
        ∑' k : ℕ, |φ n (lp.single (E := fun _ : ℕ ↦ ℝ) ∞ k 1)| := by
    intro K
    rw [map_sum, map_sum]
    calc |∑ k ∈ Finset.range K, φ n (c0ToLpInftyCLM (ZeroAtInftyContinuousMap.single k (f k)))|
        ≤ ∑ k ∈ Finset.range K, |φ n (c0ToLpInftyCLM (ZeroAtInftyContinuousMap.single k (f k)))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k ∈ Finset.range K, |f k| * |φ n (lp.single (E := fun _ : ℕ ↦ ℝ) ∞ k 1)| := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hsingle : lp.single (E := fun _ : ℕ ↦ ℝ) ∞ k (f k) =
              f k • lp.single (E := fun _ : ℕ ↦ ℝ) ∞ k 1 := by
            ext j; by_cases h : j = k <;> simp [h]
          rw [c0ToLpInftyCLM_single, hsingle, map_smul, smul_eq_mul, abs_mul]
      _ ≤ ∑ k ∈ Finset.range K, 1 * |φ n (lp.single (E := fun _ : ℕ ↦ ℝ) ∞ k 1)| :=
          Finset.sum_le_sum fun k _ ↦
            mul_le_mul_of_nonneg_right
              ((ZeroAtInftyContinuousMap.norm_coe_le_norm f k).trans hf) (abs_nonneg _)
      _ = ∑ k ∈ Finset.range K, |φ n (lp.single (E := fun _ : ℕ ↦ ℝ) ∞ k 1)| := by simp
      _ ≤ ∑' k : ℕ, |φ n (lp.single (E := fun _ : ℕ ↦ ℝ) ∞ k 1)| :=
          (summable_abs_apply_single (φ n)).sum_le_tsum (Finset.range K) fun _ _ ↦ abs_nonneg _
  have ht : Filter.Tendsto
      (fun K : ℕ ↦
        |φ n (c0ToLpInftyCLM (∑ k ∈ Finset.range K, ZeroAtInftyContinuousMap.single k (f k)))|)
      Filter.atTop (nhds |φ n (c0ToLpInftyCLM f)|) :=
    (((φ n).comp c0ToLpInftyCLM).continuous.tendsto f).norm.comp
      (tendsto_sum_single_zeroAtInfty_nat f)
  exact (le_of_tendsto' ht hpart_le).trans_lt hsum_lt

/-- **Example 4**: the embedding `c₀ → ℓ^∞` is not d-compact. -/
theorem not_isDCompact_c0ToLpInftyCLM : ¬ IsDCompact c0ToLpInftyCLM := by
  intro hdc
  let D : Set C₀(ℕ, ℝ) := Set.range fun n : ℕ ↦ ZeroAtInftyContinuousMap.single n (1 : ℝ)
  have hcomp : IsCompact (_root_.closure (c0ToLpInftyCLM '' D)) :=
    (isDCompact_iff.mp hdc) D isDisjointBounded_range_c0_single
  obtain ⟨_, _, φ, hφ, hlim⟩ := hcomp.isSeqCompact fun n ↦
    subset_closure (mem_image_of_mem c0ToLpInftyCLM (mem_range_self n))
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hlim.cauchySeq 1 zero_lt_one
  have hlt := hN N le_rfl (N + 1) (Nat.le_succ N)
  rw [Function.comp_apply, Function.comp_apply, dist_eq_norm,
    c0ToLpInftyCLM_single, c0ToLpInftyCLM_single] at hlt
  have hne : φ N ≠ φ (N + 1) := hφ.injective.ne (Nat.ne_of_lt (Nat.lt_succ_self N))
  have hge : (1 : ℝ) ≤ ‖lp.single (E := fun _ : ℕ ↦ ℝ) ∞ (φ N) 1 -
      lp.single (E := fun _ : ℕ ↦ ℝ) ∞ (φ (N + 1)) 1‖ := by
    have h1 := lp.norm_apply_le_norm ENNReal.top_ne_zero
      (lp.single (E := fun _ : ℕ ↦ ℝ) ∞ (φ N) 1 -
        lp.single (E := fun _ : ℕ ↦ ℝ) ∞ (φ (N + 1)) 1) (φ N)
    simpa [hne] using h1
  linarith

/-- **Example 5**: `I_{ℓ²}` is weakly compact (since `ℓ²` is reflexive). -/
theorem isWeaklyCompact_id_lp_two :
    (ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 2)).IsWeaklyCompact :=
  ContinuousLinearMap.isWeaklyCompact_id_iff.mpr
    (lp.surjective_inclusionInDoubleDual (p := 2) (by norm_num) ENNReal.coe_ne_top)

/-- **Example 5**: `I_{ℓ²}` is not d-limited. -/
theorem not_isDLimited_id_lp_two :
    ¬ IsDLimited (ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) := by
  intro hid
  let D : Set (lp (fun _ : ℕ ↦ ℝ) 2) :=
    Set.range fun n : ℕ ↦ lp.single (E := fun _ : ℕ ↦ ℝ) 2 n 1
  have hD : IsDisjointBounded D := isDisjointBounded_range_lp_single 2 Function.injective_id
  let J := lp.dualEquiv ℝ ℕ 2 2 (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
  let f : ℕ → StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2) :=
    fun n ↦ J (lp.single (E := fun _ : ℕ ↦ ℝ) 2 n 1)
  have hf_apply : ∀ (n : ℕ) (x : lp (fun _ : ℕ ↦ ℝ) 2), f n x = x n := fun n x ↦ by
    dsimp [f, J]
    rw [lp.dualEquiv_apply (p := 2) (q := 2), tsum_eq_single n]
    · simp
    · intro k hkn; simp [hkn]
  have hf_ws : Filter.Tendsto (fun n ↦ StrongDual.toWeakDual (f n)) Filter.atTop (nhds 0) :=
    tendsto_toWeakDual_zero_iff.mpr fun x ↦ by
      simp_rw [hf_apply]
      have hsum : Summable fun n : ℕ ↦ ‖x n‖ ^ (2 : ℝ≥0∞).toReal :=
        (lp.memℓp x).summable (by norm_num)
      have hpow0 : Filter.Tendsto (fun n : ℕ ↦ |x n| ^ (2 : ℝ)) Filter.atTop (nhds 0) := by
        rw [← Nat.cofinite_eq_atTop]
        simpa using hsum.tendsto_cofinite_zero
      have habs0 : Filter.Tendsto (fun n : ℕ ↦ |x n|) Filter.atTop (nhds 0) := by
        simpa [Function.comp_def, Real.sqrt_sq_eq_abs] using
          (Real.continuous_sqrt.tendsto 0).comp hpow0
      rw [tendsto_zero_iff_norm_tendsto_zero]
      simpa only [Real.norm_eq_abs] using habs0
  obtain ⟨N, hN⟩ := tendstoUniformlyZeroOn_iff.mp
    ((isLimitedSet_iff.mp ((isDLimited_iff.mp hid) D hD)).2 f hf_ws) (1 / 2 : ℝ) (by norm_num)
  have hval := hN N le_rfl (ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 2)
    (lp.single (E := fun _ : ℕ ↦ ℝ) 2 N 1)) (mem_image_of_mem _ (mem_range_self N))
  rw [ContinuousLinearMap.id_apply, hf_apply, lp.single_apply_self, Real.norm_eq_abs,
    abs_one] at hval
  linarith

end Examples4And5

/-! ### Section 6: Examples 7 & 8 (`S, T : ℓ¹ → c`) and Property `(d)` Failure on `c` -/

section Examples7And8AndPropertyD

private lemma summable_tail_lp_one (x : lp (fun _ : ℕ ↦ ℝ) 1) (k : ℕ) :
    Summable fun i : ℕ ↦ if k ≤ i then x i else 0 :=
  Summable.of_norm_bounded x.2.summable_of_one.norm fun i ↦ by
    dsimp only; split_ifs <;> simp

private lemma tendsto_tail_lp_one (x : lp (fun _ : ℕ ↦ ℝ) 1) :
    Filter.Tendsto (fun k : ℕ ↦ ∑' i : ℕ, if k ≤ i then x i else 0) Filter.atTop (nhds 0) := by
  have hsum := x.2.summable_of_one
  have heq : ∀ k : ℕ, (∑' i : ℕ, if k ≤ i then x i else 0) =
      (∑' i : ℕ, x i) - ∑ i ∈ Finset.range k, x i := fun k ↦ by
    have hfin_sum : Summable fun i : ℕ ↦ if i < k then x i else 0 :=
      summable_of_ne_finset_zero (s := Finset.range k) fun i hi ↦ by
        simp [Finset.mem_range.not.mp hi]
    have hfin_eq : (∑' i : ℕ, if i < k then x i else 0) = ∑ i ∈ Finset.range k, x i := by
      rw [tsum_eq_sum (s := Finset.range k)]
      · exact Finset.sum_congr rfl fun i hi ↦ by simp [Finset.mem_range.mp hi]
      · intro i hi; simp [Finset.mem_range.not.mp hi]
    have htot : (∑' i : ℕ, if k ≤ i then x i else 0) +
        (∑' i : ℕ, if i < k then x i else 0) = ∑' i : ℕ, x i := by
      rw [← (summable_tail_lp_one x k).tsum_add hfin_sum]
      refine tsum_congr fun i ↦ ?_
      by_cases hki : k ≤ i
      · simp [hki, not_lt.mpr hki]
      · simp [hki, lt_of_not_ge hki]
    linarith
  simp_rw [heq]
  have ht : Filter.Tendsto (fun k : ℕ ↦ (∑' i : ℕ, x i) - ∑ i ∈ Finset.range k, x i)
      Filter.atTop (nhds ((∑' i : ℕ, x i) - ∑' i : ℕ, x i)) :=
    (tendsto_const_nhds (x := ∑' i : ℕ, x i)).sub hsum.hasSum.tendsto_sum_nat
  simpa using ht

private lemma abs_tsum_tail_lp_one_le (x : lp (fun _ : ℕ ↦ ℝ) 1) (k : ℕ) :
    |∑' i : ℕ, if k ≤ i then x i else 0| ≤ ‖x‖ := by
  calc |∑' i : ℕ, if k ≤ i then x i else 0|
      ≤ ∑' i : ℕ, |if k ≤ i then x i else 0| :=
        norm_tsum_le_tsum_norm (summable_tail_lp_one x k).norm
    _ ≤ ∑' i : ℕ, |x i| :=
        (summable_tail_lp_one x k).norm.tsum_le_tsum
          (fun i ↦ by split_ifs <;> simp) x.2.summable_of_one.norm
    _ = ‖x‖ := by
        rw [lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)]
        simp

private noncomputable def dominationCounterexampleSLM :
    lp (fun _ : ℕ ↦ ℝ) 1 →ₗ[ℝ] SequenceSpace.ConvergentSeq ℝ where
  toFun x :=
    ⟨⟨fun k ↦ ∑' i : ℕ, if k ≤ i then x i else 0,
      memℓp_infty ⟨‖x‖, by
        rintro _ ⟨k, rfl⟩
        simpa only [Real.norm_eq_abs] using abs_tsum_tail_lp_one_le x k⟩⟩,
      (SequenceSpace.mem_convergentSeq_iff ℝ _).mpr <|
        (SequenceSpace.memConvergentSeq_def _).mpr ⟨0, tendsto_tail_lp_one x⟩⟩
  map_add' x y := Subtype.ext (lp.ext (funext fun k ↦ by
    change (∑' i : ℕ, if k ≤ i then (x + y) i else 0) =
      (∑' i : ℕ, if k ≤ i then x i else 0) + (∑' i : ℕ, if k ≤ i then y i else 0)
    rw [← (summable_tail_lp_one x k).tsum_add (summable_tail_lp_one y k)]
    refine tsum_congr fun i ↦ ?_
    rw [lp.coeFn_add, Pi.add_apply]; split_ifs <;> simp))
  map_smul' c x := Subtype.ext (lp.ext (funext fun k ↦ by
    change (∑' i : ℕ, if k ≤ i then (c • x) i else 0) =
      c * (∑' i : ℕ, if k ≤ i then x i else 0)
    rw [← smul_eq_mul, ← (summable_tail_lp_one x k).tsum_const_smul c]
    refine tsum_congr fun i ↦ ?_
    rw [lp.coeFn_smul, Pi.smul_apply]; split_ifs <;> simp))

/-- The operator `S : ℓ¹ → c` from Example 7, given by
`(Sx)_k = ∑_{i=k}^∞ x_i`. -/
noncomputable def dominationCounterexampleS :
    lp (fun _ : ℕ ↦ ℝ) 1 →L[ℝ] SequenceSpace.ConvergentSeq ℝ :=
  dominationCounterexampleSLM.mkContinuous 1 fun x ↦ by
    rw [one_mul]
    refine lp.norm_le_of_forall_le (norm_nonneg x) fun k ↦ ?_
    change |∑' i : ℕ, if k ≤ i then x i else 0| ≤ ‖x‖
    exact abs_tsum_tail_lp_one_le x k

lemma dominationCounterexampleS_apply (x : lp (fun _ : ℕ ↦ ℝ) 1) (k : ℕ) :
    ((dominationCounterexampleS x : SequenceSpace.ConvergentSeq ℝ) : lp (fun _ : ℕ ↦ ℝ) ∞) k =
      ∑' i : ℕ, if k ≤ i then x i else 0 := by
  rw [dominationCounterexampleS, LinearMap.mkContinuous_apply]
  rfl

lemma dominationCounterexampleS_single (n k : ℕ) :
    ((dominationCounterexampleS (lp.single (E := fun _ : ℕ ↦ ℝ) 1 n 1) :
      SequenceSpace.ConvergentSeq ℝ) : lp (fun _ : ℕ ↦ ℝ) ∞) k =
      if k ≤ n then 1 else 0 := by
  rw [dominationCounterexampleS_apply, tsum_eq_single n]
  · simp
  · intro i hin; simp [hin]

/-- The rank-one majorant operator `T : ℓ¹ → c` from Example 7, given by
`Tx = (∑_{i=0}^∞ x_i) • e`. -/
noncomputable def dominationCounterexampleT :
    lp (fun _ : ℕ ↦ ℝ) 1 →L[ℝ] SequenceSpace.ConvergentSeq ℝ :=
  (ContinuousLinearMap.toSpanSingleton ℝ (SequenceSpace.cConstOne ℝ)).comp
    (lp.tsumCLM (α := ℕ) (𝕜 := ℝ) (E := ℝ))

lemma dominationCounterexampleT_apply (x : lp (fun _ : ℕ ↦ ℝ) 1) (k : ℕ) :
    ((dominationCounterexampleT x : SequenceSpace.ConvergentSeq ℝ) : lp (fun _ : ℕ ↦ ℝ) ∞) k =
      ∑' i : ℕ, x i := by
  simp [dominationCounterexampleT]

theorem isPositiveOperator_dominationCounterexampleS :
    IsPositiveOperator dominationCounterexampleS := by
  rw [isPositiveOperator_iff]
  intro x hx k
  change (0 : ℝ) ≤
    ((dominationCounterexampleS x : SequenceSpace.ConvergentSeq ℝ) : lp (fun _ : ℕ ↦ ℝ) ∞) k
  rw [dominationCounterexampleS_apply]
  refine tsum_nonneg fun i ↦ ?_
  split_ifs
  · exact hx i
  · exact le_rfl

theorem isPositiveOperator_dominationCounterexampleT :
    IsPositiveOperator dominationCounterexampleT := by
  rw [isPositiveOperator_iff]
  intro x hx k
  change (0 : ℝ) ≤
    ((dominationCounterexampleT x : SequenceSpace.ConvergentSeq ℝ) : lp (fun _ : ℕ ↦ ℝ) ∞) k
  rw [dominationCounterexampleT_apply]
  exact tsum_nonneg fun i ↦ hx i

theorem operatorLe_dominationCounterexampleS_T :
    OperatorLe dominationCounterexampleS dominationCounterexampleT := by
  rw [operatorLe_iff]
  intro x hx k
  change ((dominationCounterexampleS x : SequenceSpace.ConvergentSeq ℝ) : lp (fun _ : ℕ ↦ ℝ) ∞) k ≤
    ((dominationCounterexampleT x : SequenceSpace.ConvergentSeq ℝ) : lp (fun _ : ℕ ↦ ℝ) ∞) k
  rw [dominationCounterexampleS_apply, dominationCounterexampleT_apply]
  refine (summable_tail_lp_one x k).tsum_le_tsum (fun i ↦ ?_) x.2.summable_of_one
  split_ifs
  · exact le_rfl
  · exact hx i

theorem isCompactOperator_dominationCounterexampleT :
    IsCompactOperator dominationCounterexampleT := by
  change IsCompactOperator dominationCounterexampleT.toLinearMap
  rw [isCompactOperator_iff_isCompact_closure_image_closedBall
    dominationCounterexampleT.toLinearMap zero_lt_one]
  let R := ‖dominationCounterexampleT‖
  have hsub : dominationCounterexampleT.toLinearMap '' Metric.closedBall 0 1 ⊆
      (fun r : ℝ ↦ r • SequenceSpace.cConstOne ℝ) '' Metric.closedBall 0 R := by
    rintro _ ⟨x, hx, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    refine ⟨lp.tsumCLM (α := ℕ) (𝕜 := ℝ) (E := ℝ) x, ?_, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hnorm : ‖dominationCounterexampleT x‖ =
        ‖lp.tsumCLM (α := ℕ) (𝕜 := ℝ) (E := ℝ) x‖ := by
      dsimp [dominationCounterexampleT]
      rw [norm_smul, SequenceSpace.norm_coe_cConstOne, mul_one, Real.norm_eq_abs]
    rw [← hnorm]
    exact (dominationCounterexampleT.le_opNorm x).trans
      ((mul_le_mul_of_nonneg_left hx (norm_nonneg _)).trans_eq (mul_one _))
  have hcomp : IsCompact ((fun r : ℝ ↦ r • SequenceSpace.cConstOne ℝ) '' Metric.closedBall 0 R) :=
    (isCompact_closedBall (0 : ℝ) R).image (continuous_id.smul continuous_const)
  exact hcomp.of_isClosed_subset isClosed_closure (closure_minimal hsub hcomp.isClosed)

/-- **Example 7**: `S` is not d-weakly compact, although `0 ≤ S ≤ T` with
`T` compact (rank one). -/
theorem not_isDWeaklyCompact_dominationCounterexampleS :
    ¬ IsDWeaklyCompact dominationCounterexampleS := by
  intro hdw
  let D : Set (lp (fun _ : ℕ ↦ ℝ) 1) :=
    Set.range fun n : ℕ ↦ lp.single (E := fun _ : ℕ ↦ ℝ) 1 n 1
  have hD : IsDisjointBounded D := isDisjointBounded_range_lp_single 1 Function.injective_id
  let K : Set (WeakSpace ℝ (SequenceSpace.ConvergentSeq ℝ)) :=
    _root_.closure (toWeakSpace ℝ (SequenceSpace.ConvergentSeq ℝ) ''
      (dominationCounterexampleS '' D))
  have hK : IsCompact K := (isDWeaklyCompact_iff.mp hdw) D hD
  let y : ℕ → SequenceSpace.ConvergentSeq ℝ :=
    fun n ↦ dominationCounterexampleS (lp.single (E := fun _ : ℕ ↦ ℝ) 1 n 1)
  let F : ℕ → Set (WeakSpace ℝ (SequenceSpace.ConvergentSeq ℝ)) :=
    fun N ↦ _root_.closure {w | ∃ n ≥ N, w = toWeakSpace ℝ (SequenceSpace.ConvergentSeq ℝ) (y n)}
  have hF_sub_K : ∀ N, F N ⊆ K := fun N ↦ closure_mono <| by
    rintro _ ⟨n, _, rfl⟩
    exact mem_image_of_mem _ (mem_image_of_mem _ (mem_range_self n))
  have hF_ne : ∀ N, (F N).Nonempty := fun N ↦
    ⟨toWeakSpace ℝ (SequenceSpace.ConvergentSeq ℝ) (y N), subset_closure ⟨N, le_rfl, rfl⟩⟩
  have hF_anti : ∀ N, F (N + 1) ⊆ F N := fun N ↦ closure_mono <| by
    rintro _ ⟨k, hk, rfl⟩
    exact ⟨k, (Nat.le_succ N).trans hk, rfl⟩
  have hF_comp0 : IsCompact (F 0) :=
    hK.of_isClosed_subset isClosed_closure (hF_sub_K 0)
  obtain ⟨w₀, hw₀⟩ := hF_comp0.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed F
    hF_anti hF_ne (fun _ ↦ isClosed_closure)
  let z₀ : SequenceSpace.ConvergentSeq ℝ := (toWeakSpace ℝ (SequenceSpace.ConvergentSeq ℝ)).symm w₀
  have hmem_F : ∀ N : ℕ, toWeakSpace ℝ (SequenceSpace.ConvergentSeq ℝ) z₀ ∈ F N := fun N ↦ by
    simpa [z₀] using Set.mem_iInter.mp hw₀ N
  have hz₀_one : ∀ k : ℕ, (z₀ : lp (fun _ : ℕ ↦ ℝ) ∞) k = 1 := by
    intro k
    let evk : StrongDual ℝ (SequenceSpace.ConvergentSeq ℝ) :=
      LinearMap.mkContinuous
        { toFun x := (x : lp (fun _ : ℕ ↦ ℝ) ∞) k
          map_add' _ _ := rfl
          map_smul' _ _ := rfl }
        1
        fun x ↦ by
          rw [one_mul]
          exact lp.norm_apply_le_norm ENNReal.top_ne_zero (x : lp (fun _ : ℕ ↦ ℝ) ∞) k
    have hevk_cont : Continuous fun w : WeakSpace ℝ (SequenceSpace.ConvergentSeq ℝ) ↦
        evk ((toWeakSpace ℝ (SequenceSpace.ConvergentSeq ℝ)).symm w) :=
      WeakBilin.eval_continuous (topDualPairing ℝ (SequenceSpace.ConvergentSeq ℝ)).flip evk
    have himg := image_closure_subset_closure_image hevk_cont (mem_image_of_mem _ (hmem_F k))
    have hsub1 : ((fun w : WeakSpace ℝ (SequenceSpace.ConvergentSeq ℝ) ↦
        evk ((toWeakSpace ℝ (SequenceSpace.ConvergentSeq ℝ)).symm w)) ''
        {w | ∃ n ≥ k, w = toWeakSpace ℝ (SequenceSpace.ConvergentSeq ℝ) (y n)}) ⊆ {1} := by
      rintro _ ⟨_, ⟨n, hn, rfl⟩, rfl⟩
      simp only [LinearEquiv.symm_apply_apply, Set.mem_singleton_iff]
      change ((y n : SequenceSpace.ConvergentSeq ℝ) : lp (fun _ : ℕ ↦ ℝ) ∞) k = 1
      rw [dominationCounterexampleS_single, ite_eq_left_iff.mpr fun h ↦ absurd hn h]
    have hres := closure_mono hsub1 himg
    simp only [LinearEquiv.symm_apply_apply, closure_singleton, Set.mem_singleton_iff] at hres
    exact hres
  have hz₀_lim0 : SequenceSpace.cLimCLM ℝ z₀ = 0 := by
    have hlim_cont : Continuous fun w : WeakSpace ℝ (SequenceSpace.ConvergentSeq ℝ) ↦
        (SequenceSpace.cLimCLM ℝ) ((toWeakSpace ℝ (SequenceSpace.ConvergentSeq ℝ)).symm w) :=
      WeakBilin.eval_continuous (topDualPairing ℝ (SequenceSpace.ConvergentSeq ℝ)).flip
        (SequenceSpace.cLimCLM ℝ)
    have himg := image_closure_subset_closure_image hlim_cont (mem_image_of_mem _ (hmem_F 0))
    have hsub0 : ((fun w : WeakSpace ℝ (SequenceSpace.ConvergentSeq ℝ) ↦
        (SequenceSpace.cLimCLM ℝ) ((toWeakSpace ℝ (SequenceSpace.ConvergentSeq ℝ)).symm w)) ''
        {w | ∃ n ≥ 0, w = toWeakSpace ℝ (SequenceSpace.ConvergentSeq ℝ) (y n)}) ⊆ {0} := by
      rintro _ ⟨_, ⟨n, _, rfl⟩, rfl⟩
      simp only [LinearEquiv.symm_apply_apply, Set.mem_singleton_iff]
      refine SequenceSpace.cLimCLM_eq_of_tendsto ℝ (tendsto_const_nhds.congr' ?_)
      filter_upwards [eventually_gt_atTop n] with k hk
      simp [y, dominationCounterexampleS_single, not_le.mpr hk]
    simpa using closure_mono hsub0 himg
  have hz₀_eq_one : z₀ = SequenceSpace.cConstOne ℝ :=
    Subtype.ext (lp.ext (funext fun k ↦ (hz₀_one k).trans (SequenceSpace.cConstOne_apply ℝ k).symm))
  rw [hz₀_eq_one, SequenceSpace.cLimCLM_cConstOne] at hz₀_lim0
  exact one_ne_zero hz₀_lim0

/-- **Example 8**: `S : ℓ¹ → c` is an Andrews operator (since bounded
subsets of `c` are Dunford–Pettis sets). -/
theorem isAndrewsOperator_dominationCounterexampleS :
    IsAndrewsOperator dominationCounterexampleS := by
  rw [isAndrewsOperator_iff]
  exact isDunfordPettisSet_of_isBounded_convergentSeq
    (dominationCounterexampleS.lipschitzWith.isBounded_image Metric.isBounded_closedBall)

private noncomputable def convergentSeqEvalCLM (k : ℕ) :
    StrongDual ℝ (SequenceSpace.ConvergentSeq ℝ) :=
  LinearMap.mkContinuous
    { toFun x := (x : lp (fun _ : ℕ ↦ ℝ) ∞) k
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
    1
    fun x ↦ by
      rw [one_mul]
      exact lp.norm_apply_le_norm ENNReal.top_ne_zero (x : lp (fun _ : ℕ ↦ ℝ) ∞) k

@[simp]
private lemma convergentSeqEvalCLM_apply (k : ℕ) (x : SequenceSpace.ConvergentSeq ℝ) :
    convergentSeqEvalCLM k x = (x : lp (fun _ : ℕ ↦ ℝ) ∞) k := rfl

/-- **Example 8**: `S : ℓ¹ → c` is not d-limited, witnessing that
domination by a rank-one operator does not preserve d-limitedness. -/
theorem not_isDLimited_dominationCounterexampleS :
    ¬ IsDLimited dominationCounterexampleS := by
  intro hdl
  let D : Set (lp (fun _ : ℕ ↦ ℝ) 1) :=
    Set.range fun n : ℕ ↦ lp.single (E := fun _ : ℕ ↦ ℝ) 1 (2 * n) 1
  have hD : IsDisjointBounded D :=
    isDisjointBounded_range_lp_single 1 fun _ _ h ↦ by omega
  let f : ℕ → StrongDual ℝ (SequenceSpace.ConvergentSeq ℝ) :=
    fun n ↦ convergentSeqEvalCLM (2 * n + 1) - convergentSeqEvalCLM (2 * n)
  have hf_ws : Filter.Tendsto (fun n ↦ StrongDual.toWeakDual (f n)) Filter.atTop (nhds 0) :=
    tendsto_toWeakDual_zero_iff.mpr fun x ↦ by
      have hx := SequenceSpace.tendsto_cLimCLM ℝ x
      have h1 : Filter.Tendsto (fun n : ℕ ↦ (x : lp (fun _ : ℕ ↦ ℝ) ∞) (2 * n + 1)) Filter.atTop
          (nhds (SequenceSpace.cLimCLM ℝ x)) :=
        hx.comp (strictMono_nat_of_lt_succ fun n ↦ by omega).tendsto_atTop
      have h2 : Filter.Tendsto (fun n : ℕ ↦ (x : lp (fun _ : ℕ ↦ ℝ) ∞) (2 * n)) Filter.atTop
          (nhds (SequenceSpace.cLimCLM ℝ x)) :=
        hx.comp (strictMono_nat_of_lt_succ fun n ↦ by omega).tendsto_atTop
      simpa [f] using h1.sub h2
  obtain ⟨N, hN⟩ := tendstoUniformlyZeroOn_iff.mp
    ((isLimitedSet_iff.mp ((isDLimited_iff.mp hdl) D hD)).2 f hf_ws) (1 / 2 : ℝ) (by norm_num)
  have hval := hN N le_rfl (dominationCounterexampleS (lp.single (E := fun _ : ℕ ↦ ℝ) 1 (2 * N) 1))
    (mem_image_of_mem _ (mem_range_self N))
  have hnot_le : ¬ 2 * N + 1 ≤ 2 * N := by omega
  simp [f, dominationCounterexampleS_single, hnot_le] at hval
  linarith

private lemma disjoint_orderedDual_convergentSeqEval {k m : ℕ} (hkm : k ≠ m) :
    VectorLattice.Disjoint
      (OrderedDual.toOrderedDual (convergentSeqEvalCLM k))
      (OrderedDual.toOrderedDual (convergentSeqEvalCLM m)) := by
  let φk := OrderedDual.toOrderedDual (convergentSeqEvalCLM k)
  let φm := OrderedDual.toOrderedDual (convergentSeqEvalCLM m)
  have hφk0 : 0 ≤ φk := OrderedDual.nonneg_iff.mpr fun x hx ↦ hx k
  have hφm0 : 0 ≤ φm := OrderedDual.nonneg_iff.mpr fun x hx ↦ hx m
  rw [VectorLattice.disjoint_iff_of_nonneg hφk0 hφm0]
  refine le_antisymm (OrderedDual.le_iff.mpr fun x hx ↦ ?_) (le_inf hφk0 hφm0)
  rw [map_zero]
  change (OrderedDual.ofOrderedDual (φk ⊓ φm)) x ≤ (0 : ℝ)
  let ek : SequenceSpace.ConvergentSeq ℝ :=
    SequenceSpace.cSingle ℝ k ((x : lp (fun _ : ℕ ↦ ℝ) ∞) k)
  let x' : SequenceSpace.ConvergentSeq ℝ := x - ek
  have hx'0 : 0 ≤ x' := fun j ↦ by
    change (0 : ℝ) ≤ (x : lp (fun _ : ℕ ↦ ℝ) ∞) j - (ek : lp (fun _ : ℕ ↦ ℝ) ∞) j
    by_cases hjk : j = k
    · subst hjk
      have heq : (ek : lp (fun _ : ℕ ↦ ℝ) ∞) j = (x : lp (fun _ : ℕ ↦ ℝ) ∞) j := by
        dsimp [ek]; rw [SequenceSpace.cSingle_apply, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      rw [heq, sub_self]
    · have heq : (ek : lp (fun _ : ℕ ↦ ℝ) ∞) j = 0 := by
        dsimp [ek]; rw [SequenceSpace.cSingle_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hjk]
      rw [heq, sub_zero]
      exact hx j
  have hek0 : 0 ≤ ek := fun j ↦ by
    change (0 : ℝ) ≤ (ek : lp (fun _ : ℕ ↦ ℝ) ∞) j
    by_cases hjk : j = k
    · subst hjk
      dsimp [ek]; rw [SequenceSpace.cSingle_apply, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      exact hx j
    · dsimp [ek]; rw [SequenceSpace.cSingle_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hjk]
  have hsplit : x = x' + ek := by dsimp [x']; abel
  have h1 : OrderedDual.ofOrderedDual (φk ⊓ φm) x' ≤ 0 := by
    have hle := OrderedDual.le_iff.mp (inf_le_left (a := φk) (b := φm)) x' hx'0
    have hφk_x' : OrderedDual.ofOrderedDual φk x' = 0 := by
      change (x' : lp (fun _ : ℕ ↦ ℝ) ∞) k = 0
      simp [x', ek]
    linarith
  have h2 : OrderedDual.ofOrderedDual (φk ⊓ φm) ek ≤ 0 := by
    have hle := OrderedDual.le_iff.mp (inf_le_right (a := φk) (b := φm)) ek hek0
    have hφm_ek : OrderedDual.ofOrderedDual φm ek = 0 := by
      change (ek : lp (fun _ : ℕ ↦ ℝ) ∞) m = 0
      simp [ek, hkm.symm]
    linarith
  rw [hsplit, map_add]
  linarith

private lemma abs_orderedDual_of_nonneg {φ : OrderedDual (SequenceSpace.ConvergentSeq ℝ)}
    (hφ : 0 ≤ φ) : |φ| = φ :=
  sup_eq_left.mpr ((neg_nonpos.mpr hφ).trans hφ)

/-- **Section 4.3 Property `(d)` counterexample on `c`**: `SequenceSpace.ConvergentSeq ℝ` fails
property `(d)`, as witnessed by the disjoint weak*-null sequence `(e_{2n+1} - e_{2n})` in
`OrderedDual (SequenceSpace.ConvergentSeq ℝ)`, whose moduli satisfy
`|e_{2n+1} - e_{2n}|(cConstOne ℝ) = 2` for all `n`. -/
theorem not_hasPropertyD_convergentSeq :
    ¬ HasPropertyD (SequenceSpace.ConvergentSeq ℝ) := by
  intro hpropD
  let e : ℕ → OrderedDual (SequenceSpace.ConvergentSeq ℝ) :=
    fun k ↦ OrderedDual.toOrderedDual (convergentSeqEvalCLM k)
  let f : ℕ → OrderedDual (SequenceSpace.ConvergentSeq ℝ) := fun n ↦ e (2 * n + 1) - e (2 * n)
  have he0 : ∀ k : ℕ, 0 ≤ e k := fun k ↦ OrderedDual.nonneg_iff.mpr fun x hx ↦ hx k
  have hf_abs : ∀ n : ℕ, |f n| = e (2 * n + 1) + e (2 * n) := fun n ↦ by
    have hdisj : VectorLattice.Disjoint (e (2 * n + 1)) (e (2 * n)) :=
      disjoint_orderedDual_convergentSeqEval (by omega)
    dsimp [f]
    rw [VectorLattice.abs_sub_eq_of_disjoint hdisj,
      abs_orderedDual_of_nonneg (he0 (2 * n + 1)), abs_orderedDual_of_nonneg (he0 (2 * n))]
  have he_sum_nonneg : ∀ k₁ k₂ : ℕ, 0 ≤ e k₁ + e k₂ := fun k₁ k₂ ↦
    OrderedDual.nonneg_iff.mpr fun x hx ↦ by
      rw [map_add]
      exact add_nonneg (hx k₁) (hx k₂)
  have hf_disj : IsDisjointSeq f := isDisjointSeq_iff.mpr fun m n hmn ↦ by
    rw [VectorLattice.disjoint_iff, hf_abs m, hf_abs n]
    refine le_antisymm ?_ (le_inf (he_sum_nonneg _ _) (he_sum_nonneg _ _))
    have h1 : VectorLattice.Disjoint (e (2 * m + 1)) (e (2 * n + 1) + e (2 * n)) :=
      VectorLattice.disjoint_add_right
        (disjoint_orderedDual_convergentSeqEval (by omega))
        (disjoint_orderedDual_convergentSeqEval (by omega))
    have h2 : VectorLattice.Disjoint (e (2 * m)) (e (2 * n + 1) + e (2 * n)) :=
      VectorLattice.disjoint_add_right
        (disjoint_orderedDual_convergentSeqEval (by omega))
        (disjoint_orderedDual_convergentSeqEval (by omega))
    have hdisj_all := VectorLattice.disjoint_add_left h1 h2
    rw [VectorLattice.disjoint_iff_of_nonneg (he_sum_nonneg _ _) (he_sum_nonneg _ _)] at hdisj_all
    exact hdisj_all.le
  have hf_ws : Filter.Tendsto (fun n ↦ StrongDual.toWeakDual (OrderedDual.ofOrderedDual (f n)))
      Filter.atTop (nhds 0) :=
    tendsto_toWeakDual_zero_iff.mpr fun x ↦ by
      have hx := SequenceSpace.tendsto_cLimCLM ℝ x
      have h1 : Filter.Tendsto (fun n : ℕ ↦ (x : lp (fun _ : ℕ ↦ ℝ) ∞) (2 * n + 1)) Filter.atTop
          (nhds (SequenceSpace.cLimCLM ℝ x)) :=
        hx.comp (strictMono_nat_of_lt_succ fun n ↦ by omega).tendsto_atTop
      have h2 : Filter.Tendsto (fun n : ℕ ↦ (x : lp (fun _ : ℕ ↦ ℝ) ∞) (2 * n)) Filter.atTop
          (nhds (SequenceSpace.cLimCLM ℝ x)) :=
        hx.comp (strictMono_nat_of_lt_succ fun n ↦ by omega).tendsto_atTop
      simpa [f, e] using h1.sub h2
  have habs_ws := (hasPropertyD_iff _).mp hpropD f hf_disj hf_ws
  have heval := (tendsto_toWeakDual_zero_iff.mp habs_ws) (SequenceSpace.cConstOne ℝ)
  have hconst : ∀ n : ℕ,
      OrderedDual.ofOrderedDual |f n| (SequenceSpace.cConstOne ℝ) = 2 := fun n ↦ by
    rw [hf_abs n, map_add, add_apply]
    change ((SequenceSpace.cConstOne ℝ : SequenceSpace.ConvergentSeq ℝ) :
      lp (fun _ : ℕ ↦ ℝ) ∞) (2 * n + 1) +
      ((SequenceSpace.cConstOne ℝ : SequenceSpace.ConvergentSeq ℝ) :
        lp (fun _ : ℕ ↦ ℝ) ∞) (2 * n) = 2
    rw [SequenceSpace.cConstOne_apply, SequenceSpace.cConstOne_apply]
    norm_num
  simp_rw [hconst] at heval
  have : (2 : ℝ) = 0 := tendsto_nhds_unique (tendsto_const_nhds (x := (2 : ℝ))) heval
  norm_num at this

end Examples7And8AndPropertyD

end Papers.arxiv_2401_08792
