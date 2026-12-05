/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleena Philip, Deepika Baweja, "A
   generalised mid summability in Banach spaces", arXiv:2405.16846,
   https://arxiv.org/abs/2405.16846. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SequenceSpace.Basic
public import PaperLib.Analysis.SequenceSpace.BKSpace
public import PaperLib.Analysis.SequenceSpace.KoetheDual
public import PaperLib.Analysis.SequenceSpace.VectorSequence
public import PaperLib.Analysis.SequenceSpace.VectorSequenceCore
public import Papers.arxiv_2405_16846.AbsMidSumming
public import Papers.arxiv_2405_16846.LimitedAndDual
public import Papers.arxiv_2405_16846.MidSeqSpace
public import Papers.arxiv_2405_16846.NormIteration
public import Papers.arxiv_2405_16846.WeakMidSumming

/-!
# Counterexamples to Unsharpened Ideal Maximality and Finite-Tuple Bounds

Formal counterexamples demonstrating why sharpened sequence-space hypotheses (`IsKoethePerfect ι`
and `HasFatouSeqProperty ι`) are necessary in Proposition 2.4, Theorem 4.3, Theorem 4.4,
Proposition 4.7, and Theorem 4.8 of Aleena Philip and Deepika Baweja, *"A generalised mid
summability in Banach spaces"* (`arXiv:2405.16846v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2405_16846.norm_unitVec_c0`,
  `Papers.arxiv_2405_16846.not_hasFatouSeqProperty_c0`,
  `Papers.arxiv_2405_16846.c0_structural_hypotheses_without_perfect_or_fatou`:
  `C₀(ℕ, 𝕜)` (`c0ToSeqLM 𝕜`) satisfies every unsharpened hypothesis (`IsBKSpace`, `IsAKSpace`,
  `IsNormalSeqSpace`, `IsMonotoneSeqNorm`, `IsKSymmetricSeqNorm`, `IsSymmetricSeqSpace`,
  `HasFinSpanSeq`, `‖unitVec n‖ = 1`, and `HasNormIterationProp`), while failing both
  `IsKoethePerfect` and `HasFatouSeqProperty`.
* `Papers.arxiv_2405_16846.c0_id_absSumming_counterexample`:
  refutes unsharpened Proposition 2.4 using `id : c₀ → c₀`.
* `Papers.arxiv_2405_16846.c0_id_weakMidSumming_counterexample`:
  refutes unsharpened Proposition 4.7 and Theorem 4.8 using `id : c₀ → c₀`.
* `Papers.arxiv_2405_16846.c0_lpInfty_absMidSumming_counterexample`:
  refutes unsharpened Theorem 4.3 and Theorem 4.4 using `id : ℓ_∞ → ℓ_∞` and Phillips's lemma.

## Source correspondence

* Section 2, Proposition 2.4 (`max of E-summing`): `c0_id_absSumming_counterexample`.
* Section 4, Theorem 4.3 and Theorem 4.4: `c0_lpInfty_absMidSumming_counterexample`.
* Section 4, Proposition 4.7 and Theorem 4.8: `c0_id_weakMidSumming_counterexample`.
-/

public section

open Filter Function SequenceSpace Topology
open scoped ENNReal ZeroAtInfty

namespace Papers.arxiv_2405_16846

section C0StructuralProperties

/-- Every standard unit coordinate vector in `C₀(ℕ, 𝕜)` has norm `1`. -/
theorem norm_unitVec_c0 {𝕜 : Type*} [RCLike 𝕜] (n : ℕ) :
    ‖(hasFinSpanSeq_c0 𝕜).unitVec n‖ = 1 := by
  refine le_antisymm ?_ ?_
  · rw [ZeroAtInftyContinuousMap.norm_le zero_le_one]
    intro k
    rw [← c0ToSeqLM_apply 𝕜, (hasFinSpanSeq_c0 𝕜).apply_unitVec n, unitSeq_apply]
    split_ifs <;> simp
  · have hge := ZeroAtInftyContinuousMap.norm_coe_le_norm ((hasFinSpanSeq_c0 𝕜).unitVec n) n
    have hn : ((hasFinSpanSeq_c0 𝕜).unitVec n : ℕ → 𝕜) n = 1 := by
      rw [← c0ToSeqLM_apply 𝕜, (hasFinSpanSeq_c0 𝕜).apply_unitVec n, unitSeq_self]
    rwa [hn, norm_one] at hge

/-- `C₀(ℕ, 𝕜)` fails the Fatou sequence property (`HasFatouSeqProperty (c0ToSeqLM 𝕜)`). -/
theorem not_hasFatouSeqProperty_c0 (𝕜 : Type*) [RCLike 𝕜] :
    ¬ HasFatouSeqProperty (c0ToSeqLM 𝕜) := by
  intro hFatou
  have hbdd : BddAbove
      (Set.range fun N : ℕ ↦
        ‖∑ k ∈ Finset.range N, (constOneSeq (𝕜 := 𝕜) k) • (hasFinSpanSeq_c0 𝕜).unitVec k‖) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨N, rfl⟩
    rw [ZeroAtInftyContinuousMap.norm_le zero_le_one]
    intro j
    rw [← c0ToSeqLM_apply 𝕜,
      (hasFinSpanSeq_c0 𝕜).apply_sum_unitVec (constOneSeq (𝕜 := 𝕜)) N j]
    split_ifs <;> simp [constOneSeq_apply]
  have hmem := hFatou.mem_range_of_bddAbove (hasFinSpanSeq_c0 𝕜) hbdd
  rw [range_c0ToSeqLM, Set.mem_ofPred_eq] at hmem
  exact not_memC0Seq_constOneSeq hmem

/-- `C₀(ℕ, 𝕜)` (`c0ToSeqLM 𝕜`) satisfies every unsharpened structural hypothesis (`IsBKSpace`,
`IsAKSpace`, `IsNormalSeqSpace`, `IsMonotoneSeqNorm`, `IsKSymmetricSeqNorm`, `IsSymmetricSeqSpace`,
`HasFinSpanSeq`, `‖unitVec n‖ = 1`, and `HasNormIterationProp`), while failing both
`IsKoethePerfect` and `HasFatouSeqProperty`. -/
theorem c0_structural_hypotheses_without_perfect_or_fatou (𝕜 : Type*) [RCLike 𝕜] :
    IsBKSpace (c0ToSeqLM 𝕜) ∧
    IsAKSpace (c0ToSeqLM 𝕜) ∧
    IsNormalSeqSpace (c0ToSeqLM 𝕜) ∧
    IsMonotoneSeqNorm (c0ToSeqLM 𝕜) ∧
    IsKSymmetricSeqNorm (c0ToSeqLM 𝕜) ∧
    IsSymmetricSeqSpace (c0ToSeqLM 𝕜) ∧
    HasFinSpanSeq (c0ToSeqLM 𝕜) ∧
    (∀ n : ℕ, ‖(hasFinSpanSeq_c0 𝕜).unitVec n‖ = 1) ∧
    HasNormIterationProp (c0ToSeqLM 𝕜) ∧
    ¬ IsKoethePerfect (c0ToSeqLM 𝕜) ∧
    ¬ HasFatouSeqProperty (c0ToSeqLM 𝕜) :=
  ⟨isBKSpace_c0 𝕜, isAKSpace_c0 𝕜, isNormalSeqSpace_c0 𝕜, isMonotoneSeqNorm_c0 𝕜,
    isKSymmetricSeqNorm_c0 𝕜, (isKSymmetricSeqNorm_c0 𝕜).isSymmetricSeqSpace,
    hasFinSpanSeq_c0 𝕜, norm_unitVec_c0, hasNormIterationProp_c0 𝕜,
    not_isKoethePerfect_c0 𝕜, not_hasFatouSeqProperty_c0 𝕜⟩

end C0StructuralProperties

section FiniteRankC0Helpers

private theorem tendsto_finset_sum_real {ι₀ α : Type*} {l : Filter α} (s : Finset ι₀)
    (f : ι₀ → α → ℝ) (g : ι₀ → ℝ) (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert a s has ih =>
    simp only [Finset.sum_insert has]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma weakSeq_c0_norm_coord_le {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (x : WeakSeqSpace (c0ToSeqLM 𝕜) X) (n : ℕ) : ‖x.toSeq n‖ ≤ ‖x‖ := by
  refine NormedSpace.norm_le_dual_bound 𝕜 _ (norm_nonneg x) fun f ↦ ?_
  calc ‖f (x.toSeq n)‖ = ‖c0ToSeqLM 𝕜 (x.evalCLM f) n‖ := by rw [WeakSeqSpace.ι_evalCLM]
    _ = ‖(x.evalCLM f) n‖ := by rw [c0ToSeqLM_apply]
    _ ≤ ‖x.evalCLM f‖ := ZeroAtInftyContinuousMap.norm_coe_le_norm (x.evalCLM f) n
    _ ≤ ‖x‖ * ‖f‖ := x.norm_eval_le f

private lemma finiteRank_maps_weakSeq_c0_to_strongSeq {𝕜 X₀ Y₀ : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X₀] [NormedSpace 𝕜 X₀]
    [NormedAddCommGroup Y₀] [NormedSpace 𝕜 Y₀]
    (R : X₀ →L[𝕜] Y₀) (hR : FiniteDimensional 𝕜 (LinearMap.range R.toLinearMap))
    (x : WeakSeqSpace (c0ToSeqLM 𝕜) X₀) :
    (fun n ↦ (‖R (x.toSeq n)‖ : 𝕜)) ∈ Set.range (c0ToSeqLM 𝕜) := by
  have : FiniteDimensional 𝕜 (LinearMap.range R.toLinearMap) := hR
  let b := Module.finBasis 𝕜 (LinearMap.range R.toLinearMap)
  let m := Module.finrank 𝕜 (LinearMap.range R.toLinearMap)
  let Rsub : X₀ →L[𝕜] LinearMap.range R.toLinearMap :=
    (R.toLinearMap.codRestrict (LinearMap.range R.toLinearMap) fun z ↦ ⟨z, rfl⟩).mkContinuous
      ‖R‖ fun z ↦ R.le_opNorm z
  let f (i : Fin m) : StrongDual 𝕜 X₀ := (b.coord i).toContinuousLinearMap.comp Rsub
  have hdecomp (z : X₀) : R z = ∑ i : Fin m, f i z • (b i : Y₀) := by
    have h1 : (⟨R z, ⟨z, rfl⟩⟩ : LinearMap.range R.toLinearMap) =
        ∑ i : Fin m, f i z • b i :=
      (b.sum_repr ⟨R z, ⟨z, rfl⟩⟩).symm
    simpa only [Submodule.coe_sum, Submodule.coe_smul] using congrArg Subtype.val h1
  have htend_i (i : Fin m) : Tendsto (fun n ↦ ‖f i (x.toSeq n)‖) atTop (𝓝 0) := by
    obtain ⟨e, he⟩ := x.mem_weakSeq (f i)
    have he_lim : Tendsto (fun n ↦ c0ToSeqLM 𝕜 e n) atTop (𝓝 0) := by
      rw [← Nat.cofinite_eq_atTop]
      simpa only [c0ToSeqLM_apply] using e.tendsto_cofinite
    have hnorm_lim := he_lim.norm
    simp only [norm_zero] at hnorm_lim
    exact hnorm_lim.congr fun n ↦ congrArg norm (congrFun he n)
  have hsum_lim : Tendsto (fun n ↦ ∑ i : Fin m, ‖f i (x.toSeq n)‖ * ‖(b i : Y₀)‖)
      atTop (𝓝 0) := by
    have hz : (0 : ℝ) = ∑ i : Fin m, 0 * ‖(b i : Y₀)‖ := by simp
    rw [hz]
    refine tendsto_finset_sum_real (Finset.univ : Finset (Fin m)) _ _ fun i _ ↦ ?_
    exact (htend_i i).mul_const _
  have hR_lim : Tendsto (fun n ↦ ‖R (x.toSeq n)‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hsum_lim
    rw [hdecomp]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [norm_smul]
  have hR_coe_lim : Tendsto (fun n ↦ (‖R (x.toSeq n)‖ : 𝕜)) cofinite (𝓝 0) := by
    rw [Nat.cofinite_eq_atTop, tendsto_zero_iff_norm_tendsto_zero]
    simpa only [RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)] using hR_lim
  exact ⟨ZeroAtInftyContinuousMap.mkOfDiscrete (fun n ↦ (‖R (x.toSeq n)‖ : 𝕜)) hR_coe_lim,
    funext fun n ↦ by rw [c0ToSeqLM_apply, ZeroAtInftyContinuousMap.coe_mkOfDiscrete]⟩

private lemma absSummingGauge_c0_le_enorm_of_finiteDimensional {𝕜 X₀ Y₀ : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X₀] [NormedSpace 𝕜 X₀] [CompleteSpace X₀]
    [NormedAddCommGroup Y₀] [NormedSpace 𝕜 Y₀] [CompleteSpace Y₀]
    (R : X₀ →L[𝕜] Y₀) (hR : FiniteDimensional 𝕜 (LinearMap.range R.toLinearMap)) :
    absSummingGauge (c0ToSeqLM 𝕜) X₀ Y₀ R ≤ ‖R‖ₑ := by
  have hmem : ∀ x : WeakSeqSpace (c0ToSeqLM 𝕜) X₀,
      (fun n ↦ (‖R (x.toSeq n)‖ : 𝕜)) ∈ Set.range (c0ToSeqLM 𝕜) :=
    finiteRank_maps_weakSeq_c0_to_strongSeq R hR
  rw [← ofReal_norm]
  refine absSummingGauge_le_of_forall (c0ToSeqLM 𝕜) X₀ Y₀ hmem fun x hx ↦ ?_
  have hx1 : ‖x‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_zero_right] using hx
  rw [StrongSeqSpace.norm_def, ZeroAtInftyContinuousMap.norm_le (norm_nonneg R)]
  intro n
  rw [← c0ToSeqLM_apply 𝕜, StrongSeqSpace.ι_normElem]; dsimp only
  rw [RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)]
  calc ‖R (x.toSeq n)‖ ≤ ‖R‖ * ‖x.toSeq n‖ := R.le_opNorm _
    _ ≤ ‖R‖ * ‖x‖ := mul_le_mul_of_nonneg_left (weakSeq_c0_norm_coord_le x n) (norm_nonneg R)
    _ ≤ ‖R‖ * 1 := mul_le_mul_of_nonneg_left hx1 (norm_nonneg R)
    _ = ‖R‖ := mul_one ‖R‖

private lemma finiteDimensional_range_comp {𝕜 A B C : Type*} [DivisionRing 𝕜]
    [AddCommGroup A] [Module 𝕜 A] [TopologicalSpace A]
    [AddCommGroup B] [Module 𝕜 B] [TopologicalSpace B]
    [AddCommGroup C] [Module 𝕜 C] [TopologicalSpace C]
    (U : B →L[𝕜] C) (V : A →L[𝕜] B)
    (hV : FiniteDimensional 𝕜 (LinearMap.range V.toLinearMap)) :
    FiniteDimensional 𝕜 (LinearMap.range (U.comp V).toLinearMap) := by
  have : FiniteDimensional 𝕜 (LinearMap.range V.toLinearMap) := hV
  have hmap : LinearMap.range (U.comp V).toLinearMap =
      (LinearMap.range V.toLinearMap).map U.toLinearMap := by
    ext z; simp [LinearMap.mem_range, Submodule.mem_map]
  rw [hmap]
  exact Module.Finite.map (LinearMap.range V.toLinearMap) U.toLinearMap

end FiniteRankC0Helpers

section C0IdentityCounterexamples

private noncomputable def c0UnitWeakSeq : WeakSeqSpace (c0ToSeqLM ℝ) C₀(ℕ, ℝ) where
  toSeq n := ZeroAtInftyContinuousMap.single n (1 : ℝ)
  mem_weakSeq f := by
    let a : lp (fun _ : ℕ ↦ ℝ) 1 := (ZeroAtInftyContinuousMap.dualEquiv ℝ ℕ).symm f
    have ha_sum : Summable fun n ↦ a n := by
      have h1 : Summable fun n ↦ ‖a n‖ := by
        simpa using (memℓp_gen_iff zero_lt_one).1 (lp.memℓp a)
      exact h1.of_norm
    have ha_lim : Tendsto (fun n ↦ f (ZeroAtInftyContinuousMap.single n (1 : ℝ)))
        cofinite (𝓝 0) := by
      have heq : (fun n ↦ f (ZeroAtInftyContinuousMap.single n (1 : ℝ))) = fun n ↦ a n :=
        funext fun n ↦ (ZeroAtInftyContinuousMap.dualEquiv_symm_apply f n).symm
      rw [heq]
      exact ha_sum.tendsto_cofinite_zero
    exact ⟨ZeroAtInftyContinuousMap.mkOfDiscrete _ ha_lim,
      funext fun n ↦ by rw [c0ToSeqLM_apply, ZeroAtInftyContinuousMap.coe_mkOfDiscrete]⟩

private lemma c0_id_not_mem_absSumming :
    ContinuousLinearMap.id ℝ C₀(ℕ, ℝ) ∉
      absSummingOperators (c0ToSeqLM ℝ) C₀(ℕ, ℝ) C₀(ℕ, ℝ) := by
  intro hid
  have hmem := (mem_absSummingOperators_iff (c0ToSeqLM ℝ) C₀(ℕ, ℝ) C₀(ℕ, ℝ)).1 hid c0UnitWeakSeq
  simp only [RCLike.ofReal_real_eq_id, id_eq] at hmem
  have hconst : (fun n : ℕ ↦ ‖(ContinuousLinearMap.id ℝ C₀(ℕ, ℝ))
      (c0UnitWeakSeq.toSeq n)‖) = (constOneSeq : ℕ → ℝ) :=
    funext fun n ↦ by
      simp only [ContinuousLinearMap.id_apply, c0UnitWeakSeq,
        ZeroAtInftyContinuousMap.norm_single, norm_one, constOneSeq_apply]
  rw [hconst, range_c0ToSeqLM, Set.mem_ofPred_eq] at hmem
  exact not_memC0Seq_constOneSeq hmem

private lemma norm_ofFin_mid_le_weak_c0 {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] {n : ℕ} (v : Fin n → X) :
    ‖MidSeqSpace.ofFin (ι := c0ToSeqLM ℝ) v‖ ≤ ‖WeakSeqSpace.ofFin (c0ToSeqLM ℝ) v‖ := by
  rw [MidSeqSpace.norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun F ↦ ?_
  rw [StrongSeqSpace.norm_def, ZeroAtInftyContinuousMap.norm_le (by positivity)]
  intro k
  rw [← c0ToSeqLM_apply ℝ, StrongSeqSpace.ι_normElem]; dsimp only
  rw [MidSeqSpace.evalCLM_toSeq, MidSeqSpace.ofFin_toSeq, RCLike.norm_ofReal,
    abs_of_nonneg (norm_nonneg _)]
  split_ifs with hk
  · calc ‖F.evalCLM (v ⟨k, hk⟩)‖ ≤ ‖F‖ * ‖v ⟨k, hk⟩‖ := F.norm_eval_le _
      _ ≤ ‖F‖ * ‖WeakSeqSpace.ofFin (c0ToSeqLM ℝ) v‖ := by
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg F)
          simpa only [WeakSeqSpace.ofFin_toSeq, dite_eq_left hk] using
            weakSeq_c0_norm_coord_le (WeakSeqSpace.ofFin (c0ToSeqLM ℝ) v) k
      _ = ‖WeakSeqSpace.ofFin (c0ToSeqLM ℝ) v‖ * ‖F‖ := by ring
  · simp only [map_zero, norm_zero]; positivity

/-- Counterexample to unsharpened **Proposition 2.4** (`max of E-summing`): on the AK-BK space
`C₀(ℕ, ℝ)` (`c0ToSeqLM ℝ`), which is normal, monotone, `K`-symmetric, and satisfies
`‖unitVec n‖ = 1` and `HasNormIterationProp` (but fails `IsKoethePerfect` and
`HasFatouSeqProperty`), the identity `id : C₀(ℕ, ℝ) →L[ℝ] C₀(ℕ, ℝ)` has every finite-rank
contraction restriction `A ∘ id ∘ B` in `Π_{c₀}` with `π_{c₀}(A ∘ id ∘ B) ≤ 1`, yet
`id ∉ Π_{c₀}(C₀(ℕ, ℝ), C₀(ℕ, ℝ))`. -/
theorem c0_id_absSumming_counterexample :
    let T := ContinuousLinearMap.id ℝ C₀(ℕ, ℝ)
    (∀ (X₀ Y₀ : Type) [NormedAddCommGroup X₀] [NormedSpace ℝ X₀] [CompleteSpace X₀]
      [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀] [CompleteSpace Y₀]
      (B : X₀ →L[ℝ] C₀(ℕ, ℝ)) (A : C₀(ℕ, ℝ) →L[ℝ] Y₀),
      FiniteDimensional ℝ (LinearMap.range B.toLinearMap) →
      FiniteDimensional ℝ (LinearMap.range A.toLinearMap) →
      ‖B‖ ≤ 1 → ‖A‖ ≤ 1 →
      absSummingGauge (c0ToSeqLM ℝ) X₀ Y₀ (A.comp (T.comp B)) ≤ ENNReal.ofReal 1) ∧
    T ∉ absSummingOperators (c0ToSeqLM ℝ) C₀(ℕ, ℝ) C₀(ℕ, ℝ) := by
  dsimp only
  refine ⟨fun X₀ Y₀ _ _ _ _ _ _ B A hB_fin _ hB1 hA1 ↦ ?_, c0_id_not_mem_absSumming⟩
  have hfin : FiniteDimensional ℝ
      (LinearMap.range (A.comp ((ContinuousLinearMap.id ℝ C₀(ℕ, ℝ)).comp B)).toLinearMap) :=
    finiteDimensional_range_comp A _ hB_fin
  have hle := absSummingGauge_c0_le_enorm_of_finiteDimensional
    (A.comp ((ContinuousLinearMap.id ℝ C₀(ℕ, ℝ)).comp B)) hfin
  refine hle.trans ?_
  rw [← ofReal_norm, ENNReal.ofReal_one]
  refine ENNReal.ofReal_le_one.2 ?_
  calc ‖A.comp ((ContinuousLinearMap.id ℝ C₀(ℕ, ℝ)).comp B)‖
      ≤ ‖A‖ * ‖(ContinuousLinearMap.id ℝ C₀(ℕ, ℝ)).comp B‖ := A.opNorm_comp_le _
    _ ≤ ‖A‖ * (‖ContinuousLinearMap.id ℝ C₀(ℕ, ℝ)‖ * ‖B‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg A)
    _ ≤ 1 * (1 * 1) := by
        refine mul_le_mul hA1 (mul_le_mul ContinuousLinearMap.norm_id_le hB1 (norm_nonneg B)
          zero_le_one) (by positivity) zero_le_one
    _ = 1 := by ring

/-- Counterexample to unsharpened **Proposition 4.7** (maximality of `W_λ^{mid}`) and
**Theorem 4.8** (finite-tuple characterization of `W_λ^{mid}`): for `λ = c₀` and
`T = id : C₀(ℕ, ℝ) →L[ℝ] C₀(ℕ, ℝ)`, all finite-rank contractions satisfy
`w_{c₀}^{mid}(A ∘ T ∘ B) ≤ 1` and all finite tuples satisfy
`‖(T (v_j))‖_{c₀^{mid}} ≤ 1 * ‖(v_j)‖_{c₀^w}`, yet
`T ∉ W_{c₀}^{mid}(C₀(ℕ, ℝ), C₀(ℕ, ℝ))`. -/
theorem c0_id_weakMidSumming_counterexample :
    let T := ContinuousLinearMap.id ℝ C₀(ℕ, ℝ)
    (∀ (X₀ Y₀ : Type) [NormedAddCommGroup X₀] [NormedSpace ℝ X₀] [CompleteSpace X₀]
      [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀] [CompleteSpace Y₀]
      (B : X₀ →L[ℝ] C₀(ℕ, ℝ)) (A : C₀(ℕ, ℝ) →L[ℝ] Y₀),
      FiniteDimensional ℝ (LinearMap.range B.toLinearMap) →
      FiniteDimensional ℝ (LinearMap.range A.toLinearMap) →
      ‖B‖ ≤ 1 → ‖A‖ ≤ 1 →
      weakMidSummingGauge (c0ToSeqLM ℝ) X₀ Y₀ (A.comp (T.comp B)) ≤ ENNReal.ofReal 1) ∧
    (∀ (n : ℕ) (v : Fin n → C₀(ℕ, ℝ)),
      ‖MidSeqSpace.ofFin (ι := c0ToSeqLM ℝ) (fun j ↦ T (v j))‖ ≤
        1 * ‖WeakSeqSpace.ofFin (c0ToSeqLM ℝ) v‖) ∧
    T ∉ weakMidSummingOperators (c0ToSeqLM ℝ) C₀(ℕ, ℝ) C₀(ℕ, ℝ) := by
  dsimp only
  refine ⟨fun X₀ Y₀ _ _ _ _ _ _ B A hB_fin _ hB1 hA1 ↦ ?_, fun n v ↦ ?_, fun hT ↦ ?_⟩
  · rw [weakMidSummingGauge_apply]
    refine iSup_le fun S ↦ ?_
    have hS1 : ‖S.1‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_zero_right] using S.2
    have hfin : FiniteDimensional ℝ
        (LinearMap.range (S.1.comp (A.comp
          ((ContinuousLinearMap.id ℝ C₀(ℕ, ℝ)).comp B))).toLinearMap) :=
      finiteDimensional_range_comp S.1 _ (finiteDimensional_range_comp A _ hB_fin)
    have hle := absSummingGauge_c0_le_enorm_of_finiteDimensional
      (S.1.comp (A.comp ((ContinuousLinearMap.id ℝ C₀(ℕ, ℝ)).comp B))) hfin
    refine hle.trans ?_
    rw [← ofReal_norm, ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_one.2 ?_
    calc ‖S.1.comp (A.comp ((ContinuousLinearMap.id ℝ C₀(ℕ, ℝ)).comp B))‖
        ≤ ‖S.1‖ * ‖A.comp ((ContinuousLinearMap.id ℝ C₀(ℕ, ℝ)).comp B)‖ := S.1.opNorm_comp_le _
      _ ≤ 1 * (‖A‖ * ‖(ContinuousLinearMap.id ℝ C₀(ℕ, ℝ)).comp B‖) :=
          mul_le_mul hS1 (A.opNorm_comp_le _) (norm_nonneg _) zero_le_one
      _ ≤ 1 * (1 * (‖ContinuousLinearMap.id ℝ C₀(ℕ, ℝ)‖ * ‖B‖)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hA1 (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _) zero_le_one)
            zero_le_one
      _ ≤ 1 * (1 * (1 * 1)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (mul_le_mul ContinuousLinearMap.norm_id_le hB1 (norm_nonneg B) zero_le_one)
            zero_le_one) zero_le_one
      _ = 1 := by ring
  · rw [one_mul]
    exact norm_ofFin_mid_le_weak_c0 v
  · have hid := (mem_weakMidSummingOperators_iff_comp_absSumming (c0ToSeqLM ℝ)).1 hT
      (ContinuousLinearMap.id ℝ C₀(ℕ, ℝ))
    have heq : (ContinuousLinearMap.id ℝ C₀(ℕ, ℝ)).comp (ContinuousLinearMap.id ℝ C₀(ℕ, ℝ)) =
        ContinuousLinearMap.id ℝ C₀(ℕ, ℝ) := rfl
    rw [heq] at hid
    exact c0_id_not_mem_absSumming hid

end C0IdentityCounterexamples

section PhillipsLpInftyCounterexample

private lemma norm_ofFin_strong_le_mid_c0 {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] {n : ℕ} (v : Fin n → X) :
    ‖StrongSeqSpace.ofFin (c0ToSeqLM ℝ) v‖ ≤ ‖MidSeqSpace.ofFin (ι := c0ToSeqLM ℝ) v‖ := by
  rw [StrongSeqSpace.norm_def, ZeroAtInftyContinuousMap.norm_le (norm_nonneg _)]
  intro k
  rw [← c0ToSeqLM_apply ℝ, StrongSeqSpace.ι_normElem]; dsimp only
  rw [StrongSeqSpace.ofFin_toSeq, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)]
  split_ifs with hk
  · have hweq : WeakSeqSpace.ofFin (c0ToSeqLM ℝ) v =
        midToWeak (MidSeqSpace.ofFin (ι := c0ToSeqLM ℝ) v) :=
      WeakSeqSpace.ext (funext fun j ↦ by
        rw [midToWeak_toSeq, WeakSeqSpace.ofFin_toSeq, MidSeqSpace.ofFin_toSeq])
    calc ‖v ⟨k, hk⟩‖
        ≤ ‖WeakSeqSpace.ofFin (c0ToSeqLM ℝ) v‖ := by
            simpa only [WeakSeqSpace.ofFin_toSeq, dite_eq_left hk] using
              weakSeq_c0_norm_coord_le (WeakSeqSpace.ofFin (c0ToSeqLM ℝ) v) k
      _ = ‖midToWeak (MidSeqSpace.ofFin (ι := c0ToSeqLM ℝ) v)‖ := by rw [hweq]
      _ ≤ ‖midToWeak (ι := c0ToSeqLM ℝ) (X := X)‖ *
            ‖MidSeqSpace.ofFin (ι := c0ToSeqLM ℝ) v‖ :=
          (midToWeak (ι := c0ToSeqLM ℝ) (X := X)).le_opNorm _
      _ ≤ 1 * ‖MidSeqSpace.ofFin (ι := c0ToSeqLM ℝ) v‖ :=
          mul_le_mul_of_nonneg_right norm_midToWeak_le_one (norm_nonneg _)
      _ = ‖MidSeqSpace.ofFin (ι := c0ToSeqLM ℝ) v‖ := one_mul _
  · simp only [norm_zero, norm_nonneg]

private noncomputable def lpSingleInftyMidSeq :
    MidSeqSpace (c0ToSeqLM ℝ) (lp (fun _ : ℕ ↦ ℝ) ∞) where
  toSeq n := lp.single (E := fun _ : ℕ ↦ ℝ) ∞ n 1
  mem_midSeq := by
    rw [mem_midSeq_iff_forall_clm]
    intro S
    have htend : Tendsto (fun n ↦ ‖S (lp.single (E := fun _ : ℕ ↦ ℝ) ∞ n 1)‖) atTop (𝓝 0) :=
      tendsto_apply_single_zero_of_clm_c0 S
    have htend_cof :
        Tendsto (fun n ↦ ‖S (lp.single (E := fun _ : ℕ ↦ ℝ) ∞ n 1)‖)
          cofinite (𝓝 0) := by
      rw [Nat.cofinite_eq_atTop]
      exact htend
    exact ⟨ZeroAtInftyContinuousMap.mkOfDiscrete _ htend_cof,
      funext fun n ↦ by
        rw [c0ToSeqLM_apply, ZeroAtInftyContinuousMap.coe_mkOfDiscrete,
          RCLike.ofReal_real_eq_id, id_eq]⟩

/-- Counterexample to unsharpened **Theorem 4.3** (finite-tuple characterization of
`Π_λ^{mid}`) and **Theorem 4.4** (maximality of `Π_λ^{mid}`): on `λ = c₀` (`c0ToSeqLM ℝ`) and
`T = id : ℓ_∞ →L[ℝ] ℓ_∞`, `T` satisfies the finite-tuple inequality and both maximality
hypotheses with constant `C = 1`, yet Phillips's lemma places `(lp.single ∞ n 1)` in
`c₀^{mid}(ℓ_∞)` while `(‖id (lp.single ∞ n 1)‖) = (1, 1, …) ∉ c₀`, so
`id ∉ Π_{c₀}^{mid}(ℓ_∞, ℓ_∞)`. -/
theorem c0_lpInfty_absMidSumming_counterexample :
    let X := lp (fun _ : ℕ ↦ ℝ) ∞
    let T := ContinuousLinearMap.id ℝ X
    (∀ (n : ℕ) (x : Fin n → X),
      ‖StrongSeqSpace.ofFin (c0ToSeqLM ℝ) (fun i ↦ T (x i))‖ ≤
        1 * ‖MidSeqSpace.ofFin (ι := c0ToSeqLM ℝ) x‖) ∧
    (∀ (n : ℕ) (x : Fin n → X) (f : Fin n → StrongDual ℝ X),
      (∀ i, ‖f i‖ ≤ 1) →
      let M : Submodule ℝ X := Submodule.span ℝ (Set.range x)
      let L : Submodule ℝ X := ⨅ i : Fin n, LinearMap.ker (f i : X →ₗ[ℝ] ℝ)
      have : IsClosed (L : Set X) := by
        rw [Submodule.coe_iInf]
        exact isClosed_iInter fun i ↦ isClosed_singleton.preimage (f i).cont
      let xM : Fin n → M := fun i ↦ ⟨x i, Submodule.subset_span ⟨i, rfl⟩⟩
      ‖StrongSeqSpace.ofFin (c0ToSeqLM ℝ) (fun i ↦ L.mkQL (T (xM i)))‖ ≤
        1 * ‖MidSeqSpace.ofFin (ι := c0ToSeqLM ℝ) x‖) ∧
    (∀ (X₀ Y₀ : Type) [NormedAddCommGroup X₀] [NormedSpace ℝ X₀] [CompleteSpace X₀]
      [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀] [CompleteSpace Y₀]
      (B : X₀ →L[ℝ] X) (A : X →L[ℝ] Y₀),
      FiniteDimensional ℝ (LinearMap.range B.toLinearMap) →
      FiniteDimensional ℝ (LinearMap.range A.toLinearMap) →
      ‖B‖ ≤ 1 → ‖A‖ ≤ 1 →
      absMidSummingGauge (c0ToSeqLM ℝ) X₀ Y₀ (A.comp (T.comp B)) ≤ ENNReal.ofReal 1) ∧
    T ∉ absMidSummingOperators (c0ToSeqLM ℝ) X X := by
  intro X T
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n x
    rw [one_mul]
    exact norm_ofFin_strong_le_mid_c0 x
  · intro n x f _ M L _ xM
    have hmono :
        ‖StrongSeqSpace.ofFin (c0ToSeqLM ℝ) (fun i ↦ L.mkQL (T (xM i)))‖ ≤
          ‖StrongSeqSpace.ofFin (c0ToSeqLM ℝ) x‖ := by
      rw [StrongSeqSpace.norm_def, StrongSeqSpace.norm_def]
      refine (isMonotoneSeqNorm_c0 ℝ).norm_le_of_forall_le fun k ↦ ?_
      rw [StrongSeqSpace.ι_normElem, StrongSeqSpace.ι_normElem]
      dsimp only
      rw [StrongSeqSpace.ofFin_toSeq, StrongSeqSpace.ofFin_toSeq]
      split_ifs with hk
      · simp only [RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _), T,
          ContinuousLinearMap.id_apply, xM, Submodule.mkQL_apply]
        exact Submodule.Quotient.norm_mk_le L (x ⟨k, hk⟩)
      · simp
    rw [one_mul]
    exact hmono.trans (norm_ofFin_strong_le_mid_c0 x)
  · intro X₀ Y₀ _ _ _ _ _ _ B A hB_fin _ hB1 hA1
    have hfin : FiniteDimensional ℝ (LinearMap.range (A.comp (T.comp B)).toLinearMap) :=
      finiteDimensional_range_comp A _ hB_fin
    have hMaps : MapsMidToStrong (c0ToSeqLM ℝ) (A.comp (T.comp B)) :=
      (mapsMidToStrong_iff (c0ToSeqLM ℝ) _).2 fun x ↦ by
        simpa only [midToWeak_toSeq] using
          finiteRank_maps_weakSeq_c0_to_strongSeq (A.comp (T.comp B)) hfin (midToWeak x)
    rw [absMidSummingGauge_eq_opENorm (c0ToSeqLM ℝ) hMaps, ContinuousLinearMap.opENorm_le_iff]
    intro x
    rw [ENNReal.ofReal_one, one_mul, ← ofReal_norm, ← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [StrongSeqSpace.norm_def, ZeroAtInftyContinuousMap.norm_le (norm_nonneg x)]
    intro k
    rw [← c0ToSeqLM_apply ℝ, StrongSeqSpace.ι_normElem]; dsimp only
    rw [absMidSummingInducedCLM_toSeq, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)]
    have hx_k : ‖x.toSeq k‖ ≤ ‖x‖ := by
      calc ‖x.toSeq k‖ = ‖(midToWeak x).toSeq k‖ := by rw [midToWeak_toSeq]
        _ ≤ ‖midToWeak x‖ := weakSeq_c0_norm_coord_le (midToWeak x) k
        _ ≤ ‖midToWeak (ι := c0ToSeqLM ℝ) (X := X₀)‖ * ‖x‖ :=
            (midToWeak (ι := c0ToSeqLM ℝ) (X := X₀)).le_opNorm x
        _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right norm_midToWeak_le_one (norm_nonneg x)
        _ = ‖x‖ := one_mul _
    calc ‖(A.comp (T.comp B)) (x.toSeq k)‖
        ≤ ‖A.comp (T.comp B)‖ * ‖x.toSeq k‖ := (A.comp (T.comp B)).le_opNorm _
      _ ≤ (‖A‖ * (‖T‖ * ‖B‖)) * ‖x.toSeq k‖ := by
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          exact (A.opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left
            (T.opNorm_comp_le B) (norm_nonneg A))
      _ ≤ (1 * (1 * 1)) * ‖x‖ := by
          refine mul_le_mul (mul_le_mul hA1 (mul_le_mul ContinuousLinearMap.norm_id_le hB1
            (norm_nonneg B) zero_le_one) (by positivity) zero_le_one) hx_k (norm_nonneg _)
            (by norm_num)
      _ = ‖x‖ := by ring
  · intro hT
    have hmem :=
      ((mapsMidToStrong_iff (c0ToSeqLM ℝ) T).1 ((mem_absMidSummingOperators_iff (c0ToSeqLM ℝ)).1
        hT)) lpSingleInftyMidSeq
    simp only [RCLike.ofReal_real_eq_id, id_eq] at hmem
    have hconst : (fun n : ℕ ↦ ‖T (lpSingleInftyMidSeq.toSeq n)‖) =
        (constOneSeq : ℕ → ℝ) :=
      funext fun n ↦ by
        simp only [T, ContinuousLinearMap.id_apply, lpSingleInftyMidSeq,
          lp.norm_single (by simp : (0 : ℝ≥0∞) < ∞), norm_one, constOneSeq_apply]
    rw [hconst, range_c0ToSeqLM, Set.mem_ofPred_eq] at hmem
    exact not_memC0Seq_constOneSeq hmem

end PhillipsLpInftyCounterexample

end Papers.arxiv_2405_16846
