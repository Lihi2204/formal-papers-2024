module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Beatrice Bertolotti, Matteo Russo, Chris
   Schwiegelshohn, Sudarshan Shyam, "Simple and Optimal Sublinear Algorithms for Mean
   Estimation", arXiv:2406.05254, https://arxiv.org/abs/2406.05254. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2406_05254.Defs
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sample Complexity Lower Bounds for Sublinear Mean Estimation

Section 5 of Beatrice Bertolotti, Matteo Russo, Chris Schwiegelshohn, and
Sudarshan Shyam, *Simple and Optimal Sublinear Algorithms for Mean Estimation*
(`arXiv:2406.05254`, `main.tex`).

## Main definitions

* `Papers.arxiv_2406_05254.SublinearEstimator`,
  `Papers.arxiv_2406_05254.runSublinearEstimator`: randomized `m`-sample sublinear estimator
  model receiving `m` i.i.d. uniform samples from a point set in `ℝ^d`.

## Main results

* `Papers.arxiv_2406_05254.thm_lower_bound_high_prob`: any `m`-sample randomized sublinear
  algorithm outputting a `(1 + ε)`-approximate Euclidean mean with probability at least `1 - δ`
  (`δ ∈ (0, 1/4]`) on all unit-ball point sets satisfies `m ≥ (1 / 4) ε⁻¹ log δ⁻¹`
  (`\label{sec4.1_lem:eventE}`, `main.tex:747-766`).
* `Papers.arxiv_2406_05254.thm_lower_bound_high_prob_deterministic`: deterministic variant
  giving `m ≥ (1 / 2) ε⁻¹ log δ⁻¹` for all `δ ∈ (0, 1)`.
* `Papers.arxiv_2406_05254.thm_lower_bound_empirical_mean` and
  `Papers.arxiv_2406_05254.exists_hard_instance_empirical_mean`: for all `ε, δ ∈ (0, 1)`, the
  empirical mean requires at least `(1 / 16) ε⁻¹ δ⁻¹` independent uniform samples to be a
  `(1 + ε)`-approximate Euclidean mean with probability at least `1 - δ`
  (`\label{sec4.2_lem:eventE}`, `main.tex:774-788`).
-/

public section

namespace Papers.arxiv_2406_05254

open scoped BigOperators ENNReal
open Finset

/-- A randomized `m`-sample sublinear mean estimation algorithm in `ℝ^d`: given `m` sampled points,
it produces a probability distribution over candidate means in `ℝ^d`. -/
abbrev SublinearEstimator (d m : ℕ) :=
  (Fin m → EuclideanSpace ℝ (Fin d)) → PMF (EuclideanSpace ℝ (Fin d))

/-- Running a randomized `m`-sample sublinear estimator on `m` i.i.d. uniform samples from a
nonempty finite point family `A`. -/
@[expose] noncomputable def runSublinearEstimator {ι : Type*} [Fintype ι] [Nonempty ι]
    {d m : ℕ} (A : ι → EuclideanSpace ℝ (Fin d)) (alg : SublinearEstimator d m) :
    PMF (EuclideanSpace ℝ (Fin d)) :=
  ((Cslib.Probability.PMF.iid (Cslib.Probability.PMF.uniformOfFintype ι) m).map
    fun S j => A (S j)).bind alg

/-- Explicit bind formula for `runSublinearEstimator`. -/
theorem runSublinearEstimator_eq_bind_iid {ι : Type*} [Fintype ι] [Nonempty ι]
    {d m : ℕ} (A : ι → EuclideanSpace ℝ (Fin d)) (alg : SublinearEstimator d m) :
    runSublinearEstimator A alg =
      ((Cslib.Probability.PMF.iid (Cslib.Probability.PMF.uniformOfFintype ι) m).map
        fun S j => A (S j)).bind alg :=
  rfl

section Helpers

/-- Exact probability under `m` i.i.d. uniform draws from `Fin N` that every draw lands in a
subset `T : Finset (Fin N)`. -/
private theorem prob_all_in_subset {N m : ℕ} [NeZero N] (T : Finset (Fin N)) :
    ((Cslib.Probability.PMF.iid (Cslib.Probability.PMF.uniformOfFintype (Fin N)) m).toOuterMeasure
      {S : Fin m → Fin N | ∀ j, S j ∈ T}).toReal = ((T.card : ℝ) / N) ^ m := by
  classical
  rw [Cslib.Probability.PMF.iid_uniformOfFintype,
    Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite]
  have hunif : ∀ S : Fin m → Fin N,
      (Cslib.Probability.PMF.uniformOfFintype (Fin m → Fin N) S).toReal =
        ((N : ℝ) ^ m)⁻¹ := by
    intro S
    rw [Cslib.Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]
  simp_rw [hunif, ← Finset.mul_sum, Set.mem_ofPred_eq]
  have hsum : (∑ S : Fin m → Fin N, if ∀ j, S j ∈ T then (1 : ℝ) else 0) =
      (T.card : ℝ) ^ m := by
    rw [Finset.sum_boole]
    have hcard : (Finset.univ.filter fun S : Fin m → Fin N => ∀ j, S j ∈ T).card =
        T.card ^ m := by
      have heq : (Finset.univ.filter fun S : Fin m → Fin N => ∀ j, S j ∈ T) =
          Fintype.piFinset (fun _ : Fin m => T) := by
        ext S
        simp [Fintype.mem_piFinset]
      rw [heq, Fintype.card_piFinset]
      simp
    exact_mod_cast hcard
  rw [hsum, div_pow, div_eq_inv_mul]

/-- Exact probability under `s` i.i.d. uniform draws from `Fin N` of landing in `T₁` at one
coordinate and in `T₀` (disjoint from `T₁`) at all remaining `s - 1` coordinates. -/
private theorem prob_exactly_one_in_subset {N s : ℕ} [NeZero N] {T₀ T₁ : Finset (Fin N)}
    (hdisj : Disjoint T₀ T₁) :
    ((Cslib.Probability.PMF.uniformOfFintype (Fin s → Fin N)).toOuterMeasure
      {S : Fin s → Fin N | ∃ j₀ : Fin s, S j₀ ∈ T₁ ∧ ∀ j ≠ j₀, S j ∈ T₀}).toReal =
      (s : ℝ) * ((T₁.card : ℝ) / N) * ((T₀.card : ℝ) / N) ^ (s - 1) := by
  classical
  rw [Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite]
  have hunif : ∀ S : Fin s → Fin N,
      (Cslib.Probability.PMF.uniformOfFintype (Fin s → Fin N) S).toReal =
        ((N : ℝ) ^ s)⁻¹ := by
    intro S
    rw [Cslib.Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]
  simp_rw [hunif, ← Finset.mul_sum, Set.mem_ofPred_eq]
  rw [Finset.sum_boole]
  let slice (j₀ : Fin s) : Finset (Fin s → Fin N) :=
    Fintype.piFinset fun j => if j = j₀ then T₁ else T₀
  have hdisj_slice : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin s))) slice := by
    intro j₁ _ j₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro S hS₁ hS₂
    have h1 : S j₁ ∈ T₁ := by simpa [slice] using Fintype.mem_piFinset.mp hS₁ j₁
    have h2 : S j₁ ∈ T₀ := by simpa [slice, hne] using Fintype.mem_piFinset.mp hS₂ j₁
    exact Finset.disjoint_left.mp hdisj h2 h1
  have hunion : (Finset.univ.filter fun S : Fin s → Fin N =>
      ∃ j₀ : Fin s, S j₀ ∈ T₁ ∧ ∀ j ≠ j₀, S j ∈ T₀) = Finset.univ.biUnion slice := by
    ext S
    simp only [mem_filter, mem_univ, true_and, mem_biUnion, slice, Fintype.mem_piFinset]
    constructor
    · rintro ⟨j₀, h1, h0⟩
      refine ⟨j₀, fun j => ?_⟩
      split_ifs with hj
      · rwa [hj]
      · exact h0 j hj
    · rintro ⟨j₀, h⟩
      refine ⟨j₀, ?_, fun j hj => ?_⟩
      · simpa using h j₀
      · simpa [hj] using h j
  have hcard_slice : ∀ j₀ : Fin s, (slice j₀).card = T₁.card * T₀.card ^ (s - 1) := by
    intro j₀
    rw [Fintype.card_piFinset]
    have hprod : ∏ j : Fin s, (if j = j₀ then T₁ else T₀).card =
        T₁.card * ∏ j ∈ Finset.univ.erase j₀, T₀.card := by
      rw [← Finset.mul_prod_erase Finset.univ _ (mem_univ j₀)]
      simp only [↓reduceIte]
      congr 1
      refine Finset.prod_congr rfl fun j hj => ?_
      have hne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
      simp only [hne, ↓reduceIte]
    rw [hprod, Finset.prod_const, Finset.card_erase_of_mem (mem_univ j₀), Finset.card_univ,
      Fintype.card_fin]
  rw [hunion, Finset.card_biUnion hdisj_slice]
  simp_rw [hcard_slice, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp
  · have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    have hpow : (N : ℝ) ^ s = (N : ℝ) * (N : ℝ) ^ (s - 1) := by
      conv_lhs => rw [show s = (s - 1) + 1 by omega, pow_succ, mul_comm]
    push_cast
    rw [div_pow, hpow]
    field_simp

/-- Lower bound on point mass `(runSublinearEstimator A alg c).toReal` coming from a single
sample tuple `x₀`. -/
private theorem runSublinearEstimator_ge_of_tuple {ι : Type*} [Fintype ι] [Nonempty ι]
    {d m : ℕ} (A : ι → EuclideanSpace ℝ (Fin d)) (alg : SublinearEstimator d m)
    (x₀ : Fin m → EuclideanSpace ℝ (Fin d)) (c : EuclideanSpace ℝ (Fin d)) :
    (((Cslib.Probability.PMF.iid (Cslib.Probability.PMF.uniformOfFintype ι) m).toOuterMeasure
      {S | (fun j => A (S j)) = x₀}).toReal) * (alg x₀ c).toReal ≤
      ((runSublinearEstimator A alg).toOuterMeasure {c}).toReal := by
  have hsingle : (runSublinearEstimator A alg).toOuterMeasure {c} = runSublinearEstimator A alg c :=
    PMF.toOuterMeasure_apply_singleton _ c
  rw [hsingle]
  have hmap : ((Cslib.Probability.PMF.iid (Cslib.Probability.PMF.uniformOfFintype ι) m).map
      (fun S j => A (S j))) x₀ =
      (Cslib.Probability.PMF.iid (Cslib.Probability.PMF.uniformOfFintype ι) m).toOuterMeasure
        {S | (fun j => A (S j)) = x₀} := by
    rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
    rfl
  have hle_enn :
      ((Cslib.Probability.PMF.iid (Cslib.Probability.PMF.uniformOfFintype ι) m).map
        (fun S j => A (S j))) x₀ * alg x₀ c ≤ runSublinearEstimator A alg c := by
    unfold runSublinearEstimator
    rw [PMF.bind_apply]
    exact le_tsum (fun a => ((Cslib.Probability.PMF.iid
      (Cslib.Probability.PMF.uniformOfFintype ι) m).map (fun S j => A (S j))) a * alg a c) x₀
  rw [← ENNReal.toReal_mul, ← hmap]
  exact ENNReal.toReal_mono (PMF.apply_ne_top _ _) hle_enn

/-- Norm of a unit standard basis vector in `EuclideanSpace ℝ (Fin d)`. -/
private theorem norm_single_one {d : ℕ} (k : Fin d) :
    ‖EuclideanSpace.single k (1 : ℝ)‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  have hsum : ∑ j : Fin d, ‖(EuclideanSpace.single k (1 : ℝ)) j‖ ^ 2 = 1 := by
    rw [Finset.sum_eq_single k]
    · simp [EuclideanSpace.single]
    · intro j _ hj
      simp [EuclideanSpace.single, hj]
    · intro h
      exact absurd (mem_univ k) h
  rw [hsum, Real.sqrt_one]

/-- The point-set instance `A₁` of Theorem `sec4.1_lem:eventE` (`main.tex:754`): `n₀` points at `0`
and `n₁` points at the first standard basis vector `e₀`. -/
private noncomputable def twoPointInst {d : ℕ} (hd : 0 < d) (n₀ n₁ : ℕ) :
    Fin (n₀ + n₁) → EuclideanSpace ℝ (Fin d) :=
  fun i => if i.val < n₀ then 0 else EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)

/-- Every point of `twoPointInst` lies in the closed unit Euclidean ball. -/
private theorem twoPointInst_norm_le_one {d : ℕ} (hd : 0 < d) (n₀ n₁ : ℕ)
    (i : Fin (n₀ + n₁)) : ‖twoPointInst hd n₀ n₁ i‖ ≤ 1 := by
  unfold twoPointInst
  split_ifs
  · simp
  · rw [norm_single_one]

/-- Exact mean, optimal cost, and cost at `0` for `twoPointInst`: if `ε * n₀ < n₁`, then `0` is
strictly not a `(1 + ε)`-approximate mean. -/
private theorem twoPointInst_zero_not_approx {d : ℕ} (hd : 0 < d) {n₀ n₁ : ℕ}
    (hn₀ : 0 < n₀) (hn₁ : 0 < n₁) {ε : ℝ} (hε : ε * n₀ < n₁) :
    ¬ IsApproxMean (twoPointInst hd n₀ n₁) ε 0 := by
  have : NeZero (n₀ + n₁) := ⟨by omega⟩
  set e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := norm_single_one ⟨0, hd⟩
  have hcard_lt : (Finset.univ.filter fun i : Fin (n₀ + n₁) => i.val < n₀).card = n₀ := by
    have hbij : (Finset.univ.filter fun i : Fin (n₀ + n₁) => i.val < n₀) =
        Finset.univ.image (Fin.castAdd n₁) := by
      ext i
      simp only [mem_filter, mem_univ, true_and, mem_image]
      constructor
      · intro hi
        exact ⟨⟨i.val, hi⟩, rfl⟩
      · rintro ⟨j, rfl⟩
        exact j.isLt
    rw [hbij, Finset.card_image_of_injective _ (Fin.castAdd_injective n₀ n₁), Finset.card_univ,
      Fintype.card_fin]
  have hcard_ge : (Finset.univ.filter fun i : Fin (n₀ + n₁) => ¬(i.val < n₀)).card = n₁ := by
    have htot := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (n₀ + n₁)))) (p := fun i => i.val < n₀)
    rw [Finset.card_univ, Fintype.card_fin, hcard_lt] at htot
    omega
  have hsum_pts : ∑ i : Fin (n₀ + n₁), twoPointInst hd n₀ n₁ i = (n₁ : ℝ) • e₀ := by
    unfold twoPointInst
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin (n₀ + n₁) => i.val < n₀)]
    have h1 : ∑ i ∈ Finset.univ.filter (fun i : Fin (n₀ + n₁) => i.val < n₀),
        (if i.val < n₀ then (0 : EuclideanSpace ℝ (Fin d)) else e₀) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      simp [(mem_filter.mp hi).2]
    have h2 : ∑ i ∈ Finset.univ.filter (fun i : Fin (n₀ + n₁) => ¬(i.val < n₀)),
        (if i.val < n₀ then (0 : EuclideanSpace ℝ (Fin d)) else e₀) = (n₁ : ℝ) • e₀ := by
      have hc : ∀ i ∈ Finset.univ.filter (fun i : Fin (n₀ + n₁) => ¬(i.val < n₀)),
          (if i.val < n₀ then (0 : EuclideanSpace ℝ (Fin d)) else e₀) = e₀ := fun i hi => by
        simp [(mem_filter.mp hi).2]
      rw [Finset.sum_congr rfl hc, Finset.sum_const, hcard_ge, ← Nat.cast_smul_eq_nsmul ℝ]
    rw [h1, zero_add, h2]
  have hmean : pointMean (twoPointInst hd n₀ n₁) = ((n₁ : ℝ) / (n₀ + n₁ : ℝ)) • e₀ := by
    rw [pointMean_eq_inv_card_smul_sum, hsum_pts, Fintype.card_fin, Nat.cast_add, smul_smul,
      div_eq_inv_mul]
  have hsq0 : sqCost (twoPointInst hd n₀ n₁) 0 = (n₁ : ℝ) := by
    rw [sqCost_eq_sum_norm_sq]
    unfold twoPointInst
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin (n₀ + n₁) => i.val < n₀)]
    have h1 : ∑ i ∈ Finset.univ.filter (fun i : Fin (n₀ + n₁) => i.val < n₀),
        ‖(if i.val < n₀ then (0 : EuclideanSpace ℝ (Fin d)) else e₀) - 0‖ ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      simp [(mem_filter.mp hi).2]
    have h2 : ∑ i ∈ Finset.univ.filter (fun i : Fin (n₀ + n₁) => ¬(i.val < n₀)),
        ‖(if i.val < n₀ then (0 : EuclideanSpace ℝ (Fin d)) else e₀) - 0‖ ^ 2 = (n₁ : ℝ) := by
      have hc : ∀ i ∈ Finset.univ.filter (fun i : Fin (n₀ + n₁) => ¬(i.val < n₀)),
          ‖(if i.val < n₀ then (0 : EuclideanSpace ℝ (Fin d)) else e₀) - 0‖ ^ 2 = 1 :=
        fun i hi => by simp [(mem_filter.mp hi).2, he₀_norm]
      rw [Finset.sum_congr rfl hc, Finset.sum_const, hcard_ge, nsmul_eq_mul, mul_one]
    rw [h1, zero_add, h2]
  have hopt : optCost (twoPointInst hd n₀ n₁) = (n₀ : ℝ) * n₁ / (n₀ + n₁ : ℝ) := by
    have hmv := mean_variance_decomposition (twoPointInst hd n₀ n₁) 0
    rw [hsq0, Fintype.card_fin, sub_zero, hmean, norm_smul, Real.norm_eq_abs, he₀_norm, mul_one,
      abs_of_nonneg (by positivity), Nat.cast_add] at hmv
    have hpos : (0 : ℝ) < (n₀ : ℝ) + n₁ := by positivity
    have hcalc : (n₁ : ℝ) - ((n₀ : ℝ) + n₁) * ((n₁ : ℝ) / ((n₀ : ℝ) + n₁)) ^ 2 =
        (n₀ : ℝ) * n₁ / ((n₀ : ℝ) + n₁) := by
      field_simp
      ring
    linarith
  rw [isApproxMean_iff_sqCost_le, hsq0, hopt]
  push Not
  have hpos : (0 : ℝ) < (n₀ : ℝ) + n₁ := by positivity
  have hn₁_pos : (0 : ℝ) < n₁ := Nat.cast_pos.mpr hn₁
  rw [mul_div_assoc', div_lt_iff₀ hpos]
  nlinarith

end Helpers

section LowerBoundTheorems

/-- **Theorem `sec4.1_lem:eventE`** (`main.tex:747-766`, randomized version):
any randomized `m`-sample sublinear estimator that outputs a `(1 + ε)`-approximate Euclidean mean
with probability at least `1 - δ` on every finite point set in the closed unit ball of `ℝ^d`
(`d ≥ 1`, `ε > 0`, `δ ∈ (0, 1/4]`) must use at least `(1 / 4) ε⁻¹ log δ⁻¹` samples. -/
theorem thm_lower_bound_high_prob {d m : ℕ} (hd : 0 < d) {ε δ : ℝ}
    (hε : 0 < ε) (hδ0 : 0 < δ) (hδ4 : δ ≤ 1 / 4)
    (alg : SublinearEstimator d m)
    (hsucc : ∀ (N : ℕ) [NeZero N] (A : Fin N → EuclideanSpace ℝ (Fin d)),
      (∀ i, ‖A i‖ ≤ 1) →
      1 - δ ≤ ((runSublinearEstimator A alg).toOuterMeasure {c | IsApproxMean A ε c}).toReal) :
    (1 / 4 : ℝ) * ε⁻¹ * Real.log δ⁻¹ ≤ m := by
  classical
  -- Choose n₀, n₁ with ε < n₁ / n₀ ≤ 2 ε
  set n₀ : ℕ := ⌈ε⁻¹⌉₊
  have hn₀_pos : 0 < n₀ := Nat.ceil_pos.mpr (inv_pos.mpr hε)
  have hεn₀_ge1 : (1 : ℝ) ≤ ε * n₀ := by
    have h1 : ε⁻¹ ≤ (n₀ : ℝ) := Nat.le_ceil _
    calc (1 : ℝ) = ε * ε⁻¹ := (mul_inv_cancel₀ hε.ne').symm
      _ ≤ ε * n₀ := mul_le_mul_of_nonneg_left h1 hε.le
  set n₁ : ℕ := ⌊ε * n₀⌋₊ + 1
  have hn₁_pos : 0 < n₁ := Nat.succ_pos _
  have hn₁_gt : ε * n₀ < (n₁ : ℝ) := by
    push_cast [n₁]
    exact Nat.lt_floor_add_one _
  have hn₁_le : (n₁ : ℝ) ≤ 2 * ε * n₀ := by
    have hfl : (⌊ε * n₀⌋₊ : ℝ) ≤ ε * n₀ := Nat.floor_le (by positivity)
    push_cast [n₁]
    linarith
  have : NeZero (n₀ + n₁) := ⟨by omega⟩
  -- Step 1: On the all-zeros instance A₂, only 0 is (1 + ε)-approximate, so P[alg(0) = 0] ≥ 1 - δ.
  let A₂ : Fin (n₀ + n₁) → EuclideanSpace ℝ (Fin d) := fun _ => 0
  have hA₂_norm : ∀ i, ‖A₂ i‖ ≤ 1 := fun _ => by simp [A₂]
  have hA₂_approx : {c : EuclideanSpace ℝ (Fin d) | IsApproxMean A₂ ε c} = {0} := by
    ext c
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, isApproxMean_iff_sqCost_le]
    have hmean : pointMean A₂ = 0 := by
      rw [pointMean_eq_inv_card_smul_sum]; simp [A₂]
    have hopt : optCost A₂ = 0 := by
      rw [optCost_eq_sqCost_pointMean, sqCost_eq_sum_norm_sq]; simp [A₂, hmean]
    rw [mean_variance_decomposition, hmean, hopt, zero_sub, norm_neg, mul_zero, zero_add]
    have hcard : (0 : ℝ) < Fintype.card (Fin (n₀ + n₁)) := Nat.cast_pos.mpr Fintype.card_pos
    constructor
    · intro h
      have hsq : ‖c‖ ^ 2 ≤ 0 := by nlinarith
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _)))
    · rintro rfl
      simp
  have hrun_A₂ : runSublinearEstimator A₂ alg = alg (fun _ => 0) := by
    unfold runSublinearEstimator
    change ((Cslib.Probability.PMF.iid
      (Cslib.Probability.PMF.uniformOfFintype (Fin (n₀ + n₁))) m).map
        (Function.const _ (fun _ => (0 : EuclideanSpace ℝ (Fin d))))).bind alg = alg (fun _ => 0)
    rw [PMF.map_const, PMF.pure_bind]
  have hp0 : 1 - δ ≤ (alg (fun _ => 0) 0).toReal := by
    have h := hsucc (n₀ + n₁) A₂ hA₂_norm
    rw [hA₂_approx, hrun_A₂, PMF.toOuterMeasure_apply_singleton] at h
    exact h
  -- Step 2: On the two-point instance A₁, outputting 0 fails, so failure prob ≥
  -- (n₀ / (n₀ + n₁))^m * (1 - δ)
  let A₁ := twoPointInst hd n₀ n₁
  have hfail_zero : ¬ IsApproxMean A₁ ε 0 := twoPointInst_zero_not_approx hd hn₀_pos hn₁_pos hn₁_gt
  have hA₁_fail : ((runSublinearEstimator A₁ alg).toOuterMeasure {0}).toReal ≤ δ := by
    have hsub : ({0} : Set (EuclideanSpace ℝ (Fin d))) ⊆ {c | IsApproxMean A₁ ε c}ᶜ := by
      intro c hc
      rw [Set.mem_singleton_iff] at hc
      rw [hc]
      exact hfail_zero
    have hle1 : ((runSublinearEstimator A₁ alg).toOuterMeasure {0}).toReal ≤
        ((runSublinearEstimator A₁ alg).toOuterMeasure {c | IsApproxMean A₁ ε c}ᶜ).toReal :=
      ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
        (MeasureTheory.OuterMeasure.mono _ hsub)
    have htot := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl
      (runSublinearEstimator A₁ alg) {c | IsApproxMean A₁ ε c}
    have hsuc := hsucc (n₀ + n₁) A₁ (twoPointInst_norm_le_one hd n₀ n₁)
    linarith
  let T₀ : Finset (Fin (n₀ + n₁)) := Finset.univ.filter fun i => i.val < n₀
  have hT₀_card : T₀.card = n₀ := by
    have hbij : T₀ = Finset.univ.image (Fin.castAdd n₁) := by
      ext i
      simp only [T₀, mem_filter, mem_univ, true_and, mem_image]
      constructor
      · intro hi; exact ⟨(⟨i.val, hi⟩ : Fin n₀), rfl⟩
      · rintro ⟨j, rfl⟩; exact j.isLt
    rw [hbij, Finset.card_image_of_injective _ (Fin.castAdd_injective n₀ n₁), Finset.card_univ,
      Fintype.card_fin]
  have heq_zero_set : {S : Fin m → Fin (n₀ + n₁) | (fun j => A₁ (S j)) = fun _ => 0} =
      {S : Fin m → Fin (n₀ + n₁) | ∀ j, S j ∈ T₀} := by
    ext S
    simp only [Set.mem_ofPred_eq, funext_iff, T₀, mem_filter, mem_univ, true_and]
    refine forall_congr' fun j => ?_
    unfold A₁ twoPointInst
    split_ifs with h
    · simp [h]
    · have hne : EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ) ≠ 0 := by
        intro hz
        have h1 : ‖EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ)‖ = 0 := by rw [hz, norm_zero]
        rw [norm_single_one] at h1
        norm_num at h1
      simp [h, hne]
  have hprob_all0 :
      ((Cslib.Probability.PMF.iid
        (Cslib.Probability.PMF.uniformOfFintype (Fin (n₀ + n₁))) m).toOuterMeasure
          {S | (fun j => A₁ (S j)) = fun _ => 0}).toReal =
        ((n₀ : ℝ) / (n₀ + n₁ : ℝ)) ^ m := by
    rw [heq_zero_set, prob_all_in_subset T₀, hT₀_card, Nat.cast_add]
  have hbound : ((n₀ : ℝ) / (n₀ + n₁ : ℝ)) ^ m * (1 - δ) ≤ δ := by
    have h1 := runSublinearEstimator_ge_of_tuple A₁ alg (fun _ => 0) 0
    rw [hprob_all0] at h1
    have h2 : ((n₀ : ℝ) / (n₀ + n₁ : ℝ)) ^ m * (1 - δ) ≤
        ((n₀ : ℝ) / (n₀ + n₁ : ℝ)) ^ m * (alg (fun _ => 0) 0).toReal :=
      mul_le_mul_of_nonneg_left hp0 (by positivity)
    linarith
  -- Step 3: n₀ / (n₀ + n₁) ≥ (1 + 2 ε)⁻¹ ≥ exp (-2 ε), and δ / (1 - δ) ≤ √δ for δ ≤ 1/4.
  have hbase : Real.exp (-(2 * ε)) ≤ (n₀ : ℝ) / (n₀ + n₁ : ℝ) := by
    have hexp : 1 + 2 * ε ≤ Real.exp (2 * ε) := by linarith [Real.add_one_le_exp (2 * ε)]
    rw [Real.exp_neg]
    calc (Real.exp (2 * ε))⁻¹ ≤ (1 + 2 * ε)⁻¹ :=
          (inv_le_inv₀ (Real.exp_pos _) (by positivity)).mpr hexp
      _ ≤ (n₀ : ℝ) / (n₀ + n₁ : ℝ) := by
          rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
  have hexp_le : Real.exp (-(2 * (m : ℝ) * ε)) ≤ δ / (1 - δ) := by
    have h1 : Real.exp (-(2 * (m : ℝ) * ε)) ≤ ((n₀ : ℝ) / (n₀ + n₁ : ℝ)) ^ m := by
      calc Real.exp (-(2 * (m : ℝ) * ε))
          = (Real.exp (-(2 * ε))) ^ m := by
            rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ ((n₀ : ℝ) / (n₀ + n₁ : ℝ)) ^ m :=
            pow_le_pow_left₀ (Real.exp_pos _).le hbase m
    have h2 : ((n₀ : ℝ) / (n₀ + n₁ : ℝ)) ^ m ≤ δ / (1 - δ) :=
      (le_div_iff₀ (by linarith)).mpr hbound
    exact h1.trans h2
  have hsqrt : δ / (1 - δ) ≤ Real.exp (-(1 / 2 : ℝ) * Real.log δ⁻¹) := by
    have hrhs : Real.exp (-(1 / 2 : ℝ) * Real.log δ⁻¹) = √δ := by
      rw [Real.log_inv, neg_mul_neg, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hδ0, mul_comm]
    rw [hrhs]
    have hsq : (δ / (1 - δ)) ^ 2 ≤ (√δ) ^ 2 := by
      rw [Real.sq_sqrt hδ0.le, div_pow, div_le_iff₀ (by nlinarith : (0 : ℝ) < (1 - δ) ^ 2)]
      nlinarith
    have hnn : 0 ≤ δ / (1 - δ) := div_nonneg hδ0.le (by linarith)
    nlinarith [Real.sqrt_nonneg δ]
  have hlog_ineq : -(2 * (m : ℝ) * ε) ≤ -(1 / 2 : ℝ) * Real.log δ⁻¹ :=
    Real.exp_le_exp.mp (hexp_le.trans hsqrt)
  have hmul : (1 / 4 : ℝ) * Real.log δ⁻¹ ≤ (m : ℝ) * ε := by linarith
  calc (1 / 4 : ℝ) * ε⁻¹ * Real.log δ⁻¹ = ((1 / 4 : ℝ) * Real.log δ⁻¹) / ε := by
        rw [div_eq_mul_inv]; ring
    _ ≤ ((m : ℝ) * ε) / ε := div_le_div_of_nonneg_right hmul hε.le
    _ = (m : ℝ) := mul_div_cancel_right₀ _ hε.ne'

/-- **Theorem `sec4.1_lem:eventE`** (`main.tex:747-766`, deterministic version for `δ ∈ (0, 1)`):
any deterministic `m`-sample sublinear estimator achieving `(1 + ε)`-approximation with probability
at least `1 - δ` on all unit-ball point sets satisfies `m ≥ (1 / 2) ε⁻¹ log δ⁻¹`. -/
theorem thm_lower_bound_high_prob_deterministic {d m : ℕ} (hd : 0 < d) {ε δ : ℝ}
    (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (alg : (Fin m → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d))
    (hsucc : ∀ (N : ℕ) [NeZero N] (A : Fin N → EuclideanSpace ℝ (Fin d)),
      (∀ i, ‖A i‖ ≤ 1) →
      1 - δ ≤ ((runSublinearEstimator A (fun x => PMF.pure (alg x))).toOuterMeasure
        {c | IsApproxMean A ε c}).toReal) :
    (1 / 2 : ℝ) * ε⁻¹ * Real.log δ⁻¹ ≤ m := by
  classical
  set n₀ : ℕ := ⌈ε⁻¹⌉₊
  have hn₀_pos : 0 < n₀ := Nat.ceil_pos.mpr (inv_pos.mpr hε)
  have hεn₀_ge1 : (1 : ℝ) ≤ ε * n₀ := by
    calc (1 : ℝ) = ε * ε⁻¹ := (mul_inv_cancel₀ hε.ne').symm
      _ ≤ ε * n₀ := mul_le_mul_of_nonneg_left (Nat.le_ceil _) hε.le
  set n₁ : ℕ := ⌊ε * n₀⌋₊ + 1
  have hn₁_pos : 0 < n₁ := Nat.succ_pos _
  have hn₁_gt : ε * n₀ < (n₁ : ℝ) := by
    push_cast [n₁]
    exact Nat.lt_floor_add_one _
  have hn₁_le : (n₁ : ℝ) ≤ 2 * ε * n₀ := by
    have hfl : (⌊ε * n₀⌋₊ : ℝ) ≤ ε * n₀ := Nat.floor_le (by positivity)
    push_cast [n₁]
    linarith
  have : NeZero (n₀ + n₁) := ⟨by omega⟩
  -- On the all-zeros instance A₂, since 1 - δ > 0 and alg is deterministic, alg (fun _ => 0) = 0.
  let A₂ : Fin (n₀ + n₁) → EuclideanSpace ℝ (Fin d) := fun _ => 0
  have halg0 : alg (fun _ => 0) = 0 := by
    have h := hsucc (n₀ + n₁) A₂ (fun _ => by simp [A₂])
    have hrun : runSublinearEstimator A₂ (fun x => PMF.pure (alg x)) =
        PMF.pure (alg (fun _ => 0)) := by
      unfold runSublinearEstimator
      change ((Cslib.Probability.PMF.iid
        (Cslib.Probability.PMF.uniformOfFintype (Fin (n₀ + n₁))) m).map
          (Function.const _ (fun _ => (0 : EuclideanSpace ℝ (Fin d))))).bind
            (fun x => PMF.pure (alg x)) = PMF.pure (alg (fun _ => 0))
      rw [PMF.map_const, PMF.pure_bind]
    rw [hrun] at h
    by_contra hne
    have hnot : ¬ IsApproxMean A₂ ε (alg (fun _ => 0)) := by
      rw [isApproxMean_iff_sqCost_le]
      have hmean : pointMean A₂ = 0 := by
        rw [pointMean_eq_inv_card_smul_sum]; simp [A₂]
      have hopt : optCost A₂ = 0 := by
        rw [optCost_eq_sqCost_pointMean, sqCost_eq_sum_norm_sq]; simp [A₂, hmean]
      rw [mean_variance_decomposition, hmean, hopt, zero_sub, norm_neg, mul_zero, zero_add]
      have hcard : (0 : ℝ) < Fintype.card (Fin (n₀ + n₁)) := Nat.cast_pos.mpr Fintype.card_pos
      have hpos : 0 < ‖alg (fun _ => 0)‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
      nlinarith
    have h0 : ((PMF.pure (alg (fun _ => 0))).toOuterMeasure
        {c | IsApproxMean A₂ ε c}).toReal = 0 := by
      rw [PMF.toOuterMeasure_pure_apply]
      simp [hnot]
    linarith
  let A₁ := twoPointInst hd n₀ n₁
  have hfail_zero : ¬ IsApproxMean A₁ ε 0 := twoPointInst_zero_not_approx hd hn₀_pos hn₁_pos hn₁_gt
  have hA₁_fail :
      ((runSublinearEstimator A₁ (fun x => PMF.pure (alg x))).toOuterMeasure {0}).toReal ≤ δ := by
    have hsub : ({0} : Set (EuclideanSpace ℝ (Fin d))) ⊆ {c | IsApproxMean A₁ ε c}ᶜ := by
      intro c hc
      rw [Set.mem_singleton_iff] at hc
      rw [hc]
      exact hfail_zero
    have hle1 : ((runSublinearEstimator A₁ (fun x => PMF.pure (alg x))).toOuterMeasure {0}).toReal ≤
        ((runSublinearEstimator A₁ (fun x => PMF.pure (alg x))).toOuterMeasure
          {c | IsApproxMean A₁ ε c}ᶜ).toReal :=
      ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
        (MeasureTheory.OuterMeasure.mono _ hsub)
    have htot := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl
      (runSublinearEstimator A₁ (fun x => PMF.pure (alg x))) {c | IsApproxMean A₁ ε c}
    have hsuc := hsucc (n₀ + n₁) A₁ (twoPointInst_norm_le_one hd n₀ n₁)
    linarith
  let T₀ : Finset (Fin (n₀ + n₁)) := Finset.univ.filter fun i => i.val < n₀
  have hT₀_card : T₀.card = n₀ := by
    have hbij : T₀ = Finset.univ.image (Fin.castAdd n₁) := by
      ext i
      simp only [T₀, mem_filter, mem_univ, true_and, mem_image]
      constructor
      · intro hi; exact ⟨(⟨i.val, hi⟩ : Fin n₀), rfl⟩
      · rintro ⟨j, rfl⟩; exact j.isLt
    rw [hbij, Finset.card_image_of_injective _ (Fin.castAdd_injective n₀ n₁), Finset.card_univ,
      Fintype.card_fin]
  have heq_zero_set : {S : Fin m → Fin (n₀ + n₁) | (fun j => A₁ (S j)) = fun _ => 0} =
      {S : Fin m → Fin (n₀ + n₁) | ∀ j, S j ∈ T₀} := by
    ext S
    simp only [Set.mem_ofPred_eq, funext_iff, T₀, mem_filter, mem_univ, true_and]
    refine forall_congr' fun j => ?_
    unfold A₁ twoPointInst
    split_ifs with h
    · simp [h]
    · have hne : EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ) ≠ 0 := by
        intro hz
        have h1 : ‖EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ)‖ = 0 := by rw [hz, norm_zero]
        rw [norm_single_one] at h1
        norm_num at h1
      simp [h, hne]
  have hbound : ((n₀ : ℝ) / (n₀ + n₁ : ℝ)) ^ m ≤ δ := by
    have h1 := runSublinearEstimator_ge_of_tuple A₁ (fun x => PMF.pure (alg x)) (fun _ => 0) 0
    rw [heq_zero_set, prob_all_in_subset T₀, hT₀_card, Nat.cast_add, halg0, PMF.pure_apply_self,
      ENNReal.toReal_one, mul_one] at h1
    linarith
  have hbase : Real.exp (-(2 * ε)) ≤ (n₀ : ℝ) / (n₀ + n₁ : ℝ) := by
    have hexp : 1 + 2 * ε ≤ Real.exp (2 * ε) := by linarith [Real.add_one_le_exp (2 * ε)]
    rw [Real.exp_neg]
    calc (Real.exp (2 * ε))⁻¹ ≤ (1 + 2 * ε)⁻¹ :=
          (inv_le_inv₀ (Real.exp_pos _) (by positivity)).mpr hexp
      _ ≤ (n₀ : ℝ) / (n₀ + n₁ : ℝ) := by
          rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
  have hexp_le : Real.exp (-(2 * (m : ℝ) * ε)) ≤ Real.exp (-Real.log δ⁻¹) := by
    rw [Real.log_inv, neg_neg, Real.exp_log hδ0]
    calc Real.exp (-(2 * (m : ℝ) * ε))
        = (Real.exp (-(2 * ε))) ^ m := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ ((n₀ : ℝ) / (n₀ + n₁ : ℝ)) ^ m := pow_le_pow_left₀ (Real.exp_pos _).le hbase m
      _ ≤ δ := hbound
  have hlog_ineq : -(2 * (m : ℝ) * ε) ≤ -Real.log δ⁻¹ := Real.exp_le_exp.mp hexp_le
  have hmul : (1 / 2 : ℝ) * Real.log δ⁻¹ ≤ (m : ℝ) * ε := by linarith
  calc (1 / 2 : ℝ) * ε⁻¹ * Real.log δ⁻¹ = ((1 / 2 : ℝ) * Real.log δ⁻¹) / ε := by
        rw [div_eq_mul_inv]; ring
    _ ≤ ((m : ℝ) * ε) / ε := div_le_div_of_nonneg_right hmul hε.le
    _ = (m : ℝ) := mul_div_cancel_right₀ _ hε.ne'

/-- **Theorem `sec4.2_lem:eventE`** (`main.tex:774-788`, hard-instance form):
for all `ε, δ ∈ (0, 1)`, `d ≥ 1`, and any sample size `s ≥ 1` with `s < (1 / 16) ε⁻¹ δ⁻¹`, there
exists a finite point set `A` in the closed unit ball of `ℝ^d` on which the empirical mean of `s`
i.i.d. uniform samples fails to be a `(1 + ε)`-approximate mean with probability strictly greater
than `δ`. -/
theorem exists_hard_instance_empirical_mean {d s : ℕ} (hd : 0 < d) (hs : 0 < s)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hs_lt : (s : ℝ) < (1 / 16 : ℝ) * ε⁻¹ * δ⁻¹) :
    ∃ (N : ℕ) (_ : NeZero N) (A : Fin N → EuclideanSpace ℝ (Fin d)),
      (∀ i, ‖A i‖ ≤ 1) ∧
      ((Cslib.Probability.PMF.uniformOfFintype (Fin s → Fin N)).toOuterMeasure
        {S | IsApproxMean A ε (empiricalMean A S)}).toReal < 1 - δ := by
  classical
  set e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := norm_single_one ⟨0, hd⟩
  by_cases hsmall : 2 * (s : ℝ) * ε < 1
  · -- Case 1: s < 1 / (2 ε). Place 1 point at e₀ and 2s - 1 points at 0; EVERY sample fails!
    set N : ℕ := 2 * s
    have hN_pos : 0 < N := by omega
    have : NeZero N := ⟨hN_pos.ne'⟩
    let i0 : Fin N := ⟨0, hN_pos⟩
    let A : Fin N → EuclideanSpace ℝ (Fin d) := fun i => if i = i0 then e₀ else 0
    refine ⟨N, inferInstance, A, fun i => by unfold A; split_ifs <;> simp [he₀_norm], ?_⟩
    have hsumA : ∑ i : Fin N, A i = e₀ := by
      unfold A
      simp [Finset.sum_ite_eq']
    have hmean : pointMean A = ((N : ℝ)⁻¹) • e₀ := by
      rw [pointMean_eq_inv_card_smul_sum, hsumA, Fintype.card_fin]
    have hopt : optCost A = (1 - (N : ℝ)⁻¹) := by
      have hsq0 : sqCost A 0 = 1 := by
        rw [sqCost_eq_sum_norm_sq]
        unfold A
        rw [Finset.sum_eq_single i0]
        · simp [he₀_norm]
        · intro b _ hb; simp [hb]
        · intro h; exact absurd (mem_univ i0) h
      have hmv := mean_variance_decomposition A 0
      rw [hsq0, Fintype.card_fin, sub_zero, hmean, norm_smul, Real.norm_eq_abs, he₀_norm, mul_one,
        abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))] at hmv
      have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
      have hsimp : (N : ℝ) * ((N : ℝ)⁻¹) ^ 2 = (N : ℝ)⁻¹ := by field_simp
      linarith
    have hfail_all : ∀ S : Fin s → Fin N, ¬ IsApproxMean A ε (empiricalMean A S) := by
      intro S
      rw [isApproxMean_iff_norm_sub_le A hε0.le]
      push Not
      let K : ℕ := (Finset.univ.filter fun j : Fin s => S j = i0).card
      have hemp : empiricalMean A S = ((K : ℝ) / s) • e₀ := by
        rw [empiricalMean_eq_inv_smul_sum]
        unfold A
        have hsum : ∑ j : Fin s, (if S j = i0 then e₀ else 0) = (K : ℝ) • e₀ := by
          rw [← Finset.sum_filter, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ]
        rw [hsum, smul_smul, div_eq_inv_mul]
      have hdiff : empiricalMean A S - pointMean A = (((K : ℝ) / s) - (N : ℝ)⁻¹) • e₀ := by
        rw [hemp, hmean, sub_smul]
      rw [hdiff, norm_smul, Real.norm_eq_abs, he₀_norm, mul_one]
      have hN_eq : (N : ℝ) = 2 * (s : ℝ) := by push_cast [N]; ring
      have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
      have hge_abs : (1 / (2 * (s : ℝ))) ≤ |(K : ℝ) / s - (N : ℝ)⁻¹| := by
        rw [hN_eq]
        have hfrac : (K : ℝ) / s - (2 * (s : ℝ))⁻¹ = ((2 * (K : ℝ) - 1) / (2 * (s : ℝ))) := by
          field_simp
        rw [hfrac, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * s)]
        have h2K : (1 : ℝ) ≤ |2 * (K : ℝ) - 1| := by
          rcases Nat.eq_zero_or_pos K with hK0 | hKpos
          · rw [hK0]; norm_num
          · have h1 : (1 : ℝ) ≤ K := by exact_mod_cast hKpos
            rw [abs_of_nonneg (by linarith)]
            linarith
        exact div_le_div_of_nonneg_right h2K (by positivity)
      have hsq_gt : ε * optCost A / Fintype.card (Fin N) < (1 / (2 * (s : ℝ))) ^ 2 := by
        rw [Fintype.card_fin, hopt, hN_eq]
        have h1 : 1 - (2 * (s : ℝ))⁻¹ < 1 := by
          have : (0 : ℝ) < (2 * (s : ℝ))⁻¹ := by positivity
          linarith
        have h2 : ε * (1 - (2 * (s : ℝ))⁻¹) / (2 * (s : ℝ)) < ε / (2 * (s : ℝ)) := by
          apply div_lt_div_of_pos_right _ (by positivity)
          nlinarith
        have h3 : ε / (2 * (s : ℝ)) < (1 / (2 * (s : ℝ))) ^ 2 := by
          rw [div_pow, one_pow, div_lt_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        exact h2.trans h3
      have hsqrt_lt : √(ε * optCost A / Fintype.card (Fin N)) < 1 / (2 * (s : ℝ)) := by
        have hnn : 0 ≤ ε * optCost A / Fintype.card (Fin N) :=
          div_nonneg (mul_nonneg hε0.le (optCost_nonneg A)) (Nat.cast_nonneg _)
        calc √(ε * optCost A / Fintype.card (Fin N))
            < √((1 / (2 * (s : ℝ))) ^ 2) := Real.sqrt_lt_sqrt hnn hsq_gt
          _ = 1 / (2 * (s : ℝ)) := Real.sqrt_sq (by positivity)
      exact lt_of_lt_of_le hsqrt_lt hge_abs
    have hempty : {S : Fin s → Fin N | IsApproxMean A ε (empiricalMean A S)} = ∅ := by
      ext S
      simp [hfail_all S]
    rw [hempty, Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite]
    simp only [Set.mem_empty_iff_false, ↓reduceIte, mul_zero, Finset.sum_const_zero]
    linarith
  · -- Case 2: 2 s ε ≥ 1. Place 1 point at +e₀, 1 point at -e₀, and N - 2 points at 0,
    -- where N = 2 * ⌈4 s^2 ε⌉₊ (paper's symmetric 3-point construction, main.tex:782).
    push Not at hsmall
    have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
    have h4_ge2 : (2 : ℝ) ≤ 4 * (s : ℝ) ^ 2 * ε := by
      have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
      nlinarith
    set M : ℕ := ⌈4 * (s : ℝ) ^ 2 * ε⌉₊
    have hM_ge2 : 2 ≤ M := by
      have h1 : (2 : ℝ) ≤ M := h4_ge2.trans (Nat.le_ceil _)
      exact_mod_cast h1
    have hM_ge : 4 * (s : ℝ) ^ 2 * ε ≤ M := Nat.le_ceil _
    have hM_le : (M : ℝ) ≤ 8 * (s : ℝ) ^ 2 * ε := by
      have h1 : (M : ℝ) < 4 * (s : ℝ) ^ 2 * ε + 1 := Nat.ceil_lt_add_one (by positivity)
      linarith
    set N : ℕ := 2 * M
    have hN_ge4 : 4 ≤ N := by omega
    have : NeZero N := ⟨by omega⟩
    let i_pos : Fin N := ⟨0, by omega⟩
    let i_neg : Fin N := ⟨1, by omega⟩
    have hi_ne : i_pos ≠ i_neg := by simp [i_pos, i_neg]
    let A : Fin N → EuclideanSpace ℝ (Fin d) :=
      fun i => if i = i_pos then e₀ else if i = i_neg then -e₀ else 0
    refine ⟨N, inferInstance, A, ?_, ?_⟩
    · intro i
      unfold A
      split_ifs <;> simp [he₀_norm]
    · have hsumA : ∑ i : Fin N, A i = 0 := by
        unfold A
        rw [← Finset.add_sum_erase _ _ (mem_univ i_pos)]
        simp only [↓reduceIte]
        have hmem_neg : i_neg ∈ Finset.univ.erase i_pos :=
          Finset.mem_erase.mpr ⟨hi_ne.symm, mem_univ _⟩
        rw [← Finset.add_sum_erase _ _ hmem_neg]
        have hrest : ∑ i ∈ (Finset.univ.erase i_pos).erase i_neg,
            (if i = i_pos then e₀ else if i = i_neg then -e₀ else 0) = 0 := by
          refine Finset.sum_eq_zero fun i hi => ?_
          have h1 : i ≠ i_neg := (Finset.mem_erase.mp hi).1
          have h2 : i ≠ i_pos := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
          simp [h1, h2]
        simp [hi_ne.symm, hrest]
      have hmean : pointMean A = 0 := by
        rw [pointMean_eq_inv_card_smul_sum, hsumA, smul_zero]
      have hopt : optCost A = 2 := by
        rw [optCost_eq_sqCost_pointMean, sqCost_eq_sum_norm_sq, hmean]
        unfold A
        simp only [sub_zero]
        rw [← Finset.add_sum_erase _ _ (mem_univ i_pos)]
        simp only [↓reduceIte, he₀_norm, one_pow]
        have hmem_neg : i_neg ∈ Finset.univ.erase i_pos :=
          Finset.mem_erase.mpr ⟨hi_ne.symm, mem_univ _⟩
        rw [← Finset.add_sum_erase _ _ hmem_neg]
        have hrest : ∑ i ∈ (Finset.univ.erase i_pos).erase i_neg,
            ‖if i = i_pos then e₀ else if i = i_neg then -e₀ else 0‖ ^ 2 = 0 := by
          refine Finset.sum_eq_zero fun i hi => ?_
          have h1 : i ≠ i_neg := (Finset.mem_erase.mp hi).1
          have h2 : i ≠ i_pos := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
          simp [h1, h2]
        simp only [hi_ne.symm, ↓reduceIte, norm_neg, he₀_norm, one_pow, hrest, add_zero]
        norm_num
      -- Event E₁: exactly one draw hits {i_pos, i_neg}, all remaining s - 1 draws hit 0
      let T₁ : Finset (Fin N) := {i_pos, i_neg}
      let T₀ : Finset (Fin N) := Finset.univ \ T₁
      have hdisj : Disjoint T₀ T₁ := Finset.sdiff_disjoint
      have hT₁_card : T₁.card = 2 := Finset.card_pair hi_ne
      have hT₀_card : T₀.card = N - 2 := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hT₁_card]
      -- Every sample in E₁ has ‖empiricalMean A S‖ = 1/s, which strictly fails (1 + ε)-approx.
      have hsub : {S : Fin s → Fin N | ∃ j₀ : Fin s, S j₀ ∈ T₁ ∧ ∀ j ≠ j₀, S j ∈ T₀} ⊆
          {S : Fin s → Fin N | IsApproxMean A ε (empiricalMean A S)}ᶜ := by
        rintro S ⟨j₀, hj₀, hrest⟩
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq]
        rw [isApproxMean_iff_norm_sub_le A hε0.le, hmean, sub_zero, hopt, Fintype.card_fin]
        push Not
        have hsumS : ∑ j : Fin s, A (S j) = A (S j₀) := by
          refine Finset.sum_eq_single j₀ (fun j _ hne => ?_) (fun h => absurd (mem_univ j₀) h)
          have hnot : S j ∉ T₁ := (Finset.mem_sdiff.mp (hrest j hne)).2
          have h1 : S j ≠ i_pos := fun heq => hnot (by simp [T₁, heq])
          have h2 : S j ≠ i_neg := fun heq => hnot (by simp [T₁, heq])
          simp [A, h1, h2]
        have hnormA : ‖A (S j₀)‖ = 1 := by
          have hmem : S j₀ = i_pos ∨ S j₀ = i_neg := by simpa [T₁] using hj₀
          rcases hmem with h | h <;> simp [A, h, hi_ne.symm, he₀_norm]
        have hemp_norm : ‖empiricalMean A S‖ = (s : ℝ)⁻¹ := by
          rw [empiricalMean_eq_inv_smul_sum, hsumS, norm_smul, Real.norm_eq_abs, hnormA, mul_one,
            abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg s))]
        rw [hemp_norm]
        have hN_eq : (N : ℝ) = 2 * (M : ℝ) := by push_cast [N]; ring
        have hsq_lt : ε * 2 / (N : ℝ) < ((s : ℝ)⁻¹) ^ 2 := by
          rw [hN_eq, inv_pow, inv_eq_one_div, div_lt_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        calc √(ε * 2 / (N : ℝ)) < √(((s : ℝ)⁻¹) ^ 2) := Real.sqrt_lt_sqrt (by positivity) hsq_lt
          _ = (s : ℝ)⁻¹ := Real.sqrt_sq (inv_nonneg.mpr (Nat.cast_nonneg s))
      have hfail_ge :
          (s : ℝ) * ((2 : ℝ) / N) * (((N - 2 : ℕ) : ℝ) / N) ^ (s - 1) ≤
            ((Cslib.Probability.PMF.uniformOfFintype (Fin s → Fin N)).toOuterMeasure
              {S | IsApproxMean A ε (empiricalMean A S)}ᶜ).toReal := by
        have hprob := prob_exactly_one_in_subset (s := s) hdisj
        rw [hT₁_card, hT₀_card, Nat.cast_ofNat] at hprob
        rw [← hprob]
        exact ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
          (MeasureTheory.OuterMeasure.mono _ hsub)
      -- Bernoulli's inequality: (1 - q)^(s - 1) ≥ 1 - (s - 1) * q ≥ 1 - s * q
      set q : ℝ := (2 : ℝ) / N
      have hq_eq : q = (M : ℝ)⁻¹ := by
        dsimp only [q]
        have hN_eq : (N : ℝ) = 2 * (M : ℝ) := by push_cast [N]; ring
        rw [hN_eq]
        field_simp
      have hbase_eq : (((N - 2 : ℕ) : ℝ) / N) = 1 - q := by
        have hsub_cast : ((N - 2 : ℕ) : ℝ) = (N : ℝ) - 2 := by
          rw [Nat.cast_sub (by omega)]; norm_num
        rw [hsub_cast, sub_div, div_self (by positivity : (N : ℝ) ≠ 0)]
      have hq_le1 : q ≤ 1 := by
        rw [hq_eq]
        have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast (by omega : 1 ≤ M)
        exact inv_le_one_of_one_le₀ hM1
      have hbern : 1 - (s : ℝ) * q ≤ (1 - q) ^ (s - 1) := by
        have h1 : 1 - ((s - 1 : ℕ) : ℝ) * q ≤ (1 - q) ^ (s - 1) := by
          have hb := one_add_mul_sub_le_pow (a := 1 - q) (by linarith) (s - 1)
          linarith
        have h2 : ((s - 1 : ℕ) : ℝ) ≤ (s : ℝ) := by exact_mod_cast Nat.sub_le s 1
        have hq_nn : 0 ≤ q := by positivity
        nlinarith
      have hsq_le_half : (s : ℝ) * q ≤ 1 / 2 := by
        rw [hq_eq, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
        nlinarith
      have hsq_ge : 1 / (8 * (s : ℝ) * ε) ≤ (s : ℝ) * q := by
        rw [hq_eq, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      have hdelta_lt : δ < (s : ℝ) * q * (1 - (s : ℝ) * q) := by
        have h1 : 1 / (16 * (s : ℝ) * ε) ≤ (s : ℝ) * q * (1 - (s : ℝ) * q) := by
          have : (1 / 2 : ℝ) ≤ 1 - (s : ℝ) * q := by linarith
          calc 1 / (16 * (s : ℝ) * ε) = (1 / (8 * (s : ℝ) * ε)) * (1 / 2) := by ring
            _ ≤ ((s : ℝ) * q) * (1 - (s : ℝ) * q) :=
                mul_le_mul hsq_ge this (by norm_num) (by positivity)
        have h2 : δ < 1 / (16 * (s : ℝ) * ε) := by
          rw [lt_div_iff₀ (by positivity)]
          have h3 : (s : ℝ) * (16 * ε * δ) < 1 := by
            have hmul := mul_lt_mul_of_pos_right hs_lt (by positivity : (0 : ℝ) < 16 * ε * δ)
            have hrhs : (1 / 16 : ℝ) * ε⁻¹ * δ⁻¹ * (16 * ε * δ) = 1 := by field_simp
            linarith
          linarith
        exact lt_of_lt_of_le h2 h1
      have hfail_gt : δ < ((Cslib.Probability.PMF.uniformOfFintype (Fin s → Fin N)).toOuterMeasure
          {S | IsApproxMean A ε (empiricalMean A S)}ᶜ).toReal := by
        rw [hbase_eq] at hfail_ge
        have hstep : (s : ℝ) * q * (1 - (s : ℝ) * q) ≤ (s : ℝ) * q * (1 - q) ^ (s - 1) :=
          mul_le_mul_of_nonneg_left hbern (by positivity)
        exact lt_of_lt_of_le (hdelta_lt.trans_le hstep) hfail_ge
      have htot := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl
        (Cslib.Probability.PMF.uniformOfFintype (Fin s → Fin N))
        {S | IsApproxMean A ε (empiricalMean A S)}
      linarith

/-- **Theorem `sec4.2_lem:eventE`** (`main.tex:774-788`, sample-complexity lower bound form):
for all `ε, δ ∈ (0, 1)` and `d ≥ 1`, if the empirical mean of `s ≥ 1` i.i.d. uniform samples is a
`(1 + ε)`-approximate Euclidean mean with probability at least `1 - δ` on every finite point set
in the closed unit ball of `ℝ^d`, then `s ≥ (1 / 16) ε⁻¹ δ⁻¹`. -/
theorem thm_lower_bound_empirical_mean {d s : ℕ} (hd : 0 < d) (hs : 0 < s)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hsucc : ∀ (N : ℕ) [NeZero N] (A : Fin N → EuclideanSpace ℝ (Fin d)),
      (∀ i, ‖A i‖ ≤ 1) →
      1 - δ ≤ ((Cslib.Probability.PMF.uniformOfFintype (Fin s → Fin N)).toOuterMeasure
        {S | IsApproxMean A ε (empiricalMean A S)}).toReal) :
    (1 / 16 : ℝ) * ε⁻¹ * δ⁻¹ ≤ s := by
  by_contra hlt
  push Not at hlt
  obtain ⟨N, hNe, A, hnorm, hfail⟩ :=
    exists_hard_instance_empirical_mean hd hs hε0 hε1 hδ0 hδ1 hlt
  exact absurd (hsucc N A hnorm) (not_le.mpr hfail)

end LowerBoundTheorems

end Papers.arxiv_2406_05254
