module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuan Du Trinh, Nengkun Yu, "Adaptivity is
   not helpful for Pauli channel learning", arXiv:2403.09033, https://arxiv.org/abs/2403.09033,
   DOI: https://doi.org/10.22331/q-2025-09-24-1864. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_09033.Defs
import CslibFrontier.Probability.IID
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2403_09033.JacksonL1Regime2
import Papers.arxiv_2403_09033.JacksonNoisePairs
import Papers.arxiv_2403_09033.MomentMatching

/-!
# Sharp Information-Theoretic Lower Bound for `ℓ₁`-Distance Estimation (Lemma 7)

This module proves the sharp `Ω(k / (ε² log k))` sample-complexity lower bound of Lemma 7
(`main.tex:660`) for estimating `lpDist 1 P₁ P₂` from independent samples of `P₁` and `P₂` over
`Fin k`, uniformly across all `0 < ε ≤ 1 / 16384²`:

- Fix `P₁ = uniformOfFintype (Fin k)` and reduce any two-sample estimator `E` to a single-sample
  test `T` against `P₂` by averaging over `x ~ iid P₁ N`.
- **Regime 1 (`0 < ε ≤ 1 / (4096 * d)`)**: instantiate `l1_jackson_pair_regime1` with Poisson
  center `μ₀ = lam` and deviation `D = lam * (2048 * ε * d)`, giving `lam = Θ(1 / (ε² d))`.
- **Regime 2 (`1 / (4096 * d) < ε ≤ 1 / 16384²`)**: instantiate `l1_jackson_pair_regime2` with
  Poisson center `μ₀ = D = lam * M / 2` where `M = 32 * (16384 * ε * d)²`, again giving
  `lam = Θ(1 / (ε² d))`.
- Apply `momentMatching_lower_bound_engine` and `prodPrior_chebyshev` in both regimes.
-/

open scoped BigOperators
open Cslib.Probability Cslib.Probability.PMF

namespace Papers.arxiv_2403_09033

public section

private lemma half_le_log_two_l1 : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (1 / 2 : ℝ))
  rw [one_div, Real.log_inv] at h
  linarith

private lemma log_le_mul_rpow_l1 {x a : ℝ} (hx : 1 ≤ x) (ha : 0 < a) :
    Real.log x ≤ a * x ^ (1 / a) := by
  have hxpos : 0 < x := by linarith
  have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hxpos (1 / a))
  rw [Real.log_rpow hxpos] at h1
  have hmul := mul_le_mul_of_nonneg_left h1 ha.le
  have hcancel : a * (1 / a * Real.log x) = Real.log x := by field_simp [ha.ne']
  linarith

private lemma rpow_ge_of_pow_two_le_l1 {k m n : ℕ} (hk : 2 ^ m ≤ k) {α : ℝ} (hα : 0 ≤ α)
    (hmn : (n : ℝ) ≤ (m : ℝ) * α) : (2 : ℝ) ^ n ≤ (k : ℝ) ^ α := by
  have hk_real : (2 : ℝ) ^ m ≤ (k : ℝ) := by exact_mod_cast hk
  calc (2 : ℝ) ^ n = (2 : ℝ) ^ (n : ℝ) := (Real.rpow_natCast 2 n).symm
    _ ≤ (2 : ℝ) ^ ((m : ℝ) * α) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hmn
    _ = ((2 : ℝ) ^ (m : ℝ)) ^ α := Real.rpow_mul (by norm_num) (m : ℝ) α
    _ = ((2 : ℝ) ^ m) ^ α := by rw [Real.rpow_natCast]
    _ ≤ (k : ℝ) ^ α := Real.rpow_le_rpow (by positivity) hk_real hα

private lemma sum_paired_iid_indicator_eq_toOuterMeasure {α : Type*} [Fintype α] {N : ℕ}
    (P₁ P₂ : PMF α) (A : (Fin N → α) × (Fin N → α) → Prop) [DecidablePred A] :
    ∑ x : Fin N → α, ∑ y : Fin N → α,
        (iid P₁ N x).toReal * (iid P₂ N y).toReal * (if A (x, y) then (1 : ℝ) else 0) =
      (((iid P₁ N).bind fun x => (iid P₂ N).map fun y => (x, y)).toOuterMeasure
        {xy | A xy}).toReal := by
  classical
  let μ := (iid P₁ N).bind fun x => (iid P₂ N).map fun y => (x, y)
  have hμ : ∀ x y : Fin N → α, (μ (x, y)).toReal = (iid P₁ N x).toReal * (iid P₂ N y).toReal := by
    intro x y
    have hval : μ (x, y) = iid P₁ N x * iid P₂ N y := by
      dsimp only [μ]
      rw [PMF.bind_apply, tsum_fintype, Finset.sum_eq_single x]
      · rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single y]
        · simp
        · intro y' _ hy'
          have hne : (x, y) ≠ (x, y') := fun h => hy' (congrArg Prod.snd h).symm
          simp [hne]
        · simp
      · intro x' _ hx'
        have h0 : (PMF.map (fun y' => (x', y')) (iid P₂ N)) (x, y) = 0 := by
          rw [PMF.map_apply, tsum_fintype]
          refine Finset.sum_eq_zero fun y' _ => ?_
          have hne : (x, y) ≠ (x', y') := fun h => hx' (congrArg Prod.fst h).symm
          simp [hne]
        rw [h0, mul_zero]
      · simp
    rw [hval, ENNReal.toReal_mul]
  change _ = (μ.toOuterMeasure {xy | A xy}).toReal
  rw [PMF.toOuterMeasure_apply_fintype, ENNReal.toReal_sum (fun xy _ => by
    by_cases hxy : A xy
    · rw [Set.indicator_of_mem hxy]; exact PMF.apply_ne_top _ _
    · rw [Set.indicator_of_notMem hxy]; exact ENNReal.zero_ne_top)]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  by_cases hxy : A (x, y)
  · simp only [hxy, ↓reduceIte, mul_one, Set.indicator_of_mem (Set.mem_ofPred.mpr hxy), hμ x y]
  · simp only [hxy, ↓reduceIte, mul_zero,
      Set.indicator_of_notMem (show (x, y) ∉ {xy | A xy} from hxy), ENNReal.toReal_zero]

/-- Exact perturbation bound for `lpDist 1 (uniformOfFintype (Fin k)) Pω` relative to
`(∑ i, |v (ω i) - 1|) / k`: error is at most `|∑ i, v (ω i) - k| / k`. -/
private lemma abs_lpDist_uniform_pmfOfWeights_sub_le {k : ℕ} [Nonempty (Fin k)] (hk : 1 ≤ k)
    (w : Fin k → ℝ) (hw : ∀ i, 0 ≤ w i) (hS : 0 < ∑ i : Fin k, w i) :
    |lpDist 1 (uniformOfFintype (Fin k)) (pmfOfWeights w hw hS) -
        (∑ i : Fin k, |w i - 1|) / (k : ℝ)| ≤
      |(∑ i : Fin k, w i) - (k : ℝ)| / (k : ℝ) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  set S : ℝ := ∑ i : Fin k, w i
  have hlp : lpDist 1 (uniformOfFintype (Fin k)) (pmfOfWeights w hw hS) =
      ∑ i : Fin k, |w i / S - 1 / (k : ℝ)| := by
    rw [lpDist_one_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pmfOfWeights_toReal w hw hS i, uniformOfFintype_apply, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, Fintype.card_fin, one_div, abs_sub_comm]
  have htarget : (∑ i : Fin k, |w i - 1|) / (k : ℝ) =
    ∑ i : Fin k, |w i / (k : ℝ) - 1 / (k : ℝ)| := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← sub_div, abs_div, abs_of_pos hk_pos]
  rw [hlp, htarget, ← Finset.sum_sub_distrib]
  calc |∑ i : Fin k, (|w i / S - 1 / (k : ℝ)| - |w i / (k : ℝ) - 1 / (k : ℝ)|)|
      ≤ ∑ i : Fin k, abs (|w i / S - 1 / (k : ℝ)| - |w i / (k : ℝ) - 1 / (k : ℝ)|) :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin k, |(w i / S - 1 / (k : ℝ)) - (w i / (k : ℝ) - 1 / (k : ℝ))| :=
        Finset.sum_le_sum fun i _ => abs_abs_sub_abs_le_abs_sub _ _
    _ = ∑ i : Fin k, w i * (|S - (k : ℝ)| / (S * (k : ℝ))) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have hdiff : (w i / S - 1 / (k : ℝ)) - (w i / (k : ℝ) - 1 / (k : ℝ)) =
            -(w i * ((S - (k : ℝ)) / (S * (k : ℝ)))) := by
          field_simp [hS.ne', hk_pos.ne']; ring
        rw [hdiff, abs_neg, abs_mul, abs_of_nonneg (hw i), abs_div,
          abs_of_pos (mul_pos hS hk_pos)]
    _ = S * (|S - (k : ℝ)| / (S * (k : ℝ))) := by rw [← Finset.sum_mul]
    _ = |S - (k : ℝ)| / (k : ℝ) := by field_simp [hS.ne', hk_pos.ne']

/-- Unified moment-matching contradiction engine for `ℓ₁`-distance estimation from any
`d`-moment-matching pair `(μP, μM, v)` on `Fin (6 * d)` with mean `1`, gap `≥ 4 ε`,
and Poisson parameters `(lam, μ₀, D, μ_min)`. -/
private lemma l1_lower_from_jackson_pair {k d N : ℕ} (hk : 1 ≤ k) (_hd : 1 ≤ d)
    {ε lam μ₀ D μ_min M_var : ℝ} (hε0 : 0 < ε) (hε_le_half : ε ≤ 1 / 2)
    (hlam_pos : 0 < lam) (hμ₀_pos : 0 < μ₀) (_hM_nn : 0 ≤ M_var)
    {μP μM v : Fin (6 * d) → ℝ}
    (hμP : ∀ j, 0 ≤ μP j) (hsumP : ∑ j : Fin (6 * d), μP j = 1)
    (hμM : ∀ j, 0 ≤ μM j) (hsumM : ∑ j : Fin (6 * d), μM j = 1)
    (hv_nn : ∀ j, 0 ≤ v j)
    (hmeanP : ∑ j : Fin (6 * d), μP j * v j = 1)
    (hmeanM : ∑ j : Fin (6 * d), μM j * v j = 1)
    (hmom : ∀ r ≤ d, ∑ j : Fin (6 * d), μP j * v j ^ r = ∑ j : Fin (6 * d), μM j * v j ^ r)
    (hgap : 4 * ε ≤ (∑ j : Fin (6 * d), μM j * |v j - 1|) -
        (∑ j : Fin (6 * d), μP j * |v j - 1|))
    (hbound : ∀ j, |lam * v j - μ₀| ≤ D)
    (hcond : 4 * Real.exp 1 * D ^ 2 ≤ ((d : ℝ) + 1) * μ₀)
    (hvar_v : ∀ j, |v j - 1| ≤ M_var)
    (hcheb_small : 4 * M_var ^ 2 / (ε ^ 2 * (k : ℝ)) ≤ 1 / 100)
    (hlam_min : μ_min ≤ (3 / 4 : ℝ) * (k : ℝ) * lam)
    (h2N : 2 * (N : ℝ) ≤ μ_min)
    (hμ_ge : 1200 ≤ μ_min)
    (hk_pow : (k : ℝ) * (3 * (1 / 2 : ℝ) ^ (d + 1)) ≤ 1 / 100)
    {E : (Fin N → Fin k) → (Fin N → Fin k) → ℝ}
    (hE : IsL1DistanceEstimator E ε (1 / 8)) : False := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  let P₁ : PMF (Fin k) := uniformOfFintype (Fin k)
  let aP_val : ℝ := ∑ j : Fin (6 * d), μP j * |v j - 1|
  let aM_val : ℝ := ∑ j : Fin (6 * d), μM j * |v j - 1|
  let τ : ℝ := (aP_val + aM_val) / 2
  let T : (Fin N → Fin k) → ℝ := fun y =>
    ∑ x : Fin N → Fin k, (iid P₁ N x).toReal * (if E x y < τ then (1 : ℝ) else 0)
  have hT : ∀ y, 0 ≤ T y ∧ T y ≤ 1 := fun y => by
    dsimp only [T]
    refine ⟨Finset.sum_nonneg fun x _ =>
      mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> norm_num), ?_⟩
    calc ∑ x : Fin N → Fin k, (iid P₁ N x).toReal * (if E x y < τ then (1 : ℝ) else 0)
        ≤ ∑ x : Fin N → Fin k, (iid P₁ N x).toReal * 1 :=
          Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (by split_ifs <;> norm_num)
            ENNReal.toReal_nonneg
      _ = 1 := by simp only [mul_one]; exact sum_toReal (iid P₁ N)
  let GP : (Fin k → Fin (6 * d)) → Prop := fun ω =>
    |(∑ i : Fin k, v (ω i)) - (k : ℝ)| < ε * (k : ℝ) / 2 ∧
    |(∑ i : Fin k, |v (ω i) - 1|) - (k : ℝ) * aP_val| < ε * (k : ℝ) / 2
  let GM : (Fin k → Fin (6 * d)) → Prop := fun ω =>
    |(∑ i : Fin k, v (ω i)) - (k : ℝ)| < ε * (k : ℝ) / 2 ∧
    |(∑ i : Fin k, |v (ω i) - 1|) - (k : ℝ) * aM_val| < ε * (k : ℝ) / 2
  have hS_ge : ∀ (ω : Fin k → Fin (6 * d)), |(∑ i : Fin k, v (ω i)) - (k : ℝ)| < ε * (k : ℝ) / 2 →
      (3 / 4 : ℝ) * (k : ℝ) ≤ ∑ i : Fin k, v (ω i) := fun ω h => by
    have h1 := (abs_lt.mp h).1
    nlinarith [hε_le_half, hk_pos]
  have hGP_S : ∀ ω, GP ω → 0 < ∑ i : Fin k, v (ω i) := fun ω hω =>
    lt_of_lt_of_le (by positivity) (hS_ge ω hω.1)
  have hGM_S : ∀ ω, GM ω → 0 < ∑ i : Fin k, v (ω i) := fun ω hω =>
    lt_of_lt_of_le (by positivity) (hS_ge ω hω.1)
  have hGP_lam : ∀ ω, GP ω →
      2 * (N : ℝ) ≤ lam * ∑ i : Fin k, v (ω i) ∧ μ_min ≤ lam * ∑ i : Fin k, v (ω i) :=
        fun ω hω => by
    have hprod : μ_min ≤ lam * ∑ i : Fin k, v (ω i) := by
      have h1 := hS_ge ω hω.1
      have h2 := mul_le_mul_of_nonneg_left h1 hlam_pos.le
      linarith only [hlam_min, h2]
    exact ⟨h2N.trans hprod, hprod⟩
  rw [isL1DistanceEstimator_iff] at hE
  have hGP_acc : ∀ ω (hω : GP ω),
      7 / 8 ≤ ∑ y : Fin N → Fin k,
        (iid (pmfOfWeights (fun i => v (ω i)) (fun i => hv_nn (ω i)) (hGP_S ω hω)) N y).toReal *
          T y := by
    intro ω hω
    let Pω := pmfOfWeights (fun i => v (ω i)) (fun i => hv_nn (ω i)) (hGP_S ω hω)
    have hfail := hE P₁ Pω
    rw [← sum_paired_iid_indicator_eq_toOuterMeasure] at hfail
    have hdist_lt : lpDist 1 P₁ Pω < τ - ε := by
      have hpert := abs_lpDist_uniform_pmfOfWeights_sub_le hk (fun i => v (ω i))
        (fun i => hv_nn (ω i)) (hGP_S ω hω)
      have h1 : |(∑ i : Fin k, v (ω i)) - (k : ℝ)| / (k : ℝ) < ε / 2 := by
        rw [div_lt_iff₀ hk_pos]; linarith only [hω.1]
      have h2 : |(∑ i : Fin k, |v (ω i) - 1|) / (k : ℝ) - aP_val| < ε / 2 := by
        have heq : (∑ i : Fin k, |v (ω i) - 1|) / (k : ℝ) - aP_val =
            ((∑ i : Fin k, |v (ω i) - 1|) - (k : ℝ) * aP_val) / (k : ℝ) := by
          field_simp [hk_pos.ne']
        rw [heq, abs_div, abs_of_pos hk_pos, div_lt_iff₀ hk_pos]
        linarith only [hω.2]
      have hp := (abs_le.mp hpert).2
      have h2r := (abs_lt.mp h2).2
      dsimp only [τ, aP_val, aM_val] at h2r hgap ⊢
      linarith only [hp, h1, h2r, hgap]
    have hsum_eq : ∑ y : Fin N → Fin k, (iid Pω N y).toReal * T y =
        ∑ x : Fin N → Fin k, ∑ y : Fin N → Fin k,
          (iid P₁ N x).toReal * (iid Pω N y).toReal * (if E x y < τ then (1 : ℝ) else 0) := by
      dsimp only [T]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    rw [hsum_eq]
    have hcompl :
        (∑ x : Fin N → Fin k, ∑ y : Fin N → Fin k,
          (iid P₁ N x).toReal * (iid Pω N y).toReal * (if E x y < τ then (1 : ℝ) else 0)) +
        (∑ x : Fin N → Fin k, ∑ y : Fin N → Fin k,
          (iid P₁ N x).toReal * (iid Pω N y).toReal * (if τ ≤ E x y then (1 : ℝ) else 0)) = 1 := by
      rw [← Finset.sum_add_distrib]
      have hinner : ∀ x,
          (∑ y : Fin N → Fin k,
            (iid P₁ N x).toReal * (iid Pω N y).toReal * (if E x y < τ then (1 : ℝ) else 0)) +
          (∑ y : Fin N → Fin k,
            (iid P₁ N x).toReal * (iid Pω N y).toReal * (if τ ≤ E x y then (1 : ℝ) else 0)) =
          (iid P₁ N x).toReal := fun x => by
        rw [← Finset.sum_add_distrib]
        have hpt : ∀ y,
            (iid P₁ N x).toReal * (iid Pω N y).toReal * (if E x y < τ then (1 : ℝ) else 0) +
            (iid P₁ N x).toReal * (iid Pω N y).toReal * (if τ ≤ E x y then (1 : ℝ) else 0) =
            (iid P₁ N x).toReal * (iid Pω N y).toReal := fun y => by
          by_cases h : E x y < τ
          · simp [h, not_le.mpr h]
          · simp [h, le_of_not_gt h]
        simp_rw [hpt, ← Finset.mul_sum, sum_toReal, mul_one]
      simp_rw [hinner, sum_toReal]
    have hle_fail :
        ∑ x : Fin N → Fin k, ∑ y : Fin N → Fin k,
          (iid P₁ N x).toReal * (iid Pω N y).toReal * (if τ ≤ E x y then (1 : ℝ) else 0) ≤
        1 / 8 :=
      (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
        mul_le_mul_of_nonneg_left (by
          split_ifs with h1 h2
          · exact le_rfl
          · exfalso; apply h2
            change ε ≤ |E x y - lpDist 1 P₁ Pω|
            rw [abs_of_pos (by linarith only [h1, hdist_lt, hε0])]
            linarith only [h1, hdist_lt]
          · norm_num
          · exact le_rfl) (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)).trans hfail
    linarith only [hcompl, hle_fail]
  have hGM_acc : ∀ ω (hω : GM ω),
      ∑ y : Fin N → Fin k,
        (iid (pmfOfWeights (fun i => v (ω i)) (fun i => hv_nn (ω i)) (hGM_S ω hω)) N y).toReal *
          T y ≤ 1 / 8 := by
    intro ω hω
    let Pω := pmfOfWeights (fun i => v (ω i)) (fun i => hv_nn (ω i)) (hGM_S ω hω)
    have hfail := hE P₁ Pω
    rw [← sum_paired_iid_indicator_eq_toOuterMeasure] at hfail
    have hdist_gt : τ + ε < lpDist 1 P₁ Pω := by
      have hpert := abs_lpDist_uniform_pmfOfWeights_sub_le hk (fun i => v (ω i))
        (fun i => hv_nn (ω i)) (hGM_S ω hω)
      have h1 : |(∑ i : Fin k, v (ω i)) - (k : ℝ)| / (k : ℝ) < ε / 2 := by
        rw [div_lt_iff₀ hk_pos]; linarith only [hω.1]
      have h2 : |(∑ i : Fin k, |v (ω i) - 1|) / (k : ℝ) - aM_val| < ε / 2 := by
        have heq : (∑ i : Fin k, |v (ω i) - 1|) / (k : ℝ) - aM_val =
            ((∑ i : Fin k, |v (ω i) - 1|) - (k : ℝ) * aM_val) / (k : ℝ) := by
          field_simp [hk_pos.ne']
        rw [heq, abs_div, abs_of_pos hk_pos, div_lt_iff₀ hk_pos]
        linarith only [hω.2]
      have hp := (abs_le.mp hpert).1
      have h2l := (abs_lt.mp h2).1
      dsimp only [τ, aP_val, aM_val] at h2l hgap ⊢
      linarith only [hp, h1, h2l, hgap]
    have hsum_eq : ∑ y : Fin N → Fin k, (iid Pω N y).toReal * T y =
        ∑ x : Fin N → Fin k, ∑ y : Fin N → Fin k,
          (iid P₁ N x).toReal * (iid Pω N y).toReal * (if E x y < τ then (1 : ℝ) else 0) := by
      dsimp only [T]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    rw [hsum_eq]
    refine (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
      mul_le_mul_of_nonneg_left (by
        split_ifs with h1 h2
        · exact le_rfl
        · exfalso; apply h2
          change ε ≤ |E x y - lpDist 1 P₁ Pω|
          rw [abs_of_neg (by linarith only [h1, hdist_gt, hε0])]
          linarith only [h1, hdist_gt]
        · norm_num
        · exact le_rfl) (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)).trans hfail
  have hcheb_pair : ∀ (μ : Fin (6 * d) → ℝ), (∀ j, 0 ≤ μ j) → (∑ j, μ j = 1) →
      (∑ j, μ j * v j = 1) →
      ∑ ω : Fin k → Fin (6 * d), prodPrior μ ω *
        (if |(∑ i : Fin k, v (ω i)) - (k : ℝ)| < ε * (k : ℝ) / 2 ∧
            |(∑ i : Fin k, |v (ω i) - 1|) - (k : ℝ) * (∑ j, μ j * |v j - 1|)| < ε * (k : ℝ) / 2
          then (0 : ℝ) else 1) ≤ 1 / 50 := by
    intro μ hμ hsum hmean
    have hB1 : ∀ j : Fin (6 * d), |v j - ∑ r : Fin (6 * d), μ r * v r| ≤ M_var := fun j => by
      rw [hmean]; exact hvar_v j
    have hB2 : ∀ j : Fin (6 * d),
        abs (|v j - 1| - ∑ r : Fin (6 * d), μ r * |v r - 1|) ≤ M_var := fun j => by
      have ha0 : 0 ≤ ∑ r : Fin (6 * d), μ r * |v r - 1| :=
        Finset.sum_nonneg fun r _ => mul_nonneg (hμ r) (abs_nonneg _)
      have haM : ∑ r : Fin (6 * d), μ r * |v r - 1| ≤ M_var :=
        (Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (hvar_v r) (hμ r)).trans_eq
          (by rw [← Finset.sum_mul, hsum, one_mul])
      rw [abs_le]
      exact ⟨by linarith only [abs_nonneg (v j - 1), haM], by linarith only [hvar_v j, ha0]⟩
    have h1 := prodPrior_chebyshev (k := k) hμ hsum v (B := M_var) (t := ε * (k : ℝ) / 2)
      (by positivity) hB1
    have h2 := prodPrior_chebyshev (k := k) hμ hsum (fun j => |v j - 1|) (B := M_var)
      (t := ε * (k : ℝ) / 2) (by positivity) hB2
    dsimp only at h1 h2
    rw [hmean, mul_one] at h1
    have hfrac : (k : ℝ) * M_var ^ 2 / (ε * (k : ℝ) / 2) ^ 2 =
      4 * M_var ^ 2 / (ε ^ 2 * (k : ℝ)) := by
      field_simp [hε0.ne', hk_pos.ne']; ring
    have hb1 : ∑ ω : Fin k → Fin (6 * d), prodPrior μ ω *
        (if ε * (k : ℝ) / 2 ≤ |(∑ i : Fin k, v (ω i)) - (k : ℝ)| then (1 : ℝ) else 0) ≤
        1 / 100 :=
      h1.trans (hfrac.le.trans hcheb_small)
    have hb2 : ∑ ω : Fin k → Fin (6 * d), prodPrior μ ω *
        (if ε * (k : ℝ) / 2 ≤ |(∑ i : Fin k, |v (ω i) - 1|) - (k : ℝ) * (∑ j, μ j * |v j - 1|)|
          then (1 : ℝ) else 0) ≤ 1 / 100 :=
      h2.trans (hfrac.le.trans hcheb_small)
    have hunion : ∑ ω : Fin k → Fin (6 * d), prodPrior μ ω *
        (if |(∑ i : Fin k, v (ω i)) - (k : ℝ)| < ε * (k : ℝ) / 2 ∧
            |(∑ i : Fin k, |v (ω i) - 1|) - (k : ℝ) * (∑ j, μ j * |v j - 1|)| < ε * (k : ℝ) / 2
          then (0 : ℝ) else 1) ≤
        (∑ ω : Fin k → Fin (6 * d), prodPrior μ ω *
          (if ε * (k : ℝ) / 2 ≤ |(∑ i : Fin k, v (ω i)) - (k : ℝ)| then (1 : ℝ) else 0)) +
        (∑ ω : Fin k → Fin (6 * d), prodPrior μ ω *
          (if ε * (k : ℝ) / 2 ≤ |(∑ i : Fin k, |v (ω i) - 1|) - (k : ℝ) * (∑ j, μ j * |v j - 1|)|
            then (1 : ℝ) else 0)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun ω _ => ?_
      rw [← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (prodPrior_nonneg hμ ω)
      by_cases ha : |(∑ i : Fin k, v (ω i)) - (k : ℝ)| < ε * (k : ℝ) / 2 <;>
        by_cases hb : |(∑ i : Fin k, |v (ω i) - 1|) - (k : ℝ) * (∑ j, μ j * |v j - 1|)| <
          ε * (k : ℝ) / 2
      · simp [ha, hb, not_le.mpr ha, not_le.mpr hb]
      · simp [ha, hb, not_le.mpr ha, le_of_not_gt hb]
      · simp [ha, hb, le_of_not_gt ha, not_le.mpr hb]
      · simp [ha, hb, le_of_not_gt ha, le_of_not_gt hb]
    linarith only [hunion, hb1, hb2]
  have hηP : ∑ ω : Fin k → Fin (6 * d), prodPrior μP ω * (if GP ω then (0 : ℝ) else 1) ≤ 1 / 50 :=
    hcheb_pair μP hμP hsumP hmeanP
  have hηM : ∑ ω : Fin k → Fin (6 * d), prodPrior μM ω * (if GM ω then (0 : ℝ) else 1) ≤ 1 / 50 :=
    hcheb_pair μM hμM hsumM hmeanM
  have hmom_shift : ∀ r ≤ d,
      ∑ j : Fin (6 * d), μP j * (lam * v j - μ₀) ^ r =
      ∑ j : Fin (6 * d), μM j * (lam * v j - μ₀) ^ r := by
    intro r hr
    have hexp : ∀ (μ : Fin (6 * d) → ℝ),
        ∑ j : Fin (6 * d), μ j * (lam * v j - μ₀) ^ r =
        ∑ t ∈ Finset.range (r + 1),
          ((r.choose t : ℝ) * lam ^ t * (-μ₀) ^ (r - t)) *
            ∑ j : Fin (6 * d), μ j * v j ^ t := fun μ => by
      have hterm : ∀ j : Fin (6 * d),
          μ j * (lam * v j - μ₀) ^ r =
          ∑ t ∈ Finset.range (r + 1),
            ((r.choose t : ℝ) * lam ^ t * (-μ₀) ^ (r - t)) * (μ j * v j ^ t) := fun j => by
        rw [sub_eq_add_neg, add_pow, Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => by rw [mul_pow]; ring
      simp_rw [hterm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => by rw [← Finset.mul_sum]
    rw [hexp μP, hexp μM]
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [Finset.mem_range] at ht
    rw [hmom t (by omega)]
  have heng := momentMatching_lower_bound_engine (L := d) hμP hsumP hμM hsumM hv_nn hlam_pos
    hμ₀_pos hbound hmom_shift (by push_cast; exact hcond) hT GP GM hGP_S hGP_lam hGP_acc
    hGM_S hGM_acc hηP hηM (by norm_num) (by norm_num)
  have hexp_μ : Real.exp (-μ_min / 12) ≤ 1 / 100 := by
    have h100 : (100 : ℝ) ≤ Real.exp 100 := by linarith only [Real.add_one_le_exp (100 : ℝ)]
    calc Real.exp (-μ_min / 12) ≤ Real.exp (-100) := Real.exp_le_exp.mpr (by linarith only [hμ_ge])
      _ = (Real.exp 100)⁻¹ := Real.exp_neg 100
      _ ≤ 1 / 100 := by rw [one_div]; exact inv_anti₀ (by norm_num) h100
  linarith only [heng, hexp_μ, hk_pow]

private lemma le_nat_log_two_of_pow_le {m k : ℕ} (hk : 2 ^ m ≤ k) : m ≤ Nat.log 2 k := by
  have hk1 : 1 ≤ k := (one_le_pow₀ (by norm_num : (1 : ℕ) ≤ 2)).trans hk
  exact (Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr hk

private lemma lemma7_l1_lower_regime2 {k d N : ℕ} {ε : ℝ}
    (hk1 : 1 ≤ k) (hd_ge : 16384 ≤ d) (hd_le_5log : (d : ℝ) ≤ 5 * Real.log (k : ℝ))
    (hlog_pos : 0 < Real.log (k : ℝ))
    (hlog_bd : Real.log (k : ℝ) ≤ 256 * (k : ℝ) ^ (1 / 256 : ℝ))
    (hrpow : ∀ (n : ℕ) (α : ℝ), 0 ≤ α → (n : ℝ) ≤ (20000 : ℝ) * α → (2 : ℝ) ^ n ≤ (k : ℝ) ^ α)
    (hk_pow : (k : ℝ) * (3 * (1 / 2 : ℝ) ^ (d + 1)) ≤ 1 / 100)
    (hε0 : 0 < ε) (hreg : 1 / (4096 * (d : ℝ)) < ε) (hε_hi : ε ≤ 1 / (16384 * 16384 : ℝ))
    (hN_lt : (N : ℝ) < (1 / (2560 * (16384 : ℝ) ^ 2)) * ((k : ℝ) / (ε ^ 2 * Real.log (k : ℝ))))
    {E : (Fin N → Fin k) → (Fin N → Fin k) → ℝ}
    (hE : IsL1DistanceEstimator E ε (1 / 8)) : False := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have he3 : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
  have hε_half : ε ≤ 1 / 2 := hε_hi.trans (by norm_num)
  obtain ⟨μP, μM, v, hμP, hsumP, hμM, hsumM, hv_bd, hmeanP, hmeanM, hmom, hgap⟩ :=
    l1_jackson_pair_regime2 hd_ge hreg hε_hi
  let M : ℝ := 32 * (16384 * ε * (d : ℝ)) ^ 2
  have hM_ge1 : 1 ≤ M := by
    have h1 : 1 < 4096 * ε * (d : ℝ) := by
      have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 4096 * (d : ℝ))).mp hreg
      linarith
    dsimp only [M]; nlinarith only [h1]
  have hM_pos : 0 < M := by linarith only [hM_ge1]
  let lam : ℝ := ((d : ℝ) + 1) / (6 * M)
  have hlam_pos : 0 < lam := by positivity
  let μ₀ : ℝ := lam * M / 2
  have hμ₀_pos : 0 < μ₀ := by positivity
  let μ_min : ℝ := (k : ℝ) / (1280 * (16384 : ℝ) ^ 2 * ε ^ 2 * Real.log (k : ℝ))
  have hbound : ∀ j, |lam * v j - μ₀| ≤ μ₀ := fun j => by
    rw [abs_le]
    have h1 := (hv_bd j).1
    have h2 : v j ≤ M := (hv_bd j).2
    dsimp only [μ₀]
    constructor
    · nlinarith only [h1, hlam_pos]
    · nlinarith only [h2, hlam_pos]
  have hcond : 4 * Real.exp 1 * μ₀ ^ 2 ≤ ((d : ℝ) + 1) * μ₀ := by
    have hmul : 12 * μ₀ ^ 2 = ((d : ℝ) + 1) * μ₀ := by
      dsimp only [μ₀, lam]; field_simp [hM_pos.ne']; norm_num
    nlinarith only [hmul, he3, sq_nonneg μ₀]
  have hvar_v : ∀ j, |v j - 1| ≤ M := fun j => by
    rw [abs_le]; constructor <;> linarith only [(hv_bd j).1, (hv_bd j).2, hM_ge1]
  have hcheb : 4 * M ^ 2 / (ε ^ 2 * (k : ℝ)) ≤ 1 / 100 := by
    have hM_div : M / ε ≤ 32 * (d : ℝ) ^ 2 := by
      dsimp only [M]
      rw [div_le_iff₀ hε0]
      have hε_sq : 16384 ^ 2 * ε ≤ 1 := by
        have := (le_div_iff₀ (by norm_num : (0 : ℝ) < 16384 * 16384)).mp hε_hi
        linarith only [this]
      have heq : 32 * (16384 * ε * (d : ℝ)) ^ 2 =
          32 * (d : ℝ) ^ 2 * ε * (16384 ^ 2 * ε) := by ring
      rw [heq]
      exact mul_le_of_le_one_right (by positivity) hε_sq
    have hsq : M ^ 2 / ε ^ 2 ≤ (32 * (d : ℝ) ^ 2) ^ 2 := by
      rw [← div_pow]
      exact pow_le_pow_left₀ (by positivity) hM_div 2
    have hfrac : 4 * M ^ 2 / (ε ^ 2 * (k : ℝ)) ≤ 4 * (32 * (d : ℝ) ^ 2) ^ 2 / (k : ℝ) := by
      rw [show 4 * M ^ 2 / (ε ^ 2 * (k : ℝ)) = 4 * (M ^ 2 / ε ^ 2) / (k : ℝ) by ring]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by norm_num)) hk_pos.le
    refine hfrac.trans ?_
    rw [div_le_iff₀ hk_pos]
    have hd4 : (d : ℝ) ^ 4 ≤ (5 * (256 * (k : ℝ) ^ (1 / 256 : ℝ))) ^ 4 :=
      pow_le_pow_left₀ hd_pos.le (hd_le_5log.trans (by linarith only [hlog_bd])) 4
    have hpow4 : ((k : ℝ) ^ (1 / 256 : ℝ)) ^ (4 : ℕ) = (k : ℝ) ^ (1 / 64 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hk_pos.le]; norm_num
    rw [mul_pow, mul_pow, hpow4] at hd4
    have hcoef : (100 * 4 * 32 ^ 2 * 5 ^ 4 * 256 ^ 4 : ℝ) ≤ (k : ℝ) ^ (63 / 64 : ℝ) :=
      (by norm_num : (100 * 4 * 32 ^ 2 * 5 ^ 4 * 256 ^ 4 : ℝ) ≤ (2 : ℝ) ^ (70 : ℕ)).trans
        ((pow_le_pow_right₀ (by norm_num) (by decide : 70 ≤ 19687)).trans
          (hrpow 19687 (63 / 64) (by norm_num) (by norm_num)))
    have hsum_pow : (k : ℝ) ^ (63 / 64 : ℝ) * (k : ℝ) ^ (1 / 64 : ℝ) = (k : ℝ) := by
      rw [← Real.rpow_add hk_pos]; norm_num
    have h1 : 100 * (4 * (32 * (d : ℝ) ^ 2) ^ 2) ≤ (k : ℝ) := by
      calc 100 * (4 * (32 * (d : ℝ) ^ 2) ^ 2)
          = 100 * 4 * 32 ^ 2 * (d : ℝ) ^ 4 := by ring
        _ ≤ 100 * 4 * 32 ^ 2 * (5 ^ 4 * (256 ^ 4 * (k : ℝ) ^ (1 / 64 : ℝ))) :=
            mul_le_mul_of_nonneg_left hd4 (by positivity)
        _ = (100 * 4 * 32 ^ 2 * 5 ^ 4 * 256 ^ 4) * (k : ℝ) ^ (1 / 64 : ℝ) := by ring
        _ ≤ (k : ℝ) ^ (63 / 64 : ℝ) * (k : ℝ) ^ (1 / 64 : ℝ) :=
            mul_le_mul_of_nonneg_right hcoef (by positivity)
        _ = (k : ℝ) := hsum_pow
    linarith only [h1]
  have hlam_min : μ_min ≤ (3 / 4 : ℝ) * (k : ℝ) * lam := by
    dsimp only [μ_min, lam, M]
    have hd1 : (d : ℝ) ≤ (d : ℝ) + 1 := by linarith
    calc (k : ℝ) / (1280 * (16384 : ℝ) ^ 2 * ε ^ 2 * Real.log (k : ℝ))
        ≤ (k : ℝ) / (256 * (16384 : ℝ) ^ 2 * ε ^ 2 * (d : ℝ)) :=
          div_le_div_of_nonneg_left hk_pos.le (by positivity)
            (by nlinarith only [hd_le_5log, sq_pos_of_pos hε0])
      _ = (3 / 4 : ℝ) * (k : ℝ) * ((d : ℝ) / (6 * (32 * (16384 * ε * (d : ℝ)) ^ 2))) := by
          field_simp [hε0.ne', hd_pos.ne']; ring
      _ ≤ (3 / 4 : ℝ) * (k : ℝ) * (((d : ℝ) + 1) / (6 * (32 * (16384 * ε * (d : ℝ)) ^ 2))) :=
          mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right hd1 (by positivity)) (by positivity)
  have h2N : 2 * (N : ℝ) ≤ μ_min := by
    dsimp only [μ_min]
    have heq : (1 / (2560 * (16384 : ℝ) ^ 2)) * ((k : ℝ) / (ε ^ 2 * Real.log (k : ℝ))) =
        (k : ℝ) / (1280 * (16384 : ℝ) ^ 2 * ε ^ 2 * Real.log (k : ℝ)) / 2 := by ring
    linarith only [hN_lt, heq]
  have hμ_ge : 1200 ≤ μ_min := by
    dsimp only [μ_min]
    rw [le_div_iff₀ (by positivity)]
    have hε2 : ε ^ 2 ≤ 1 := by nlinarith only [hε0, hε_half]
    have hcoef : (1200 * 1280 * (16384 : ℝ) ^ 2 * 256 : ℝ) ≤ (k : ℝ) ^ (255 / 256 : ℝ) :=
      (by norm_num : (1200 * 1280 * (16384 : ℝ) ^ 2 * 256 : ℝ) ≤ (2 : ℝ) ^ (60 : ℕ)).trans
        ((pow_le_pow_right₀ (by norm_num) (by decide : 60 ≤ 19921)).trans
          (hrpow 19921 (255 / 256) (by norm_num) (by norm_num)))
    have hsum_pow : (k : ℝ) ^ (255 / 256 : ℝ) * (k : ℝ) ^ (1 / 256 : ℝ) = (k : ℝ) := by
      rw [← Real.rpow_add hk_pos]; norm_num
    calc 1200 * (1280 * (16384 : ℝ) ^ 2 * ε ^ 2 * Real.log (k : ℝ))
        ≤ 1200 * (1280 * (16384 : ℝ) ^ 2 * 1 * (256 * (k : ℝ) ^ (1 / 256 : ℝ))) := by
          have h1 : ε ^ 2 * Real.log (k : ℝ) ≤ 1 * (256 * (k : ℝ) ^ (1 / 256 : ℝ)) :=
            mul_le_mul hε2 hlog_bd hlog_pos.le (by norm_num)
          nlinarith only [h1]
      _ = (1200 * 1280 * (16384 : ℝ) ^ 2 * 256) * (k : ℝ) ^ (1 / 256 : ℝ) := by ring
      _ ≤ (k : ℝ) ^ (255 / 256 : ℝ) * (k : ℝ) ^ (1 / 256 : ℝ) :=
          mul_le_mul_of_nonneg_right hcoef (by positivity)
      _ = (k : ℝ) := hsum_pow
  exact l1_lower_from_jackson_pair hk1 (by omega) hε0 hε_half hlam_pos hμ₀_pos hM_pos.le
    hμP hsumP hμM hsumM (fun j => (hv_bd j).1) hmeanP hmeanM hmom hgap
    hbound hcond hvar_v hcheb hlam_min h2N hμ_ge hk_pow hE

/-- **Lemma 7 (`ℓ₁`-Distance Estimation Lower Bound, `main.tex:660`)**:
For `k ≥ 2 ^ 20000` and all `0 < ε ≤ 1 / 16384²`, every classical `ℓ₁`-distance estimator on
`Fin k` achieving additive error `< ε` with failure probability `≤ 1 / 8` requires at least
`c * k / (ε² * log k)` independent samples from each distribution (with `c = 1 / (2560 * 16384²)`).
-/
theorem lemma7_l1_lower :
    ∃ (k₀ : ℕ) (c ε₀ : ℝ), 0 < c ∧ 0 < ε₀ ∧
      ∀ k ≥ k₀, ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ N : ℕ,
        (∃ E : (Fin N → Fin k) → (Fin N → Fin k) → ℝ,
          IsL1DistanceEstimator E ε (1 / 8)) →
        c * ((k : ℝ) / (ε ^ 2 * Real.log (k : ℝ))) ≤ (N : ℝ) := by
  refine ⟨2 ^ 20000, 1 / (2560 * (16384 : ℝ) ^ 2), 1 / (16384 * 16384 : ℝ),
    by positivity, by positivity, ?_⟩
  intro k hk ε hε0 hε_hi N ⟨E, hE⟩
  by_contra hN_lt
  push Not at hN_lt
  have hk1 : 1 ≤ k := (one_le_pow₀ (by norm_num : (1 : ℕ) ≤ 2)).trans hk
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  have hk_ge1 : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hlog_ge : 10000 ≤ Real.log (k : ℝ) := by
    have h1 := Real.log_le_log (by positivity)
      (show (2 : ℝ) ^ (20000 : ℕ) ≤ (k : ℝ) by exact_mod_cast hk)
    rw [Real.log_pow] at h1; push_cast at h1; linarith [half_le_log_two_l1]
  have hlog_pos : 0 < Real.log (k : ℝ) := by linarith
  have hnatlog_ge : 20000 ≤ Nat.log 2 k := le_nat_log_two_of_pow_le hk
  have hrpow : ∀ (n : ℕ) (α : ℝ), 0 ≤ α → (n : ℝ) ≤ (20000 : ℝ) * α →
      (2 : ℝ) ^ n ≤ (k : ℝ) ^ α := fun n α hα hmn =>
    rpow_ge_of_pow_two_le_l1 (m := 20000) (n := n) hk hα hmn
  clear hk
  have hnatlog_le : (Nat.log 2 k : ℝ) ≤ 2 * Real.log (k : ℝ) := by
    have hpow : (2 : ℝ) ^ Nat.log 2 k ≤ (k : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have h1 := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow] at h1
    nlinarith [half_le_log_two_l1]
  have hk_lt_pow_nat : k < 2 ^ (Nat.log 2 k + 1) := Nat.lt_pow_succ_log_self (by norm_num) k
  generalize hd_eq : 2 * (Nat.log 2 k + 10) = d
  have hd_even : Even d := ⟨Nat.log 2 k + 10, by omega⟩
  have hd_ge : 16384 ≤ d := by omega
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hd_le_5log : (d : ℝ) ≤ 5 * Real.log (k : ℝ) := by
    have hd_r : (d : ℝ) = 2 * ((Nat.log 2 k : ℝ) + 10) := by exact_mod_cast hd_eq.symm
    linarith
  have hk_pow : (k : ℝ) * (3 * (1 / 2 : ℝ) ^ (d + 1)) ≤ 1 / 100 := by
    have hpow_ge : 2 ^ (Nat.log 2 k + 1) * 2 ^ 10 ≤ 2 ^ (d + 1) := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have hpow_r : (k : ℝ) * 1024 ≤ (2 : ℝ) ^ (d + 1) := by
      have h1 : k * 1024 ≤ 2 ^ (d + 1) := by
        calc k * 1024 ≤ 2 ^ (Nat.log 2 k + 1) * 2 ^ 10 :=
              Nat.mul_le_mul hk_lt_pow_nat.le (by norm_num)
          _ ≤ 2 ^ (d + 1) := hpow_ge
      exact_mod_cast h1
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (d + 1) := by positivity
    rw [one_div, inv_pow, ← mul_assoc, mul_inv_le_iff₀ h2pos]
    linarith
  have hlog_bd : Real.log (k : ℝ) ≤ 256 * (k : ℝ) ^ (1 / 256 : ℝ) :=
    log_le_mul_rpow_l1 hk_ge1 (a := 256) (by norm_num)
  have he3 : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
  have hε_half : ε ≤ 1 / 2 := hε_hi.trans (by norm_num)
  by_cases hreg : ε ≤ 1 / (4096 * (d : ℝ))
  · -- Regime 1 (`0 < ε ≤ 1 / (4096 * d)`).
    obtain ⟨μP, μM, v, hμP, hsumP, hμM, hsumM, hv_bd, hmeanP, hmeanM, hmom, hgap⟩ :=
      l1_jackson_pair_regime1 (by omega) hd_even hε0 hreg
    let α : ℝ := 2048 * ε * (d : ℝ)
    have hα_pos : 0 < α := by positivity
    let lam : ℝ := ((d : ℝ) + 1) / (12 * α ^ 2)
    have hlam_pos : 0 < lam := by positivity
    let μ_min : ℝ := (k : ℝ) / (80 * (2048 : ℝ) ^ 2 * ε ^ 2 * Real.log (k : ℝ))
    have hbound : ∀ j, |lam * v j - lam| ≤ lam * α := fun j => by
      rw [show lam * v j - lam = lam * (v j - 1) by ring, abs_mul, abs_of_pos hlam_pos]
      exact mul_le_mul_of_nonneg_left (hv_bd j).2.2 hlam_pos.le
    have hcond : 4 * Real.exp 1 * (lam * α) ^ 2 ≤ ((d : ℝ) + 1) * lam := by
      have hmul : 12 * (lam * α) ^ 2 = ((d : ℝ) + 1) * lam := by
        dsimp only [lam]; field_simp [hα_pos.ne']
      nlinarith [sq_nonneg (lam * α)]
    have hcheb : 4 * α ^ 2 / (ε ^ 2 * (k : ℝ)) ≤ 1 / 100 := by
      have hfrac : 4 * α ^ 2 / (ε ^ 2 * (k : ℝ)) = 4 * (2048 : ℝ) ^ 2 * (d : ℝ) ^ 2 / (k : ℝ) := by
        dsimp only [α]; field_simp [hε0.ne', hk_pos.ne']
      rw [hfrac, div_le_iff₀ hk_pos]
      have hd2 : (d : ℝ) ^ 2 ≤ (5 * (256 * (k : ℝ) ^ (1 / 256 : ℝ))) ^ 2 :=
        pow_le_pow_left₀ hd_pos.le (hd_le_5log.trans (by linarith)) 2
      have hpow2 : ((k : ℝ) ^ (1 / 256 : ℝ)) ^ (2 : ℕ) = (k : ℝ) ^ (1 / 128 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hk_pos.le]; norm_num
      rw [mul_pow, mul_pow, hpow2] at hd2
      have hcoef : (100 * 4 * (2048 : ℝ) ^ 2 * 5 ^ 2 * 256 ^ 2 : ℝ) ≤ (k : ℝ) ^ (127 / 128 : ℝ) :=
        (by norm_num : (100 * 4 * (2048 : ℝ) ^ 2 * 5 ^ 2 * 256 ^ 2 : ℝ) ≤ (2 : ℝ) ^ (60 : ℕ)).trans
          ((pow_le_pow_right₀ (by norm_num) (by decide : 60 ≤ 19843)).trans
            (hrpow 19843 (127 / 128) (by norm_num) (by norm_num)))
      have hsum_pow : (k : ℝ) ^ (127 / 128 : ℝ) * (k : ℝ) ^ (1 / 128 : ℝ) = (k : ℝ) := by
        rw [← Real.rpow_add hk_pos]; norm_num
      have h1 : 100 * (4 * (2048 : ℝ) ^ 2 * (d : ℝ) ^ 2) ≤ (k : ℝ) := by
        calc 100 * (4 * (2048 : ℝ) ^ 2 * (d : ℝ) ^ 2)
            ≤ 100 * (4 * (2048 : ℝ) ^ 2 * (5 ^ 2 * (256 ^ 2 * (k : ℝ) ^ (1 / 128 : ℝ)))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd2 (by positivity))
                (by norm_num)
          _ = (100 * 4 * (2048 : ℝ) ^ 2 * 5 ^ 2 * 256 ^ 2) * (k : ℝ) ^ (1 / 128 : ℝ) := by ring
          _ ≤ (k : ℝ) ^ (127 / 128 : ℝ) * (k : ℝ) ^ (1 / 128 : ℝ) :=
              mul_le_mul_of_nonneg_right hcoef (by positivity)
          _ = (k : ℝ) := hsum_pow
      linarith
    have hlam_min : μ_min ≤ (3 / 4 : ℝ) * (k : ℝ) * lam := by
      dsimp only [μ_min, lam, α]
      have hd1 : (d : ℝ) ≤ (d : ℝ) + 1 := by linarith
      calc (k : ℝ) / (80 * (2048 : ℝ) ^ 2 * ε ^ 2 * Real.log (k : ℝ))
          ≤ (k : ℝ) / (16 * (2048 : ℝ) ^ 2 * ε ^ 2 * (d : ℝ)) :=
            div_le_div_of_nonneg_left hk_pos.le (by positivity)
              (by nlinarith [hd_le_5log, sq_pos_of_pos hε0])
        _ = (3 / 4 : ℝ) * (k : ℝ) * ((d : ℝ) / (12 * (2048 * ε * (d : ℝ)) ^ 2)) := by
            field_simp [hε0.ne', hd_pos.ne']; ring
        _ ≤ (3 / 4 : ℝ) * (k : ℝ) * (((d : ℝ) + 1) / (12 * (2048 * ε * (d : ℝ)) ^ 2)) :=
            mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_right hd1 (by positivity)) (by positivity)
    have h2N : 2 * (N : ℝ) ≤ μ_min := by
      have hcmp : (1 / (2560 * (16384 : ℝ) ^ 2)) * ((k : ℝ) / (ε ^ 2 * Real.log (k : ℝ))) ≤
          μ_min / 2 := by
        dsimp only [μ_min]
        rw [show (k : ℝ) / (80 * (2048 : ℝ) ^ 2 * ε ^ 2 * Real.log (k : ℝ)) / 2 =
            (1 / (160 * (2048 : ℝ) ^ 2)) * ((k : ℝ) / (ε ^ 2 * Real.log (k : ℝ))) by ring]
        exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      linarith
    have hμ_ge : 1200 ≤ μ_min := by
      dsimp only [μ_min]
      rw [le_div_iff₀ (by positivity)]
      have hε2 : ε ^ 2 ≤ 1 := by nlinarith
      have hcoef : (1200 * 80 * (2048 : ℝ) ^ 2 * 256 : ℝ) ≤ (k : ℝ) ^ (255 / 256 : ℝ) :=
        (by norm_num : (1200 * 80 * (2048 : ℝ) ^ 2 * 256 : ℝ) ≤ (2 : ℝ) ^ (50 : ℕ)).trans
          ((pow_le_pow_right₀ (by norm_num) (by decide : 50 ≤ 19921)).trans
            (hrpow 19921 (255 / 256) (by norm_num) (by norm_num)))
      have hsum_pow : (k : ℝ) ^ (255 / 256 : ℝ) * (k : ℝ) ^ (1 / 256 : ℝ) = (k : ℝ) := by
        rw [← Real.rpow_add hk_pos]; norm_num
      calc 1200 * (80 * (2048 : ℝ) ^ 2 * ε ^ 2 * Real.log (k : ℝ))
          ≤ 1200 * (80 * (2048 : ℝ) ^ 2 * 1 * (256 * (k : ℝ) ^ (1 / 256 : ℝ))) := by
            have h1 : ε ^ 2 * Real.log (k : ℝ) ≤ 1 * (256 * (k : ℝ) ^ (1 / 256 : ℝ)) :=
              mul_le_mul hε2 hlog_bd hlog_pos.le (by norm_num)
            nlinarith
        _ = (1200 * 80 * (2048 : ℝ) ^ 2 * 256) * (k : ℝ) ^ (1 / 256 : ℝ) := by ring
        _ ≤ (k : ℝ) ^ (255 / 256 : ℝ) * (k : ℝ) ^ (1 / 256 : ℝ) :=
            mul_le_mul_of_nonneg_right hcoef (by positivity)
        _ = (k : ℝ) := hsum_pow
    exact l1_lower_from_jackson_pair hk1 (by omega) hε0 hε_half hlam_pos hlam_pos hα_pos.le
      hμP hsumP hμM hsumM (fun j => by linarith [(hv_bd j).1]) hmeanP hmeanM hmom hgap
      hbound hcond (fun j => (hv_bd j).2.2) hcheb hlam_min h2N hμ_ge hk_pow hE
  · -- Regime 2 (`1 / (4096 * d) < ε ≤ 1 / 16384²`).
    push Not at hreg
    exact lemma7_l1_lower_regime2 hk1 hd_ge hd_le_5log hlog_pos hlog_bd hrpow hk_pow
      hε0 hreg hε_hi hN_lt hE

end

end Papers.arxiv_2403_09033
