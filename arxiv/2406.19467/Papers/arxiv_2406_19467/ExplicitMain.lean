module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Ivanov, Emanuele Viola, "Resilient
   functions: Optimized, simplified, and generalized", arXiv:2406.19467,
   https://arxiv.org/abs/2406.19467. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_19467.Defs
public import Papers.arxiv_2406_19467.ExplicitGenerator
public import Papers.arxiv_2406_19467.MainResults
public import Papers.arxiv_2406_19467.Resilience
public import Papers.arxiv_2406_19467.SamplerToBias
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit Monotone Depth-3 Resilient Circuits Under `B_σ` (Theorem 4)

Formalizes the explicit biased-distribution headline theorem of `AL_june26.tex`
(`arXiv:2406.19467`):

- **Theorem 4 (`thm_resilient_explicit`, `thm_resilient_explicit_rpow`, `thm:resilient_explicit`,
  `AL_june26.tex:194-200`)**: explicit computable monotone depth-3 polynomial-size circuits
  `alCircuit (explicitGen ...)` that are `((c · σ⁻² / ln(σ⁻¹)) · ln² n / n)`-tradeoff resilient
  under `B_σ` with bias `O(σ⁻² · (ln n)^6 / n)` (hence `σ⁻² / n^(1 - o(1))`).
- Unconditional joint non-vacuity (`thm_resilient_explicit_nonvacuity`) witnessing arbitrarily
  large valid parameter triples `(v, w, σ)` simultaneously satisfying all hypotheses of Theorem 4.
-/

public section

namespace Papers.arxiv_2406_19467

open Finset
open Cslib.BitString
open Cslib.Circuits
open Cslib.Circuits.Boolean
open Cslib.Probability
open scoped BigOperators

/-! ### Theorem 4 Parameters -/

/-- Universal exponent constant `A = expC0 + expC2 + 2` in Theorem 4. -/
@[expose] def expConstA : ℕ := expC0 + expC2 + 2

/-- Universal total seed exponent `D = expC3 + expC0 + expC2` in Theorem 4. -/
@[expose] def expConstD : ℕ := expC3 + expC0 + expC2

/-- Universal constant `C = 1 / A` in the relation `σ^(-w) = C · v / ln v` of Theorem 4. -/
@[expose] noncomputable def expConstC : ℝ := 1 / (expConstA : ℝ)

/-- Explicit minimum prime threshold `4096 · A ^ 4` for Theorem 4. -/
@[expose] def expMinPrime : ℕ := 4096 * expConstA ^ 4

/-- Explicit lower cutoff on `w` ensuring the Reed–Solomon design tail fits strictly inside `w`. -/
@[expose] noncomputable def expDesignCutoff (v : ℕ) (σ : ℝ) : ℕ :=
  expConstD +
    max 1 (Nat.ceil (4 * Real.log (Real.log ((v ^ expConstD : ℕ) : ℝ)) / Real.log (σ⁻¹)))

/-- Universal resilience constant `c_res = 864 · A` for Theorem 4. -/
@[expose] def expResConst : ℝ := 864 * (expConstA : ℝ)

/-- Universal bias constant `c_bias = 200000 · A ^ 2 + 10` for Theorem 4. -/
@[expose] def expBiasConst : ℝ := 200000 * (expConstA : ℝ) ^ 2 + 10

/-- Alignment multiplicity `R` aligning `u · p` to `ln 2` in Theorem 4. -/
@[expose] noncomputable def explicitAlignR (v w : ℕ) (σ : ℝ) : ℕ :=
  let r := Nat.ceil (Real.log (2 * σ⁻¹) / expBaseGap)
  let w₂ := expDesignCutoff v σ
  let M := explicitWalkSpace v (w - w₂) r
  let p := tribeZeroProb v w σ
  Nat.floor ((Real.log 2 / p) / ((M * v ^ expC2 : ℕ) : ℝ))

/-! ### Factored Sub-Proofs for Theorem 4 -/

/-- Factored resilience bound for Theorem 4. -/
private theorem thm_resilient_explicit_resilience {v w : ℕ} [Fact (Nat.Prime v)] {σ : ℝ}
    (hσ0 : 0 < σ) (hσ1 : σ ≤ 1 / 2)
    (hw_ge10 : 10 ≤ w)
    (hσw_le_v : (σ⁻¹) ^ w ≤ (v : ℝ))
    (hσw_eq : σ ^ w = (expConstA : ℝ) * Real.log (v : ℝ) / (v : ℝ))
    {r w₂ R : ℕ}
    (hR1 : 1 ≤ R) (hR_le : R ≤ v ^ expC3)
    (hM_out : explicitWalkSpace v (w - w₂) r ≤ v ^ expC0)
    (hM_ge_v : v ≤ explicitWalkSpace v (w - w₂) r)
    (hup_le : (explicitSeedSize v (w - w₂) r R : ℝ) * tribeZeroProb v w σ ≤ Real.log 2)
    (hG_samp : IsSampler (explicitGen v w w₂ r R hR_le hM_out) σ⁻¹ σ⁻¹ 2) :
    let n := v * w
    let C := alCircuit (explicitGen v w w₂ r R hR_le hM_out)
    IsTradeoffResilient (bernoulliDist n σ hσ0.le (by linarith))
      (expResConst * σ⁻¹ ^ 2 / Real.log (σ⁻¹) * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ)))
      (fun x => C.eval Unbounded.interpretation x 0) := by
  intro n C
  have hv_prime : Nat.Prime v := Fact.out
  have hv_pos : 0 < v := hv_prime.pos
  have : NeZero v := ⟨hv_pos.ne'⟩
  have hinv_ge2 : 2 ≤ σ⁻¹ := by rw [le_inv_comm₀ (by norm_num) hσ0]; simpa using hσ1
  have hlog_inv_pos : 0 < Real.log (σ⁻¹) := Real.log_pos (by linarith)
  have hln2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hln2_lt : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  set u := explicitSeedSize v (w - w₂) r R
  set G := explicitGen v w w₂ r R hR_le hM_out
  have hu_ge_vc2 : v ^ expC2 ≤ u := by
    dsimp only [u]
    rw [explicitSeedSize_eq_mul]
    have h1 : 1 ≤ R * explicitWalkSpace v (w - w₂) r := Nat.mul_pos hR1 (by omega)
    calc v ^ expC2 = 1 * v ^ expC2 := (one_mul _).symm
      _ ≤ R * explicitWalkSpace v (w - w₂) r * v ^ expC2 := Nat.mul_le_mul_right _ h1
  have hu3 : 3 ≤ u := by
    have hv2 : 2 ≤ v := hv_prime.two_le
    have hc2_ge2 : 2 ≤ expC2 := by have := expC2_ge_ten; omega
    have h4 : 4 ≤ v ^ expC2 :=
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ v ^ 2 := Nat.pow_le_pow_left hv2 2
        _ ≤ v ^ expC2 := Nat.pow_le_pow_right hv_pos hc2_ge2
    omega
  have hnz0 := hG_samp.to_isSamplerNonzero_of_two_le (by omega) hinv_ge2 (by linarith)
    (by norm_num)
  have hc_le108 : 2 * Real.exp (2 / Real.log 2) * 2 ≤ 108 := by
    have hdiv_le3 : 2 / Real.log 2 ≤ 3 := by
      rw [div_le_iff₀ hln2_pos]
      linarith [Real.log_two_gt_d9]
    have hexp3 : Real.exp 3 ≤ 27 := by
      calc Real.exp 3 = (Real.exp 1) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
        _ ≤ (3 : ℝ) ^ 3 := pow_le_pow_left₀ (Real.exp_pos 1).le
            (by linarith [Real.exp_one_lt_d9]) 3
        _ = 27 := by norm_num
    have hexp := (Real.exp_le_exp.mpr hdiv_le3).trans hexp3
    linarith only [hexp]
  have hG_nz : IsSamplerNonzero G σ⁻¹ σ⁻¹ 108 := fun f hμ => by
    refine (hnz0 f hμ).trans ?_
    have hμ0 := coordMean_nonneg f
    have hinv0 : 0 ≤ σ⁻¹ := by positivity
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc_le108 hinv0) hinv0) hμ0
  have hres0 := lem_resilience_nonzero_of_prob (by omega : 1 ≤ w) hu3 hv_pos hσ0 hσ1
    (by linarith : 1 ≤ σ⁻¹) (by norm_num : (1 : ℝ) ≤ 108) (hup_le.trans hln2_lt.le) hG_nz
  refine hres0.mono ?_
  have hlogv_le_logn : Real.log (v : ℝ) ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_mul_of_pos_right v (by omega))
  have hw_le_log : (w : ℝ) ≤ Real.log (n : ℝ) / Real.log (σ⁻¹) := by
    rw [le_div_iff₀ hlog_inv_pos]
    have hlog := Real.log_le_log (by positivity) hσw_le_v
    rw [Real.log_pow] at hlog
    exact hlog.trans hlogv_le_logn
  have hσ_split : σ⁻¹ * σ ^ (w - 1) = σ⁻¹ ^ 2 * σ ^ w := by
    have hσw : σ ^ w = σ ^ (w - 1) * σ := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    rw [hσw, sq]; field_simp [hσ0.ne']
  have hσw_n : σ ^ w = (expConstA : ℝ) * (w : ℝ) * Real.log (v : ℝ) / (n : ℝ) := by
    rw [hσw_eq]
    dsimp only [n]; push_cast
    have hv_ne : (v : ℝ) ≠ 0 := by positivity
    have hw_ne : (w : ℝ) ≠ 0 := by positivity
    field_simp [hv_ne, hw_ne]
  have hlogv_nn : 0 ≤ Real.log (v : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hv_prime.one_le)
  calc 8 * 108 * σ⁻¹ * σ ^ (w - 1)
      = 864 * (σ⁻¹ * σ ^ (w - 1)) := by ring
    _ = 864 * σ⁻¹ ^ 2 * σ ^ w := by rw [hσ_split]; ring
    _ = 864 * σ⁻¹ ^ 2 * ((expConstA : ℝ) * (w : ℝ) * Real.log (v : ℝ) / (n : ℝ)) := by
        rw [hσw_n]
    _ ≤ 864 * σ⁻¹ ^ 2 *
          ((expConstA : ℝ) * (Real.log (n : ℝ) / Real.log (σ⁻¹)) *
            Real.log (n : ℝ) / (n : ℝ)) := by
        gcongr
    _ = expResConst * σ⁻¹ ^ 2 / Real.log (σ⁻¹) * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ)) := by
        unfold expResConst; ring

/-- Factored bias bound for Theorem 4. -/
private theorem thm_resilient_explicit_bias {v w : ℕ} [Fact (Nat.Prime v)] {σ : ℝ}
    (hσ0 : 0 < σ) (hσ1 : σ ≤ 1 / 2)
    (hw_ge10 : 10 ≤ w) (hw_lt_v : w < v)
    (ht10 : ((v : ℝ) ^ ((1 : ℝ) / 10)) ^ 10 = (v : ℝ))
    (h64A2 : 64 * (expConstA : ℝ) ^ 2 ≤ ((v : ℝ) ^ ((1 : ℝ) / 10)) ^ 5)
    (ht_ge2 : 2 ≤ (v : ℝ) ^ ((1 : ℝ) / 10))
    (hlogv_le_10t : Real.log (v : ℝ) ≤ 10 * (v : ℝ) ^ ((1 : ℝ) / 10))
    (hlogv_ge86 : 86 ≤ Real.log (v : ℝ))
    (hv_σw : (v : ℝ) * σ ^ w = (expConstA : ℝ) * Real.log (v : ℝ))
    (hσw_eq : σ ^ w = (expConstA : ℝ) * Real.log (v : ℝ) / (v : ℝ))
    (hw_le_2logv : (w : ℝ) ≤ 2 * Real.log (v : ℝ))
    (hinv_le_t : σ⁻¹ ≤ (v : ℝ) ^ ((1 : ℝ) / 10))
    (hσw_half : σ ^ w ≤ 1 / 2)
    (hp_pos : 0 < tribeZeroProb v w σ)
    (hp_ub : tribeZeroProb v w σ ≤ ((v : ℝ) ^ expConstA)⁻¹)
    {r w₂ R : ℕ}
    (hR1 : 1 ≤ R) (hR_le : R ≤ v ^ expC3)
    (hM_out : explicitWalkSpace v (w - w₂) r ≤ v ^ expC0)
    (hM_ge_v : v ≤ explicitWalkSpace v (w - w₂) r)
    (hu_le_vD : explicitSeedSize v (w - w₂) r R ≤ v ^ expConstD)
    (hup_le : (explicitSeedSize v (w - w₂) r R : ℝ) * tribeZeroProb v w σ ≤ Real.log 2)
    (hup_ge : Real.log 2 -
        ((explicitWalkSpace v (w - w₂) r * v ^ expC2 : ℕ) : ℝ) * tribeZeroProb v w σ ≤
      (explicitSeedSize v (w - w₂) r R : ℝ) * tribeZeroProb v w σ)
    (hG_samp : IsSampler (explicitGen v w w₂ r R hR_le hM_out) σ⁻¹ σ⁻¹ 2)
    (hG_des : IsDesign (explicitGen v w w₂ r R hR_le hM_out)
      (4 * Real.log (Real.log (explicitSeedSize v (w - w₂) r R : ℝ)) / Real.log (σ⁻¹))) :
    let n := v * w
    let C := alCircuit (explicitGen v w w₂ r R hR_le hM_out)
    |bernoulliAverage σ
        (fun x => if C.eval Unbounded.interpretation x 0 = true then (1 : ℝ) else 0) - 1 / 2| ≤
      expBiasConst * σ⁻¹ ^ 2 * (Real.log (n : ℝ)) ^ 6 / (n : ℝ) := by
  intro n C
  have hv_prime : Nat.Prime v := Fact.out
  have hv_pos : 0 < v := hv_prime.pos
  have : NeZero v := ⟨hv_pos.ne'⟩
  have hA_ge100 : 100 ≤ expConstA := by
    unfold expConstA; have := expC0_ge_pow10; omega
  have hD_le_2A : expConstD ≤ 2 * expConstA := by
    unfold expConstD expConstA
    rw [expC3_eq_add_three, expC2_eq_add, expC3_eq_add_three]; omega
  have hinv_ge2 : 2 ≤ σ⁻¹ := by rw [le_inv_comm₀ (by norm_num) hσ0]; simpa using hσ1
  have hlog_inv_pos : 0 < Real.log (σ⁻¹) := Real.log_pos (by linarith)
  have hln2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hln2_lt : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have hlogv_pos : 0 < Real.log (v : ℝ) := by linarith only [hlogv_ge86]
  set t : ℝ := (v : ℝ) ^ ((1 : ℝ) / 10)
  have ht_pos : 0 < t := by linarith only [ht_ge2]
  set p : ℝ := tribeZeroProb v w σ
  set M : ℕ := explicitWalkSpace v (w - w₂) r
  set u := explicitSeedSize v (w - w₂) r R
  set G := explicitGen v w w₂ r R hR_le hM_out
  have hη_le : ((M * v ^ expC2 : ℕ) : ℝ) * p ≤ 1 / (v : ℝ) ^ 2 := by
    have hMc2_le : ((M * v ^ expC2 : ℕ) : ℝ) ≤ (v : ℝ) ^ (expC0 + expC2) := by
      have hnat : M * v ^ expC2 ≤ v ^ (expC0 + expC2) := by
        rw [pow_add]; exact Nat.mul_le_mul_right _ hM_out
      exact_mod_cast hnat
    have hvA_split : (v : ℝ) ^ expConstA = (v : ℝ) ^ (expC0 + expC2) * (v : ℝ) ^ 2 := by
      unfold expConstA; rw [pow_add]
    calc ((M * v ^ expC2 : ℕ) : ℝ) * p
        ≤ (v : ℝ) ^ (expC0 + expC2) * ((v : ℝ) ^ expConstA)⁻¹ :=
          mul_le_mul hMc2_le hp_ub hp_pos.le (by positivity)
      _ = 1 / (v : ℝ) ^ 2 := by
          rw [hvA_split, mul_inv, one_div]
          have hne : (v : ℝ) ^ (expC0 + expC2) ≠ 0 := pow_ne_zero _ (by positivity)
          generalize (v : ℝ) ^ (expC0 + expC2) = S at hne ⊢
          field_simp [hne]
  have hu_ge_vc2 : v ^ expC2 ≤ u := by
    dsimp only [u]
    rw [explicitSeedSize_eq_mul]
    have h1 : 1 ≤ R * M := Nat.mul_pos hR1 (by omega)
    calc v ^ expC2 = 1 * v ^ expC2 := (one_mul _).symm
      _ ≤ R * M * v ^ expC2 := Nat.mul_le_mul_right _ h1
  have hu_ge2 : 2 ≤ u := by
    have hc2_ge1 : 1 ≤ expC2 := by have := expC2_ge_ten; omega
    have h1 : v ≤ v ^ expC2 := Nat.le_self_pow (by omega) v
    have := hv_prime.two_le; omega
  have hlogu_ge : (expC2 : ℝ) * Real.log (v : ℝ) ≤ Real.log (u : ℝ) := by
    have h := Real.log_le_log (by positivity)
      (by exact_mod_cast hu_ge_vc2 : ((v ^ expC2 : ℕ) : ℝ) ≤ u)
    simpa [Real.log_pow] using h
  have hlogu_le : Real.log (u : ℝ) ≤ (expConstD : ℝ) * Real.log (v : ℝ) := by
    have h := Real.log_le_log (by positivity)
      (by exact_mod_cast hu_le_vD : (u : ℝ) ≤ ((v ^ expConstD : ℕ) : ℝ))
    simpa [Real.log_pow] using h
  have hlogu_pos : 0 < Real.log (u : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < u))
  have hnz0 :=
    hG_samp.to_isSamplerNonzero_of_two_le hu_ge2 hinv_ge2 (by linarith) (by norm_num)
  have hc_le108 : 2 * Real.exp (2 / Real.log 2) * 2 ≤ 108 := by
    have hdiv_le3 : 2 / Real.log 2 ≤ 3 := by
      rw [div_le_iff₀ hln2_pos]; linarith [Real.log_two_gt_d9]
    have hexp3 : Real.exp 3 ≤ 27 := by
      calc Real.exp 3 = (Real.exp 1) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
        _ ≤ (3 : ℝ) ^ 3 := pow_le_pow_left₀ (Real.exp_pos 1).le
            (by linarith [Real.exp_one_lt_d9]) 3
        _ = 27 := by norm_num
    linarith [(Real.exp_le_exp.mpr hdiv_le3).trans hexp3]
  have hG_nz : IsSamplerNonzero G σ⁻¹ σ⁻¹ 108 := fun f hμ => by
    refine (hnz0 f hμ).trans ?_
    have hμ0 := coordMean_nonneg f
    have hinv0 : 0 ≤ σ⁻¹ := by positivity
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc_le108 hinv0) hinv0) hμ0
  have hwv_samp : (w : ℝ) / (v : ℝ) ≤ 1 / (σ⁻¹ * σ⁻¹ * Real.log (u : ℝ)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    have hD_le_r : (expConstD : ℝ) ≤ 2 * (expConstA : ℝ) := by exact_mod_cast hD_le_2A
    have hA_r : (100 : ℝ) ≤ (expConstA : ℝ) := by exact_mod_cast hA_ge100
    have h400A : 400 * (expConstA : ℝ) ≤ t ^ 6 := by
      have h1 : 400 * (expConstA : ℝ) ≤ 4 * (expConstA : ℝ) ^ 2 := by nlinarith only [hA_r]
      have h2 : 4 * (expConstA : ℝ) ^ 2 ≤ t ^ 5 := by
        have hA2_nn : (0 : ℝ) ≤ (expConstA : ℝ) ^ 2 := sq_nonneg _
        linarith only [h64A2, hA2_nn]
      have h3 : t ^ 5 ≤ t ^ 6 := by
        have ht5_nn : (0 : ℝ) ≤ t ^ 5 := by positivity
        nlinarith only [ht_ge2, ht5_nn]
      linarith only [h1, h2, h3]
    calc (w : ℝ) * (σ⁻¹ * σ⁻¹ * Real.log (u : ℝ))
        ≤ (2 * Real.log (v : ℝ)) * (t * t * ((expConstD : ℝ) * Real.log (v : ℝ))) := by gcongr
      _ ≤ (2 * (10 * t)) * (t * t * ((2 * (expConstA : ℝ)) * (10 * t))) := by gcongr
      _ = (400 * (expConstA : ℝ)) * t ^ 4 := by ring
      _ ≤ t ^ 6 * t ^ 4 := by gcongr
      _ = t ^ 10 := by ring
      _ = (v : ℝ) := ht10
  set m : ℕ := Nat.ceil (Real.log (v : ℝ))
  set K : ℕ := 2 * m + 1
  have hm_ge86 : 86 ≤ m := by
    have : (86 : ℝ) ≤ (m : ℝ) := hlogv_ge86.trans (Nat.le_ceil _)
    exact_mod_cast this
  have hK_le_3logv : (K : ℝ) ≤ 3 * Real.log (v : ℝ) := by
    have hm_lt : (m : ℝ) < Real.log (v : ℝ) + 1 := Nat.ceil_lt_add_one hlogv_pos.le
    dsimp only [K]; push_cast; linarith only [hm_lt, hlogv_ge86]
  have hKu : K ≤ u := by
    have hK_lt_v : K ≤ v := by
      have hK_r : (K : ℝ) ≤ (v : ℝ) := by
        calc (K : ℝ) ≤ 3 * Real.log (v : ℝ) := hK_le_3logv
          _ ≤ 30 * t := by linarith only [hlogv_le_10t]
          _ ≤ t ^ 10 := by
              have h32 : (32 : ℝ) ≤ t ^ 5 := by
                calc (32 : ℝ) = (2 : ℝ) ^ 5 := by norm_num
                  _ ≤ t ^ 5 := pow_le_pow_left₀ (by norm_num) ht_ge2 5
              have h32' : (32 : ℝ) ≤ t ^ 9 :=
                h32.trans (pow_le_pow_right₀ (by linarith only [ht_ge2]) (by omega))
              nlinarith only [h32', ht_pos]
          _ = (v : ℝ) := ht10
      exact_mod_cast hK_r
    have hv_le_u : v ≤ u :=
      (Nat.le_self_pow (by have := expC2_ge_ten; omega) v).trans hu_ge_vc2
    exact hK_lt_v.trans hv_le_u
  set d : ℝ := 4 * Real.log (Real.log (u : ℝ)) / Real.log (σ⁻¹)
  have hbias := lem_sampler_to_bias (K := K) (G := G) (σ := σ) (β := σ⁻¹) (c_s := 108) (d := d)
    hσ0 (by linarith) hσw_half (by positivity) (by norm_num) ⟨m, rfl⟩ hKu hG_nz hG_des hwv_samp
  dsimp only at hbias
  set μ_Δ : ℝ := 108 * σ⁻¹ * σ⁻¹ * (K : ℝ) ^ 2 * (w : ℝ) * ((v : ℝ) * σ ^ (2 * w))
  set M_Δ : ℝ := (1 / 2 : ℝ) * (K : ℝ) ^ 2 * ((v : ℝ) * σ ^ w) * (w : ℝ) * σ ^ d
  set δ : ℝ := 2 * μ_Δ * Real.exp (2 * M_Δ)
  have hσ_d : σ ^ d = ((Real.log (u : ℝ)) ^ 4)⁻¹ := by
    have h1 : σ ^ d = Real.exp (Real.log σ * d) := Real.rpow_def_of_pos hσ0 d
    have hlog_neg : Real.log σ = -Real.log (σ⁻¹) := by rw [Real.log_inv, neg_neg]
    rw [h1, hlog_neg]
    have harg : -Real.log (σ⁻¹) * d = -(4 * Real.log (Real.log (u : ℝ))) := by
      dsimp only [d]
      calc -Real.log (σ⁻¹) * (4 * Real.log (Real.log (u : ℝ)) / Real.log (σ⁻¹))
          = -(4 * Real.log (Real.log (u : ℝ)) * (Real.log (σ⁻¹) / Real.log (σ⁻¹))) := by ring
        _ = -(4 * Real.log (Real.log (u : ℝ))) := by rw [div_self hlog_inv_pos.ne', mul_one]
    rw [harg, Real.exp_neg, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul,
      Real.exp_log hlogu_pos]
  have hM_le1 : M_Δ ≤ 1 := by
    have hc2_ge10 : (10 : ℝ) ≤ (expC2 : ℝ) := by exact_mod_cast expC2_ge_ten
    have hA_le_2c2 : (expConstA : ℝ) ≤ 2 * (expC2 : ℝ) := by
      have : expConstA ≤ 2 * expC2 := by
        unfold expConstA; rw [expC2_eq_add, expC3_eq_add_three]; omega
      exact_mod_cast this
    have h9A_le : 9 * (expConstA : ℝ) ≤ (expC2 : ℝ) ^ 4 := by
      have h1 : 9 * (expConstA : ℝ) ≤ 18 * (expC2 : ℝ) := by linarith only [hA_le_2c2]
      have h2 : (1000 : ℝ) ≤ (expC2 : ℝ) ^ 3 := by
        calc (1000 : ℝ) = (10 : ℝ) ^ 3 := by norm_num
          _ ≤ (expC2 : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hc2_ge10 3
      have hpow : (expC2 : ℝ) ^ 4 = (expC2 : ℝ) ^ 3 * (expC2 : ℝ) := by ring
      rw [hpow]; nlinarith only [h1, h2, hc2_ge10]
    have hlogu4 : (expC2 : ℝ) ^ 4 * (Real.log (v : ℝ)) ^ 4 ≤ (Real.log (u : ℝ)) ^ 4 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) hlogu_ge 4
    dsimp only [M_Δ]
    rw [hv_σw, hσ_d, ← div_eq_mul_inv, div_le_one (by positivity)]
    calc (1 / 2 : ℝ) * (K : ℝ) ^ 2 * ((expConstA : ℝ) * Real.log (v : ℝ)) * (w : ℝ)
        ≤ (1 / 2 : ℝ) * (3 * Real.log (v : ℝ)) ^ 2 * ((expConstA : ℝ) * Real.log (v : ℝ)) *
            (2 * Real.log (v : ℝ)) := by gcongr
      _ = (9 * (expConstA : ℝ)) * (Real.log (v : ℝ)) ^ 4 := by ring
      _ ≤ (expC2 : ℝ) ^ 4 * (Real.log (v : ℝ)) ^ 4 := by gcongr
      _ ≤ (Real.log (u : ℝ)) ^ 4 := hlogu4
  have hexp_2M : Real.exp (2 * M_Δ) ≤ 8 := by
    have he2 : Real.exp 2 ≤ 8 := by
      have h1 : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
      have h2 : (Real.exp 1) ^ 2 ≤ (2.72 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (Real.exp_pos 1).le h1.le 2
      rw [← Real.exp_nat_mul, Nat.cast_ofNat, mul_one] at h2
      norm_num at h2; linarith only [h2]
    exact (Real.exp_le_exp.mpr (by linarith only [hM_le1])).trans he2
  have hlogv_le_logn : Real.log (v : ℝ) ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_mul_of_pos_right v (by omega))
  have hlogn_ge1 : 1 ≤ Real.log (n : ℝ) := by linarith only [hlogv_ge86, hlogv_le_logn]
  have hμ_le :
      μ_Δ ≤ 3888 * (expConstA : ℝ) ^ 2 * σ⁻¹ ^ 2 * (Real.log (n : ℝ)) ^ 6 / (n : ℝ) := by
    have h2w : (v : ℝ) * σ ^ (2 * w) * (w : ℝ) =
        (expConstA : ℝ) ^ 2 * (Real.log (v : ℝ)) ^ 2 * (w : ℝ) ^ 2 / (n : ℝ) := by
      rw [two_mul, pow_add, ← mul_assoc, hv_σw, hσw_eq]
      dsimp only [n]; push_cast
      have hv_ne : (v : ℝ) ≠ 0 := by positivity
      have hw_ne : (w : ℝ) ≠ 0 := by positivity
      field_simp [hv_ne, hw_ne]
    have hK2 : (K : ℝ) ^ 2 ≤ 9 * (Real.log (v : ℝ)) ^ 2 := by
      have h := pow_le_pow_left₀ (by positivity) hK_le_3logv 2
      linarith only [h, show (3 * Real.log (v : ℝ)) ^ 2 = 9 * (Real.log (v : ℝ)) ^ 2 by ring]
    have hw2 : (w : ℝ) ^ 2 ≤ 4 * (Real.log (v : ℝ)) ^ 2 := by
      have h := pow_le_pow_left₀ (by positivity) hw_le_2logv 2
      linarith only [h, show (2 * Real.log (v : ℝ)) ^ 2 = 4 * (Real.log (v : ℝ)) ^ 2 by ring]
    dsimp only [μ_Δ]
    calc 108 * σ⁻¹ * σ⁻¹ * (K : ℝ) ^ 2 * (w : ℝ) * ((v : ℝ) * σ ^ (2 * w))
        = 108 * σ⁻¹ ^ 2 * (K : ℝ) ^ 2 * ((v : ℝ) * σ ^ (2 * w) * (w : ℝ)) := by ring
      _ = 108 * σ⁻¹ ^ 2 * (K : ℝ) ^ 2 *
            ((expConstA : ℝ) ^ 2 * (Real.log (v : ℝ)) ^ 2 * (w : ℝ) ^ 2 / (n : ℝ)) := by
          rw [h2w]
      _ ≤ 108 * σ⁻¹ ^ 2 * (9 * (Real.log (v : ℝ)) ^ 2) *
            ((expConstA : ℝ) ^ 2 * (Real.log (v : ℝ)) ^ 2 *
              (4 * (Real.log (v : ℝ)) ^ 2) / (n : ℝ)) := by
          gcongr
      _ = 3888 * (expConstA : ℝ) ^ 2 * σ⁻¹ ^ 2 * (Real.log (v : ℝ)) ^ 6 / (n : ℝ) := by ring
      _ ≤ 3888 * (expConstA : ℝ) ^ 2 * σ⁻¹ ^ 2 * (Real.log (n : ℝ)) ^ 6 / (n : ℝ) := by gcongr
  have hδ_le :
      δ ≤ 62208 * (expConstA : ℝ) ^ 2 * σ⁻¹ ^ 2 * (Real.log (n : ℝ)) ^ 6 / (n : ℝ) := by
    dsimp only [δ]
    calc 2 * μ_Δ * Real.exp (2 * M_Δ)
        ≤ 2 * (3888 * (expConstA : ℝ) ^ 2 * σ⁻¹ ^ 2 * (Real.log (n : ℝ)) ^ 6 / (n : ℝ)) * 8 := by
          gcongr
      _ = 62208 * (expConstA : ℝ) ^ 2 * σ⁻¹ ^ 2 * (Real.log (n : ℝ)) ^ 6 / (n : ℝ) := by ring
  have hfac_ge_v2 : (v : ℝ) ^ 2 ≤ (Nat.factorial K : ℝ) := by
    have hm_pow : (v : ℝ) ^ 4 ≤ (m : ℝ) ^ m := by
      have he4 : Real.exp 4 ≤ (86 : ℝ) := by
        calc Real.exp 4 = (Real.exp 1) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
          _ ≤ (3 : ℝ) ^ 4 := pow_le_pow_left₀ (Real.exp_pos 1).le
              (by linarith [Real.exp_one_lt_d9]) 4
          _ ≤ 86 := by norm_num
      have h4log : (v : ℝ) ^ 4 ≤ Real.exp (4 * (m : ℝ)) := by
        calc (v : ℝ) ^ 4 = Real.exp (4 * Real.log (v : ℝ)) := by
              rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul,
                Real.exp_log (by positivity)]
          _ ≤ Real.exp (4 * (m : ℝ)) :=
              Real.exp_le_exp.mpr (by linarith [Nat.le_ceil (Real.log (v : ℝ))])
      calc (v : ℝ) ^ 4 ≤ Real.exp (4 * (m : ℝ)) := h4log
        _ = (Real.exp 4) ^ m := by rw [← Real.exp_nat_mul, mul_comm]
        _ ≤ (86 : ℝ) ^ m := pow_le_pow_left₀ (Real.exp_pos 4).le he4 m
        _ ≤ (m : ℝ) ^ m := pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hm_ge86) m
    have hfac_m : (m : ℝ) ^ m ≤ (Nat.factorial K : ℝ) := by
      have hnat : m ^ m ≤ Nat.factorial K :=
        (pow_le_factorial_two_mul m).trans (Nat.factorial_le (by dsimp only [K]; omega))
      exact_mod_cast hnat
    have hv2_le4 : (v : ℝ) ^ 2 ≤ (v : ℝ) ^ 4 :=
      pow_le_pow_right₀ (by exact_mod_cast hv_prime.one_le) (by norm_num)
    exact hv2_le4.trans (hm_pow.trans hfac_m)
  have hn_le_v2 : (n : ℝ) ≤ (v : ℝ) ^ 2 := by
    have : n ≤ v ^ 2 := by dsimp only [n]; rw [sq]; exact Nat.mul_le_mul_left v hw_lt_v.le
    exact_mod_cast this
  have hfac_ge_n : (n : ℝ) ≤ (Nat.factorial K : ℝ) := hn_le_v2.trans hfac_ge_v2
  have htail_le : (1 + δ) * ((u : ℝ) * p) ^ K / (Nat.factorial K : ℝ) ≤ 1 / (n : ℝ) + δ := by
    have hup1 : ((u : ℝ) * p) ^ K ≤ 1 := pow_le_one₀ (by positivity) (hup_le.trans hln2_lt.le)
    have hfac1 : (1 : ℝ) ≤ (Nat.factorial K : ℝ) := by exact_mod_cast Nat.factorial_pos K
    have hδ_nn : 0 ≤ δ := by positivity
    calc (1 + δ) * ((u : ℝ) * p) ^ K / (Nat.factorial K : ℝ)
        ≤ (1 + δ) * 1 / (Nat.factorial K : ℝ) := by gcongr
      _ = 1 / (Nat.factorial K : ℝ) + δ / (Nat.factorial K : ℝ) := by ring
      _ ≤ 1 / (n : ℝ) + δ / 1 := by gcongr
      _ = 1 / (n : ℝ) + δ := by rw [div_one]
  have hexp_up : Real.exp ((u : ℝ) * p) ≤ 2 := by
    calc Real.exp ((u : ℝ) * p) ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr hup_le
      _ = 2 := Real.exp_log (by norm_num)
  have htb : |targetBias u v w σ - 1 / 2| ≤ 2 / (n : ℝ) := by
    have hv2_ge2 : (2 : ℝ) ≤ (v : ℝ) ^ 2 := by
      have hv2 : (2 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv_prime.two_le
      nlinarith only [hv2]
    have hη_half : ((M * v ^ expC2 : ℕ) : ℝ) * p ≤ 1 / 2 :=
      hη_le.trans (by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hv2_ge2])
    have hp_le_v2 : p ≤ 1 / (v : ℝ) ^ 2 := by
      refine hp_ub.trans ?_
      rw [one_div]
      exact inv_anti₀ (by positivity)
        (pow_le_pow_right₀ (by exact_mod_cast hv_prime.one_le) (by omega))
    have hp_half : p ≤ 1 / 2 :=
      hp_le_v2.trans
        (by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hv2_ge2])
    have h1 := abs_pow_sub_half_le hp_pos hp_half (by positivity) hη_half hup_ge hup_le
    have hinv_le : 1 / (v : ℝ) ^ 2 ≤ 1 / (n : ℝ) :=
      one_div_le_one_div_of_le (by positivity) hn_le_v2
    change |(1 - p) ^ u - 1 / 2| ≤ 2 / (n : ℝ)
    calc |(1 - p) ^ u - 1 / 2| ≤ p + ((M * v ^ expC2 : ℕ) : ℝ) * p := h1
      _ ≤ 1 / (v : ℝ) ^ 2 + 1 / (v : ℝ) ^ 2 := add_le_add hp_le_v2 hη_le
      _ ≤ 1 / (n : ℝ) + 1 / (n : ℝ) := add_le_add hinv_le hinv_le
      _ = 2 / (n : ℝ) := by ring
  have hinv2_ge1 : 1 ≤ σ⁻¹ ^ 2 := by nlinarith only [hinv_ge2]
  have hlog6_ge1 : 1 ≤ (Real.log (n : ℝ)) ^ 6 := one_le_pow₀ hlogn_ge1
  have h3_le : 3 / (n : ℝ) ≤ 10 * σ⁻¹ ^ 2 * (Real.log (n : ℝ)) ^ 6 / (n : ℝ) := by
    have h1 : (3 : ℝ) ≤ 10 * σ⁻¹ ^ 2 * (Real.log (n : ℝ)) ^ 6 := by
      nlinarith only [hinv2_ge1, hlog6_ge1]
    exact div_le_div_of_nonneg_right h1 (by positivity)
  have htri := abs_sub_le
    (bernoulliAverage σ (fun x => if alFun G x = true then (1 : ℝ) else 0))
    (targetBias u v w σ) (1 / 2)
  have hδ_nn : 0 ≤ δ := by positivity
  have h3δ : 3 * δ ≤
      186624 * (expConstA : ℝ) ^ 2 * σ⁻¹ ^ 2 * (Real.log (n : ℝ)) ^ 6 / (n : ℝ) := by
    calc 3 * δ
        ≤ 3 * (62208 * (expConstA : ℝ) ^ 2 * σ⁻¹ ^ 2 * (Real.log (n : ℝ)) ^ 6 / (n : ℝ)) := by
          gcongr
      _ = 186624 * (expConstA : ℝ) ^ 2 * σ⁻¹ ^ 2 * (Real.log (n : ℝ)) ^ 6 / (n : ℝ) := by ring
  have hcoeff_le : (186624 * (expConstA : ℝ) ^ 2 + 10) *
      (σ⁻¹ ^ 2 * (Real.log (n : ℝ)) ^ 6 / (n : ℝ)) ≤
      expBiasConst * σ⁻¹ ^ 2 * (Real.log (n : ℝ)) ^ 6 / (n : ℝ) := by
    unfold expBiasConst
    have hnn : 0 ≤ σ⁻¹ ^ 2 * (Real.log (n : ℝ)) ^ 6 / (n : ℝ) := by positivity
    have hA2_nn : (0 : ℝ) ≤ (expConstA : ℝ) ^ 2 := sq_nonneg _
    have hstep : (186624 : ℝ) * (expConstA : ℝ) ^ 2 + 10 ≤ 200000 * (expConstA : ℝ) ^ 2 + 10 := by
      linarith only [hA2_nn]
    calc (186624 * (expConstA : ℝ) ^ 2 + 10) * (σ⁻¹ ^ 2 * (Real.log (n : ℝ)) ^ 6 / (n : ℝ))
        ≤ (200000 * (expConstA : ℝ) ^ 2 + 10) * (σ⁻¹ ^ 2 * (Real.log (n : ℝ)) ^ 6 / (n : ℝ)) :=
          mul_le_mul_of_nonneg_right hstep hnn
      _ = (200000 * (expConstA : ℝ) ^ 2 + 10) * σ⁻¹ ^ 2 * (Real.log (n : ℝ)) ^ 6 / (n : ℝ) := by
          ring
  change |bernoulliAverage σ (fun x => if alFun G x = true then (1 : ℝ) else 0) - 1 / 2| ≤ _
  calc |bernoulliAverage σ (fun x => if alFun G x = true then (1 : ℝ) else 0) - 1 / 2|
      ≤ δ * Real.exp ((u : ℝ) * p) + (1 + δ) * ((u : ℝ) * p) ^ K / (Nat.factorial K : ℝ) +
          |targetBias u v w σ - 1 / 2| := by linarith only [htri, hbias]
    _ ≤ δ * 2 + (1 / (n : ℝ) + δ) + 2 / (n : ℝ) := by gcongr
    _ = 3 * δ + 3 / (n : ℝ) := by ring
    _ ≤ 186624 * (expConstA : ℝ) ^ 2 * σ⁻¹ ^ 2 * (Real.log (n : ℝ)) ^ 6 / (n : ℝ) +
          10 * σ⁻¹ ^ 2 * (Real.log (n : ℝ)) ^ 6 / (n : ℝ) := add_le_add h3δ h3_le
    _ = (186624 * (expConstA : ℝ) ^ 2 + 10) *
          (σ⁻¹ ^ 2 * (Real.log (n : ℝ)) ^ 6 / (n : ℝ)) := by ring
    _ ≤ expBiasConst * σ⁻¹ ^ 2 * (Real.log (n : ℝ)) ^ 6 / (n : ℝ) := hcoeff_le

/-! ### Theorem 4: Explicit Monotone Depth-3 Tradeoff Resilient Circuits Under `B_σ` -/

/-- **Theorem 4 (`thm:resilient_explicit`, `AL_june26.tex:194-200`, `479-491`)**, explicit
non-asymptotic polylog form: for every prime `v ≥ expMinPrime`, `σ ∈ (0, 1/2]`, and `w` satisfying
`σ^(-w) = expConstC · v / ln v` and `expDesignCutoff v σ < w`, the explicit computable monotone
depth-`3` circuit `C = alCircuit (explicitGen ...)` on `n = v · w` bits has size `≤ n ^ (D + 2)`,
is `((expResConst · σ⁻² / ln(σ⁻¹)) · (ln n)^2 / n)`-tradeoff resilient under `B_σ`, and satisfies
`|𝔼[C(B_σ)] - 1 / 2| ≤ expBiasConst · σ⁻² · (ln n)^6 / n`. -/
theorem thm_resilient_explicit {v w : ℕ} [Fact (Nat.Prime v)] {σ : ℝ}
    (hσ0 : 0 < σ) (hσ1 : σ ≤ 1 / 2)
    (hparam : (σ⁻¹) ^ w = expConstC * (v : ℝ) / Real.log (v : ℝ))
    (hv_big : expMinPrime ≤ v)
    (hw_big : expDesignCutoff v σ < w) :
    let n := v * w
    let r := Nat.ceil (Real.log (2 * σ⁻¹) / expBaseGap)
    let w₂ := expDesignCutoff v σ
    let R := explicitAlignR v w σ
    ∃ (hR : R ≤ v ^ expC3) (hM : explicitWalkSpace v (w - w₂) r ≤ v ^ expC0),
      let C := alCircuit (explicitGen v w w₂ r R hR hM)
      IsMonotoneUnbounded C ∧
      C.depth ≤ 3 ∧
      C.size ≤ n ^ (expConstD + 2) ∧
      IsTradeoffResilient (bernoulliDist n σ hσ0.le (by linarith))
        (expResConst * σ⁻¹ ^ 2 / Real.log (σ⁻¹) * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ)))
        (fun x => C.eval Unbounded.interpretation x 0) ∧
      |bernoulliAverage σ
          (fun x => if C.eval Unbounded.interpretation x 0 = true then (1 : ℝ) else 0)
          - 1 / 2| ≤
        expBiasConst * σ⁻¹ ^ 2 * (Real.log (n : ℝ)) ^ 6 / (n : ℝ) := by
  intro n r w₂ R
  have hv_prime : Nat.Prime v := Fact.out
  have hv_pos : 0 < v := hv_prime.pos
  have : NeZero v := ⟨hv_pos.ne'⟩
  have hA_ge100 : 100 ≤ expConstA := by unfold expConstA; have := expC0_ge_pow10; omega
  have hA_pos : (0 : ℝ) < (expConstA : ℝ) := by positivity
  have hw_ge10 : 10 ≤ w := by
    have hD10 : 10 ≤ expConstD := by unfold expConstD; have := expC2_ge_ten; omega
    dsimp only [expDesignCutoff] at hw_big; omega
  have hinv_ge2 : 2 ≤ σ⁻¹ := by rw [le_inv_comm₀ (by norm_num) hσ0]; simpa using hσ1
  -- Tenth-root parameterization `t := v ^ (1 / 10)` so `t ^ 10 = v`
  set t : ℝ := (v : ℝ) ^ ((1 : ℝ) / 10)
  have ht_pos : 0 < t := Real.rpow_pos_of_pos (by positivity) _
  have ht10 : t ^ 10 = (v : ℝ) := by
    dsimp only [t]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have hv_ge_4096 : (4096 : ℝ) * (expConstA : ℝ) ^ 4 ≤ t ^ 10 := by
    rw [ht10]; exact_mod_cast hv_big
  have h64A2 : 64 * (expConstA : ℝ) ^ 2 ≤ t ^ 5 := by
    have hsq : (64 * (expConstA : ℝ) ^ 2) ^ 2 ≤ (t ^ 5) ^ 2 := by
      calc (64 * (expConstA : ℝ) ^ 2) ^ 2 = 4096 * (expConstA : ℝ) ^ 4 := by ring
        _ ≤ t ^ 10 := hv_ge_4096
        _ = (t ^ 5) ^ 2 := by ring
    exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by positivity) hsq
  have ht_ge2 : 2 ≤ t := by
    have h10 : (2 : ℝ) ^ 10 ≤ t ^ 10 := by
      have hA1 : (1 : ℝ) ≤ (expConstA : ℝ) ^ 4 :=
        one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ expConstA))
      linarith only [hv_ge_4096, hA1, show (2 : ℝ) ^ 10 = 1024 by norm_num]
    exact le_of_pow_le_pow_left₀ (by norm_num : 10 ≠ 0) ht_pos.le h10
  have hlogv_le_10t : Real.log (v : ℝ) ≤ 10 * t := by
    have h1 : Real.log t ≤ t := by linarith [Real.log_le_sub_one_of_pos ht_pos]
    have h2 : Real.log (v : ℝ) = 10 * Real.log t := by rw [← ht10, Real.log_pow]; norm_num
    linarith only [h1, h2]
  have hlogv_ge86 : 86 ≤ Real.log (v : ℝ) := by
    have hexp86_le_A : Real.exp 86 ≤ (expConstA : ℝ) := by
      have h3_lt_10 : (3 : ℝ) ^ 2 ≤ 10 := by norm_num
      have h3_86 : (3 : ℝ) ^ 86 ≤ (10 : ℝ) ^ 43 := by
        calc (3 : ℝ) ^ 86 = ((3 : ℝ) ^ 2) ^ 43 := by rw [← pow_mul]
          _ ≤ (10 : ℝ) ^ 43 := pow_le_pow_left₀ (by positivity) h3_lt_10 43
      have hexp3 : Real.exp 86 ≤ (3 : ℝ) ^ 86 := by
        calc Real.exp 86 = (Real.exp 1) ^ 86 := by rw [← Real.exp_nat_mul]; norm_num
          _ ≤ (3 : ℝ) ^ 86 := pow_le_pow_left₀ (Real.exp_pos 1).le
              (by linarith [Real.exp_one_lt_d9]) 86
      have h10_le_A : (10 : ℝ) ^ 43 ≤ (expConstA : ℝ) := by
        have hnat : 10 ^ 43 ≤ expConstA := by
          unfold expConstA; have := expC0_ge_pow10; omega
        exact_mod_cast hnat
      exact hexp3.trans (h3_86.trans h10_le_A)
    have hA_le_v : (expConstA : ℝ) ≤ (v : ℝ) := by
      have hnat : expConstA ≤ v := by
        have h1 : expConstA ≤ expConstA ^ 4 :=
          Nat.le_self_pow (by norm_num : 4 ≠ 0) expConstA
        unfold expMinPrime at hv_big; omega
      exact_mod_cast hnat
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 86) (hexp86_le_A.trans hA_le_v)
  have hlogv_pos : 0 < Real.log (v : ℝ) := by linarith only [hlogv_ge86]
  have hσw_le_v : (σ⁻¹) ^ w ≤ (v : ℝ) := by
    rw [hparam, expConstC, one_div, inv_mul_eq_div, div_div]
    refine div_le_self (by positivity) ?_
    have hA1 : (1 : ℝ) ≤ (expConstA : ℝ) := by exact_mod_cast (by omega : 1 ≤ expConstA)
    nlinarith only [hA1, hlogv_ge86]
  have hv_σw : (v : ℝ) * σ ^ w = (expConstA : ℝ) * Real.log (v : ℝ) := by
    have hinv_eq : σ ^ w = ((σ⁻¹) ^ w)⁻¹ := by rw [inv_pow, inv_inv]
    rw [hinv_eq, hparam, expConstC]
    have hv_ne : (v : ℝ) ≠ 0 := by positivity
    field_simp [hA_pos.ne', hv_ne, hlogv_pos.ne']
  have hσw_eq : σ ^ w = (expConstA : ℝ) * Real.log (v : ℝ) / (v : ℝ) := by
    rw [eq_div_iff (by positivity : (v : ℝ) ≠ 0), mul_comm]; exact hv_σw
  have hw_lt_v : w < v := by
    have h2w : (2 : ℝ) ^ w ≤ (v : ℝ) :=
      (pow_le_pow_left₀ (by norm_num) hinv_ge2 w).trans hσw_le_v
    have hnat : 2 ^ w ≤ v := by exact_mod_cast h2w
    exact (Nat.lt_two_pow_self (n := w)).trans_le hnat
  have hw_le_2logv : (w : ℝ) ≤ 2 * Real.log (v : ℝ) := by
    have hlog_inv_ge : (1 / 2 : ℝ) < Real.log (σ⁻¹) :=
      (by linarith [Real.log_two_gt_d9] : (1 / 2 : ℝ) < Real.log 2).trans_le
        (Real.log_le_log (by norm_num) hinv_ge2)
    have hlog := Real.log_le_log (by positivity) hσw_le_v
    rw [Real.log_pow] at hlog
    have hw0 : (0 : ℝ) ≤ (w : ℝ) := by positivity
    nlinarith only [hlog, hlog_inv_ge, hw0]
  have hinv_le_t : σ⁻¹ ≤ t := by
    have h10 : (σ⁻¹) ^ 10 ≤ t ^ 10 := by
      rw [ht10]
      exact (pow_le_pow_right₀ (by linarith only [hinv_ge2]) hw_ge10).trans hσw_le_v
    exact le_of_pow_le_pow_left₀ (by norm_num : 10 ≠ 0) ht_pos.le h10
  have h4A2_log2 : 4 * (expConstA : ℝ) ^ 2 * (Real.log (v : ℝ)) ^ 2 ≤ (v : ℝ) := by
    have hlog2 : (Real.log (v : ℝ)) ^ 2 ≤ 100 * t ^ 2 := by
      have h := pow_le_pow_left₀ hlogv_pos.le hlogv_le_10t 2
      linarith only [h, show (10 * t) ^ 2 = 100 * t ^ 2 by ring]
    have ht3_ge8 : (8 : ℝ) ≤ t ^ 3 := by
      calc (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
        _ ≤ t ^ 3 := pow_le_pow_left₀ (by norm_num) ht_ge2 3
    calc 4 * (expConstA : ℝ) ^ 2 * (Real.log (v : ℝ)) ^ 2
        ≤ 4 * (expConstA : ℝ) ^ 2 * (100 * t ^ 2) := by gcongr
      _ = (400 / 64 : ℝ) * (64 * (expConstA : ℝ) ^ 2) * t ^ 2 := by ring
      _ ≤ 8 * t ^ 5 * t ^ 2 := by
          have ht2_nn : (0 : ℝ) ≤ t ^ 2 := sq_nonneg _
          have ht5_nn : (0 : ℝ) ≤ t ^ 5 := by positivity
          nlinarith only [h64A2, ht2_nn, ht5_nn]
      _ ≤ t ^ 3 * t ^ 5 * t ^ 2 := by gcongr
      _ = t ^ 10 := by ring
      _ = (v : ℝ) := ht10
  have hσw_half : σ ^ w ≤ 1 / 2 := by
    rw [hσw_eq, div_le_iff₀ (by positivity)]
    have hA1 : (1 : ℝ) ≤ (expConstA : ℝ) := by exact_mod_cast (by omega : 1 ≤ expConstA)
    have h1 : (expConstA : ℝ) * Real.log (v : ℝ) ≤
        (expConstA : ℝ) ^ 2 * (Real.log (v : ℝ)) ^ 2 := by
      have hge1 : (1 : ℝ) ≤ (expConstA : ℝ) * Real.log (v : ℝ) := by
        nlinarith only [hA1, hlogv_ge86]
      nlinarith only [hge1]
    linarith only [h1, h4A2_log2]
  -- Pin `p = tribeZeroProb v w σ` tightly to `v ^ (-expConstA)`
  set p : ℝ := tribeZeroProb v w σ
  have hp_pos : 0 < p := pow_pos (by linarith only [hσw_half]) v
  have hp_ub : p ≤ ((v : ℝ) ^ expConstA)⁻¹ := by
    have h1 : p ≤ Real.exp (-((expConstA : ℝ) * Real.log (v : ℝ))) := by
      calc p = (1 - σ ^ w) ^ v := rfl
        _ ≤ (Real.exp (-(σ ^ w))) ^ v :=
            pow_le_pow_left₀ (by linarith only [hσw_half])
              (by linarith [Real.add_one_le_exp (-(σ ^ w))]) v
        _ = Real.exp (-((v : ℝ) * σ ^ w)) := by rw [← Real.exp_nat_mul]; congr 1; ring
        _ = Real.exp (-((expConstA : ℝ) * Real.log (v : ℝ))) := by rw [hv_σw]
    refine h1.trans_eq ?_
    rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by positivity)]
  have hp_lb : (1 / 2 : ℝ) * ((v : ℝ) ^ expConstA)⁻¹ ≤ p := by
    have h1x : Real.exp (-(σ ^ w) * (1 + 2 * σ ^ w)) ≤ 1 - σ ^ w := by
      set x := σ ^ w
      have h1 : 1 + x * (1 + 2 * x) ≤ Real.exp (x * (1 + 2 * x)) := by
        linarith [Real.add_one_le_exp (x * (1 + 2 * x))]
      have h2 : 1 ≤ (1 - x) * (1 + x * (1 + 2 * x)) := by
        have hident : (1 - x) * (1 + x * (1 + 2 * x)) - 1 = x ^ 2 * (1 - 2 * x) := by ring
        have hnn : 0 ≤ x ^ 2 * (1 - 2 * x) :=
          mul_nonneg (sq_nonneg x) (by linarith only [hσw_half])
        linarith only [hident, hnn]
      have h3 : (1 + x * (1 + 2 * x))⁻¹ ≤ 1 - x := by
        rw [inv_le_iff_one_le_mul₀ (by positivity)]; linarith only [h2]
      calc Real.exp (-x * (1 + 2 * x)) = (Real.exp (x * (1 + 2 * x)))⁻¹ := by
            rw [← Real.exp_neg]; congr 1; ring
        _ ≤ (1 + x * (1 + 2 * x))⁻¹ := inv_anti₀ (by positivity) h1
        _ ≤ 1 - x := h3
    have h2vσ2 : 2 * (v : ℝ) * σ ^ w * σ ^ w ≤ 1 / 2 := by
      rw [mul_assoc (2 : ℝ) (v : ℝ), hv_σw, hσw_eq]
      have hident : 2 * ((expConstA : ℝ) * Real.log (v : ℝ)) *
          ((expConstA : ℝ) * Real.log (v : ℝ) / (v : ℝ)) =
          (2 * (expConstA : ℝ) ^ 2 * (Real.log (v : ℝ)) ^ 2) / (v : ℝ) := by ring
      rw [hident, div_le_iff₀ (by positivity)]
      linarith only [h4A2_log2]
    have he_half' : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
      rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos _), inv_div, div_one]
      have hsq : (Real.exp (1 / 2)) ^ 2 ≤ (2 : ℝ) ^ 2 := by
        rw [← Real.exp_nat_mul]; norm_num; linarith [Real.exp_one_lt_d9]
      exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by norm_num) hsq
    have hvA_exp : ((v : ℝ) ^ expConstA)⁻¹ = Real.exp (-((expConstA : ℝ) * Real.log (v : ℝ))) := by
      rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by positivity)]
    calc (1 / 2 : ℝ) * ((v : ℝ) ^ expConstA)⁻¹
        ≤ Real.exp (-(1 / 2 : ℝ)) * Real.exp (-((expConstA : ℝ) * Real.log (v : ℝ))) := by
          rw [← hvA_exp]
          exact mul_le_mul_of_nonneg_right he_half' (by positivity)
      _ = Real.exp (-((expConstA : ℝ) * Real.log (v : ℝ)) - 1 / 2) := by
          rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-((v : ℝ) * σ ^ w * (1 + 2 * σ ^ w))) := by
          apply Real.exp_le_exp.mpr
          have h_eq : (v : ℝ) * σ ^ w * (1 + 2 * σ ^ w) =
              (expConstA : ℝ) * Real.log (v : ℝ) + 2 * (v : ℝ) * σ ^ w * σ ^ w := by
            calc (v : ℝ) * σ ^ w * (1 + 2 * σ ^ w)
                = (v : ℝ) * σ ^ w + 2 * (v : ℝ) * σ ^ w * σ ^ w := by ring
              _ = (expConstA : ℝ) * Real.log (v : ℝ) + 2 * (v : ℝ) * σ ^ w * σ ^ w := by rw [hv_σw]
          linarith only [h_eq, h2vσ2]
      _ = (Real.exp (-(σ ^ w) * (1 + 2 * σ ^ w))) ^ v := by
          rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ (1 - σ ^ w) ^ v := pow_le_pow_left₀ (Real.exp_pos _).le h1x v
  -- Bound `M = explicitWalkSpace v (w - w₂) r` between `v` and `v ^ expC0`
  set M : ℕ := explicitWalkSpace v (w - w₂) r
  have hM_ge_v : v ≤ M := le_explicitWalkSpace v (w - w₂) r
  have hM_le : M ≤ v ^ expC0 := by
    obtain ⟨_, hdeg⟩ := explicitExpander_power_bounds (v := v) hσ0 hσ1
    have hreal : (M : ℝ) ≤ ((v ^ expC0 : ℕ) : ℝ) := by
      dsimp only [M]
      rw [explicitWalkSpace_eq_mul, expC0_eq_add_one]
      push_cast
      have hinv1 : 1 ≤ σ⁻¹ := by linarith only [hinv_ge2]
      calc (v : ℝ) * ((expBaseDeg : ℝ) ^ r) ^ (w - w₂ - 1)
          ≤ (v : ℝ) * ((σ⁻¹) ^ expPowConst) ^ (w - w₂ - 1) := by gcongr
        _ = (v : ℝ) * ((σ⁻¹) ^ (w - w₂ - 1)) ^ expPowConst := by
            rw [← pow_mul, mul_comm expPowConst, pow_mul]
        _ ≤ (v : ℝ) * ((σ⁻¹) ^ w) ^ expPowConst := by gcongr; omega
        _ ≤ (v : ℝ) * (v : ℝ) ^ expPowConst := by gcongr
        _ = (v : ℝ) ^ (expPowConst + 1) := by rw [pow_succ']
    exact_mod_cast hreal
  -- Verify `1 ≤ R ≤ v ^ expC3`
  have hMc2_pos : (0 : ℝ) < ((M * v ^ expC2 : ℕ) : ℝ) := by
    have : 0 < M * v ^ expC2 := Nat.mul_pos (by omega) (Nat.pow_pos hv_pos)
    exact_mod_cast this
  have hln2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hln2_gt : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hln2_lt : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have hR1 : 1 ≤ R := by
    have hge1 : (1 : ℝ) ≤ (Real.log 2 / p) / ((M * v ^ expC2 : ℕ) : ℝ) := by
      rw [one_le_div hMc2_pos, le_div_iff₀ hp_pos]
      have hMc2_le : ((M * v ^ expC2 : ℕ) : ℝ) ≤ (v : ℝ) ^ (expC0 + expC2) := by
        have hnat : M * v ^ expC2 ≤ v ^ (expC0 + expC2) := by
          rw [pow_add]; exact Nat.mul_le_mul_right _ hM_le
        exact_mod_cast hnat
      have hvA_split : (v : ℝ) ^ expConstA = (v : ℝ) ^ (expC0 + expC2) * (v : ℝ) ^ 2 := by
        unfold expConstA; rw [pow_add]
      have hv2_ge2 : (2 : ℝ) ≤ (v : ℝ) ^ 2 := by
        have hv2 : (2 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv_prime.two_le
        nlinarith only [hv2]
      calc ((M * v ^ expC2 : ℕ) : ℝ) * p
          ≤ (v : ℝ) ^ (expC0 + expC2) * ((v : ℝ) ^ expConstA)⁻¹ :=
            mul_le_mul hMc2_le hp_ub hp_pos.le (by positivity)
        _ = ((v : ℝ) ^ 2)⁻¹ := by
            rw [hvA_split, mul_inv]
            have hne : (v : ℝ) ^ (expC0 + expC2) ≠ 0 := pow_ne_zero _ (by positivity)
            generalize (v : ℝ) ^ (expC0 + expC2) = S at hne ⊢
            field_simp [hne]
        _ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ (by norm_num) hv2_ge2
        _ ≤ Real.log 2 := hln2_gt.le
    exact Nat.one_le_iff_ne_zero.mpr fun h0 => by
      have hlt := Nat.lt_floor_add_one ((Real.log 2 / p) / ((M * v ^ expC2 : ℕ) : ℝ))
      change (Real.log 2 / p) / ((M * v ^ expC2 : ℕ) : ℝ) < (R : ℝ) + 1 at hlt
      rw [h0] at hlt
      simp only [Nat.cast_zero, zero_add] at hlt
      linarith only [hge1, hlt]
  have hR_le : R ≤ v ^ expC3 := by
    have hR_real : (R : ℝ) ≤ ((v ^ expC3 : ℕ) : ℝ) := by
      have hfl : (R : ℝ) ≤ (Real.log 2 / p) / ((M * v ^ expC2 : ℕ) : ℝ) :=
        Nat.floor_le (div_nonneg (div_nonneg hln2_pos.le hp_pos.le) hMc2_pos.le)
      refine hfl.trans ?_
      rw [div_le_iff₀ hMc2_pos, div_le_iff₀ hp_pos]
      have hMc2_ge : (v : ℝ) ^ (expC2 + 1) ≤ ((M * v ^ expC2 : ℕ) : ℝ) := by
        have hnat : v ^ (expC2 + 1) ≤ M * v ^ expC2 := by
          rw [pow_succ']; exact Nat.mul_le_mul_right _ hM_ge_v
        exact_mod_cast hnat
      have hv_ge2 : (2 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv_prime.two_le
      have hexp_sum : expC3 + (expC2 + 1) = expConstA + 2 := by
        unfold expConstA; rw [expC3_eq_add_three]; omega
      have hprod :
          (v : ℝ) ^ expC3 * (v : ℝ) ^ (expC2 + 1) = (v : ℝ) ^ expConstA * (v : ℝ) ^ 2 := by
        rw [← pow_add, hexp_sum, pow_add]
      calc Real.log 2 ≤ 1 := hln2_lt.le
        _ ≤ (1 / 2 : ℝ) * (v : ℝ) ^ 2 := by nlinarith only [hv_ge2]
        _ = ((v : ℝ) ^ expConstA * (v : ℝ) ^ 2) * ((1 / 2 : ℝ) * ((v : ℝ) ^ expConstA)⁻¹) := by
            have hne : (v : ℝ) ^ expConstA ≠ 0 := pow_ne_zero _ (by positivity)
            generalize (v : ℝ) ^ expConstA = S at hne ⊢
            field_simp [hne]
        _ = ((v : ℝ) ^ expC3 * (v : ℝ) ^ (expC2 + 1)) *
              ((1 / 2 : ℝ) * ((v : ℝ) ^ expConstA)⁻¹) := by
            rw [hprod]
        _ ≤ (((v ^ expC3 : ℕ) : ℝ) * ((M * v ^ expC2 : ℕ) : ℝ)) * p := by
            rw [Nat.cast_pow]
            exact mul_le_mul (mul_le_mul_of_nonneg_left hMc2_ge (by positivity)) hp_lb
              (by positivity) (by positivity)
        _ = ((v ^ expC3 : ℕ) : ℝ) * ((M * v ^ expC2 : ℕ) : ℝ) * p := by ring
    exact_mod_cast hR_real
  -- Invoke `lem_explicit_sampler_design`
  obtain ⟨hM_out, hu_le_vD, hG_samp, hG_des⟩ :=
    lem_explicit_sampler_design hσ0 hσ1 hσw_le_v hw_lt_v hR1 hR_le hw_big
  have hu_le_vD' : explicitSeedSize v (w - w₂) r R ≤ v ^ expConstD := hu_le_vD
  have hu_eq : (explicitSeedSize v (w - w₂) r R : ℝ) =
      (R : ℝ) * ((M * v ^ expC2 : ℕ) : ℝ) := by
    rw [explicitSeedSize_eq_mul]; push_cast; ring
  have hup_le : (explicitSeedSize v (w - w₂) r R : ℝ) * p ≤ Real.log 2 := by
    rw [hu_eq, mul_assoc]
    have hfl : (R : ℝ) ≤ (Real.log 2 / p) / ((M * v ^ expC2 : ℕ) : ℝ) :=
      Nat.floor_le (div_nonneg (div_nonneg hln2_pos.le hp_pos.le) hMc2_pos.le)
    have h1 := (le_div_iff₀ hMc2_pos).mp hfl
    have h2 := (le_div_iff₀ hp_pos).mp h1
    linarith only [h2]
  have hup_ge : Real.log 2 - ((M * v ^ expC2 : ℕ) : ℝ) * p ≤
      (explicitSeedSize v (w - w₂) r R : ℝ) * p := by
    have hfl := Nat.lt_floor_add_one ((Real.log 2 / p) / ((M * v ^ expC2 : ℕ) : ℝ))
    change (Real.log 2 / p) / ((M * v ^ expC2 : ℕ) : ℝ) < (R : ℝ) + 1 at hfl
    have h1 := (div_lt_iff₀ hMc2_pos).mp hfl
    have h2 := (div_lt_iff₀ hp_pos).mp h1
    rw [hu_eq]
    linarith only [h2]
  refine ⟨hR_le, hM_out, isMonotoneUnbounded_alCircuit _, depth_alCircuit_le _, ?_, ?_, ?_⟩
  · -- Size `≤ n ^ (expConstD + 2)`
    rw [size_alCircuit]
    have hv_le_n : v ≤ n := Nat.le_mul_of_pos_right v (by omega)
    have hv2 : 2 ≤ v := hv_prime.two_le
    have h1 : 1 ≤ v ^ expConstD := Nat.one_le_pow _ v hv_pos
    have h2 : v + 2 ≤ v ^ 2 := by nlinarith only [hv2]
    calc explicitSeedSize v (w - w₂) r R * (v + 1) + 1
        ≤ v ^ expConstD * (v + 1) + 1 :=
          Nat.add_le_add_right (Nat.mul_le_mul_right (v + 1) hu_le_vD') 1
      _ ≤ v ^ expConstD * (v + 1) + v ^ expConstD := Nat.add_le_add_left h1 _
      _ = v ^ expConstD * (v + 2) := by ring
      _ ≤ v ^ expConstD * v ^ 2 := Nat.mul_le_mul_left _ h2
      _ = v ^ (expConstD + 2) := (pow_add v expConstD 2).symm
      _ ≤ n ^ (expConstD + 2) := Nat.pow_le_pow_left hv_le_n _
  · exact thm_resilient_explicit_resilience hσ0 hσ1 hw_ge10 hσw_le_v hσw_eq
      hR1 hR_le hM_out hM_ge_v hup_le hG_samp
  · exact thm_resilient_explicit_bias hσ0 hσ1 hw_ge10 hw_lt_v ht10 h64A2 ht_ge2
      hlogv_le_10t hlogv_ge86 hv_σw hσw_eq hw_le_2logv hinv_le_t hσw_half
      hp_pos hp_ub hR1 hR_le hM_out hM_ge_v hu_le_vD' hup_le hup_ge hG_samp hG_des

/-- **Theorem 4 (`thm:resilient_explicit`, `AL_june26.tex:194-200`)**, `σ⁻² / n^(1 - o(1))` form:
for every `ε > 0`, there exists `N₀` such that for every prime `v ≥ max expMinPrime N₀`,
`σ ∈ (0, 1/2]`, and `w` satisfying `σ^(-w) = expConstC · v / ln v` and `expDesignCutoff v σ < w`,
the explicit monotone depth-`3` polynomial-size circuit `C` on `n = v · w` bits is
`((expResConst · σ⁻² / ln(σ⁻¹)) · (ln n)^2 / n)`-tradeoff resilient under `B_σ` with bias
`|𝔼[C(B_σ)] - 1 / 2| ≤ σ⁻² / n ^ (1 - ε)`. -/
theorem thm_resilient_explicit_rpow {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ (v w : ℕ) [Fact (Nat.Prime v)] {σ : ℝ}
      (hσ0 : 0 < σ) (hσ1 : σ ≤ 1 / 2),
      (σ⁻¹) ^ w = expConstC * (v : ℝ) / Real.log (v : ℝ) →
      max expMinPrime N₀ ≤ v →
      expDesignCutoff v σ < w →
      let n := v * w
      let r := Nat.ceil (Real.log (2 * σ⁻¹) / expBaseGap)
      let w₂ := expDesignCutoff v σ
      let R := explicitAlignR v w σ
      ∃ (hR : R ≤ v ^ expC3) (hM : explicitWalkSpace v (w - w₂) r ≤ v ^ expC0),
        let C := alCircuit (explicitGen v w w₂ r R hR hM)
        IsMonotoneUnbounded C ∧
        C.depth ≤ 3 ∧
        C.size ≤ n ^ (expConstD + 2) ∧
        IsTradeoffResilient (bernoulliDist n σ hσ0.le (by linarith))
          (expResConst * σ⁻¹ ^ 2 / Real.log (σ⁻¹) * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ)))
          (fun x => C.eval Unbounded.interpretation x 0) ∧
        |bernoulliAverage σ
            (fun x => if C.eval Unbounded.interpretation x 0 = true then (1 : ℝ) else 0)
            - 1 / 2| ≤
          σ⁻¹ ^ 2 / (n : ℝ) ^ (1 - ε) := by
  have hbias_nn : 0 ≤ expBiasConst := by unfold expBiasConst; positivity
  obtain ⟨N₀, hN₀⟩ := exists_log_pow_six_le_rpow expBiasConst hbias_nn hε
  refine ⟨N₀, fun v w _ σ hσ0 hσ1 hparam hv_big hw_big => ?_⟩
  obtain ⟨hR, hM, hmono, hdepth, hsize, hres, hbias⟩ :=
    thm_resilient_explicit hσ0 hσ1 hparam ((le_max_left _ _).trans hv_big) hw_big
  refine ⟨hR, hM, hmono, hdepth, hsize, hres, hbias.trans ?_⟩
  have hw_pos : 1 ≤ w := by
    have : 1 ≤ expDesignCutoff v σ := by
      unfold expDesignCutoff expConstD; have := expC2_ge_ten; omega
    omega
  have hN0_le_n : N₀ ≤ v * w :=
    ((le_max_right expMinPrime N₀).trans hv_big).trans (Nat.le_mul_of_pos_right v hw_pos)
  have hstep := hN₀ (v * w) hN0_le_n
  have hn_pos : (0 : ℝ) < ((v * w : ℕ) : ℝ) := by
    have : 0 < v := (Fact.out : Nat.Prime v).pos
    positivity
  calc expBiasConst * σ⁻¹ ^ 2 * (Real.log ((v * w : ℕ) : ℝ)) ^ 6 / ((v * w : ℕ) : ℝ)
      = σ⁻¹ ^ 2 *
          (expBiasConst * (Real.log ((v * w : ℕ) : ℝ)) ^ 6 / ((v * w : ℕ) : ℝ)) := by ring
    _ ≤ σ⁻¹ ^ 2 * ((v * w : ℕ) : ℝ) ^ (-(1 - ε)) :=
        mul_le_mul_of_nonneg_left hstep (by positivity)
    _ = σ⁻¹ ^ 2 / ((v * w : ℕ) : ℝ) ^ (1 - ε) := by
        rw [Real.rpow_neg hn_pos.le, div_eq_mul_inv]

/-! ### Joint Non-Vacuity Witness for Theorem 4 -/

/-- Joint non-vacuity of Theorem 4 (`thm_resilient_explicit`): for every `M : ℕ`, there exist a
prime `v ≥ max expMinPrime M`, an integer `w`, and a parameter `σ ∈ (0, 1 / 2]` satisfying all
hypotheses of `thm_resilient_explicit` simultaneously. -/
theorem thm_resilient_explicit_nonvacuity (M : ℕ) :
    ∃ (v w : ℕ) (_ : Fact (Nat.Prime v)) (σ : ℝ),
      M ≤ v ∧
      0 < σ ∧ σ ≤ 1 / 2 ∧
      (σ⁻¹) ^ w = expConstC * (v : ℝ) / Real.log (v : ℝ) ∧
      expMinPrime ≤ v ∧
      expDesignCutoff v σ < w := by
  set L : ℝ := 4 * (expConstD : ℝ) + 2000
  have hL_pos : 0 < L := by positivity
  obtain ⟨v, hv_ge, hv_prime⟩ :=
    Nat.exists_infinite_primes (max (max expMinPrime M) (Nat.ceil (Real.exp L)))
  have : Fact (Nat.Prime v) := ⟨hv_prime⟩
  have hv_min : expMinPrime ≤ v := ((le_max_left _ _).trans (le_max_left _ _)).trans hv_ge
  have hv_M : M ≤ v := ((le_max_right _ _).trans (le_max_left _ _)).trans hv_ge
  have hv_pos_r : (0 : ℝ) < (v : ℝ) := by exact_mod_cast hv_prime.pos
  have hv_expL : Real.exp L ≤ (v : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hv_ge)
  have hlogv_geL : L ≤ Real.log (v : ℝ) := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos L) hv_expL
  have hlogv_pos : 0 < Real.log (v : ℝ) := by linarith only [hL_pos, hlogv_geL]
  have hA_pos : (0 : ℝ) < (expConstA : ℝ) := by
    have : 0 < expConstA := by unfold expConstA; omega
    exact_mod_cast this
  have hC_pos : 0 < expConstC := by unfold expConstC; exact one_div_pos.mpr hA_pos
  have hA_le_D : (expConstA : ℝ) ≤ (expConstD : ℝ) := by
    have : expConstA ≤ expConstD := by
      unfold expConstA expConstD; have := expC3_ge_ten; omega
    exact_mod_cast this
  -- Bound `Q := expConstC * v / ln v` from below: `ln Q ≥ ln v - ln A - ln ln v ≥ (1/2) * ln v`
  set Q : ℝ := expConstC * (v : ℝ) / Real.log (v : ℝ)
  have hQ_pos : 0 < Q := div_pos (mul_pos hC_pos hv_pos_r) hlogv_pos
  have hlogQ_ge : (1 / 2 : ℝ) * Real.log (v : ℝ) ≤ Real.log Q := by
    have hlogA : Real.log (expConstA : ℝ) ≤ (1 / 4 : ℝ) * Real.log (v : ℝ) := by
      have h1 : Real.log (expConstA : ℝ) ≤ (expConstA : ℝ) := by
        linarith [Real.log_le_sub_one_of_pos hA_pos]
      have hD_le : (expConstD : ℝ) ≤ (1 / 4 : ℝ) * L := by dsimp only [L]; linarith
      linarith only [h1, hA_le_D, hD_le, hlogv_geL]
    have hloglogv : Real.log (Real.log (v : ℝ)) ≤ (1 / 4 : ℝ) * Real.log (v : ℝ) := by
      have h8 : Real.log ((1 / 8 : ℝ) * Real.log (v : ℝ)) ≤ (1 / 8 : ℝ) * Real.log (v : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      rw [Real.log_mul (by norm_num) hlogv_pos.ne', Real.log_div (by norm_num) (by norm_num),
        Real.log_one, zero_sub] at h8
      have hln8 : Real.log 8 ≤ 3 := by
        have : (8 : ℝ) ≤ Real.exp 3 := by
          have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
          calc (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
            _ ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) h1 3
            _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
        simpa [Real.log_exp] using Real.log_le_log (by norm_num) this
      have hL_ge : (2000 : ℝ) ≤ Real.log (v : ℝ) := by
        have hD0 : (0 : ℝ) ≤ (expConstD : ℝ) := by positivity
        dsimp only [L] at hlogv_geL; linarith only [hD0, hlogv_geL]
      linarith only [h8, hln8, hL_ge]
    have hlogQ_eq : Real.log Q = Real.log (v : ℝ) - Real.log (expConstA : ℝ) -
        Real.log (Real.log (v : ℝ)) := by
      dsimp only [Q, expConstC]
      rw [one_div, inv_mul_eq_div, div_div,
        Real.log_div hv_pos_r.ne' (mul_pos hA_pos hlogv_pos).ne',
        Real.log_mul hA_pos.ne' hlogv_pos.ne']
      ring
    linarith only [hlogQ_eq, hlogA, hloglogv]
  -- Choose `w := Nat.floor (Real.log Q / Real.log 2)` and `σ := Q ^ (-(1 / (w : ℝ)))`
  have hln2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hln2_lt1 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  set w : ℕ := Nat.floor (Real.log Q / Real.log 2)
  have hw_ge_half : (1 / 2 : ℝ) * Real.log (v : ℝ) - 1 ≤ (w : ℝ) := by
    have hfl := Nat.lt_floor_add_one (Real.log Q / Real.log 2)
    have hge : Real.log Q ≤ Real.log Q / Real.log 2 := by
      rw [le_div_iff₀ hln2_pos]
      have hlogQ_nn : 0 ≤ Real.log Q := by linarith only [hlogQ_ge, hlogv_pos]
      nlinarith only [hlogQ_nn, hln2_lt1]
    linarith only [hfl, hge, hlogQ_ge]
  have hw_pos : 0 < w := by
    have hL_ge : (2000 : ℝ) ≤ Real.log (v : ℝ) := by
      have hD0 : (0 : ℝ) ≤ (expConstD : ℝ) := by positivity
      dsimp only [L] at hlogv_geL; linarith only [hD0, hlogv_geL]
    have hw_gt0 : (0 : ℝ) < (w : ℝ) := by linarith only [hw_ge_half, hL_ge]
    exact_mod_cast hw_gt0
  set σ : ℝ := Q ^ (-(1 / (w : ℝ)))
  have hσ0 : 0 < σ := Real.rpow_pos_of_pos hQ_pos _
  have hinv_eq : σ⁻¹ = Q ^ (1 / (w : ℝ)) := by
    dsimp only [σ]; rw [← Real.rpow_neg hQ_pos.le, neg_neg]
  have hparam : (σ⁻¹) ^ w = Q := by
    rw [hinv_eq, ← Real.rpow_natCast, ← Real.rpow_mul hQ_pos.le,
      one_div_mul_cancel (by positivity : (w : ℝ) ≠ 0), Real.rpow_one]
  have hσ1 : σ ≤ 1 / 2 := by
    have hinv_ge2 : 2 ≤ σ⁻¹ := by
      have hlog_inv : Real.log 2 ≤ Real.log (σ⁻¹) := by
        rw [hinv_eq, Real.log_rpow hQ_pos, one_div_mul_eq_div, le_div_iff₀ (by positivity)]
        have hfl : (w : ℝ) ≤ Real.log Q / Real.log 2 :=
          Nat.floor_le (div_nonneg (by linarith only [hlogQ_ge, hlogv_pos]) hln2_pos.le)
        rw [mul_comm]
        exact (le_div_iff₀ hln2_pos).mp hfl
      exact (Real.log_le_log_iff (by norm_num) (by positivity)).mp hlog_inv
    rw [le_div_iff₀ (by norm_num)]
    have hmul := mul_le_mul_of_nonneg_left hinv_ge2 hσ0.le
    rw [mul_inv_cancel₀ hσ0.ne'] at hmul
    linarith only [hmul]
  have hw_big : expDesignCutoff v σ < w := by
    have hinv_ge2 : 2 ≤ σ⁻¹ := by rw [le_inv_comm₀ (by norm_num) hσ0]; simpa using hσ1
    have hlog_inv_ge : (1 / 2 : ℝ) < Real.log (σ⁻¹) :=
      (by linarith [Real.log_two_gt_d9] : (1 / 2 : ℝ) < Real.log 2).trans_le
        (Real.log_le_log (by norm_num) hinv_ge2)
    have hD_pos : (0 : ℝ) < (expConstD : ℝ) := by
      have : 0 < expConstD := by unfold expConstD; have := expC2_ge_ten; omega
      exact_mod_cast this
    have hL_ge : (2000 : ℝ) ≤ Real.log (v : ℝ) := by
      have hD0 : (0 : ℝ) ≤ (expConstD : ℝ) := by positivity
      dsimp only [L] at hlogv_geL; linarith only [hD0, hlogv_geL]
    have hD_le_log : (expConstD : ℝ) ≤ (1 / 4 : ℝ) * Real.log (v : ℝ) - 500 := by
      dsimp only [L] at hlogv_geL; linarith only [hlogv_geL]
    have hloglogD :
        Real.log (Real.log ((v ^ expConstD : ℕ) : ℝ)) ≤ (1 / 64 : ℝ) * Real.log (v : ℝ) := by
      rw [Nat.cast_pow, Real.log_pow, Real.log_mul hD_pos.ne' hlogv_pos.ne']
      have hln256 : Real.log 256 ≤ 8 := by
        have : (256 : ℝ) ≤ Real.exp 8 := by
          have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
          calc (256 : ℝ) = (2 : ℝ) ^ 8 := by norm_num
            _ ≤ (Real.exp 1) ^ 8 := pow_le_pow_left₀ (by norm_num) h1 8
            _ = Real.exp 8 := by rw [← Real.exp_nat_mul]; norm_num
        simpa [Real.log_exp] using Real.log_le_log (by norm_num) this
      have hlogD : Real.log (expConstD : ℝ) ≤ (1 / 128 : ℝ) * Real.log (v : ℝ) := by
        have h1 :
            Real.log ((1 / 256 : ℝ) * (expConstD : ℝ)) ≤ (1 / 256 : ℝ) * (expConstD : ℝ) - 1 :=
          Real.log_le_sub_one_of_pos (by positivity)
        rw [Real.log_mul (by norm_num) hD_pos.ne', Real.log_div (by norm_num) (by norm_num),
          Real.log_one, zero_sub] at h1
        linarith only [h1, hln256, hD_le_log, hL_ge]
      have hloglogv : Real.log (Real.log (v : ℝ)) ≤ (1 / 128 : ℝ) * Real.log (v : ℝ) := by
        have h1 :
            Real.log ((1 / 256 : ℝ) * Real.log (v : ℝ)) ≤ (1 / 256 : ℝ) * Real.log (v : ℝ) - 1 :=
          Real.log_le_sub_one_of_pos (by positivity)
        rw [Real.log_mul (by norm_num) hlogv_pos.ne', Real.log_div (by norm_num) (by norm_num),
          Real.log_one, zero_sub] at h1
        linarith only [h1, hln256, hL_ge]
      linarith only [hlogD, hloglogv]
    have hceil_le :
        ((max 1 (Nat.ceil
            (4 * Real.log (Real.log ((v ^ expConstD : ℕ) : ℝ)) / Real.log (σ⁻¹))) : ℕ) : ℝ) ≤
          (1 / 8 : ℝ) * Real.log (v : ℝ) + 2 := by
      rw [Nat.cast_max, Nat.cast_one, max_le_iff]
      refine ⟨by linarith only [hL_ge], ?_⟩
      set q : ℝ := 4 * Real.log (Real.log ((v ^ expConstD : ℕ) : ℝ)) / Real.log (σ⁻¹)
      have hq : q ≤ (1 / 8 : ℝ) * Real.log (v : ℝ) := by
        dsimp only [q]
        rw [div_le_iff₀ (by linarith only [hlog_inv_ge])]
        nlinarith only [hloglogD, hlog_inv_ge, hlogv_pos]
      by_cases hnn : 0 ≤ q
      · linarith only [Nat.ceil_lt_add_one hnn, hq]
      · have h0 : Nat.ceil q = 0 := Nat.ceil_eq_zero.mpr (le_of_not_ge hnn)
        rw [h0, Nat.cast_zero]
        linarith only [hlogv_pos]
    have hcut_lt : (expDesignCutoff v σ : ℝ) < (w : ℝ) := by
      unfold expDesignCutoff
      rw [Nat.cast_add]
      linarith only [hD_le_log, hceil_le, hw_ge_half, hL_ge]
    exact_mod_cast hcut_lt
  exact ⟨v, w, inferInstance, σ, hv_M, hσ0, hσ1, hparam, hv_min, hw_big⟩

end Papers.arxiv_2406_19467
