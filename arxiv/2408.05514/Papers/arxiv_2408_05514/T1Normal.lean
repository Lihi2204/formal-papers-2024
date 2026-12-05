module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siyao Wang and Miles E. Lopes, "Testing
   Elliptical Models in High Dimensions", arXiv:2408.05514, https://arxiv.org/abs/2408.05514.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2408_05514.T1MainTerm

import PaperLib.Probability.CentralLimitTheorem.LindebergFeller
import Mathlib.Probability.Independence.Integration

/-!
# Asymptotic Normality of `T_{n,1}` (`lem:NullII_n`, `lem:NullI_n`, `prop:T1`)

Formalizes Lemma B.5 (`lem:NullII_n`), Lemma B.4 (`lem:NullI_n`), and Proposition B.2 (`prop:T1`)
establishing `T_{n,1} / σ_{n,1} ⇒ N(0, 1)` under `IsEllipticalNullArray` and standard Lean axioms.

## Main declarations

* `popKurtosis_obsVec_eq`: population kurtosis `κ = 3 r₂` for an elliptical null array.
* `tendstoInProbZero_sum_deltaCoord_sub_shift`: Lemma B.5 (`lem:NullII_n`).
* `tendstoInDistribution_sum_ellCoord`: Lemma B.4 (`lem:NullI_n`).
* `tendstoInDistribution_testStatT1`: Proposition B.2 (`prop:T1`).

## Source correspondence

Formalizes Lemma B.5 (`lem:NullII_n`), Lemma B.4 (`lem:NullI_n`), and Proposition B.2 (`prop:T1`)
in `JASA_resubmit.tex` (`arXiv:2408.05514`).

## Formalization Notes

None in this module.
-/

public section
noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal InnerProductSpace MatrixOrder NNReal Topology

namespace Papers.arxiv_2408_05514

section T1AsymptoticNormality

variable {n p : ℕ → ℕ} {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
  {P : ∀ k, Measure (Ω k)} {S : ∀ k, Matrix (Fin (p k)) (Fin (p k)) ℝ}
  {u : ∀ k, Fin (n k) → Ω k → Metric.sphere (0 : EuclideanSpace ℝ (Fin (p k))) 1}
  {ξ : ∀ k, Fin (n k) → Ω k → ℝ} {τ : ℝ}

/-- Under `IsEllipticalNullArray`, the population kurtosis equals `3 * r₂`. -/
theorem popKurtosis_obsVec_eq (h : IsEllipticalNullArray n p P S u ξ τ) (k : ℕ) :
    popKurtosis (P k) (S k) (obsVec S u ξ k ⟨0, h.n_pos k⟩) =
      3 * ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2 := by
  have : IsProbabilityMeasure (P k) := h.isProbabilityMeasure k
  have hnu := nu_pos_of_diag_pos (h.p_pos k) (h.sigma_posSemidef k) (h.sigma_diag_pos k)
  have hnu1 := hnu.1
  have hnu2 := hnu.2.1
  have hden : nu (S k) 1 ^ 2 + 2 * nu (S k) 2 ≠ 0 := by positivity
  have hobs : obsVec S u ξ k ⟨0, h.n_pos k⟩ =
      fun ω ↦ ellipticalObs (S k) (ξ k ⟨0, h.n_pos k⟩ ω) (u k ⟨0, h.n_pos k⟩ ω) :=
    funext fun ω ↦ obsVec_apply S u ξ k ⟨0, h.n_pos k⟩ ω
  rw [hobs]
  exact popKurtosis_ellipticalObs_eq_three_mul_ellipticalRatio (h.p_pos k) (h.sigma_posSemidef k)
    hden (h.u_hasLaw k) (h.xi_memLp k).aestronglyMeasurable.aemeasurable
    (h.xi_nonneg k ⟨0, h.n_pos k⟩) (h.u_indep_xi k)
    ((h.xi_memLp k).mono_exponent (by norm_num)) (h.xi_sq_integral k)

/-! ### 1. Lemma B.5 (`lem:NullII_n`): Quadratic Bias Concentration -/

/-- **Lemma B.5 (`lem:NullII_n`)**: under `IsEllipticalNullArray` with unit-diagonal scatter,
`(1 / σ_{n,1}) ∑_{j=1}^p (Δ_j - (κ / 3 - 1 - 4 / n)) →_P 0`. -/
theorem tendstoInProbZero_sum_deltaCoord_sub_shift (h : IsEllipticalNullArray n p P S u ξ τ)
    (hdiag : ∀ k j, S k j j = 1) :
    TendstoInProbZero P (fun k ω ↦ (∑ j : Fin (p k),
      (deltaCoord (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩) (sampleArr S u ξ k ω) j -
        (popKurtosis (P k) (S k) (obsVec S u ξ k ⟨0, h.n_pos k⟩) / 3 - 1 -
          4 / (n k : ℝ)))) / √(sigmaSq1 (S k))) := by
  have : ∀ k, IsProbabilityMeasure (P k) := h.isProbabilityMeasure
  let M (k : ℕ) (ω : Ω k) : ℝ := ∑ j : Fin (p k),
    (sampleCovFirst (sampleArr S u ξ k ω) j j - 1) ^ 2
  let Z (k : ℕ) (ω : Ω k) : ℝ := 4 * (p k : ℝ) / (n k : ℝ) - M k ω
  have hpt_Z (k : ℕ) (ω : Ω k) :
      ∑ j : Fin (p k), (deltaCoord (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩) (sampleArr S u ξ k ω) j -
        (popKurtosis (P k) (S k) (obsVec S u ξ k ⟨0, h.n_pos k⟩) / 3 - 1 - 4 / (n k : ℝ))) =
      Z k ω := by
    dsimp only [Z, M]
    rw [popKurtosis_obsVec_eq h k]
    have hterm (j : Fin (p k)) :
        deltaCoord (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩) (sampleArr S u ξ k ω) j -
          (3 * ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2 / 3 - 1 - 4 / (n k : ℝ)) =
        4 / (n k : ℝ) - (sampleCovFirst (sampleArr S u ξ k ω) j j - 1) ^ 2 := by
      rw [deltaCoord_def, integral_obsVec_coord_pow_four h k ⟨0, h.n_pos k⟩ j, hdiag k j,
        one_pow, mul_one]; ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    ring
  have hM_mem2 (k : ℕ) : MemLp (M k) 2 (P k) :=
    MeasureTheory.memLp_finsetSum Finset.univ fun j _ ↦
      (memLp_two_mul_of_memLp_four
        ((memLp_sampleCovFirst_diag_sub_one h k j).mono_exponent (by norm_num))
        ((memLp_sampleCovFirst_diag_sub_one h k j).mono_exponent (by norm_num))).ae_eq
        (Eventually.of_forall fun _ ↦ by ring)
  have hZ_mem2 (k : ℕ) : MemLp (Z k) 2 (P k) := (memLp_const _).sub (hM_mem2 k)
  have hZ_div (k : ℕ) : MemLp (fun ω ↦ Z k ω / √(sigmaSq1 (S k))) 2 (P k) :=
    ((hZ_mem2 k).const_mul (√(sigmaSq1 (S k)))⁻¹).ae_eq
      (Eventually.of_forall fun _ ↦ by rw [inv_mul_eq_div])
  have hM_mean (k : ℕ) : ∫ ω, M k ω ∂P k =
      (2 * (p k : ℝ) / (n k : ℝ)) *
        (3 * ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2 - 1) := by
    let i₀ : Fin (n k) := ⟨0, h.n_pos k⟩
    have hm_pos : 0 < n k / 2 := by obtain ⟨a, ha⟩ := h.n_even k; have := h.n_pos k; omega
    have hm_ne : ((n k / 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
    have hm_eq : ((n k / 2 : ℕ) : ℝ) = (n k : ℝ) / 2 := by
      obtain ⟨a, ha⟩ := h.n_even k; simp [ha, ← two_mul]
    have hterm_int (j : Fin (p k)) : Integrable (fun ω ↦
        (sampleCovFirst (sampleArr S u ξ k ω) j j - 1) ^ 2) (P k) :=
      ((memLp_sampleCovFirst_diag_sub_one h k j).mono_exponent (by norm_num)).integrable_sq
    dsimp only [M]
    rw [MeasureTheory.integral_finsetSum Finset.univ fun j _ ↦ hterm_int j]
    have hj_eq (j : Fin (p k)) : ∫ ω, (sampleCovFirst (sampleArr S u ξ k ω) j j - 1) ^ 2 ∂P k =
        (2 / (n k : ℝ)) * (3 * ellipticalRatio (P k) (p k) (ξ k i₀) 2 - 1) := by
      let f : EuclideanSpace ℝ (Fin (p k)) → ℝ := fun x ↦ x j ^ 2 - 1
      have hf_meas : Measurable f :=
        ((EuclideanSpace.proj j).continuous.pow 2).measurable.sub measurable_const
      have hf2 : MemLp (fun ω ↦ f (obsVec S u ξ k i₀ ω)) 2 (P k) :=
        (memLp_obsVec_coord_pow_t1 h k i₀ j (d := 2) (m := 2) (by decide) (by decide)).sub
          (memLp_const 1)
      have hf0 : ∫ ω, f (obsVec S u ξ k i₀ ω) ∂P k = 0 := by
        dsimp only [f]
        have h2i : Integrable (fun ω ↦ obsVec S u ξ k i₀ ω j ^ 2) (P k) :=
          integrable_obsVec_coord_even_pow h k i₀ j (m := 1) le_rfl (by decide)
        rw [integral_sub h2i (integrable_const _), integral_obsVec_coord_sq h k i₀ j, hdiag k j,
          integral_const, probReal_univ, one_smul, sub_self]
      have hdev (ω : Ω k) : sampleCovFirst (sampleArr S u ξ k ω) j j - 1 =
          ((firstHalf (n k)).card : ℝ)⁻¹ * ∑ i ∈ firstHalf (n k), f (obsVec S u ξ k i ω) := by
        simp only [sampleCovFirst_apply, sampleArr_apply, f, ← sq, Finset.sum_sub_distrib,
          Finset.sum_const, firstHalf_card, nsmul_eq_mul]; field_simp [hm_ne]
      simp_rw [hdev]
      rw [integral_inv_card_sum_sq_eq (h.iIndepFun_obsVec k) (h.identDistrib_obsVec k)
        (by rw [← Finset.card_pos, firstHalf_card]; exact hm_pos) hf_meas hf2 hf0,
        firstHalf_card, hm_eq]
      have h4i : Integrable (fun ω ↦ obsVec S u ξ k i₀ ω j ^ 4) (P k) :=
        integrable_obsVec_coord_even_pow h k i₀ j (m := 2) (by decide) (by decide)
      have h2i : Integrable (fun ω ↦ obsVec S u ξ k i₀ ω j ^ 2) (P k) :=
        integrable_obsVec_coord_even_pow h k i₀ j (m := 1) le_rfl (by decide)
      have hfsq : ∫ ω, f (obsVec S u ξ k i₀ ω) ^ 2 ∂P k =
          3 * ellipticalRatio (P k) (p k) (ξ k i₀) 2 - 1 := by
        have heq : (fun ω ↦ f (obsVec S u ξ k i₀ ω) ^ 2) =
            fun ω ↦ obsVec S u ξ k i₀ ω j ^ 4 - 2 * obsVec S u ξ k i₀ ω j ^ 2 + 1 :=
          funext fun _ ↦ by dsimp only [f]; ring
        have h42 : Integrable (fun ω ↦ obsVec S u ξ k i₀ ω j ^ 4 -
            2 * obsVec S u ξ k i₀ ω j ^ 2) (P k) := h4i.sub (h2i.const_mul 2)
        rw [heq, integral_add h42 (integrable_const 1),
          integral_sub h4i (h2i.const_mul 2), integral_const_mul,
          integral_obsVec_coord_pow_four h k i₀ j, integral_obsVec_coord_sq h k i₀ j, hdiag k j,
          one_pow, mul_one, integral_const, probReal_univ, one_smul]; ring
      rw [hfsq, inv_div]
    simp_rw [hj_eq]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hmean_lim : Tendsto (fun k ↦ (∫ ω, Z k ω ∂P k) / √(sigmaSq1 (S k))) atTop (𝓝 0) := by
    obtain ⟨_, _, c₂, hc₂, hp_ev⟩ := h.p_asymp_n
    have hr2 := tendsto_ellipticalRatio_one h 2 (by decide)
    have hbound : Tendsto (fun k ↦
        6 * c₂ * |ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2 - 1| / √(8 / 3 : ℝ))
        atTop (𝓝 0) := by
      have h0 := (((hr2.sub (tendsto_const_nhds (x := (1 : ℝ)))).abs).const_mul
        (6 * c₂)).div_const √(8 / 3 : ℝ)
      rwa [sub_self, abs_zero, mul_zero, zero_div] at h0
    refine squeeze_zero_norm' ?_ hbound
    filter_upwards [hp_ev] with k hk_p
    have hn_pos : (0 : ℝ) < n k := Nat.cast_pos.mpr (h.n_pos k)
    have hsig_lb : √(8 / 3 : ℝ) ≤ √(sigmaSq1 (S k)) :=
      Real.sqrt_le_sqrt (eight_div_three_le_sigmaSq1 (h.p_pos k) (S k))
    have hsig_pos : 0 < √(sigmaSq1 (S k)) := lt_of_lt_of_le (by positivity) hsig_lb
    have hZ_int : ∫ ω, Z k ω ∂P k =
        -6 * ((p k : ℝ) / (n k : ℝ)) *
          (ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2 - 1) := by
      dsimp only [Z]
      rw [integral_sub (integrable_const _) ((hM_mem2 k).integrable one_le_two),
        integral_const, probReal_univ, one_smul, hM_mean k]; ring
    rw [hZ_int, Real.norm_eq_abs, abs_div, abs_of_pos hsig_pos]
    refine div_le_div₀ (by positivity) ?_ (by positivity) hsig_lb
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 6),
      abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hn_pos.le)]
    have hratio : (p k : ℝ) / (n k : ℝ) ≤ c₂ := (div_le_iff₀ hn_pos).mpr hk_p.2
    gcongr
  have hvar_lim : Tendsto (fun k ↦ Var[Z k; P k] / sigmaSq1 (S k)) atTop (𝓝 0) := by
    refine (tendsto_var_sum_diag_dev_sq h hdiag).congr' (Eventually.of_forall fun k ↦ ?_)
    dsimp only
    have hrew : Z k = fun ω ↦ -(M k ω) + 4 * (p k : ℝ) / (n k : ℝ) := by
      ext ω; dsimp only [Z]; ring
    have hneg : AEStronglyMeasurable (fun ω ↦ -(M k ω)) (P k) :=
      (hM_mem2 k).aestronglyMeasurable.neg
    have hvn : Var[fun ω ↦ -(M k ω); P k] = Var[M k; P k] := variance_neg
    rw [hrew, variance_add_const hneg, hvn]
  have hL2 : Tendsto (fun k ↦ ∫ ω, (Z k ω / √(sigmaSq1 (S k))) ^ 2 ∂P k) atTop (𝓝 0) := by
    have hmean_sq := hmean_lim.pow 2
    rw [zero_pow two_ne_zero] at hmean_sq
    have hsum := hvar_lim.add hmean_sq
    rw [add_zero] at hsum
    refine hsum.congr' (Eventually.of_forall fun k ↦ ?_)
    dsimp only
    have hve := variance_eq_sub (hZ_div k)
    simp only [Pi.pow_apply] at hve
    have hvar_div : Var[fun ω ↦ Z k ω / √(sigmaSq1 (S k)); P k] =
        Var[Z k; P k] / sigmaSq1 (S k) := by
      simp_rw [div_eq_inv_mul]
      rw [variance_const_mul, inv_pow, Real.sq_sqrt (sigmaSq1_nonneg _), inv_mul_eq_div]
    rw [hvar_div, integral_div] at hve
    linarith
  have hZ_prob := TendstoInProbZero.of_integral_sq_tendsto
    (Eventually.of_forall fun k ↦ (hZ_div k).integrable_sq) hL2
  refine hZ_prob.mono_const_mul_le one_pos (Eventually.of_forall fun k ω ↦ ?_)
  rw [one_mul, hpt_Z k ω]

/-! ### 2. Lemma B.4 (`lem:NullI_n`): CLT for the Linearized Main Term -/

/-- **Lemma B.4 (`lem:NullI_n`)**: under `IsEllipticalNullArray` with unit-diagonal scatter,
`√(n / (2 p σ_{n,1}²)) ∑_{j=1}^p ℓ_j ⇒ N(0, 1)`. -/
theorem tendstoInDistribution_sum_ellCoord [∀ k, IsProbabilityMeasure (P k)]
    (h : IsEllipticalNullArray n p P S u ξ τ) (hdiag : ∀ k j, S k j j = 1) :
    TendstoInDistribution (fun k ω ↦
      √((n k : ℝ) / (2 * (p k : ℝ) * sigmaSq1 (S k))) *
        ∑ j : Fin (p k), ellCoord (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩)
          (sampleArr S u ξ k ω) j) atTop id P (gaussianReal 0 1) := by
  have hvar_ratio := tendsto_var_rowW_div_sigmaSq1 h hdiag
  obtain ⟨K, hK⟩ := (eventually_atTop.mp (hvar_ratio.eventually
    (Metric.ball_mem_nhds 1 (by norm_num : (0 : ℝ) < 1 / 2))))
  let m : ℕ → ℕ := fun r ↦ n (r + K) / 2
  have hm_ge1 : ∀ r, 1 ≤ m r := fun r ↦ by
    obtain ⟨a, ha⟩ := h.n_even (r + K); have := h.n_pos (r + K); dsimp only [m]; omega
  let idx (k j : ℕ) : Fin (n k) :=
    if hj : j < n k then ⟨j, hj⟩ else ⟨0, h.n_pos k⟩
  have hidx_lt (k j : ℕ) (hj : j < n k / 2) : idx k j = ⟨j, by omega⟩ := by
    dsimp only [idx]; exact dite_eq_left (by omega)
  let Y : ∀ r, ℕ → Ω (r + K) → ℝ := fun r j ω ↦ rowW P S u ξ (r + K) (idx (r + K) j) ω
  let μ : ℕ → ℝ := fun _ ↦ 0
  let v : ℕ → ℝ := fun r ↦ Var[rowW P S u ξ (r + K) ⟨0, h.n_pos (r + K)⟩; P (r + K)]
  have hv_pos : ∀ r, 0 < v r := fun r ↦ by
    have hball := hK (r + K) (Nat.le_add_left K r)
    rw [Real.dist_eq] at hball
    have hsig_pos : 0 < sigmaSq1 (S (r + K)) :=
      lt_of_lt_of_le (by norm_num) (eight_div_three_le_sigmaSq1 (h.p_pos (r + K)) (S (r + K)))
    have hgt : 1 / 2 < v r / sigmaSq1 (S (r + K)) := by linarith [(abs_lt.mp hball).1]
    have := (lt_div_iff₀ hsig_pos).mp hgt
    linarith
  have hindep : ∀ r, iIndepFun ((Finset.range (m r)).restrict (Y r)) (P (r + K)) := fun r ↦ by
    have hi := iIndepFun_rowW h (r + K)
    let emb : {j // j ∈ Finset.range (m r)} → Fin (n (r + K)) := fun j ↦ idx (r + K) j.1
    have hemb : Function.Injective emb := fun j₁ j₂ hjj ↦ by
      have h1 : j₁.1 < n (r + K) / 2 := Finset.mem_range.mp j₁.2
      have h2 : j₂.1 < n (r + K) / 2 := Finset.mem_range.mp j₂.2
      dsimp only [emb] at hjj
      rw [hidx_lt (r + K) j₁.1 h1, hidx_lt (r + K) j₂.1 h2] at hjj
      exact Subtype.ext (Fin.mk.inj hjj)
    exact hi.precomp (g := emb) hemb
  have hident : ∀ r j, j < m r → IdentDistrib (Y r j) (Y r 0) (P (r + K)) (P (r + K)) := by
    intro r j hj
    have h0 : idx (r + K) 0 = ⟨0, h.n_pos (r + K)⟩ := hidx_lt (r + K) 0 (hm_ge1 r)
    simpa only [Y, h0] using identDistrib_rowW h (r + K) (idx (r + K) j)
  have hμ : ∀ r, ∫ ω, Y r 0 ω ∂P (r + K) = μ r := fun r ↦ by
    have h0 : idx (r + K) 0 = ⟨0, h.n_pos (r + K)⟩ := hidx_lt (r + K) 0 (hm_ge1 r)
    simpa only [Y, μ, h0] using integral_rowW_eq_zero h (r + K) (hdiag (r + K)) ⟨0, h.n_pos (r + K)⟩
  have hv : ∀ r, ∫ ω, (Y r 0 ω - μ r) ^ 2 ∂P (r + K) = v r := fun r ↦ by
    have h0 : idx (r + K) 0 = ⟨0, h.n_pos (r + K)⟩ := hidx_lt (r + K) 0 (hm_ge1 r)
    simp only [Y, μ, h0, sub_zero]
    rw [← variance_of_integral_eq_zero (aemeasurable_rowW h (r + K) ⟨0, h.n_pos (r + K)⟩)
      (integral_rowW_eq_zero h (r + K) (hdiag (r + K)) ⟨0, h.n_pos (r + K)⟩)]
  have hint : ∀ r, Integrable (fun ω ↦ |Y r 0 ω - μ r| ^ (2 + 2 : ℝ)) (P (r + K)) := fun r ↦ by
    have h0 : idx (r + K) 0 = ⟨0, h.n_pos (r + K)⟩ := hidx_lt (r + K) 0 (hm_ge1 r)
    simp only [Y, μ, h0, sub_zero]
    have hm4 := (memLp_rowW_four h (r + K) ⟨0, h.n_pos (r + K)⟩).integrable_norm_pow (by decide)
    refine hm4.congr (Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    rw [Real.norm_eq_abs, show (2 + 2 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hlyap : Tendsto (fun r ↦ (m r : ℝ) ^ (-(2 : ℝ) / 2) * v r ^ (-(2 + 2 : ℝ) / 2) *
      ∫ ω, |Y r 0 ω - μ r| ^ (2 + 2 : ℝ) ∂P (r + K)) atTop (𝓝 0) := by
    have hratio_shift : Tendsto (fun r ↦ sigmaSq1 (S (r + K)) / v r) atTop (𝓝 1) := by
      have h1 := (hvar_ratio.comp (tendsto_add_atTop_nat K)).inv₀ one_ne_zero
      rw [inv_one] at h1
      exact h1.congr fun r ↦ by simp only [Function.comp_apply, inv_div, v]
    have hbase := (((tendsto_rowW_lyapunov h hdiag).comp (tendsto_add_atTop_nat K)).const_mul 2).mul
      (hratio_shift.pow 2)
    rw [mul_zero, one_pow, zero_mul] at hbase
    refine hbase.congr' (Eventually.of_forall fun r ↦ ?_)
    dsimp only [Function.comp_apply]
    have h0 : idx (r + K) 0 = ⟨0, h.n_pos (r + K)⟩ := hidx_lt (r + K) 0 (hm_ge1 r)
    have hm_pos : (0 : ℝ) < m r := Nat.cast_pos.mpr (hm_ge1 r)
    have hn_eq : (n (r + K) : ℝ) = 2 * (m r : ℝ) := by
      exact_mod_cast (by obtain ⟨a, ha⟩ := h.n_even (r + K); dsimp only [m]; omega :
        n (r + K) = 2 * m r)
    have hsig_pos : 0 < sigmaSq1 (S (r + K)) :=
      lt_of_lt_of_le (by norm_num) (eight_div_three_le_sigmaSq1 (h.p_pos (r + K)) (S (r + K)))
    have hpow4 : ∫ ω, |Y r 0 ω - μ r| ^ (2 + 2 : ℝ) ∂P (r + K) =
        ∫ ω, rowW P S u ξ (r + K) ⟨0, h.n_pos (r + K)⟩ ω ^ 4 ∂P (r + K) := by
      refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
      simp only [Y, μ, h0, sub_zero, show (2 + 2 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast, show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs]
    have hm_rpow : (m r : ℝ) ^ (-(2 : ℝ) / 2) = (m r : ℝ)⁻¹ := by
      rw [show -(2 : ℝ) / 2 = ((-1 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, _root_.zpow_neg_one]
    have hv_rpow : v r ^ (-(2 + 2 : ℝ) / 2) = (v r ^ 2)⁻¹ := by
      rw [show -(2 + 2 : ℝ) / 2 = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, _root_.zpow_neg,
        zpow_two, sq]
    rw [hpow4, hm_rpow, hv_rpow, hn_eq]
    field_simp [hm_pos.ne', (hv_pos r).ne', hsig_pos.ne']
  have hclt := ProbabilityTheory.tendstoInDistribution_inv_sqrt_mul_sum_sub_of_lyapunov
    hm_ge1 two_pos hindep hident hμ hv hv_pos hint hlyap (HasLaw.id (μ := gaussianReal 0 1))
  have hsum_eq (k : ℕ) (ω : Ω k) :
      √((n k : ℝ) / (2 * (p k : ℝ) * sigmaSq1 (S k))) *
        ∑ j : Fin (p k), ellCoord (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩)
          (sampleArr S u ξ k ω) j =
      (√(((n k / 2 : ℕ) : ℝ) * sigmaSq1 (S k)))⁻¹ *
        ∑ i ∈ firstHalf (n k), rowW P S u ξ k i ω := by
    have hm_pos : 0 < n k / 2 := by obtain ⟨a, ha⟩ := h.n_even k; have := h.n_pos k; omega
    have hm_rpos : (0 : ℝ) < ((n k / 2 : ℕ) : ℝ) := Nat.cast_pos.mpr hm_pos
    have hp_pos : (0 : ℝ) < p k := Nat.cast_pos.mpr (h.p_pos k)
    have hsig_pos : 0 < sigmaSq1 (S k) :=
      lt_of_lt_of_le (by norm_num) (eight_div_three_le_sigmaSq1 (h.p_pos k) (S k))
    have hn_eq : (n k : ℝ) = 2 * ((n k / 2 : ℕ) : ℝ) := by
      exact_mod_cast (by obtain ⟨a, ha⟩ := h.n_even k; omega : n k = 2 * (n k / 2))
    have hrow_sum : ∑ j : Fin (p k), ellCoord (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩)
        (sampleArr S u ξ k ω) j =
        ((n k / 2 : ℕ) : ℝ)⁻¹ * √(p k : ℝ) * ∑ i ∈ firstHalf (n k), rowW P S u ξ k i ω := by
      have hrow_i (i : Fin (n k)) : rowW P S u ξ k i ω =
          (√(p k : ℝ))⁻¹ * ∑ j : Fin (p k),
            ((1 / 3 : ℝ) * (obsVec S u ξ k i ω j ^ 4 -
              ∫ ω', obsVec S u ξ k ⟨0, h.n_pos k⟩ ω' j ^ 4 ∂P k) -
              2 * (obsVec S u ξ k i ω j ^ 2 - 1)) := by
        rw [rowW_apply]; congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hid : ∫ ω', obsVec S u ξ k i ω' j ^ 4 ∂P k =
            ∫ ω', obsVec S u ξ k ⟨0, h.n_pos k⟩ ω' j ^ 4 ∂P k :=
          ((h.identDistrib_obsVec k i).comp
            ((EuclideanSpace.proj j).continuous.pow 4).measurable).integral_eq
        rw [hid]
      simp_rw [hrow_i, ← Finset.mul_sum]
      rw [mul_assoc, ← mul_assoc (√(p k : ℝ)), mul_inv_cancel₀ (Real.sqrt_pos.mpr hp_pos).ne',
        one_mul, Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [ellCoord_apply, sampleCovFirst_apply]
      simp only [sampleArr_apply, ← sq, Finset.sum_sub_distrib, Finset.sum_const, firstHalf_card,
        nsmul_eq_mul, ← Finset.mul_sum]
      field_simp [hm_rpos.ne']
    rw [hrow_sum, ← mul_assoc]
    congr 1
    rw [hn_eq, show 2 * ((n k / 2 : ℕ) : ℝ) / (2 * (p k : ℝ) * sigmaSq1 (S k)) =
        ((n k / 2 : ℕ) : ℝ) / ((p k : ℝ) * sigmaSq1 (S k)) by field_simp [hp_pos.ne', hsig_pos.ne'],
      Real.sqrt_div hm_rpos.le, Real.sqrt_mul hp_pos.le, Real.sqrt_mul hm_rpos.le]
    have hsm := Real.mul_self_sqrt hm_rpos.le
    field_simp [(Real.sqrt_pos.mpr hm_rpos).ne', (Real.sqrt_pos.mpr hp_pos).ne',
      (Real.sqrt_pos.mpr hsig_pos).ne']
    nlinarith
  have hshift_eq : (fun r ω ↦ (√((m r : ℝ) * v r))⁻¹ *
        ∑ j ∈ Finset.range (m r), (Y r j ω - μ r)) =
      fun r ω ↦ ((√((m r : ℝ)))⁻¹ * ∑ i ∈ firstHalf (n (r + K)), rowW P S u ξ (r + K) i ω) /
        √(v r) := by
    ext r ω
    have hsum_bij : ∑ j ∈ Finset.range (m r), (Y r j ω - μ r) =
        ∑ i ∈ firstHalf (n (r + K)), rowW P S u ξ (r + K) i ω := by
      refine Finset.sum_bij (fun j _ ↦ idx (r + K) j) ?_ ?_ ?_ ?_
      · intro j hj
        have hj' := Finset.mem_range.mp hj
        rw [hidx_lt (r + K) j hj', mem_firstHalf]
        exact hj'
      · intro j₁ hj₁ j₂ hj₂ hjj
        rw [hidx_lt (r + K) j₁ (Finset.mem_range.mp hj₁),
          hidx_lt (r + K) j₂ (Finset.mem_range.mp hj₂)] at hjj
        exact Fin.mk.inj hjj
      · intro i hi
        rw [mem_firstHalf] at hi
        exact ⟨i.1, Finset.mem_range.mpr hi, by rw [hidx_lt (r + K) i.1 hi]⟩
      · intro j _; simp only [Y, μ, sub_zero]
    rw [hsum_bij, Real.sqrt_mul (Nat.cast_nonneg _), mul_inv, div_eq_mul_inv]
    ring
  rw [hshift_eq] at hclt
  have hmeas_num (r : ℕ) : AEMeasurable (fun ω ↦ (√((m r : ℝ)))⁻¹ *
      ∑ i ∈ firstHalf (n (r + K)), rowW P S u ξ (r + K) i ω) (P (r + K)) :=
    (Finset.aemeasurable_fun_sum _ fun i _ ↦ aemeasurable_rowW h (r + K) i).const_mul _
  have hratio_sqrt : TendstoInProbZero (fun r ↦ P (r + K))
      (fun r _ ↦ √(sigmaSq1 (S (r + K))) / √(v r) - 1) := by
    refine tendstoInProbZero_of_tendsto_zero ?_
    have hinv : Tendsto (fun r ↦ sigmaSq1 (S (r + K)) / v r) atTop (𝓝 1) := by
      have h1 := (hvar_ratio.comp (tendsto_add_atTop_nat K)).inv₀ one_ne_zero
      rw [inv_one] at h1
      exact h1.congr fun r ↦ by simp only [Function.comp_apply, inv_div, v]
    have hsq := (hinv.sqrt.sub (tendsto_const_nhds (x := (1 : ℝ))))
    norm_num at hsq
    refine hsq.congr' (Eventually.of_forall fun r ↦ ?_)
    rw [Real.sqrt_div (sigmaSq1_nonneg _)]
  have hclt_sig := tendstoInDistribution_div_of_ratio_tendsto_one
    (Eventually.of_forall fun r ↦ (Real.sqrt_pos.mpr (hv_pos r)).ne')
    hmeas_num hclt (fun _ ↦ aemeasurable_const) hratio_sqrt
  have hmeas_full (k : ℕ) : AEMeasurable (fun ω ↦
      √((n k : ℝ) / (2 * (p k : ℝ) * sigmaSq1 (S k))) *
        ∑ j : Fin (p k), ellCoord (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩)
          (sampleArr S u ξ k ω) j) (P k) :=
    (Finset.aemeasurable_fun_sum _ fun j _ ↦
      (measurable_ellCoord (P k) _ j).comp_aemeasurable (h.aemeasurable_sampleArr k)).const_mul _
  have hshift_back : (fun r ω ↦ ((√((m r : ℝ)))⁻¹ *
        ∑ i ∈ firstHalf (n (r + K)), rowW P S u ξ (r + K) i ω) / √(sigmaSq1 (S (r + K)))) =
      fun r ω ↦ √((n (r + K) : ℝ) / (2 * (p (r + K) : ℝ) * sigmaSq1 (S (r + K)))) *
        ∑ j : Fin (p (r + K)), ellCoord (P (r + K)) (obsVec S u ξ (r + K) ⟨0, h.n_pos (r + K)⟩)
          (sampleArr S u ξ (r + K) ω) j := by
    ext r ω
    rw [hsum_eq (r + K) ω, Real.sqrt_mul (Nat.cast_nonneg _), mul_inv, div_eq_mul_inv]
    dsimp only [m]; ring
  rw [hshift_back] at hclt_sig
  exact TendstoInDistribution.mk hmeas_full aemeasurable_id
    ((tendsto_add_atTop_iff_nat K).mp hclt_sig.tendsto)

/-! ### 3. Proposition B.2 (`prop:T1`): Asymptotic Normality of `T_{n,1} / σ_{n,1}` -/

private lemma tendstoInDistribution_testStatT1_unitDiag [∀ k, IsProbabilityMeasure (P k)]
    (h : IsEllipticalNullArray n p P S u ξ τ) (hdiag : ∀ k j, S k j j = 1) :
    TendstoInDistribution (fun k ω ↦
      testStatT1 (P k) (S k) (obsVec S u ξ k ⟨0, h.n_pos k⟩) (sampleArr S u ξ k ω) /
        √(sigmaSq1 (S k))) atTop id P (gaussianReal 0 1) := by
  obtain ⟨c₁, hc₁, _, _, hp_ev⟩ := h.p_asymp_n
  have hscale_bdd : ∃ C : ℝ, 0 < C ∧ ∀ᶠ k in atTop, √((n k : ℝ) / (2 * (p k : ℝ))) ≤ C := by
    refine ⟨√(1 / (2 * c₁)), by positivity, hp_ev.mono fun k hk ↦ Real.sqrt_le_sqrt ?_⟩
    have hn_pos : (0 : ℝ) < n k := Nat.cast_pos.mpr (h.n_pos k)
    have hp_pos : (0 : ℝ) < p k := Nat.cast_pos.mpr (h.p_pos k)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [hk.1]
  obtain ⟨C, hC, hC_ev⟩ := hscale_bdd
  have hmain := tendstoInDistribution_sum_ellCoord h hdiag
  let L (k : ℕ) (ω : Ω k) : ℝ :=
    √((n k : ℝ) / (2 * (p k : ℝ) * sigmaSq1 (S k))) *
      ∑ j : Fin (p k), ellCoord (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩) (sampleArr S u ξ k ω) j
  let R₁ (k : ℕ) (ω : Ω k) : ℝ :=
    √((n k : ℝ) / (2 * (p k : ℝ) * sigmaSq1 (S k))) *
      ∑ j : Fin (p k), (deltaCoord (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩) (sampleArr S u ξ k ω) j -
        (popKurtosis (P k) (S k) (obsVec S u ξ k ⟨0, h.n_pos k⟩) / 3 - 1 - 4 / (n k : ℝ)))
  let R₂ (k : ℕ) (ω : Ω k) : ℝ :=
    √((n k : ℝ) / (2 * (p k : ℝ) * sigmaSq1 (S k))) *
      ∑ j : Fin (p k), varepsCoord (n k) (sampleArr S u ξ k ω) j *
        (ellCoord (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩) (sampleArr S u ξ k ω) j +
          deltaCoord (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩) (sampleArr S u ξ k ω) j)
  let R₃ (k : ℕ) (ω : Ω k) : ℝ :=
    √((n k : ℝ) / (2 * (p k : ℝ) * sigmaSq1 (S k))) *
      ∑ j : Fin (p k), (tildeKappaJ (sampleArr S u ξ k ω) j / 3 - 1) *
        (if diagEventA (n k) (sampleArr S u ξ k ω) j then 0 else 1)
  have hsqrt_split (k : ℕ) : √((n k : ℝ) / (2 * (p k : ℝ) * sigmaSq1 (S k))) =
      √((n k : ℝ) / (2 * (p k : ℝ))) / √(sigmaSq1 (S k)) := by
    rw [div_mul_eq_div_div, Real.sqrt_div (by positivity)]
  have hR1 : TendstoInProbZero P R₁ := by
    refine (tendstoInProbZero_sum_deltaCoord_sub_shift h hdiag).mono_const_mul_le hC
      (hC_ev.mono fun k hk ω ↦ ?_)
    dsimp only [R₁]
    rw [hsqrt_split k, div_mul_eq_mul_div, mul_div_assoc,
      abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_right hk (abs_nonneg _)
  have hR2 : TendstoInProbZero P R₂ := by
    refine (tendstoInProbZero_sum_varepsCoord_mul_ell_add_delta h hdiag).mono_const_mul_le hC
      (hC_ev.mono fun k hk ω ↦ ?_)
    dsimp only [R₂]
    rw [hsqrt_split k, div_mul_eq_mul_div, mul_div_assoc,
      abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_right hk (abs_nonneg _)
  have hR3 : TendstoInProbZero P R₃ := by
    refine (tendstoInProbZero_sum_tildeKappaJ_compl_diagEventA h hdiag).mono_const_mul_le
      (div_pos hC (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 8 / 3)))
      (hC_ev.mono fun k hk ω ↦ ?_)
    dsimp only [R₃]
    have hsig_lb : √(8 / 3 : ℝ) ≤ √(sigmaSq1 (S k)) :=
      Real.sqrt_le_sqrt (eight_div_three_le_sigmaSq1 (h.p_pos k) (S k))
    rw [hsqrt_split k, abs_mul, abs_div, abs_of_nonneg (Real.sqrt_nonneg _),
      abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_right (div_le_div₀ hC.le hk (by positivity) hsig_lb) (abs_nonneg _)
  have hR_meas (k : ℕ) : AEMeasurable (fun ω ↦ R₁ k ω + R₂ k ω + R₃ k ω) (P k) := by
    have hm1 : AEMeasurable (R₁ k) (P k) := (Finset.aemeasurable_fun_sum _ fun j _ ↦
      ((measurable_deltaCoord (P k) _ j).comp_aemeasurable
        (h.aemeasurable_sampleArr k)).sub_const _).const_mul _
    have hm2 : AEMeasurable (R₂ k) (P k) := (Finset.aemeasurable_fun_sum _ fun j _ ↦
      ((measurable_varepsCoord (n k) (p k) j).comp_aemeasurable (h.aemeasurable_sampleArr k)).mul
        (((measurable_ellCoord (P k) _ j).add (measurable_deltaCoord (P k) _ j)).comp_aemeasurable
          (h.aemeasurable_sampleArr k))).const_mul _
    have hm3 : AEMeasurable (R₃ k) (P k) := (Finset.aemeasurable_fun_sum _ fun j _ ↦
      ((((measurable_tildeKappaJ (n := n k) j).div_const 3).sub measurable_const).comp_aemeasurable
        (h.aemeasurable_sampleArr k)).mul
        ((Measurable.ite (measurableSet_diagEventA (n k) (p k) j) (measurable_const (a := (0 : ℝ)))
          (measurable_const (a := (1 : ℝ)))).comp_aemeasurable
          (h.aemeasurable_sampleArr k))).const_mul _
    exact (hm1.add hm2).add hm3
  have hadd := tendstoInDistribution_add_of_tendstoInProbZero hmain hR_meas ((hR1.add hR2).add hR3)
  have hT1_eq : (fun k ω ↦ L k ω + (R₁ k ω + R₂ k ω + R₃ k ω)) =
      fun k ω ↦ testStatT1 (P k) (S k) (obsVec S u ξ k ⟨0, h.n_pos k⟩) (sampleArr S u ξ k ω) /
        √(sigmaSq1 (S k)) := by
    ext k ω
    have hn_pos : (0 : ℝ) < n k := Nat.cast_pos.mpr (h.n_pos k)
    have hp_pos : (0 : ℝ) < p k := Nat.cast_pos.mpr (h.p_pos k)
    have hsig_pos : 0 < sigmaSq1 (S k) :=
      lt_of_lt_of_le (by norm_num) (eight_div_three_le_sigmaSq1 (h.p_pos k) (S k))
    dsimp only [L, R₁, R₂, R₃]
    rw [hsqrt_split k, ← mul_add, ← mul_add, ← mul_add, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    have hsum_j : ∑ j : Fin (p k), (ellCoord (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩)
          (sampleArr S u ξ k ω) j +
        (deltaCoord (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩) (sampleArr S u ξ k ω) j -
          (popKurtosis (P k) (S k) (obsVec S u ξ k ⟨0, h.n_pos k⟩) / 3 - 1 - 4 / (n k : ℝ))) +
        varepsCoord (n k) (sampleArr S u ξ k ω) j *
          (ellCoord (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩) (sampleArr S u ξ k ω) j +
            deltaCoord (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩) (sampleArr S u ξ k ω) j) +
        (tildeKappaJ (sampleArr S u ξ k ω) j / 3 - 1) *
          (if diagEventA (n k) (sampleArr S u ξ k ω) j then 0 else 1)) =
        (p k : ℝ) * ((tildeKappa (sampleArr S u ξ k ω) -
          popKurtosis (P k) (S k) (obsVec S u ξ k ⟨0, h.n_pos k⟩)) / 3 + 4 / (n k : ℝ)) := by
      have hterm (j : Fin (p k)) :
          ellCoord (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩) (sampleArr S u ξ k ω) j +
            (deltaCoord (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩) (sampleArr S u ξ k ω) j -
              (popKurtosis (P k) (S k) (obsVec S u ξ k ⟨0, h.n_pos k⟩) / 3 - 1 - 4 / (n k : ℝ))) +
            varepsCoord (n k) (sampleArr S u ξ k ω) j *
              (ellCoord (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩) (sampleArr S u ξ k ω) j +
                deltaCoord (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩) (sampleArr S u ξ k ω) j) +
            (tildeKappaJ (sampleArr S u ξ k ω) j / 3 - 1) *
              (if diagEventA (n k) (sampleArr S u ξ k ω) j then 0 else 1) =
          tildeKappaJ (sampleArr S u ξ k ω) j / 3 -
            popKurtosis (P k) (S k) (obsVec S u ξ k ⟨0, h.n_pos k⟩) / 3 + 4 / (n k : ℝ) := by
        have h1 := tildeKappaJ_div_three_sub_one_mul_ind_diagEventA (P k) (two_n_pos h k)
          (obsVec S u ξ k ⟨0, h.n_pos k⟩) (sampleArr S u ξ k ω) j
        have hsplit : (tildeKappaJ (sampleArr S u ξ k ω) j / 3 - 1) *
            (if diagEventA (n k) (sampleArr S u ξ k ω) j then 1 else 0) +
            (tildeKappaJ (sampleArr S u ξ k ω) j / 3 - 1) *
            (if diagEventA (n k) (sampleArr S u ξ k ω) j then 0 else 1) =
            tildeKappaJ (sampleArr S u ξ k ω) j / 3 - 1 := by
          split_ifs <;> ring
        linarith
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, tildeKappa_def]
      rw [← Finset.sum_div]
      field_simp [hp_pos.ne']
    simp_rw [add_assoc] at hsum_j ⊢
    rw [hsum_j, testStatT1_def, divOne_of_ne_zero hn_pos.ne']
    have hcoeff : √((n k : ℝ) / (2 * (p k : ℝ))) * (p k : ℝ) = √(((p k : ℝ) * (n k : ℝ)) / 2) := by
      rw [Real.sqrt_div hn_pos.le, Real.sqrt_mul (by positivity), Real.sqrt_div (by positivity),
        Real.sqrt_mul hp_pos.le]
      have hsp := Real.mul_self_sqrt hp_pos.le
      field_simp [(Real.sqrt_pos.mpr hp_pos).ne', (Real.sqrt_pos.mpr two_pos).ne']
      nlinarith
    rw [div_mul_eq_mul_div, ← mul_assoc, hcoeff]
  rwa [hT1_eq] at hadd

/-- **Proposition B.2 (`prop:T1`)**: under `IsEllipticalNullArray`,
`T_{n,1} / σ_{n,1} ⇒ N(0, 1)`. -/
theorem tendstoInDistribution_testStatT1 [∀ k, IsProbabilityMeasure (P k)]
    (h : IsEllipticalNullArray n p P S u ξ τ) :
    TendstoInDistribution (fun k ω ↦
      testStatT1 (P k) (S k) (obsVec S u ξ k ⟨0, h.n_pos k⟩) (sampleArr S u ξ k ω) /
        √(sigmaSq1 (S k))) atTop id P (gaussianReal 0 1) := by
  obtain ⟨u', h', hR_diag, hR_corr, hobs⟩ := exists_unitDiag_isEllipticalNullArray h
  have hclt := tendstoInDistribution_testStatT1_unitDiag h' hR_diag
  have heq : (fun k ω ↦ testStatT1 (P k) (corrMatrix (S k))
        (obsVec (fun k ↦ corrMatrix (S k)) u' ξ k ⟨0, h'.n_pos k⟩)
        (sampleArr (fun k ↦ corrMatrix (S k)) u' ξ k ω) / √(sigmaSq1 (corrMatrix (S k)))) =
      fun k ω ↦ testStatT1 (P k) (S k) (obsVec S u ξ k ⟨0, h.n_pos k⟩)
        (sampleArr S u ξ k ω) / √(sigmaSq1 (S k)) := by
    ext k ω
    have hsig : sigmaSq1 (corrMatrix (S k)) = sigmaSq1 (S k) := by
      rw [sigmaSq1_def, sigmaSq1_def, hR_corr k]
    have hkap : popKurtosis (P k) (corrMatrix (S k))
        (obsVec (fun k ↦ corrMatrix (S k)) u' ξ k ⟨0, h'.n_pos k⟩) =
        popKurtosis (P k) (S k) (obsVec S u ξ k ⟨0, h.n_pos k⟩) := by
      rw [popKurtosis_obsVec_eq h' k, popKurtosis_obsVec_eq h k]
    have htk : tildeKappa (sampleArr (fun k ↦ corrMatrix (S k)) u' ξ k ω) =
        tildeKappa (sampleArr S u ξ k ω) := by
      rw [show sampleArr (fun k ↦ corrMatrix (S k)) u' ξ k ω =
          fun i ↦ WithLp.toLp 2 fun j ↦ (√(S k j j))⁻¹ * sampleArr S u ξ k ω i j by
        ext i j; simpa only [sampleArr_apply] using hobs k i ω j,
        tildeKappa_diagonal_mul _ (fun j ↦ (inv_pos.mpr
          (Real.sqrt_pos.mpr (h.sigma_diag_pos k j))).ne')]
    rw [testStatT1_def, testStatT1_def, hsig, hkap, htk]
  rwa [heq] at hclt

end T1AsymptoticNormality

end Papers.arxiv_2408_05514
