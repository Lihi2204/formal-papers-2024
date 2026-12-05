module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Holden Lee, Matheau Santana-Gijzen,
   "Convergence Bounds for Sequential Monte Carlo on Multimodal Distributions using Soft
   Decomposition", arXiv:2405.19553, https://arxiv.org/abs/2405.19553. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StatisticalMechanics.LocalSpecification
public import Papers.arxiv_2405_19553.AbstractRothaus
public import Papers.arxiv_2405_19553.DyadicPropagation
public import Papers.arxiv_2405_19553.ForwardStability
public import Papers.arxiv_2405_19553.MixtureHypercontractivity
public import Papers.arxiv_2405_19553.MixtureMixing

/-!
# Main Non-Asymptotic SMC Convergence Theorems (`Section 2` and `Section 9`)

This module formalizes the main theorems of Lee & Santana-Gijzen (`arXiv:2405.19553v1`), building
on `SoftMixtureSMCAssumptions` (`Defs.lean`), `poincare_of_generator_lsi` (`AbstractRothaus.lean`),
`deltaRec` / `lpNorm_dyadic_qHatOp_le` (`DyadicPropagation.lean`), and
`mixture_hypercontractivity_half_step` (`MixtureHypercontractivity.lean`):

1. **Complete MSE Bound (`mse_etaN_le_complete`, `Theorem \ref{t:mainVar_complete}`,
   `main.tex:1532`)**: sharp sample and mixing-time thresholds yielding
   `𝔼[(η_n^N(f) - μ_n(f))²] ≤ ε` (with corrected exponents `4n/ε`, `γ^{(2p-1)/p}`, and
   `(w^*)^{-1/p}`; see `README.md`).
2. **Simplified MSE Bound (`mse_etaN_le_simplified`, `Theorem \ref{t:mainVar}`, `main.tex:339`)**,
   **High Probability Bound (`prob_abs_etaN_sub_le`, `main.tex:360`)**, and
   **Total Variation Bound (`probTvDist_smcMarginal_le`, `Corollary \ref{t:main}`,
   `main.tex:404`)** on canonical `ProbabilityTheory.probTvDist` for the SMC output particle
   marginal `smcMarginal`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset
open PaperLib.ProbabilityTheory (kellererTrajectoryMeasure markovHistoryKernel_apply
  map_frestrictLe_kellererTrajectoryMeasure_compProd map_eval_zero_kellererTrajectoryMeasure)
open scoped ENNReal BigOperators

namespace Papers.arxiv_2405_19553

/-! ### Main Theorems (`t:mainVar_complete`, `t:mainVar`, High Prob & TV) -/

section MainTheorems

/-- **Complete MSE Bound (`Theorem \ref{t:mainVar_complete}`, `main.tex:1532–1578`)**:
under `Assumption \ref{a}` (`A : SoftMixtureSMCAssumptions steps`, with `n = steps + 1` levels),
let `p = 2^m` (`m ≥ 2`, so `p ≥ 4`), `0 < α < 1 / γ^{2p-2}`,
`1 + ∑_i 1 / w_{k,i} ≤ β` (`β ≥ 1`), and `0 < wStar ≤ w_{k,i}` for all `k, i`.
If the mixing times and particle count satisfy
1. `t_k ≥ (C*_k / 2) * max (γ / α) (log ((p - 1) / (p / 2 - 1)))` for all `k`, and
2. `N ≥ max ((4 n γ β / ((1 - α) ε)) * (‖f - μ_n(f)‖_{L^p(μ_n)}² + M_sup²))
            (2 n (3 + γ) γ^{(2p-1)/p} δ(2p)² (1 / w*)^{1/p})`,
where `|f(x) - μ_n(f)| ≤ M_sup` pointwise, then
`𝔼[(η_n^N(f) - μ_n(f))²] ≤ ε`. -/
theorem mse_etaN_le_complete {E : Type*} [MeasurableSpace E] {steps N : ℕ} [NeZero N]
    (A : SoftMixtureSMCAssumptions (E := E) steps)
    {m : ℕ} (hm : 2 ≤ m) {α β wStar ε Msup : ℝ}
    (hα_pos : 0 < α) (hβ1 : 1 ≤ β) (hwStar : 0 < wStar) (hε : 0 < ε)
    (hα_lt : α * A.γ ^ (2 * (2 : ℝ) ^ m - 2) < 1)
    (hw_ge : ∀ k i, wStar ≤ A.w k i)
    (hβ_ge : ∀ k, 1 + ∑ i : Fin (A.numComp k), 1 / A.w k i ≤ β)
    (t : Fin (steps + 1) → ℝ)
    (ht : ∀ k, (A.Cstar k / 2) *
        max (A.γ / α) (Real.log (((2 : ℝ) ^ m - 1) / ((2 : ℝ) ^ m / 2 - 1))) ≤ t k)
    {f : E → ℝ} (hf : IsBoundedMeasurable f)
    (hMsup : ∀ x, |f x - ∫ y, f y ∂(A.μ ⟨steps, Nat.lt_succ_self steps⟩)| ≤ Msup)
    (hN_mse : ((4 * ((steps : ℝ) + 1) * A.γ * (β / (1 - α))) / ε) *
        (lpNorm ((2 : ℝ) ^ m) (A.μ ⟨steps, Nat.lt_succ_self steps⟩)
            (fun x ↦ f x - ∫ y, f y ∂(A.μ ⟨steps, Nat.lt_succ_self steps⟩)) ^ 2 + Msup ^ 2) ≤
      (N : ℝ))
    (hN_stab : 2 * ((steps : ℝ) + 1) * (3 + A.γ) *
        A.γ ^ ((2 * (2 : ℝ) ^ m - 1) / (2 : ℝ) ^ m) *
        deltaRec α β A.γ (m + 1) ^ 2 * (1 / wStar) ^ (1 / (2 : ℝ) ^ m) ≤ (N : ℝ)) :
    let P : Fin (steps + 1) → Kernel E E := A.kernelAt t
    have : ∀ k, IsMarkovKernel (P k) := A.isMarkovKernel_kernelAt fun k ↦
      le_trans (mul_nonneg (by linarith [A.Cstar_pos k])
        (le_trans (div_nonneg (by linarith [A.γ_ge_one]) hα_pos.le) (le_max_left _ _))) (ht k)
    ∫ ω, (etaN steps f ω - ∫ y, f y ∂(A.μ ⟨steps, Nat.lt_succ_self steps⟩)) ^ 2
      ∂(smcTrajectory (N := N) (A.μ 0) P A.gBar_nn (fun i ↦ (A.gBar_bm i).measurable)) ≤ ε := by
  let p : ℝ := (2 : ℝ) ^ m
  have hp_ge4 : (4 : ℝ) ≤ p := by
    dsimp only [p]
    calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
      _ ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ one_le_two hm
  have hp_ge2 : (2 : ℝ) ≤ p := by linarith
  have hp_gt2 : (2 : ℝ) < p := by linarith
  have hγ_pos : 0 < A.γ := by linarith [A.γ_ge_one]
  have h2p_eq : 2 * p = (2 : ℝ) ^ (m + 1) := by dsimp only [p]; rw [pow_succ']
  have ht_nn : ∀ k, 0 ≤ t k := fun k ↦
    le_trans (mul_nonneg (by linarith [A.Cstar_pos k])
      (le_trans (div_nonneg hγ_pos.le hα_pos.le) (le_max_left _ _))) (ht k)
  let P : Fin (steps + 1) → Kernel E E := A.kernelAt t
  have : ∀ k, IsProbabilityMeasure (A.μ k) := A.isProbabilityMeasure_μ
  have : ∀ k, IsProbabilityMeasure (mixtureMeasure (A.w k) (A.ν k)) := fun k ↦ by
    rw [← A.μ_def k]
    exact A.isProbabilityMeasure_μ k
  have : ∀ k, IsMarkovKernel (P k) := A.isMarkovKernel_kernelAt ht_nn
  have hα_lt1 : α < 1 := by
    have hγp : 1 ≤ A.γ ^ (2 * p - 2) := Real.one_le_rpow A.γ_ge_one (by linarith)
    nlinarith [hα_lt]
  have hP_inv : ∀ (k : Fin (steps + 1)) (h : E → ℝ), IsBoundedMeasurable h →
      ∫ x, markovStepOp (P k) h x ∂(A.μ k) = ∫ x, h x ∂(A.μ k) := fun k _ hh ↦ by
    dsimp only [P]
    rw [congrFun (A.kernelAt_def t) k, A.μ_def k]
    exact (A.S k).integral_semigroup (ht_nn k) hh
  have hgBar_rn : ∀ (j : Fin steps) (h : E → ℝ), IsBoundedMeasurable h →
      ∫ x, A.gBar j x * h x ∂(A.μ j.castSucc) = ∫ x, h x ∂(A.μ j.succ) := fun j h hh ↦ by
    rw [A.μ_def j.castSucc, A.μ_def j.succ]
    exact A.gBar_rn j h hh
  have hq_step : ∀ (j : Fin steps) (h : E → ℝ), IsBoundedMeasurable h →
      ∫ x, qStep (A.gBar j) (P ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩) h x ∂(A.μ j.castSucc) =
        ∫ x, h x ∂(A.μ j.succ) := fun j h hh ↦ by
    have hq_eq : qStep (A.gBar j) (P ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩) h =
        fun x ↦ A.gBar j x * markovStepOp (P j.succ) h x := by
      ext x; rw [qStep_apply, markovStepOp_apply]; rfl
    rw [hq_eq]
    have hrn := hgBar_rn j (markovStepOp (P j.succ) h) (isBoundedMeasurable_markovStepOp _ hh)
    exact hrn.trans (hP_inv j.succ h hh)
  have hqHat_step : ∀ (j : Fin steps) (h : E → ℝ), IsBoundedMeasurable h →
      ∫ x, qHatStep (A.gBar j) (P j.castSucc) h x ∂(A.μ j.castSucc) =
        ∫ x, h x ∂(A.μ j.succ) := fun j h hh ↦
    integral_qHatStep_eq_of_rn_inv A.μ P A.gBar_bm hgBar_rn hP_inv j hh
  -- Step 1: Component Poincaré from component LSI via `poincare_of_generator_lsi`.
  have hcomp_poincare : ∀ (k : Fin (steps + 1)) (i : Fin (A.numComp k)) {g : E → ℝ},
      (A.S k).InCore g →
      variance g (A.ν k i) ≤ A.Cstar k * (-∫ x, g x * (A.Scomp k i).L g x ∂(A.ν k i)) := by
    intro k i g hg
    have := A.ν_prob k i
    exact poincare_of_generator_lsi (A.Scomp k i) (A.comp_lsi k i) (A.core_le k i hg)
  -- Step 2: Single-step `L²` contraction (`Corollary \ref{c:mt}`).
  have hab : ∀ (j : Fin steps) (h : E → ℝ), IsBoundedMeasurable h → (∀ x, 0 ≤ h x) →
      lpNorm 2 (A.μ j.castSucc) (qHatStep (A.gBar j) (P j.castSucc) h) ^ 2 ≤
        α * lpNorm 2 (A.μ j.succ) h ^ 2 + β * (∫ x, h x ∂(A.μ j.succ)) ^ 2 := by
    intro j h hh hh_nn
    have := A.ν_prob j.castSucc
    have ht_mix : A.Cstar j.castSucc * A.γ / (2 * α) ≤ t j.castSucc := by
      have h1 := (mul_le_mul_of_nonneg_left (le_max_left (A.γ / α) _)
        (by linarith [A.Cstar_pos j.castSucc] : 0 ≤ A.Cstar j.castSucc / 2)).trans (ht j.castSucc)
      have heq : A.Cstar j.castSucc / 2 * (A.γ / α) = A.Cstar j.castSucc * A.γ / (2 * α) := by
        ring
      linarith
    dsimp only [P]
    rw [A.μ_def j.castSucc, congrFun (A.kernelAt_def t) j.castSucc]
    exact (local_mixing_time_qHatStep_le (A.w_pos j.castSucc) (A.w_sum_one j.castSucc)
      (A.ν j.castSucc) (A.μ j.succ) (A.S j.castSucc) (fun i ↦ (A.Scomp j.castSucc i).L)
      (A.Cstar_pos j.castSucc) hγ_pos hα_pos (hβ_ge j.castSucc) ht_mix
      (A.gBar_bm j) (A.gBar_nn j) (A.gBar_le j)
      (fun u hu ↦ by rw [A.μ_def j.succ]; exact A.gBar_rn j u hu)
      (A.soft_decomp j.castSucc) (hcomp_poincare j.castSucc)).2.1 hh hh_nn
  -- Step 3: Multi-step `L²`, `L^p`, and `L^{2p}` bounds for `\hat q_{j,k}`.
  have h_l2 : ∀ (j k : ℕ) (hjk : j ≤ k) (hk : k ≤ steps) (h : E → ℝ), IsBoundedMeasurable h →
      lpNorm 2 (A.μ ⟨j, Nat.lt_succ_of_le (hjk.trans hk)⟩) (qHatOp A.gBar P j k h) ≤
        Real.sqrt (β / (1 - α)) * lpNorm 2 (A.μ ⟨k, Nat.lt_succ_of_le hk⟩) h :=
    fun j k hjk hk h hh ↦
      lpNorm_two_qHatOp_le A.μ P A.gBar_bm A.gBar_nn hqHat_step hα_pos.le hα_lt1 hβ1 hab
        hjk hk hh
  have hθ_2p : α * A.γ ^ ((2 : ℝ) ^ (m + 1) - 2) < 1 := by rwa [← h2p_eq]
  have hθ_p : α * A.γ ^ ((2 : ℝ) ^ m - 2) < 1 := by
    have hpow_le : (2 : ℝ) ^ m - 2 ≤ (2 : ℝ) ^ (m + 1) - 2 := by
      have : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (m + 1) := by
        rw [pow_succ]; linarith [pow_pos (zero_lt_two : (0 : ℝ) < 2) m]
      linarith
    exact (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le A.γ_ge_one hpow_le) hα_pos.le).trans_lt hθ_2p
  have h_lp := lpNorm_dyadic_qHatOp_le A.μ P A.gBar_bm A.gBar_nn hgBar_rn hP_inv A.γ_ge_one
    A.gBar_le hα_pos.le hβ1 hab m hθ_p
  have h_l2p := lpNorm_dyadic_qHatOp_le A.μ P A.gBar_bm A.gBar_nn hgBar_rn hP_inv A.γ_ge_one
    A.gBar_le hα_pos.le hβ1 hab (m + 1) hθ_2p
  -- Step 4: Mixture hypercontractivity `L^{p/2} → L^p` (`Lemma \ref{hyper}`).
  have h_hc : ∀ (k : Fin (steps + 1)) (h : E → ℝ), IsBoundedMeasurable h → (∀ x, 0 ≤ h x) →
      lpNorm p (A.μ k) (markovStepOp (P k) h) ≤
        (1 / wStar) ^ (1 / p) * lpNorm (p / 2) (A.μ k) h := by
    intro k h hh hh_nn
    have := A.ν_prob k
    have ht_hc : (A.Cstar k / 2) * Real.log ((p - 1) / (p / 2 - 1)) ≤ t k :=
      (mul_le_mul_of_nonneg_left (le_max_right (A.γ / α) _)
        (by linarith [A.Cstar_pos k] : 0 ≤ A.Cstar k / 2)).trans (ht k)
    dsimp only [P]
    rw [A.μ_def k, congrFun (A.kernelAt_def t) k]
    exact mixture_hypercontractivity_half_step hwStar (hw_ge k) (A.w_sum_one k) (A.ν k) (A.S k)
      (fun i ↦ (A.Scomp k i).L) (A.Cstar_pos k) hp_gt2 ht_hc (A.soft_decomp k)
      (fun i {g} hg hg_nn ↦ A.comp_lsi k i (A.core_le k i hg) hg_nn) hh hh_nn
  -- Step 5: Forward stability matrix (`Lemma \ref{lem:p=2}`) and `\hat c_n, \bar v_n`
  -- (`Corollary \ref{cor:cv}`).
  have hδp1 : 1 ≤ deltaRec α β A.γ m := one_le_deltaRec hα_pos.le hβ1 A.γ_ge_one hθ_p
  have hδp_le : deltaRec α β A.γ m ≤ deltaRec α β A.γ (m + 1) :=
    deltaRec_le_succ hα_pos.le hβ1 A.γ_ge_one hθ_2p
  have hwStar_le1 : wStar ≤ 1 := by
    have h0 : 0 < A.numComp 0 := by
      by_contra h0
      have heq : A.numComp 0 = 0 := Nat.eq_zero_of_not_pos h0
      have hsum := A.w_sum_one 0
      have : IsEmpty (Fin (A.numComp 0)) := by rw [heq]; infer_instance
      simp at hsum
    have hle := Finset.single_le_sum (f := A.w 0)
      (fun j _ ↦ (A.w_pos 0 j).le) (mem_univ (⟨0, h0⟩ : Fin (A.numComp 0)))
    rw [A.w_sum_one 0] at hle
    exact (hw_ge 0 ⟨0, h0⟩).trans hle
  have hθhc1 : 1 ≤ (1 / wStar) ^ (1 / p) :=
    Real.one_le_rpow (one_le_one_div hwStar hwStar_le1) (by positivity)
  let θhc : ℝ := (1 / wStar) ^ (1 / p)
  let Cmat : ℝ := A.γ ^ ((2 * p - 1) / p) * deltaRec α β A.γ (m + 1) ^ 2 * θhc
  have hCmat_nn : 0 ≤ Cmat :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg hγ_pos.le _) (sq_nonneg _)) (by linarith)
  have hc_bd : ∀ (j k : ℕ) (hjk : j < k) (hk : k ≤ steps) (h : E → ℝ), IsBoundedMeasurable h →
      max (lpNorm p (A.μ ⟨j, Nat.lt_succ_of_le (le_trans (le_of_lt hjk) hk)⟩)
            (fun x ↦ qOp A.gBar P j k h x ^ 2))
        (max (lpNorm p (A.μ ⟨j, Nat.lt_succ_of_le (le_trans (le_of_lt hjk) hk)⟩)
            (qOp A.gBar P j k h) ^ 2)
          (lpNorm p (A.μ ⟨j, Nat.lt_succ_of_le (le_trans (le_of_lt hjk) hk)⟩)
            (qOp A.gBar P j k (fun x ↦ h x ^ 2)))) ≤
        Cmat * lpNorm p (A.μ ⟨k, Nat.lt_succ_of_le hk⟩) h ^ 2 := fun j k hjk hk h hh ↦
    cBound_qOp_le A.μ P A.gBar_bm A.gBar_nn hgBar_rn hP_inv hp_ge2 A.γ_ge_one A.gBar_le
      hδp1 hδp_le hθhc1 h_lp (by simpa only [h2p_eq] using h_l2p) h_hc hjk hk hh
  have hcv : ∀ {k : ℕ} (hk : k ≤ steps),
      cHat p A.gBar P A.μ (fun _ _ ↦ Cmat) k ≤
        (k : ℝ) * (3 + A.γ) * A.γ ^ ((2 * p - 1) / p) * deltaRec α β A.γ (m + 1) ^ 2 * θhc ∧
      vBar p A.gBar P A.μ k ≤ ((k : ℝ) + 1) * A.γ * (β / (1 - α)) := fun {k} hk ↦
    cHat_le_and_vBar_le A.μ P A.gBar_bm A.gBar_nn hgBar_rn hP_inv hp_ge2 A.γ_ge_one A.gBar_le
      hα_pos.le hα_lt1 hβ1 hθhc1 h_l2 hk
  have hcBar_le : 2 * cBar p A.gBar P A.μ (fun _ _ ↦ Cmat) steps ≤ (N : ℝ) := by
    have hcb : cBar p A.gBar P A.μ (fun _ _ ↦ Cmat) steps ≤
        ((steps : ℝ) + 1) * (3 + A.γ) * A.γ ^ ((2 * p - 1) / p) *
          deltaRec α β A.γ (m + 1) ^ 2 * θhc := by
      rw [cBar_def]
      refine Finset.sup'_le _ _ fun k hk ↦ ?_
      have hks : k ≤ steps := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      refine (hcv hks).1.trans ?_
      have hkr : (k : ℝ) ≤ (steps : ℝ) + 1 := by
        have : (k : ℝ) ≤ steps := Nat.cast_le.mpr hks
        linarith
      have hfac_nn : 0 ≤ (3 + A.γ) * A.γ ^ ((2 * p - 1) / p) *
          deltaRec α β A.γ (m + 1) ^ 2 * θhc := by positivity
      calc (k : ℝ) * (3 + A.γ) * A.γ ^ ((2 * p - 1) / p) *
              deltaRec α β A.γ (m + 1) ^ 2 * θhc
          = (k : ℝ) * ((3 + A.γ) * A.γ ^ ((2 * p - 1) / p) *
              deltaRec α β A.γ (m + 1) ^ 2 * θhc) := by ring
        _ ≤ ((steps : ℝ) + 1) * ((3 + A.γ) * A.γ ^ ((2 * p - 1) / p) *
              deltaRec α β A.γ (m + 1) ^ 2 * θhc) := mul_le_mul_of_nonneg_right hkr hfac_nn
        _ = ((steps : ℝ) + 1) * (3 + A.γ) * A.γ ^ ((2 * p - 1) / p) *
              deltaRec α β A.γ (m + 1) ^ 2 * θhc := by ring
    have h2cb : 2 * cBar p A.gBar P A.μ (fun _ _ ↦ Cmat) steps ≤
        2 * ((steps : ℝ) + 1) * (3 + A.γ) * A.γ ^ ((2 * p - 1) / p) *
          deltaRec α β A.γ (m + 1) ^ 2 * θhc := by linarith
    exact h2cb.trans (by simpa [p, θhc] using hN_stab)
  have hvBar_le : vBar p A.gBar P A.μ steps ≤ ((steps : ℝ) + 1) * A.γ * (β / (1 - α)) :=
    (hcv le_rfl).2
  -- Step 6: Combine Schweizer `Lemma \ref{l:2.2}` and `Theorem \ref{t:2.1}`.
  let μn := A.μ ⟨steps, Nat.lt_succ_self steps⟩
  let mean_f : ℝ := ∫ y, f y ∂μn
  let fc : E → ℝ := fun x ↦ f x - mean_f
  have hfc_bm : IsBoundedMeasurable fc := hf.sub (isBoundedMeasurable_const mean_f)
  have hmse := mse_etaN_le_centered (N := N) A.μ P A.gBar_bm A.gBar_nn hq_step le_rfl hf hMsup
  have hvar_fc := variance_nuN_le_simplified (N := N) hp_ge2 A.μ P A.gBar_bm A.gBar_nn hq_step
    (fun _ _ _ _ ↦ hCmat_nn) hc_bd le_rfl hcBar_le hfc_bm
  have hvar_1 := variance_nuN_le_simplified (N := N) hp_ge2 A.μ P A.gBar_bm A.gBar_nn hq_step
    (fun _ _ _ _ ↦ hCmat_nn) hc_bd le_rfl hcBar_le (f := (1 : E → ℝ))
    (isBoundedMeasurable_const (1 : ℝ))
  have h1_lp : lpNorm p μn (1 : E → ℝ) = 1 := lpNorm_one (by linarith) μn
  change variance (nuN A.gBar steps (1 : E → ℝ)) _ ≤
    2 * vBar p A.gBar P A.μ steps / (N : ℝ) * lpNorm p μn (1 : E → ℝ) ^ 2 at hvar_1
  rw [h1_lp, one_pow, mul_one] at hvar_1
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hMsup_nn : 0 ≤ Msup ^ 2 := sq_nonneg Msup
  have hcomb : ∫ ω, (etaN steps f ω - mean_f) ^ 2
        ∂(smcTrajectory (N := N) (A.μ 0) P A.gBar_nn (fun i ↦ (A.gBar_bm i).measurable)) ≤
      (4 * vBar p A.gBar P A.μ steps / N) * (lpNorm p μn fc ^ 2 + Msup ^ 2) := by
    calc ∫ ω, (etaN steps f ω - mean_f) ^ 2
            ∂(smcTrajectory (N := N) (A.μ 0) P A.gBar_nn (fun i ↦ (A.gBar_bm i).measurable))
        ≤ 2 * variance (nuN A.gBar steps fc)
              (smcTrajectory (N := N) (A.μ 0) P A.gBar_nn (fun i ↦ (A.gBar_bm i).measurable)) +
            2 * Msup ^ 2 * variance (nuN A.gBar steps 1)
              (smcTrajectory (N := N) (A.μ 0) P A.gBar_nn (fun i ↦ (A.gBar_bm i).measurable)) :=
          hmse
      _ ≤ 2 * ((2 * vBar p A.gBar P A.μ steps / N) * lpNorm p μn fc ^ 2) +
            2 * Msup ^ 2 * (2 * vBar p A.gBar P A.μ steps / N) :=
          add_le_add (mul_le_mul_of_nonneg_left hvar_fc zero_le_two)
            (mul_le_mul_of_nonneg_left hvar_1 (by positivity))
      _ = (4 * vBar p A.gBar P A.μ steps / N) * (lpNorm p μn fc ^ 2 + Msup ^ 2) := by ring
  have hv_step : (4 * vBar p A.gBar P A.μ steps / N) * (lpNorm p μn fc ^ 2 + Msup ^ 2) ≤
      (4 * (((steps : ℝ) + 1) * A.γ * (β / (1 - α))) / N) * (lpNorm p μn fc ^ 2 + Msup ^ 2) :=
    mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hvBar_le (by norm_num)) hN_pos.le)
      (add_nonneg (sq_nonneg _) hMsup_nn)
  refine (hcomb.trans hv_step).trans ?_
  have hmul_ε : 4 * (((steps : ℝ) + 1) * A.γ * (β / (1 - α))) *
        (lpNorm p μn fc ^ 2 + Msup ^ 2) ≤ ε * N := by
    have hN' : (4 * ((steps : ℝ) + 1) * A.γ * (β / (1 - α)) *
        (lpNorm p μn fc ^ 2 + Msup ^ 2)) / ε ≤ (N : ℝ) := by
      rw [div_mul_eq_mul_div] at hN_mse
      simpa [p, μn, fc, mean_f] using hN_mse
    have h1 := (div_le_iff₀ hε).mp hN'
    linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ hN_pos]
  linarith

/-- **Simplified MSE Bound (`Theorem \ref{t:mainVar}`, `main.tex:339–353, 1579–1587`)**:
specializing `Theorem \ref{t:mainVar_complete}` to `p = 4` (`m = 2`) and `α = 1 / (2 γ^6)`.
Let `M ≥ M_k` and `0 < wStar ≤ w_{k,i}` for all `k, i`. If `t_k ≥ 2 C*_k γ^7` and
`N ≥ (steps + 1) * max ((32 γ M / (wStar ε)) * Msup²) (128 γ^{21/4} M^{7/4} / wStar²)`,
then `𝔼[(η_n^N(f) - μ_n(f))²] ≤ ε` whenever `|f(x) - μ_n(f)| ≤ Msup` pointwise. -/
theorem mse_etaN_le_simplified {E : Type*} [MeasurableSpace E] {steps N : ℕ} [NeZero N]
    (A : SoftMixtureSMCAssumptions (E := E) steps)
    {M : ℕ} (hM_ge : ∀ k, A.numComp k ≤ M)
    {wStar ε Msup : ℝ} (hwStar : 0 < wStar) (hε : 0 < ε) (hMsup_nn : 0 ≤ Msup)
    (hw_ge : ∀ k i, wStar ≤ A.w k i)
    (t : Fin (steps + 1) → ℝ)
    (ht : ∀ k, 2 * A.Cstar k * A.γ ^ 7 ≤ t k)
    {f : E → ℝ} (hf : IsBoundedMeasurable f)
    (hMsup : ∀ x, |f x - ∫ y, f y ∂(A.μ ⟨steps, Nat.lt_succ_self steps⟩)| ≤ Msup)
    (hN_mse : ((steps : ℝ) + 1) * ((32 * A.γ * (M : ℝ) / (wStar * ε)) * Msup ^ 2) ≤ (N : ℝ))
    (hN_stab : ((steps : ℝ) + 1) *
        (128 * A.γ ^ (21 / 4 : ℝ) * (M : ℝ) ^ (7 / 4 : ℝ) / wStar ^ 2) ≤ (N : ℝ)) :
    let P : Fin (steps + 1) → Kernel E E := A.kernelAt t
    have : ∀ k, IsMarkovKernel (P k) := A.isMarkovKernel_kernelAt fun k ↦
      le_trans (mul_nonneg (mul_nonneg zero_le_two (A.Cstar_pos k).le)
        (pow_nonneg (by linarith [A.γ_ge_one]) 7)) (ht k)
    ∫ ω, (etaN steps f ω - ∫ y, f y ∂(A.μ ⟨steps, Nat.lt_succ_self steps⟩)) ^ 2
      ∂(smcTrajectory (N := N) (A.μ 0) P A.gBar_nn (fun i ↦ (A.gBar_bm i).measurable)) ≤ ε := by
  have hγ1 : 1 ≤ A.γ := A.γ_ge_one
  have hγ_pos : 0 < A.γ := by linarith
  have hM_pos_nat : 0 < M := by
    have h0 : 0 < A.numComp 0 := by
      by_contra h0
      have heq : A.numComp 0 = 0 := Nat.eq_zero_of_not_pos h0
      have hsum := A.w_sum_one 0
      have : IsEmpty (Fin (A.numComp 0)) := by rw [heq]; infer_instance
      simp at hsum
    exact lt_of_lt_of_le h0 (hM_ge 0)
  have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_pos_nat
  have hwStar_le1 : wStar ≤ 1 := by
    have h0 : 0 < A.numComp 0 := by
      by_contra h0
      have heq : A.numComp 0 = 0 := Nat.eq_zero_of_not_pos h0
      have hsum := A.w_sum_one 0
      have : IsEmpty (Fin (A.numComp 0)) := by rw [heq]; infer_instance
      simp at hsum
    have hle := Finset.single_le_sum (f := A.w 0)
      (fun j _ ↦ (A.w_pos 0 j).le) (mem_univ (⟨0, h0⟩ : Fin (A.numComp 0)))
    rw [A.w_sum_one 0] at hle
    exact (hw_ge 0 ⟨0, h0⟩).trans hle
  let α : ℝ := 1 / (2 * A.γ ^ 6)
  let β : ℝ := 2 * (M : ℝ) / wStar
  have hα_pos : 0 < α := by dsimp only [α]; positivity
  have hβ1 : 1 ≤ β := by
    dsimp only [β]
    rw [one_le_div hwStar]; linarith
  have hα_lt : α * A.γ ^ (2 * (2 : ℝ) ^ 2 - 2) < 1 := by
    dsimp only [α]
    have h6 : (2 * (2 : ℝ) ^ 2 - 2 : ℝ) = (6 : ℕ) := by norm_num
    rw [h6, Real.rpow_natCast]
    have hne : A.γ ^ 6 ≠ 0 := by positivity
    have heq : 1 / (2 * A.γ ^ 6) * A.γ ^ 6 = 1 / 2 := by field_simp [hne]
    linarith
  have hβ_ge : ∀ k, 1 + ∑ i : Fin (A.numComp k), 1 / A.w k i ≤ β := fun k ↦ by
    have hsum_le : ∑ i : Fin (A.numComp k), 1 / A.w k i ≤ (M : ℝ) / wStar := by
      calc ∑ i : Fin (A.numComp k), 1 / A.w k i
          ≤ ∑ _i : Fin (A.numComp k), 1 / wStar :=
            Finset.sum_le_sum fun i _ ↦ one_div_le_one_div_of_le hwStar (hw_ge k i)
        _ = (A.numComp k : ℝ) * (1 / wStar) := by simp
        _ ≤ (M : ℝ) * (1 / wStar) :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hM_ge k)) (by positivity)
        _ = (M : ℝ) / wStar := by ring
    have h1_le : (1 : ℝ) ≤ (M : ℝ) / wStar := by
      rw [one_le_div hwStar]; linarith
    have hβ_eq : β = (M : ℝ) / wStar + (M : ℝ) / wStar := by dsimp only [β]; ring
    linarith
  have ht_comp : ∀ k, (A.Cstar k / 2) *
      max (A.γ / α) (Real.log (((2 : ℝ) ^ 2 - 1) / ((2 : ℝ) ^ 2 / 2 - 1))) ≤ t k := fun k ↦ by
    have hrat : A.γ / α = 2 * A.γ ^ 7 := by
      dsimp only [α]
      have hne : A.γ ^ 6 ≠ 0 := by positivity
      field_simp [hne]
    have hlog3_le : Real.log (((2 : ℝ) ^ 2 - 1) / ((2 : ℝ) ^ 2 / 2 - 1)) ≤ 2 * A.γ ^ 7 := by
      have heq3 : ((2 : ℝ) ^ 2 - 1) / ((2 : ℝ) ^ 2 / 2 - 1) = 3 := by norm_num
      rw [heq3]
      have hlog3 : Real.log 3 ≤ 2 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
        linarith
      have hγ7 : (1 : ℝ) ≤ A.γ ^ 7 := one_le_pow₀ hγ1
      linarith
    have hmax : max (A.γ / α) (Real.log (((2 : ℝ) ^ 2 - 1) / ((2 : ℝ) ^ 2 / 2 - 1))) ≤
        4 * A.γ ^ 7 := by
      rw [hrat]
      refine max_le (by linarith [pow_pos hγ_pos 7]) (by linarith [pow_pos hγ_pos 7])
    have h1 : (A.Cstar k / 2) *
        max (A.γ / α) (Real.log (((2 : ℝ) ^ 2 - 1) / ((2 : ℝ) ^ 2 / 2 - 1))) ≤
        2 * A.Cstar k * A.γ ^ 7 := by
      calc (A.Cstar k / 2) * _ ≤ (A.Cstar k / 2) * (4 * A.γ ^ 7) :=
            mul_le_mul_of_nonneg_left hmax (by linarith [A.Cstar_pos k])
        _ = 2 * A.Cstar k * A.γ ^ 7 := by ring
    exact h1.trans (ht k)
  -- Bound the two sample-size thresholds of `Theorem \ref{t:mainVar_complete}`:
  have h1mα_ge : (1 / 2 : ℝ) ≤ 1 - α := by
    have hγ6 : (1 : ℝ) ≤ A.γ ^ 6 := one_le_pow₀ hγ1
    have hα_le : α ≤ 1 / 2 := by
      dsimp only [α]; rw [div_le_iff₀ (by positivity)]; linarith
    linarith
  have hμn_prob : IsProbabilityMeasure (A.μ ⟨steps, Nat.lt_succ_self steps⟩) :=
    A.isProbabilityMeasure_μ _
  have hN_mse' : ((4 * ((steps : ℝ) + 1) * A.γ * (β / (1 - α))) / ε) *
      (lpNorm ((2 : ℝ) ^ 2) (A.μ ⟨steps, Nat.lt_succ_self steps⟩)
          (fun x ↦ f x - ∫ y, f y ∂(A.μ ⟨steps, Nat.lt_succ_self steps⟩)) ^ 2 + Msup ^ 2) ≤
      (N : ℝ) := by
    have hlp_le : lpNorm ((2 : ℝ) ^ 2) (A.μ ⟨steps, Nat.lt_succ_self steps⟩)
        (fun x ↦ f x - ∫ y, f y ∂(A.μ ⟨steps, Nat.lt_succ_self steps⟩)) ≤ Msup :=
      lpNorm_le_of_abs_le (by norm_num) _ (hf.sub (isBoundedMeasurable_const _)) hMsup_nn hMsup
    have hlp_sq : lpNorm ((2 : ℝ) ^ 2) (A.μ ⟨steps, Nat.lt_succ_self steps⟩)
        (fun x ↦ f x - ∫ y, f y ∂(A.μ ⟨steps, Nat.lt_succ_self steps⟩)) ^ 2 ≤ Msup ^ 2 :=
      pow_le_pow_left₀ (lpNorm_nonneg _ _ _) hlp_le 2
    have hβ_div : β / (1 - α) ≤ 4 * (M : ℝ) / wStar := by
      rw [div_le_iff₀ (by linarith)]
      have : β ≤ (4 * (M : ℝ) / wStar) * (1 / 2) := by dsimp only [β]; ring_nf; rfl
      exact this.trans (mul_le_mul_of_nonneg_left h1mα_ge (by positivity))
    have hstep1 : ((4 * ((steps : ℝ) + 1) * A.γ * (β / (1 - α))) / ε) *
        (lpNorm ((2 : ℝ) ^ 2) (A.μ ⟨steps, Nat.lt_succ_self steps⟩)
            (fun x ↦ f x - ∫ y, f y ∂(A.μ ⟨steps, Nat.lt_succ_self steps⟩)) ^ 2 + Msup ^ 2) ≤
        ((steps : ℝ) + 1) * ((32 * A.γ * (M : ℝ) / (wStar * ε)) * Msup ^ 2) := by
      have hcoef : (4 * ((steps : ℝ) + 1) * A.γ * (β / (1 - α))) / ε ≤
          (4 * ((steps : ℝ) + 1) * A.γ * (4 * (M : ℝ) / wStar)) / ε :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hβ_div (by positivity)) hε.le
      calc ((4 * ((steps : ℝ) + 1) * A.γ * (β / (1 - α))) / ε) * _
          ≤ ((4 * ((steps : ℝ) + 1) * A.γ * (4 * (M : ℝ) / wStar)) / ε) * (2 * Msup ^ 2) :=
            mul_le_mul hcoef (by linarith) (add_nonneg (sq_nonneg _) (sq_nonneg _)) (by positivity)
        _ = ((steps : ℝ) + 1) * ((32 * A.γ * (M : ℝ) / (wStar * ε)) * Msup ^ 2) := by
            field_simp [hwStar.ne', hε.ne']; ring
    exact hstep1.trans hN_mse
  have hN_stab' : 2 * ((steps : ℝ) + 1) * (3 + A.γ) *
      A.γ ^ ((2 * (2 : ℝ) ^ 2 - 1) / (2 : ℝ) ^ 2) *
      deltaRec α β A.γ (2 + 1) ^ 2 * (1 / wStar) ^ (1 / (2 : ℝ) ^ 2) ≤ (N : ℝ) := by
    have hδ3 := deltaRec_three_le hβ1 hγ1
    have hδ3_sq : deltaRec α β A.γ 3 ^ 2 ≤ (2 * β) ^ (7 / 4 : ℝ) * A.γ ^ (5 / 2 : ℝ) := by
      have hsq := pow_le_pow_left₀ (by
        have := one_le_deltaRec hα_pos.le hβ1 hγ1 (m := 3) (by
          dsimp only [α]
          have h6 : ((2 : ℝ) ^ 3 - 2 : ℝ) = (6 : ℕ) := by norm_num
          rw [h6, Real.rpow_natCast]
          have hne : A.γ ^ 6 ≠ 0 := by positivity
          have heq : 1 / (2 * A.γ ^ 6) * A.γ ^ 6 = 1 / 2 := by field_simp [hne]
          linarith)
        linarith) hδ3 2
      refine hsq.trans_eq ?_
      rw [mul_pow, ← Real.rpow_natCast ((2 * β) ^ (7 / 8 : ℝ)) 2,
        ← Real.rpow_natCast (A.γ ^ (5 / 4 : ℝ)) 2,
        ← Real.rpow_mul (by positivity), ← Real.rpow_mul hγ_pos.le, Nat.cast_ofNat]
      norm_num
    have h3γ : 3 + A.γ ≤ 4 * A.γ := by linarith
    have h2β_eq : (2 * β) ^ (7 / 4 : ℝ) =
        (4 : ℝ) ^ (7 / 4 : ℝ) * (M : ℝ) ^ (7 / 4 : ℝ) / wStar ^ (7 / 4 : ℝ) := by
      dsimp only [β]
      have h1 : 2 * (2 * (M : ℝ) / wStar) = (4 * (M : ℝ)) / wStar := by ring
      rw [h1, Real.div_rpow (by positivity) hwStar.le, Real.mul_rpow (by norm_num) (by positivity)]
    have h4_le : (4 : ℝ) ^ (7 / 4 : ℝ) ≤ 16 := by
      have h1 : (4 : ℝ) ^ (7 / 4 : ℝ) ≤ (4 : ℝ) ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      have h2 : (4 : ℝ) ^ (2 : ℝ) = 16 := by norm_num
      linarith
    have hexp_γ : A.γ * A.γ ^ (7 / 4 : ℝ) * A.γ ^ (5 / 2 : ℝ) = A.γ ^ (21 / 4 : ℝ) := by
      rw [mul_assoc, ← Real.rpow_add hγ_pos, ← Real.rpow_one_add' hγ_pos.le (by norm_num)]
      norm_num
    have hexp_w : (1 / wStar ^ (7 / 4 : ℝ)) * (1 / wStar) ^ (1 / 4 : ℝ) = 1 / wStar ^ 2 := by
      rw [one_div wStar, Real.inv_rpow hwStar.le, one_div, ← mul_inv,
        ← Real.rpow_add hwStar]
      norm_num
    have h22 : (2 * (2 : ℝ) ^ 2 - 1) / (2 : ℝ) ^ 2 = 7 / 4 := by norm_num
    have h14 : 1 / (2 : ℝ) ^ 2 = (1 / 4 : ℝ) := by norm_num
    rw [h22, h14]
    have hstep1 : 2 * ((steps : ℝ) + 1) * (3 + A.γ) * A.γ ^ (7 / 4 : ℝ) *
          deltaRec α β A.γ 3 ^ 2 * (1 / wStar) ^ (1 / 4 : ℝ) ≤
        ((steps : ℝ) + 1) *
          (128 * A.γ ^ (21 / 4 : ℝ) * (M : ℝ) ^ (7 / 4 : ℝ) / wStar ^ 2) := by
      calc 2 * ((steps : ℝ) + 1) * (3 + A.γ) * A.γ ^ (7 / 4 : ℝ) *
              deltaRec α β A.γ 3 ^ 2 * (1 / wStar) ^ (1 / 4 : ℝ)
          ≤ 2 * ((steps : ℝ) + 1) * (4 * A.γ) * A.γ ^ (7 / 4 : ℝ) *
              ((2 * β) ^ (7 / 4 : ℝ) * A.γ ^ (5 / 2 : ℝ)) * (1 / wStar) ^ (1 / 4 : ℝ) := by
            gcongr
        _ = 8 * ((steps : ℝ) + 1) * (A.γ * A.γ ^ (7 / 4 : ℝ) * A.γ ^ (5 / 2 : ℝ)) *
              ((4 : ℝ) ^ (7 / 4 : ℝ) * (M : ℝ) ^ (7 / 4 : ℝ)) *
              ((1 / wStar ^ (7 / 4 : ℝ)) * (1 / wStar) ^ (1 / 4 : ℝ)) := by
            rw [h2β_eq]; ring
        _ = 8 * ((steps : ℝ) + 1) * A.γ ^ (21 / 4 : ℝ) *
              ((4 : ℝ) ^ (7 / 4 : ℝ) * (M : ℝ) ^ (7 / 4 : ℝ)) * (1 / wStar ^ 2) := by
            rw [hexp_γ, hexp_w]
        _ ≤ 8 * ((steps : ℝ) + 1) * A.γ ^ (21 / 4 : ℝ) *
              (16 * (M : ℝ) ^ (7 / 4 : ℝ)) * (1 / wStar ^ 2) := by
            gcongr
        _ = ((steps : ℝ) + 1) *
              (128 * A.γ ^ (21 / 4 : ℝ) * (M : ℝ) ^ (7 / 4 : ℝ) / wStar ^ 2) := by ring
    exact hstep1.trans hN_stab
  exact mse_etaN_le_complete A (m := 2) le_rfl hα_pos hβ1 hwStar hε hα_lt hw_ge hβ_ge t ht_comp
    hf hMsup hN_mse' hN_stab'

/-- **High Probability Bound (`Corollary`, `main.tex:360–399`)**:
under the hypotheses of `Theorem \ref{t:mainVar}` with tolerance `δ ε²`, Markov/Chebyshev's
inequality yields `ℙ(|η_n^N(f) - μ_n(f)| ≤ ε) ≥ 1 - δ` (stated cleanly as
`1 - δ ≤ traj.real {ω | |η_n^N(f)(ω) - μ_n(f)| ≤ ε}`). -/
theorem prob_abs_etaN_sub_le {E : Type*} [MeasurableSpace E] {steps N : ℕ} [NeZero N]
    (A : SoftMixtureSMCAssumptions (E := E) steps)
    {M : ℕ} (hM_ge : ∀ k, A.numComp k ≤ M)
    {wStar ε δ Msup : ℝ} (hwStar : 0 < wStar) (hε : 0 < ε) (hδ : 0 < δ) (hMsup_nn : 0 ≤ Msup)
    (hw_ge : ∀ k i, wStar ≤ A.w k i)
    (t : Fin (steps + 1) → ℝ)
    (ht : ∀ k, 2 * A.Cstar k * A.γ ^ 7 ≤ t k)
    {f : E → ℝ} (hf : IsBoundedMeasurable f)
    (hMsup : ∀ x, |f x - ∫ y, f y ∂(A.μ ⟨steps, Nat.lt_succ_self steps⟩)| ≤ Msup)
    (hN_mse : ((steps : ℝ) + 1) *
        ((32 * A.γ * (M : ℝ) / (wStar * (δ * ε ^ 2))) * Msup ^ 2) ≤ (N : ℝ))
    (hN_stab : ((steps : ℝ) + 1) *
        (128 * A.γ ^ (21 / 4 : ℝ) * (M : ℝ) ^ (7 / 4 : ℝ) / wStar ^ 2) ≤ (N : ℝ)) :
    let P : Fin (steps + 1) → Kernel E E := A.kernelAt t
    have : ∀ k, IsMarkovKernel (P k) := A.isMarkovKernel_kernelAt fun k ↦
      le_trans (mul_nonneg (mul_nonneg zero_le_two (A.Cstar_pos k).le)
        (pow_nonneg (by linarith [A.γ_ge_one]) 7)) (ht k)
    let traj := smcTrajectory (N := N) (A.μ 0) P A.gBar_nn (fun i ↦ (A.gBar_bm i).measurable)
    1 - δ ≤
      traj.real {ω | |etaN steps f ω - ∫ y, f y ∂(A.μ ⟨steps, Nat.lt_succ_self steps⟩)| ≤ ε} := by
  have ht_nn : ∀ k, 0 ≤ t k := fun k ↦
    le_trans (mul_nonneg (mul_nonneg zero_le_two (A.Cstar_pos k).le)
      (pow_nonneg (by linarith [A.γ_ge_one]) 7)) (ht k)
  let P : Fin (steps + 1) → Kernel E E := A.kernelAt t
  have : ∀ k, IsProbabilityMeasure (A.μ k) := A.isProbabilityMeasure_μ
  have : ∀ k, IsMarkovKernel (P k) := A.isMarkovKernel_kernelAt ht_nn
  let traj := smcTrajectory (N := N) (A.μ 0) P A.gBar_nn (fun i ↦ (A.gBar_bm i).measurable)
  let m : ℝ := ∫ y, f y ∂(A.μ ⟨steps, Nat.lt_succ_self steps⟩)
  have hmse : ∫ ω, (etaN steps f ω - m) ^ 2 ∂traj ≤ δ * ε ^ 2 :=
    mse_etaN_le_simplified A hM_ge hwStar (mul_pos hδ (sq_pos_of_pos hε)) hMsup_nn hw_ge t ht hf
      hMsup hN_mse hN_stab
  let S : Set (ℕ → Fin N → E) := {ω | |etaN steps f ω - m| ≤ ε}
  have hbm_diff : IsBoundedMeasurable (fun ω ↦ etaN steps f ω - m) :=
    (isBoundedMeasurable_etaN (N := N) steps hf).sub (isBoundedMeasurable_const m)
  have hS_meas : MeasurableSet S :=
    measurableSet_le (continuous_abs.measurable.comp hbm_diff.measurable) measurable_const
  -- Markov's inequality on `Sᶜ = {ω | ε < |η_n^N(f)(ω) - m|}`:
  have hmarkov : ε ^ 2 * traj.real Sᶜ ≤ ∫ ω, (etaN steps f ω - m) ^ 2 ∂traj := by
    have hpt : ∀ ω, Sᶜ.indicator (fun _ ↦ ε ^ 2) ω ≤ (etaN steps f ω - m) ^ 2 := fun ω ↦ by
      by_cases hω : ω ∈ Sᶜ
      · rw [Set.indicator_of_mem hω]
        have hgt : ε < |etaN steps f ω - m| := lt_of_not_ge hω
        rw [← sq_abs (etaN steps f ω - m)]
        exact pow_le_pow_left₀ hε.le hgt.le 2
      · rw [Set.indicator_of_notMem hω]
        exact sq_nonneg _
    have hind_int : Integrable (Sᶜ.indicator (fun _ ↦ ε ^ 2)) traj :=
      (integrable_const (ε ^ 2)).indicator hS_meas.compl
    have hint := integral_mono hind_int (hbm_diff.pow 2).integrable_finite hpt
    rw [integral_indicator hS_meas.compl, integral_const, smul_eq_mul,
      Measure.real_def, Measure.restrict_apply_univ, mul_comm] at hint
    exact hint
  have hcompl_le : traj.real Sᶜ ≤ δ := by
    have h1 : ε ^ 2 * traj.real Sᶜ ≤ ε ^ 2 * δ := by linarith
    exact le_of_mul_le_mul_left h1 (sq_pos_of_pos hε)
  have hsum_one : traj.real S + traj.real Sᶜ = 1 := by
    rw [Measure.real_def, Measure.real_def,
      ← ENNReal.toReal_add (measure_ne_top traj S) (measure_ne_top traj Sᶜ),
      measure_add_measure_compl hS_meas, measure_univ, ENNReal.toReal_one]
  linarith

/-- Marginal law `\hat μ_n` of a single output particle (particle `0`) at step `steps` under the
SMC particle trajectory `smcTrajectory`. By particle exchangeability at step `steps`, every
particle `i : Fin N` has the exact same marginal distribution. -/
def smcMarginal {E : Type*} [MeasurableSpace E] {steps N : ℕ} [NeZero N]
    (μ₀ : Measure E) (P : Fin (steps + 1) → Kernel E E) [∀ k, IsMarkovKernel (P k)]
    {gBar : Fin steps → E → ℝ} (hg_nn : ∀ j x, 0 ≤ gBar j x) (hg_meas : ∀ j, Measurable (gBar j)) :
    Measure E :=
  (smcTrajectory (N := N) μ₀ P hg_nn hg_meas).map (fun ω ↦ ω steps (0 : Fin N))

lemma smcMarginal_congr {E : Type*} [MeasurableSpace E] {steps N : ℕ} [NeZero N]
    {μ₀ μ₀' : Measure E} (hμ : μ₀ = μ₀')
    {P P' : Fin (steps + 1) → Kernel E E}
    [hP : ∀ k, IsMarkovKernel (P k)] [hP' : ∀ k, IsMarkovKernel (P' k)]
    (hPP' : P = P')
    {gBar : Fin steps → E → ℝ} (hg_nn hg_nn' : ∀ j x, 0 ≤ gBar j x)
    (hg_meas hg_meas' : ∀ j, Measurable (gBar j)) :
    @smcMarginal E _ steps N _ μ₀ P hP gBar hg_nn hg_meas =
      @smcMarginal E _ steps N _ μ₀' P' hP' gBar hg_nn' hg_meas' := by
  subst hμ; subst hPP'; congr

lemma isProbabilityMeasure_smcMarginal {E : Type*} [MeasurableSpace E] {steps N : ℕ} [NeZero N]
    (μ₀ : Measure E) [IsProbabilityMeasure μ₀] (P : Fin (steps + 1) → Kernel E E)
    [∀ k, IsMarkovKernel (P k)] {gBar : Fin steps → E → ℝ} (hg_nn : ∀ j x, 0 ≤ gBar j x)
    (hg_meas : ∀ j, Measurable (gBar j)) :
    IsProbabilityMeasure (smcMarginal (N := N) μ₀ P hg_nn hg_meas) := by
  have hm : Measurable (fun ω : ℕ → Fin N → E ↦ ω steps (0 : Fin N)) :=
    (measurable_pi_apply (0 : Fin N)).comp (measurable_pi_apply steps)
  exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance

/-- Exchangeability of particle coordinates at step `steps`: for any `i : Fin N` and bounded
measurable `f`, `𝔼[f(ω steps i)] = 𝔼[f(ω steps 0)]` and hence
`𝔼[η_steps^N(f)] = ∫ f ∂(smcMarginal)`. -/
lemma integral_etaN_eq_integral_smcMarginal {E : Type*} [MeasurableSpace E] {steps N : ℕ}
    [NeZero N] (μ₀ : Measure E) [IsProbabilityMeasure μ₀]
    (P : Fin (steps + 1) → Kernel E E) [∀ k, IsMarkovKernel (P k)]
    {gBar : Fin steps → E → ℝ} (hg_nn : ∀ j x, 0 ≤ gBar j x) (hg_meas : ∀ j, Measurable (gBar j))
    {f : E → ℝ} (hf : IsBoundedMeasurable f) :
    ∫ ω, etaN steps f ω ∂(smcTrajectory (N := N) μ₀ P hg_nn hg_meas) =
      ∫ x, f x ∂(smcMarginal (N := N) μ₀ P hg_nn hg_meas) := by
  let traj := smcTrajectory (N := N) μ₀ P hg_nn hg_meas
  have htraj_eq : traj = kellererTrajectoryMeasure (Measure.pi (fun _ : Fin N ↦ μ₀))
      (smcStepSeq (N := N) P hg_nn hg_meas) :=
    smcTrajectory_def (N := N) μ₀ P hg_nn hg_meas
  have heval_meas : ∀ i : Fin N, Measurable (fun ω : ℕ → Fin N → E ↦ ω steps i) := fun i ↦
    (measurable_pi_apply i).comp (measurable_pi_apply steps)
  have hexch : ∀ i : Fin N,
      ∫ ω, f (ω steps i) ∂traj = ∫ ω, f (ω steps (0 : Fin N)) ∂traj := by
    intro i
    cases steps with
    | zero =>
      have h0 : ∀ j : Fin N, ∫ ω, f (ω 0 j) ∂traj = ∫ x, f x ∂μ₀ := fun j ↦ by
        have hmap0 : traj.map (fun ω : ℕ → Fin N → E ↦ ω 0) = Measure.pi (fun _ : Fin N ↦ μ₀) := by
          rw [htraj_eq]
          exact map_eval_zero_kellererTrajectoryMeasure (Measure.pi (fun _ : Fin N ↦ μ₀))
            (smcStepSeq (N := N) P hg_nn hg_meas)
        have hcomp : traj.map (fun ω : ℕ → Fin N → E ↦ ω 0 j) = μ₀ := by
          have hfn : (fun ω : ℕ → Fin N → E ↦ ω 0 j) =
              (Function.eval j) ∘ (fun ω : ℕ → Fin N → E ↦ ω 0) := rfl
          rw [hfn, ← Measure.map_map (measurable_pi_apply j) (measurable_pi_apply 0), hmap0,
            (measurePreserving_eval (fun _ : Fin N ↦ μ₀) j).map_eq]
        rw [← integral_map (heval_meas j).aemeasurable hf.measurable.aestronglyMeasurable, hcomp]
      rw [h0 i, h0 0]
    | succ m =>
      have hstep_coord : ∀ j : Fin N, ∫ ω, f (ω (m + 1) j) ∂traj =
          ∫ ω, ∫ z, f z ∂(smcOneParticleMeasure (gBar ⟨m, Nat.lt_succ_self m⟩)
            (P ⟨m + 1, Nat.lt_succ_self (m + 1)⟩) (ω m)) ∂traj := fun j ↦ by
        have hG_bm : IsBoundedMeasurable (fun ξ : Fin N → E ↦ f (ξ j)) :=
          ⟨hf.measurable.comp (measurable_pi_apply j), by
            obtain ⟨M, hM⟩ := hf.exists_abs_le; exact ⟨M, fun ξ ↦ hM (ξ j)⟩⟩
        have hH_bm : IsBoundedMeasurable
            (fun p : (Finset.Iic m → Fin N → E) × (Fin N → E) ↦ f (p.2 j)) :=
          ⟨hG_bm.measurable.comp measurable_snd, by
            obtain ⟨M, hM⟩ := hf.exists_abs_le; exact ⟨M, fun p ↦ hM (p.2 j)⟩⟩
        have hstep1 : ∫ ω, f (ω (m + 1) j) ∂traj =
            ∫ p : (Finset.Iic m → Fin N → E) × (Fin N → E), f (p.2 j)
              ∂(traj.map (fun ω ↦ (Preorder.frestrictLe m ω, ω (m + 1)))) := by
          rw [integral_map ((Preorder.measurable_frestrictLe m).prodMk
            (measurable_pi_apply (m + 1))).aemeasurable hH_bm.measurable.aestronglyMeasurable]
        have hcomp := map_frestrictLe_kellererTrajectoryMeasure_compProd
          (Measure.pi (fun _ : Fin N ↦ μ₀)) (smcStepSeq (N := N) P hg_nn hg_meas) m
        have hstep2 : ∫ p : (Finset.Iic m → Fin N → E) × (Fin N → E), f (p.2 j)
            ∂(traj.map (fun ω ↦ (Preorder.frestrictLe m ω, ω (m + 1)))) =
            ∫ x : Finset.Iic m → Fin N → E,
              ∫ y, f (y j) ∂(smcStepSeq (N := N) P hg_nn hg_meas m
                (x ⟨m, Finset.mem_Iic.mpr le_rfl⟩)) ∂(traj.map (Preorder.frestrictLe m)) := by
          rw [htraj_eq, ← hcomp, Measure.integral_compProd]
          · refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
            dsimp only
            rw [markovHistoryKernel_apply]
          · rw [hcomp]; exact hH_bm.integrable_finite
        have hinner_bm : IsBoundedMeasurable (fun x : Finset.Iic m → Fin N → E ↦
            ∫ y, f (y j) ∂(smcStepSeq (N := N) P hg_nn hg_meas m
              (x ⟨m, Finset.mem_Iic.mpr le_rfl⟩))) := by
          refine ⟨(hG_bm.measurable.stronglyMeasurable.integral_kernel).measurable.comp
            (measurable_pi_apply (⟨m, Finset.mem_Iic.mpr le_rfl⟩ : Finset.Iic m)), ?_⟩
          obtain ⟨M, hM⟩ := hG_bm.exists_abs_le
          refine ⟨M, fun x ↦ ?_⟩
          simpa [markovStepOp_apply] using
            abs_markovStepOp_le (smcStepSeq (N := N) P hg_nn hg_meas m) hM _
        rw [hstep1, hstep2, integral_map (Preorder.measurable_frestrictLe m).aemeasurable
          hinner_bm.measurable.aestronglyMeasurable]
        refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
        dsimp only
        rw [smcStepSeq_of_lt P hg_nn hg_meas (Nat.lt_succ_self m)]
        exact integral_smcStepKernel_coord (hg_nn ⟨m, Nat.lt_succ_self m⟩)
          (hg_meas ⟨m, Nat.lt_succ_self m⟩) (P ⟨m + 1, Nat.lt_succ_self (m + 1)⟩) (ω m) j hf
      rw [hstep_coord i, hstep_coord 0]
  have hsum : ∫ ω, etaN steps f ω ∂traj = ∫ ω, f (ω steps (0 : Fin N)) ∂traj := by
    have hpt : (fun ω ↦ etaN steps f ω) = fun ω ↦ (1 / (N : ℝ)) * ∑ i : Fin N, f (ω steps i) := by
      ext ω; rw [etaN_def]; ring
    rw [hpt, integral_const_mul, integral_finsetSum Finset.univ]
    · simp_rw [hexch, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
      field_simp [hN_ne]
    · intro i _
      have hbm : IsBoundedMeasurable (fun ω : ℕ → Fin N → E ↦ f (ω steps i)) :=
        ⟨hf.measurable.comp (heval_meas i), by
          obtain ⟨M, hM⟩ := hf.exists_abs_le; exact ⟨M, fun ω ↦ hM (ω steps i)⟩⟩
      exact hbm.integrable_finite
  rw [hsum, smcMarginal,
    integral_map (heval_meas 0).aemeasurable hf.measurable.aestronglyMeasurable]

/-- **Total Variation Bound (`Corollary \ref{t:main}`, `main.tex:404–430`)**:
under `Assumption \ref{a}`, for `M ≥ M_k` and `0 < wStar ≤ w_{k,i}`, choosing
`t_k ≥ 2 C*_k γ^7` and
`N ≥ (steps + 1) * max (32 γ M / (wStar ε²)) (128 γ^{21/4} M^{7/4} / wStar²)`
yields `probTvDist (smcMarginal ...) μ_n ≤ ε` on the canonical total-variation metric
`ProbabilityTheory.probTvDist`. -/
theorem probTvDist_smcMarginal_le {E : Type*} [MeasurableSpace E] {steps N : ℕ} [NeZero N]
    (A : SoftMixtureSMCAssumptions (E := E) steps)
    {M : ℕ} (hM_ge : ∀ k, A.numComp k ≤ M)
    {wStar ε : ℝ} (hwStar : 0 < wStar) (hε : 0 < ε)
    (hw_ge : ∀ k i, wStar ≤ A.w k i)
    (t : Fin (steps + 1) → ℝ)
    (ht : ∀ k, 2 * A.Cstar k * A.γ ^ 7 ≤ t k)
    (hN_tv : ((steps : ℝ) + 1) * (32 * A.γ * (M : ℝ) / (wStar * ε ^ 2)) ≤ (N : ℝ))
    (hN_stab : ((steps : ℝ) + 1) *
        (128 * A.γ ^ (21 / 4 : ℝ) * (M : ℝ) ^ (7 / 4 : ℝ) / wStar ^ 2) ≤ (N : ℝ)) :
    let P : Fin (steps + 1) → Kernel E E := A.kernelAt t
    have : ∀ k, IsMarkovKernel (P k) := A.isMarkovKernel_kernelAt fun k ↦
      le_trans (mul_nonneg (mul_nonneg zero_le_two (A.Cstar_pos k).le)
        (pow_nonneg (by linarith [A.γ_ge_one]) 7)) (ht k)
    probTvDist (smcMarginal (N := N) (A.μ 0) P A.gBar_nn (fun i ↦ (A.gBar_bm i).measurable))
      (A.μ ⟨steps, Nat.lt_succ_self steps⟩) ≤ ε := by
  dsimp only
  have ht_nn : ∀ k, 0 ≤ t k := fun k ↦
    le_trans (mul_nonneg (mul_nonneg zero_le_two (A.Cstar_pos k).le)
      (pow_nonneg (by linarith [A.γ_ge_one]) 7)) (ht k)
  let P : Fin (steps + 1) → Kernel E E := A.kernelAt t
  have : ∀ k, IsProbabilityMeasure (A.μ k) := A.isProbabilityMeasure_μ
  have : ∀ k, IsMarkovKernel (P k) := A.isMarkovKernel_kernelAt ht_nn
  let μhat := smcMarginal (N := N) (A.μ 0) P A.gBar_nn (fun i ↦ (A.gBar_bm i).measurable)
  let μn := A.μ ⟨steps, Nat.lt_succ_self steps⟩
  let traj := smcTrajectory (N := N) (A.μ 0) P A.gBar_nn (fun i ↦ (A.gBar_bm i).measurable)
  have : IsProbabilityMeasure μhat :=
    isProbabilityMeasure_smcMarginal (N := N) (A.μ 0) P A.gBar_nn (fun i ↦ (A.gBar_bm i).measurable)
  change probTvDist μhat μn ≤ ε
  rw [probTvDist_eq_iSup_abs_measureReal_sub]
  refine ciSup_le fun S ↦ ?_
  by_cases hS : MeasurableSet S
  swap
  · simp [hS, hε.le]
  rw [ciSup_pos hS]
  let fS : E → ℝ := S.indicator (fun _ ↦ (1 : ℝ))
  have hfS_bm : IsBoundedMeasurable fS :=
    ⟨measurable_const.indicator hS, 1, fun x ↦ by
      dsimp only [fS]; by_cases hx : x ∈ S <;> simp [hx]⟩
  have hμn_S : ∫ x, fS x ∂μn = μn.real S := by
    dsimp only [fS]
    rw [integral_indicator hS, integral_const, smul_eq_mul, mul_one]
    simp [Measure.real_def]
  have hμhat_S : ∫ x, fS x ∂μhat = μhat.real S := by
    dsimp only [fS]
    rw [integral_indicator hS, integral_const, smul_eq_mul, mul_one]
    simp [Measure.real_def]
  have hMsup_S : ∀ x, |fS x - ∫ y, fS y ∂μn| ≤ 1 := fun x ↦ by
    rw [hμn_S, abs_le]
    have h01 : 0 ≤ μn.real S ∧ μn.real S ≤ 1 :=
      ⟨measureReal_nonneg, (measureReal_mono (Set.subset_univ S)).trans_eq probReal_univ⟩
    dsimp only [fS]
    by_cases hx : x ∈ S <;> simp [hx] <;> linarith
  have hmse : ∫ ω, (etaN steps fS ω - μn.real S) ^ 2 ∂traj ≤ ε ^ 2 := by
    have h1 := mse_etaN_le_simplified A hM_ge hwStar (sq_pos_of_pos hε) zero_le_one hw_ge t ht
      hfS_bm hMsup_S (by simpa [one_pow, mul_one] using hN_tv) hN_stab
    dsimp only at h1
    change ∫ ω, (etaN steps fS ω - ∫ y, fS y ∂μn) ^ 2 ∂traj ≤ ε ^ 2 at h1
    rwa [hμn_S] at h1
  -- Jensen / Cauchy-Schwarz: `|𝔼[η_n^N(1_S) - μ_n(S)]| ≤ √(𝔼[(η_n^N(1_S) - μ_n(S))²]) ≤ ε`.
  have hdiff_eq : μhat.real S - μn.real S = ∫ ω, (etaN steps fS ω - μn.real S) ∂traj := by
    rw [integral_sub (isBoundedMeasurable_etaN (N := N) steps hfS_bm).integrable_finite
      (integrable_const (μn.real S)), integral_const, probReal_univ, one_smul,
      integral_etaN_eq_integral_smcMarginal (A.μ 0) P A.gBar_nn _ hfS_bm, hμhat_S]
  have hcs : |∫ ω, (etaN steps fS ω - μn.real S) ∂traj| ≤
      Real.sqrt (∫ ω, (etaN steps fS ω - μn.real S) ^ 2 ∂traj) := by
    have hbm_d : IsBoundedMeasurable (fun ω ↦ etaN steps fS ω - μn.real S) :=
      (isBoundedMeasurable_etaN (N := N) steps hfS_bm).sub (isBoundedMeasurable_const _)
    have h1 := abs_integral_mul_le_sqrt_mul_sqrt traj hbm_d (isBoundedMeasurable_const (1 : ℝ))
    simp only [mul_one, one_pow, integral_const, probReal_univ, one_smul, Real.sqrt_one] at h1
    exact h1
  calc |μhat.real S - μn.real S|
      = |∫ ω, (etaN steps fS ω - μn.real S) ∂traj| := by rw [hdiff_eq]
    _ ≤ Real.sqrt (∫ ω, (etaN steps fS ω - μn.real S) ^ 2 ∂traj) := hcs
    _ ≤ Real.sqrt (ε ^ 2) := Real.sqrt_le_sqrt hmse
    _ = ε := Real.sqrt_sq hε.le

end MainTheorems

end Papers.arxiv_2405_19553
