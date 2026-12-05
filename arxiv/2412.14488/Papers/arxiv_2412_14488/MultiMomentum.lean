module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chuan He, "A stochastic first-order method
   with multi-extrapolated momentum for highly smooth unconstrained optimization",
   arXiv:2412.14488, https://arxiv.org/abs/2412.14488. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticApproximation.RandomizedStopping
public import PaperLib.Probability.StochasticApproximation.VarianceReduction
public import Papers.arxiv_2412_14488.Algorithm
public import Papers.arxiv_2412_14488.Schedules

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Probability.ConditionalExpectation

/-!
# Multi-Extrapolated Momentum Convergence and Complexity Rates (`p ≥ 2`)

This module formalizes Section 3.2 and Section 5.3 (`lem:pth-rec`, `thm:pth-conv`, `cor:rate-p`)
of `arXiv:2412.14488` for the multi-extrapolated momentum algorithm (`sfomX`, `sfomM`, `sfomZ`)
with `q = p - 1` extrapolations under `p`-th order smoothness (`p ≥ 2`):

- Conditional and expected estimation-error recurrences (`recP_condExp_sq_le`,
  `integral_recP_sq_le`, corresponding to `lem:pth-rec` and `rec:pth-m`).
- Potential function `potP` (`def:pth-Pk`) and its conditional and expected one-step descent
  (`potP_condExp_descent`, `potP_integral_descent`, corresponding to `thm:pth-conv` and
  `pth-stat-upbd`).
- Complexity constant `ratePConst` (`M-p`), average expected gradient norm rate
  (`rateP_avg_grad_norm_le`), randomized-stopping rates (`rateP_prod_uniform_le`,
  `rateP_stopping_le`), and explicit iteration complexity bound (`rateP_complexity_le`,
  corresponding to `cor:rate-p` and `expect-kappa-p`).

## Main declarations

- `Papers.«arxiv-2412.14488».recP_condExp_sq_le`
- `Papers.«arxiv-2412.14488».integral_recP_sq_le`
- `Papers.«arxiv-2412.14488».potP`, `Papers.«arxiv-2412.14488».potP_def`,
  `Papers.«arxiv-2412.14488».potP_apply`
- `Papers.«arxiv-2412.14488».potP_condExp_descent`
- `Papers.«arxiv-2412.14488».potP_integral_descent`
- `Papers.«arxiv-2412.14488».ratePConst`, `Papers.«arxiv-2412.14488».ratePConst_def`
- `Papers.«arxiv-2412.14488».rateP_avg_grad_norm_le`
- `Papers.«arxiv-2412.14488».rateP_prod_uniform_le`
- `Papers.«arxiv-2412.14488».rateP_stopping_le`
- `Papers.«arxiv-2412.14488».rateP_complexity_le`
- `Papers.«arxiv-2412.14488».rateP_prod_complexity_le`

## Source correspondence

- `\label{lem:pth-rec}` (`\label{rec:pth-m}`): `recP_condExp_sq_le`, `integral_recP_sq_le`.
- `\label{thm:pth-conv}` (`\label{def:pth-Pk}`, `\label{pth-stat-upbd}`): `potP`,
  `potP_condExp_descent`, `potP_integral_descent`.
- `\label{cor:rate-p}` (`\label{M-p}`, `\label{upbd-expec-gradfs-p}`,
  `\label{upbd-expec-kappa-gradfs-p}`, `\label{expect-kappa-p}`): `ratePConst`,
  `rateP_avg_grad_norm_le`, `rateP_prod_uniform_le`, `rateP_stopping_le`,
  `rateP_complexity_le`, `rateP_prod_complexity_le`.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2412_14488

/-! ### Section 1: Conditional Error Recurrence (`lem:pth-rec`) -/

section EstimationRecurrence

private lemma iteratedGrad_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (f : E → ℝ) {r : ℕ} (hr : 1 ≤ r) (x : E) (c : ℝ) (h : E) :
    iteratedGrad f r x (c • h) = c ^ (r - 1) • iteratedGrad f r x h := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hr)
  rw [Nat.succ_sub_one]
  apply ext_inner_right ℝ
  intro u
  rw [inner_smul_left, RCLike.conj_to_real, inner_iteratedGrad f (Nat.succ_pos m),
    inner_iteratedGrad f (Nat.succ_pos m)]
  let d : Fin (m + 1) → ℝ := Function.update (fun _ : Fin (m + 1) ↦ c) ⟨0, Nat.succ_pos m⟩ 1
  have hupd : Function.update (fun _ : Fin (m + 1) ↦ c • h) ⟨0, Nat.succ_pos m⟩ u =
      fun i ↦ d i • Function.update (fun _ : Fin (m + 1) ↦ h) ⟨0, Nat.succ_pos m⟩ u i := by
    ext i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp [d]
    · simp [d, Fin.succ_ne_zero]
  have hprod : ∏ i : Fin (m + 1), d i = c ^ m := by
    rw [Fin.prod_univ_succ]
    have h0 : d 0 = 1 := Function.update_self _ _ _
    have hrest : ∀ j : Fin m, d j.succ = c := fun j ↦
      Function.update_of_ne (Fin.succ_ne_zero j) 1 _
    simp [h0, hrest]
  rw [hupd, (iteratedFDeriv ℝ (m + 1) f x).map_smul_univ, smul_eq_mul, hprod]

private noncomputable def tremMap {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (f : E → ℝ) (gradf : E → E) (p : ℕ) (q : E × E) : E :=
  gradf q.2 - ∑ r ∈ Finset.Icc 1 p,
    (1 / (((r - 1).factorial : ℕ) : ℝ)) • iteratedGrad f r q.1 (q.2 - q.1)

private lemma continuous_tremMap {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f : E → ℝ} {gradf : E → E} {L_1 : ℝ} {p : ℕ}
    (hf1 : TauCeti.HasLipschitzGrad L_1 f gradf) (hcdp : ContDiff ℝ p f) :
    Continuous (tremMap f gradf p) := by
  refine (hf1.continuous_grad.comp continuous_snd).sub ?_
  have hterm : ∀ r ∈ Finset.Icc 1 p, Continuous (fun q : E × E ↦
      (1 / (((r - 1).factorial : ℕ) : ℝ)) • iteratedGrad f r q.1 (q.2 - q.1)) := by
    intro r hr
    have hr_mem := Finset.mem_Icc.mp hr
    have hcr : ContDiff ℝ r f := hcdp.of_le (by exact_mod_cast hr_mem.2)
    exact Continuous.const_smul ((continuous_iteratedGrad hr_mem.1 hcr).comp
      (continuous_fst.prodMk (continuous_snd.sub continuous_fst))) _
  have hsum : ∀ s : Finset ℕ, (∀ r ∈ s, r ∈ Finset.Icc 1 p) →
      Continuous (fun q : E × E ↦ ∑ r ∈ s,
        (1 / (((r - 1).factorial : ℕ) : ℝ)) • iteratedGrad f r q.1 (q.2 - q.1)) := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simp only [Finset.sum_empty]; exact continuous_const
    | @insert a s ha ih =>
      intro hs
      have h1 := hterm a (hs a (Finset.mem_insert_self a s))
      have h2 := ih fun r hr ↦ hs r (Finset.mem_insert_of_mem hr)
      simpa only [Finset.sum_insert ha] using h1.fun_add h2
  exact hsum (Finset.Icc 1 p) fun _ hr ↦ hr

private lemma condExp_finset_sum_ae_vec {Ω E : Type*} {m m₀ : MeasurableSpace Ω}
    {μ : Measure Ω} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {ι : Type*} (s : Finset ι) {f : ι → Ω → E} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    μ[fun ω ↦ ∑ i ∈ s, f i ω | m] =ᵐ[μ] fun ω ↦ ∑ i ∈ s, μ[f i | m] ω := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hf_a : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    have hf_s : ∀ i ∈ s, Integrable (f i) μ := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum_int : Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ :=
      integrable_finsetSum s hf_s
    have hfun : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = f a + fun ω ↦ ∑ i ∈ s, f i ω := by
      ext ω; simp [Finset.sum_insert ha]
    have hadd := condExp_add hf_a hsum_int m
    filter_upwards [hadd, ih hf_s] with ω h1 h2
    rw [hfun, Finset.sum_insert ha]
    simpa [Pi.add_apply, h2] using h1

private lemma norm_add_sq_le_one_add_mul {E : Type*} [NormedAddCommGroup E]
    {a : ℝ} (ha : 0 < a) (u v : E) :
    ‖u + v‖ ^ 2 ≤ (1 + a) * ‖u‖ ^ 2 + (1 + a⁻¹) * ‖v‖ ^ 2 := by
  have htri : ‖u + v‖ ^ 2 ≤ (‖u‖ + ‖v‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u v) 2
  have hsq : 0 ≤ (a * ‖u‖ - ‖v‖) ^ 2 := sq_nonneg _
  have hcross : 2 * (a * ‖u‖) * ‖v‖ ≤ a ^ 2 * ‖u‖ ^ 2 + ‖v‖ ^ 2 := by linarith
  have hcross' : 2 * ‖u‖ * ‖v‖ ≤ a * ‖u‖ ^ 2 + a⁻¹ * ‖v‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hcross (inv_nonneg.mpr ha.le)
    have h1 : a⁻¹ * (2 * (a * ‖u‖) * ‖v‖) = 2 * ‖u‖ * ‖v‖ := by field_simp [ha.ne']
    have h2 : a⁻¹ * (a ^ 2 * ‖u‖ ^ 2 + ‖v‖ ^ 2) = a * ‖u‖ ^ 2 + a⁻¹ * ‖v‖ ^ 2 := by
      field_simp [ha.ne']
    linarith
  linarith [show (‖u‖ + ‖v‖) ^ 2 = ‖u‖ ^ 2 + 2 * ‖u‖ * ‖v‖ + ‖v‖ ^ 2 by ring]

private noncomputable def recPDet {E Ω Ξ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (f : E → ℝ) (gradf : E → E) (p : ℕ) (G : E → Ξ → E) (x0 : E)
    (η : ℕ → ℝ) (γ θ : ℕ → Fin (p - 1) → ℝ) (ξ : ℕ → Ω → Ξ) (k : ℕ) (ω : Ω) : E :=
  (1 - ∑ t : Fin (p - 1), θ k t) •
      (sfomM G x0 (p - 1) η γ θ ξ k ω - gradf (sfomX G x0 (p - 1) η γ θ ξ k ω)) -
    tremMap f gradf p
      (sfomX G x0 (p - 1) η γ θ ξ k ω, sfomX G x0 (p - 1) η γ θ ξ (k + 1) ω) +
    ∑ t : Fin (p - 1), θ k t • tremMap f gradf p
      (sfomX G x0 (p - 1) η γ θ ξ k ω, sfomZ G x0 (p - 1) η γ θ ξ (k + 1) t ω)

private noncomputable def recPNoise {E Ω Ξ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (gradf : E → E) (p : ℕ) (G : E → Ξ → E) (x0 : E) (η : ℕ → ℝ)
    (γ θ : ℕ → Fin (p - 1) → ℝ) (ξ : ℕ → Ω → Ξ) (k : ℕ) (ω : Ω) : E :=
  ∑ t : Fin (p - 1), θ k t •
    (G (sfomZ G x0 (p - 1) η γ θ ξ (k + 1) t ω) (ξ (k + 1) ω) -
      gradf (sfomZ G x0 (p - 1) η γ θ ξ (k + 1) t ω))

private lemma recP_decomp_ae_eq {E Ω Ξ : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace Ω] {f : E → ℝ} {gradf : E → E} {L_1 : ℝ} {p : ℕ} (hp : 2 ≤ p)
    (hf1 : TauCeti.HasLipschitzGrad L_1 f gradf) (G : E → Ξ → E) (x0 : E) (η : ℕ → ℝ)
    {γ : ℕ → Fin (p - 1) → ℝ} (hγ : ∀ k t, 0 < γ k t) {θ : ℕ → Fin (p - 1) → ℝ}
    (hθ_lss : ∀ k (s : Fin (p - 1)), ∑ t : Fin (p - 1), θ k t / (γ k t) ^ ((s : ℕ) + 1) = 1)
    (ξ : ℕ → Ω → Ξ) (μ : Measure Ω) (k : ℕ) :
    (fun ω ↦ sfomM G x0 (p - 1) η γ θ ξ (k + 1) ω -
        gradf (sfomX G x0 (p - 1) η γ θ ξ (k + 1) ω)) =ᵐ[μ]
      recPDet f gradf p G x0 η γ θ ξ k + recPNoise gradf p G x0 η γ θ ξ k :=
  Eventually.of_forall fun ω ↦ by
    let q : ℕ := p - 1
    let xk : E := sfomX G x0 q η γ θ ξ k ω
    let xk1 : E := sfomX G x0 q η γ θ ξ (k + 1) ω
    let mk : E := sfomM G x0 q η γ θ ξ k ω
    let mk1 : E := sfomM G x0 q η γ θ ξ (k + 1) ω
    let zk1 : Fin q → E := fun t ↦ sfomZ G x0 q η γ θ ξ (k + 1) t ω
    let S : ℝ := ∑ t : Fin q, θ k t
    have hsplit_sum : ∀ x y : E,
        ∑ r ∈ Finset.Icc 1 p, (1 / (((r - 1).factorial : ℕ) : ℝ)) • iteratedGrad f r x (y - x) =
          gradf x + ∑ r ∈ Finset.Icc 2 p,
            (1 / (((r - 1).factorial : ℕ) : ℝ)) • iteratedGrad f r x (y - x) := by
      intro x y
      have hIcc : Finset.Icc 1 p = insert 1 (Finset.Icc 2 p) := by
        ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), Nat.sub_self, Nat.factorial_zero, Nat.cast_one,
        div_one, one_smul, iteratedGrad_one_eq (hf1.hasFDerivAt x)]
    have hTrem_sum : ∑ t : Fin q, θ k t • tremMap f gradf p (xk, zk1 t) =
        ∑ t : Fin q, θ k t • (gradf (zk1 t) - gradf xk) - ∑ r ∈ Finset.Icc 2 p,
          (1 / (((r - 1).factorial : ℕ) : ℝ)) • iteratedGrad f r xk (xk1 - xk) := by
      have hterm : ∀ t : Fin q, θ k t • tremMap f gradf p (xk, zk1 t) =
          θ k t • (gradf (zk1 t) - gradf xk) - ∑ r ∈ Finset.Icc 2 p,
            (θ k t / ((γ k t) ^ (r - 1) * (((r - 1).factorial : ℕ) : ℝ))) •
              iteratedGrad f r xk (xk1 - xk) := by
        intro t
        have hzx : zk1 t - xk = (γ k t)⁻¹ • (xk1 - xk) := sfomZ_succ_sub_eq k (hγ k t).ne' ω
        dsimp only [tremMap]
        rw [hsplit_sum, hzx, sub_add_eq_sub_sub, smul_sub, Finset.smul_sum]
        congr 1
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        have hr1 : 1 ≤ r := by have := (Finset.mem_Icc.mp hr).1; omega
        rw [iteratedGrad_smul f hr1 xk (γ k t)⁻¹ (xk1 - xk), smul_smul, smul_smul, inv_pow]
        congr 1; ring
      simp_rw [hterm, Finset.sum_sub_distrib]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [Finset.mem_Icc] at hr
      have hlss := hθ_lss k ⟨r - 2, by omega⟩
      rw [show (⟨r - 2, by omega⟩ : Fin (p - 1)).val + 1 = r - 1 by dsimp; omega] at hlss
      rw [← Finset.sum_smul]
      congr 1
      calc ∑ t : Fin q, θ k t / ((γ k t) ^ (r - 1) * (((r - 1).factorial : ℕ) : ℝ))
          = (∑ t : Fin q, θ k t / (γ k t) ^ (r - 1)) / (((r - 1).factorial : ℕ) : ℝ) := by
            rw [Finset.sum_div]; exact Finset.sum_congr rfl fun t _ ↦ by ring
        _ = 1 / (((r - 1).factorial : ℕ) : ℝ) := by rw [hlss]
    have hgrad_cancel : (1 - S) • (mk - gradf xk) - tremMap f gradf p (xk, xk1) +
        ∑ t : Fin q, θ k t • tremMap f gradf p (xk, zk1 t) =
        (1 - S) • mk - gradf xk1 + ∑ t : Fin q, θ k t • gradf (zk1 t) := by
      rw [hTrem_sum]
      dsimp only [tremMap]
      rw [hsplit_sum, show ∑ t : Fin q, θ k t • (gradf (zk1 t) - gradf xk) =
        ∑ t : Fin q, θ k t • gradf (zk1 t) - S • gradf xk by
          simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]; rfl, smul_sub]
      simp_rw [sub_smul, one_smul]; abel
    have hY_sum : ∑ t : Fin q, θ k t • gradf (zk1 t) + recPNoise gradf p G x0 η γ θ ξ k ω =
        ∑ t : Fin q, θ k t • G (zk1 t) (ξ (k + 1) ω) := by
      simp only [recPNoise, zk1, q, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun t _ ↦ by rw [← smul_add, add_sub_cancel]
    change mk1 - gradf xk1 =
      ((1 - S) • (mk - gradf xk) - tremMap f gradf p (xk, xk1) +
        ∑ t : Fin q, θ k t • tremMap f gradf p (xk, zk1 t)) +
      recPNoise gradf p G x0 η γ θ ξ k ω
    rw [hgrad_cancel, show (1 - S) • mk - gradf xk1 + ∑ t : Fin q, θ k t • gradf (zk1 t) +
        recPNoise gradf p G x0 η γ θ ξ k ω =
      (1 - S) • mk + (∑ t : Fin q, θ k t • gradf (zk1 t) +
        recPNoise gradf p G x0 η γ θ ξ k ω) - gradf xk1 by abel, hY_sum]
    dsimp only [mk1, q, S, zk1, mk]
    rw [sfomM_succ]

private lemma recP_noise_condExp {E Ω Ξ : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {f : E → ℝ} {gradf : E → E} {L_1 σ : ℝ} {p : ℕ} (hp : 2 ≤ p)
    (hf1 : TauCeti.HasLipschitzGrad L_1 f gradf)
    {G : E → Ξ → E} {ν : Measure Ξ} [IsProbabilityMeasure ν]
    (hG : IsUnbiasedBoundedVar G gradf ν σ) (hG_meas : Measurable (Function.uncurry G))
    (x0 : E) {η : ℕ → ℝ} (hη : ∀ k, 0 < η k) {γ : ℕ → Fin (p - 1) → ℝ} (hγ : ∀ k t, 0 < γ k t)
    (θ : ℕ → Fin (p - 1) → ℝ) {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ξ : ℕ → Ω → Ξ} (hξ_meas : ∀ k, Measurable (ξ k))
    (hξ_law : ∀ k, Measure.map (ξ k) μ = ν) (hξ_ind : iIndepFun ξ μ) (k : ℕ) :
    MemLp (recPNoise gradf p G x0 η γ θ ξ k) 2 μ ∧
      μ[recPNoise gradf p G x0 η γ θ ξ k | sfomFiltration ξ hξ_meas k] =ᵐ[μ] 0 ∧
      μ[fun ω ↦ ‖recPNoise gradf p G x0 η γ θ ξ k ω‖ ^ 2 | sfomFiltration ξ hξ_meas k] ≤ᵐ[μ]
        fun _ ↦ ((p : ℝ) - 1) * σ ^ 2 * ∑ t : Fin (p - 1), (θ k t) ^ 2 := by
  let zk1 : Fin (p - 1) → Ω → E := sfomZ G x0 (p - 1) η γ θ ξ (k + 1)
  have hm_le := (sfomFiltration ξ hξ_meas).le k
  have hz1_meas : ∀ t : Fin (p - 1), Measurable[sfomFiltration ξ hξ_meas k] (zk1 t) :=
    measurable_sfomZ_succ hG_meas x0 (p - 1) η γ θ hξ_meas k
  have hgrad_meas : Measurable gradf := hf1.continuous_grad.measurable
  have hG_int2 : ∀ x, Integrable (fun s ↦ ‖G x s - gradf x‖ ^ 2) ν := fun x ↦
    ((hG.memLp x).sub (memLp_const (gradf x))).integrable_norm_pow (by norm_num)
  have hgradZ_memLp : ∀ t : Fin (p - 1), MemLp (fun ω ↦ gradf (zk1 t ω)) 2 μ := fun t ↦
    memLp_gradf_sfomZ_succ hf1 G hG_meas x0 (p - 1) hη hγ θ hξ_meas k t
  have hY_term_L2 : ∀ t : Fin (p - 1),
      MemLp (fun ω ↦ θ k t • (G (zk1 t ω) (ξ (k + 1) ω) - gradf (zk1 t ω))) 2 μ := fun t ↦
    ((memLp_comp_indep hm_le (hz1_meas t) (hξ_meas (k + 1)) (hξ_law (k + 1))
      (indep_sfomFiltration_next hξ_meas hξ_ind k) hG_meas hG.variance_le hgrad_meas hG_int2
      (hgradZ_memLp t)).sub (hgradZ_memLp t)).const_smul (θ k t)
  have hY_L2 : MemLp (recPNoise gradf p G x0 η γ θ ξ k) 2 μ :=
    memLp_finsetSum Finset.univ fun t _ ↦ hY_term_L2 t
  have hY_zero : μ[recPNoise gradf p G x0 η γ θ ξ k | sfomFiltration ξ hξ_meas k] =ᵐ[μ] 0 := by
    have hsum := condExp_finset_sum_ae_vec (m := sfomFiltration ξ hξ_meas k) (μ := μ)
      Finset.univ (fun t _ ↦ (hY_term_L2 t).integrable one_le_two)
    have hterm_zero : ∀ t : Fin (p - 1),
        μ[fun ω ↦ θ k t • (G (zk1 t ω) (ξ (k + 1) ω) - gradf (zk1 t ω)) |
          sfomFiltration ξ hξ_meas k] =ᵐ[μ] 0 := fun t ↦ by
      have hsm := condExp_smul (μ := μ) (θ k t)
        (fun ω ↦ G (zk1 t ω) (ξ (k + 1) ω) - gradf (zk1 t ω)) (sfomFiltration ξ hξ_meas k)
      have hce := condExp_oracle_sub_grad_ae_eq hG hG_meas hgrad_meas hξ_meas hξ_law hξ_ind
        (hz1_meas t) (hgradZ_memLp t)
      rw [show (fun ω ↦ θ k t • (G (zk1 t ω) (ξ (k + 1) ω) - gradf (zk1 t ω))) =
        θ k t • (fun ω ↦ G (zk1 t ω) (ξ (k + 1) ω) - gradf (zk1 t ω)) by ext ω; rfl]
      filter_upwards [hsm, hce] with ω h1 h2
      rw [h1, Pi.smul_apply, h2, Pi.zero_apply, smul_zero]
    filter_upwards [hsum, ae_all_iff.mpr hterm_zero] with ω hs ha
    change μ[fun ω ↦ ∑ t : Fin (p - 1), θ k t •
      (G (zk1 t ω) (ξ (k + 1) ω) - gradf (zk1 t ω)) | sfomFiltration ξ hξ_meas k] ω = 0
    rw [hs]
    exact Finset.sum_eq_zero fun t _ ↦ ha t
  have hY_var : μ[fun ω ↦ ‖recPNoise gradf p G x0 η γ θ ξ k ω‖ ^ 2 |
      sfomFiltration ξ hξ_meas k] ≤ᵐ[μ]
      fun _ ↦ ((p : ℝ) - 1) * σ ^ 2 * ∑ t : Fin (p - 1), (θ k t) ^ 2 := by
    have hq_cast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hle := condExp_weighted_oracle_noise_sq_ae_le hG hG_meas hgrad_meas hξ_meas hξ_law hξ_ind
      zk1 hz1_meas hgradZ_memLp (θ k)
    rwa [hq_cast] at hle
  exact ⟨hY_L2, hY_zero, hY_var⟩

private lemma recP_det_sq_le {E Ω Ξ : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {f : E → ℝ} {gradf : E → E} {L_1 L_p σ : ℝ} {p : ℕ} (hp : 2 ≤ p)
    (hf1 : TauCeti.HasLipschitzGrad L_1 f gradf)
    (hcdp : ContDiff ℝ p f) (hlipp : Optimization.HasLipschitzIteratedFDeriv f p L_p)
    {G : E → Ξ → E} {ν : Measure Ξ} [IsProbabilityMeasure ν]
    (hG : IsUnbiasedBoundedVar G gradf ν σ) (hG_meas : Measurable (Function.uncurry G))
    (x0 : E) {η : ℕ → ℝ} (hη : ∀ k, 0 < η k)
    {γ : ℕ → Fin (p - 1) → ℝ} (hγ : ∀ k t, 0 < γ k t)
    {θ : ℕ → Fin (p - 1) → ℝ} (hθ_sum : ∀ k, (∑ t : Fin (p - 1), θ k t) ∈ Set.Ioo 0 1)
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ξ : ℕ → Ω → Ξ} (hξ_meas : ∀ k, Measurable (ξ k))
    (hξ_law : ∀ k, Measure.map (ξ k) μ = ν) (hξ_ind : iIndepFun ξ μ) (k : ℕ) :
    StronglyMeasurable[sfomFiltration ξ hξ_meas k] (recPDet f gradf p G x0 η γ θ ξ k) ∧
      MemLp (recPDet f gradf p G x0 η γ θ ξ k) 2 μ ∧
      ∀ ω, ‖recPDet f gradf p G x0 η γ θ ξ k ω‖ ^ 2 ≤
        (1 - ∑ t : Fin (p - 1), θ k t) *
            ‖sfomM G x0 (p - 1) η γ θ ξ k ω - gradf (sfomX G x0 (p - 1) η γ θ ξ k ω)‖ ^ 2 +
          ((p : ℝ) * L_p ^ 2 * (η k) ^ (2 * p) /
            (((p.factorial : ℝ) ^ 2) * ∑ t : Fin (p - 1), θ k t)) *
            (1 + ∑ t : Fin (p - 1), (θ k t) ^ 2 / (γ k t) ^ (2 * p)) := by
  let q : ℕ := p - 1
  let xk : Ω → E := sfomX G x0 q η γ θ ξ k
  let xk1 : Ω → E := sfomX G x0 q η γ θ ξ (k + 1)
  let mk : Ω → E := sfomM G x0 q η γ θ ξ k
  let zk1 : Fin q → Ω → E := sfomZ G x0 q η γ θ ξ (k + 1)
  let S : ℝ := ∑ t : Fin q, θ k t
  have hS_pos : 0 < S := (hθ_sum k).1
  have h1S_pos : 0 < 1 - S := sub_pos.mpr (hθ_sum k).2
  have hm_le := (sfomFiltration ξ hξ_meas).le k
  have hx_meas := measurable_sfomX hG_meas x0 q η γ θ hξ_meas k
  have hx1_meas := measurable_sfomX_succ hG_meas x0 q η γ θ hξ_meas k
  have hm_meas := measurable_sfomM hG_meas x0 q η γ θ hξ_meas k
  have hz1_meas := measurable_sfomZ_succ hG_meas x0 q η γ θ hξ_meas k
  have hTrem_cont : Continuous (tremMap f gradf p) := continuous_tremMap hf1 hcdp
  have hTrem_xk1_meas : Measurable[sfomFiltration ξ hξ_meas k]
      (fun ω ↦ tremMap f gradf p (xk ω, xk1 ω)) :=
    hTrem_cont.measurable.comp (hx_meas.prodMk hx1_meas)
  have hTrem_zk1_meas : ∀ t : Fin q, Measurable[sfomFiltration ξ hξ_meas k]
      (fun ω ↦ tremMap f gradf p (xk ω, zk1 t ω)) := fun t ↦
    hTrem_cont.measurable.comp (hx_meas.prodMk (hz1_meas t))
  have hX_meas : StronglyMeasurable[sfomFiltration ξ hξ_meas k]
      (recPDet f gradf p G x0 η γ θ ξ k) :=
    (((hm_meas.stronglyMeasurable.sub
        (hf1.continuous_grad.comp_stronglyMeasurable hx_meas.stronglyMeasurable)).const_smul
      (1 - S)).sub hTrem_xk1_meas.stronglyMeasurable).add
      (Finset.stronglyMeasurable_fun_sum Finset.univ fun t _ ↦
        (hTrem_zk1_meas t).stronglyMeasurable.const_smul (θ k t))
  have hTrem_xk1_bd : ∀ ω,
      ‖tremMap f gradf p (xk ω, xk1 ω)‖ ≤ (L_p / (p.factorial : ℝ)) * (η k) ^ p := fun ω ↦
    (norm_grad_sub_taylor_le hp hcdp hlipp hf1.hasFDerivAt (xk ω) (xk1 ω)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
        (norm_sfomX_succ_sub_le G x0 q hη γ θ ξ k ω) p)
        (div_nonneg hlipp.nonneg (Nat.cast_nonneg _)))
  have hTrem_zk1_bd : ∀ t : Fin q, ∀ ω,
      ‖tremMap f gradf p (xk ω, zk1 t ω)‖ ≤ (L_p / (p.factorial : ℝ)) * (η k / γ k t) ^ p :=
    fun t ω ↦
      (norm_grad_sub_taylor_le hp hcdp hlipp hf1.hasFDerivAt (xk ω) (zk1 t ω)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
          (norm_sfomZ_succ_sub_le G x0 q hη hγ θ ξ k t ω) p)
          (div_nonneg hlipp.nonneg (Nat.cast_nonneg _)))
  have hX_L2 : MemLp (recPDet f gradf p G x0 η γ θ ξ k) 2 μ := by
    have hm1 := (memLp_sfomM_sub_gradf (μ := μ) hf1 hG hG_meas x0 q hη hγ θ
      hξ_meas hξ_law hξ_ind k).const_smul (1 - S)
    have hm2 := MemLp.of_bound (p := 2) (hTrem_xk1_meas.mono hm_le le_rfl).aestronglyMeasurable
      ((L_p / (p.factorial : ℝ)) * (η k) ^ p) (ae_of_all μ hTrem_xk1_bd)
    have hm3 : MemLp (fun ω ↦ ∑ t : Fin q, θ k t • tremMap f gradf p (xk ω, zk1 t ω)) 2 μ :=
      memLp_finsetSum Finset.univ fun t _ ↦
        (MemLp.of_bound (p := 2) ((hTrem_zk1_meas t).mono hm_le le_rfl).aestronglyMeasurable
          ((L_p / (p.factorial : ℝ)) * (η k / γ k t) ^ p)
          (ae_of_all μ (hTrem_zk1_bd t))).const_smul (θ k t)
    exact (hm1.sub hm2).add hm3
  refine ⟨hX_meas, hX_L2, fun ω ↦ ?_⟩
  let u : E := (1 - S) • (mk ω - gradf (xk ω))
  let v : E := -tremMap f gradf p (xk ω, xk1 ω) +
    ∑ t : Fin q, θ k t • tremMap f gradf p (xk ω, zk1 t ω)
  have hXu : recPDet f gradf p G x0 η γ θ ξ k ω = u + v := by dsimp only [recPDet, u, v]; abel
  have hcoeff1 : (1 + S / (1 - S)) * ‖u‖ ^ 2 = (1 - S) * ‖mk ω - gradf (xk ω)‖ ^ 2 := by
    dsimp only [u]; rw [norm_smul, Real.norm_of_nonneg h1S_pos.le, mul_pow, ← mul_assoc]
    congr 1; field_simp [h1S_pos.ne']; ring
  have hcoeff2 : 1 + (S / (1 - S))⁻¹ = S⁻¹ := by
    rw [inv_div]; field_simp [hS_pos.ne', h1S_pos.ne']; ring
  let w : Option (Fin q) → E := Option.elim' (-tremMap f gradf p (xk ω, xk1 ω))
    (fun t ↦ θ k t • tremMap f gradf p (xk ω, zk1 t ω))
  have hv_sq : ‖v‖ ^ 2 ≤ (p : ℝ) * (‖tremMap f gradf p (xk ω, xk1 ω)‖ ^ 2 +
      ∑ t : Fin q, (θ k t) ^ 2 * ‖tremMap f gradf p (xk ω, zk1 t ω)‖ ^ 2) := by
    have hcard : (Finset.univ : Finset (Option (Fin q))).card = p := by
      rw [Finset.card_univ, Fintype.card_option, Fintype.card_fin]; dsimp [q]; omega
    calc ‖v‖ ^ 2 = ‖∑ i : Option (Fin q), w i‖ ^ 2 := by rw [Fintype.sum_option]; rfl
      _ ≤ (∑ i : Option (Fin q), ‖w i‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
      _ ≤ ((Finset.univ : Finset (Option (Fin q))).card : ℝ) *
            ∑ i : Option (Fin q), ‖w i‖ ^ 2 := sq_sum_le_card_mul_sum_sq
      _ = _ := by
          rw [hcard, Fintype.sum_option]
          congr 1; congr 1
          · simp [w]
          · exact Finset.sum_congr rfl fun t _ ↦ by
              simp [w, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hT1_sq : ‖tremMap f gradf p (xk ω, xk1 ω)‖ ^ 2 ≤
      L_p ^ 2 * (η k) ^ (2 * p) / (p.factorial : ℝ) ^ 2 := by
    have hpow := pow_le_pow_left₀ (norm_nonneg _) (hTrem_xk1_bd ω) 2
    rw [mul_pow, div_pow, ← pow_mul, mul_comm p 2] at hpow; exact hpow.trans_eq (by ring)
  have hT2_sq : ∀ t : Fin q, ‖tremMap f gradf p (xk ω, zk1 t ω)‖ ^ 2 ≤
      L_p ^ 2 * (η k) ^ (2 * p) / ((p.factorial : ℝ) ^ 2 * (γ k t) ^ (2 * p)) := fun t ↦ by
    have hpow := pow_le_pow_left₀ (norm_nonneg _) (hTrem_zk1_bd t ω) 2
    rw [mul_pow, div_pow, div_pow, div_pow, ← pow_mul, ← pow_mul, mul_comm p 2] at hpow
    exact hpow.trans_eq (by ring)
  have hv_bd : ‖v‖ ^ 2 ≤ ((p : ℝ) * L_p ^ 2 * (η k) ^ (2 * p) / (p.factorial : ℝ) ^ 2) *
      (1 + ∑ t : Fin q, (θ k t) ^ 2 / (γ k t) ^ (2 * p)) := by
    have hsum_le : ‖tremMap f gradf p (xk ω, xk1 ω)‖ ^ 2 +
          ∑ t : Fin q, (θ k t) ^ 2 * ‖tremMap f gradf p (xk ω, zk1 t ω)‖ ^ 2 ≤
        (L_p ^ 2 * (η k) ^ (2 * p) / (p.factorial : ℝ) ^ 2) *
          (1 + ∑ t : Fin q, (θ k t) ^ 2 / (γ k t) ^ (2 * p)) := by
      rw [mul_add, mul_one, Finset.mul_sum]
      exact add_le_add hT1_sq (Finset.sum_le_sum fun t _ ↦
        (mul_le_mul_of_nonneg_left (hT2_sq t) (sq_nonneg (θ k t))).trans_eq (by ring))
    exact hv_sq.trans ((mul_le_mul_of_nonneg_left hsum_le (Nat.cast_nonneg p)).trans_eq (by ring))
  rw [hXu]
  calc ‖u + v‖ ^ 2 ≤ (1 + S / (1 - S)) * ‖u‖ ^ 2 + (1 + (S / (1 - S))⁻¹) * ‖v‖ ^ 2 :=
        norm_add_sq_le_one_add_mul (div_pos hS_pos h1S_pos) u v
    _ = (1 - S) * ‖mk ω - gradf (xk ω)‖ ^ 2 + S⁻¹ * ‖v‖ ^ 2 := by rw [hcoeff1, hcoeff2]
    _ ≤ (1 - S) * ‖mk ω - gradf (xk ω)‖ ^ 2 +
          ((p : ℝ) * L_p ^ 2 * (η k) ^ (2 * p) / (((p.factorial : ℝ) ^ 2) * S)) *
            (1 + ∑ t : Fin q, (θ k t) ^ 2 / (γ k t) ^ (2 * p)) := by
        refine add_le_add le_rfl ((mul_le_mul_of_nonneg_left hv_bd
          (inv_nonneg.mpr hS_pos.le)).trans_eq ?_)
        field_simp [hS_pos.ne', (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p))]

/-- Conditional variance recurrence for the momentum gradient estimator `m^{k+1}` of the
multi-extrapolated momentum algorithm with `q = p - 1` extrapolations
(`lem:pth-rec`, `rec:pth-m`). -/
theorem recP_condExp_sq_le {E Ω Ξ : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {f : E → ℝ} {gradf : E → E} {L_1 L_p σ : ℝ} {p : ℕ} (hp : 2 ≤ p)
    (hf1 : TauCeti.HasLipschitzGrad L_1 f gradf)
    (hcdp : ContDiff ℝ p f) (hlipp : Optimization.HasLipschitzIteratedFDeriv f p L_p)
    {G : E → Ξ → E} {ν : Measure Ξ} [IsProbabilityMeasure ν]
    (hG : IsUnbiasedBoundedVar G gradf ν σ) (hG_meas : Measurable (Function.uncurry G))
    (x0 : E) {η : ℕ → ℝ} (hη : ∀ k, 0 < η k)
    {γ : ℕ → Fin (p - 1) → ℝ} (hγ : ∀ k t, 0 < γ k t)
    {θ : ℕ → Fin (p - 1) → ℝ}
    (hθ_lss : ∀ k (s : Fin (p - 1)),
      ∑ t : Fin (p - 1), θ k t / (γ k t) ^ ((s : ℕ) + 1) = 1)
    (hθ_sum : ∀ k, (∑ t : Fin (p - 1), θ k t) ∈ Set.Ioo 0 1)
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ξ : ℕ → Ω → Ξ} (hξ_meas : ∀ k, Measurable (ξ k))
    (hξ_law : ∀ k, Measure.map (ξ k) μ = ν) (hξ_ind : iIndepFun ξ μ) (k : ℕ) :
    μ[fun ω ↦ ‖sfomM G x0 (p - 1) η γ θ ξ (k + 1) ω -
          gradf (sfomX G x0 (p - 1) η γ θ ξ (k + 1) ω)‖ ^ 2 |
        sfomFiltration ξ hξ_meas k] ≤ᵐ[μ]
      fun ω ↦ (1 - ∑ t : Fin (p - 1), θ k t) *
          ‖sfomM G x0 (p - 1) η γ θ ξ k ω - gradf (sfomX G x0 (p - 1) η γ θ ξ k ω)‖ ^ 2 +
        ((p : ℝ) * L_p ^ 2 * (η k) ^ (2 * p) /
          (((p.factorial : ℝ) ^ 2) * ∑ t : Fin (p - 1), θ k t)) *
          (1 + ∑ t : Fin (p - 1), (θ k t) ^ 2 / (γ k t) ^ (2 * p)) +
        ((p : ℝ) - 1) * σ ^ 2 * ∑ t : Fin (p - 1), (θ k t) ^ 2 := by
  have hZ_split := recP_decomp_ae_eq hp hf1 G x0 η hγ hθ_lss ξ μ k
  obtain ⟨hY_L2, hY_zero, hY_var⟩ :=
    recP_noise_condExp hp hf1 hG hG_meas x0 hη hγ θ hξ_meas hξ_law hξ_ind k
  obtain ⟨hX_meas, hX_L2, hX_det⟩ :=
    recP_det_sq_le hp hf1 hcdp hlipp hG hG_meas x0 hη hγ hθ_sum hξ_meas hξ_law hξ_ind k
  have hrec :=
    condExp_norm_add_sq_ae_le_of_condExp_zero hX_meas hX_L2 hY_L2 hY_zero hZ_split hY_var
  filter_upwards [hrec] with ω hω
  exact hω.trans (add_le_add (hX_det ω) le_rfl)

/-- Expected estimation-error variance recurrence for `m^{k+1}` (`lem:pth-rec`, `rec:pth-m`). -/
theorem integral_recP_sq_le {E Ω Ξ : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {f : E → ℝ} {gradf : E → E} {L_1 L_p σ : ℝ} {p : ℕ} (hp : 2 ≤ p)
    (hf1 : TauCeti.HasLipschitzGrad L_1 f gradf)
    (hcdp : ContDiff ℝ p f) (hlipp : Optimization.HasLipschitzIteratedFDeriv f p L_p)
    {G : E → Ξ → E} {ν : Measure Ξ} [IsProbabilityMeasure ν]
    (hG : IsUnbiasedBoundedVar G gradf ν σ) (hG_meas : Measurable (Function.uncurry G))
    (x0 : E) {η : ℕ → ℝ} (hη : ∀ k, 0 < η k)
    {γ : ℕ → Fin (p - 1) → ℝ} (hγ : ∀ k t, 0 < γ k t)
    {θ : ℕ → Fin (p - 1) → ℝ}
    (hθ_lss : ∀ k (s : Fin (p - 1)),
      ∑ t : Fin (p - 1), θ k t / (γ k t) ^ ((s : ℕ) + 1) = 1)
    (hθ_sum : ∀ k, (∑ t : Fin (p - 1), θ k t) ∈ Set.Ioo 0 1)
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ξ : ℕ → Ω → Ξ} (hξ_meas : ∀ k, Measurable (ξ k))
    (hξ_law : ∀ k, Measure.map (ξ k) μ = ν) (hξ_ind : iIndepFun ξ μ) (k : ℕ) :
    ∫ ω, ‖sfomM G x0 (p - 1) η γ θ ξ (k + 1) ω -
          gradf (sfomX G x0 (p - 1) η γ θ ξ (k + 1) ω)‖ ^ 2 ∂μ ≤
      (1 - ∑ t : Fin (p - 1), θ k t) *
          ∫ ω, ‖sfomM G x0 (p - 1) η γ θ ξ k ω -
            gradf (sfomX G x0 (p - 1) η γ θ ξ k ω)‖ ^ 2 ∂μ +
        ((p : ℝ) * L_p ^ 2 * (η k) ^ (2 * p) /
          (((p.factorial : ℝ) ^ 2) * ∑ t : Fin (p - 1), θ k t)) *
          (1 + ∑ t : Fin (p - 1), (θ k t) ^ 2 / (γ k t) ^ (2 * p)) +
        ((p : ℝ) - 1) * σ ^ 2 * ∑ t : Fin (p - 1), (θ k t) ^ 2 := by
  have hcond := recP_condExp_sq_le hp hf1 hcdp hlipp hG hG_meas x0 hη hγ hθ_lss hθ_sum
    hξ_meas hξ_law hξ_ind k
  have hint_mk : Integrable (fun ω ↦
      ‖sfomM G x0 (p - 1) η γ θ ξ k ω - gradf (sfomX G x0 (p - 1) η γ θ ξ k ω)‖ ^ 2) μ :=
    integrable_sfomM_sub_gradf_sq hf1 hG hG_meas x0 (p - 1) hη hγ θ hξ_meas hξ_law hξ_ind k
  let c₁ : ℝ := ((p : ℝ) * L_p ^ 2 * (η k) ^ (2 * p) /
    (((p.factorial : ℝ) ^ 2) * ∑ t : Fin (p - 1), θ k t)) *
    (1 + ∑ t : Fin (p - 1), (θ k t) ^ 2 / (γ k t) ^ (2 * p)) +
    ((p : ℝ) - 1) * σ ^ 2 * ∑ t : Fin (p - 1), (θ k t) ^ 2
  have hrhs_int : Integrable (fun ω ↦
      (1 - ∑ t : Fin (p - 1), θ k t) *
        ‖sfomM G x0 (p - 1) η γ θ ξ k ω - gradf (sfomX G x0 (p - 1) η γ θ ξ k ω)‖ ^ 2 + c₁) μ :=
    (hint_mk.const_mul _).add (integrable_const c₁)
  have hcond' : μ[fun ω ↦ ‖sfomM G x0 (p - 1) η γ θ ξ (k + 1) ω -
          gradf (sfomX G x0 (p - 1) η γ θ ξ (k + 1) ω)‖ ^ 2 |
        sfomFiltration ξ hξ_meas k] ≤ᵐ[μ]
      fun ω ↦ (1 - ∑ t : Fin (p - 1), θ k t) *
          ‖sfomM G x0 (p - 1) η γ θ ξ k ω - gradf (sfomX G x0 (p - 1) η γ θ ξ k ω)‖ ^ 2 + c₁ := by
    filter_upwards [hcond] with ω hω
    simpa only [c₁, add_assoc] using hω
  have hint := integral_mono_ae integrable_condExp hrhs_int hcond'
  rw [integral_condExp ((sfomFiltration ξ hξ_meas).le k)] at hint
  refine hint.trans_eq ?_
  rw [integral_add (f := fun ω ↦ (1 - ∑ t : Fin (p - 1), θ k t) *
        ‖sfomM G x0 (p - 1) η γ θ ξ k ω - gradf (sfomX G x0 (p - 1) η γ θ ξ k ω)‖ ^ 2)
      (g := fun _ ↦ c₁) (hint_mk.const_mul _) (integrable_const c₁),
    integral_const_mul, integral_const, probReal_univ, one_smul]
  dsimp only [c₁]
  ring

end EstimationRecurrence

/-! ### Section 2: Potential Function Descent (`thm:pth-conv`) -/

section PotentialDescent

/-- Potential sequence `P_k = f(x^k) + p_k ‖m^k - ∇f(x^k)‖^2` (`def:pth-Pk`). -/
noncomputable def potP {E Ω Ξ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (gradf : E → E) (G : E → Ξ → E) (x0 : E) (q : ℕ)
    (η : ℕ → ℝ) (γ θ : ℕ → Fin q → ℝ) (ξ : ℕ → Ω → Ξ) (pSeq : ℕ → ℝ)
    (k : ℕ) (ω : Ω) : ℝ :=
  f (sfomX G x0 q η γ θ ξ k ω) +
    pSeq k * ‖sfomM G x0 q η γ θ ξ k ω - gradf (sfomX G x0 q η γ θ ξ k ω)‖ ^ 2

/-- Definitional equality for `potP`. -/
theorem potP_def {E Ω Ξ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (gradf : E → E) (G : E → Ξ → E) (x0 : E) (q : ℕ)
    (η : ℕ → ℝ) (γ θ : ℕ → Fin q → ℝ) (ξ : ℕ → Ω → Ξ) (pSeq : ℕ → ℝ)
    (k : ℕ) (ω : Ω) :
    potP f gradf G x0 q η γ θ ξ pSeq k ω =
      f (sfomX G x0 q η γ θ ξ k ω) +
        pSeq k * ‖sfomM G x0 q η γ θ ξ k ω - gradf (sfomX G x0 q η γ θ ξ k ω)‖ ^ 2 := rfl

@[simp, grind =]
theorem potP_apply {E Ω Ξ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (gradf : E → E) (G : E → Ξ → E) (x0 : E) (q : ℕ)
    (η : ℕ → ℝ) (γ θ : ℕ → Fin q → ℝ) (ξ : ℕ → Ω → Ξ) (pSeq : ℕ → ℝ)
    (k : ℕ) (ω : Ω) :
    potP f gradf G x0 q η γ θ ξ pSeq k ω =
      f (sfomX G x0 q η γ θ ξ k ω) +
        pSeq k * ‖sfomM G x0 q η γ θ ξ k ω - gradf (sfomX G x0 q η γ θ ξ k ω)‖ ^ 2 := rfl

/-- Conditional one-step descent inequality for `potP` (`thm:pth-conv`, `pth-stat-upbd`). -/
theorem potP_condExp_descent {E Ω Ξ : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {f : E → ℝ} {gradf : E → E} {L_1 L_p σ : ℝ} {p : ℕ} (hp : 2 ≤ p)
    (hf1 : TauCeti.HasLipschitzGrad L_1 f gradf)
    (hcdp : ContDiff ℝ p f) (hlipp : Optimization.HasLipschitzIteratedFDeriv f p L_p)
    {G : E → Ξ → E} {ν : Measure Ξ} [IsProbabilityMeasure ν]
    (hG : IsUnbiasedBoundedVar G gradf ν σ) (hG_meas : Measurable (Function.uncurry G))
    (x0 : E) {η : ℕ → ℝ} (hη : ∀ k, 0 < η k)
    {γ : ℕ → Fin (p - 1) → ℝ} (hγ : ∀ k t, 0 < γ k t)
    {θ : ℕ → Fin (p - 1) → ℝ}
    (hθ_lss : ∀ k (s : Fin (p - 1)),
      ∑ t : Fin (p - 1), θ k t / (γ k t) ^ ((s : ℕ) + 1) = 1)
    (hθ_sum : ∀ k, (∑ t : Fin (p - 1), θ k t) ∈ Set.Ioo 0 1)
    {pSeq : ℕ → ℝ} (hpSeq_pos : ∀ k, 0 < pSeq k)
    (hpSeq_rec : ∀ k, (1 - ∑ t : Fin (p - 1), θ k t) * pSeq (k + 1) ≤
      (1 - (∑ t : Fin (p - 1), θ k t) / ((p : ℝ) + 1)) * pSeq k)
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ξ : ℕ → Ω → Ξ} (hξ_meas : ∀ k, Measurable (ξ k))
    (hξ_law : ∀ k, Measure.map (ξ k) μ = ν) (hξ_ind : iIndepFun ξ μ) (k : ℕ) :
    μ[potP f gradf G x0 (p - 1) η γ θ ξ pSeq (k + 1) | sfomFiltration ξ hξ_meas k] ≤ᵐ[μ]
      fun ω ↦ potP f gradf G x0 (p - 1) η γ θ ξ pSeq k ω -
        η k * ‖gradf (sfomX G x0 (p - 1) η γ θ ξ k ω)‖ + (L_1 / 2) * (η k) ^ 2 +
        ((p : ℝ) + 1) * (η k) ^ 2 / (pSeq k * ∑ t : Fin (p - 1), θ k t) +
        ((p : ℝ) * L_p ^ 2 * (η k) ^ (2 * p) * pSeq (k + 1) /
          (((p.factorial : ℝ) ^ 2) * ∑ t : Fin (p - 1), θ k t)) *
          (1 + ∑ t : Fin (p - 1), (θ k t) ^ 2 / (γ k t) ^ (2 * p)) +
        ((p : ℝ) - 1) * σ ^ 2 * pSeq (k + 1) * ∑ t : Fin (p - 1), (θ k t) ^ 2 := by
  let q : ℕ := p - 1
  let S : ℝ := ∑ t : Fin q, θ k t
  have hS_pos : 0 < S := (hθ_sum k).1
  have hp1_pos : (0 : ℝ) < (p : ℝ) + 1 := by positivity
  have hfx1_meas : StronglyMeasurable[sfomFiltration ξ hξ_meas k]
      (fun ω ↦ f (sfomX G x0 q η γ θ ξ (k + 1) ω)) :=
    hf1.continuous.comp_stronglyMeasurable
      (measurable_sfomX_succ hG_meas x0 q η γ θ hξ_meas k).stronglyMeasurable
  have hfx1_int := integrable_f_sfomX (μ := μ) hf1 G hG_meas x0 q hη γ θ hξ_meas (k + 1)
  have hnorm1_int := integrable_sfomM_sub_gradf_sq (μ := μ) hf1 hG hG_meas x0 q hη hγ θ
    hξ_meas hξ_law hξ_ind (k + 1)
  have hP_eq : potP f gradf G x0 q η γ θ ξ pSeq (k + 1) =
      (fun ω ↦ f (sfomX G x0 q η γ θ ξ (k + 1) ω)) + pSeq (k + 1) • fun ω ↦
        ‖sfomM G x0 q η γ θ ξ (k + 1) ω - gradf (sfomX G x0 q η γ θ ξ (k + 1) ω)‖ ^ 2 := by
    ext ω; simp [smul_eq_mul]
  have hadd : μ[potP f gradf G x0 q η γ θ ξ pSeq (k + 1) | sfomFiltration ξ hξ_meas k] =ᵐ[μ]
      μ[fun ω ↦ f (sfomX G x0 q η γ θ ξ (k + 1) ω) | sfomFiltration ξ hξ_meas k] +
      μ[pSeq (k + 1) • fun ω ↦
        ‖sfomM G x0 q η γ θ ξ (k + 1) ω - gradf (sfomX G x0 q η γ θ ξ (k + 1) ω)‖ ^ 2 |
        sfomFiltration ξ hξ_meas k] := by
    rw [hP_eq]; exact condExp_add hfx1_int (hnorm1_int.const_mul _) (sfomFiltration ξ hξ_meas k)
  have hcond_fx1 : μ[fun ω ↦ f (sfomX G x0 q η γ θ ξ (k + 1) ω) | sfomFiltration ξ hξ_meas k] =
      fun ω ↦ f (sfomX G x0 q η γ θ ξ (k + 1) ω) :=
    condExp_of_stronglyMeasurable ((sfomFiltration ξ hξ_meas).le k) hfx1_meas hfx1_int
  have hcond_smul := condExp_smul (μ := μ) (pSeq (k + 1)) (fun ω ↦
    ‖sfomM G x0 q η γ θ ξ (k + 1) ω - gradf (sfomX G x0 q η γ θ ξ (k + 1) ω)‖ ^ 2)
    (sfomFiltration ξ hξ_meas k)
  have hrec := recP_condExp_sq_le hp hf1 hcdp hlipp hG hG_meas x0 hη hγ hθ_lss hθ_sum
    hξ_meas hξ_law hξ_ind k
  filter_upwards [hadd, hcond_smul, hrec] with ω hω_add hω_smul hω_rec
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hω_add hω_smul hω_rec
  rw [hω_add, hcond_fx1, hω_smul]
  have hdesc := sfom_descent_step hf1 G x0 q hη γ θ ξ k ω
  let err : ℝ := ‖sfomM G x0 q η γ θ ξ k ω - gradf (sfomX G x0 q η γ θ ξ k ω)‖
  have hrec_mul : pSeq (k + 1) * μ[fun ω ↦
        ‖sfomM G x0 q η γ θ ξ (k + 1) ω - gradf (sfomX G x0 q η γ θ ξ (k + 1) ω)‖ ^ 2 |
        sfomFiltration ξ hξ_meas k] ω ≤
      (1 - S) * pSeq (k + 1) * err ^ 2 +
        ((p : ℝ) * L_p ^ 2 * (η k) ^ (2 * p) * pSeq (k + 1) /
          (((p.factorial : ℝ) ^ 2) * S)) *
          (1 + ∑ t : Fin q, (θ k t) ^ 2 / (γ k t) ^ (2 * p)) +
        ((p : ℝ) - 1) * σ ^ 2 * pSeq (k + 1) * ∑ t : Fin q, (θ k t) ^ 2 :=
    (mul_le_mul_of_nonneg_left hω_rec (hpSeq_pos (k + 1)).le).trans_eq
      (by dsimp only [S, err, q]; ring)
  have hp_rec : (1 - S) * pSeq (k + 1) * err ^ 2 ≤ (1 - S / ((p : ℝ) + 1)) * pSeq k * err ^ 2 :=
    mul_le_mul_of_nonneg_right (hpSeq_rec k) (sq_nonneg err)
  let A : ℝ := pSeq k * S / ((p : ℝ) + 1)
  have hA_pos : 0 < A := by positivity [hpSeq_pos k]
  have hyoung : 2 * η k * err ≤ A * err ^ 2 + ((p : ℝ) + 1) * (η k) ^ 2 / (pSeq k * S) := by
    have hmul := mul_le_mul_of_nonneg_left (sq_nonneg (A * err - η k)) (inv_nonneg.mpr hA_pos.le)
    have h1 : A⁻¹ * (A * err - η k) ^ 2 = A * err ^ 2 - 2 * η k * err +
        ((p : ℝ) + 1) * (η k) ^ 2 / (pSeq k * S) := by
      dsimp only [A]; field_simp [hA_pos.ne', (hpSeq_pos k).ne', hS_pos.ne', hp1_pos.ne']; ring
    linarith
  have hsub_p : (1 - S / ((p : ℝ) + 1)) * pSeq k * err ^ 2 + A * err ^ 2 = pSeq k * err ^ 2 := by
    dsimp only [A]; field_simp [hp1_pos.ne']; ring
  rw [norm_sub_rev] at hdesc
  simp only [potP_def]
  dsimp only [q, S, err] at hdesc hrec_mul hp_rec hyoung hsub_p ⊢
  linarith [hdesc, hrec_mul, hp_rec, hyoung, hsub_p]

/-- Expected one-step descent inequality for `potP` (`thm:pth-conv`, `pth-stat-upbd`). -/
theorem potP_integral_descent {E Ω Ξ : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {f : E → ℝ} {gradf : E → E} {L_1 L_p σ : ℝ} {p : ℕ} (hp : 2 ≤ p)
    (hf1 : TauCeti.HasLipschitzGrad L_1 f gradf)
    (hcdp : ContDiff ℝ p f) (hlipp : Optimization.HasLipschitzIteratedFDeriv f p L_p)
    {G : E → Ξ → E} {ν : Measure Ξ} [IsProbabilityMeasure ν]
    (hG : IsUnbiasedBoundedVar G gradf ν σ) (hG_meas : Measurable (Function.uncurry G))
    (x0 : E) {η : ℕ → ℝ} (hη : ∀ k, 0 < η k)
    {γ : ℕ → Fin (p - 1) → ℝ} (hγ : ∀ k t, 0 < γ k t)
    {θ : ℕ → Fin (p - 1) → ℝ}
    (hθ_lss : ∀ k (s : Fin (p - 1)),
      ∑ t : Fin (p - 1), θ k t / (γ k t) ^ ((s : ℕ) + 1) = 1)
    (hθ_sum : ∀ k, (∑ t : Fin (p - 1), θ k t) ∈ Set.Ioo 0 1)
    {pSeq : ℕ → ℝ} (hpSeq_pos : ∀ k, 0 < pSeq k)
    (hpSeq_rec : ∀ k, (1 - ∑ t : Fin (p - 1), θ k t) * pSeq (k + 1) ≤
      (1 - (∑ t : Fin (p - 1), θ k t) / ((p : ℝ) + 1)) * pSeq k)
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ξ : ℕ → Ω → Ξ} (hξ_meas : ∀ k, Measurable (ξ k))
    (hξ_law : ∀ k, Measure.map (ξ k) μ = ν) (hξ_ind : iIndepFun ξ μ) (k : ℕ) :
    ∫ ω, potP f gradf G x0 (p - 1) η γ θ ξ pSeq (k + 1) ω ∂μ ≤
      ∫ ω, potP f gradf G x0 (p - 1) η γ θ ξ pSeq k ω ∂μ -
        η k * ∫ ω, ‖gradf (sfomX G x0 (p - 1) η γ θ ξ k ω)‖ ∂μ +
        (L_1 / 2) * (η k) ^ 2 +
        ((p : ℝ) + 1) * (η k) ^ 2 / (pSeq k * ∑ t : Fin (p - 1), θ k t) +
        ((p : ℝ) * L_p ^ 2 * (η k) ^ (2 * p) * pSeq (k + 1) /
          (((p.factorial : ℝ) ^ 2) * ∑ t : Fin (p - 1), θ k t)) *
          (1 + ∑ t : Fin (p - 1), (θ k t) ^ 2 / (γ k t) ^ (2 * p)) +
        ((p : ℝ) - 1) * σ ^ 2 * pSeq (k + 1) * ∑ t : Fin (p - 1), (θ k t) ^ 2 := by
  let q : ℕ := p - 1
  have hcond := potP_condExp_descent hp hf1 hcdp hlipp hG hG_meas x0 hη hγ hθ_lss hθ_sum
    hpSeq_pos hpSeq_rec hξ_meas hξ_law hξ_ind k
  have hP_int : Integrable (potP f gradf G x0 q η γ θ ξ pSeq k) μ :=
    (integrable_f_sfomX (μ := μ) hf1 G hG_meas x0 q hη γ θ hξ_meas k).add
      ((integrable_sfomM_sub_gradf_sq (μ := μ) hf1 hG hG_meas x0 q hη hγ θ
        hξ_meas hξ_law hξ_ind k).const_mul (pSeq k))
  have hg_int := integrable_gradf_sfomX_norm (μ := μ) hf1 G hG_meas x0 q hη γ θ hξ_meas k
  let c : ℝ := (L_1 / 2) * (η k) ^ 2 +
    ((p : ℝ) + 1) * (η k) ^ 2 / (pSeq k * ∑ t : Fin q, θ k t) +
    ((p : ℝ) * L_p ^ 2 * (η k) ^ (2 * p) * pSeq (k + 1) /
      (((p.factorial : ℝ) ^ 2) * ∑ t : Fin q, θ k t)) *
      (1 + ∑ t : Fin q, (θ k t) ^ 2 / (γ k t) ^ (2 * p)) +
    ((p : ℝ) - 1) * σ ^ 2 * pSeq (k + 1) * ∑ t : Fin q, (θ k t) ^ 2
  have hrhs_int : Integrable (fun ω ↦ potP f gradf G x0 q η γ θ ξ pSeq k ω -
      η k * ‖gradf (sfomX G x0 q η γ θ ξ k ω)‖ + c) μ :=
    (hP_int.sub (hg_int.const_mul (η k))).add (integrable_const c)
  have hcond' : μ[potP f gradf G x0 q η γ θ ξ pSeq (k + 1) | sfomFiltration ξ hξ_meas k] ≤ᵐ[μ]
      fun ω ↦ potP f gradf G x0 q η γ θ ξ pSeq k ω -
        η k * ‖gradf (sfomX G x0 q η γ θ ξ k ω)‖ + c := by
    filter_upwards [hcond] with ω hω; simpa only [c, add_assoc] using hω
  have hint := integral_mono_ae integrable_condExp hrhs_int hcond'
  rw [integral_condExp ((sfomFiltration ξ hξ_meas).le k)] at hint
  refine hint.trans_eq ?_
  rw [integral_add (f := fun ω ↦ potP f gradf G x0 q η γ θ ξ pSeq k ω -
        η k * ‖gradf (sfomX G x0 q η γ θ ξ k ω)‖) (g := fun _ ↦ c)
      (hP_int.sub (hg_int.const_mul (η k))) (integrable_const c),
    integral_sub hP_int (hg_int.const_mul (η k)), integral_const_mul, integral_const,
    probReal_univ, one_smul]
  dsimp only [c]; ring

end PotentialDescent

/-! ### Section 3: Complexity Rates for General `p ≥ 2` (`cor:rate-p`) -/

section ComplexityRates

/-- Complexity constant `M_p` (`M-p` in `cor:rate-p`). -/
noncomputable def ratePConst {E : Type*} (f : E → ℝ) (x0 : E)
    (f_low L_1 L_p σ : ℝ) (p : ℕ) : ℝ :=
  4 * (f x0 - f_low + (p : ℝ) * σ ^ 2 + 3 * L_1 / 2 +
    7 * L_p ^ 2 / (p.factorial : ℝ) ^ 2 +
    2 * ((p : ℝ) + 1 + 32 * (p : ℝ) ^ (2 * p) * L_p ^ 2 +
      16 * (p.factorial : ℝ) ^ 2 * σ ^ 2))

/-- Definitional equality for `ratePConst`. -/
theorem ratePConst_def {E : Type*} (f : E → ℝ) (x0 : E)
    (f_low L_1 L_p σ : ℝ) (p : ℕ) :
    ratePConst f x0 f_low L_1 L_p σ p =
      4 * (f x0 - f_low + (p : ℝ) * σ ^ 2 + 3 * L_1 / 2 +
        7 * L_p ^ 2 / (p.factorial : ℝ) ^ 2 +
        2 * ((p : ℝ) + 1 + 32 * (p : ℝ) ^ (2 * p) * L_p ^ 2 +
          16 * (p.factorial : ℝ) ^ 2 * σ ^ 2)) := rfl

private lemma rateP_step_t3_sum_le {p : ℕ} (hp : 2 ≤ p) (k : ℕ) :
    ∑ t : Fin (p - 1), (thetaP p k t) ^ 2 / (gammaP p k t) ^ (2 * p) ≤
      16 * (((p - 1).factorial : ℝ) ^ 2) * (p : ℝ) ^ (2 * p - 1) *
        ((k : ℝ) + p) ^ ((4 * (p : ℝ) ^ 2 - 4 * (p : ℝ)) / (3 * (p : ℝ) + 1)) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  let Y : ℝ := (k : ℝ) + p
  let D : ℝ := 3 * (p : ℝ) + 1
  have hY_pos : 0 < Y := by dsimp [Y]; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hterm : ∀ t : Fin (p - 1), (thetaP p k t) ^ 2 / (gammaP p k t) ^ (2 * p) ≤
      16 * (((p - 1).factorial : ℝ) ^ 2) * (p : ℝ) ^ (2 * p - 2) *
        Y ^ ((4 * (p : ℝ) ^ 2 - 4 * (p : ℝ)) / D) := fun t ↦ by
    have hgam : (gammaP p k t) ^ (2 * p) =
        ((((t : ℕ) : ℝ) + 1)⁻¹ ^ (2 * p)) * Y ^ (-(4 * (p : ℝ) ^ 2) / D) := by
      have hexp : -(2 * (p : ℝ)) / D * ((2 * p : ℕ) : ℝ) = -(4 * (p : ℝ) ^ 2) / D := by
        dsimp [D]; push_cast; field_simp [(by positivity : 3 * (p : ℝ) + 1 ≠ 0)]; ring
      rw [gammaP_def]
      change ((((t : ℕ) : ℝ) + 1)⁻¹ * Y ^ (-(2 * (p : ℝ)) / D)) ^ (2 * p) = _
      rw [mul_pow]
      congr 1
      rw [← Real.rpow_natCast, ← Real.rpow_mul hY_pos.le, hexp]
    rw [hgam]
    have hdiv := div_le_div_of_nonneg_right (thetaP_sq_le hp k t) (by positivity :
      0 ≤ ((((t : ℕ) : ℝ) + 1)⁻¹ ^ (2 * p)) * Y ^ (-(4 * (p : ℝ) ^ 2) / D))
    have ht1_pos : (0 : ℝ) < ((t : ℕ) : ℝ) + 1 := by positivity
    have hY_pow_ne : Y ^ ((4 * (p : ℝ)) / D) ≠ 0 := (Real.rpow_pos_of_pos hY_pos _).ne'
    have heq_t : 16 * (((p - 1).factorial : ℝ) ^ 2) /
          ((((t : ℕ) : ℝ) + 1) ^ 2 * Y ^ ((4 * (p : ℝ)) / D)) /
          (((((t : ℕ) : ℝ) + 1)⁻¹ ^ (2 * p)) * Y ^ (-(4 * (p : ℝ) ^ 2) / D)) =
        16 * (((p - 1).factorial : ℝ) ^ 2) * (((t : ℕ) : ℝ) + 1) ^ (2 * p - 2) *
          Y ^ ((4 * (p : ℝ) ^ 2 - 4 * (p : ℝ)) / D) := by
      have hpow_split : (((t : ℕ) : ℝ) + 1) ^ (2 * p) =
          (((t : ℕ) : ℝ) + 1) ^ 2 * (((t : ℕ) : ℝ) + 1) ^ (2 * p - 2) := by
        rw [← pow_add]; congr 1; omega
      have hrpow : (Y ^ ((4 * (p : ℝ)) / D) * Y ^ (-(4 * (p : ℝ) ^ 2) / D))⁻¹ =
          Y ^ ((4 * (p : ℝ) ^ 2 - 4 * (p : ℝ)) / D) := by
        rw [← Real.rpow_add hY_pos, ← Real.rpow_neg hY_pos.le]; congr 1; ring
      rw [inv_pow, ← hrpow, hpow_split]; field_simp [ht1_pos.ne', hY_pow_ne]
    rw [heq_t] at hdiv
    have hpow_le : (((t : ℕ) : ℝ) + 1) ^ (2 * p - 2) ≤ (p : ℝ) ^ (2 * p - 2) :=
      pow_le_pow_left₀ ht1_pos.le (by exact_mod_cast (by omega : (t : ℕ) + 1 ≤ p)) _
    exact hdiv.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hpow_le (by positivity)) (Real.rpow_nonneg hY_pos.le _))
  refine (Finset.sum_le_sum fun t _ ↦ hterm t).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hpow_p : ((p - 1 : ℕ) : ℝ) * (p : ℝ) ^ (2 * p - 2) ≤ (p : ℝ) ^ (2 * p - 1) :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le p 1 : ((p - 1 : ℕ) : ℝ) ≤ p)
      (by positivity : 0 ≤ (p : ℝ) ^ (2 * p - 2))).trans_eq (by
        rw [← pow_succ']; congr 1; omega)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_p (by positivity))
    (Real.rpow_nonneg hY_pos.le _)).trans_eq' (by ring)

private lemma rateP_step_t4_le (σ : ℝ) {p : ℕ} (hp : 2 ≤ p) (k : ℕ) :
    ((p : ℝ) - 1) * σ ^ 2 * potCoeffP p (k + 1) * ∑ t : Fin (p - 1), (thetaP p k t) ^ 2 ≤
      2 * (16 * (p.factorial : ℝ) ^ 2 * σ ^ 2) * ((k : ℝ) + p)⁻¹ := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  let Y : ℝ := (k : ℝ) + p
  let D : ℝ := 3 * (p : ℝ) + 1
  have hY_pos : 0 < Y := by dsimp [Y]; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hD_pos : 0 < D := by dsimp [D]; positivity
  have hsum_sq : ∑ t : Fin (p - 1), (thetaP p k t) ^ 2 ≤
      ((p : ℝ) - 1) * (16 * (((p - 1).factorial : ℝ) ^ 2) / Y ^ ((4 * (p : ℝ)) / D)) := by
    have hterm : ∀ t : Fin (p - 1), (thetaP p k t) ^ 2 ≤
        16 * (((p - 1).factorial : ℝ) ^ 2) / Y ^ ((4 * (p : ℝ)) / D) := fun t ↦ by
      refine (thetaP_sq_le hp k t).trans (div_le_div_of_nonneg_left (by positivity)
        (Real.rpow_pos_of_pos hY_pos _) ?_)
      have ht1 : (1 : ℝ) ≤ ((t : ℕ) : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) (t : ℕ)]
      exact le_mul_of_one_le_left (Real.rpow_nonneg hY_pos.le _) (by nlinarith)
    refine (Finset.sum_le_sum fun t _ ↦ hterm t).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
  have hfac_p : (p.factorial : ℝ) = (p : ℝ) * ((p - 1).factorial : ℝ) := by
    exact_mod_cast (Nat.mul_factorial_pred (by omega : p ≠ 0)).symm
  have hp1_le_p : ((p : ℝ) - 1) * ((p - 1).factorial : ℝ) ≤ (p.factorial : ℝ) := by
    rw [hfac_p]; exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  have hp1_sq : ((p : ℝ) - 1) ^ 2 * ((p - 1).factorial : ℝ) ^ 2 ≤ (p.factorial : ℝ) ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (mul_nonneg (by linarith) (Nat.cast_nonneg _)) hp1_le_p 2
  have hmul := mul_le_mul_of_nonneg_left (mul_le_mul (potCoeffP_succ_le_two_mul hp k) hsum_sq
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (mul_nonneg zero_le_two (potCoeffP_pos hp k).le))
    (mul_nonneg (by linarith : 0 ≤ (p : ℝ) - 1) (sq_nonneg σ))
  rw [mul_assoc]
  refine hmul.trans ?_
  have hrpow : Y ^ (((p : ℝ) - 1) / D) / Y ^ ((4 * (p : ℝ)) / D) = Y⁻¹ := by
    rw [← Real.rpow_sub hY_pos, show ((p : ℝ) - 1) / D - (4 * (p : ℝ)) / D = -1 by
      dsimp [D]; field_simp [hD_pos.ne']; ring, Real.rpow_neg_one]
  have heq : ((p : ℝ) - 1) * σ ^ 2 * (2 * potCoeffP p k *
        (((p : ℝ) - 1) * (16 * (((p - 1).factorial : ℝ) ^ 2) / Y ^ ((4 * (p : ℝ)) / D)))) =
      32 * (((p : ℝ) - 1) ^ 2 * ((p - 1).factorial : ℝ) ^ 2) * σ ^ 2 * Y⁻¹ := by
    rw [potCoeffP_def p k, ← hrpow]; dsimp only [Y, D]; ring
  rw [heq]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hp1_sq (by norm_num)) (sq_nonneg _))
    (inv_nonneg.mpr hY_pos.le)).trans_eq (by ring)

private lemma rateP_step_error_le {L_1 L_p σ : ℝ} {p : ℕ} (hp : 2 ≤ p) (k : ℕ) :
    (L_1 / 2) * (etaP p k) ^ 2 +
      ((p : ℝ) + 1) * (etaP p k) ^ 2 / (potCoeffP p k * ∑ t : Fin (p - 1), thetaP p k t) +
      ((p : ℝ) * L_p ^ 2 * (etaP p k) ^ (2 * p) * potCoeffP p (k + 1) /
        (((p.factorial : ℝ) ^ 2) * ∑ t : Fin (p - 1), thetaP p k t)) *
        (1 + ∑ t : Fin (p - 1), (thetaP p k t) ^ 2 / (gammaP p k t) ^ (2 * p)) +
      ((p : ℝ) - 1) * σ ^ 2 * potCoeffP p (k + 1) * ∑ t : Fin (p - 1), (thetaP p k t) ^ 2 ≤
      (L_1 / 2) * ((k : ℝ) + p) ^ (-(4 * (p : ℝ) + 2) / (3 * (p : ℝ) + 1)) +
      (4 * (p : ℝ) * L_p ^ 2 / (p.factorial : ℝ) ^ 2) *
        ((k : ℝ) + p) ^ (-(4 * (p : ℝ) ^ 2 - (p : ℝ) + 1) / (3 * (p : ℝ) + 1)) +
      2 * ((p : ℝ) + 1 + 32 * (p : ℝ) ^ (2 * p) * L_p ^ 2 +
        16 * (p.factorial : ℝ) ^ 2 * σ ^ 2) * ((k : ℝ) + p)⁻¹ := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  let Y : ℝ := (k : ℝ) + p
  let D : ℝ := 3 * (p : ℝ) + 1
  have hY_pos : 0 < Y := by dsimp [Y]; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hD_pos : 0 < D := by dsimp [D]; positivity
  let S : ℝ := ∑ t : Fin (p - 1), thetaP p k t
  obtain ⟨hS_low, _, hS_mem⟩ := thetaP_sum_mem hp k
  change (1 / 2 : ℝ) * Y ^ (-(2 * (p : ℝ)) / D) ≤ S at hS_low
  change S ∈ Set.Ioo 0 1 at hS_mem
  have hp_succ := potCoeffP_succ_le_two_mul hp k
  have hp_pos := potCoeffP_pos hp k
  have heta2 : (etaP p k) ^ 2 = Y ^ (-(4 * (p : ℝ) + 2) / D) := by
    have hexp : -((2 * (p : ℝ) + 1) / D) * (2 : ℕ) = -(4 * (p : ℝ) + 2) / D := by
      dsimp [D]; field_simp [hD_pos.ne']; ring
    rw [etaP_def]; change (Y ^ (-((2 * (p : ℝ) + 1) / D))) ^ 2 = _
    rw [← Real.rpow_natCast, ← Real.rpow_mul hY_pos.le, hexp]
  have heta2p : (etaP p k) ^ (2 * p) = Y ^ (-(4 * (p : ℝ) ^ 2 + 2 * (p : ℝ)) / D) := by
    have hexp : -((2 * (p : ℝ) + 1) / D) * ((2 * p : ℕ) : ℝ) =
        -(4 * (p : ℝ) ^ 2 + 2 * (p : ℝ)) / D := by
      dsimp [D]; push_cast; field_simp [hD_pos.ne']; ring
    rw [etaP_def]; change (Y ^ (-((2 * (p : ℝ) + 1) / D))) ^ (2 * p) = _
    rw [← Real.rpow_natCast, ← Real.rpow_mul hY_pos.le, hexp]
  have hpot : potCoeffP p k = Y ^ (((p : ℝ) - 1) / D) := potCoeffP_def p k
  have ht2 : ((p : ℝ) + 1) * (etaP p k) ^ 2 / (potCoeffP p k * S) ≤
      2 * ((p : ℝ) + 1) * Y⁻¹ := by
    have hden : (1 / 2 : ℝ) * Y ^ (-(2 * (p : ℝ) - ((p : ℝ) - 1)) / D) ≤ potCoeffP p k * S := by
      refine (mul_le_mul_of_nonneg_left hS_low hp_pos.le).trans_eq' ?_
      rw [hpot, show Y ^ (((p : ℝ) - 1) / D) * ((1 / 2 : ℝ) * Y ^ (-(2 * (p : ℝ)) / D)) =
          (1 / 2 : ℝ) * (Y ^ (((p : ℝ) - 1) / D) * Y ^ (-(2 * (p : ℝ)) / D)) by ring,
        ← Real.rpow_add hY_pos]
      congr 2; ring
    have hfrac : ((p : ℝ) + 1) * (etaP p k) ^ 2 / (potCoeffP p k * S) ≤
        ((p : ℝ) + 1) * Y ^ (-(4 * (p : ℝ) + 2) / D) /
          ((1 / 2 : ℝ) * Y ^ (-(2 * (p : ℝ) - ((p : ℝ) - 1)) / D)) := by
      rw [heta2]; exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden
    refine hfrac.trans_eq ?_
    rw [show ((p : ℝ) + 1) * Y ^ (-(4 * (p : ℝ) + 2) / D) /
          ((1 / 2 : ℝ) * Y ^ (-(2 * (p : ℝ) - ((p : ℝ) - 1)) / D)) =
        2 * ((p : ℝ) + 1) * (Y ^ (-(4 * (p : ℝ) + 2) / D) /
          Y ^ (-(2 * (p : ℝ) - ((p : ℝ) - 1)) / D)) by ring, ← Real.rpow_sub hY_pos,
      show -(4 * (p : ℝ) + 2) / D - -(2 * (p : ℝ) - ((p : ℝ) - 1)) / D = -1 by
        dsimp [D]; field_simp [hD_pos.ne']; ring, Real.rpow_neg_one]
  have hT3_pref : (p : ℝ) * L_p ^ 2 * (etaP p k) ^ (2 * p) * potCoeffP p (k + 1) /
      (((p.factorial : ℝ) ^ 2) * S) ≤
      (4 * (p : ℝ) * L_p ^ 2 / (p.factorial : ℝ) ^ 2) *
        Y ^ (-(4 * (p : ℝ) ^ 2 - (p : ℝ) + 1) / D) := by
    have hnum : (p : ℝ) * L_p ^ 2 * (etaP p k) ^ (2 * p) * potCoeffP p (k + 1) ≤
        2 * (p : ℝ) * L_p ^ 2 * Y ^ (-(4 * (p : ℝ) ^ 2 + 2 * (p : ℝ)) / D) *
          Y ^ (((p : ℝ) - 1) / D) := by
      rw [heta2p, ← hpot]
      exact (mul_le_mul_of_nonneg_left hp_succ (by positivity)).trans_eq (by ring)
    have hdiv := div_le_div₀ (by positivity) hnum
      (by positivity : 0 < (p.factorial : ℝ) ^ 2 * ((1 / 2 : ℝ) * Y ^ (-(2 * (p : ℝ)) / D)))
      (mul_le_mul_of_nonneg_left hS_low (sq_nonneg (p.factorial : ℝ)))
    refine hdiv.trans_eq ?_
    rw [show 2 * (p : ℝ) * L_p ^ 2 * Y ^ (-(4 * (p : ℝ) ^ 2 + 2 * (p : ℝ)) / D) *
          Y ^ (((p : ℝ) - 1) / D) /
          ((p.factorial : ℝ) ^ 2 * ((1 / 2 : ℝ) * Y ^ (-(2 * (p : ℝ)) / D))) =
        (4 * (p : ℝ) * L_p ^ 2 / (p.factorial : ℝ) ^ 2) *
          (Y ^ (-(4 * (p : ℝ) ^ 2 + 2 * (p : ℝ)) / D) * Y ^ (((p : ℝ) - 1) / D) /
            Y ^ (-(2 * (p : ℝ)) / D)) by ring,
      ← Real.rpow_add hY_pos, ← Real.rpow_sub hY_pos]
    congr 2; ring
  have hT3_prod : ((p : ℝ) * L_p ^ 2 * (etaP p k) ^ (2 * p) * potCoeffP p (k + 1) /
        (((p.factorial : ℝ) ^ 2) * S)) *
        ∑ t : Fin (p - 1), (thetaP p k t) ^ 2 / (gammaP p k t) ^ (2 * p) ≤
      2 * (32 * (p : ℝ) ^ (2 * p) * L_p ^ 2) * Y⁻¹ := by
    have hmul := mul_le_mul hT3_pref (rateP_step_t3_sum_le hp k)
      (Finset.sum_nonneg fun t _ ↦ div_nonneg (sq_nonneg _)
        (pow_nonneg (gammaP_mem_Ioo hp k t).1.le _)) (by positivity)
    refine hmul.trans ?_
    have hfac_p : (p.factorial : ℝ) = (p : ℝ) * ((p - 1).factorial : ℝ) := by
      exact_mod_cast (Nat.mul_factorial_pred (by omega : p ≠ 0)).symm
    have hcoeff_eq : (4 * (p : ℝ) * L_p ^ 2 / (p.factorial : ℝ) ^ 2) *
          (16 * (((p - 1).factorial : ℝ) ^ 2) * (p : ℝ) ^ (2 * p - 1)) =
        64 * (p : ℝ) ^ (2 * p - 2) * L_p ^ 2 := by
      have hpow_split : (p : ℝ) ^ (2 * p - 1) = (p : ℝ) * (p : ℝ) ^ (2 * p - 2) := by
        rw [← pow_succ']; congr 1; omega
      rw [hfac_p, hpow_split]
      field_simp [(by positivity : (p : ℝ) ≠ 0), (by positivity : ((p - 1).factorial : ℝ) ≠ 0)]
      ring
    have hrpow_inv : Y ^ (-(4 * (p : ℝ) ^ 2 - (p : ℝ) + 1) / D) *
        Y ^ ((4 * (p : ℝ) ^ 2 - 4 * (p : ℝ)) / D) = Y⁻¹ := by
      rw [← Real.rpow_add hY_pos, show -(4 * (p : ℝ) ^ 2 - (p : ℝ) + 1) / D +
        (4 * (p : ℝ) ^ 2 - 4 * (p : ℝ)) / D = -1 by
          dsimp [D]; field_simp [hD_pos.ne']; ring, Real.rpow_neg_one]
    have hrew : (4 * (p : ℝ) * L_p ^ 2 / (p.factorial : ℝ) ^ 2) *
          Y ^ (-(4 * (p : ℝ) ^ 2 - (p : ℝ) + 1) / D) *
          (16 * (((p - 1).factorial : ℝ) ^ 2) * (p : ℝ) ^ (2 * p - 1) *
            Y ^ ((4 * (p : ℝ) ^ 2 - 4 * (p : ℝ)) / D)) =
        (64 * (p : ℝ) ^ (2 * p - 2) * L_p ^ 2) * Y⁻¹ := by
      calc _ = (4 * (p : ℝ) * L_p ^ 2 / (p.factorial : ℝ) ^ 2) *
            (16 * (((p - 1).factorial : ℝ) ^ 2) * (p : ℝ) ^ (2 * p - 1)) *
            (Y ^ (-(4 * (p : ℝ) ^ 2 - (p : ℝ) + 1) / D) *
              Y ^ ((4 * (p : ℝ) ^ 2 - 4 * (p : ℝ)) / D)) := by ring
        _ = _ := by rw [hcoeff_eq, hrpow_inv]
    rw [show ((k : ℝ) + p) = Y from rfl, hrew]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (by omega) :
        (p : ℝ) ^ (2 * p - 2) ≤ (p : ℝ) ^ (2 * p)) (by norm_num)) (sq_nonneg _))
      (inv_nonneg.mpr hY_pos.le)).trans_eq (by ring)
  have ht1 : (L_1 / 2) * (etaP p k) ^ 2 = (L_1 / 2) * Y ^ (-(4 * (p : ℝ) + 2) / D) := by
    rw [heta2]
  have ht4 := rateP_step_t4_le σ hp k
  rw [mul_add, mul_one]
  dsimp only [S, Y, D] at ht1 ht2 hT3_pref hT3_prod ⊢
  linarith [ht1, ht2, hT3_pref, hT3_prod, ht4]

private lemma rateP_series_sum_le {L_1 L_p : ℝ} (hL1 : 0 ≤ L_1) {p K : ℕ} (hp : 2 ≤ p)
    (hK : 1 ≤ K) :
    ∑ k ∈ Finset.range K,
      ((L_1 / 2) * ((k : ℝ) + p) ^ (-(4 * (p : ℝ) + 2) / (3 * (p : ℝ) + 1)) +
        (4 * (p : ℝ) * L_p ^ 2 / (p.factorial : ℝ) ^ 2) *
          ((k : ℝ) + p) ^ (-(4 * (p : ℝ) ^ 2 - (p : ℝ) + 1) / (3 * (p : ℝ) + 1))) ≤
      3 * L_1 / 2 + 7 * L_p ^ 2 / (p.factorial : ℝ) ^ 2 ∧
    ∑ k ∈ Finset.range K, ((k : ℝ) + p)⁻¹ ≤
      Real.log (2 * (K : ℝ) / (2 * (p : ℝ) - 1) + 1) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hD_pos : (0 : ℝ) < 3 * (p : ℝ) + 1 := by positivity
  have hp_half : (1 : ℝ) ≤ (p : ℝ) - 1 / 2 := by linarith
  have hreindex : ∀ f : ℝ → ℝ,
      ∑ k ∈ Finset.range K, f ((k : ℝ) + p) = ∑ m ∈ Finset.Icc p (K + p - 1), f (m : ℝ) :=
    fun f ↦ Finset.sum_bij (fun k _ ↦ k + p)
      (fun k hk ↦ Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hk; omega⟩)
      (fun _ _ _ _ h ↦ by omega)
      (fun m hm ↦ by rw [Finset.mem_Icc] at hm; exact ⟨m - p, Finset.mem_range.mpr (by omega),
        by omega⟩) fun k _ ↦ by push_cast; rfl
  have hsum1 : ∑ k ∈ Finset.range K,
      (L_1 / 2) * ((k : ℝ) + p) ^ (-(4 * (p : ℝ) + 2) / (3 * (p : ℝ) + 1)) ≤ 3 * L_1 / 2 := by
    rw [← Finset.mul_sum, hreindex (fun τ ↦ τ ^ (-(4 * (p : ℝ) + 2) / (3 * (p : ℝ) + 1)))]
    let α : ℝ := (4 * (p : ℝ) + 2) / (3 * (p : ℝ) + 1)
    have hα_gt : 1 < α := by dsimp [α]; rw [one_lt_div hD_pos]; linarith
    simp_rw [show ∀ m : ℕ, ((m : ℝ) ^ (-(4 * (p : ℝ) + 2) / (3 * (p : ℝ) + 1))) = (m : ℝ) ^ (-α)
      from fun m ↦ by congr 1; dsimp [α]; ring]
    have hbd := sum_Icc_rpow_neg_le_of_one_lt (a := p) (b := K + p - 1) (by omega) (by omega) hα_gt
    have hpow1 : ((p : ℝ) - 1 / 2) ^ (1 - α) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hp_half (by linarith)
    have hαm1 : α - 1 = ((p : ℝ) + 1) / (3 * (p : ℝ) + 1) := by
      dsimp [α]; field_simp [hD_pos.ne']; ring
    have hdiv3 : ((p : ℝ) - 1 / 2) ^ (1 - α) / (α - 1) ≤ 3 :=
      (div_le_div_of_nonneg_right hpow1 (by linarith)).trans <|
        (by rw [hαm1, one_div_div, div_le_iff₀ (by positivity)]; linarith)
    exact (mul_le_mul_of_nonneg_left (hbd.trans hdiv3) (by positivity)).trans_eq (by ring)
  have hsum2 : ∑ k ∈ Finset.range K,
      (4 * (p : ℝ) * L_p ^ 2 / (p.factorial : ℝ) ^ 2) *
        ((k : ℝ) + p) ^ (-(4 * (p : ℝ) ^ 2 - (p : ℝ) + 1) / (3 * (p : ℝ) + 1)) ≤
      7 * L_p ^ 2 / (p.factorial : ℝ) ^ 2 := by
    rw [← Finset.mul_sum,
      hreindex (fun τ ↦ τ ^ (-(4 * (p : ℝ) ^ 2 - (p : ℝ) + 1) / (3 * (p : ℝ) + 1)))]
    let β : ℝ := (4 * (p : ℝ) ^ 2 - (p : ℝ) + 1) / (3 * (p : ℝ) + 1)
    have hβ_gt : 1 < β := by dsimp [β]; rw [one_lt_div hD_pos]; nlinarith
    simp_rw [show ∀ m : ℕ, ((m : ℝ) ^ (-(4 * (p : ℝ) ^ 2 - (p : ℝ) + 1) / (3 * (p : ℝ) + 1))) =
      (m : ℝ) ^ (-β) from fun m ↦ by congr 1; dsimp [β]; ring]
    have hbd := sum_Icc_rpow_neg_le_of_one_lt (a := p) (b := K + p - 1) (by omega) (by omega) hβ_gt
    have hpow1 : ((p : ℝ) - 1 / 2) ^ (1 - β) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hp_half (by linarith)
    have hβm1 : β - 1 = 4 * (p : ℝ) * ((p : ℝ) - 1) / (3 * (p : ℝ) + 1) := by
      dsimp [β]; field_simp [hD_pos.ne']; ring
    have hdiv7 : (4 * (p : ℝ)) * (((p : ℝ) - 1 / 2) ^ (1 - β) / (β - 1)) ≤ 7 := by
      have h1 : ((p : ℝ) - 1 / 2) ^ (1 - β) / (β - 1) ≤ (3 * (p : ℝ) + 1) /
          (4 * (p : ℝ) * ((p : ℝ) - 1)) :=
        (div_le_div_of_nonneg_right hpow1 (by linarith)).trans_eq (by rw [hβm1, one_div_div])
      calc (4 * (p : ℝ)) * (((p : ℝ) - 1 / 2) ^ (1 - β) / (β - 1))
          ≤ (4 * (p : ℝ)) * ((3 * (p : ℝ) + 1) / (4 * (p : ℝ) * ((p : ℝ) - 1))) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (3 * (p : ℝ) + 1) / ((p : ℝ) - 1) := by
            field_simp [(by positivity : (p : ℝ) ≠ 0), (by linarith : (p : ℝ) - 1 ≠ 0)]
        _ ≤ 7 := by rw [div_le_iff₀ (by linarith)]; linarith
    have hmul := mul_le_mul_of_nonneg_left hbd
      (by positivity : 0 ≤ 4 * (p : ℝ) * L_p ^ 2 / (p.factorial : ℝ) ^ 2)
    rw [show 4 * (p : ℝ) * L_p ^ 2 / (p.factorial : ℝ) ^ 2 *
          (((p : ℝ) - 1 / 2) ^ (1 - β) / (β - 1)) =
        (4 * (p : ℝ) * (((p : ℝ) - 1 / 2) ^ (1 - β) / (β - 1))) *
          (L_p ^ 2 / (p.factorial : ℝ) ^ 2) by ring] at hmul
    exact hmul.trans ((mul_le_mul_of_nonneg_right hdiv7 (by positivity)).trans_eq (by ring))
  have hsum_inv : ∑ k ∈ Finset.range K, ((k : ℝ) + p)⁻¹ ≤
      Real.log (2 * (K : ℝ) / (2 * (p : ℝ) - 1) + 1) := by
    rw [hreindex (fun τ ↦ τ⁻¹)]
    refine (sum_Icc_inv_le (a := p) (b := K + p - 1) (by omega) (by omega)).trans_eq ?_
    have hKp_cast : ((K + p - 1 : ℕ) : ℝ) = (K : ℝ) + (p : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ K + p), Nat.cast_add, Nat.cast_one]
    have hden_pos : (0 : ℝ) < (p : ℝ) - 1 / 2 := by linarith
    have hK1_r : (1 : ℝ) ≤ K := by exact_mod_cast hK
    rw [hKp_cast, ← Real.log_div (by linarith) hden_pos.ne']
    congr 1
    have h2p1 : 2 * (p : ℝ) - 1 ≠ 0 := by linarith
    rw [div_add_one h2p1, div_eq_div_iff hden_pos.ne' h2p1]; ring
  refine ⟨?_, hsum_inv⟩
  rw [Finset.sum_add_distrib]
  exact add_le_add hsum1 hsum2

private lemma rateP_pot0_le {E Ω Ξ : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {f : E → ℝ} {gradf : E → E} {L_1 σ : ℝ} {p : ℕ} (hp : 2 ≤ p)
    (hf1 : TauCeti.HasLipschitzGrad L_1 f gradf)
    {G : E → Ξ → E} {ν : Measure Ξ} [IsProbabilityMeasure ν]
    (hG : IsUnbiasedBoundedVar G gradf ν σ) (hG_meas : Measurable (Function.uncurry G))
    (x0 : E) {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ξ : ℕ → Ω → Ξ} (hξ_meas : ∀ k, Measurable (ξ k))
    (hξ_law : ∀ k, Measure.map (ξ k) μ = ν) (hξ_ind : iIndepFun ξ μ) :
    ∫ ω, potP f gradf G x0 (p - 1) (etaP p) (gammaP p) (thetaP p) ξ (potCoeffP p) 0 ω ∂μ ≤
      f x0 + (p : ℝ) * σ ^ 2 := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hD_pos : (0 : ℝ) < 3 * (p : ℝ) + 1 := by positivity
  have hm_int : Integrable (fun ω ↦
      ‖sfomM G x0 (p - 1) (etaP p) (gammaP p) (thetaP p) ξ 0 ω - gradf x0‖ ^ 2) μ := by
    simpa only [sfomX_zero] using integrable_sfomM_sub_gradf_sq hf1 hG hG_meas x0 (p - 1)
      (etaP_pos hp) (fun j t ↦ (gammaP_mem_Ioo hp j t).1) (thetaP p) hξ_meas hξ_law hξ_ind 0
  have hP0_eq :
      ∫ ω, potP f gradf G x0 (p - 1) (etaP p) (gammaP p) (thetaP p) ξ (potCoeffP p) 0 ω ∂μ =
      f x0 + potCoeffP p 0 *
        ∫ ω, ‖sfomM G x0 (p - 1) (etaP p) (gammaP p) (thetaP p) ξ 0 ω - gradf x0‖ ^ 2 ∂μ := by
    simp_rw [show ∀ ω, potP f gradf G x0 (p - 1) (etaP p) (gammaP p) (thetaP p) ξ
        (potCoeffP p) 0 ω = f x0 + potCoeffP p 0 *
        ‖sfomM G x0 (p - 1) (etaP p) (gammaP p) (thetaP p) ξ 0 ω - gradf x0‖ ^ 2
      from fun ω ↦ by simp only [potP_def, sfomX_zero]]
    rw [integral_add (integrable_const _) (hm_int.const_mul _),
      integral_const, probReal_univ, one_smul, integral_const_mul]
  have hsig := integral_sfomM_zero_sub_grad_sq_le hG hG_meas x0 (by omega : 0 < p - 1)
    (etaP p) (gammaP p) (thetaP p) hξ_meas hξ_law
  have hp0_le : potCoeffP p 0 ≤ (p : ℝ) := by
    simp only [potCoeffP_def, Nat.cast_zero, zero_add]
    exact Real.rpow_le_self_of_one_le (by linarith) (by rw [div_le_one hD_pos]; linarith)
  have hp0_mul := mul_le_mul hp0_le hsig (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity)
  linarith [hP0_eq, hp0_mul]

private lemma rateP_potK_ge {E Ω Ξ : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {f : E → ℝ} {gradf : E → E} {f_low L_1 σ : ℝ} {p : ℕ} (hp : 2 ≤ p)
    (hf_low : ∀ x, f_low ≤ f x) (hf1 : TauCeti.HasLipschitzGrad L_1 f gradf)
    {G : E → Ξ → E} {ν : Measure Ξ} [IsProbabilityMeasure ν]
    (hG : IsUnbiasedBoundedVar G gradf ν σ) (hG_meas : Measurable (Function.uncurry G))
    (x0 : E) {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ξ : ℕ → Ω → Ξ} (hξ_meas : ∀ k, Measurable (ξ k))
    (hξ_law : ∀ k, Measure.map (ξ k) μ = ν) (hξ_ind : iIndepFun ξ μ) (K : ℕ) :
    f_low ≤
      ∫ ω, potP f gradf G x0 (p - 1) (etaP p) (gammaP p) (thetaP p) ξ (potCoeffP p) K ω ∂μ := by
  have hP_int : Integrable
      (potP f gradf G x0 (p - 1) (etaP p) (gammaP p) (thetaP p) ξ (potCoeffP p) K) μ :=
    (integrable_f_sfomX (μ := μ) hf1 G hG_meas x0 (p - 1) (etaP_pos hp)
      (gammaP p) (thetaP p) hξ_meas K).add
      ((integrable_sfomM_sub_gradf_sq (μ := μ) hf1 hG hG_meas x0 (p - 1) (etaP_pos hp)
        (fun j t ↦ (gammaP_mem_Ioo hp j t).1) (thetaP p) hξ_meas hξ_law hξ_ind K).const_mul
        (potCoeffP p K))
  have hpt : ∀ ω, f_low ≤ potP f gradf G x0 (p - 1) (etaP p) (gammaP p) (thetaP p) ξ
      (potCoeffP p) K ω := fun ω ↦ by
    simp only [potP_def]
    linarith [hf_low (sfomX G x0 (p - 1) (etaP p) (gammaP p) (thetaP p) ξ K ω),
      mul_nonneg (potCoeffP_pos hp K).le (sq_nonneg
        ‖sfomM G x0 (p - 1) (etaP p) (gammaP p) (thetaP p) ξ K ω -
          gradf (sfomX G x0 (p - 1) (etaP p) (gammaP p) (thetaP p) ξ K ω)‖)]
  have hint := integral_mono (integrable_const f_low) hP_int hpt
  rwa [integral_const, probReal_univ, one_smul] at hint

private lemma rateP_inv_etaP_le {p K : ℕ} (hp : 2 ≤ p) (hK : 2 * p ≤ K) :
    (K * etaP p (K - 1))⁻¹ ≤ 2 * (K : ℝ) ^ (-(p : ℝ) / (3 * (p : ℝ) + 1)) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hK1 : 1 ≤ K := by omega
  have hK_pos : (0 : ℝ) < K := by exact_mod_cast hK1
  have hD_pos : (0 : ℝ) < 3 * (p : ℝ) + 1 := by positivity
  have hK2p : 2 * (p : ℝ) ≤ K := by exact_mod_cast hK
  have hbase_le : ((K - 1 : ℕ) : ℝ) + p ≤ 2 * (K : ℝ) := by
    rw [Nat.cast_sub hK1, Nat.cast_one]; linarith
  have hexp_le : (2 * (p : ℝ) + 1) / (3 * (p : ℝ) + 1) ≤ 1 := by
    rw [div_le_one hD_pos]; linarith
  have hpow_le : (((K - 1 : ℕ) : ℝ) + p) ^ ((2 * (p : ℝ) + 1) / (3 * (p : ℝ) + 1)) ≤
      2 * (K : ℝ) ^ ((2 * (p : ℝ) + 1) / (3 * (p : ℝ) + 1)) := by
    calc (((K - 1 : ℕ) : ℝ) + p) ^ ((2 * (p : ℝ) + 1) / (3 * (p : ℝ) + 1))
        ≤ (2 * (K : ℝ)) ^ ((2 * (p : ℝ) + 1) / (3 * (p : ℝ) + 1)) :=
          Real.rpow_le_rpow (by positivity) hbase_le (by positivity)
      _ = (2 : ℝ) ^ ((2 * (p : ℝ) + 1) / (3 * (p : ℝ) + 1)) *
            (K : ℝ) ^ ((2 * (p : ℝ) + 1) / (3 * (p : ℝ) + 1)) :=
          Real.mul_rpow (by norm_num) hK_pos.le
      _ ≤ 2 * (K : ℝ) ^ ((2 * (p : ℝ) + 1) / (3 * (p : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le (by norm_num) hexp_le)
            (Real.rpow_nonneg hK_pos.le _)
  have hinv_eq : (K * etaP p (K - 1))⁻¹ =
      (((K - 1 : ℕ) : ℝ) + p) ^ ((2 * (p : ℝ) + 1) / (3 * (p : ℝ) + 1)) / (K : ℝ) := by
    simp only [etaP_def, mul_inv,
      Real.rpow_neg (by positivity : 0 ≤ ((K - 1 : ℕ) : ℝ) + p), inv_inv]; ring
  have hrpow_div : (K : ℝ) ^ ((2 * (p : ℝ) + 1) / (3 * (p : ℝ) + 1)) / (K : ℝ) =
      (K : ℝ) ^ (-(p : ℝ) / (3 * (p : ℝ) + 1)) := by
    conv_lhs => rhs; rw [← Real.rpow_one (K : ℝ)]
    rw [← Real.rpow_sub hK_pos]; congr 1; field_simp [hD_pos.ne']; ring
  rw [hinv_eq]
  exact (div_le_div_of_nonneg_right hpow_le hK_pos.le).trans_eq (by rw [← hrpow_div]; ring)

private lemma rateP_final_algebra {E : Type*} (f : E → ℝ) (x0 : E)
    {f_low L_1 L_p σ P0 PK B_sum S_grad : ℝ} {p K : ℕ} (hp : 2 ≤ p) (hK : 2 * p ≤ K)
    (hf_low : f_low ≤ f x0) (hL1 : 0 ≤ L_1)
    (hsum_step : etaP p (K - 1) * S_grad ≤ P0 - PK + B_sum)
    (hP0 : P0 ≤ f x0 + (p : ℝ) * σ ^ 2) (hPK : f_low ≤ PK)
    (hB_sum : B_sum ≤ 3 * L_1 / 2 + 7 * L_p ^ 2 / (p.factorial : ℝ) ^ 2 +
      2 * ((p : ℝ) + 1 + 32 * (p : ℝ) ^ (2 * p) * L_p ^ 2 +
        16 * (p.factorial : ℝ) ^ 2 * σ ^ 2) *
        Real.log (2 * (K : ℝ) / (2 * (p : ℝ) - 1) + 1)) :
    (1 / (K : ℝ)) * S_grad ≤ ratePConst f x0 f_low L_1 L_p σ p *
      (K : ℝ) ^ (-(p : ℝ) / (3 * (p : ℝ) + 1)) * Real.log K := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hK1 : 1 ≤ K := by omega
  have hK4_r : (4 : ℝ) ≤ K := by exact_mod_cast (by omega : 4 ≤ K)
  have hK_pos : (0 : ℝ) < K := by exact_mod_cast hK1
  have hlog_ge : 1 ≤ Real.log (2 * (K : ℝ) / (2 * (p : ℝ) - 1) + 1) := by
    have hexp1 : Real.exp 1 < 3 := by have := Real.exp_one_lt_d9; linarith
    have hK2p : 2 * (p : ℝ) ≤ K := by exact_mod_cast hK
    have h1 : (2 : ℝ) ≤ 2 * (K : ℝ) / (2 * (p : ℝ) - 1) := by
      rw [le_div_iff₀ (by linarith)]; nlinarith
    have harg : 3 ≤ 2 * (K : ℝ) / (2 * (p : ℝ) - 1) + 1 := by linarith
    exact (Real.log_exp 1 ▸ Real.log_lt_log (Real.exp_pos 1) (hexp1.trans_le harg)).le
  have hlog_le : Real.log (2 * (K : ℝ) / (2 * (p : ℝ) - 1) + 1) ≤ 2 * Real.log K := by
    have h1 : 2 * (K : ℝ) / (2 * (p : ℝ) - 1) ≤ 2 * (K : ℝ) :=
      div_le_self (by positivity) (by linarith)
    have harg_pos : 0 < 2 * (K : ℝ) / (2 * (p : ℝ) - 1) + 1 :=
      add_pos_of_nonneg_of_pos (div_nonneg (by positivity) (by linarith)) zero_lt_one
    have h2 := Real.log_le_log harg_pos (by nlinarith : 2 * (K : ℝ) / (2 * (p : ℝ) - 1) + 1 ≤ K ^ 2)
    rwa [Real.log_pow, Nat.cast_ofNat] at h2
  let A₀ : ℝ := f x0 - f_low + (p : ℝ) * σ ^ 2 + 3 * L_1 / 2 + 7 * L_p ^ 2 / (p.factorial : ℝ) ^ 2
  let C₀ : ℝ := 2 * ((p : ℝ) + 1 + 32 * (p : ℝ) ^ (2 * p) * L_p ^ 2 +
    16 * (p.factorial : ℝ) ^ 2 * σ ^ 2)
  have hfx0_low : 0 ≤ f x0 - f_low := sub_nonneg.mpr hf_low
  have hA0_nn : 0 ≤ A₀ := by dsimp [A₀]; positivity
  have hC0_nn : 0 ≤ C₀ := by dsimp [C₀]; positivity
  have hsum_bd : etaP p (K - 1) * S_grad ≤
      (A₀ + C₀) * Real.log (2 * (K : ℝ) / (2 * (p : ℝ) - 1) + 1) := by
    have h1 : P0 - PK + B_sum ≤ A₀ + C₀ * Real.log (2 * (K : ℝ) / (2 * (p : ℝ) - 1) + 1) := by
      dsimp only [A₀, C₀]; linarith [hP0, hPK, hB_sum]
    have h2 := le_mul_of_one_le_right hA0_nn hlog_ge
    linarith
  have hdiv_K : (1 / (K : ℝ)) * S_grad =
      (K * etaP p (K - 1))⁻¹ * (etaP p (K - 1) * S_grad) := by
    field_simp [hK_pos.ne', (etaP_pos hp (K - 1)).ne']
  have havg_le := hdiv_K ▸ mul_le_mul_of_nonneg_left hsum_bd (by positivity [etaP_pos hp (K - 1)])
  have hlog_nn := mul_nonneg (add_nonneg hA0_nn hC0_nn) (zero_le_one.trans hlog_ge)
  have h2_le := mul_le_mul_of_nonneg_left hlog_le (add_nonneg hA0_nn hC0_nn)
  have hrhs_eq :
      2 * (K : ℝ) ^ (-(p : ℝ) / (3 * (p : ℝ) + 1)) * ((A₀ + C₀) * (2 * Real.log K)) =
      ratePConst f x0 f_low L_1 L_p σ p *
        (K : ℝ) ^ (-(p : ℝ) / (3 * (p : ℝ) + 1)) * Real.log K := by
    rw [ratePConst_def]; dsimp only [A₀, C₀]; ring
  exact havg_le.trans ((mul_le_mul (rateP_inv_etaP_le hp hK) h2_le hlog_nn
    (mul_nonneg (by norm_num) (Real.rpow_nonneg hK_pos.le _))).trans_eq hrhs_eq)

/-- Average expected gradient norm rate `O(K^(-p/(3p+1)) * log K)` for the multi-extrapolated
momentum algorithm with `q = p - 1` extrapolations (`cor:rate-p`, `upbd-expec-gradfs-p`). -/
theorem rateP_avg_grad_norm_le {E Ω Ξ : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {f : E → ℝ} {gradf : E → E} {f_low L_1 L_p σ : ℝ} {p : ℕ} (hp : 2 ≤ p)
    (hf_low : ∀ x, f_low ≤ f x)
    (hf1 : TauCeti.HasLipschitzGrad L_1 f gradf)
    (hcdp : ContDiff ℝ p f) (hlipp : Optimization.HasLipschitzIteratedFDeriv f p L_p)
    {G : E → Ξ → E} {ν : Measure Ξ} [IsProbabilityMeasure ν]
    (hG : IsUnbiasedBoundedVar G gradf ν σ) (hG_meas : Measurable (Function.uncurry G))
    (x0 : E) {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ξ : ℕ → Ω → Ξ} (hξ_meas : ∀ k, Measurable (ξ k))
    (hξ_law : ∀ k, Measure.map (ξ k) μ = ν) (hξ_ind : iIndepFun ξ μ)
    {K : ℕ} (hK : 2 * p ≤ K) :
    (1 / (K : ℝ)) * ∑ k ∈ Finset.range K,
        ∫ ω, ‖gradf (sfomX G x0 (p - 1) (etaP p) (gammaP p) (thetaP p) ξ k ω)‖ ∂μ ≤
      ratePConst f x0 f_low L_1 L_p σ p *
        (K : ℝ) ^ (-(p : ℝ) / (3 * (p : ℝ) + 1)) * Real.log K := by
  have hK1 : 1 ≤ K := by omega
  let x : ℕ → Ω → E := sfomX G x0 (p - 1) (etaP p) (gammaP p) (thetaP p) ξ
  let potInt : ℕ → ℝ := fun k ↦
    ∫ ω, potP f gradf G x0 (p - 1) (etaP p) (gammaP p) (thetaP p) ξ (potCoeffP p) k ω ∂μ
  let B : ℕ → ℝ := fun k ↦
    (L_1 / 2) * (etaP p k) ^ 2 +
      ((p : ℝ) + 1) * (etaP p k) ^ 2 / (potCoeffP p k * ∑ t : Fin (p - 1), thetaP p k t) +
      ((p : ℝ) * L_p ^ 2 * (etaP p k) ^ (2 * p) * potCoeffP p (k + 1) /
        (((p.factorial : ℝ) ^ 2) * ∑ t : Fin (p - 1), thetaP p k t)) *
        (1 + ∑ t : Fin (p - 1), (thetaP p k t) ^ 2 / (gammaP p k t) ^ (2 * p)) +
      ((p : ℝ) - 1) * σ ^ 2 * potCoeffP p (k + 1) * ∑ t : Fin (p - 1), (thetaP p k t) ^ 2
  have hstep : ∀ k, etaP p k * ∫ ω, ‖gradf (x k ω)‖ ∂μ ≤ potInt k - potInt (k + 1) + B k := by
    intro k
    have hd := potP_integral_descent hp hf1 hcdp hlipp hG hG_meas x0 (etaP_pos hp)
      (fun j t ↦ (gammaP_mem_Ioo hp j t).1) (thetaP_lss hp)
      (fun j ↦ (thetaP_sum_mem hp j).2.2) (potCoeffP_pos hp) (potCoeffP_recurrence hp)
      hξ_meas hξ_law hξ_ind k
    dsimp only [potInt, x, B]; linarith [hd]
  have hsum_step : etaP p (K - 1) * ∑ k ∈ Finset.range K, ∫ ω, ‖gradf (x k ω)‖ ∂μ ≤
      potInt 0 - potInt K + ∑ k ∈ Finset.range K, B k := by
    have hlow : etaP p (K - 1) * ∑ k ∈ Finset.range K, ∫ ω, ‖gradf (x k ω)‖ ∂μ ≤
        ∑ k ∈ Finset.range K, etaP p k * ∫ ω, ‖gradf (x k ω)‖ ∂μ := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_right
        (etaP_antitone hp (by rw [Finset.mem_range] at hk; omega))
        (integral_nonneg fun _ ↦ norm_nonneg _)
    have htel : ∑ k ∈ Finset.range K, (potInt k - potInt (k + 1) + B k) =
        potInt 0 - potInt K + ∑ k ∈ Finset.range K, B k := by
      rw [Finset.sum_add_distrib, Finset.sum_range_sub' potInt K]
    exact hlow.trans ((Finset.sum_le_sum fun k _ ↦ hstep k).trans_eq htel)
  have hB_sum : ∑ k ∈ Finset.range K, B k ≤
      3 * L_1 / 2 + 7 * L_p ^ 2 / (p.factorial : ℝ) ^ 2 +
      2 * ((p : ℝ) + 1 + 32 * (p : ℝ) ^ (2 * p) * L_p ^ 2 +
        16 * (p.factorial : ℝ) ^ 2 * σ ^ 2) *
        Real.log (2 * (K : ℝ) / (2 * (p : ℝ) - 1) + 1) := by
    let C : ℝ := 2 * ((p : ℝ) + 1 + 32 * (p : ℝ) ^ (2 * p) * L_p ^ 2 +
      16 * (p.factorial : ℝ) ^ 2 * σ ^ 2)
    have hpt : ∑ k ∈ Finset.range K, B k ≤ ∑ k ∈ Finset.range K,
          ((L_1 / 2) * ((k : ℝ) + p) ^ (-(4 * (p : ℝ) + 2) / (3 * (p : ℝ) + 1)) +
            (4 * (p : ℝ) * L_p ^ 2 / (p.factorial : ℝ) ^ 2) *
              ((k : ℝ) + p) ^ (-(4 * (p : ℝ) ^ 2 - (p : ℝ) + 1) / (3 * (p : ℝ) + 1))) +
        C * ∑ k ∈ Finset.range K, ((k : ℝ) + p)⁻¹ := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun k _ ↦ rateP_step_error_le hp k
    obtain ⟨hs1, hs2⟩ := rateP_series_sum_le hf1.nonneg (L_p := L_p) hp hK1
    exact hpt.trans (add_le_add hs1 (mul_le_mul_of_nonneg_left hs2 (by dsimp [C]; positivity)))
  exact rateP_final_algebra f x0 hp hK (hf_low x0) hf1.nonneg hsum_step
    (rateP_pot0_le hp hf1 hG hG_meas x0 hξ_meas hξ_law hξ_ind)
    (rateP_potK_ge hp hf_low hf1 hG hG_meas x0 hξ_meas hξ_law hξ_ind K) hB_sum

/-- Product-measure realization of `rateP_avg_grad_norm_le` on `μ.prod (uniformFinMeasure K hK)`
with zero external stopping-variable hypotheses (`cor:rate-p`). -/
theorem rateP_prod_uniform_le {E Ω Ξ : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {f : E → ℝ} {gradf : E → E} {f_low L_1 L_p σ : ℝ} {p : ℕ} (hp : 2 ≤ p)
    (hf_low : ∀ x, f_low ≤ f x)
    (hf1 : TauCeti.HasLipschitzGrad L_1 f gradf)
    (hcdp : ContDiff ℝ p f) (hlipp : Optimization.HasLipschitzIteratedFDeriv f p L_p)
    {G : E → Ξ → E} {ν : Measure Ξ} [IsProbabilityMeasure ν]
    (hG : IsUnbiasedBoundedVar G gradf ν σ) (hG_meas : Measurable (Function.uncurry G))
    (x0 : E) {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ξ : ℕ → Ω → Ξ} (hξ_meas : ∀ k, Measurable (ξ k))
    (hξ_law : ∀ k, Measure.map (ξ k) μ = ν) (hξ_ind : iIndepFun ξ μ)
    {K : ℕ} (hK : 2 * p ≤ K) :
    ∫ r, ‖gradf (sfomX G x0 (p - 1) (etaP p) (gammaP p) (thetaP p) ξ r.2 r.1)‖
        ∂(μ.prod (uniformFinMeasure K (by omega : 1 ≤ K))) ≤
      ratePConst f x0 f_low L_1 L_p σ p *
        (K : ℝ) ^ (-(p : ℝ) / (3 * (p : ℝ) + 1)) * Real.log K := by
  have hK1 : 1 ≤ K := by omega
  have hV_int : ∀ k < K, Integrable
      (fun ω ↦ ‖gradf (sfomX G x0 (p - 1) (etaP p) (gammaP p) (thetaP p) ξ k ω)‖) μ :=
    fun k _ ↦ integrable_gradf_sfomX_norm (μ := μ) hf1 G hG_meas x0 (p - 1)
      (etaP_pos hp) (gammaP p) (thetaP p) hξ_meas k
  have hprod := integral_prod_uniformFinMeasure (P := μ) hK1
    (V := fun k ω ↦ ‖gradf (sfomX G x0 (p - 1) (etaP p) (gammaP p) (thetaP p) ξ k ω)‖) hV_int
  rw [hprod, ← one_div]
  exact rateP_avg_grad_norm_le hp hf_low hf1 hcdp hlipp hG hG_meas x0 hξ_meas hξ_law hξ_ind hK

/-- Randomized-stopping gradient norm rate for the multi-extrapolated momentum algorithm with
`q = p - 1` extrapolations (`cor:rate-p`, `upbd-expec-kappa-gradfs-p`). -/
theorem rateP_stopping_le {E Ω Ξ : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {f : E → ℝ} {gradf : E → E} {f_low L_1 L_p σ : ℝ} {p : ℕ} (hp : 2 ≤ p)
    (hf_low : ∀ x, f_low ≤ f x)
    (hf1 : TauCeti.HasLipschitzGrad L_1 f gradf)
    (hcdp : ContDiff ℝ p f) (hlipp : Optimization.HasLipschitzIteratedFDeriv f p L_p)
    {G : E → Ξ → E} {ν : Measure Ξ} [IsProbabilityMeasure ν]
    (hG : IsUnbiasedBoundedVar G gradf ν σ) (hG_meas : Measurable (Function.uncurry G))
    (x0 : E) {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ξ : ℕ → Ω → Ξ} (hξ_meas : ∀ k, Measurable (ξ k))
    (hξ_law : ∀ k, Measure.map (ξ k) μ = ν) (hξ_ind : iIndepFun ξ μ)
    {K : ℕ} (hK : 2 * p ≤ K)
    {R : Ω → Fin K} (hR : Measurable R)
    (hR_unif : ∀ k : Fin K, μ {ω | R ω = k} = (K : ℝ≥0∞)⁻¹)
    (hind : ∀ k : Fin K, IndepFun R
      (fun ω ↦ ‖gradf (sfomX G x0 (p - 1) (etaP p) (gammaP p) (thetaP p) ξ k ω)‖) μ) :
    ∫ ω, ‖gradf (sfomX G x0 (p - 1) (etaP p) (gammaP p) (thetaP p) ξ (R ω) ω)‖ ∂μ ≤
      ratePConst f x0 f_low L_1 L_p σ p *
        (K : ℝ) ^ (-(p : ℝ) / (3 * (p : ℝ) + 1)) * Real.log K := by
  have hK_pos : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hV_int : ∀ k < K, Integrable
      (fun ω ↦ ‖gradf (sfomX G x0 (p - 1) (etaP p) (gammaP p) (thetaP p) ξ k ω)‖) μ :=
    fun k _ ↦ integrable_gradf_sfomX_norm (μ := μ) hf1 G hG_meas x0 (p - 1)
      (etaP_pos hp) (gammaP p) (thetaP p) hξ_meas k
  have hR_law : ∀ k : Fin K, μ {ω | R ω = k} = ENNReal.ofReal (1 / (K : ℝ)) := fun k ↦ by
    rw [hR_unif k, one_div, ENNReal.ofReal_inv_of_pos hK_pos, ENNReal.ofReal_natCast]
  have hstop := integral_stopping_eq_weighted_avg
    (V := fun k ω ↦ ‖gradf (sfomX G x0 (p - 1) (etaP p) (gammaP p) (thetaP p) ξ k ω)‖)
    (p := fun _ ↦ 1 / (K : ℝ)) hR (fun _ _ ↦ by positivity) hR_law hV_int hind
  rw [hstop, ← Finset.mul_sum]
  exact rateP_avg_grad_norm_le hp hf_low hf1 hcdp hlipp hG hG_meas x0 hξ_meas hξ_law hξ_ind hK

private lemma rateP_rpow_log_le_eps {E : Type*} (f : E → ℝ) (x0 : E)
    {f_low L_1 L_p σ ε : ℝ} {p K : ℕ} (hp : 2 ≤ p)
    (hf_low : f_low ≤ f x0) (hL1 : 0 ≤ L_1)
    (hε : ε ∈ Set.Ioo 0 1)
    (hK_log : (((6 * (p : ℝ) + 2) * ratePConst f x0 f_low L_1 L_p σ p / ((p : ℝ) * ε)) *
      Real.log ((6 * (p : ℝ) + 2) * ratePConst f x0 f_low L_1 L_p σ p / ((p : ℝ) * ε))) ^
      ((3 * (p : ℝ) + 1) / (p : ℝ)) ≤ K) :
    ratePConst f x0 f_low L_1 L_p σ p *
      (K : ℝ) ^ (-(p : ℝ) / (3 * (p : ℝ) + 1)) * Real.log K ≤ ε := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  let M : ℝ := ratePConst f x0 f_low L_1 L_p σ p
  have hM_ge : 24 ≤ M := by
    have h1 : 0 ≤ (p : ℝ) * σ ^ 2 + 3 * L_1 / 2 + 7 * L_p ^ 2 / (p.factorial : ℝ) ^ 2 := by
      positivity
    have h2 : 0 ≤ 32 * (p : ℝ) ^ (2 * p) * L_p ^ 2 + 16 * (p.factorial : ℝ) ^ 2 * σ ^ 2 := by
      positivity
    dsimp only [M]; rw [ratePConst_def]; linarith [sub_nonneg.mpr hf_low, h1, h2]
  have hM_pos : 0 < M := by linarith
  let α : ℝ := (p : ℝ) / (3 * (p : ℝ) + 1)
  have hα0 : 0 < α := by dsimp [α]; positivity
  have hα1 : α < 1 := by dsimp [α]; rw [div_lt_one (by positivity)]; linarith
  let u : ℝ := (p : ℝ) * ε / ((6 * (p : ℝ) + 2) * M)
  have hu0 : 0 < u := by dsimp [u]; exact div_pos (mul_pos (by positivity) hε.1) (by positivity)
  have hu1 : u < Real.exp (-1) := by
    have hexp_gt : (1 / 3 : ℝ) < Real.exp (-1) := by
      have h1 : Real.exp 1 < 3 := by have := Real.exp_one_lt_d9; linarith
      rw [Real.exp_neg, one_div]; exact inv_strictAnti₀ (Real.exp_pos 1) h1
    have hu_lt : u < (1 / 3 : ℝ) := by
      dsimp [u]; rw [div_lt_iff₀ (by positivity)]
      nlinarith [mul_lt_of_lt_one_right (by positivity : (0 : ℝ) < p) hε.2]
    exact hu_lt.trans hexp_gt
  have hv_le : (u⁻¹ * Real.log u⁻¹) ^ α⁻¹ ≤ (K : ℝ) := by dsimp [u, α]; rwa [inv_div, inv_div]
  have hbound := rpow_neg_mul_log_le hα0 hα1 hu0 hu1 hv_le
  have hrhs_eq : 2 * u / α = ε / M := by
    dsimp [u, α]
    field_simp [hM_pos.ne', (by positivity : (p : ℝ) ≠ 0),
      (by positivity : 3 * (p : ℝ) + 1 ≠ 0), (by positivity : 6 * (p : ℝ) + 2 ≠ 0)]; ring
  rw [show -α = -(p : ℝ) / (3 * (p : ℝ) + 1) by dsimp [α]; ring, hrhs_eq] at hbound
  exact (mul_le_mul_of_nonneg_left hbound hM_pos.le).trans_eq' (by ring) |>.trans_eq
    (by field_simp [hM_pos.ne'])

/-- Sample and iteration complexity bound `O~(ε^(-(3p+1)/p))` for the multi-extrapolated
momentum algorithm with `q = p - 1` extrapolations and randomized stopping `R`
(`cor:rate-p`, `expect-kappa-p`). -/
theorem rateP_complexity_le {E Ω Ξ : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {f : E → ℝ} {gradf : E → E} {f_low L_1 L_p σ ε : ℝ} {p K : ℕ} (hp : 2 ≤ p)
    (hf_low : ∀ x, f_low ≤ f x)
    (hf1 : TauCeti.HasLipschitzGrad L_1 f gradf)
    (hcdp : ContDiff ℝ p f) (hlipp : Optimization.HasLipschitzIteratedFDeriv f p L_p)
    {G : E → Ξ → E} {ν : Measure Ξ} [IsProbabilityMeasure ν]
    (hG : IsUnbiasedBoundedVar G gradf ν σ) (hG_meas : Measurable (Function.uncurry G))
    (x0 : E) {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ξ : ℕ → Ω → Ξ} (hξ_meas : ∀ k, Measurable (ξ k))
    (hξ_law : ∀ k, Measure.map (ξ k) μ = ν) (hξ_ind : iIndepFun ξ μ)
    (hε : ε ∈ Set.Ioo 0 1)
    (hK : max ((((6 * (p : ℝ) + 2) * ratePConst f x0 f_low L_1 L_p σ p / ((p : ℝ) * ε)) *
          Real.log ((6 * (p : ℝ) + 2) * ratePConst f x0 f_low L_1 L_p σ p / ((p : ℝ) * ε))) ^
          ((3 * (p : ℝ) + 1) / (p : ℝ))) (2 * (p : ℝ)) ≤
        (K : ℝ))
    {R : Ω → Fin K} (hR : Measurable R)
    (hR_unif : ∀ k : Fin K, μ {ω | R ω = k} = (K : ℝ≥0∞)⁻¹)
    (hind : ∀ k : Fin K, IndepFun R
      (fun ω ↦ ‖gradf (sfomX G x0 (p - 1) (etaP p) (gammaP p) (thetaP p) ξ k ω)‖) μ) :
    ∫ ω, ‖gradf (sfomX G x0 (p - 1) (etaP p) (gammaP p) (thetaP p) ξ (R ω) ω)‖ ∂μ ≤ ε := by
  have hK2p : 2 * p ≤ K := by exact_mod_cast (le_max_right _ (2 * (p : ℝ))).trans hK
  have hK_log := (le_max_left _ (2 * (p : ℝ))).trans hK
  exact (rateP_stopping_le hp hf_low hf1 hcdp hlipp hG hG_meas x0 hξ_meas hξ_law hξ_ind hK2p
    hR hR_unif hind).trans (rateP_rpow_log_le_eps f x0 hp (hf_low x0) hf1.nonneg hε hK_log)

/-- Product-measure realization of `rateP_complexity_le` on `μ.prod (uniformFinMeasure K hK)`
with zero external stopping-variable hypotheses (`cor:rate-p`, `expect-kappa-p`). -/
theorem rateP_prod_complexity_le {E Ω Ξ : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {f : E → ℝ} {gradf : E → E} {f_low L_1 L_p σ ε : ℝ} {p K : ℕ} (hp : 2 ≤ p)
    (hf_low : ∀ x, f_low ≤ f x)
    (hf1 : TauCeti.HasLipschitzGrad L_1 f gradf)
    (hcdp : ContDiff ℝ p f) (hlipp : Optimization.HasLipschitzIteratedFDeriv f p L_p)
    {G : E → Ξ → E} {ν : Measure Ξ} [IsProbabilityMeasure ν]
    (hG : IsUnbiasedBoundedVar G gradf ν σ) (hG_meas : Measurable (Function.uncurry G))
    (x0 : E) {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ξ : ℕ → Ω → Ξ} (hξ_meas : ∀ k, Measurable (ξ k))
    (hξ_law : ∀ k, Measure.map (ξ k) μ = ν) (hξ_ind : iIndepFun ξ μ)
    (hε : ε ∈ Set.Ioo 0 1)
    (hK : max ((((6 * (p : ℝ) + 2) * ratePConst f x0 f_low L_1 L_p σ p / ((p : ℝ) * ε)) *
          Real.log ((6 * (p : ℝ) + 2) * ratePConst f x0 f_low L_1 L_p σ p / ((p : ℝ) * ε))) ^
          ((3 * (p : ℝ) + 1) / (p : ℝ))) (2 * (p : ℝ)) ≤
        (K : ℝ)) :
    ∫ r, ‖gradf (sfomX G x0 (p - 1) (etaP p) (gammaP p) (thetaP p) ξ r.2 r.1)‖
        ∂(μ.prod (uniformFinMeasure K (by
          have hK2p : 2 * p ≤ K := by exact_mod_cast (le_max_right _ (2 * (p : ℝ))).trans hK
          omega))) ≤ ε := by
  have hK2p : 2 * p ≤ K := by exact_mod_cast (le_max_right _ (2 * (p : ℝ))).trans hK
  have hK_log := (le_max_left _ (2 * (p : ℝ))).trans hK
  exact (rateP_prod_uniform_le hp hf_low hf1 hcdp hlipp hG hG_meas x0 hξ_meas hξ_law hξ_ind
    hK2p).trans (rateP_rpow_log_le_eps f x0 hp (hf_low x0) hf1.nonneg hε hK_log)

end ComplexityRates

end Papers.arxiv_2412_14488
