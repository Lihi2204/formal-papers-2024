module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rebecca M. Crossley, Jan-Frederik
   Pietschmann, Markus Schmidtchen, "Existence of weak solutions for a volume-filling model of
   cell invasion into extracellular matrix", arXiv:2407.11228v3, https://arxiv.org/abs/2407.11228v3,
   DOI: https://doi.org/10.1016/j.jde.2025.02.023. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_11228.APrioriEstimates
public import Papers.arxiv_2407_11228.Compactness

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Papers.arxiv_2407_11228.NonlinearLimits
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Rothe Limit Passage for the ECM ODE and Cross-Diffusion PDE

Implements the subsequence limit passage of Section 2.3 in Crossley, Pietschmann, and
Schmidtchen (`arXiv:2407.11228`): identifying the weak `L²(0, T; L²(Ω))` time derivative `dm` with
`-lam * m * u`, bounding the shifted discrete backward differences for Aubin--Lions compactness,
and passing to the limit in the weak cell-density PDE (`\label{thm:main}`).

## Main declarations

* `Papers.«arxiv-2407.11228».norm_piecewiseConstLp_ite_one_u_le`,
  `Papers.«arxiv-2407.11228».norm_piecewiseConstLp_ite_one_m_le`: shifted discrete time-difference
  bounds excluding `k = 1` for `tendsto_compLp_piecewiseConstLp_of_isCompactOperator`.
* `Papers.«arxiv-2407.11228».rothe_limit_m_ode`: limit passage in the ECM degradation ODE
  `dm = -lam * m * u` via strong `L²` convergence and `boxProdLpT`.
* `Papers.«arxiv-2407.11228».rothe_limit_u_pde`: weak-strong limit passage in the cross-diffusion
  cell PDE, showing that the `O(τ)` `w_τ` regularization vanishes and all flux and reaction terms
  converge.

## Source correspondence

* `arxiv-update.tex` (`arXiv:2407.11228`), Section 2.3
  (`\label{sec:exist-weak-sol}`, proof of `\label{thm:main}`).

-/

public section
noncomputable section

open Filter MeasureTheory Set TauCeti TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2407_11228

section RotheLimitHelpers

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E]

private lemma coeFn_compLp_valueL (Ω : Opens E) {T : ℝ}
    (v : Lp (W1p volume Ω 2) 2 (volume.restrict (Ioo 0 T))) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).compLp v t = W1p.value (v t) :=
  ((W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).coeFn_compLp v).mono fun _ h ↦
    h.trans (W1p.valueL_apply _)

private lemma coeFn_compLp_gradientL (Ω : Opens E) {T : ℝ}
    (v : Lp (W1p volume Ω 2) 2 (volume.restrict (Ioo 0 T))) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      (W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).compLp v t = W1p.gradient (v t) :=
  ((W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).coeFn_compLp v).mono fun _ h ↦
    h.trans (W1p.gradientL_apply _)

/-- Norm bound comparing the `k ≥ 2` discrete backward differences of `uSeq` against the full
Gelfand-dual differences starting from `u₀`. -/
theorem norm_piecewiseConstLp_ite_one_u_le (Ω : Opens E) {T : ℝ} (hT : 0 < T)
    {N : ℕ} (hN : 0 < N) (u₀ : Lp ℝ 2 (volume.restrict (Ω : Set E)))
    (uSeq : ℕ → W1p volume Ω 2) :
    ‖piecewiseConstLp hT hN (fun k ↦ if k = 1 then 0 else
      (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).gelfandDual
        ((W1p.valueL (mu := volume) (Omega := Ω) (p := 2))
          (discreteBackwardDiff T N uSeq k)))‖ ≤
      ‖piecewiseConstLp hT hN (fun k ↦
        (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).gelfandDual
          (discreteBackwardDiff T N (uValSeq Ω u₀ uSeq) k))‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_piecewiseConstLp_sq hT hN, norm_piecewiseConstLp_sq hT hN]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) (by positivity)
  cases k with
  | zero => simp only [Nat.zero_add, ↓reduceIte, norm_zero, zero_pow two_ne_zero, sq_nonneg]
  | succ j =>
    have hneq : j + 2 ≠ 1 := by omega
    split_ifs with h
    · exact absurd h hneq
    · simp only [discreteBackwardDiff_succ, map_smul, map_sub, W1p.valueL_apply, uValSeq_succ,
        le_rfl]

/-- Norm bound comparing the `k ≥ 2` Gelfand-dual discrete backward differences of `mSeq` against
`‖W1p.valueL‖ * ‖piecewiseConstLp (discreteBackwardDiff (W1p.value ∘ mSeq))‖`. -/
theorem norm_piecewiseConstLp_ite_one_m_le (Ω : Opens E) {T : ℝ} (hT : 0 < T)
    {N : ℕ} (hN : 0 < N) (mSeq : ℕ → W1p volume Ω 2) :
    ‖piecewiseConstLp hT hN (fun k ↦ if k = 1 then 0 else
      (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).gelfandDual
        ((W1p.valueL (mu := volume) (Omega := Ω) (p := 2))
          (discreteBackwardDiff T N mSeq k)))‖ ≤
      ‖W1p.valueL (mu := volume) (Omega := Ω) (p := 2)‖ *
        ‖piecewiseConstLp hT hN (discreteBackwardDiff T N (fun k ↦ W1p.value (mSeq k)))‖ := by
  set ι := W1p.valueL (mu := volume) (Omega := Ω) (p := 2)
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [norm_piecewiseConstLp_sq hT hN, mul_pow, norm_piecewiseConstLp_sq hT hN]
  have hsum : (∑ k ∈ Finset.range N, ‖if k + 1 = 1 then (0 : StrongDual ℝ (W1p volume Ω 2)) else
      ι.gelfandDual (ι (discreteBackwardDiff T N mSeq (k + 1)))‖ ^ 2) ≤
      ‖ι‖ ^ 2 * ∑ k ∈ Finset.range N,
        ‖discreteBackwardDiff T N (fun j ↦ W1p.value (mSeq j)) (k + 1)‖ ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k _ ↦ ?_
    cases k with
    | zero =>
      rw [Nat.zero_add, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
      simp only [norm_zero, zero_pow two_ne_zero]
      exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
    | succ j =>
      have hneq : j + 2 ≠ 1 := by omega
      split_ifs with h
      · exact absurd h hneq
      · have hι_eq : ι (discreteBackwardDiff T N mSeq (j + 1 + 1)) =
            discreteBackwardDiff T N (fun l ↦ W1p.value (mSeq l)) (j + 1 + 1) := by
          simp only [ι, discreteBackwardDiff_succ, map_smul, map_sub, W1p.valueL_apply]
        rw [hι_eq]
        have hpt := (ι.gelfandDual.le_opNorm
          (discreteBackwardDiff T N (fun l ↦ W1p.value (mSeq l)) (j + 1 + 1))).trans_eq
          (by rw [ι.norm_gelfandDual])
        exact (pow_le_pow_left₀ (norm_nonneg _) hpt 2).trans_eq (mul_pow _ _ _)
  calc (T / (N : ℝ)) * ∑ k ∈ Finset.range N,
        ‖if k + 1 = 1 then (0 : StrongDual ℝ (W1p volume Ω 2)) else
          ι.gelfandDual (ι (discreteBackwardDiff T N mSeq (k + 1)))‖ ^ 2
      ≤ (T / (N : ℝ)) * (‖ι‖ ^ 2 * ∑ k ∈ Finset.range N,
          ‖discreteBackwardDiff T N (fun j ↦ W1p.value (mSeq j)) (k + 1)‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = ‖ι‖ ^ 2 * ((T / (N : ℝ)) * ∑ k ∈ Finset.range N,
          ‖discreteBackwardDiff T N (fun j ↦ W1p.value (mSeq j)) (k + 1)‖ ^ 2) := by ring

private lemma rothe_limit_m_eq_prod (Ω : Opens E) [IsFiniteMeasure (volume.restrict (Ω : Set E))]
    {T lam : ℝ} (hT : 0 < T) {N : ℕ → ℕ} (hN : ∀ k, 0 < N k)
    {u₀ : ℕ → Lp ℝ 2 (volume.restrict (Ω : Set E))} {m₀ : ℕ → W1p volume Ω 2}
    {uSeq mSeq wSeq : ℕ → ℕ → W1p volume Ω 2}
    (hSeq : ∀ k, IsImplicitEulerSeq Ω (T / (N k : ℝ)) lam (u₀ k) (m₀ k)
      (uSeq k) (mSeq k) (wSeq k))
    {uVal mLim : Lp (W1p volume Ω 2) 2 (volume.restrict (Ioo 0 T))}
    {dm : Lp (Lp ℝ 2 (volume.restrict (Ω : Set E))) 2 (volume.restrict (Ioo 0 T))}
    (hu_strong : Tendsto (fun k ↦ (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).compLp
        (piecewiseConstLp hT (hN k) (uSeq k))) atTop
      (𝓝 ((W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).compLp uVal)))
    (hm_strong : Tendsto (fun k ↦ (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).compLp
        (piecewiseConstLp hT (hN k) (mSeq k))) atTop
      (𝓝 ((W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).compLp mLim)))
    (hdM_w : Tendsto (fun k ↦ toWeakSpace ℝ (Lp (Lp ℝ 2 (volume.restrict (Ω : Set E))) 2
        (volume.restrict (Ioo 0 T))) (piecewiseConstLp hT (hN k)
          (discreteBackwardDiff T (N k) (fun j ↦ W1p.value (mSeq k j))))) atTop
      (𝓝 (toWeakSpace ℝ (Lp (Lp ℝ 2 (volume.restrict (Ω : Set E))) 2
        (volume.restrict (Ioo 0 T))) dm)))
    (hbox_seq : ∀ k, ∀ᵐ t ∂volume.restrict (Ioo 0 T), InAdmissibleBox Ω
      (((W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).compLp
        (piecewiseConstLp hT (hN k) (uSeq k))) t)
      (((W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).compLp
        (piecewiseConstLp hT (hN k) (mSeq k))) t)) :
    dm = (-lam) • boxProdLpT
      ((W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).compLp mLim,
       (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).compLp uVal) := by
  let : IsFiniteMeasure (volume.restrict (Ioo 0 T)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let ι := W1p.valueL (mu := volume) (Omega := Ω) (p := 2)
  have hprod_lim := tendsto_boxProdLpT hm_strong hu_strong
  have hdM_eq : ∀ k, piecewiseConstLp hT (hN k)
      (discreteBackwardDiff T (N k) (fun j ↦ W1p.value (mSeq k j))) =
      (-lam) • boxProdLpT (ι.compLp (piecewiseConstLp hT (hN k) (mSeq k)),
        ι.compLp (piecewiseConstLp hT (hN k) (uSeq k))) := fun k ↦ Lp.ext <| by
    filter_upwards [piecewiseConst_timeDeriv_m_ae hT (hN k) (hSeq k),
      Lp.coeFn_smul (-lam) (boxProdLpT (ι.compLp (piecewiseConstLp hT (hN k) (mSeq k)),
        ι.compLp (piecewiseConstLp hT (hN k) (uSeq k)))),
      coeFn_boxProdLpT (ι.compLp (piecewiseConstLp hT (hN k) (mSeq k)),
        ι.compLp (piecewiseConstLp hT (hN k) (uSeq k))),
      coeFn_compLp_valueL Ω (piecewiseConstLp hT (hN k) (uSeq k)),
      coeFn_compLp_valueL Ω (piecewiseConstLp hT (hN k) (mSeq k)), hbox_seq k]
      with t hode hsmul hbp hcu hcm hbt
    rw [hsmul, Pi.smul_apply, hbp]
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_smul (-lam) (boxProdLp
        ((ι.compLp (piecewiseConstLp hT (hN k) (mSeq k))) t,
         (ι.compLp (piecewiseConstLp hT (hN k) (uSeq k))) t)),
      coeFn_boxProdLp ((ι.compLp (piecewiseConstLp hT (hN k) (mSeq k))) t,
        (ι.compLp (piecewiseConstLp hT (hN k) (uSeq k))) t),
      hode, (inAdmissibleBox_def Ω _ _).mp hbt] with x hxsm hxbp hodex hbx
    rw [hcu, hcm] at hbx
    rw [hxsm, Pi.smul_apply, smul_eq_mul, hxbp, hodex, hcu, hcm,
      clamp01_eq_of_mem hbx.2.1 (by linarith [hbx.1, hbx.2.2]),
      clamp01_eq_of_mem hbx.1 (by linarith [hbx.2.1, hbx.2.2])]
    ring
  have hdM_strong : Tendsto (fun k ↦ piecewiseConstLp hT (hN k)
      (discreteBackwardDiff T (N k) (fun j ↦ W1p.value (mSeq k j)))) atTop
      (𝓝 ((-lam) • boxProdLpT (ι.compLp mLim, ι.compLp uVal))) :=
    (hprod_lim.const_smul (-lam)).congr fun k ↦ (hdM_eq k).symm
  exact eq_of_tendsto_toWeakSpace_seq hdM_w
    (((toWeakSpaceCLM ℝ (Lp (Lp ℝ 2 (volume.restrict (Ω : Set E))) 2
      (volume.restrict (Ioo 0 T)))).continuous.tendsto _).comp hdM_strong)

/-- Limit passage in the ECM degradation ODE `∂_t m = -lam * m * u` a.e. in `Ω × (0, T)`. -/
theorem rothe_limit_m_ode (Ω : Opens E) [IsFiniteMeasure (volume.restrict (Ω : Set E))]
    {T lam : ℝ} (hT : 0 < T) {N : ℕ → ℕ} (hN : ∀ k, 0 < N k)
    {u₀ : ℕ → Lp ℝ 2 (volume.restrict (Ω : Set E))} {m₀ : ℕ → W1p volume Ω 2}
    {uSeq mSeq wSeq : ℕ → ℕ → W1p volume Ω 2}
    (hSeq : ∀ k, IsImplicitEulerSeq Ω (T / (N k : ℝ)) lam (u₀ k) (m₀ k)
      (uSeq k) (mSeq k) (wSeq k))
    {uVal mLim : Lp (W1p volume Ω 2) 2 (volume.restrict (Ioo 0 T))}
    {dm : Lp (Lp ℝ 2 (volume.restrict (Ω : Set E))) 2 (volume.restrict (Ioo 0 T))}
    {uEvo : EvolutionSpace (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)) 0 T}
    (huEvo_val : EvolutionSpace.value uEvo = uVal)
    (hu_strong : Tendsto (fun k ↦ (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).compLp
        (piecewiseConstLp hT (hN k) (uSeq k))) atTop
      (𝓝 ((W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).compLp uVal)))
    (hm_strong : Tendsto (fun k ↦ (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).compLp
        (piecewiseConstLp hT (hN k) (mSeq k))) atTop
      (𝓝 ((W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).compLp mLim)))
    (hdM_w : Tendsto (fun k ↦ toWeakSpace ℝ (Lp (Lp ℝ 2 (volume.restrict (Ω : Set E))) 2
        (volume.restrict (Ioo 0 T))) (piecewiseConstLp hT (hN k)
          (discreteBackwardDiff T (N k) (fun j ↦ W1p.value (mSeq k j))))) atTop
      (𝓝 (toWeakSpace ℝ (Lp (Lp ℝ 2 (volume.restrict (Ω : Set E))) 2
        (volume.restrict (Ioo 0 T))) dm)))
    (hbox_seq : ∀ k, ∀ᵐ t ∂volume.restrict (Ioo 0 T), InAdmissibleBox Ω
      (((W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).compLp
        (piecewiseConstLp hT (hN k) (uSeq k))) t)
      (((W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).compLp
        (piecewiseConstLp hT (hN k) (mSeq k))) t))
    (hbox_lim_lp : ∀ᵐ t ∂volume.restrict (Ioo 0 T), InAdmissibleBox Ω
      (((W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).compLp uVal) t)
      (((W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).compLp mLim) t))
    (hmLim_val_ae : ((W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).compLp mLim :
        ℝ → Lp ℝ 2 (volume.restrict (Ω : Set E))) =ᵐ[volume.restrict (Ioo 0 T)]
      fun t ↦ W1p.value (mLim t)) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ᵐ x ∂volume.restrict (Ω : Set E),
      dm t x = -lam * W1p.value (mLim t) x * W1p.value (EvolutionSpace.value uEvo t) x := by
  let : IsFiniteMeasure (volume.restrict (Ioo 0 T)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let ι := W1p.valueL (mu := volume) (Omega := Ω) (p := 2)
  have hdm_eq := rothe_limit_m_eq_prod Ω hT hN hSeq hu_strong hm_strong hdM_w hbox_seq
  have hsmul_t := Lp.coeFn_smul (-lam) (boxProdLpT (ι.compLp mLim, ι.compLp uVal))
  rw [← hdm_eq] at hsmul_t
  filter_upwards [hsmul_t, coeFn_boxProdLpT (ι.compLp mLim, ι.compLp uVal),
    coeFn_compLp_valueL Ω uVal, hmLim_val_ae, hbox_lim_lp] with t hsmul hbp hcu hcm hbt
  filter_upwards [Lp.coeFn_smul (-lam) (boxProdLp ((ι.compLp mLim) t, (ι.compLp uVal) t)),
    coeFn_boxProdLp ((ι.compLp mLim) t, (ι.compLp uVal) t), (inAdmissibleBox_def Ω _ _).mp hbt]
    with x hxsm hxbp hbx
  rw [hcu, hcm] at hbx
  rw [hsmul, Pi.smul_apply, hbp, hxsm, Pi.smul_apply, smul_eq_mul, hxbp, huEvo_val, hcu, hcm,
    clamp01_eq_of_mem hbx.2.1 (by linarith [hbx.1, hbx.2.2]),
    clamp01_eq_of_mem hbx.1 (by linarith [hbx.2.1, hbx.2.2])]
  ring

private lemma rothe_reg_inner_t (Ω : Opens E) (u v : W1p volume Ω 2) :
    (∫ x in (Ω : Set E), ⟪W1p.gradient u x, W1p.gradient v x⟫_ℝ + W1p.value u x * W1p.value v x) =
      ⟪W1p.gradient u, W1p.gradient v⟫_ℝ + ⟪W1p.value u, W1p.value v⟫_ℝ := by
  have h1 : (∫ x in (Ω : Set E), ⟪W1p.gradient u x, W1p.gradient v x⟫_ℝ) =
      ⟪W1p.gradient u, W1p.gradient v⟫_ℝ :=
    (L2.inner_def (𝕜 := ℝ) (W1p.gradient u) (W1p.gradient v)).symm
  have h2 : (∫ x in (Ω : Set E), W1p.value u x * W1p.value v x) =
      ⟪W1p.value u, W1p.value v⟫_ℝ :=
    (W1p.inner_value_eq_setIntegral u v).symm
  have hsum := integral_add (L2.integrable_inner (W1p.gradient u) (W1p.gradient v))
    ((Lp.memLp (W1p.value u)).integrable_mul (Lp.memLp (W1p.value v)))
  dsimp only [Pi.mul_apply] at hsum
  rw [hsum, h1, h2]

private lemma rothe_reg_integral_eq (Ω : Opens E) {T : ℝ}
    (w φ : Lp (W1p volume Ω 2) 2 (volume.restrict (Ioo 0 T))) :
    (∫ t in Ioo 0 T, (∫ x in (Ω : Set E),
        ⟪W1p.gradient (w t) x, W1p.gradient (φ t) x⟫_ℝ +
          W1p.value (w t) x * W1p.value (φ t) x)) =
      ⟪(W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).compLp w,
        (W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).compLp φ⟫_ℝ +
      ⟪(W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).compLp w,
        (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).compLp φ⟫_ℝ := by
  have h1 : Integrable (fun t ↦ ⟪(W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).compLp w t,
      (W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).compLp φ t⟫_ℝ)
      (volume.restrict (Ioo 0 T)) := L2.integrable_inner _ _
  have h2 : Integrable (fun t ↦ ⟪(W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).compLp w t,
      (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).compLp φ t⟫_ℝ)
      (volume.restrict (Ioo 0 T)) := L2.integrable_inner _ _
  have hae : (fun t ↦ ∫ x in (Ω : Set E),
        ⟪W1p.gradient (w t) x, W1p.gradient (φ t) x⟫_ℝ + W1p.value (w t) x * W1p.value (φ t) x)
      =ᵐ[volume.restrict (Ioo 0 T)] fun t ↦
        ⟪(W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).compLp w t,
          (W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).compLp φ t⟫_ℝ +
        ⟪(W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).compLp w t,
          (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).compLp φ t⟫_ℝ := by
    filter_upwards [coeFn_compLp_gradientL Ω w, coeFn_compLp_gradientL Ω φ,
      coeFn_compLp_valueL Ω w, coeFn_compLp_valueL Ω φ] with t hgw hgφ hvw hvφ
    rw [rothe_reg_inner_t, hgw, hgφ, hvw, hvφ]
  rw [integral_congr_ae hae, integral_add h1 h2]
  exact congrArg₂ (· + ·) (L2.inner_def (𝕜 := ℝ) _ _).symm (L2.inner_def (𝕜 := ℝ) _ _).symm

private lemma rothe_reg_tendsto_zero (Ω : Opens E) [IsFiniteMeasure (volume.restrict (Ω : Set E))]
    {T lam : ℝ} (hT : 0 < T) (hlam : 0 ≤ lam) {N : ℕ → ℕ} (hN : ∀ k, 0 < N k)
    (hτ_lim : Tendsto (fun k ↦ T / (N k : ℝ)) atTop (𝓝 0))
    {u₀ : ℕ → Lp ℝ 2 (volume.restrict (Ω : Set E))} {m₀ : ℕ → W1p volume Ω 2}
    {uSeq mSeq wSeq : ℕ → ℕ → W1p volume Ω 2}
    (hSeq : ∀ k, IsImplicitEulerSeq Ω (T / (N k : ℝ)) lam (u₀ k) (m₀ k)
      (uSeq k) (mSeq k) (wSeq k))
    (φ : Lp (W1p volume Ω 2) 2 (volume.restrict (Ioo 0 T))) :
    Tendsto (fun k ↦ -(T / (N k : ℝ)) * ∫ t in Ioo 0 T, (∫ x in (Ω : Set E),
        ⟪W1p.gradient (piecewiseConstLp hT (hN k) (wSeq k) t) x, W1p.gradient (φ t) x⟫_ℝ +
          W1p.value (piecewiseConstLp hT (hN k) (wSeq k) t) x * W1p.value (φ t) x))
      atTop (𝓝 0) := by
  simp_rw [rothe_reg_integral_eq Ω _ φ]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hτ_pos : ∀ k, 0 < T / (N k : ℝ) := fun k ↦ div_pos hT (Nat.cast_pos.mpr (hN k))
  have hW_lim : Tendsto (fun k ↦ (T / (N k : ℝ)) *
      ‖piecewiseConstLp hT (hN k) (wSeq k)‖) atTop (𝓝 0) := by
    have hsqrt_lim : Tendsto (fun k ↦ Real.sqrt (T / (N k : ℝ)) *
        Real.sqrt (volume.real (Ω : Set E) * (T + 2))) atTop (𝓝 0) := by
      have hs := (Real.continuous_sqrt.tendsto 0).comp hτ_lim
      rw [Real.sqrt_zero] at hs; simpa using hs.mul_const _
    refine squeeze_zero (fun k ↦ mul_nonneg (hτ_pos k).le (norm_nonneg _)) (fun k ↦ ?_)
      hsqrt_lim
    have hW_bd := sqrt_tau_mul_norm_piecewiseConst_w_le hT (hN k) hlam (hSeq k)
    calc (T / (N k : ℝ)) * ‖piecewiseConstLp hT (hN k) (wSeq k)‖
        = Real.sqrt (T / (N k : ℝ)) *
            (Real.sqrt (T / (N k : ℝ)) * ‖piecewiseConstLp hT (hN k) (wSeq k)‖) := by
          rw [← mul_assoc, Real.mul_self_sqrt (hτ_pos k).le]
      _ ≤ Real.sqrt (T / (N k : ℝ)) * Real.sqrt (volume.real (Ω : Set E) * (T + 2)) :=
          mul_le_mul_of_nonneg_left hW_bd (Real.sqrt_nonneg _)
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    (by simpa using hW_lim.const_mul (2 * ‖φ‖))
  rw [sub_zero, norm_mul, norm_neg, Real.norm_of_nonneg (hτ_pos k).le]
  have hpair :
      ‖⟪(W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).compLp
            (piecewiseConstLp hT (hN k) (wSeq k)),
          (W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).compLp φ⟫_ℝ +
        ⟪(W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).compLp
            (piecewiseConstLp hT (hN k) (wSeq k)),
          (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).compLp φ⟫_ℝ‖ ≤
      2 * ‖piecewiseConstLp hT (hN k) (wSeq k)‖ * ‖φ‖ := by
    have h1 := (abs_real_inner_le_norm
        ((W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).compLp
          (piecewiseConstLp hT (hN k) (wSeq k)))
        ((W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).compLp φ)).trans
      (mul_le_mul (norm_compLp_w1p_gradientL_le Ω _) (norm_compLp_w1p_gradientL_le Ω φ)
        (norm_nonneg _) (norm_nonneg _))
    have h2 := (abs_real_inner_le_norm
        ((W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).compLp
          (piecewiseConstLp hT (hN k) (wSeq k)))
        ((W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).compLp φ)).trans
      (mul_le_mul (norm_compLp_w1p_valueL_le Ω _) (norm_compLp_w1p_valueL_le Ω φ)
        (norm_nonneg _) (norm_nonneg _))
    rw [Real.norm_eq_abs]; exact (abs_add_le _ _).trans (by linarith)
  calc (T / (N k : ℝ)) *
        ‖⟪(W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).compLp
              (piecewiseConstLp hT (hN k) (wSeq k)),
            (W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).compLp φ⟫_ℝ +
          ⟪(W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).compLp
              (piecewiseConstLp hT (hN k) (wSeq k)),
            (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).compLp φ⟫_ℝ‖
      ≤ (T / (N k : ℝ)) * (2 * ‖piecewiseConstLp hT (hN k) (wSeq k)‖ * ‖φ‖) :=
        mul_le_mul_of_nonneg_left hpair (hτ_pos k).le
    _ = (2 * ‖φ‖) * ((T / (N k : ℝ)) * ‖piecewiseConstLp hT (hN k) (wSeq k)‖) := by ring

private def oneConstΩ (Ω : Opens E) [IsFiniteMeasure (volume.restrict (Ω : Set E))] :
    Lp ℝ 2 (volume.restrict (Ω : Set E)) :=
  Lp.const 2 (volume.restrict (Ω : Set E)) (1 : ℝ)

private def oneConstT (Ω : Opens E) [IsFiniteMeasure (volume.restrict (Ω : Set E))] (T : ℝ)
    [IsFiniteMeasure (volume.restrict (Ioo 0 T))] :
    Lp (Lp ℝ 2 (volume.restrict (Ω : Set E))) 2 (volume.restrict (Ioo 0 T)) :=
  Lp.const 2 (volume.restrict (Ioo 0 T)) (oneConstΩ Ω)

private lemma rothe_hae_one_sub (Ω : Opens E) [IsFiniteMeasure (volume.restrict (Ω : Set E))]
    {T : ℝ} [IsFiniteMeasure (volume.restrict (Ioo 0 T))]
    (b : Lp (Lp ℝ 2 (volume.restrict (Ω : Set E))) 2 (volume.restrict (Ioo 0 T)))
    (hb : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ᵐ x ∂volume.restrict (Ω : Set E),
      0 ≤ b t x ∧ b t x ≤ 1) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ᵐ x ∂volume.restrict (Ω : Set E),
      (oneConstT Ω T - b) t x = 1 - b t x ∧ |(oneConstT Ω T - b) t x| ≤ 1 := by
  let μ_Ω := volume.restrict (Ω : Set E); let μ_T := volume.restrict (Ioo 0 T)
  filter_upwards [Lp.coeFn_sub (oneConstT Ω T) b, Lp.coeFn_const 2 μ_T (oneConstΩ Ω), hb]
    with t hsub hc hbt
  filter_upwards [Lp.coeFn_sub (oneConstΩ Ω) (b t), Lp.coeFn_const 2 μ_Ω (1 : ℝ), hbt]
    with x hsubx hcx hbx
  have hc' : (oneConstT Ω T : ℝ → Lp ℝ 2 μ_Ω) t = oneConstΩ Ω :=
    hc.trans (Function.const_apply)
  have hcx' : (oneConstΩ Ω : E → ℝ) x = 1 := hcx.trans (Function.const_apply)
  rw [hsub, Pi.sub_apply, hc', hsubx, Pi.sub_apply, hcx']
  exact ⟨rfl, abs_le.mpr ⟨by linarith [hbx.2], by linarith [hbx.1]⟩⟩

private lemma rothe_discrete_flux_t (Ω : Opens E)
    (u_t m_t φ_t : W1p volume Ω 2) (m1L uL : Lp ℝ 2 (volume.restrict (Ω : Set E)))
    (gU gM gφ : Lp E 2 (volume.restrict (Ω : Set E)))
    (hm1 : ∀ᵐ x ∂volume.restrict (Ω : Set E), m1L x = 1 - W1p.value m_t x)
    (hm1_bd : ∀ᵐ x ∂volume.restrict (Ω : Set E), |m1L x| ≤ 1)
    (hu_bd : ∀ᵐ x ∂volume.restrict (Ω : Set E), |uL x| ≤ 1)
    (hgu : gU = W1p.gradient u_t) (hgm : gM = W1p.gradient m_t) (hgφ : gφ = W1p.gradient φ_t)
    (hvu : uL = W1p.value u_t) :
    (∫ x in (Ω : Set E),
        ⟪(1 - W1p.value m_t x) • W1p.gradient u_t x + W1p.value u_t x • W1p.gradient m_t x,
          W1p.gradient φ_t x⟫_ℝ) =
      (∫ x in (Ω : Set E), ⟪m1L x • gU x, gφ x⟫_ℝ) +
        ∫ x in (Ω : Set E), ⟪uL x • gM x, gφ x⟫_ℝ := by
  have hae1 : (fun x ↦ ⟪(1 - W1p.value m_t x) • W1p.gradient u_t x, W1p.gradient φ_t x⟫_ℝ)
      =ᵐ[volume.restrict (Ω : Set E)] fun x ↦ ⟪m1L x • gU x, gφ x⟫_ℝ := by
    filter_upwards [hm1] with x hx; rw [hgu, hgφ, hx]
  have hae2 : (fun x ↦ ⟪W1p.value u_t x • W1p.gradient m_t x, W1p.gradient φ_t x⟫_ℝ)
      =ᵐ[volume.restrict (Ω : Set E)] fun x ↦ ⟪uL x • gM x, gφ x⟫_ℝ :=
    Eventually.of_forall fun x ↦ by rw [hgm, hgφ, hvu]
  have hae : (fun x ↦ ⟪(1 - W1p.value m_t x) • W1p.gradient u_t x +
      W1p.value u_t x • W1p.gradient m_t x, W1p.gradient φ_t x⟫_ℝ)
      =ᵐ[volume.restrict (Ω : Set E)] fun x ↦ ⟪m1L x • gU x, gφ x⟫_ℝ + ⟪uL x • gM x, gφ x⟫_ℝ := by
    filter_upwards [hae1, hae2] with x h1 h2; rw [inner_add_left, h1, h2]
  rw [integral_congr_ae hae, integral_add (integrable_space_inner_smul hm1_bd)
    (integrable_space_inner_smul hu_bd)]

private lemma rothe_discrete_reac_t (Ω : Opens E) [IsFiniteMeasure (volume.restrict (Ω : Set E))]
    (u_t m_t φ_t : W1p volume Ω 2) (uL mL φL : Lp ℝ 2 (volume.restrict (Ω : Set E)))
    (hvu : uL = W1p.value u_t) (hvm : mL = W1p.value m_t) (hvφ : φL = W1p.value φ_t)
    (hbt : InAdmissibleBox Ω uL mL) :
    (∫ x in (Ω : Set E),
        W1p.value u_t x * (1 - (W1p.value u_t x + W1p.value m_t x)) * W1p.value φ_t x) =
      ⟪boxReacLp (uL, mL), φL⟫_ℝ := by
  rw [L2.inner_def (𝕜 := ℝ) (boxReacLp (uL, mL)) φL]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_boxReacLp (uL, mL), (inAdmissibleBox_def Ω _ _).mp hbt] with x hbrx hbx
  simp only [RCLike.inner_apply, conj_trivial]
  rw [hbrx, clamp01_eq_of_mem hbx.1 (by linarith [hbx.2.1, hbx.2.2]),
    clamp01_eq_of_mem (by linarith [hbx.2.2]) (by linarith [hbx.1, hbx.2.1]), hvu, hvm, hvφ]
  ring

private lemma integral_sub_add_ae {μ : Measure ℝ} {f_lhs f_reg f_fl1 f_fl2 f_reac : ℝ → ℝ}
    {c : ℝ} (h_reg : Integrable f_reg μ) (h_fl1 : Integrable f_fl1 μ)
    (h_fl2 : Integrable f_fl2 μ) (h_reac : Integrable f_reac μ)
    (hae : f_lhs =ᵐ[μ] fun t ↦ c * f_reg t - (f_fl1 t + f_fl2 t) + f_reac t) :
    ∫ t, f_lhs t ∂μ =
      c * (∫ t, f_reg t ∂μ) - ((∫ t, f_fl1 t ∂μ) + ∫ t, f_fl2 t ∂μ) + ∫ t, f_reac t ∂μ := by
  rw [integral_congr_ae hae,
    integral_add (f := fun t ↦ c * f_reg t - (f_fl1 t + f_fl2 t)) (g := f_reac)
      ((h_reg.const_mul c).sub (h_fl1.add h_fl2)) h_reac,
    integral_sub (f := fun t ↦ c * f_reg t) (g := fun t ↦ f_fl1 t + f_fl2 t)
      (h_reg.const_mul c) (h_fl1.add h_fl2),
    integral_const_mul, integral_add h_fl1 h_fl2]

private lemma rothe_discrete_step_t (Ω : Opens E) [IsFiniteMeasure (volume.restrict (Ω : Set E))]
    {c : ℝ} (U_t M_t W_t φ_t : W1p volume Ω 2)
    (m1L uL mL φL : Lp ℝ 2 (volume.restrict (Ω : Set E)))
    (gU gM gφ : Lp E 2 (volume.restrict (Ω : Set E)))
    (bR : Lp ℝ 2 (volume.restrict (Ω : Set E)))
    (hm1 : ∀ᵐ x ∂volume.restrict (Ω : Set E), m1L x = 1 - W1p.value M_t x)
    (hm1_bd : ∀ᵐ x ∂volume.restrict (Ω : Set E), |m1L x| ≤ 1)
    (hu_bd : ∀ᵐ x ∂volume.restrict (Ω : Set E), |uL x| ≤ 1)
    (hgu : gU = W1p.gradient U_t) (hgm : gM = W1p.gradient M_t) (hgφ : gφ = W1p.gradient φ_t)
    (hvu : uL = W1p.value U_t) (hvm : mL = W1p.value M_t) (hvφ : φL = W1p.value φ_t)
    (hbt : InAdmissibleBox Ω uL mL) (hbr : bR = boxReacLp (uL, mL)) :
    c * (∫ x in (Ω : Set E),
        ⟪W1p.gradient W_t x, W1p.gradient φ_t x⟫_ℝ + W1p.value W_t x * W1p.value φ_t x) -
      (∫ x in (Ω : Set E),
        ⟪(1 - W1p.value M_t x) • W1p.gradient U_t x + W1p.value U_t x • W1p.gradient M_t x,
          W1p.gradient φ_t x⟫_ℝ) +
      (∫ x in (Ω : Set E),
        W1p.value U_t x * (1 - (W1p.value U_t x + W1p.value M_t x)) * W1p.value φ_t x) =
      c * (∫ x in (Ω : Set E),
        ⟪W1p.gradient W_t x, W1p.gradient φ_t x⟫_ℝ + W1p.value W_t x * W1p.value φ_t x) -
      ((∫ x in (Ω : Set E), ⟪m1L x • gU x, gφ x⟫_ℝ) +
        ∫ x in (Ω : Set E), ⟪uL x • gM x, gφ x⟫_ℝ) + ⟪bR, φL⟫_ℝ := by
  have hfl := rothe_discrete_flux_t Ω U_t M_t φ_t m1L uL gU gM gφ hm1 hm1_bd hu_bd hgu hgm hgφ hvu
  have hre := rothe_discrete_reac_t Ω U_t M_t φ_t uL mL φL hvu hvm hvφ hbt
  rw [hfl, hre, hbr]

private lemma rothe_discrete_u_step_eq_aux (Ω : Opens E)
    [IsFiniteMeasure (volume.restrict (Ω : Set E))] {T lam : ℝ} (hT : 0 < T) {N : ℕ} (hN : 0 < N)
    [IsFiniteMeasure (volume.restrict (Ioo 0 T))]
    {u₀ : Lp ℝ 2 (volume.restrict (Ω : Set E))} {m₀ : W1p volume Ω 2}
    {uSeq mSeq wSeq : ℕ → W1p volume Ω 2}
    (hSeq : IsImplicitEulerSeq Ω (T / (N : ℝ)) lam u₀ m₀ uSeq mSeq wSeq)
    (U M W φ : Lp (W1p volume Ω 2) 2 (volume.restrict (Ioo 0 T)))
    (hU : U = piecewiseConstLp hT hN uSeq) (hM : M = piecewiseConstLp hT hN mSeq)
    (hW : W = piecewiseConstLp hT hN wSeq)
    (hbox_seq : ∀ᵐ t ∂volume.restrict (Ioo 0 T), InAdmissibleBox Ω
      (((W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).compLp U) t)
      (((W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).compLp M) t)) :
    (∫ t in Ioo 0 T, piecewiseConstLp hT hN (fun j ↦
        (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).gelfandDual
          (discreteBackwardDiff T N (uValSeq Ω u₀ uSeq) j)) t (φ t)) =
      -(T / (N : ℝ)) * (∫ t in Ioo 0 T, ∫ x in (Ω : Set E),
          ⟪W1p.gradient (W t) x, W1p.gradient (φ t) x⟫_ℝ +
            W1p.value (W t) x * W1p.value (φ t) x) -
        ((∫ t in Ioo 0 T, ∫ x in (Ω : Set E),
            ⟪(oneConstT Ω T - (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).compLp M) t x •
              ((W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).compLp U) t x,
              ((W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).compLp φ) t x⟫_ℝ) +
          ∫ t in Ioo 0 T, ∫ x in (Ω : Set E),
            ⟪((W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).compLp U) t x •
              ((W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).compLp M) t x,
              ((W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).compLp φ) t x⟫_ℝ) +
        ⟪boxReacLpT ((W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).compLp U,
          (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).compLp M),
          (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).compLp φ⟫_ℝ := by
  let μ_Ω := volume.restrict (Ω : Set E); let μ_T := volume.restrict (Ioo 0 T)
  let uL := (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).compLp U
  let mL := (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).compLp M
  let gU := (W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).compLp U
  let gM := (W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).compLp M
  let gφ := (W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).compLp φ
  let φL := (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).compLp φ
  have hm_bnds : ∀ᵐ t ∂μ_T, ∀ᵐ x ∂μ_Ω, 0 ≤ mL t x ∧ mL t x ≤ 1 :=
    hbox_seq.mono fun _ hbt ↦ ((inAdmissibleBox_def Ω _ _).mp hbt).mono fun _ hbx ↦
      ⟨hbx.2.1, by linarith [hbx.1, hbx.2.2]⟩
  have hu_bnds : ∀ᵐ t ∂μ_T, ∀ᵐ x ∂μ_Ω, |uL t x| ≤ 1 :=
    hbox_seq.mono fun _ hbt ↦ ((inAdmissibleBox_def Ω _ _).mp hbt).mono fun _ hbx ↦
      abs_le.mpr ⟨by linarith [hbx.1], by linarith [hbx.2.1, hbx.2.2]⟩
  have h1m_bnds : ∀ᵐ t ∂μ_T, ∀ᵐ x ∂μ_Ω, |(oneConstT Ω T - mL) t x| ≤ 1 :=
    (rothe_hae_one_sub Ω mL hm_bnds).mono fun _ ht ↦ ht.mono fun _ hx ↦ hx.2
  have hi_reg : Integrable (fun t ↦ ∫ x in (Ω : Set E),
      ⟪W1p.gradient (W t) x, W1p.gradient (φ t) x⟫_ℝ +
        W1p.value (W t) x * W1p.value (φ t) x) μ_T := by
    have ht : (fun t ↦ ⟪(W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).compLp W t, gφ t⟫_ℝ +
        ⟪(W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).compLp W t, φL t⟫_ℝ) =ᵐ[μ_T]
        fun t ↦ ∫ x in (Ω : Set E),
          ⟪W1p.gradient (W t) x, W1p.gradient (φ t) x⟫_ℝ +
            W1p.value (W t) x * W1p.value (φ t) x := by
      filter_upwards [coeFn_compLp_gradientL Ω W, coeFn_compLp_gradientL Ω φ,
        coeFn_compLp_valueL Ω W, coeFn_compLp_valueL Ω φ] with t hgw hgφ hvw hvφ
      rw [hgw, hgφ, hvw, hvφ, rothe_reg_inner_t]
    exact ((L2.integrable_inner _ _).add (L2.integrable_inner _ _)).congr ht
  have hi_fl1 : Integrable (fun t ↦ ∫ x in (Ω : Set E),
      ⟪(oneConstT Ω T - mL) t x • gU t x, gφ t x⟫_ℝ) μ_T :=
    integrable_time_inner_smul Ω h1m_bnds
  have hi_fl2 : Integrable (fun t ↦ ∫ x in (Ω : Set E),
      ⟪uL t x • gM t x, gφ t x⟫_ℝ) μ_T :=
    integrable_time_inner_smul Ω hu_bnds
  have hi_reac : Integrable (fun t ↦ ⟪boxReacLpT (uL, mL) t, φL t⟫_ℝ) μ_T :=
    L2.integrable_inner _ _
  have hae_rhs : (fun t ↦ piecewiseConstLp hT hN (fun j ↦
        (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).gelfandDual
          (discreteBackwardDiff T N (uValSeq Ω u₀ uSeq) j)) t (φ t)) =ᵐ[μ_T] fun t ↦
      -(T / (N : ℝ)) * (∫ x in (Ω : Set E),
          ⟪W1p.gradient (W t) x, W1p.gradient (φ t) x⟫_ℝ + W1p.value (W t) x * W1p.value (φ t) x) -
        ((∫ x in (Ω : Set E), ⟪(oneConstT Ω T - mL) t x • gU t x, gφ t x⟫_ℝ) +
          ∫ x in (Ω : Set E), ⟪uL t x • gM t x, gφ t x⟫_ℝ) +
        ⟪boxReacLpT (uL, mL) t, φL t⟫_ℝ := by
    have hpde0 := piecewiseConst_timeDeriv_u_apply_ae hT hN hSeq (fun t ↦ φ t)
    simp_rw [← hU, ← hM, ← hW] at hpde0
    filter_upwards [hpde0, rothe_hae_one_sub Ω mL hm_bnds, h1m_bnds, hu_bnds, hbox_seq,
      coeFn_compLp_gradientL Ω U, coeFn_compLp_gradientL Ω M, coeFn_compLp_gradientL Ω φ,
      coeFn_compLp_valueL Ω U, coeFn_compLp_valueL Ω M, coeFn_compLp_valueL Ω φ,
      coeFn_boxReacLpT (uL, mL)]
      with t hpde_t h1m_t h1mb_t hub_t hbt hgu hgm hgφ hvu hvm hvφ hbrt
    exact hpde_t.trans (rothe_discrete_step_t Ω (U t) (M t) (W t) (φ t) ((oneConstT Ω T - mL) t)
      (uL t) (mL t) (φL t) (gU t) (gM t) (gφ t) (boxReacLpT (uL, mL) t)
      (h1m_t.mono fun _ h ↦ h.1.trans (by rw [hvm])) h1mb_t hub_t hgu hgm hgφ hvu hvm hvφ hbt
      hbrt)
  exact (integral_sub_add_ae hi_reg hi_fl1 hi_fl2 hi_reac hae_rhs).trans
    (congrArg (_ + ·) (L2.inner_def (𝕜 := ℝ) (boxReacLpT (uL, mL)) φL).symm)

private lemma rothe_discrete_u_step_eq (Ω : Opens E)
    [IsFiniteMeasure (volume.restrict (Ω : Set E))] {T lam : ℝ} (hT : 0 < T) {N : ℕ} (hN : 0 < N)
    [IsFiniteMeasure (volume.restrict (Ioo 0 T))]
    {u₀ : Lp ℝ 2 (volume.restrict (Ω : Set E))} {m₀ : W1p volume Ω 2}
    {uSeq mSeq wSeq : ℕ → W1p volume Ω 2}
    (hSeq : IsImplicitEulerSeq Ω (T / (N : ℝ)) lam u₀ m₀ uSeq mSeq wSeq)
    (hbox_seq : ∀ᵐ t ∂volume.restrict (Ioo 0 T), InAdmissibleBox Ω
      (((W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).compLp
        (piecewiseConstLp hT hN uSeq)) t)
      (((W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).compLp
        (piecewiseConstLp hT hN mSeq)) t))
    (φ : Lp (W1p volume Ω 2) 2 (volume.restrict (Ioo 0 T))) :
    (∫ t in Ioo 0 T, piecewiseConstLp hT hN (fun j ↦
        (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).gelfandDual
          (discreteBackwardDiff T N (uValSeq Ω u₀ uSeq) j)) t (φ t)) =
      -(T / (N : ℝ)) * (∫ t in Ioo 0 T, ∫ x in (Ω : Set E),
          ⟪W1p.gradient (piecewiseConstLp hT hN wSeq t) x, W1p.gradient (φ t) x⟫_ℝ +
            W1p.value (piecewiseConstLp hT hN wSeq t) x * W1p.value (φ t) x) -
        ((∫ t in Ioo 0 T, ∫ x in (Ω : Set E),
            ⟪(oneConstT Ω T - (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).compLp
                (piecewiseConstLp hT hN mSeq)) t x •
              ((W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).compLp
                (piecewiseConstLp hT hN uSeq)) t x,
              ((W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).compLp φ) t x⟫_ℝ) +
          ∫ t in Ioo 0 T, ∫ x in (Ω : Set E),
            ⟪((W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).compLp
                (piecewiseConstLp hT hN uSeq)) t x •
              ((W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).compLp
                (piecewiseConstLp hT hN mSeq)) t x,
              ((W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).compLp φ) t x⟫_ℝ) +
        ⟪boxReacLpT ((W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).compLp
            (piecewiseConstLp hT hN uSeq),
          (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).compLp
            (piecewiseConstLp hT hN mSeq)),
          (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).compLp φ⟫_ℝ :=
  rothe_discrete_u_step_eq_aux Ω hT hN hSeq (piecewiseConstLp hT hN uSeq)
    (piecewiseConstLp hT hN mSeq) (piecewiseConstLp hT hN wSeq) φ rfl rfl rfl hbox_seq

private lemma rothe_flux_lim_t_body (Ω : Opens E)
    (u_t m_t φ_t : W1p volume Ω 2) (m1L uL : Lp ℝ 2 (volume.restrict (Ω : Set E)))
    (gU gM gφ : Lp E 2 (volume.restrict (Ω : Set E)))
    (hm1 : ∀ᵐ x ∂volume.restrict (Ω : Set E), m1L x = 1 - W1p.value m_t x)
    (hm1_bd : ∀ᵐ x ∂volume.restrict (Ω : Set E), |m1L x| ≤ 1)
    (hu_bd : ∀ᵐ x ∂volume.restrict (Ω : Set E), |uL x| ≤ 1)
    (hgu : gU = W1p.gradient u_t) (hgm : gM = W1p.gradient m_t) (hgφ : gφ = W1p.gradient φ_t)
    (hvu : uL = W1p.value u_t) :
    (∫ x in (Ω : Set E),
        ⟪(1 - W1p.value u_t x - W1p.value m_t x) • W1p.gradient u_t x +
            W1p.value u_t x • (W1p.gradient u_t x + W1p.gradient m_t x),
          W1p.gradient φ_t x⟫_ℝ) =
      (∫ x in (Ω : Set E), ⟪m1L x • gU x, gφ x⟫_ℝ) +
        ∫ x in (Ω : Set E), ⟪uL x • gM x, gφ x⟫_ℝ := by
  have hae : (fun x ↦
      ⟪(1 - W1p.value u_t x - W1p.value m_t x) • W1p.gradient u_t x +
          W1p.value u_t x • (W1p.gradient u_t x + W1p.gradient m_t x),
        W1p.gradient φ_t x⟫_ℝ) =ᵐ[volume.restrict (Ω : Set E)]
      fun x ↦ ⟪(1 - W1p.value m_t x) • W1p.gradient u_t x +
          W1p.value u_t x • W1p.gradient m_t x, W1p.gradient φ_t x⟫_ℝ :=
    Eventually.of_forall fun x ↦ by dsimp only; rw [flux_eq]
  rw [integral_congr_ae hae]
  exact rothe_discrete_flux_t Ω u_t m_t φ_t m1L uL gU gM gφ hm1 hm1_bd hu_bd hgu hgm hgφ hvu

private lemma rothe_flux_lim_eq (Ω : Opens E) [IsFiniteMeasure (volume.restrict (Ω : Set E))]
    {T : ℝ} [IsFiniteMeasure (volume.restrict (Ioo 0 T))]
    {uVal mLim φ : Lp (W1p volume Ω 2) 2 (volume.restrict (Ioo 0 T))}
    {uEvo : EvolutionSpace (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)) 0 T}
    (huEvo_val : EvolutionSpace.value uEvo = uVal)
    (hbox_lim_lp : ∀ᵐ t ∂volume.restrict (Ioo 0 T), InAdmissibleBox Ω
      (((W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).compLp uVal) t)
      (((W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).compLp mLim) t)) :
    (∫ t in Ioo 0 T, ∫ x in (Ω : Set E),
        ⟪(1 - W1p.value (EvolutionSpace.value uEvo t) x - W1p.value (mLim t) x) •
            W1p.gradient (EvolutionSpace.value uEvo t) x +
          W1p.value (EvolutionSpace.value uEvo t) x •
            (W1p.gradient (EvolutionSpace.value uEvo t) x + W1p.gradient (mLim t) x),
          W1p.gradient (φ t) x⟫_ℝ) =
      (∫ t in Ioo 0 T, ∫ x in (Ω : Set E),
        ⟪(oneConstT Ω T -
            (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).compLp mLim) t x •
            ((W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).compLp uVal) t x,
          ((W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).compLp φ) t x⟫_ℝ) +
        ∫ t in Ioo 0 T, ∫ x in (Ω : Set E),
          ⟪((W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).compLp uVal) t x •
              ((W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).compLp mLim) t x,
            ((W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).compLp φ) t x⟫_ℝ := by
  let μ_Ω := volume.restrict (Ω : Set E); let μ_T := volume.restrict (Ioo 0 T)
  let uL := (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).compLp uVal
  let mL := (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).compLp mLim
  let gU := (W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).compLp uVal
  let gM := (W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).compLp mLim
  let gφ := (W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).compLp φ
  have hm_bnds : ∀ᵐ t ∂μ_T, ∀ᵐ x ∂μ_Ω, 0 ≤ mL t x ∧ mL t x ≤ 1 :=
    hbox_lim_lp.mono fun _ hbt ↦ ((inAdmissibleBox_def Ω _ _).mp hbt).mono fun _ hbx ↦
      ⟨hbx.2.1, by linarith [hbx.1, hbx.2.2]⟩
  have hu_bnds : ∀ᵐ t ∂μ_T, ∀ᵐ x ∂μ_Ω, |uL t x| ≤ 1 :=
    hbox_lim_lp.mono fun _ hbt ↦ ((inAdmissibleBox_def Ω _ _).mp hbt).mono fun _ hbx ↦
      abs_le.mpr ⟨by linarith [hbx.1], by linarith [hbx.2.1, hbx.2.2]⟩
  have h1m_bnds : ∀ᵐ t ∂μ_T, ∀ᵐ x ∂μ_Ω, |(oneConstT Ω T - mL) t x| ≤ 1 :=
    (rothe_hae_one_sub Ω mL hm_bnds).mono fun _ ht ↦ ht.mono fun _ hx ↦ hx.2
  have hi1 : Integrable (fun t ↦ ∫ x in (Ω : Set E),
      ⟪(oneConstT Ω T - mL) t x • gU t x, gφ t x⟫_ℝ) μ_T :=
    integrable_time_inner_smul Ω h1m_bnds
  have hi2 : Integrable (fun t ↦ ∫ x in (Ω : Set E), ⟪uL t x • gM t x, gφ t x⟫_ℝ) μ_T :=
    integrable_time_inner_smul Ω hu_bnds
  have hae : (fun t ↦ ∫ x in (Ω : Set E),
        ⟪(1 - W1p.value (EvolutionSpace.value uEvo t) x - W1p.value (mLim t) x) •
            W1p.gradient (EvolutionSpace.value uEvo t) x +
          W1p.value (EvolutionSpace.value uEvo t) x •
            (W1p.gradient (EvolutionSpace.value uEvo t) x + W1p.gradient (mLim t) x),
          W1p.gradient (φ t) x⟫_ℝ) =ᵐ[μ_T] fun t ↦
      (∫ x in (Ω : Set E), ⟪(oneConstT Ω T - mL) t x • gU t x, gφ t x⟫_ℝ) +
        ∫ x in (Ω : Set E), ⟪uL t x • gM t x, gφ t x⟫_ℝ := by
    filter_upwards [rothe_hae_one_sub Ω mL hm_bnds, h1m_bnds, hu_bnds,
      coeFn_compLp_gradientL Ω uVal, coeFn_compLp_gradientL Ω mLim, coeFn_compLp_gradientL Ω φ,
      coeFn_compLp_valueL Ω uVal, coeFn_compLp_valueL Ω mLim]
      with t h1mt h1mb hub hgu hgm hgφ hvu hvm
    rw [huEvo_val]
    exact rothe_flux_lim_t_body Ω (uVal t) (mLim t) (φ t) ((oneConstT Ω T - mL) t) (uL t)
      (gU t) (gM t) (gφ t) (h1mt.mono fun _ hx ↦ hx.1.trans (by rw [hvm])) h1mb hub
      hgu hgm hgφ hvu
  rw [integral_congr_ae hae, integral_add hi1 hi2]

private lemma rothe_reac_lim_eq (Ω : Opens E) [IsFiniteMeasure (volume.restrict (Ω : Set E))]
    {T : ℝ} [IsFiniteMeasure (volume.restrict (Ioo 0 T))]
    {uVal mLim φ : Lp (W1p volume Ω 2) 2 (volume.restrict (Ioo 0 T))}
    {uEvo : EvolutionSpace (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)) 0 T}
    (huEvo_val : EvolutionSpace.value uEvo = uVal)
    (hbox_lim_lp : ∀ᵐ t ∂volume.restrict (Ioo 0 T), InAdmissibleBox Ω
      (((W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).compLp uVal) t)
      (((W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).compLp mLim) t)) :
    ⟪boxReacLpT ((W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).compLp uVal,
        (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).compLp mLim),
      (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).compLp φ⟫_ℝ =
      ∫ t in Ioo 0 T, ∫ x in (Ω : Set E),
        W1p.value (EvolutionSpace.value uEvo t) x *
          (1 - W1p.value (EvolutionSpace.value uEvo t) x - W1p.value (mLim t) x) *
          W1p.value (φ t) x := by
  rw [L2.inner_def (𝕜 := ℝ)]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_boxReacLpT ((W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).compLp uVal,
      (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).compLp mLim),
    coeFn_compLp_valueL Ω uVal, coeFn_compLp_valueL Ω mLim, coeFn_compLp_valueL Ω φ, hbox_lim_lp]
    with t hbrt hvu hvm hvφ hbt
  rw [hbrt]
  refine (rothe_discrete_reac_t Ω (uVal t) (mLim t) (φ t)
    (((W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).compLp uVal) t)
    (((W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).compLp mLim) t)
    (((W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).compLp φ) t)
    hvu hvm hvφ hbt).symm.trans ?_
  rw [huEvo_val]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [sub_add_eq_sub_sub]

private lemma tendsto_sub_add_limit_eq {f_lhs f_reg f_fl1 f_fl2 f_reac : ℕ → ℝ}
    {l_lhs l_fl1 l_fl2 l_reac : ℝ}
    (hstep : ∀ k, f_lhs k = f_reg k - (f_fl1 k + f_fl2 k) + f_reac k)
    (h1 : Tendsto f_lhs atTop (𝓝 l_lhs)) (h2 : Tendsto f_reg atTop (𝓝 0))
    (h3 : Tendsto f_fl1 atTop (𝓝 l_fl1)) (h4 : Tendsto f_fl2 atTop (𝓝 l_fl2))
    (h5 : Tendsto f_reac atTop (𝓝 l_reac)) :
    l_lhs = -(l_fl1 + l_fl2) + l_reac := by
  have hlim := tendsto_nhds_unique (h1.congr hstep) ((h2.sub (h3.add h4)).add h5)
  linarith

private lemma add_eq_of_eq_neg_add {a b c d e : ℝ} (h1 : a = -b + c) (h2 : d = b)
    (h3 : c = e) : a + d = e := by
  rw [h1, h2, h3]; ring

private lemma rothe_limit_u_pde_aux (Ω : Opens E) [IsFiniteMeasure (volume.restrict (Ω : Set E))]
    {T lam : ℝ} (hT : 0 < T) (hlam : 0 ≤ lam) {N : ℕ → ℕ} (hN : ∀ k, 0 < N k)
    [IsFiniteMeasure (volume.restrict (Ioo 0 T))]
    (hτ_lim : Tendsto (fun k ↦ T / (N k : ℝ)) atTop (𝓝 0))
    {u₀ : ℕ → Lp ℝ 2 (volume.restrict (Ω : Set E))} {m₀ : ℕ → W1p volume Ω 2}
    {uSeq mSeq wSeq : ℕ → ℕ → W1p volume Ω 2}
    (hSeq : ∀ k, IsImplicitEulerSeq Ω (T / (N k : ℝ)) lam (u₀ k) (m₀ k)
      (uSeq k) (mSeq k) (wSeq k))
    {uVal mLim : Lp (W1p volume Ω 2) 2 (volume.restrict (Ioo 0 T))}
    {χ : Lp (StrongDual ℝ (W1p volume Ω 2)) 2 (volume.restrict (Ioo 0 T))}
    {uEvo : EvolutionSpace (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)) 0 T}
    (huEvo_val : EvolutionSpace.value uEvo = uVal)
    (huEvo_td : EvolutionSpace.timeDeriv uEvo = χ)
    (hu_strong : Tendsto (fun k ↦ (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).compLp
        (piecewiseConstLp hT (hN k) (uSeq k))) atTop
      (𝓝 ((W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).compLp uVal)))
    (hm_strong : Tendsto (fun k ↦ (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).compLp
        (piecewiseConstLp hT (hN k) (mSeq k))) atTop
      (𝓝 ((W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).compLp mLim)))
    {M_gu M_gm : ℝ}
    (hgU_bdd : ∀ k, ‖(W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).compLp
        (piecewiseConstLp hT (hN k) (uSeq k))‖ ≤ M_gu)
    (hgM_bdd : ∀ k, ‖(W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).compLp
        (piecewiseConstLp hT (hN k) (mSeq k))‖ ≤ M_gm)
    (hgu_w : Tendsto (fun k ↦ toWeakSpace ℝ (Lp (Lp E 2 (volume.restrict (Ω : Set E))) 2
        (volume.restrict (Ioo 0 T)))
          ((W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).compLp
            (piecewiseConstLp hT (hN k) (uSeq k)))) atTop
      (𝓝 (toWeakSpace ℝ (Lp (Lp E 2 (volume.restrict (Ω : Set E))) 2
        (volume.restrict (Ioo 0 T)))
          ((W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).compLp uVal))))
    (hgm_w : Tendsto (fun k ↦ toWeakSpace ℝ (Lp (Lp E 2 (volume.restrict (Ω : Set E))) 2
        (volume.restrict (Ioo 0 T)))
          ((W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).compLp
            (piecewiseConstLp hT (hN k) (mSeq k)))) atTop
      (𝓝 (toWeakSpace ℝ (Lp (Lp E 2 (volume.restrict (Ω : Set E))) 2
        (volume.restrict (Ioo 0 T)))
          ((W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).compLp mLim))))
    (hdU_w : Tendsto (fun k ↦ toWeakSpace ℝ (Lp (StrongDual ℝ (W1p volume Ω 2)) 2
        (volume.restrict (Ioo 0 T))) (piecewiseConstLp hT (hN k) (fun j ↦
          (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).gelfandDual
            (discreteBackwardDiff T (N k) (uValSeq Ω (u₀ k) (uSeq k)) j)))) atTop
      (𝓝 (toWeakSpace ℝ (Lp (StrongDual ℝ (W1p volume Ω 2)) 2 (volume.restrict (Ioo 0 T))) χ)))
    (hbox_seq : ∀ k, ∀ᵐ t ∂volume.restrict (Ioo 0 T), InAdmissibleBox Ω
      (((W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).compLp
        (piecewiseConstLp hT (hN k) (uSeq k))) t)
      (((W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).compLp
        (piecewiseConstLp hT (hN k) (mSeq k))) t))
    (hbox_lim_lp : ∀ᵐ t ∂volume.restrict (Ioo 0 T), InAdmissibleBox Ω
      (((W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).compLp uVal) t)
      (((W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).compLp mLim) t))
    (φ : Lp (W1p volume Ω 2) 2 (volume.restrict (Ioo 0 T))) :
    (∫ t in Ioo 0 T, EvolutionSpace.timeDeriv uEvo t (φ t)) +
      ∫ t in Ioo 0 T, ∫ x in (Ω : Set E),
        ⟪(1 - W1p.value (EvolutionSpace.value uEvo t) x - W1p.value (mLim t) x) •
            W1p.gradient (EvolutionSpace.value uEvo t) x +
          W1p.value (EvolutionSpace.value uEvo t) x •
            (W1p.gradient (EvolutionSpace.value uEvo t) x + W1p.gradient (mLim t) x),
          W1p.gradient (φ t) x⟫_ℝ =
    ∫ t in Ioo 0 T, ∫ x in (Ω : Set E),
      W1p.value (EvolutionSpace.value uEvo t) x *
        (1 - W1p.value (EvolutionSpace.value uEvo t) x - W1p.value (mLim t) x) *
        W1p.value (φ t) x := by
  have hm_bnds_n : ∀ k, ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ᵐ x ∂volume.restrict (Ω : Set E),
      0 ≤ ((W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).compLp
          (piecewiseConstLp hT (hN k) (mSeq k))) t x ∧
        ((W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).compLp
          (piecewiseConstLp hT (hN k) (mSeq k))) t x ≤ 1 := fun k ↦
    (hbox_seq k).mono fun _ hbt ↦ ((inAdmissibleBox_def Ω _ _).mp hbt).mono fun _ hbx ↦
      ⟨hbx.2.1, by linarith [hbx.1, hbx.2.2]⟩
  have hu_bnds_n : ∀ k, ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ᵐ x ∂volume.restrict (Ω : Set E),
      |((W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).compLp
        (piecewiseConstLp hT (hN k) (uSeq k))) t x| ≤ 1 := fun k ↦
    (hbox_seq k).mono fun _ hbt ↦ ((inAdmissibleBox_def Ω _ _).mp hbt).mono fun _ hbx ↦
      abs_le.mpr ⟨by linarith [hbx.1], by linarith [hbx.2.1, hbx.2.2]⟩
  have h1m_bnds_n : ∀ k, ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ᵐ x ∂volume.restrict (Ω : Set E),
      |(oneConstT Ω T - (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).compLp
        (piecewiseConstLp hT (hN k) (mSeq k))) t x| ≤ 1 := fun k ↦
    (rothe_hae_one_sub Ω ((W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).compLp
      (piecewiseConstLp hT (hN k) (mSeq k))) (hm_bnds_n k)).mono fun _ ht ↦ ht.mono fun _ hx ↦ hx.2
  have hlim_lhs : Tendsto (fun k ↦ ∫ t in Ioo 0 T, piecewiseConstLp hT (hN k) (fun j ↦
        (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).gelfandDual
          (discreteBackwardDiff T (N k) (uValSeq Ω (u₀ k) (uSeq k)) j)) t (φ t)) atTop
      (𝓝 (∫ t in Ioo 0 T, EvolutionSpace.timeDeriv uEvo t (φ t))) :=
    huEvo_td ▸ tendsto_integral_strongDual_apply_of_tendsto_toWeakSpace hdU_w φ
  have hlim_reg := rothe_reg_tendsto_zero Ω hT hlam hN hτ_lim hSeq φ
  have hlim_flux1 : Tendsto (fun k ↦ ∫ t in Ioo 0 T, ∫ x in (Ω : Set E),
      ⟪(oneConstT Ω T - (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).compLp
          (piecewiseConstLp hT (hN k) (mSeq k))) t x •
          ((W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).compLp
            (piecewiseConstLp hT (hN k) (uSeq k))) t x,
        ((W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).compLp φ) t x⟫_ℝ) atTop
      (𝓝 (∫ t in Ioo 0 T, ∫ x in (Ω : Set E),
        ⟪(oneConstT Ω T -
            (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).compLp mLim) t x •
            ((W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).compLp uVal) t x,
          ((W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).compLp φ) t x⟫_ℝ)) :=
    tendsto_integral_inner_smul_of_tendsto_lp_of_tendsto_toWeakSpace
      (tendsto_const_nhds.sub hm_strong) h1m_bnds_n hgU_bdd hgu_w _
  have hlim_flux2 : Tendsto (fun k ↦ ∫ t in Ioo 0 T, ∫ x in (Ω : Set E),
      ⟪((W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).compLp
          (piecewiseConstLp hT (hN k) (uSeq k))) t x •
          ((W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).compLp
            (piecewiseConstLp hT (hN k) (mSeq k))) t x,
        ((W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).compLp φ) t x⟫_ℝ) atTop
      (𝓝 (∫ t in Ioo 0 T, ∫ x in (Ω : Set E),
        ⟪((W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).compLp uVal) t x •
            ((W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).compLp mLim) t x,
          ((W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).compLp φ) t x⟫_ℝ)) :=
    tendsto_integral_inner_smul_of_tendsto_lp_of_tendsto_toWeakSpace
      hu_strong hu_bnds_n hgM_bdd hgm_w _
  have hlim_reac : Tendsto (fun k ↦ ⟪boxReacLpT
        ((W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).compLp
          (piecewiseConstLp hT (hN k) (uSeq k)),
         (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).compLp
          (piecewiseConstLp hT (hN k) (mSeq k))),
        (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).compLp φ⟫_ℝ) atTop
      (𝓝 ⟪boxReacLpT
        ((W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).compLp uVal,
         (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).compLp mLim),
        (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).compLp φ⟫_ℝ) := by
    have hc := ((innerSL ℝ
        ((W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).compLp φ)).continuous.tendsto _).comp
      (tendsto_boxReacLpT hu_strong hm_strong)
    simpa only [Function.comp_def, innerSL_apply_apply,
      real_inner_comm ((W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).compLp φ)] using hc
  have hlim_eq := tendsto_sub_add_limit_eq
    (fun k ↦ rothe_discrete_u_step_eq Ω hT (hN k) (hSeq k) (hbox_seq k) φ)
    hlim_lhs hlim_reg hlim_flux1 hlim_flux2 hlim_reac
  have hfl_lim_eq := rothe_flux_lim_eq Ω huEvo_val hbox_lim_lp (φ := φ)
  have hreac_lim_eq := rothe_reac_lim_eq Ω huEvo_val hbox_lim_lp (φ := φ)
  exact add_eq_of_eq_neg_add hlim_eq hfl_lim_eq hreac_lim_eq

/-- Weak-strong limit passage in the cross-diffusion cell PDE (`Definition 1.1`) along a
convergent Rothe subsequence. -/
theorem rothe_limit_u_pde (Ω : Opens E) [IsFiniteMeasure (volume.restrict (Ω : Set E))]
    {T lam : ℝ} (hT : 0 < T) (hlam : 0 ≤ lam) {N : ℕ → ℕ} (hN : ∀ k, 0 < N k)
    (hτ_lim : Tendsto (fun k ↦ T / (N k : ℝ)) atTop (𝓝 0))
    {u₀ : ℕ → Lp ℝ 2 (volume.restrict (Ω : Set E))} {m₀ : ℕ → W1p volume Ω 2}
    {uSeq mSeq wSeq : ℕ → ℕ → W1p volume Ω 2}
    (hSeq : ∀ k, IsImplicitEulerSeq Ω (T / (N k : ℝ)) lam (u₀ k) (m₀ k)
      (uSeq k) (mSeq k) (wSeq k))
    {uVal mLim : Lp (W1p volume Ω 2) 2 (volume.restrict (Ioo 0 T))}
    {χ : Lp (StrongDual ℝ (W1p volume Ω 2)) 2 (volume.restrict (Ioo 0 T))}
    {uEvo : EvolutionSpace (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)) 0 T}
    (huEvo_val : EvolutionSpace.value uEvo = uVal)
    (huEvo_td : EvolutionSpace.timeDeriv uEvo = χ)
    (hu_strong : Tendsto (fun k ↦ (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).compLp
        (piecewiseConstLp hT (hN k) (uSeq k))) atTop
      (𝓝 ((W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).compLp uVal)))
    (hm_strong : Tendsto (fun k ↦ (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).compLp
        (piecewiseConstLp hT (hN k) (mSeq k))) atTop
      (𝓝 ((W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).compLp mLim)))
    {M_gu M_gm : ℝ}
    (hgU_bdd : ∀ k, ‖(W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).compLp
        (piecewiseConstLp hT (hN k) (uSeq k))‖ ≤ M_gu)
    (hgM_bdd : ∀ k, ‖(W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).compLp
        (piecewiseConstLp hT (hN k) (mSeq k))‖ ≤ M_gm)
    (hgu_w : Tendsto (fun k ↦ toWeakSpace ℝ (Lp (Lp E 2 (volume.restrict (Ω : Set E))) 2
        (volume.restrict (Ioo 0 T)))
          ((W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).compLp
            (piecewiseConstLp hT (hN k) (uSeq k)))) atTop
      (𝓝 (toWeakSpace ℝ (Lp (Lp E 2 (volume.restrict (Ω : Set E))) 2
        (volume.restrict (Ioo 0 T)))
          ((W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).compLp uVal))))
    (hgm_w : Tendsto (fun k ↦ toWeakSpace ℝ (Lp (Lp E 2 (volume.restrict (Ω : Set E))) 2
        (volume.restrict (Ioo 0 T)))
          ((W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).compLp
            (piecewiseConstLp hT (hN k) (mSeq k)))) atTop
      (𝓝 (toWeakSpace ℝ (Lp (Lp E 2 (volume.restrict (Ω : Set E))) 2
        (volume.restrict (Ioo 0 T)))
          ((W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).compLp mLim))))
    (hdU_w : Tendsto (fun k ↦ toWeakSpace ℝ (Lp (StrongDual ℝ (W1p volume Ω 2)) 2
        (volume.restrict (Ioo 0 T))) (piecewiseConstLp hT (hN k) (fun j ↦
          (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).gelfandDual
            (discreteBackwardDiff T (N k) (uValSeq Ω (u₀ k) (uSeq k)) j)))) atTop
      (𝓝 (toWeakSpace ℝ (Lp (StrongDual ℝ (W1p volume Ω 2)) 2 (volume.restrict (Ioo 0 T))) χ)))
    (hbox_seq : ∀ k, ∀ᵐ t ∂volume.restrict (Ioo 0 T), InAdmissibleBox Ω
      (((W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).compLp
        (piecewiseConstLp hT (hN k) (uSeq k))) t)
      (((W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).compLp
        (piecewiseConstLp hT (hN k) (mSeq k))) t))
    (hbox_lim_lp : ∀ᵐ t ∂volume.restrict (Ioo 0 T), InAdmissibleBox Ω
      (((W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).compLp uVal) t)
      (((W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).compLp mLim) t))
    (φ : Lp (W1p volume Ω 2) 2 (volume.restrict (Ioo 0 T))) :
    (∫ t in Ioo 0 T, EvolutionSpace.timeDeriv uEvo t (φ t)) +
      ∫ t in Ioo 0 T, ∫ x in (Ω : Set E),
        ⟪(1 - W1p.value (EvolutionSpace.value uEvo t) x - W1p.value (mLim t) x) •
            W1p.gradient (EvolutionSpace.value uEvo t) x +
          W1p.value (EvolutionSpace.value uEvo t) x •
            (W1p.gradient (EvolutionSpace.value uEvo t) x + W1p.gradient (mLim t) x),
          W1p.gradient (φ t) x⟫_ℝ =
    ∫ t in Ioo 0 T, ∫ x in (Ω : Set E),
      W1p.value (EvolutionSpace.value uEvo t) x *
        (1 - W1p.value (EvolutionSpace.value uEvo t) x - W1p.value (mLim t) x) *
        W1p.value (φ t) x :=
  let : IsFiniteMeasure (volume.restrict (Ioo 0 T)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  rothe_limit_u_pde_aux Ω hT hlam hN hτ_lim hSeq huEvo_val huEvo_td hu_strong hm_strong
    hgU_bdd hgM_bdd hgu_w hgm_w hdU_w hbox_seq hbox_lim_lp φ

end RotheLimitHelpers

end Papers.arxiv_2407_11228
end
