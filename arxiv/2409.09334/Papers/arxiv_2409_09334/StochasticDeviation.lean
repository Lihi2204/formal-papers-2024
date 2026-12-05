module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zishun Liu, Saber Jafarpour, Yongxin Chen,
   "Probabilistic Reachability of Discrete-Time Nonlinear Stochastic Systems", arXiv:2409.09334
   (v1), https://arxiv.org/abs/2409.09334v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Statistics.HighDimensional.SubgaussianProcess
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2409_09334.Amgf
public import Papers.arxiv_2409_09334.ConcentrationAndExpectation
public import Papers.arxiv_2409_09334.Defs

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Independence.CondExp

/-!
# High-Probability Stochastic Deviation Bounds via the AMGF

This module formalizes Section 4 of `arXiv:2409.09334v1`, establishing the sharp
$O(\sqrt{\log(1 / \delta)})$ probabilistic bound on the stochastic deviation $\|X_t - x_t\|$ for
discrete-time nonlinear stochastic systems under Lipschitz drift and independent sub-Gaussian
disturbances, together with the time-invariant specialization, linear-system recovery, and
comparison with worst-case union-bound analysis.

## Main declarations

- `Papers.arxiv_2409_09334.amgf_smul`: scalar scaling identity for the AMGF.
- `Papers.arxiv_2409_09334.amgf_norm_concentration`: Euclidean norm concentration from a
  global AMGF bound (`lemma: salf to sg`, `app: lemma 4.2`), valid for all dimensions $n \ge 0$
  and $\sigma \ge 0$.
- `Papers.arxiv_2409_09334.integral_amgf_stochDev_le`: inductive evolution of
  $\mathbb{E}[\Phi_{n,\lambda}(X_t - x_t)] \le e^{\lambda^2 \Psi_t / 2}$ without dividing by
  Lipschitz constants $L_k$.
- `Papers.arxiv_2409_09334.stochDev_prob_bound`: high-probability bound
  $\mathbb{P}(\|X_t - x_t\| \le r_{\delta, t}) \ge 1 - \delta$ (`thm: high-prob`, `eq: thm1`).
- `Papers.arxiv_2409_09334.stochDev_prob_bound_time_invariant`,
  `Papers.arxiv_2409_09334.stochDev_prob_bound_time_invariant_sq_eq_one`: time-invariant closed
  forms (`eq:timeinvariant`) for both $L^2 \ne 1$ and $L^2 = 1$.
- `Papers.arxiv_2409_09334.stochDev_prob_bound_linear_recovery`,
  `Papers.arxiv_2409_09334.linear_stochDev_prob_bound_time_invariant`: §4.4 exact recovery of
  the linear sub-Gaussian deviation radius (`eq: linear`).
- `Papers.arxiv_2409_09334.worstCaseRadius`, `Papers.arxiv_2409_09334.worstCaseRadiusLiteral`,
  `Papers.arxiv_2409_09334.worstCase_union_noise_bound`,
  `Papers.arxiv_2409_09334.stochDev_le_sum_mul_sqrt_psiFactor`,
  `Papers.arxiv_2409_09334.worstCase_stochDev_prob_bound`,
  `Papers.arxiv_2409_09334.sqrt_capPsi_le_sum_sqrt_psiFactor`,
  `Papers.arxiv_2409_09334.stochDevRadius_le_worstCaseRadius`: worst-case union-bound analysis
  (`subsec: comparison`, `eq: bound wt`–`eq: sd by worst`) and proof that `stochDevRadius` is
  always at least as tight as `worstCaseRadius`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2409.09334v1`, Section 4):
- `\label{lemma: salf to sg}`, `\label{app: lemma 4.2}`: `amgf_norm_concentration`.
- `\label{thm: high-prob}`, `\eqref{eq: thm1}`:
  `integral_amgf_stochDev_le`, `stochDev_prob_bound`.
- `\eqref{eq:timeinvariant}`: `stochDev_prob_bound_time_invariant`,
  `stochDev_prob_bound_time_invariant_sq_eq_one`.
- `\eqref{eq: linear}`: `stochDev_prob_bound_linear_recovery`,
  `linear_stochDev_prob_bound_time_invariant`.
- `\label{subsec: comparison}`, `\eqref{eq: bound wt}`–`\eqref{eq: sd by worst}`:
  `worstCaseRadius`, `worstCase_union_noise_bound`, `stochDev_le_sum_mul_sqrt_psiFactor`,
  `worstCase_stochDev_prob_bound`, `stochDevRadius_le_worstCaseRadius`.

## Formalization Notes

- In `\label{thm: high-prob}` (`main.tex:536-542`, proof at `main.tex:593-620`) and
  `\label{subsec: comparison}` (`main.tex:675-732`), the paper defines $\Psi_t$ via $\psi_k^{-1}$
  and divides trajectories by $\prod_{k=0}^{t-1} L_k$, which fails when some $L_k = 0$ (allowed by
  `\label{ass: Lipschitz f}`, $L_k \ge 0$). `integral_amgf_stochDev_le`, `stochDev_prob_bound`,
  and `worstCase_stochDev_prob_bound` avoid dividing by $L_k$ and remain valid for all
  $L_k \ge 0$.
-/

public section

namespace Papers.arxiv_2409_09334

open MeasureTheory ProbabilityTheory Metric Set Filter
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Convex Matrix.Norms.L2Operator

/-! ### 1. AMGF Scaling and Norm Concentration (`lemma: salf to sg`) -/

section AMGFNormConcentration

/-- Scalar scaling identity for the AMGF: $\Phi_{n,\lambda}(r x) = \Phi_{n,\lambda r}(x)$. -/
theorem amgf_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (lam r : ℝ) (x : E) :
    amgf lam (r • x) = amgf (lam * r) x := by
  rw [amgf_def, amgf_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun l ↦ ?_)
  dsimp only
  rw [real_inner_smul_right, mul_assoc]

/-- Norm concentration from a global AMGF bound: if
$\mathbb{E}[\Phi_{n,\lambda}(X)] \le e^{\lambda^2 \sigma^2 / 2}$ for every $\lambda \in \mathbb{R}$
(with $\sigma \ge 0$), then for all $\delta, \varepsilon \in (0, 1)$,
$\mathbb{P}(\|X\| \le \sqrt{\sigma^2 (\varepsilon_1 n + \varepsilon_2 \log(1 / \delta))}) \ge
1 - \delta$. Holds for all dimensions $n \ge 0$ and all $\sigma \ge 0$. -/
theorem amgf_norm_concentration {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {X : Ω → EuclideanSpace ℝ (Fin n)}
    (hX_meas : AEMeasurable X P) {σ : ℝ} (hσ : 0 ≤ σ)
    (h_amgf : ∀ lam : ℝ, Integrable (fun ω ↦ amgf lam (X ω)) P ∧
      ∫ ω, amgf lam (X ω) ∂P ≤ Real.exp (lam ^ 2 * σ ^ 2 / 2))
    {δ ε : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hε0 : 0 < ε) (hε1 : ε < 1) :
    1 - δ ≤ P.real {ω | ‖X ω‖ ≤ √(σ ^ 2 * (eps1 ε * n + eps2 ε * Real.log (1 / δ)))} := by
  let r : ℝ := √(σ ^ 2 * (eps1 ε * n + eps2 ε * Real.log (1 / δ)))
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have huniv : {ω | ‖X ω‖ ≤ r} = Set.univ := by
      ext ω
      have hx0 : X ω = 0 := Subsingleton.elim _ _
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, hx0, norm_zero]
      exact Real.sqrt_nonneg _
    rw [huniv, Measure.real, measure_univ, ENNReal.toReal_one]
    linarith
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    let E := EuclideanSpace ℝ (Fin n)
    let μO := Convex.orthogonalHaarMeasure E
    let Xtilde : (E ≃ₗᵢ[ℝ] E) × Ω → E := fun p ↦ p.1 (X p.2)
    have hXtilde_subG : IsSubGaussianVec Xtilde σ (μO.prod P) :=
      isSubGaussianVec_haar_prod_of_amgf_le X hX_meas σ hσ h_amgf
    have hconc := subGaussian_norm_concentration hXtilde_subG hδ0 hδ1 hε0 hε1
    have hset :
        {p : (E ≃ₗᵢ[ℝ] E) × Ω | ‖Xtilde p‖ ≤ r} = Set.univ ×ˢ {ω | ‖X ω‖ ≤ r} := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_univ, true_and, Xtilde,
        LinearIsometryEquiv.norm_map]
    have hprod : (μO.prod P).real (Set.univ ×ˢ {ω | ‖X ω‖ ≤ r}) = P.real {ω | ‖X ω‖ ≤ r} := by
      rw [Measure.real, Measure.prod_prod, measure_univ, one_mul]
      rfl
    rw [hset, hprod] at hconc
    exact hconc

/-- Strict $\sigma > 0$ specialization of `amgf_norm_concentration`. -/
theorem amgf_norm_concentration_of_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {X : Ω → EuclideanSpace ℝ (Fin n)}
    (hX_meas : AEMeasurable X P) {σ : ℝ} (hσ : 0 < σ)
    (h_amgf : ∀ lam : ℝ, Integrable (fun ω ↦ amgf lam (X ω)) P ∧
      ∫ ω, amgf lam (X ω) ∂P ≤ Real.exp (lam ^ 2 * σ ^ 2 / 2))
    {δ ε : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hε0 : 0 < ε) (hε1 : ε < 1) :
    1 - δ ≤ P.real {ω | ‖X ω‖ ≤ √(σ ^ 2 * (eps1 ε * n + eps2 ε * Real.log (1 / δ)))} :=
  amgf_norm_concentration hX_meas hσ.le h_amgf hδ0 hδ1 hε0 hε1

end AMGFNormConcentration

/-! ### 2. Inductive AMGF Evolution & High-Probability Bound (`thm: high-prob`) -/

section HighProbStochasticDeviation

@[instance_reducible]
private def noiseFiltration {Ω E : Type*} [MeasurableSpace E]
    (w : ℕ → Ω → E) (t : ℕ) : MeasurableSpace Ω :=
  ⨆ k ∈ Set.Iio t, MeasurableSpace.comap (w k) inferInstance

private lemma noiseFiltration_le {Ω E : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace E]
    {w : ℕ → Ω → E} (hw : ∀ k, Measurable (w k)) (t : ℕ) :
    noiseFiltration w t ≤ mΩ :=
  iSup₂_le fun k _ ↦ (hw k).comap_le

private lemma noiseFiltration_mono {Ω E : Type*} [MeasurableSpace E]
    (w : ℕ → Ω → E) {s t : ℕ} (hst : s ≤ t) :
    noiseFiltration w s ≤ noiseFiltration w t :=
  biSup_mono fun _ hk ↦ lt_of_lt_of_le hk hst

private lemma indep_noiseFiltration {Ω E : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace E]
    {P : Measure Ω} {w : ℕ → Ω → E} (hw_meas : ∀ k, Measurable (w k))
    (hw_indep : iIndepFun w P) (t : ℕ) :
    Indep (noiseFiltration w t) (MeasurableSpace.comap (w t) inferInstance) P := by
  have hind := indep_iSup_of_disjoint (fun k ↦ (hw_meas k).comap_le) hw_indep
    (Set.disjoint_singleton_right.mpr (Set.mem_Iio.not.mpr (lt_irrefl t)))
  exact indep_of_indep_of_le_right hind
    (le_biSup (fun k ↦ MeasurableSpace.comap (w k) inferInstance) (Set.mem_singleton t))

private lemma isDriftLipschitz_continuous {E U : Type*} [PseudoMetricSpace E]
    {f : E → U → ℕ → E} {L : ℕ → ℝ} (hLip : IsDriftLipschitz f L) (u : U) (k : ℕ) :
    Continuous (fun x ↦ f x u k) := by
  have hK : LipschitzWith ⟨L k, hLip.nonneg k⟩ (fun x ↦ f x u k) :=
    lipschitzWith_iff_dist_le_mul.mpr fun x y ↦ hLip.dist_le k x y u
  exact hK.continuous

private lemma measurable_stochTrajectory_noiseFiltration {Ω : Type*} {n p : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℕ → EuclideanSpace ℝ (Fin n)}
    {L : ℕ → ℝ} (hLip : IsDriftLipschitz f L) (w : ℕ → Ω → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin p)) (t : ℕ) :
    Measurable[noiseFiltration w t] (stochTrajectory f w x₀ u t) := by
  induction t with
  | zero =>
    have h0 : stochTrajectory f w x₀ u 0 = fun _ ↦ x₀ := by
      ext ω j
      simp only [stochTrajectory_zero]
    rw [h0]
    exact measurable_const
  | succ t ih =>
    have hsucc : stochTrajectory f w x₀ u (t + 1) =
        fun ω ↦ f (stochTrajectory f w x₀ u t ω) (u t) t + w t ω := by
      ext ω j
      simp only [stochTrajectory_succ]
    rw [hsucc]
    have hprev : Measurable[noiseFiltration w (t + 1)] (stochTrajectory f w x₀ u t) :=
      ih.mono (noiseFiltration_mono w (Nat.le_succ t)) le_rfl
    have hf : Measurable[noiseFiltration w (t + 1)]
        (fun ω ↦ f (stochTrajectory f w x₀ u t ω) (u t) t) :=
      (isDriftLipschitz_continuous hLip (u t) t).measurable.comp hprev
    have hwt : Measurable[noiseFiltration w (t + 1)] (w t) :=
      (measurable_iff_comap_le.mpr le_rfl).mono
        (le_biSup (fun k ↦ MeasurableSpace.comap (w k) inferInstance) (Nat.lt_succ_self t)) le_rfl
    exact hf.add hwt

private lemma integrable_and_integral_le_of_lintegral_le {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {g : α → ℝ} {B : ℝ} (hg_meas : AEStronglyMeasurable g μ)
    (hg_nonneg : ∀ a, 0 ≤ g a) (hB : 0 ≤ B)
    (hlint : ∫⁻ a, ENNReal.ofReal (g a) ∂μ ≤ ENNReal.ofReal B) :
    Integrable g μ ∧ ∫ a, g a ∂μ ≤ B := by
  have hfin : HasFiniteIntegral g μ := by
    rw [HasFiniteIntegral]
    have heq : (fun a ↦ ‖g a‖ₑ) = fun a ↦ ENNReal.ofReal (g a) := by
      ext a
      exact Real.eNorm_of_nonneg (hg_nonneg a)
    rw [heq]
    exact lt_of_le_of_lt hlint ENNReal.ofReal_lt_top
  have hint : Integrable g μ := ⟨hg_meas, hfin⟩
  refine ⟨hint, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff hB,
    ofReal_integral_eq_lintegral_ofReal hint (ae_of_all μ hg_nonneg)]
  exact hlint

/-- Inductive evolution of the expected AMGF along the stochastic deviation: for every time
$t \ge 0$ and $\lambda \in \mathbb{R}$, $\Phi_{n,\lambda}(X_t - x_t)$ is $P$-integrable with
$\mathbb{E}[\Phi_{n,\lambda}(X_t - x_t)] \le e^{\lambda^2 \Psi_t / 2}$. Proved directly without
dividing by $L_k$, so it remains valid when some $L_k = 0$. -/
theorem integral_amgf_stochDev_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n p : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℕ → EuclideanSpace ℝ (Fin n)}
    {L σ : ℕ → ℝ} (hLip : IsDriftLipschitz f L)
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin n)} (hw_meas : ∀ k, Measurable (w k))
    (hw_subG : ∀ k, IsSubGaussianVec (w k) (σ k) P) (hw_indep : iIndepFun w P)
    (x₀ : EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin p))
    (t : ℕ) (lam : ℝ) :
    Integrable (fun ω ↦ amgf lam (stochTrajectory f w x₀ u t ω - detTrajectory f x₀ u t)) P ∧
      ∫ ω, amgf lam (stochTrajectory f w x₀ u t ω - detTrajectory f x₀ u t) ∂P ≤
        Real.exp (lam ^ 2 * capPsi L σ t / 2) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hempty : IsEmpty (Metric.sphere (0 : EuclideanSpace ℝ (Fin 0)) 1) :=
      ⟨fun l ↦ by
        have hl : (l : EuclideanSpace ℝ (Fin 0)) = 0 := Subsingleton.elim _ _
        have hd : dist (l : EuclideanSpace ℝ (Fin 0)) 0 = 1 := mem_sphere.mp l.2
        rw [hl, dist_self] at hd
        exact zero_ne_one hd⟩
    have hzero :
        (fun ω ↦ amgf lam (stochTrajectory f w x₀ u t ω - detTrajectory f x₀ u t)) =
          fun _ ↦ (0 : ℝ) := by
      ext ω
      rw [amgf_def, integral_of_isEmpty]
    rw [hzero]
    exact ⟨integrable_const 0, by simpa using (Real.exp_pos _).le⟩
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    let E := EuclideanSpace ℝ (Fin n)
    induction t generalizing lam with
    | zero =>
      have h0 :
          (fun ω ↦ amgf lam (stochTrajectory f w x₀ u 0 ω - detTrajectory f x₀ u 0)) =
            fun _ ↦ (1 : ℝ) := by
        ext ω
        rw [stochTrajectory_zero, detTrajectory_zero, sub_self, amgf_zero_vec]
      rw [h0, capPsi_zero, mul_zero, zero_div, Real.exp_zero]
      exact ⟨integrable_const 1, by simp⟩
    | succ t ih =>
      let v : Ω → E := fun ω ↦ stochTrajectory f w x₀ u t ω - detTrajectory f x₀ u t
      let β : Ω → E :=
        fun ω ↦ f (stochTrajectory f w x₀ u t ω) (u t) t - f (detTrajectory f x₀ u t) (u t) t
      have hv_succ : ∀ ω,
          stochTrajectory f w x₀ u (t + 1) ω - detTrajectory f x₀ u (t + 1) = β ω + w t ω :=
        fun ω ↦ by
          rw [stochTrajectory_succ, detTrajectory_succ]
          dsimp only [β]
          abel
      have hβ_filt : Measurable[noiseFiltration w t] β :=
        ((isDriftLipschitz_continuous hLip (u t) t).sub continuous_const).measurable.comp
          (measurable_stochTrajectory_noiseFiltration hLip w x₀ u t)
      have hβ_meas : Measurable β := hβ_filt.mono (noiseFiltration_le hw_meas t) le_rfl
      have hpair_meas : Measurable (fun ω ↦ (β ω, w t ω)) := hβ_meas.prodMk (hw_meas t)
      have hmap_prod :
          P.map (fun ω ↦ (β ω, w t ω)) = (P.map β).prod (P.map (w t)) := by
        have hres := TauCeti.Probability.map_restrict_prodMk_eq_prod_of_indep
          (noiseFiltration_le hw_meas t) hβ_filt (hw_meas t)
          (indep_noiseFiltration hw_meas hw_indep t).symm (A := Set.univ) MeasurableSet.univ
        simpa only [Measure.restrict_univ] using hres
      let F : E × E → ℝ≥0∞ := fun q ↦ ENNReal.ofReal (amgf lam (q.1 + q.2))
      have hF_meas : Measurable F :=
        ENNReal.measurable_ofReal.comp
          ((measurable_amgf lam).comp (measurable_fst.add measurable_snd))
      have hβ_bound : ∀ ω, ‖β ω‖ ≤ ‖L t • v ω‖ := fun ω ↦ by
        rw [norm_smul, Real.norm_of_nonneg (hLip.nonneg t)]
        exact hLip.norm_sub_le t (stochTrajectory f w x₀ u t ω) (detTrajectory f x₀ u t) (u t)
      have hih := ih (lam * L t)
      have hlint : ∫⁻ ω, ENNReal.ofReal (amgf lam (β ω + w t ω)) ∂P ≤
          ENNReal.ofReal (Real.exp (lam ^ 2 * capPsi L σ (t + 1) / 2)) := by
        calc
          ∫⁻ ω, ENNReal.ofReal (amgf lam (β ω + w t ω)) ∂P
              = ∫⁻ q, F q ∂(P.map (fun ω ↦ (β ω, w t ω))) :=
            (lintegral_map hF_meas hpair_meas).symm
          _ = ∫⁻ q, F q ∂((P.map β).prod (P.map (w t))) := by rw [hmap_prod]
          _ = ∫⁻ y, ∫⁻ z, F (y, z) ∂(P.map (w t)) ∂(P.map β) :=
            lintegral_prod F hF_meas.aemeasurable
          _ = ∫⁻ y, ∫⁻ ω', ENNReal.ofReal (amgf lam (y + w t ω')) ∂P ∂(P.map β) := by
            refine lintegral_congr fun y ↦ ?_
            have hy_meas : Measurable (fun z : E ↦ ENNReal.ofReal (amgf lam (y + z))) :=
              ENNReal.measurable_ofReal.comp ((measurable_amgf lam).comp (measurable_const.add
                measurable_id))
            exact lintegral_map hy_meas (hw_meas t)
          _ ≤ ∫⁻ y, ENNReal.ofReal (Real.exp (lam ^ 2 * σ t ^ 2 / 2) * amgf lam y)
                ∂(P.map β) := by
            refine lintegral_mono fun y ↦ ?_
            have hdec := integral_amgf_add_le lam (σ t) y (hw_meas t).aemeasurable (hw_subG t)
            rw [← ofReal_integral_eq_lintegral_ofReal hdec.1
              (ae_of_all P fun ω' ↦ amgf_nonneg lam (y + w t ω'))]
            exact ENNReal.ofReal_le_ofReal hdec.2
          _ = ENNReal.ofReal (Real.exp (lam ^ 2 * σ t ^ 2 / 2)) *
                ∫⁻ y, ENNReal.ofReal (amgf lam y) ∂(P.map β) := by
            have hmul : (fun y : E ↦ ENNReal.ofReal
                (Real.exp (lam ^ 2 * σ t ^ 2 / 2) * amgf lam y)) =
                fun y : E ↦ ENNReal.ofReal (Real.exp (lam ^ 2 * σ t ^ 2 / 2)) *
                  ENNReal.ofReal (amgf lam y) := by
              ext y
              exact ENNReal.ofReal_mul (Real.exp_pos _).le
            rw [hmul]
            exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
          _ = ENNReal.ofReal (Real.exp (lam ^ 2 * σ t ^ 2 / 2)) *
                ∫⁻ ω, ENNReal.ofReal (amgf lam (β ω)) ∂P := by
            congr 1
            exact lintegral_map (f := fun y : E ↦ ENNReal.ofReal (amgf lam y))
              (ENNReal.measurable_ofReal.comp (measurable_amgf lam)) hβ_meas
          _ ≤ ENNReal.ofReal (Real.exp (lam ^ 2 * σ t ^ 2 / 2)) *
                ∫⁻ ω, ENNReal.ofReal (amgf (lam * L t) (v ω)) ∂P := by
            refine mul_le_mul_right ?_ _
            refine lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal ?_
            calc
              amgf lam (β ω) ≤ amgf lam (L t • v ω) := amgf_le_amgf_of_norm_le lam (hβ_bound ω)
              _ = amgf (lam * L t) (v ω) := amgf_smul lam (L t) (v ω)
          _ ≤ ENNReal.ofReal (Real.exp (lam ^ 2 * σ t ^ 2 / 2)) *
                ENNReal.ofReal (Real.exp ((lam * L t) ^ 2 * capPsi L σ t / 2)) := by
            refine mul_le_mul_right ?_ _
            rw [← ofReal_integral_eq_lintegral_ofReal hih.1
              (ae_of_all P fun ω ↦ amgf_nonneg (lam * L t) (v ω))]
            exact ENNReal.ofReal_le_ofReal hih.2
          _ = ENNReal.ofReal (Real.exp (lam ^ 2 * capPsi L σ (t + 1) / 2)) := by
            rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, capPsi_succ]
            congr 2
            ring
      have hsucc_eq :
          (fun ω ↦ amgf lam (stochTrajectory f w x₀ u (t + 1) ω - detTrajectory f x₀ u (t + 1))) =
            fun ω ↦ amgf lam (β ω + w t ω) := by
        ext ω
        rw [hv_succ ω]
      have hg_meas : AEStronglyMeasurable (fun ω ↦ amgf lam (β ω + w t ω)) P :=
        ((measurable_amgf lam).comp (hβ_meas.add (hw_meas t))).aestronglyMeasurable
      rw [hsucc_eq]
      exact integrable_and_integral_le_of_lintegral_le hg_meas
        (fun ω ↦ amgf_nonneg lam (β ω + w t ω)) (Real.exp_pos _).le hlint

/-- High-probability bound on nonlinear stochastic deviation: under Lipschitz drift
`IsDriftLipschitz f L` and independent sub-Gaussian disturbances `w k ~ subG(σ_k^2)`, for all
$t \ge 0$, $\delta \in (0, 1)$, and $\varepsilon \in (0, 1)$,
$\mathbb{P}(\|X_t - x_t\| \le r_{\delta, t}) \ge 1 - \delta$. -/
theorem stochDev_prob_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n p : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℕ → EuclideanSpace ℝ (Fin n)}
    {L σ : ℕ → ℝ} (hLip : IsDriftLipschitz f L)
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin n)} (hw_meas : ∀ k, Measurable (w k))
    (hw_subG : ∀ k, IsSubGaussianVec (w k) (σ k) P) (hw_indep : iIndepFun w P)
    (x₀ : EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin p))
    (t : ℕ) {δ ε : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hε0 : 0 < ε) (hε1 : ε < 1) :
    1 - δ ≤
      P.real {ω | ‖stochTrajectory f w x₀ u t ω - detTrajectory f x₀ u t‖ ≤
        stochDevRadius n L σ δ ε t} := by
  let X : Ω → EuclideanSpace ℝ (Fin n) :=
    fun ω ↦ stochTrajectory f w x₀ u t ω - detTrajectory f x₀ u t
  have hX_meas : AEMeasurable X P :=
    (((measurable_stochTrajectory_noiseFiltration hLip w x₀ u t).mono
      (noiseFiltration_le hw_meas t) le_rfl).sub_const _).aemeasurable
  have h_amgf : ∀ lam : ℝ, Integrable (fun ω ↦ amgf lam (X ω)) P ∧
      ∫ ω, amgf lam (X ω) ∂P ≤ Real.exp (lam ^ 2 * (√(capPsi L σ t)) ^ 2 / 2) := by
    intro lam
    rw [Real.sq_sqrt (capPsi_nonneg L σ t)]
    exact integral_amgf_stochDev_le hLip hw_meas hw_subG hw_indep x₀ u t lam
  have hconc := amgf_norm_concentration hX_meas (Real.sqrt_nonneg _) h_amgf hδ0 hδ1 hε0 hε1
  simpa only [Real.sq_sqrt (capPsi_nonneg L σ t), ← stochDevRadius_def] using hconc

/-- Closed form of `stochDevRadius` in the time-invariant regime when `L ^ 2 ≠ 1`. -/
theorem stochDevRadius_const_of_sq_ne_one (n : ℕ) {L : ℝ} (hL : L ^ 2 ≠ 1) (σ δ ε : ℝ)
    (t : ℕ) :
    stochDevRadius n (fun _ ↦ L) (fun _ ↦ σ) δ ε t =
      √(σ ^ 2 * (L ^ (2 * t) - 1) / (L ^ 2 - 1) * (eps1 ε * n + eps2 ε * Real.log (1 / δ))) := by
  rw [stochDevRadius_def, capPsi_const_of_sq_ne_one hL]

/-- Closed form of `stochDevRadius` in the time-invariant regime when `L ^ 2 = 1`. -/
theorem stochDevRadius_const_of_sq_eq_one (n : ℕ) {L : ℝ} (hL : L ^ 2 = 1) (σ δ ε : ℝ)
    (t : ℕ) :
    stochDevRadius n (fun _ ↦ L) (fun _ ↦ σ) δ ε t =
      √((t : ℝ) * σ ^ 2 * (eps1 ε * n + eps2 ε * Real.log (1 / δ))) := by
  rw [stochDevRadius_def, capPsi_const_of_sq_eq_one hL]

/-- Time-invariant specialization of `stochDev_prob_bound` when `L ^ 2 ≠ 1`. -/
theorem stochDev_prob_bound_time_invariant {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n p : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℕ → EuclideanSpace ℝ (Fin n)}
    {L σ : ℝ} (hL : L ^ 2 ≠ 1) (hLip : IsDriftLipschitz f (fun _ ↦ L))
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin n)} (hw_meas : ∀ k, Measurable (w k))
    (hw_subG : ∀ k, IsSubGaussianVec (w k) σ P) (hw_indep : iIndepFun w P)
    (x₀ : EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin p))
    (t : ℕ) {δ ε : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hε0 : 0 < ε) (hε1 : ε < 1) :
    1 - δ ≤
      P.real {ω | ‖stochTrajectory f w x₀ u t ω - detTrajectory f x₀ u t‖ ≤
        √(σ ^ 2 * (L ^ (2 * t) - 1) / (L ^ 2 - 1) *
          (eps1 ε * n + eps2 ε * Real.log (1 / δ)))} := by
  rw [← stochDevRadius_const_of_sq_ne_one n hL σ δ ε t]
  exact stochDev_prob_bound hLip hw_meas hw_subG hw_indep x₀ u t hδ0 hδ1 hε0 hε1

/-- Time-invariant specialization of `stochDev_prob_bound` at the critical boundary
`L ^ 2 = 1`. -/
theorem stochDev_prob_bound_time_invariant_sq_eq_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n p : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℕ → EuclideanSpace ℝ (Fin n)}
    {L σ : ℝ} (hL : L ^ 2 = 1) (hLip : IsDriftLipschitz f (fun _ ↦ L))
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin n)} (hw_meas : ∀ k, Measurable (w k))
    (hw_subG : ∀ k, IsSubGaussianVec (w k) σ P) (hw_indep : iIndepFun w P)
    (x₀ : EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin p))
    (t : ℕ) {δ ε : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hε0 : 0 < ε) (hε1 : ε < 1) :
    1 - δ ≤
      P.real {ω | ‖stochTrajectory f w x₀ u t ω - detTrajectory f x₀ u t‖ ≤
        √((t : ℝ) * σ ^ 2 * (eps1 ε * n + eps2 ε * Real.log (1 / δ)))} := by
  rw [← stochDevRadius_const_of_sq_eq_one n hL σ δ ε t]
  exact stochDev_prob_bound hLip hw_meas hw_subG hw_indep x₀ u t hδ0 hδ1 hε0 hε1

/-- Linear specialization: `stochDev_prob_bound` applied to linear dynamics
$x_{t+1} = A x_t + B u_t + w_t$ with $L_t \equiv \|A\|$ yields the identical deviation radius as
`linear_stochDev_prob_bound`. -/
theorem stochDev_prob_bound_linear_recovery {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n p : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ) {σ : ℕ → ℝ}
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin n)} (hw_meas : ∀ k, Measurable (w k))
    (hw_subG : ∀ k, IsSubGaussianVec (w k) (σ k) P) (hw_indep : iIndepFun w P)
    (x₀ : EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin p)) (t : ℕ) {δ ε : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hε0 : 0 < ε) (hε1 : ε < 1) :
    1 - δ ≤
      P.real {ω |
        ‖stochTrajectory (fun x u _ ↦ A.toEuclideanLin x + B.toEuclideanLin u) w x₀ u t ω -
          detTrajectory (fun x u _ ↦ A.toEuclideanLin x + B.toEuclideanLin u) x₀ u t‖ ≤
          stochDevRadius n (fun _ ↦ ‖A‖) σ δ ε t} :=
  stochDev_prob_bound (isDriftLipschitz_linear A B) hw_meas hw_subG hw_indep x₀ u t
    hδ0 hδ1 hε0 hε1

/-- Time-invariant linear system closed form for `‖A‖ ^ 2 ≠ 1`. -/
theorem linear_stochDev_prob_bound_time_invariant {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n p : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ) (hA : ‖A‖ ^ 2 ≠ 1)
    {σ : ℝ} {w : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    (hw_subG : ∀ k, IsSubGaussianVec (w k) σ P) (hw_indep : iIndepFun w P)
    (x₀ : EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin p)) (t : ℕ) {δ ε : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hε0 : 0 < ε) (hε1 : ε < 1) :
    1 - δ ≤
      P.real {ω |
        ‖stochTrajectory (fun x u _ ↦ A.toEuclideanLin x + B.toEuclideanLin u) w x₀ u t ω -
          detTrajectory (fun x u _ ↦ A.toEuclideanLin x + B.toEuclideanLin u) x₀ u t‖ ≤
          √(σ ^ 2 * (‖A‖ ^ (2 * t) - 1) / (‖A‖ ^ 2 - 1) *
            (eps1 ε * n + eps2 ε * Real.log (1 / δ)))} := by
  rw [← stochDevRadius_const_of_sq_ne_one n hA σ δ ε t]
  exact linear_stochDev_prob_bound A B hw_subG hw_indep x₀ u t hδ0 hδ1 hε0 hε1

/-- Time-invariant linear system closed form at the critical boundary `‖A‖ ^ 2 = 1`. -/
theorem linear_stochDev_prob_bound_time_invariant_sq_eq_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n p : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ) (hA : ‖A‖ ^ 2 = 1)
    {σ : ℝ} {w : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    (hw_subG : ∀ k, IsSubGaussianVec (w k) σ P) (hw_indep : iIndepFun w P)
    (x₀ : EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin p)) (t : ℕ) {δ ε : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hε0 : 0 < ε) (hε1 : ε < 1) :
    1 - δ ≤
      P.real {ω |
        ‖stochTrajectory (fun x u _ ↦ A.toEuclideanLin x + B.toEuclideanLin u) w x₀ u t ω -
          detTrajectory (fun x u _ ↦ A.toEuclideanLin x + B.toEuclideanLin u) x₀ u t‖ ≤
          √((t : ℝ) * σ ^ 2 * (eps1 ε * n + eps2 ε * Real.log (1 / δ)))} := by
  rw [← stochDevRadius_const_of_sq_eq_one n hA σ δ ε t]
  exact linear_stochDev_prob_bound A B hw_subG hw_indep x₀ u t hδ0 hδ1 hε0 hε1

end HighProbStochasticDeviation

/-! ### 3. Comparison with Worst-Case Analysis (`subsec: comparison`) -/

section WorstCaseComparison

/-- Safe worst-case stochastic deviation radius, replacing $\psi_{t-1}^{1/2} \psi_k^{-1/2}$ by
$\sqrt{\prod_{j=k+1}^{t-1} L_j^2}$ so it remains well-defined when some $L_k = 0$. -/
noncomputable def worstCaseRadius (n : ℕ) (L σ : ℕ → ℝ) (δ ε : ℝ) (t : ℕ) : ℝ :=
  ∑ k ∈ Finset.range t, σ k * √(psiFactor L k t * (eps1 ε * n + eps2 ε * Real.log (t / δ)))

lemma worstCaseRadius_def (n : ℕ) (L σ : ℕ → ℝ) (δ ε : ℝ) (t : ℕ) :
    worstCaseRadius n L σ δ ε t =
      ∑ k ∈ Finset.range t,
        σ k * √(psiFactor L k t * (eps1 ε * n + eps2 ε * Real.log (t / δ))) := by
  rw [worstCaseRadius]

@[simp, grind =]
lemma worstCaseRadius_zero (n : ℕ) (L σ : ℕ → ℝ) (δ ε : ℝ) :
    worstCaseRadius n L σ δ ε 0 = 0 := by
  simp only [worstCaseRadius_def, Finset.range_zero, Finset.sum_empty]

lemma worstCaseRadius_nonneg {n : ℕ} {L σ : ℕ → ℝ} {t : ℕ} (hσ : ∀ k < t, 0 ≤ σ k)
    (δ ε : ℝ) :
    0 ≤ worstCaseRadius n L σ δ ε t := by
  rw [worstCaseRadius_def]
  refine Finset.sum_nonneg fun k hk ↦ ?_
  exact mul_nonneg (hσ k (Finset.mem_range.mp hk)) (Real.sqrt_nonneg _)

/-- Literal worst-case radius $\sqrt{\psi_{t-1}} \sum_{k=0}^{t-1} \sigma_k
\sqrt{\psi_k^{-1} (\varepsilon_1 n + \varepsilon_2 \log(t / \delta))}$. -/
noncomputable def worstCaseRadiusLiteral (n : ℕ) (L σ : ℕ → ℝ) (δ ε : ℝ) (t : ℕ) : ℝ :=
  √(psi L (t - 1)) *
    ∑ k ∈ Finset.range t, σ k * √((psi L k)⁻¹ * (eps1 ε * n + eps2 ε * Real.log (t / δ)))

lemma worstCaseRadiusLiteral_def (n : ℕ) (L σ : ℕ → ℝ) (δ ε : ℝ) (t : ℕ) :
    worstCaseRadiusLiteral n L σ δ ε t =
      √(psi L (t - 1)) *
        ∑ k ∈ Finset.range t,
          σ k * √((psi L k)⁻¹ * (eps1 ε * n + eps2 ε * Real.log (t / δ))) := by
  rw [worstCaseRadiusLiteral]

/-- Exact equivalence between `worstCaseRadius` and `worstCaseRadiusLiteral` whenever
`L k ≠ 0` for all `k < t`. -/
theorem worstCaseRadius_eq_literal (n : ℕ) {L : ℕ → ℝ} (σ : ℕ → ℝ) (δ ε : ℝ) {t : ℕ}
    (hL : ∀ k < t, L k ≠ 0) :
    worstCaseRadius n L σ δ ε t = worstCaseRadiusLiteral n L σ δ ε t := by
  rw [worstCaseRadius_def, worstCaseRadiusLiteral_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkt : k < t := Finset.mem_range.mp hk
  rw [psiFactor_eq_div hkt (fun j hj ↦ hL j (lt_of_le_of_lt hj hkt)), div_eq_mul_inv, mul_assoc,
    Real.sqrt_mul (psi_nonneg L (t - 1))]
  ring

/-- Union bound for step-wise disturbance norms: for $t \ge 1$, $\delta \in (0, 1)$, and
$\varepsilon \in (0, 1)$, all disturbances $w_0, \dots, w_{t-1}$ simultaneously satisfy
$\|w_k\| \le \sqrt{\sigma_k^2 (\varepsilon_1 n + \varepsilon_2 \log(t / \delta))}$ with
probability at least $1 - \delta$. -/
theorem worstCase_union_noise_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {σ : ℕ → ℝ}
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin n)} (hw_subG : ∀ k, IsSubGaussianVec (w k) (σ k) P)
    {t : ℕ} (ht : 1 ≤ t) {δ ε : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hε0 : 0 < ε) (hε1 : ε < 1) :
    1 - δ ≤
      P.real {ω | ∀ k ∈ Finset.range t,
        ‖w k ω‖ ≤ √((σ k) ^ 2 * (eps1 ε * n + eps2 ε * Real.log (t / δ)))} := by
  let δ' : ℝ := δ / (t : ℝ)
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one ht)
  have ht_ge_one : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hδ'0 : 0 < δ' := div_pos hδ0 ht_pos
  have hδ'1 : δ' < 1 := (div_lt_one ht_pos).mpr (lt_of_lt_of_le hδ1 ht_ge_one)
  have hinv : 1 / δ' = (t : ℝ) / δ := by
    simp only [δ', one_div_div]
  let b : ℕ → ℝ := fun k ↦ √((σ k) ^ 2 * (eps1 ε * n + eps2 ε * Real.log (t / δ)))
  let E : ℕ → Set Ω := fun k ↦ {ω | b k < ‖w k ω‖}
  have hE_nm : ∀ k, NullMeasurableSet (E k) P := fun k ↦ by
    have hmeas : AEMeasurable (fun ω ↦ ‖w k ω‖) P :=
      (hw_subG k).to_isSubgaussianVec.integrable_norm_euclideanSpace
        |>.aestronglyMeasurable.aemeasurable
    exact hmeas.nullMeasurable measurableSet_Ioi
  have hunion_nm : NullMeasurableSet (⋃ k ∈ Finset.range t, E k) P :=
    NullMeasurableSet.iUnion fun k ↦ NullMeasurableSet.iUnion fun _ ↦ hE_nm k
  have hset : {ω | ∀ k ∈ Finset.range t, ‖w k ω‖ ≤ b k} = (⋃ k ∈ Finset.range t, E k)ᶜ := by
    ext ω
    simp [E, not_lt]
  have htail_k : ∀ k ∈ Finset.range t, P.real (E k) ≤ δ' := fun k _ ↦ by
    have hk := subGaussian_norm_tail_le (hw_subG k) hδ'0 hδ'1 hε0 hε1
    simpa only [E, b, hinv] using hk
  have hunion_le : P.real (⋃ k ∈ Finset.range t, E k) ≤ δ := by
    calc
      P.real (⋃ k ∈ Finset.range t, E k)
          ≤ ∑ k ∈ Finset.range t, P.real (E k) := measureReal_biUnion_finset_le _ E
      _ ≤ ∑ _k ∈ Finset.range t, δ' := Finset.sum_le_sum htail_k
      _ = (t : ℝ) * (δ / (t : ℝ)) := by simp [δ']
      _ = δ := mul_div_cancel₀ δ ht_pos.ne'
  rw [hset, probReal_compl_eq_one_sub₀ hunion_nm]
  linarith

/-- Deterministic pathwise error propagation: if $\|w_k(\omega)\| \le b_k$ for all $k < t$, then
$\|X_t(\omega) - x_t\| \le \sum_{k=0}^{t-1} b_k \sqrt{\psiFactor(L, k, t)}$ for all $L_k \ge 0$
(including $L_k = 0$). -/
theorem stochDev_le_sum_mul_sqrt_psiFactor {Ω : Type*} {n p : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℕ → EuclideanSpace ℝ (Fin n)}
    {L : ℕ → ℝ} (hLip : IsDriftLipschitz f L)
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin n)} {b : ℕ → ℝ}
    (x₀ : EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin p))
    {t : ℕ} {ω : Ω} (hw : ∀ k < t, ‖w k ω‖ ≤ b k) :
    ‖stochTrajectory f w x₀ u t ω - detTrajectory f x₀ u t‖ ≤
      ∑ k ∈ Finset.range t, b k * √(psiFactor L k t) := by
  induction t with
  | zero => simp [stochTrajectory_zero, detTrajectory_zero]
  | succ t ih =>
    have hw_lt : ∀ k < t, ‖w k ω‖ ≤ b k := fun k hk ↦ hw k (Nat.lt_succ_of_lt hk)
    have hwt : ‖w t ω‖ ≤ b t := hw t (Nat.lt_succ_self t)
    have ih' := ih hw_lt
    have hdecomp :
        stochTrajectory f w x₀ u (t + 1) ω - detTrajectory f x₀ u (t + 1) =
          (f (stochTrajectory f w x₀ u t ω) (u t) t -
            f (detTrajectory f x₀ u t) (u t) t) + w t ω := by
      rw [stochTrajectory_succ, detTrajectory_succ]
      abel
    calc
      ‖stochTrajectory f w x₀ u (t + 1) ω - detTrajectory f x₀ u (t + 1)‖
          ≤ ‖f (stochTrajectory f w x₀ u t ω) (u t) t -
              f (detTrajectory f x₀ u t) (u t) t‖ + ‖w t ω‖ := by
            rw [hdecomp]
            exact norm_add_le _ _
      _ ≤ L t * ‖stochTrajectory f w x₀ u t ω - detTrajectory f x₀ u t‖ + b t :=
            add_le_add (hLip.norm_sub_le t _ _ (u t)) hwt
      _ ≤ L t * (∑ k ∈ Finset.range t, b k * √(psiFactor L k t)) + b t :=
            add_le_add (mul_le_mul_of_nonneg_left ih' (hLip.nonneg t)) le_rfl
      _ = (∑ k ∈ Finset.range t, b k * √(psiFactor L k (t + 1))) +
            b t * √(psiFactor L t (t + 1)) := by
          rw [psiFactor_self_succ, Real.sqrt_one, mul_one, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hkt : k < t := Finset.mem_range.mp hk
          rw [psiFactor_succ hkt, mul_comm (psiFactor L k t) (L t ^ 2),
            Real.sqrt_mul (sq_nonneg (L t)), Real.sqrt_sq (hLip.nonneg t)]
          ring
      _ = ∑ k ∈ Finset.range (t + 1), b k * √(psiFactor L k (t + 1)) :=
          (Finset.sum_range_succ _ t).symm

/-- Literal product-quotient form of `stochDev_le_sum_mul_sqrt_psiFactor` whenever `L k ≠ 0`
for all `k < t`. -/
theorem stochDev_le_literal_worstCase {Ω : Type*} {n p : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℕ → EuclideanSpace ℝ (Fin n)}
    {L : ℕ → ℝ} (hLip : IsDriftLipschitz f L) (w : ℕ → Ω → EuclideanSpace ℝ (Fin n))
    (b : ℕ → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin p))
    {t : ℕ} (hL : ∀ k < t, L k ≠ 0) {ω : Ω} (hw : ∀ k < t, ‖w k ω‖ ≤ b k) :
    ‖stochTrajectory f w x₀ u t ω - detTrajectory f x₀ u t‖ ≤
      √(psi L (t - 1)) * ∑ k ∈ Finset.range t, b k * √((psi L k)⁻¹) := by
  refine (stochDev_le_sum_mul_sqrt_psiFactor hLip x₀ u hw).trans_eq ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkt : k < t := Finset.mem_range.mp hk
  rw [psiFactor_eq_div hkt (fun j hj ↦ hL j (lt_of_le_of_lt hj hkt)), div_eq_mul_inv,
    Real.sqrt_mul (psi_nonneg L (t - 1))]
  ring

/-- Worst-case probabilistic bound on stochastic deviation: for $t \ge 1$, $\delta \in (0, 1)$, and
$\varepsilon \in (0, 1)$, $\mathbb{P}(\|X_t - x_t\| \le r^{\mathrm{wc}}_{\delta, t}) \ge
1 - \delta$. -/
theorem worstCase_stochDev_prob_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n p : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℕ → EuclideanSpace ℝ (Fin n)}
    {L σ : ℕ → ℝ} (hLip : IsDriftLipschitz f L)
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin n)} (hw_subG : ∀ k, IsSubGaussianVec (w k) (σ k) P)
    (x₀ : EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin p))
    {t : ℕ} (ht : 1 ≤ t) {δ ε : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hε0 : 0 < ε) (hε1 : ε < 1) :
    1 - δ ≤
      P.real {ω | ‖stochTrajectory f w x₀ u t ω - detTrajectory f x₀ u t‖ ≤
        worstCaseRadius n L σ δ ε t} := by
  let R : ℝ := eps1 ε * n + eps2 ε * Real.log (t / δ)
  let b : ℕ → ℝ := fun k ↦ √((σ k) ^ 2 * R)
  have hsub :
      {ω | ∀ k ∈ Finset.range t, ‖w k ω‖ ≤ b k} ⊆
        {ω | ‖stochTrajectory f w x₀ u t ω - detTrajectory f x₀ u t‖ ≤
          worstCaseRadius n L σ δ ε t} := by
    intro ω hω
    have hdet := stochDev_le_sum_mul_sqrt_psiFactor hLip x₀ u
      (fun k hk ↦ hω k (Finset.mem_range.mpr hk))
    refine hdet.trans_eq ?_
    rw [worstCaseRadius_def]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show b k = σ k * √R by
      rw [show b k = √((σ k) ^ 2 * R) from rfl, Real.sqrt_mul (sq_nonneg (σ k)),
        Real.sqrt_sq (hw_subG k).1]]
    rw [mul_assoc, mul_comm (√R) (√(psiFactor L k t)), ← Real.sqrt_mul (psiFactor_nonneg L k t)]
  exact (worstCase_union_noise_bound hw_subG ht hδ0 hδ1 hε0 hε1).trans
    (measureReal_mono hsub (measure_ne_top P _))

private lemma sqrt_sum_sq_le_sum {ι : Type*} (s : Finset ι) {a : ι → ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i) :
    √(∑ i ∈ s, (a i) ^ 2) ≤ ∑ i ∈ s, a i := by
  classical
  have hsq : ∑ i ∈ s, (a i) ^ 2 ≤ (∑ i ∈ s, a i) ^ 2 := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert x s hx ih =>
      rw [Finset.sum_insert hx, Finset.sum_insert hx]
      have hx0 : 0 ≤ a x := ha x (Finset.mem_insert_self x s)
      have hs0 : ∀ i ∈ s, 0 ≤ a i := fun i hi ↦ ha i (Finset.mem_insert_of_mem hi)
      have hsum0 : 0 ≤ ∑ i ∈ s, a i := Finset.sum_nonneg hs0
      have ih' := ih hs0
      nlinarith [mul_nonneg hx0 hsum0]
  exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (Finset.sum_nonneg ha))

/-- Subadditivity comparison between `√(capPsi L σ t)` and the $\ell_1$ worst-case factor sum:
$\sqrt{\Psi_t} \le \sum_{k=0}^{t-1} |\sigma_k| \sqrt{\psiFactor(L, k, t)}$. -/
theorem sqrt_capPsi_le_sum_sqrt_psiFactor (L σ : ℕ → ℝ) (t : ℕ) :
    √(capPsi L σ t) ≤ ∑ k ∈ Finset.range t, |σ k| * √(psiFactor L k t) := by
  have heq : capPsi L σ t = ∑ k ∈ Finset.range t, (|σ k| * √(psiFactor L k t)) ^ 2 := by
    rw [capPsi_def]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_pow, sq_abs, Real.sq_sqrt (psiFactor_nonneg L k t)]
  rw [heq]
  exact sqrt_sum_sq_le_sum (Finset.range t) fun k _ ↦
    mul_nonneg (abs_nonneg (σ k)) (Real.sqrt_nonneg _)

/-- Comparison showing the AMGF deviation radius `stochDevRadius` is always at least as tight as
the worst-case union-bound radius `worstCaseRadius`. -/
theorem stochDevRadius_le_worstCaseRadius (n : ℕ) (L σ : ℕ → ℝ) {t : ℕ} (ht : 1 ≤ t)
    (hσ : ∀ k < t, 0 ≤ σ k) {δ : ℝ} (hδ0 : 0 < δ) (ε : ℝ) :
    stochDevRadius n L σ δ ε t ≤ worstCaseRadius n L σ δ ε t := by
  let R₁ : ℝ := eps1 ε * n + eps2 ε * Real.log (1 / δ)
  let R₂ : ℝ := eps1 ε * n + eps2 ε * Real.log (t / δ)
  have h1t : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hdiv_le : 1 / δ ≤ (t : ℝ) / δ := div_le_div_of_nonneg_right h1t hδ0.le
  have hlog_le : Real.log (1 / δ) ≤ Real.log ((t : ℝ) / δ) :=
    Real.log_le_log (one_div_pos.mpr hδ0) hdiv_le
  have hR_le : R₁ ≤ R₂ := by
    dsimp only [R₁, R₂]
    linarith [mul_le_mul_of_nonneg_left hlog_le (eps2_nonneg ε)]
  have hsqrt_R : √R₁ ≤ √R₂ := Real.sqrt_le_sqrt hR_le
  have hcap_le : √(capPsi L σ t) ≤ ∑ k ∈ Finset.range t, σ k * √(psiFactor L k t) := by
    refine (sqrt_capPsi_le_sum_sqrt_psiFactor L σ t).trans_eq ?_
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [abs_of_nonneg (hσ k (Finset.mem_range.mp hk))]
  have hsum_nonneg : 0 ≤ ∑ k ∈ Finset.range t, σ k * √(psiFactor L k t) :=
    Finset.sum_nonneg fun k hk ↦ mul_nonneg (hσ k (Finset.mem_range.mp hk)) (Real.sqrt_nonneg _)
  calc
    stochDevRadius n L σ δ ε t
        = √(capPsi L σ t) * √R₁ := by
          rw [stochDevRadius_def, Real.sqrt_mul (capPsi_nonneg L σ t)]
    _ ≤ (∑ k ∈ Finset.range t, σ k * √(psiFactor L k t)) * √R₁ :=
          mul_le_mul_of_nonneg_right hcap_le (Real.sqrt_nonneg _)
    _ ≤ (∑ k ∈ Finset.range t, σ k * √(psiFactor L k t)) * √R₂ :=
          mul_le_mul_of_nonneg_left hsqrt_R hsum_nonneg
    _ = worstCaseRadius n L σ δ ε t := by
          rw [Finset.sum_mul, worstCaseRadius_def]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [mul_assoc, ← Real.sqrt_mul (psiFactor_nonneg L k t)]

/-- Time-invariant closed form of `worstCaseRadius` when `0 ≤ L` and `L ≠ 1`. -/
theorem worstCaseRadius_const_of_ne_one (n : ℕ) {L : ℝ} (hL0 : 0 ≤ L) (hL1 : L ≠ 1)
    (σ δ ε : ℝ) (t : ℕ) :
    worstCaseRadius n (fun _ ↦ L) (fun _ ↦ σ) δ ε t =
      (L ^ t - 1) / (L - 1) * σ * √(eps1 ε * n + eps2 ε * Real.log (t / δ)) := by
  let R : ℝ := eps1 ε * n + eps2 ε * Real.log (t / δ)
  have hgeom : (∑ k ∈ Finset.range t, √(psiFactor (fun _ ↦ L) k t)) = (L ^ t - 1) / (L - 1) := by
    have hterm : ∀ k ∈ Finset.range t, √(psiFactor (fun _ ↦ L) k t) = L ^ (t - 1 - k) := by
      intro k hk
      have hkt : k < t := Finset.mem_range.mp hk
      rw [psiFactor_def, Finset.prod_const, Nat.card_Ico,
        show t - (k + 1) = t - 1 - k by omega, ← pow_mul, mul_comm 2 (t - 1 - k), pow_mul,
        Real.sqrt_sq (pow_nonneg hL0 _)]
    rw [Finset.sum_congr rfl hterm, Finset.sum_range_reflect (fun k ↦ L ^ k) t]
    exact eq_div_of_mul_eq (sub_ne_zero.mpr hL1) (geom_sum_mul L t)
  calc
    worstCaseRadius n (fun _ ↦ L) (fun _ ↦ σ) δ ε t
        = ∑ k ∈ Finset.range t, √(psiFactor (fun _ ↦ L) k t) * (σ * √R) := by
          rw [worstCaseRadius_def]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Real.sqrt_mul (psiFactor_nonneg _ k t)]
          ring
    _ = (∑ k ∈ Finset.range t, √(psiFactor (fun _ ↦ L) k t)) * (σ * √R) :=
          (Finset.sum_mul _ _ _).symm
    _ = (L ^ t - 1) / (L - 1) * σ * √R := by
          rw [hgeom, mul_assoc]

/-- Time-invariant closed form of `worstCaseRadius` at `L = 1`, where the worst-case radius grows
linearly in `t` as `t * σ * √(...)`, strictly worse than the `√t` scaling in `stochDevRadius`. -/
theorem worstCaseRadius_const_of_eq_one (n : ℕ) (σ δ ε : ℝ) (t : ℕ) :
    worstCaseRadius n (fun _ ↦ 1) (fun _ ↦ σ) δ ε t =
      (t : ℝ) * σ * √(eps1 ε * n + eps2 ε * Real.log (t / δ)) := by
  let R : ℝ := eps1 ε * n + eps2 ε * Real.log (t / δ)
  rw [worstCaseRadius_def]
  have hterm : ∀ k ∈ Finset.range t,
      σ * √(psiFactor (fun _ ↦ (1 : ℝ)) k t * R) = σ * √R := by
    intro k _
    have hpsi1 : psiFactor (fun _ ↦ (1 : ℝ)) k t = 1 := by
      simp only [psiFactor_def, one_pow, Finset.prod_const_one]
    rw [hpsi1, one_mul]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_assoc]

end WorstCaseComparison

end Papers.arxiv_2409_09334
