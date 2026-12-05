module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunyan Bai, Yuxing Liu, Luo Luo, "On the
   Complexity of Finite-Sum Smooth Optimization under the Polyak-{\L}ojasiewicz Condition",
   arXiv:2402.02569v1, https://arxiv.org/abs/2402.02569v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Papers.arxiv_2402_02569.DroneProb
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Convergence and Complexity of Algorithm 4 (`DRONE`, `arXiv:2402.02569v1`)

This module formalizes the Lyapunov convergence analysis, non-asymptotic decentralized oracle
complexity bounds, and a concrete multi-agent intended-domain joint witness for Algorithm 4
(`DRONE`) in Section 5 and Appendix C.2 of `arXiv:2402.02569v1`:

- **Lemma C.5**: expected one-step objective decrease along the row mean
  $\bar{\mathbf{x}}^{t+1} = \bar{\mathbf{x}}^t - \eta \bar{\mathbf{s}}^t$ under Assumptions
  2.1--2.3 and 2.6.
- **Lemma C.6**: coupled one-step recursions for the consensus potential $C^t$
  and recursive gradient-estimation error potentials $U^t$ and $V^t$.
- **Theorem 5.2**: linear contraction $\Phi^{t+1} \le (1 - \mu\eta)\Phi^t$,
  expected $\epsilon$-suboptimality $\mathbb{E}[f(\mathbf{x}^{\mathrm{out}}) - f^*] \le \epsilon$,
  and sample-path `DFOExecution` realization.
- **Corollary 5.3**: explicit parameter specialization achieving
  expected $\epsilon$-suboptimality within $\tilde{\mathcal{O}}((\kappa / \sqrt{\gamma})
  \log(\Phi^0 / \epsilon))$ communication rounds, $\tilde{\mathcal{O}}(\kappa(1 + \tau /
  \sqrt{\gamma}) \log(\Phi^0 / \epsilon))$ time cost, and $\mathcal{O}((n + \kappa\sqrt{n})
  \log(\Phi^0 / \epsilon))$ expected LFO calls.
- **Joint intended-domain witness (`intended_domain_joint_witness`)**: concrete $3$-agent path
  network `SimpleGraph.pathGraph 3` in $\mathbb{R}^2$ with lazy-walk mixing matrix ($\gamma = 1/3
  \in (0, 1)$) and distinct non-constant heterogeneous quadratic components ($0 < \mu = 3 < L = 6$)
  jointly inhabiting Assumptions 2.1--2.3 and 2.6.

## Main declarations

- `Papers.arxiv_2402_02569.drone_func_decrease`: Lemma C.5.
- `Papers.arxiv_2402_02569.drone_lyapunov_recursion`: Lemma C.6.
- `Papers.arxiv_2402_02569.thm_drone_convergence`: Theorem 5.2.
- `Papers.arxiv_2402_02569.cor_drone_complexity`: Corollary 5.3.
- `Papers.arxiv_2402_02569.intended_domain_joint_witness`: concrete non-degenerate multi-agent
  instance satisfying Assumptions 2.1--2.3 and 2.6 simultaneously.

## Source correspondence & errata

- `main.tex`, lines 565--589 and 1280--1544.
- In Corollary 5.3 (`main.tex:584, 588`), $T = \lceil \frac{1}{\mu\eta}\log(\Phi^0 / \epsilon)
  \rceil$ depends on the initial Lyapunov value $\Phi^0 = (f(\mathbf{x}^0) - f^*) + L \eta^2
  \|\nabla\mathbf{F}(\mathbf{1}\mathbf{x}^0) - \mathbf{1}\nabla f(\mathbf{x}^0)\|^2$, which can be
  strictly positive even when $\mathbf{x}^0 = \mathbf{x}^*$ due to component heterogeneity; our
  non-asymptotic bounds retain the exact $\log(\Phi^0 / \epsilon)$ factor from line 584.
-/

public section

namespace Papers.arxiv_2402_02569

open MeasureTheory Filter Topology BigOperators
open scoped RealInnerProductSpace

/-! ### Private norm, smoothness, and geometric-contraction helpers -/

private theorem norm_add_sq_le_two {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v : E) : ‖u + v‖ ^ 2 ≤ 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
  nlinarith [norm_add_sq_real u v, norm_sub_sq_real u v, sq_nonneg ‖u - v‖]

private theorem norm_add_add_sq_le_three {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v w : E) : ‖u + v + w‖ ^ 2 ≤ 3 * (‖u‖ ^ 2 + ‖v‖ ^ 2 + ‖w‖ ^ 2) := by
  have h4 : ‖u + v + w‖ ^ 2 =
      ‖u‖ ^ 2 + ‖v‖ ^ 2 + ‖w‖ ^ 2 + 2 * ⟪u, v⟫ + 2 * ⟪v, w⟫ + 2 * ⟪w, u⟫ := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, real_inner_self_eq_norm_sq, real_inner_comm v u,
      real_inner_comm u w, real_inner_comm w v]; ring
  nlinarith [norm_sub_sq_real u v, norm_sub_sq_real v w, norm_sub_sq_real w u,
    sq_nonneg ‖u - v‖, sq_nonneg ‖v - w‖, sq_nonneg ‖w - u‖]

private theorem sum_grad_sub_mean_sq_le {n d : ℕ} {L : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (hms : IsMeanSquaredSmooth L f)
    (X : AgentMatrix n d) :
    ∑ i : Fin n, ‖gradient (f i) (X.ofLp i) - gradient (f i) (meanVec X)‖ ^ 2 ≤
      (n : ℝ) * L ^ 2 * ‖X - onesMul (meanVec X)‖ ^ 2 := by
  have hsm := (meanSquaredSmooth_imp_smooth hms).2
  have hle : ∑ i : Fin n, ‖gradient (f i) (X.ofLp i) - gradient (f i) (meanVec X)‖ ^ 2 ≤
      ∑ i : Fin n, (n : ℝ) * L ^ 2 * ‖X.ofLp i - meanVec X‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ by
    have hi := pow_le_pow_left₀ (norm_nonneg _) ((hsm i).lipschitz (X.ofLp i) (meanVec X)) 2
    rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)] at hi
    exact hi
  rw [← Finset.mul_sum] at hle
  simpa [norm_agentMatrix_sq] using hle

private theorem norm_avg_grad_sub_mean_sq_le {n d : ℕ} {L : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (hn : 1 ≤ n) (hms : IsMeanSquaredSmooth L f)
    (X : AgentMatrix n d) :
    ‖(n : ℝ)⁻¹ • ∑ i : Fin n, (gradient (f i) (X.ofLp i) - gradient (f i) (meanVec X))‖ ^ 2 ≤
      L ^ 2 * ‖X - onesMul (meanVec X)‖ ^ 2 := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  calc ‖(n : ℝ)⁻¹ • ∑ i : Fin n, (gradient (f i) (X.ofLp i) - gradient (f i) (meanVec X))‖ ^ 2
      ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ‖gradient (f i) (X.ofLp i) - gradient (f i) (meanVec X)‖ ^ 2 :=
        norm_avg_sq_le _
    _ ≤ (n : ℝ)⁻¹ * ((n : ℝ) * L ^ 2 * ‖X - onesMul (meanVec X)‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (sum_grad_sub_mean_sq_le hms X) (inv_nonneg.mpr hn0.le)
    _ = L ^ 2 * ‖X - onesMul (meanVec X)‖ ^ 2 := by field_simp [hn0.ne']

private theorem norm_aggGrad_sub_sq_le {n d : ℕ} {L : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (hn : 1 ≤ n) (hms : IsMeanSquaredSmooth L f)
    (X X' : AgentMatrix n d) :
    ‖aggGrad f X' - aggGrad f X‖ ^ 2 ≤ 3 * (n : ℝ) * L ^ 2 *
      (‖X' - onesMul (meanVec X')‖ ^ 2 + ‖X - onesMul (meanVec X)‖ ^ 2 +
        ‖meanVec X' - meanVec X‖ ^ 2) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have htri : ‖aggGrad f X' - aggGrad f X‖ ^ 2 ≤
      3 * (∑ i : Fin n, ‖gradient (f i) (X'.ofLp i) - gradient (f i) (meanVec X')‖ ^ 2 +
        ∑ i : Fin n, ‖gradient (f i) (meanVec X') - gradient (f i) (meanVec X)‖ ^ 2 +
        ∑ i : Fin n, ‖gradient (f i) (X.ofLp i) - gradient (f i) (meanVec X)‖ ^ 2) := by
    rw [norm_agentMatrix_sq, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hdecomp : (aggGrad f X' - aggGrad f X).ofLp i =
        (gradient (f i) (X'.ofLp i) - gradient (f i) (meanVec X')) +
        (gradient (f i) (meanVec X') - gradient (f i) (meanVec X)) +
        (gradient (f i) (meanVec X) - gradient (f i) (X.ofLp i)) := by
      rw [WithLp.ofLp_sub, Pi.sub_apply, aggGrad_ofLp, aggGrad_ofLp]; abel
    rw [hdecomp, norm_sub_rev (gradient (f i) (X.ofLp i)) (gradient (f i) (meanVec X))]
    exact norm_add_add_sq_le_three _ _ _
  have hterm2 : ∑ i : Fin n, ‖gradient (f i) (meanVec X') - gradient (f i) (meanVec X)‖ ^ 2 ≤
      (n : ℝ) * L ^ 2 * ‖meanVec X' - meanVec X‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left (hms.bound (meanVec X') (meanVec X)) hn0.le
    rw [← mul_assoc, mul_inv_cancel₀ hn0.ne', one_mul] at hmul; linarith
  linarith [sum_grad_sub_mean_sq_le hms X', sum_grad_sub_mean_sq_le hms X]

private theorem integral_le_linear₂ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {φ g₁ g₂ : Ω → ℝ} {c₁ c₂ : ℝ} (hφ : Integrable φ μ) (hg₁ : Integrable g₁ μ)
    (hg₂ : Integrable g₂ μ) (hpt : ∀ ω, φ ω ≤ c₁ * g₁ ω + c₂ * g₂ ω) :
    ∫ ω, φ ω ∂μ ≤ c₁ * (∫ ω, g₁ ω ∂μ) + c₂ * (∫ ω, g₂ ω ∂μ) := by
  calc ∫ ω, φ ω ∂μ ≤ ∫ ω, (c₁ * g₁ ω + c₂ * g₂ ω) ∂μ :=
        integral_mono hφ ((hg₁.const_mul c₁).add (hg₂.const_mul c₂)) hpt
    _ = c₁ * (∫ ω, g₁ ω ∂μ) + c₂ * (∫ ω, g₂ ω ∂μ) := by
        rw [integral_add (hg₁.const_mul c₁) (hg₂.const_mul c₂), integral_const_mul,
          integral_const_mul]

private theorem contraction_pow_mul_le {r Δ ε : ℝ} {T : ℕ}
    (hr_pos : 0 < r) (hr_le : r ≤ 1) (hΔ : 0 ≤ Δ) (hε : 0 < ε)
    (hT : Nat.ceil (1 / r * Real.log (Δ / ε)) ≤ T) : (1 - r) ^ T * Δ ≤ ε := by
  by_cases hΔε : Δ ≤ ε
  · exact (mul_le_mul_of_nonneg_right (pow_le_one₀ (by linarith) (by linarith)) hΔ).trans
      (by linarith)
  · push Not at hΔε
    have hΔ_pos : 0 < Δ := hε.trans hΔε
    have hrT : Real.log (Δ / ε) ≤ (T : ℝ) * r := by
      have h1 := mul_le_mul_of_nonneg_left ((Nat.le_ceil _).trans (Nat.cast_le.mpr hT)) hr_pos.le
      have h2 : r * (1 / r * Real.log (Δ / ε)) = Real.log (Δ / ε) := by field_simp [hr_pos.ne']
      linarith
    have hpow_exp : (1 - r) ^ T ≤ ε / Δ := by
      calc (1 - r) ^ T ≤ (Real.exp (-r)) ^ T :=
            pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-r)]) T
        _ = Real.exp (-((T : ℝ) * r)) := by rw [← Real.exp_nat_mul]; ring_nf
        _ ≤ Real.exp (-Real.log (Δ / ε)) := Real.exp_le_exp.mpr (neg_le_neg hrT)
        _ = ε / Δ := by rw [Real.exp_neg, Real.exp_log (div_pos hΔ_pos hε), inv_div]
    exact (mul_le_mul_of_nonneg_right hpow_exp hΔ).trans (div_mul_cancel₀ ε hΔ_pos.ne').le

/-! ### Lemma C.5 (`\label{lem:linear}`, `main.tex:1280-1327`) -/

/-- Expected one-step objective decrease along the row mean for `DRONE`: for $n \ge 1$ and
$\eta > 0$ under $L$-mean-squared smoothness, $\mu$-PL, and a mixing matrix $\mathbf{W}$,
$$\mathbb{E}[f(\bar{\mathbf{x}}^{t+1}) - f^*] \le (1 - \mu\eta)\mathbb{E}[f(\bar{\mathbf{x}}^t) -
f^*] + \eta U^t + L^2 \eta C^t - \left(\frac{1}{2\eta} - \frac{L}{2}\right)
\mathbb{E}\|\bar{\mathbf{x}}^{t+1} - \bar{\mathbf{x}}^t\|^2.$$ -/
theorem drone_func_decrease {n d : ℕ} {G : SimpleGraph (Fin n)} {γ L μ p η : ℝ}
    {W : Matrix (Fin n) (Fin n) ℝ} {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (hn : 1 ≤ n) (hms : IsMeanSquaredSmooth L f) (hpl : IsPL μ (TauCeti.finiteSumObj f))
    (hW : IsMixingMatrix G γ W) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hη : 0 < η)
    (q : ℝ) (b K T : ℕ) (x₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    (∫ ω, (TauCeti.finiteSumObj f
        (meanVec (droneState f W hW.isHermitian η q b K T x₀ (t + 1) ω).1) -
        optVal (TauCeti.finiteSumObj f)) ∂(droneMeasure n b T hn p hp0 hp1)) ≤
      (1 - μ * η) * (∫ ω, (TauCeti.finiteSumObj f
          (meanVec (droneState f W hW.isHermitian η q b K T x₀ t ω).1) -
          optVal (TauCeti.finiteSumObj f)) ∂(droneMeasure n b T hn p hp0 hp1)) +
        η * droneU f W hW.isHermitian hn p hp0 hp1 η q b K T x₀ t +
        L ^ 2 * η * droneC f W hW.isHermitian hn p hp0 hp1 η q b K T x₀ t -
        (1 / (2 * η) - L / 2) * ∫ ω,
          ‖meanVec (droneState f W hW.isHermitian η q b K T x₀ (t + 1) ω).1 -
            meanVec (droneState f W hW.isHermitian η q b K T x₀ t ω).1‖ ^ 2
          ∂(droneMeasure n b T hn p hp0 hp1) := by
  let st := fun ω ↦ droneState f W hW.isHermitian η q b K T x₀ t ω
  let xb := fun ω ↦ meanVec (st ω).1
  let xb' := fun ω ↦ meanVec (droneState f W hW.isHermitian η q b K T x₀ (t + 1) ω).1
  let subOpt := fun ω ↦ TauCeti.finiteSumObj f (xb ω) - optVal (TauCeti.finiteSumObj f)
  let subOpt' := fun ω ↦ TauCeti.finiteSumObj f (xb' ω) - optVal (TauCeti.finiteSumObj f)
  let uErr := fun ω ↦ ‖(n : ℝ)⁻¹ • ∑ i : Fin n,
    ((st ω).2.1.ofLp i - gradient (f i) ((st ω).1.ofLp i))‖ ^ 2
  let xErr := fun ω ↦ ‖(st ω).1 - onesMul (xb ω)‖ ^ 2
  let dNorm := fun ω ↦ ‖xb' ω - xb ω‖ ^ 2
  have hpt : ∀ ω : DroneSampleSpace n b T, subOpt' ω ≤
      ((1 - μ * η) * subOpt ω + η * uErr ω + L ^ 2 * η * xErr ω) -
        (1 / (2 * η) - L / 2) * dNorm ω := fun ω ↦ by
    have hdec := smooth_step_decrease (meanSquaredSmooth_imp_smooth hms).1 hη
      (droneState_meanVec_X_succ hW f η q b K T x₀ t ω)
    have hserr : ‖meanVec (st ω).2.2 - gradient (TauCeti.finiteSumObj f) (xb ω)‖ ^ 2 ≤
        2 * uErr ω + 2 * L ^ 2 * xErr ω := by
      rw [droneState_meanVec_S hW f η q b K T x₀ t ω, meanVec_def,
        gradient_finiteSumObj hms.differentiable, TauCeti.finiteSumGrad_def]
      have hsplit : (n : ℝ)⁻¹ • ∑ i : Fin n, (st ω).2.1.ofLp i -
          (n : ℝ)⁻¹ • ∑ i : Fin n, gradient (f i) (xb ω) =
          ((n : ℝ)⁻¹ • ∑ i : Fin n, ((st ω).2.1.ofLp i - gradient (f i) ((st ω).1.ofLp i))) +
          ((n : ℝ)⁻¹ • ∑ i : Fin n,
            (gradient (f i) ((st ω).1.ofLp i) - gradient (f i) (xb ω))) := by
        rw [← smul_add, ← Finset.sum_add_distrib, ← smul_sub, ← Finset.sum_sub_distrib]
        congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by abel
      rw [hsplit]
      linarith [norm_add_sq_le_two
          ((n : ℝ)⁻¹ • ∑ i : Fin n, ((st ω).2.1.ofLp i - gradient (f i) ((st ω).1.ofLp i)))
          ((n : ℝ)⁻¹ • ∑ i : Fin n, (gradient (f i) ((st ω).1.ofLp i) - gradient (f i) (xb ω))),
        norm_avg_grad_sub_mean_sq_le hn hms (st ω).1]
    dsimp only [subOpt', subOpt, dNorm]
    linarith [mul_le_mul_of_nonneg_left hserr (by linarith : 0 ≤ η / 2),
      mul_le_mul_of_nonneg_left (hpl.two_mul_sub_le_norm_sq (xb ω)) (by linarith : 0 ≤ η / 2)]
  have hint := fun g : DroneSampleSpace n b T → ℝ ↦ integrable_droneMeasure hn hp0 hp1 g
  have hmono : ∫ ω, subOpt' ω ∂(droneMeasure n b T hn p hp0 hp1) ≤
      (1 - μ * η) * (∫ ω, subOpt ω ∂(droneMeasure n b T hn p hp0 hp1)) +
        η * (∫ ω, uErr ω ∂(droneMeasure n b T hn p hp0 hp1)) +
        L ^ 2 * η * (∫ ω, xErr ω ∂(droneMeasure n b T hn p hp0 hp1)) -
        (1 / (2 * η) - L / 2) * ∫ ω, dNorm ω ∂(droneMeasure n b T hn p hp0 hp1) := by
    calc ∫ ω, subOpt' ω ∂(droneMeasure n b T hn p hp0 hp1)
        ≤ ∫ ω, (((1 - μ * η) * subOpt ω + η * uErr ω + L ^ 2 * η * xErr ω) -
            (1 / (2 * η) - L / 2) * dNorm ω) ∂(droneMeasure n b T hn p hp0 hp1) :=
          integral_mono (hint _) (hint _) hpt
      _ = _ := by
          rw [integral_sub (hint _) (hint _), integral_add (hint _) (hint _),
            integral_add (hint _) (hint _), integral_const_mul, integral_const_mul,
            integral_const_mul, integral_const_mul]
  have hx_le_C : ∫ ω, xErr ω ∂(droneMeasure n b T hn p hp0 hp1) ≤
      droneC f W hW.isHermitian hn p hp0 hp1 η q b K T x₀ t := by
    rw [droneC_def]
    exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg η) (integral_nonneg fun _ ↦ sq_nonneg _))
  have hmul_C := mul_le_mul_of_nonneg_left hx_le_C (show 0 ≤ L ^ 2 * η by positivity)
  change ∫ ω, subOpt' ω ∂_ ≤ (1 - μ * η) * (∫ ω, subOpt ω ∂_) + _ + _ - _ * (∫ ω, dNorm ω ∂_)
  rw [droneU_def]
  change ∫ ω, subOpt' ω ∂_ ≤
    (1 - μ * η) * (∫ ω, subOpt ω ∂_) + η * (∫ ω, uErr ω ∂_) + _ - _ * (∫ ω, dNorm ω ∂_)
  linarith

/-! ### Lemma C.6 (`\label{lem:CUV}`, `main.tex:1333-1464`) -/

section LemmaC6Helpers

variable {n d : ℕ} {G : SimpleGraph (Fin n)} {γ L p : ℝ}
  {W : Matrix (Fin n) (Fin n) ℝ}

private theorem drone_consensus_X_and_aggGrad_le (hn : 1 ≤ n)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (hms : IsMeanSquaredSmooth L f)
    (hW : IsMixingMatrix G γ W) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {η : ℝ} (q : ℝ) (b K T t : ℕ) (hK : chebyshevRounds n γ ≤ K) (hη_pos : 0 < η)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    let μP := droneMeasure n b T hn p hp0 hp1
    let ρ := chebyshevFactor W hW.isHermitian K
    let Ct := droneC f W hW.isHermitian hn p hp0 hp1 η q b K T x₀ t
    let dx := ∫ ω, ‖meanVec (droneState f W hW.isHermitian η q b K T x₀ (t + 1) ω).1 -
        meanVec (droneState f W hW.isHermitian η q b K T x₀ t ω).1‖ ^ 2 ∂μP
    (∫ ω, ‖(droneState f W hW.isHermitian η q b K T x₀ (t + 1) ω).1 -
        onesMul (meanVec (droneState f W hW.isHermitian η q b K T x₀ (t + 1) ω).1)‖ ^ 2 ∂μP ≤
      2 * ρ ^ 2 * Ct) ∧
    (η ^ 2 * ∫ ω, ‖(droneState f W hW.isHermitian η q b K T x₀ (t + 1) ω).2.2 -
        onesMul (meanVec (droneState f W hW.isHermitian η q b K T x₀ (t + 1) ω).2.2)‖ ^ 2 ∂μP ≤
      2 * ρ ^ 2 * Ct + 2 * ρ ^ 2 * η ^ 2 *
        ∫ ω, ‖(droneState f W hW.isHermitian η q b K T x₀ (t + 1) ω).2.1 -
          (droneState f W hW.isHermitian η q b K T x₀ t ω).2.1‖ ^ 2 ∂μP) ∧
    (∫ ω, ‖aggGrad f (droneState f W hW.isHermitian η q b K T x₀ (t + 1) ω).1 -
        aggGrad f (droneState f W hW.isHermitian η q b K T x₀ t ω).1‖ ^ 2 ∂μP ≤
      4 * (n : ℝ) * L ^ 2 * Ct + 3 * (n : ℝ) * L ^ 2 * dx) := by
  intro μP ρ Ct dx
  have hint := fun g : DroneSampleSpace n b T → ℝ ↦ integrable_droneMeasure hn hp0 hp1 g
  have h1n : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hρ_le : ρ ^ 2 ≤ 1 / 80 := (chebyshevFactor_sq_le hn hW hK).trans
    (one_div_le_one_div_of_le (by norm_num) (by nlinarith))
  have hacc_sq : ∀ Y : AgentMatrix n d, ‖accGossip Y W hW.isHermitian K -
      onesMul (meanVec (accGossip Y W hW.isHermitian K))‖ ^ 2 ≤
      ρ ^ 2 * ‖Y - onesMul (meanVec Y)‖ ^ 2 := fun Y ↦ by
    rw [meanVec_accGossip hW]
    simpa [mul_pow, ρ] using
      pow_le_pow_left₀ (norm_nonneg _) (norm_accGossip_sub_onesMul_le hW Y K) 2
  let st := fun ω ↦ droneState f W hW.isHermitian η q b K T x₀ t ω
  let st' := fun ω ↦ droneState f W hW.isHermitian η q b K T x₀ (t + 1) ω
  have hCX : ∫ ω, ‖(st' ω).1 - onesMul (meanVec (st' ω).1)‖ ^ 2 ∂μP ≤ 2 * ρ ^ 2 * Ct := by
    have hpt : ∀ ω, ‖(st' ω).1 - onesMul (meanVec (st' ω).1)‖ ^ 2 ≤
        (2 * ρ ^ 2) * ‖(st ω).1 - onesMul (meanVec (st ω).1)‖ ^ 2 +
          (2 * ρ ^ 2 * η ^ 2) * ‖(st ω).2.2 - onesMul (meanVec (st ω).2.2)‖ ^ 2 := fun ω ↦ by
      dsimp only [st']; rw [droneState_fst_succ]
      have hsq1 := hacc_sq ((st ω).1 - η • (st ω).2.2)
      have hsplit : ((st ω).1 - η • (st ω).2.2) - onesMul (meanVec ((st ω).1 - η • (st ω).2.2)) =
          ((st ω).1 - onesMul (meanVec (st ω).1)) +
            (-(η • ((st ω).2.2 - onesMul (meanVec (st ω).2.2)))) := by
        rw [meanVec_sub, meanVec_smul, onesMul_sub, onesMul_smul, smul_sub]; abel
      have h2 := norm_add_sq_le_two ((st ω).1 - onesMul (meanVec (st ω).1))
        (-(η • ((st ω).2.2 - onesMul (meanVec (st ω).2.2))))
      rw [norm_neg, norm_smul, Real.norm_of_nonneg hη_pos.le, mul_pow] at h2; rw [hsplit] at hsq1
      exact (hsq1.trans (mul_le_mul_of_nonneg_left h2 (sq_nonneg ρ))).trans
        (by ring_nf; exact le_rfl)
    have hlin := integral_le_linear₂ (hint _) (hint _) (hint _) hpt
    have hCt_eq : Ct = (∫ ω, ‖(st ω).1 - onesMul (meanVec (st ω).1)‖ ^ 2 ∂μP) +
        η ^ 2 * ∫ ω, ‖(st ω).2.2 - onesMul (meanVec (st ω).2.2)‖ ^ 2 ∂μP :=
      droneC_def f W hW.isHermitian hn p hp0 hp1 η q b K T x₀ t
    rw [hCt_eq]; linarith
  have hCS : η ^ 2 * ∫ ω, ‖(st' ω).2.2 - onesMul (meanVec (st' ω).2.2)‖ ^ 2 ∂μP ≤
      2 * ρ ^ 2 * Ct + 2 * ρ ^ 2 * η ^ 2 * ∫ ω, ‖(st' ω).2.1 - (st ω).2.1‖ ^ 2 ∂μP := by
    have hpt : ∀ ω, ‖(st' ω).2.2 - onesMul (meanVec (st' ω).2.2)‖ ^ 2 ≤
        (2 * ρ ^ 2) * ‖(st ω).2.2 - onesMul (meanVec (st ω).2.2)‖ ^ 2 +
          (2 * ρ ^ 2) * ‖(st' ω).2.1 - (st ω).2.1‖ ^ 2 := fun ω ↦ by
      dsimp only [st']; rw [droneState_snd_snd_succ]
      set dG := (st' ω).2.1 - (st ω).2.1
      have hsq1 := hacc_sq ((st ω).2.2 + (st' ω).2.1 - (st ω).2.1)
      have hsplit : ((st ω).2.2 + (st' ω).2.1 - (st ω).2.1) -
          onesMul (meanVec ((st ω).2.2 + (st' ω).2.1 - (st ω).2.1)) =
          ((st ω).2.2 - onesMul (meanVec (st ω).2.2)) + (dG - onesMul (meanVec dG)) := by
        dsimp [dG]; rw [add_sub_assoc, meanVec_add, onesMul_add]; abel
      have h2 := norm_add_sq_le_two ((st ω).2.2 - onesMul (meanVec (st ω).2.2))
        (dG - onesMul (meanVec dG))
      have havg := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_onesMul_meanVec_le dG) 2
      have h2' : ‖(st ω).2.2 - onesMul (meanVec (st ω).2.2) + (dG - onesMul (meanVec dG))‖ ^ 2 ≤
          2 * (‖(st ω).2.2 - onesMul (meanVec (st ω).2.2)‖ ^ 2 + ‖dG‖ ^ 2) := by linarith
      rw [hsplit] at hsq1
      exact (hsq1.trans (mul_le_mul_of_nonneg_left h2' (sq_nonneg ρ))).trans
        (by ring_nf; exact le_rfl)
    have hlin := mul_le_mul_of_nonneg_left (integral_le_linear₂ (hint _) (hint _) (hint _) hpt)
      (sq_nonneg η)
    have hS_le_Ct : η ^ 2 * ∫ ω, ‖(st ω).2.2 - onesMul (meanVec (st ω).2.2)‖ ^ 2 ∂μP ≤ Ct := by
      rw [show Ct = _ from droneC_def ..]
      exact le_add_of_nonneg_left (integral_nonneg fun _ ↦ sq_nonneg _)
    linarith [mul_le_mul_of_nonneg_left hS_le_Ct (show 0 ≤ 2 * ρ ^ 2 by positivity)]
  have hCF : ∫ ω, ‖aggGrad f (st' ω).1 - aggGrad f (st ω).1‖ ^ 2 ∂μP ≤
      4 * (n : ℝ) * L ^ 2 * Ct + 3 * (n : ℝ) * L ^ 2 * dx := by
    have hmono := integral_mono (hint _) (hint _)
      (fun ω ↦ norm_aggGrad_sub_sq_le hn hms (st ω).1 (st' ω).1)
    rw [integral_const_mul, integral_add (hint _) (hint _), integral_add (hint _) (hint _)] at hmono
    have hX_le_Ct : ∫ ω, ‖(st ω).1 - onesMul (meanVec (st ω).1)‖ ^ 2 ∂μP ≤ Ct := by
      rw [show Ct = _ from droneC_def ..]
      exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg η) (integral_nonneg fun _ ↦ sq_nonneg _))
    have hCt0 : 0 ≤ Ct := droneC_nonneg f W hW.isHermitian hn p hp0 hp1 η q b K T x₀ t
    have hsum_le : (∫ ω, ‖(st' ω).1 - onesMul (meanVec (st' ω).1)‖ ^ 2 ∂μP) +
        (∫ ω, ‖(st ω).1 - onesMul (meanVec (st ω).1)‖ ^ 2 ∂μP) + dx ≤
        (4 / 3 : ℝ) * Ct + dx := by
      linarith [mul_le_mul_of_nonneg_right (by linarith : 2 * ρ ^ 2 ≤ 1 / 3) hCt0]
    exact (hmono.trans (mul_le_mul_of_nonneg_left hsum_le (by positivity))).trans
      (by ring_nf; exact le_rfl)
  exact ⟨hCX, hCS, hCF⟩

private theorem integral_droneGradEst_cond (hn : 1 ≤ n)
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (hW : W.IsHermitian)
    {hp0 : 0 ≤ p} {hp1 : p ≤ 1} (η q : ℝ) (b K T : ℕ) {t : ℕ} (ht : t < T)
    (x₀ : EuclideanSpace ℝ (Fin d))
    (Ψ : AgentMatrix n d → AgentMatrix n d → AgentMatrix n d → AgentMatrix n d → ℝ) :
    ∫ ω, Ψ (droneState f W hW η q b K T x₀ t ω).1
        (droneState f W hW η q b K T x₀ (t + 1) ω).1
        (droneState f W hW η q b K T x₀ t ω).2.1
        (droneState f W hW η q b K T x₀ (t + 1) ω).2.1
        ∂(droneMeasure n b T hn p hp0 hp1) =
      ∫ ω, (p * (((n : ℝ) ^ b)⁻¹ * ∑ u : Fin b → Fin n,
          Ψ (droneState f W hW η q b K T x₀ t ω).1
            (droneState f W hW η q b K T x₀ (t + 1) ω).1
            (droneState f W hW η q b K T x₀ t ω).2.1
            (droneGradEst f q b (droneState f W hW η q b K T x₀ t ω).1
              (droneState f W hW η q b K T x₀ (t + 1) ω).1
              (droneState f W hW η q b K T x₀ t ω).2.1 (true, u))) +
        (1 - p) * (((n : ℝ) ^ b)⁻¹ * ∑ u : Fin b → Fin n,
          Ψ (droneState f W hW η q b K T x₀ t ω).1
            (droneState f W hW η q b K T x₀ (t + 1) ω).1
            (droneState f W hW η q b K T x₀ t ω).2.1
            (droneGradEst f q b (droneState f W hW η q b K T x₀ t ω).1
              (droneState f W hW η q b K T x₀ (t + 1) ω).1
              (droneState f W hW η q b K T x₀ t ω).2.1 (false, u))))
        ∂(droneMeasure n b T hn p hp0 hp1) := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let stT := fun traj : Fin T → DroneStepRand n b ↦ droneState f W hW η q b K T x₀ t (traj, i₀)
  let X'T := fun traj : Fin T → DroneStepRand n b ↦
    (droneState f W hW η q b K T x₀ (t + 1) (traj, i₀)).1
  have hst_eq : ∀ ω : DroneSampleSpace n b T,
      droneState f W hW η q b K T x₀ t ω = stT ω.1 := fun ω ↦
    droneState_congr_lt f W hW η q b K T x₀ t (ω₁ := ω) (ω₂ := (ω.1, i₀)) (fun _ _ ↦ rfl)
  have hX'_eq : ∀ ω : DroneSampleSpace n b T,
      (droneState f W hW η q b K T x₀ (t + 1) ω).1 = X'T ω.1 := fun ω ↦ by
    dsimp only [X'T]; rw [droneState_fst_succ, droneState_fst_succ, hst_eq ω]
  let Φ : (Fin T → DroneStepRand n b) → DroneStepRand n b → ℝ := fun traj s ↦
    Ψ (stT traj).1 (X'T traj) (stT traj).2.1
      (droneGradEst f q b (stT traj).1 (X'T traj) (stT traj).2.1 s)
  have hrew : (fun ω : DroneSampleSpace n b T ↦
      Ψ (droneState f W hW η q b K T x₀ t ω).1 (droneState f W hW η q b K T x₀ (t + 1) ω).1
        (droneState f W hW η q b K T x₀ t ω).2.1 (droneState f W hW η q b K T x₀ (t + 1) ω).2.1) =
      fun ω ↦ Φ ω.1 (ω.1 ⟨t, ht⟩) := by
    ext ω; dsimp only [Φ]
    rw [droneState_snd_fst_succ_of_lt f W hW η q b K T x₀ ht ω, ← hst_eq ω, ← hX'_eq ω]
  rw [hrew, integral_droneMeasure_step_cond hn hp0 hp1 ⟨t, ht⟩ Φ (fun tr₁ tr₂ hk s ↦ by
    have h1 : stT tr₁ = stT tr₂ :=
      droneState_congr_lt f W hW η q b K T x₀ t (ω₁ := (tr₁, i₀)) (ω₂ := (tr₂, i₀)) hk
    have h2 : X'T tr₁ = X'T tr₂ := by
      dsimp only [X'T, stT] at h1 ⊢; rw [droneState_fst_succ, droneState_fst_succ, h1]
    dsimp only [Φ]; rw [h1, h2])]
  congr 1; ext ω; dsimp only [Φ]; rw [← hst_eq ω, ← hX'_eq ω]

private theorem drone_gradDiff_step_le (hn : 1 ≤ n) {b : ℕ} (hb : 1 ≤ b) (hbn : b ≤ n)
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (hW : W.IsHermitian)
    {hp0 : 0 ≤ p} {hp1 : p ≤ 1} (η : ℝ) {q : ℝ} (K T : ℕ) {t : ℕ}
    (h1mp_div_b : (1 - p) / (b : ℝ) ≤ p) (hq : q = 1 / (n : ℝ)) (ht : t < T)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    ∫ ω, ‖(droneState f W hW η q b K T x₀ (t + 1) ω).2.1 -
        (droneState f W hW η q b K T x₀ t ω).2.1‖ ^ 2 ∂(droneMeasure n b T hn p hp0 hp1) ≤
      2 * p * (n : ℝ) * droneV f W hW hn p hp0 hp1 η q b K T x₀ t +
        4 * p * (n : ℝ) * ∫ ω,
          ‖aggGrad f (droneState f W hW η q b K T x₀ (t + 1) ω).1 -
            aggGrad f (droneState f W hW η q b K T x₀ t ω).1‖ ^ 2
          ∂(droneMeasure n b T hn p hp0 hp1) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hb0 : (0 : ℝ) < b := Nat.cast_pos.mpr (by omega)
  have hint := fun g : DroneSampleSpace n b T → ℝ ↦ integrable_droneMeasure hn hp0 hp1 g
  have hnVt : 2 * p * (n : ℝ) * droneV f W hW hn p hp0 hp1 η q b K T x₀ t =
      (2 * p) * ∫ ω, ‖(droneState f W hW η q b K T x₀ t ω).2.1 -
        aggGrad f (droneState f W hW η q b K T x₀ t ω).1‖ ^ 2
        ∂(droneMeasure n b T hn p hp0 hp1) := by
    rw [droneV_def]; field_simp [hn0.ne']
  rw [integral_droneGradEst_cond hn f hW η q b K T ht x₀ (fun _ _ Gt Gt' ↦ ‖Gt' - Gt‖ ^ 2), hnVt]
  refine integral_le_linear₂ (hint _) (hint _) (hint _) fun ω ↦ ?_
  set Xt := (droneState f W hW η q b K T x₀ t ω).1
  set Xt' := (droneState f W hW η q b K T x₀ (t + 1) ω).1
  set Gt := (droneState f W hW η q b K T x₀ t ω).2.1
  have htrue : ((n : ℝ) ^ b)⁻¹ * ∑ u : Fin b → Fin n,
      ‖droneGradEst f q b Xt Xt' Gt (true, u) - Gt‖ ^ 2 ≤
      2 * ‖aggGrad f Xt' - aggGrad f Xt‖ ^ 2 + 2 * ‖Gt - aggGrad f Xt‖ ^ 2 := by
    simp only [droneGradEst_true, unifBatch_sum_const hn]
    have hsp : aggGrad f Xt' - Gt = (aggGrad f Xt' - aggGrad f Xt) + (aggGrad f Xt - Gt) := by abel
    rw [hsp, norm_sub_rev Gt (aggGrad f Xt)]
    linarith [norm_add_sq_le_two (aggGrad f Xt' - aggGrad f Xt) (aggGrad f Xt - Gt)]
  have hfalse : ((n : ℝ) ^ b)⁻¹ * ∑ u : Fin b → Fin n,
      ‖droneGradEst f q b Xt Xt' Gt (false, u) - Gt‖ ^ 2 ≤
      (((b : ℝ) + n) / (b : ℝ)) * ‖aggGrad f Xt' - aggGrad f Xt‖ ^ 2 := by
    have hpt_u : ∀ u : Fin b → Fin n, ‖droneGradEst f q b Xt Xt' Gt (false, u) - Gt‖ ^ 2 =
        ∑ i : Fin n, ((multinomialCount u i : ℝ) / ((b : ℝ) * q)) ^ 2 *
          ‖gradient (f i) (Xt'.ofLp i) - gradient (f i) (Xt.ofLp i)‖ ^ 2 := fun u ↦ by
      rw [norm_agentMatrix_sq]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [WithLp.ofLp_sub, Pi.sub_apply, droneGradEst_false_ofLp, add_sub_cancel_left,
        norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    simp_rw [hpt_u]; rw [Finset.sum_comm, Finset.mul_sum]
    have hsum_i : ∑ i : Fin n, ((n : ℝ) ^ b)⁻¹ * ∑ u : Fin b → Fin n,
        ((multinomialCount u i : ℝ) / ((b : ℝ) * q)) ^ 2 *
          ‖gradient (f i) (Xt'.ofLp i) - gradient (f i) (Xt.ofLp i)‖ ^ 2 =
        (1 + ((n : ℝ) - 1) / (b : ℝ)) * ‖aggGrad f Xt' - aggGrad f Xt‖ ^ 2 := by
      simp_rw [← Finset.sum_mul, ← mul_assoc, unifBatch_multinomial_sq hn hb hq]
      rw [← Finset.mul_sum, norm_agentMatrix_sq]; simp [aggGrad_ofLp]
    rw [hsum_i]; refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [add_div, div_self hb0.ne']
    linarith [div_le_div_of_nonneg_right (by linarith : (n : ℝ) - 1 ≤ n) hb0.le]
  have hcoeff : 2 * p + (1 - p) * (((b : ℝ) + n) / (b : ℝ)) ≤ 4 * p * (n : ℝ) := by
    have h1 : (1 - p) * (((b : ℝ) + n) / (b : ℝ)) ≤ p * ((b : ℝ) + n) := by
      rw [show (1 - p) * (((b : ℝ) + n) / (b : ℝ)) = ((1 - p) / (b : ℝ)) * ((b : ℝ) + n) by ring]
      exact mul_le_mul_of_nonneg_right h1mp_div_b (by positivity)
    have hp_bn : p * ((b : ℝ) + n) ≤ 2 * p * (n : ℝ) := by
      nlinarith [Nat.cast_le (α := ℝ).mpr hbn, hp0]
    have hp_2n : 2 * p ≤ 2 * p * (n : ℝ) := by nlinarith [Nat.one_le_cast (α := ℝ).mpr hn, hp0]
    linarith
  nlinarith [mul_le_mul_of_nonneg_left htrue hp0,
    mul_le_mul_of_nonneg_left hfalse (by linarith : 0 ≤ 1 - p),
    sq_nonneg ‖aggGrad f Xt' - aggGrad f Xt‖]

private theorem droneU_step_le (hn : 1 ≤ n) {b : ℕ} (hb : 1 ≤ b)
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (hW : W.IsHermitian)
    {hp0 : 0 ≤ p} {hp1 : p ≤ 1} (η : ℝ) {q : ℝ} (K T : ℕ) {t : ℕ}
    (h1mp_div_b : (1 - p) / (b : ℝ) ≤ p)
    (hq : q = 1 / (n : ℝ)) (ht : t < T) (x₀ : EuclideanSpace ℝ (Fin d)) :
    droneU f W hW hn p hp0 hp1 η q b K T x₀ (t + 1) ≤
      (1 - p) * droneU f W hW hn p hp0 hp1 η q b K T x₀ t +
        (p / (n : ℝ)) * ∫ ω,
          ‖aggGrad f (droneState f W hW η q b K T x₀ (t + 1) ω).1 -
            aggGrad f (droneState f W hW η q b K T x₀ t ω).1‖ ^ 2
          ∂(droneMeasure n b T hn p hp0 hp1) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hint := fun g : DroneSampleSpace n b T → ℝ ↦ integrable_droneMeasure hn hp0 hp1 g
  rw [droneU_def, droneU_def, integral_droneGradEst_cond hn f hW η q b K T ht x₀
    (fun _ Xt' _ Gt' ↦ ‖(n : ℝ)⁻¹ • ∑ i : Fin n, (Gt'.ofLp i - gradient (f i) (Xt'.ofLp i))‖ ^ 2)]
  refine integral_le_linear₂ (hint _) (hint _) (hint _) fun ω ↦ ?_
  set Xt := (droneState f W hW η q b K T x₀ t ω).1
  set Xt' := (droneState f W hW η q b K T x₀ (t + 1) ω).1
  set Gt := (droneState f W hW η q b K T x₀ t ω).2.1
  have hfalse_le : ((n : ℝ) ^ b)⁻¹ * ∑ u : Fin b → Fin n,
      ‖(n : ℝ)⁻¹ • ∑ i : Fin n,
        ((droneGradEst f q b Xt Xt' Gt (false, u)).ofLp i - gradient (f i) (Xt'.ofLp i))‖ ^ 2 ≤
      ‖(n : ℝ)⁻¹ • ∑ i : Fin n, (Gt.ofLp i - gradient (f i) (Xt.ofLp i))‖ ^ 2 +
        (1 / ((b : ℝ) * n)) * ‖aggGrad f Xt' - aggGrad f Xt‖ ^ 2 := by
    have hpt_u : ∀ u : Fin b → Fin n,
        ‖(n : ℝ)⁻¹ • ∑ i : Fin n,
          ((droneGradEst f q b Xt Xt' Gt (false, u)).ofLp i - gradient (f i) (Xt'.ofLp i))‖ ^ 2 =
        ‖((n : ℝ)⁻¹ • ∑ i : Fin n, (Gt.ofLp i - gradient (f i) (Xt.ofLp i))) +
          (n : ℝ)⁻¹ • ∑ i : Fin n, (((multinomialCount u i : ℝ) / ((b : ℝ) * q) - 1) •
            (gradient (f i) (Xt'.ofLp i) - gradient (f i) (Xt.ofLp i)))‖ ^ 2 := fun u ↦ by
      rw [← smul_add, ← Finset.sum_add_distrib]
      refine congrArg (fun v ↦ ‖(n : ℝ)⁻¹ • v‖ ^ 2) (Finset.sum_congr rfl fun i _ ↦ ?_)
      rw [droneGradEst_false_ofLp, sub_smul, one_smul]; abel
    simp_rw [hpt_u]
    have hvar := unifBatch_norm_add_multinomial_avg_sq_le hn hb hq
      ((n : ℝ)⁻¹ • ∑ i : Fin n, (Gt.ofLp i - gradient (f i) (Xt.ofLp i)))
      (fun i ↦ gradient (f i) (Xt'.ofLp i) - gradient (f i) (Xt.ofLp i))
    rwa [show ∑ i : Fin n, ‖gradient (f i) (Xt'.ofLp i) - gradient (f i) (Xt.ofLp i)‖ ^ 2 =
        ‖aggGrad f Xt' - aggGrad f Xt‖ ^ 2 by rw [norm_agentMatrix_sq]; simp [aggGrad_ofLp]] at hvar
  simp only [droneGradEst_true, aggGrad_ofLp, sub_self, Finset.sum_const_zero, smul_zero,
    norm_zero, zero_pow two_ne_zero, mul_zero, zero_add]
  have hcoeff : (1 - p) * (1 / ((b : ℝ) * n)) ≤ p / (n : ℝ) := by
    rw [show (1 - p) * (1 / ((b : ℝ) * n)) = ((1 - p) / (b : ℝ)) / (n : ℝ) by ring]
    exact div_le_div_of_nonneg_right h1mp_div_b hn0.le
  nlinarith [mul_le_mul_of_nonneg_left hfalse_le (by linarith : 0 ≤ 1 - p),
    mul_le_mul_of_nonneg_right hcoeff (sq_nonneg ‖aggGrad f Xt' - aggGrad f Xt‖)]

private theorem droneV_step_le (hn : 1 ≤ n) {b : ℕ} (hb : 1 ≤ b)
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (hW : W.IsHermitian)
    {hp0 : 0 ≤ p} {hp1 : p ≤ 1} (η : ℝ) {q : ℝ} (K T : ℕ) {t : ℕ}
    (h1mp_div_b : (1 - p) / (b : ℝ) ≤ p)
    (hq : q = 1 / (n : ℝ)) (ht : t < T) (x₀ : EuclideanSpace ℝ (Fin d)) :
    droneV f W hW hn p hp0 hp1 η q b K T x₀ (t + 1) ≤
      (1 - p) * droneV f W hW hn p hp0 hp1 η q b K T x₀ t +
        p * ∫ ω, ‖aggGrad f (droneState f W hW η q b K T x₀ (t + 1) ω).1 -
          aggGrad f (droneState f W hW η q b K T x₀ t ω).1‖ ^ 2
          ∂(droneMeasure n b T hn p hp0 hp1) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hint := fun g : DroneSampleSpace n b T → ℝ ↦ integrable_droneMeasure hn hp0 hp1 g
  have hrhs : (1 - p) * droneV f W hW hn p hp0 hp1 η q b K T x₀ t +
      p * ∫ ω, ‖aggGrad f (droneState f W hW η q b K T x₀ (t + 1) ω).1 -
        aggGrad f (droneState f W hW η q b K T x₀ t ω).1‖ ^ 2
        ∂(droneMeasure n b T hn p hp0 hp1) =
      (n : ℝ)⁻¹ * ((1 - p) * (∫ ω, ‖(droneState f W hW η q b K T x₀ t ω).2.1 -
          aggGrad f (droneState f W hW η q b K T x₀ t ω).1‖ ^ 2
          ∂(droneMeasure n b T hn p hp0 hp1)) +
        (p * (n : ℝ)) * ∫ ω, ‖aggGrad f (droneState f W hW η q b K T x₀ (t + 1) ω).1 -
          aggGrad f (droneState f W hW η q b K T x₀ t ω).1‖ ^ 2
          ∂(droneMeasure n b T hn p hp0 hp1)) := by
    rw [droneV_def]; field_simp [hn0.ne']
  rw [droneV_def, integral_droneGradEst_cond hn f hW η q b K T ht x₀
    (fun _ Xt' _ Gt' ↦ ‖Gt' - aggGrad f Xt'‖ ^ 2), hrhs]
  refine mul_le_mul_of_nonneg_left (integral_le_linear₂ (hint _) (hint _) (hint _) fun ω ↦ ?_)
    (inv_nonneg.mpr hn0.le)
  set Xt := (droneState f W hW η q b K T x₀ t ω).1
  set Xt' := (droneState f W hW η q b K T x₀ (t + 1) ω).1
  set Gt := (droneState f W hW η q b K T x₀ t ω).2.1
  have hfalse_le : ((n : ℝ) ^ b)⁻¹ * ∑ u : Fin b → Fin n,
      ‖droneGradEst f q b Xt Xt' Gt (false, u) - aggGrad f Xt'‖ ^ 2 ≤
      ‖Gt - aggGrad f Xt‖ ^ 2 + ((n : ℝ) / (b : ℝ)) * ‖aggGrad f Xt' - aggGrad f Xt‖ ^ 2 := by
    have hpt_u : ∀ u : Fin b → Fin n,
        ‖droneGradEst f q b Xt Xt' Gt (false, u) - aggGrad f Xt'‖ ^ 2 =
        ∑ i : Fin n, ‖(Gt.ofLp i - gradient (f i) (Xt.ofLp i)) +
          ((multinomialCount u i : ℝ) / ((b : ℝ) * q) - 1) •
            (gradient (f i) (Xt'.ofLp i) - gradient (f i) (Xt.ofLp i))‖ ^ 2 := fun u ↦ by
      rw [norm_agentMatrix_sq]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [WithLp.ofLp_sub, Pi.sub_apply, droneGradEst_false_ofLp, aggGrad_ofLp,
        sub_smul, one_smul]
      congr 1; abel_nf
    simp_rw [hpt_u]; rw [Finset.sum_comm, Finset.mul_sum]
    have hsum_i : ∑ i : Fin n, ((n : ℝ) ^ b)⁻¹ * ∑ u : Fin b → Fin n,
        ‖(Gt.ofLp i - gradient (f i) (Xt.ofLp i)) +
          ((multinomialCount u i : ℝ) / ((b : ℝ) * q) - 1) •
            (gradient (f i) (Xt'.ofLp i) - gradient (f i) (Xt.ofLp i))‖ ^ 2 ≤
        ∑ i : Fin n, (‖Gt.ofLp i - gradient (f i) (Xt.ofLp i)‖ ^ 2 + ((n : ℝ) / (b : ℝ)) *
            ‖gradient (f i) (Xt'.ofLp i) - gradient (f i) (Xt.ofLp i)‖ ^ 2) :=
      Finset.sum_le_sum fun i _ ↦ unifBatch_norm_add_multinomial_sq_le hn hb hq i _ _
    rw [Finset.sum_add_distrib, ← Finset.mul_sum (s := Finset.univ) (a := (n : ℝ) / (b : ℝ))]
      at hsum_i
    rwa [show ∑ i : Fin n, ‖Gt.ofLp i - gradient (f i) (Xt.ofLp i)‖ ^ 2 =
          ‖Gt - aggGrad f Xt‖ ^ 2 by rw [norm_agentMatrix_sq]; simp [aggGrad_ofLp],
      show ∑ i : Fin n, ‖gradient (f i) (Xt'.ofLp i) - gradient (f i) (Xt.ofLp i)‖ ^ 2 =
          ‖aggGrad f Xt' - aggGrad f Xt‖ ^ 2 by
            rw [norm_agentMatrix_sq]; simp [aggGrad_ofLp]] at hsum_i
  simp only [droneGradEst_true, sub_self, norm_zero, zero_pow two_ne_zero,
    Finset.sum_const_zero, mul_zero, zero_add]
  have hcoeff : (1 - p) * ((n : ℝ) / (b : ℝ)) ≤ p * (n : ℝ) := by
    rw [show (1 - p) * ((n : ℝ) / (b : ℝ)) = ((1 - p) / (b : ℝ)) * (n : ℝ) by ring]
    exact mul_le_mul_of_nonneg_right h1mp_div_b hn0.le
  nlinarith [mul_le_mul_of_nonneg_left hfalse_le (by linarith : 0 ≤ 1 - p),
    mul_le_mul_of_nonneg_right hcoeff (sq_nonneg ‖aggGrad f Xt' - aggGrad f Xt‖)]

end LemmaC6Helpers

/-- Coupled one-step recursions for $C^{t+1}$, $U^{t+1}$, and $V^{t+1}$ under `DRONE` when
$n \ge 1$, $L > 0$, $p \in [\frac{1}{n+1}, \frac{1}{2}]$, $\frac{1-p}{p} \le b \le n$,
$q = \frac{1}{n}$, $K \ge \mathrm{chebyshevRounds}(n, \gamma)$, $0 < \eta \le \frac{1}{20 L}$,
and $t < T$. -/
theorem drone_lyapunov_recursion {n d : ℕ} {G : SimpleGraph (Fin n)} {γ L p η q : ℝ}
    {W : Matrix (Fin n) (Fin n) ℝ} {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {b K T t : ℕ} (hn : 1 ≤ n) (hL : 0 < L) (hms : IsMeanSquaredSmooth L f)
    (hW : IsMixingMatrix G γ W) (hp : p ∈ Set.Icc (1 / ((n : ℝ) + 1)) (1 / 2))
    (hbp : (1 - p) / p ≤ (b : ℝ)) (hbn : b ≤ n) (hq : q = 1 / (n : ℝ))
    (hK : chebyshevRounds n γ ≤ K) (hη_pos : 0 < η) (hη_L : η ≤ 1 / (20 * L)) (ht : t < T)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    let hp0 : 0 ≤ p := (one_div_nonneg.mpr (by positivity)).trans hp.1
    let hp1 : p ≤ 1 := hp.2.trans (by norm_num)
    let μP := droneMeasure n b T hn p hp0 hp1
    let ρ := chebyshevFactor W hW.isHermitian K
    let Ct := droneC f W hW.isHermitian hn p hp0 hp1 η q b K T x₀ t
    let Ut := droneU f W hW.isHermitian hn p hp0 hp1 η q b K T x₀ t
    let Vt := droneV f W hW.isHermitian hn p hp0 hp1 η q b K T x₀ t
    let dx := ∫ ω, ‖meanVec (droneState f W hW.isHermitian η q b K T x₀ (t + 1) ω).1 -
        meanVec (droneState f W hW.isHermitian η q b K T x₀ t ω).1‖ ^ 2 ∂μP
    droneC f W hW.isHermitian hn p hp0 hp1 η q b K T x₀ (t + 1) ≤
        20 * ρ ^ 2 * (n : ℝ) ^ 2 * Ct + 4 * ρ ^ 2 * (n : ℝ) * p * η ^ 2 * Vt +
          12 * ρ ^ 2 * (n : ℝ) ^ 2 * dx ∧
      droneU f W hW.isHermitian hn p hp0 hp1 η q b K T x₀ (t + 1) ≤
        (1 - p) * Ut + 4 * p * L ^ 2 * Ct + 3 * p * L ^ 2 * dx ∧
      droneV f W hW.isHermitian hn p hp0 hp1 η q b K T x₀ (t + 1) ≤
        (1 - p) * Vt + 4 * p * (n : ℝ) * L ^ 2 * Ct + 3 * p * (n : ℝ) * L ^ 2 * dx := by
  intro hp0 hp1 μP ρ Ct Ut Vt dx
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have h1n : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hp_pos : 0 < p := (one_div_pos.mpr (by positivity)).trans_le hp.1
  have hb_real : (1 : ℝ) ≤ b := ((one_le_div hp_pos).mpr (by linarith [hp.2])).trans hbp
  have hb : 1 ≤ b := Nat.one_le_cast.mp hb_real
  have hb0 : (0 : ℝ) < b := Nat.cast_pos.mpr (by omega)
  have h1mp_div_b : (1 - p) / (b : ℝ) ≤ p :=
    (div_le_iff₀ hb0).mpr (by linarith [(div_le_iff₀ hp_pos).mp hbp])
  obtain ⟨hCX, hCS, hCF⟩ :=
    drone_consensus_X_and_aggGrad_le hn hms hW hp0 hp1 q b K T t hK hη_pos x₀
  have hCG := drone_gradDiff_step_le hn hb hbn f hW.isHermitian
    (hp0 := hp0) (hp1 := hp1) η K T h1mp_div_b hq ht x₀
  have hU0 := droneU_step_le hn hb f hW.isHermitian
    (hp0 := hp0) (hp1 := hp1) η K T h1mp_div_b hq ht x₀
  have hV0 := droneV_step_le hn hb f hW.isHermitian
    (hp0 := hp0) (hp1 := hp1) η K T h1mp_div_b hq ht x₀
  have hLη : L * η ≤ 1 / 20 := by linarith [(le_div_iff₀ (by linarith : (0 : ℝ) < 20 * L)).mp hη_L]
  have hLη_sq : (L * η) ^ 2 ≤ 1 := by nlinarith [mul_pos hL hη_pos]
  have hpLη : p * (L * η) ^ 2 ≤ 1 / 2 := by nlinarith [hp.2, sq_nonneg (L * η)]
  have hCt0 : 0 ≤ Ct := droneC_nonneg f W hW.isHermitian hn p hp0 hp1 η q b K T x₀ t
  have hdx0 : 0 ≤ dx := integral_nonneg fun _ ↦ sq_nonneg _
  refine ⟨?_, ?_, ?_⟩
  · rw [droneC_def]
    have hρn2 : 0 ≤ ρ ^ 2 * (n : ℝ) ^ 2 := mul_nonneg (sq_nonneg ρ) (sq_nonneg _)
    have hρ2_le : ρ ^ 2 ≤ ρ ^ 2 * (n : ℝ) ^ 2 :=
      le_mul_of_one_le_right (sq_nonneg ρ) (by nlinarith)
    have hpρ : (ρ ^ 2 * (n : ℝ) ^ 2) * (p * (L * η) ^ 2) ≤ (1 / 2) * (ρ ^ 2 * (n : ℝ) ^ 2) := by
      linarith [mul_le_mul_of_nonneg_left hpLη hρn2]
    have hc1 : (4 * ρ ^ 2 + 32 * ((ρ ^ 2 * (n : ℝ) ^ 2) * (p * (L * η) ^ 2))) * Ct ≤
        20 * ρ ^ 2 * (n : ℝ) ^ 2 * Ct := by
      have hcoef : 4 * ρ ^ 2 + 32 * ((ρ ^ 2 * (n : ℝ) ^ 2) * (p * (L * η) ^ 2)) ≤
          20 * (ρ ^ 2 * (n : ℝ) ^ 2) := by linarith
      exact (mul_le_mul_of_nonneg_right hcoef hCt0).trans (by ring_nf; exact le_rfl)
    have hc2 : 24 * ((ρ ^ 2 * (n : ℝ) ^ 2) * (p * (L * η) ^ 2)) * dx ≤
        12 * ρ ^ 2 * (n : ℝ) ^ 2 * dx := by
      have hcoef : 24 * ((ρ ^ 2 * (n : ℝ) ^ 2) * (p * (L * η) ^ 2)) ≤
          12 * (ρ ^ 2 * (n : ℝ) ^ 2) := by linarith
      exact (mul_le_mul_of_nonneg_right hcoef hdx0).trans (by ring_nf; exact le_rfl)
    have hstepG : 2 * ρ ^ 2 * η ^ 2 *
        (∫ ω, ‖(droneState f W hW.isHermitian η q b K T x₀ (t + 1) ω).2.1 -
          (droneState f W hW.isHermitian η q b K T x₀ t ω).2.1‖ ^ 2 ∂μP) ≤
        4 * ρ ^ 2 * (n : ℝ) * p * η ^ 2 * Vt +
          8 * ρ ^ 2 * (n : ℝ) * p * η ^ 2 *
            ∫ ω, ‖aggGrad f (droneState f W hW.isHermitian η q b K T x₀ (t + 1) ω).1 -
              aggGrad f (droneState f W hW.isHermitian η q b K T x₀ t ω).1‖ ^ 2 ∂μP :=
      (mul_le_mul_of_nonneg_left hCG (by positivity)).trans
        (by dsimp only [Vt, μP]; ring_nf; exact le_rfl)
    have hstepF : 8 * ρ ^ 2 * (n : ℝ) * p * η ^ 2 *
        (∫ ω, ‖aggGrad f (droneState f W hW.isHermitian η q b K T x₀ (t + 1) ω).1 -
          aggGrad f (droneState f W hW.isHermitian η q b K T x₀ t ω).1‖ ^ 2 ∂μP) ≤
        32 * ((ρ ^ 2 * (n : ℝ) ^ 2) * (p * (L * η) ^ 2)) * Ct +
          24 * ((ρ ^ 2 * (n : ℝ) ^ 2) * (p * (L * η) ^ 2)) * dx :=
      (mul_le_mul_of_nonneg_left hCF (by positivity)).trans
        (by dsimp only [Ct, dx, μP]; ring_nf; exact le_rfl)
    have hadd_Ct : 4 * ρ ^ 2 * Ct + 32 * ((ρ ^ 2 * (n : ℝ) ^ 2) * (p * (L * η) ^ 2)) * Ct =
        (4 * ρ ^ 2 + 32 * ((ρ ^ 2 * (n : ℝ) ^ 2) * (p * (L * η) ^ 2))) * Ct := by ring
    dsimp only [Ct, Vt, dx, μP, ρ] at hCX hCS hstepG hstepF hc1 hc2 hadd_Ct ⊢
    linarith
  · have hmul := mul_le_mul_of_nonneg_left hCF (div_nonneg hp0 hn0.le)
    have hrhs_eq : (p / (n : ℝ)) * (4 * (n : ℝ) * L ^ 2 * Ct + 3 * (n : ℝ) * L ^ 2 * dx) =
        4 * p * L ^ 2 * Ct + 3 * p * L ^ 2 * dx := by field_simp [hn0.ne']
    rw [hrhs_eq] at hmul
    dsimp only [Ut, Ct, dx, μP] at hU0 hmul ⊢
    linarith
  · have hmul := mul_le_mul_of_nonneg_left hCF hp0
    dsimp only [Vt, Ct, dx, μP] at hV0 hmul ⊢
    linarith

/-! ### Theorem 5.2 (`\label{thm:com}`, `main.tex:565-575, 1466-1525`) -/

private theorem droneOut_subopt_le_dronePhi {n d : ℕ} {L p η q : ℝ}
    {W : Matrix (Fin n) (Fin n) ℝ} {hW : W.IsHermitian}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (hn : 1 ≤ n) (hms : IsMeanSquaredSmooth L f)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hη : 0 ≤ η) (b K T : ℕ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    ∫ ω, (TauCeti.finiteSumObj f (droneOut f W hW η q b K T x₀ ω) -
        optVal (TauCeti.finiteSumObj f)) ∂(droneMeasure n b T hn p hp0 hp1) ≤
      dronePhi f W hW hn L p hp0 hp1 η q b K T x₀ T := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hf_sm := (meanSquaredSmooth_imp_smooth hms).1
  have hint := fun g : DroneSampleSpace n b T → ℝ ↦ integrable_droneMeasure hn hp0 hp1 g
  let XT := fun traj : Fin T → DroneStepRand n b ↦
    (droneState f W hW η q b K T x₀ T (traj, ⟨0, by omega⟩)).1
  have hXT_eq : ∀ ω : DroneSampleSpace n b T,
      (droneState f W hW η q b K T x₀ T ω).1 = XT ω.1 := fun ω ↦
    congrArg Prod.fst
      (droneState_congr_lt f W hW η q b K T x₀ T (ω₁ := ω) (ω₂ := (ω.1, ⟨0, by omega⟩))
        (fun _ _ ↦ rfl))
  have hout_eq : (fun ω ↦ TauCeti.finiteSumObj f (droneOut f W hW η q b K T x₀ ω) -
      optVal (TauCeti.finiteSumObj f)) =
      fun ω ↦ TauCeti.finiteSumObj f ((XT ω.1).ofLp ω.2) - optVal (TauCeti.finiteSumObj f) := by
    ext ω; rw [droneOut_def, hXT_eq ω]
  rw [hout_eq, integral_droneMeasure_out_avg hn hp0 hp1
      (fun traj i ↦ TauCeti.finiteSumObj f ((XT traj).ofLp i) - optVal (TauCeti.finiteSumObj f)),
    ← integral_droneMeasure_finset_sum hn hp0 hp1, ← integral_const_mul]
  have hlin : ∫ ω, ((n : ℝ)⁻¹ * ∑ i : Fin n,
        (TauCeti.finiteSumObj f ((XT ω.1).ofLp i) - optVal (TauCeti.finiteSumObj f)))
      ∂(droneMeasure n b T hn p hp0 hp1) ≤
      1 * (∫ ω, (TauCeti.finiteSumObj f (meanVec (droneState f W hW η q b K T x₀ T ω).1) -
          optVal (TauCeti.finiteSumObj f)) ∂(droneMeasure n b T hn p hp0 hp1)) +
        L * ∫ ω, ‖(droneState f W hW η q b K T x₀ T ω).1 -
          onesMul (meanVec (droneState f W hW η q b K T x₀ T ω).1)‖ ^ 2
          ∂(droneMeasure n b T hn p hp0 hp1) := by
    refine integral_le_linear₂ (hint _) (hint _) (hint _) fun ω ↦ ?_
    rw [one_mul, ← hXT_eq ω]
    set X := (droneState f W hW η q b K T x₀ T ω).1; set xb := meanVec X
    have hinner0 : ∑ i : Fin n, ⟪gradient (TauCeti.finiteSumObj f) xb, X.ofLp i - xb⟫ = 0 := by
      rw [← inner_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      have hsumX : ∑ i : Fin n, X.ofLp i = (n : ℝ) • xb := by
        dsimp [xb]; rw [meanVec_def, smul_smul, mul_inv_cancel₀ hn0.ne', one_smul]
      rw [hsumX, Nat.cast_smul_eq_nsmul ℝ n xb, sub_self, inner_zero_right]
    have hbd := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
      (by linarith [hf_sm.quad_upper_bound xb (X.ofLp i)] :
        TauCeti.finiteSumObj f (X.ofLp i) - TauCeti.finiteSumObj f xb ≤
          ⟪gradient (TauCeti.finiteSumObj f) xb, X.ofLp i - xb⟫ + L / 2 * ‖X.ofLp i - xb‖ ^ 2)
    rw [Finset.sum_add_distrib, hinner0, zero_add, ← Finset.mul_sum] at hbd
    have hsum_quad : ∑ i : Fin n, (TauCeti.finiteSumObj f (X.ofLp i) - TauCeti.finiteSumObj f xb) ≤
        L / 2 * ‖X - onesMul xb‖ ^ 2 := by simpa [norm_agentMatrix_sq] using hbd
    have hsplit : (n : ℝ)⁻¹ * ∑ i : Fin n,
        (TauCeti.finiteSumObj f (X.ofLp i) - optVal (TauCeti.finiteSumObj f)) =
        (TauCeti.finiteSumObj f xb - optVal (TauCeti.finiteSumObj f)) +
          (n : ℝ)⁻¹ * ∑ i : Fin n,
            (TauCeti.finiteSumObj f (X.ofLp i) - TauCeti.finiteSumObj f xb) := by
      simp_rw [show ∀ i : Fin n, TauCeti.finiteSumObj f (X.ofLp i) -
        optVal (TauCeti.finiteSumObj f) =
        (TauCeti.finiteSumObj f xb - optVal (TauCeti.finiteSumObj f)) +
          (TauCeti.finiteSumObj f (X.ofLp i) - TauCeti.finiteSumObj f xb) from fun _ ↦ by ring,
        Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_add]
      congr 1; field_simp [hn0.ne']
    rw [hsplit]
    have hinv_le : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr hn)
    have hterm := (mul_le_mul_of_nonneg_left hsum_quad (inv_nonneg.mpr hn0.le)).trans
      (by nlinarith [mul_nonneg hms.nonneg (sq_nonneg ‖X - onesMul xb‖)] :
        (n : ℝ)⁻¹ * (L / 2 * ‖X - onesMul xb‖ ^ 2) ≤ L * ‖X - onesMul xb‖ ^ 2)
    linarith
  rw [one_mul] at hlin; rw [dronePhi_def]
  have hα : 0 ≤ (2 * η / p) * droneU f W hW hn p hp0 hp1 η q b K T x₀ T :=
    mul_nonneg (div_nonneg (by linarith) hp0)
      (droneU_nonneg f W hW hn p hp0 hp1 η q b K T x₀ T)
  have hβ : 0 ≤ (8 * L * (chebyshevFactor W hW K) ^ 2 * (n : ℝ) * η ^ 2) *
      droneV f W hW hn p hp0 hp1 η q b K T x₀ T :=
    mul_nonneg (by have := hms.nonneg; positivity)
      (droneV_nonneg f W hW hn p hp0 hp1 η q b K T x₀ T)
  have hC_ge : ∫ ω, ‖(droneState f W hW η q b K T x₀ T ω).1 -
      onesMul (meanVec (droneState f W hW η q b K T x₀ T ω).1)‖ ^ 2
      ∂(droneMeasure n b T hn p hp0 hp1) ≤ droneC f W hW hn p hp0 hp1 η q b K T x₀ T := by
    rw [droneC_def]
    exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg η) (integral_nonneg fun _ ↦ sq_nonneg _))
  linarith [mul_le_mul_of_nonneg_left hC_ge hms.nonneg]

private theorem dronePhi_algebraic_step {Ft Ft' Ut Ut' Vt Vt' Ct Ct' dx L μ η p ρ nr : ℝ}
    (hL : 0 < L) (hnr : 0 ≤ nr) (hp_pos : 0 < p) (hp_half : p ≤ 1 / 2)
    (hη_pos : 0 < η) (hLη : L * η ≤ 1 / 20) (hμη_p : μ * η ≤ p / 2)
    (hρ_n2 : ρ ^ 2 * nr ^ 2 ≤ 1 / 80)
    (hU0 : 0 ≤ Ut) (hV0 : 0 ≤ Vt) (hC0 : 0 ≤ Ct) (hdx0 : 0 ≤ dx)
    (hdec : Ft' ≤ (1 - μ * η) * Ft + η * Ut + L ^ 2 * η * Ct - (1 / (2 * η) - L / 2) * dx)
    (hC : Ct' ≤ 20 * ρ ^ 2 * nr ^ 2 * Ct + 4 * ρ ^ 2 * nr * p * η ^ 2 * Vt +
      12 * ρ ^ 2 * nr ^ 2 * dx)
    (hU : Ut' ≤ (1 - p) * Ut + 4 * p * L ^ 2 * Ct + 3 * p * L ^ 2 * dx)
    (hV : Vt' ≤ (1 - p) * Vt + 4 * p * nr * L ^ 2 * Ct + 3 * p * nr * L ^ 2 * dx) :
    Ft' + (2 * η / p) * Ut' + (8 * L * ρ ^ 2 * nr * η ^ 2) * Vt' + L * Ct' ≤
      (1 - μ * η) * (Ft + (2 * η / p) * Ut + (8 * L * ρ ^ 2 * nr * η ^ 2) * Vt + L * Ct) := by
  set α := 2 * η / p
  set β := 8 * L * ρ ^ 2 * nr * η ^ 2
  have hα0 : 0 ≤ α := div_nonneg (by linarith) hp_pos.le
  have hβ0 : 0 ≤ β := by dsimp [β]; positivity
  have hαp : α * p = 2 * η := div_mul_cancel₀ (2 * η) hp_pos.ne'
  have hμη_14 : μ * η ≤ 1 / 4 := by linarith
  have hcU : η + α * (1 - p) ≤ α * (1 - μ * η) := by
    have h2 : α * (μ * η) ≤ η := by
      have hrew_α : α * (μ * η) = η * (2 * (μ * η) / p) := by dsimp [α]; ring
      rw [hrew_α]
      exact mul_le_of_le_one_right hη_pos.le ((div_le_one hp_pos).mpr (by linarith))
    linarith
  have hcV : β * (1 - p) + 4 * L * ρ ^ 2 * nr * p * η ^ 2 ≤ β * (1 - μ * η) := by
    have hhalf : 4 * L * ρ ^ 2 * nr * p * η ^ 2 = β * (p / 2) := by dsimp [β]; ring
    rw [hhalf]
    have := mul_le_mul_of_nonneg_left hμη_p hβ0
    linarith
  have hβ_small : β * p * nr * L ≤ 1 / 8000 := by
    have hβpnL : β * p * nr * L = 8 * (ρ ^ 2 * nr ^ 2) * (p * (L * η) ^ 2) := by
      dsimp [β]; ring
    rw [hβpnL]
    have hLη_pos : 0 < L * η := mul_pos hL hη_pos
    have hLη2 : (L * η) ^ 2 ≤ 1 / 400 := by nlinarith
    have hpLη2 : p * (L * η) ^ 2 ≤ (1 / 2) * (1 / 400) :=
      mul_le_mul hp_half hLη2 (sq_nonneg _) (by norm_num)
    have hprod : (ρ ^ 2 * nr ^ 2) * (p * (L * η) ^ 2) ≤ (1 / 80) * ((1 / 2) * (1 / 400)) :=
      mul_le_mul hρ_n2 hpLη2 (mul_nonneg hp_pos.le (sq_nonneg _)) (by norm_num)
    linarith
  have hcC : L ^ 2 * η + 4 * α * p * L ^ 2 + 4 * β * p * nr * L ^ 2 +
      20 * L * ρ ^ 2 * nr ^ 2 ≤ L * (1 - μ * η) := by
    have hdiv : 9 * (L * η) + 4 * (β * p * nr * L) + 20 * (ρ ^ 2 * nr ^ 2) ≤ 1 - μ * η := by
      linarith
    have hm := mul_le_mul_of_nonneg_left hdiv hL.le
    have hid : L * (9 * (L * η) + 4 * (β * p * nr * L) + 20 * (ρ ^ 2 * nr ^ 2)) =
        L ^ 2 * η + 4 * (2 * η) * L ^ 2 + 4 * β * p * nr * L ^ 2 + 20 * L * ρ ^ 2 * nr ^ 2 := by
      ring
    have hα_id : 4 * α * p * L ^ 2 = 4 * (2 * η) * L ^ 2 := by rw [← hαp]; ring
    linarith
  have hcdx : 3 * α * p * L ^ 2 + 3 * β * p * nr * L ^ 2 + 12 * L * ρ ^ 2 * nr ^ 2 ≤
      1 / (2 * η) - L / 2 := by
    have hinv : 10 * L ≤ 1 / (2 * η) := by
      rw [le_div_iff₀ (by linarith : (0 : ℝ) < 2 * η)]; linarith
    have hdiv : 1 / 2 + 6 * (L * η) + 3 * (β * p * nr * L) + 12 * (ρ ^ 2 * nr ^ 2) ≤ 10 := by
      linarith
    have hm := mul_le_mul_of_nonneg_left hdiv hL.le
    have hid : L * (1 / 2 + 6 * (L * η) + 3 * (β * p * nr * L) + 12 * (ρ ^ 2 * nr ^ 2)) =
        L / 2 + 3 * (2 * η) * L ^ 2 + 3 * β * p * nr * L ^ 2 + 12 * L * ρ ^ 2 * nr ^ 2 := by ring
    have hα_id : 3 * α * p * L ^ 2 = 3 * (2 * η) * L ^ 2 := by rw [← hαp]; ring
    linarith
  have hmU : α * Ut' ≤ α * (1 - p) * Ut + 4 * α * p * L ^ 2 * Ct + 3 * α * p * L ^ 2 * dx :=
    (mul_le_mul_of_nonneg_left hU hα0).trans (by ring_nf; exact le_rfl)
  have hmV : β * Vt' ≤
      β * (1 - p) * Vt + 4 * β * p * nr * L ^ 2 * Ct + 3 * β * p * nr * L ^ 2 * dx :=
    (mul_le_mul_of_nonneg_left hV hβ0).trans (by ring_nf; exact le_rfl)
  have hmC : L * Ct' ≤
      20 * L * ρ ^ 2 * nr ^ 2 * Ct + 4 * L * ρ ^ 2 * nr * p * η ^ 2 * Vt +
        12 * L * ρ ^ 2 * nr ^ 2 * dx :=
    (mul_le_mul_of_nonneg_left hC hL.le).trans (by ring_nf; exact le_rfl)
  have hU_t : η * Ut + α * (1 - p) * Ut ≤ α * (1 - μ * η) * Ut :=
    (show η * Ut + α * (1 - p) * Ut = (η + α * (1 - p)) * Ut by ring).le.trans
      (mul_le_mul_of_nonneg_right hcU hU0)
  have hV_t : β * (1 - p) * Vt + 4 * L * ρ ^ 2 * nr * p * η ^ 2 * Vt ≤ β * (1 - μ * η) * Vt :=
    (show β * (1 - p) * Vt + 4 * L * ρ ^ 2 * nr * p * η ^ 2 * Vt =
      (β * (1 - p) + 4 * L * ρ ^ 2 * nr * p * η ^ 2) * Vt by ring).le.trans
      (mul_le_mul_of_nonneg_right hcV hV0)
  have hC_t : L ^ 2 * η * Ct + 4 * α * p * L ^ 2 * Ct + 4 * β * p * nr * L ^ 2 * Ct +
      20 * L * ρ ^ 2 * nr ^ 2 * Ct ≤ L * (1 - μ * η) * Ct :=
    (show L ^ 2 * η * Ct + 4 * α * p * L ^ 2 * Ct + 4 * β * p * nr * L ^ 2 * Ct +
        20 * L * ρ ^ 2 * nr ^ 2 * Ct =
      (L ^ 2 * η + 4 * α * p * L ^ 2 + 4 * β * p * nr * L ^ 2 + 20 * L * ρ ^ 2 * nr ^ 2) * Ct by
        ring).le.trans (mul_le_mul_of_nonneg_right hcC hC0)
  have hdx_t : 3 * α * p * L ^ 2 * dx + 3 * β * p * nr * L ^ 2 * dx +
      12 * L * ρ ^ 2 * nr ^ 2 * dx ≤ (1 / (2 * η) - L / 2) * dx :=
    (show 3 * α * p * L ^ 2 * dx + 3 * β * p * nr * L ^ 2 * dx +
        12 * L * ρ ^ 2 * nr ^ 2 * dx =
      (3 * α * p * L ^ 2 + 3 * β * p * nr * L ^ 2 + 12 * L * ρ ^ 2 * nr ^ 2) * dx by
        ring).le.trans (mul_le_mul_of_nonneg_right hcdx hdx0)
  have hrhs : (1 - μ * η) * (Ft + α * Ut + β * Vt + L * Ct) =
      (1 - μ * η) * Ft + α * (1 - μ * η) * Ut + β * (1 - μ * η) * Vt + L * (1 - μ * η) * Ct := by
    ring
  linarith

private theorem dronePhi_step_le {n d : ℕ} {G : SimpleGraph (Fin n)} {γ L μ p η q : ℝ}
    {W : Matrix (Fin n) (Fin n) ℝ} {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {b K T t : ℕ} (hn : 1 ≤ n) (hL : 0 < L)
    (hms : IsMeanSquaredSmooth L f) (hpl : IsPL μ (TauCeti.finiteSumObj f))
    (hW : IsMixingMatrix G γ W) (hp : p ∈ Set.Icc (1 / ((n : ℝ) + 1)) (1 / 2))
    {hp0 : 0 ≤ p} {hp1 : p ≤ 1}
    (hbp : (1 - p) / p ≤ (b : ℝ)) (hbn : b ≤ n)
    (hη_pos : 0 < η) (hη_L : η ≤ 1 / (20 * L)) (hη_μ : η ≤ p / (2 * μ))
    (hq : q = 1 / (n : ℝ)) (hK : chebyshevRounds n γ ≤ K) (ht : t < T)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    dronePhi f W hW.isHermitian hn L p hp0 hp1 η q b K T x₀ (t + 1) ≤
      (1 - μ * η) * dronePhi f W hW.isHermitian hn L p hp0 hp1 η q b K T x₀ t := by
  have hp_pos : 0 < p := (one_div_pos.mpr (by positivity)).trans_le hp.1
  have hLη : L * η ≤ 1 / 20 := by linarith [(le_div_iff₀ (by linarith : (0 : ℝ) < 20 * L)).mp hη_L]
  have hμη_p : μ * η ≤ p / 2 := by
    have h := (le_div_iff₀ (by linarith [hpl.pos] : (0 : ℝ) < 2 * μ)).mp hη_μ; linarith
  have hρ_n2 : (chebyshevFactor W hW.isHermitian K) ^ 2 * (n : ℝ) ^ 2 ≤ 1 / 80 := by
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have h := mul_le_mul_of_nonneg_right (chebyshevFactor_sq_le hn hW hK) (sq_nonneg (n : ℝ))
    have hsimp : 1 / (80 * (n : ℝ) ^ 2) * (n : ℝ) ^ 2 = 1 / 80 := by
      field_simp [(sq_pos_of_pos hn0).ne']
    linarith
  have hdec := drone_func_decrease hn hms hpl hW hp0 hp1 hη_pos q b K T x₀ t
  obtain ⟨hC, hU, hV⟩ := drone_lyapunov_recursion hn hL hms hW hp hbp hbn hq hK hη_pos hη_L ht x₀
  rw [dronePhi_def, dronePhi_def]
  exact dronePhi_algebraic_step hL (Nat.cast_nonneg n) hp_pos hp.2 hη_pos hLη hμη_p hρ_n2
    (droneU_nonneg f W hW.isHermitian hn p hp0 hp1 η q b K T x₀ t)
    (droneV_nonneg f W hW.isHermitian hn p hp0 hp1 η q b K T x₀ t)
    (droneC_nonneg f W hW.isHermitian hn p hp0 hp1 η q b K T x₀ t)
    (integral_nonneg fun _ ↦ sq_nonneg _) hdec hC hU hV

/-- Linear convergence of `DRONE`: under $L$-mean-squared smoothness (`IsMeanSquaredSmooth L f`),
$\mu$-PL (`IsPL μ (TauCeti.finiteSumObj f)`), and mixing matrix (`IsMixingMatrix G γ W`) with
$n \ge 1$, $L > 0$, $\epsilon > 0$, and parameters $p \in [\frac{1}{n+1}, \frac{1}{2}]$,
$\frac{1-p}{p} \le b \le n$, $0 < \eta \le \min\{\frac{1}{20 L}, \frac{p}{2\mu}\}$,
$q = \frac{1}{n}$, $K = \mathrm{chebyshevRounds}(n, \gamma)$, and $T \ge \lceil \frac{1}{\mu\eta}
\log(\Phi^0 / \epsilon) \rceil$, `DRONE` contracts $\Phi^{t+1} \le (1 - \mu\eta) \Phi^t$ at every
step $t < T$, achieves $\Phi^T \le (1 - \mu\eta)^T \Phi^0 \le \epsilon$, outputs
$\mathbb{E}[f(\mathbf{x}^{\mathrm{out}}) - f^*] \le \epsilon$, and realizes a valid sample-path
`DFOExecution` over $G$. -/
theorem thm_drone_convergence {n d : ℕ} {G : SimpleGraph (Fin n)} {γ L μ ε p η q : ℝ}
    {W : Matrix (Fin n) (Fin n) ℝ} {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {b K T : ℕ} (hn : 1 ≤ n) (hL : 0 < L) (hε : 0 < ε)
    (hms : IsMeanSquaredSmooth L f) (hpl : IsPL μ (TauCeti.finiteSumObj f))
    (hW : IsMixingMatrix G γ W) (hp : p ∈ Set.Icc (1 / ((n : ℝ) + 1)) (1 / 2))
    (hbp : (1 - p) / p ≤ (b : ℝ)) (hbn : b ≤ n)
    (hη_pos : 0 < η) (hη_le : η ≤ min (1 / (20 * L)) (p / (2 * μ)))
    (hq : q = 1 / (n : ℝ)) (hK : K = chebyshevRounds n γ)
    (x₀ : EuclideanSpace ℝ (Fin d))
    (hT : Nat.ceil (1 / (μ * η) * Real.log (dronePhi f W hW.isHermitian hn L p
      ((one_div_nonneg.mpr (by positivity)).trans hp.1) (hp.2.trans (by norm_num))
      η q b K T x₀ 0 / ε)) ≤ T) :
    let hp0 : 0 ≤ p := (one_div_nonneg.mpr (by positivity)).trans hp.1
    let hp1 : p ≤ 1 := hp.2.trans (by norm_num)
    let μP := droneMeasure n b T hn p hp0 hp1
    (∀ t < T, dronePhi f W hW.isHermitian hn L p hp0 hp1 η q b K T x₀ (t + 1) ≤
        (1 - μ * η) * dronePhi f W hW.isHermitian hn L p hp0 hp1 η q b K T x₀ t) ∧
      dronePhi f W hW.isHermitian hn L p hp0 hp1 η q b K T x₀ T ≤
        (1 - μ * η) ^ T * dronePhi f W hW.isHermitian hn L p hp0 hp1 η q b K T x₀ 0 ∧
      dronePhi f W hW.isHermitian hn L p hp0 hp1 η q b K T x₀ T ≤ ε ∧
      (∫ ω, (TauCeti.finiteSumObj f (droneOut f W hW.isHermitian η q b K T x₀ ω) -
          optVal (TauCeti.finiteSumObj f)) ∂μP ≤ ε) ∧
      (∀ ω : DroneSampleSpace n b T,
        (droneDFOExecution hW f η q b K T x₀ ω).outVec ω.2 =
          droneOut f W hW.isHermitian η q b K T x₀ ω) := by
  intro hp0 hp1 μP
  have hη_L : η ≤ 1 / (20 * L) := hη_le.trans (min_le_left _ _)
  have hη_μ : η ≤ p / (2 * μ) := hη_le.trans (min_le_right _ _)
  have hμη_14 : μ * η ≤ 1 / 4 := by
    have := (le_div_iff₀ (by linarith [hpl.pos] : (0 : ℝ) < 2 * μ)).mp hη_μ
    linarith [hp.2]
  have hstep : ∀ t < T, dronePhi f W hW.isHermitian hn L p hp0 hp1 η q b K T x₀ (t + 1) ≤
      (1 - μ * η) * dronePhi f W hW.isHermitian hn L p hp0 hp1 η q b K T x₀ t :=
    fun _ ht ↦ dronePhi_step_le hn hL hms hpl hW hp hbp hbn hη_pos hη_L hη_μ hq hK.symm.le ht x₀
  have hpow_all : ∀ t ≤ T, dronePhi f W hW.isHermitian hn L p hp0 hp1 η q b K T x₀ t ≤
      (1 - μ * η) ^ t * dronePhi f W hW.isHermitian hn L p hp0 hp1 η q b K T x₀ 0 := by
    intro t ht_le
    induction t with
    | zero => simp
    | succ t ih =>
      have ht_lt : t < T := Nat.lt_of_succ_le ht_le
      exact (hstep t ht_lt).trans <|
        (mul_le_mul_of_nonneg_left (ih ht_lt.le) (by linarith)).trans (by ring_nf; exact le_rfl)
  have hpowT := hpow_all T le_rfl
  have hΦ₀_nonneg := dronePhi_nonneg hpl.isLowerBounded hL.le W hW.isHermitian hn hp0 hp1
    hη_pos.le q b K T x₀ 0
  have hΦT_eps : dronePhi f W hW.isHermitian hn L p hp0 hp1 η q b K T x₀ T ≤ ε :=
    hpowT.trans (contraction_pow_mul_le (mul_pos hpl.pos hη_pos) (by linarith) hΦ₀_nonneg hε hT)
  have hout_eps := (droneOut_subopt_le_dronePhi hn hms hp0 hp1 hη_pos.le b K T x₀).trans hΦT_eps
  exact ⟨hstep, hpowT, hΦT_eps, hout_eps,
    fun ω ↦ droneDFOExecution_out_eq_droneOut hW f η q b K T x₀ ω⟩

/-! ### Corollary 5.3 (`\label{cor:decentralized-upper}`, `main.tex:578-589, 1526-1544`) -/

theorem droneCorProb_nonneg (n : ℕ) {L μ : ℝ} (hL : 0 ≤ L) (hμ : 0 ≤ μ) :
    0 ≤ 1 / (min (Real.sqrt n) (conditionNumber L μ) + 1) :=
  one_div_nonneg.mpr (add_nonneg (le_min (Real.sqrt_nonneg _)
    (by rw [conditionNumber_def]; exact div_nonneg hL hμ)) zero_le_one)

theorem droneCorProb_le_one (n : ℕ) {L μ : ℝ} (hL : 0 ≤ L) (hμ : 0 ≤ μ) :
    1 / (min (Real.sqrt n) (conditionNumber L μ) + 1) ≤ 1 := by
  have hm0 : 0 ≤ min (Real.sqrt n) (conditionNumber L μ) :=
    le_min (Real.sqrt_nonneg _) (by rw [conditionNumber_def]; exact div_nonneg hL hμ)
  exact (div_le_one (by linarith)).mpr (by linarith)

private theorem chebyshevRounds_cast_le {n : ℕ} {γ : ℝ} (hn : 1 ≤ n) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    (chebyshevRounds n γ : ℝ) ≤ 5 * (4 + Real.log n) / Real.sqrt γ := by
  rw [chebyshevRounds_def]
  have hsqrt2_gt : (14 : ℝ) / 10 < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsqrt2_lt : Real.sqrt 2 < (15 : ℝ) / 10 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hsqrtγ_pos : 0 < Real.sqrt γ := Real.sqrt_pos.mpr hγ0
  have hsqrtγ_le_one : Real.sqrt γ ≤ 1 := Real.sqrt_le_one.mpr hγ1
  have hlogn_nonneg : 0 ≤ Real.log n := Real.log_nonneg (Nat.one_le_cast.mpr hn)
  have hceil : (Nat.ceil (Real.sqrt 2 * (4 + Real.log n) /
        ((Real.sqrt 2 - 1) * Real.sqrt γ)) : ℝ) ≤
      Real.sqrt 2 * (4 + Real.log n) / ((Real.sqrt 2 - 1) * Real.sqrt γ) + 1 :=
    (Nat.ceil_lt_add_one (div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (by linarith))
      (mul_nonneg (by linarith) hsqrtγ_pos.le))).le
  have h4 : Real.sqrt 2 * (4 + Real.log n) / ((Real.sqrt 2 - 1) * Real.sqrt γ) ≤
      4 * (4 + Real.log n) / Real.sqrt γ := by
    rw [show Real.sqrt 2 * (4 + Real.log n) / ((Real.sqrt 2 - 1) * Real.sqrt γ) =
        (Real.sqrt 2 / (Real.sqrt 2 - 1)) * ((4 + Real.log n) / Real.sqrt γ) by
      field_simp [hsqrtγ_pos.ne', (show Real.sqrt 2 - 1 ≠ 0 by linarith)], mul_div_assoc]
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀ (by linarith)).mpr (by linarith))
      (div_nonneg (by linarith) hsqrtγ_pos.le)
  have h1_le : 1 ≤ (4 + Real.log n) / Real.sqrt γ :=
    (le_div_iff₀ hsqrtγ_pos).mpr (by linarith)
  have h5_eq : 5 * (4 + Real.log n) / Real.sqrt γ =
      4 * (4 + Real.log n) / Real.sqrt γ + (4 + Real.log n) / Real.sqrt γ := by ring
  linarith

/-- Optimal decentralized communication and LFO complexity of `DRONE`: under $L$-mean-squared
smoothness, $\mu$-PL, and mixing matrix $\mathbf{W}$ with $n \ge 1$, $\mu \le L$, $\epsilon > 0$,
and $\tau \ge 0$, running `DRONE` with $p = 1 / (\min\{\sqrt{n}, \kappa\} + 1)$,
$b = \lceil (1 - p) / p \rceil$, $\eta = \min\{1 / (20 L), p / (2 \mu)\}$, $q = 1 / n$,
$K = \mathrm{chebyshevRounds}(n, \gamma)$, and $T = \lceil \frac{1}{\mu\eta}\log(\Phi^0 / \epsilon)
\rceil$ achieves expected $\epsilon$-suboptimality with explicit non-asymptotic bounds on
communication rounds ($2 K T$), elapsed time ($(T + 1) + 2 K T \tau$), and expected LFO calls. -/
theorem cor_drone_complexity {n d : ℕ} {G : SimpleGraph (Fin n)} {γ L μ ε τ : ℝ}
    {W : Matrix (Fin n) (Fin n) ℝ} {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (hn : 1 ≤ n) (hμL : μ ≤ L) (hε : 0 < ε) (hτ : 0 ≤ τ)
    (hms : IsMeanSquaredSmooth L f) (hpl : IsPL μ (TauCeti.finiteSumObj f))
    (hW : IsMixingMatrix G γ W) (x₀ : EuclideanSpace ℝ (Fin d)) :
    let κ := conditionNumber L μ
    let p := 1 / (min (Real.sqrt n) κ + 1)
    let hp0 : 0 ≤ p := droneCorProb_nonneg n hms.nonneg hpl.pos.le
    let hp1 : p ≤ 1 := droneCorProb_le_one n hms.nonneg hpl.pos.le
    let b := Nat.ceil ((1 - p) / p)
    let η := min (1 / (20 * L)) (p / (2 * μ))
    let q := 1 / (n : ℝ)
    let K := chebyshevRounds n γ
    let Φ₀ := dronePhi f W hW.isHermitian hn L p hp0 hp1 η q b K 0 x₀ 0
    let T := Nat.ceil (1 / (μ * η) * Real.log (Φ₀ / ε))
    let μP := droneMeasure n b T hn p hp0 hp1
    let exec := fun ω ↦ droneDFOExecution hW f η q b K T x₀ ω
    let logFactor := max 1 (Real.log (Φ₀ / ε) + 1)
    (∫ ω, (TauCeti.finiteSumObj f (droneOut f W hW.isHermitian η q b K T x₀ ω) -
          optVal (TauCeti.finiteSumObj f)) ∂μP ≤ ε) ∧
      (∀ ω, dfoCommRounds (exec ω).steps = 2 * K * T) ∧
      ((2 * K * T : ℝ) ≤ 200 * (κ / Real.sqrt γ) * (4 + Real.log n) * logFactor) ∧
      (∀ ω, dfoTimeCost τ (exec ω).steps = (T + 1 : ℝ) + (2 * K * T : ℝ) * τ) ∧
      ((T + 1 : ℝ) + (2 * K * T : ℝ) * τ ≤
        200 * κ * (1 + (4 + Real.log n) * τ / Real.sqrt γ) * logFactor) ∧
      (∫ ω, (dfoLFOCalls (exec ω).steps : ℝ) ∂μP ≤
        (n : ℝ) + 2 * (T : ℝ) * (p * (n : ℝ) + (1 - p) * (b : ℝ))) ∧
      ((n : ℝ) + 2 * (T : ℝ) * (p * (n : ℝ) + (1 - p) * (b : ℝ)) ≤
        121 * ((n : ℝ) + κ * Real.sqrt n) * logFactor) := by
  intro κ p hp0 hp1 b η q K Φ₀ T μP exec logFactor
  have hμ : 0 < μ := hpl.pos
  have hL : 0 < L := hμ.trans_le hμL
  have h1n : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hκ_ge_one : 1 ≤ κ := by
    rw [show κ = L / μ from conditionNumber_def L μ]; exact (one_le_div hμ).mpr hμL
  have hsqrt_ge_one : 1 ≤ Real.sqrt n := by simpa using Real.sqrt_le_sqrt h1n
  have hsqrt_le_n : Real.sqrt n ≤ n := by
    rw [Real.sqrt_le_iff]; exact ⟨Nat.cast_nonneg n, by nlinarith⟩
  set m := min (Real.sqrt n) κ
  have hm_ge_one : 1 ≤ m := le_min hsqrt_ge_one hκ_ge_one
  have hm_le_n : m ≤ n := (min_le_left _ _).trans hsqrt_le_n
  have hm_le_κ : m ≤ κ := min_le_right _ _
  have hp_Icc : p ∈ Set.Icc (1 / ((n : ℝ) + 1)) (1 / 2) :=
    ⟨one_div_le_one_div_of_le (by linarith) (by linarith),
      one_div_le_one_div_of_le (by norm_num) (by linarith)⟩
  have h1mp_eq : (1 - p) / p = m := by
    change (1 - 1 / (m + 1)) / (1 / (m + 1)) = m; field_simp [(by linarith : m + 1 ≠ 0)]; ring
  have hbp : (1 - p) / p ≤ (b : ℝ) := Nat.le_ceil _
  have hbn : b ≤ n := Nat.ceil_le.mpr (by rw [h1mp_eq]; exact hm_le_n)
  have hη_eq : η = 1 / (20 * L) := by
    apply min_eq_left
    rw [div_le_div_iff₀ (by linarith : (0 : ℝ) < 20 * L) (by linarith : (0 : ℝ) < 2 * μ)]
    have hμm : μ * m ≤ L := by
      have := mul_le_mul_of_nonneg_left hm_le_κ hμ.le
      rwa [show κ = L / μ from conditionNumber_def L μ, mul_div_cancel₀ _ hμ.ne'] at this
    have hp_mul : p * (20 * L) = 20 * L / (m + 1) := one_div_mul_eq_div _ _
    rw [hp_mul, le_div_iff₀ (by linarith : (0 : ℝ) < m + 1)]; nlinarith
  have hη_pos : 0 < η := by rw [hη_eq]; positivity
  have hΦ₀_eq : dronePhi f W hW.isHermitian hn L p hp0 hp1 η q b K T x₀ 0 = Φ₀ :=
    (dronePhi_zero f W hW.isHermitian hn L p hp0 hp1 η q b K T x₀).trans
      (dronePhi_zero f W hW.isHermitian hn L p hp0 hp1 η q b K 0 x₀).symm
  have hT_ge : Nat.ceil (1 / (μ * η) * Real.log
      (dronePhi f W hW.isHermitian hn L p hp0 hp1 η q b K T x₀ 0 / ε)) ≤ T := by
    rw [hΦ₀_eq]
  obtain ⟨_, _, _, hout_eps, _⟩ := thm_drone_convergence hn hL hε hms hpl hW hp_Icc hbp hbn
    hη_pos le_rfl rfl rfl x₀ hT_ge
  have hsqrtγ_pos : 0 < Real.sqrt γ := Real.sqrt_pos.mpr hW.gamma_pos
  have hlogn_nonneg : 0 ≤ Real.log n := Real.log_nonneg h1n
  have hK_le : (K : ℝ) ≤ 5 * (4 + Real.log n) / Real.sqrt γ :=
    chebyshevRounds_cast_le hn hW.gamma_pos hW.gamma_le_one
  have hlog_ge_one : 1 ≤ logFactor := le_max_left 1 _
  have hinv_μη : 1 / (μ * η) = 20 * κ := by
    rw [hη_eq, show κ = L / μ from conditionNumber_def L μ]; field_simp [hL.ne', hμ.ne']
  have hT_le : (T : ℝ) ≤ 20 * κ * logFactor := by
    by_cases hlog : Real.log (Φ₀ / ε) ≤ 0
    · have hT0 : T = 0 := Nat.ceil_eq_zero.mpr (mul_nonpos_of_nonneg_of_nonpos
        (by rw [hinv_μη]; positivity) hlog)
      rw [hT0, Nat.cast_zero]; positivity
    · push Not at hlog
      have hceil : (T : ℝ) ≤ 1 / (μ * η) * Real.log (Φ₀ / ε) + 1 :=
        (Nat.ceil_lt_add_one (mul_nonneg (by rw [hinv_μη]; positivity) hlog.le)).le
      rw [hinv_μη] at hceil
      have h1 : 20 * κ * Real.log (Φ₀ / ε) + 1 ≤ 20 * κ * (Real.log (Φ₀ / ε) + 1) := by linarith
      exact (hceil.trans h1).trans (mul_le_mul_of_nonneg_left (le_max_right 1 _) (by positivity))
  have hcomm_le : (2 * K * T : ℝ) ≤ 200 * (κ / Real.sqrt γ) * (4 + Real.log n) * logFactor := by
    calc (2 * K * T : ℝ) = 2 * (K : ℝ) * (T : ℝ) := by ring
      _ ≤ 2 * (5 * (4 + Real.log n) / Real.sqrt γ) * (20 * κ * logFactor) := by
          have hk0 : 0 ≤ 5 * (4 + Real.log n) / Real.sqrt γ :=
            div_nonneg (by linarith) hsqrtγ_pos.le
          exact mul_le_mul (mul_le_mul_of_nonneg_left hK_le zero_le_two) hT_le (Nat.cast_nonneg T)
            (mul_nonneg zero_le_two hk0)
      _ = 200 * (κ / Real.sqrt γ) * (4 + Real.log n) * logFactor := by
          field_simp [hsqrtγ_pos.ne']; ring
  have htime_le : (T + 1 : ℝ) + (2 * K * T : ℝ) * τ ≤
      200 * κ * (1 + (4 + Real.log n) * τ / Real.sqrt γ) * logFactor := by
    have hT1 : (T + 1 : ℝ) ≤ 200 * κ * logFactor := by
      have : (1 : ℝ) ≤ κ * logFactor := one_le_mul_of_one_le_of_one_le hκ_ge_one hlog_ge_one
      linarith
    have hcomm_τ := mul_le_mul_of_nonneg_right hcomm_le hτ
    have hrhs_eq : 200 * (κ / Real.sqrt γ) * (4 + Real.log n) * logFactor * τ =
        200 * κ * ((4 + Real.log n) * τ / Real.sqrt γ) * logFactor := by
      ring
    rw [hrhs_eq] at hcomm_τ
    have hexp : 200 * κ * (1 + (4 + Real.log n) * τ / Real.sqrt γ) * logFactor =
        200 * κ * logFactor + 200 * κ * ((4 + Real.log n) * τ / Real.sqrt γ) * logFactor := by ring
    linarith
  have hlfo_raw := integral_droneDFOExecution_lfoCalls_le hn hW f hp0 hp1 η q b K T x₀
  have hb_le_2m : (b : ℝ) ≤ 2 * m := by
    have hceil : (b : ℝ) ≤ (1 - p) / p + 1 :=
      (Nat.ceil_lt_add_one (by rw [h1mp_eq]; linarith)).le
    rw [h1mp_eq] at hceil; linarith
  have hp_le_inv_m : p ≤ 1 / m := one_div_le_one_div_of_le (by linarith) (by linarith)
  have hstep_lfo : p * (n : ℝ) + (1 - p) * (b : ℝ) ≤ (n : ℝ) / m + 2 * m := by
    have h1 : p * (n : ℝ) ≤ (n : ℝ) / m := by
      simpa [div_eq_inv_mul, one_div] using
        mul_le_mul_of_nonneg_right hp_le_inv_m (Nat.cast_nonneg n)
    have h2 : (1 - p) * (b : ℝ) ≤ 2 * m :=
      (mul_le_of_le_one_left (Nat.cast_nonneg b) (by linarith)).trans hb_le_2m
    linarith
  have hκ_lfo : κ * (p * (n : ℝ) + (1 - p) * (b : ℝ)) ≤ 3 * ((n : ℝ) + κ * Real.sqrt n) := by
    have hmul := mul_le_mul_of_nonneg_left hstep_lfo (by linarith : 0 ≤ κ)
    rcases le_total (Real.sqrt n) κ with hcmp | hcmp
    · have hm_eq : m = Real.sqrt n := min_eq_left hcmp
      have hdiv_n : (n : ℝ) / Real.sqrt n = Real.sqrt n := by
        rw [div_eq_iff (by linarith : Real.sqrt n ≠ 0), Real.mul_self_sqrt (Nat.cast_nonneg n)]
      rw [hm_eq, hdiv_n] at hmul
      linarith [Nat.cast_nonneg (α := ℝ) n]
    · have hm_eq : m = κ := min_eq_right hcmp
      have hexp : κ * ((n : ℝ) / κ + 2 * κ) = (n : ℝ) + 2 * κ ^ 2 := by
        field_simp [(by linarith : κ ≠ 0)]
      rw [hm_eq, hexp] at hmul
      have hκ2 : κ ^ 2 ≤ κ * Real.sqrt n := by
        simpa [sq] using mul_le_mul_of_nonneg_left hcmp (by linarith : 0 ≤ κ)
      linarith [Nat.cast_nonneg (α := ℝ) n, mul_nonneg (by linarith : 0 ≤ κ) (Real.sqrt_nonneg n)]
  have hlfo_le : (n : ℝ) + 2 * (T : ℝ) * (p * (n : ℝ) + (1 - p) * (b : ℝ)) ≤
      121 * ((n : ℝ) + κ * Real.sqrt n) * logFactor := by
    set B := p * (n : ℝ) + (1 - p) * (b : ℝ)
    have hB0 : 0 ≤ B := add_nonneg (mul_nonneg hp0 (Nat.cast_nonneg n))
      (mul_nonneg (by linarith) (Nat.cast_nonneg b))
    have h2T : 2 * (T : ℝ) * B ≤ 40 * logFactor * (κ * B) := by
      have := mul_le_mul_of_nonneg_right hT_le hB0
      linarith
    have h40 := mul_le_mul_of_nonneg_left hκ_lfo (show 0 ≤ 40 * logFactor by positivity)
    have hn_le : (n : ℝ) ≤ ((n : ℝ) + κ * Real.sqrt n) * logFactor := by
      calc (n : ℝ) ≤ (n : ℝ) + κ * Real.sqrt n := le_add_of_nonneg_right (by positivity)
        _ ≤ ((n : ℝ) + κ * Real.sqrt n) * logFactor :=
            le_mul_of_one_le_right (by positivity) hlog_ge_one
    linarith
  exact ⟨hout_eps, fun ω ↦ droneDFOExecution_commRounds hW f η q b K T x₀ ω, hcomm_le,
    fun ω ↦ droneDFOExecution_timeCost hW f η q τ b K T x₀ ω, htime_le, hlfo_raw, hlfo_le⟩

/-! ### Concrete non-degenerate multi-agent intended-domain joint witness -/

section JointWitness

private noncomputable def witnessMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j : Fin 3 ↦
    match i.val, j.val with
    | 0, 0 => 2 / 3 | 0, 1 => 1 / 3 | 0, 2 => 0
    | 1, 0 => 1 / 3 | 1, 1 => 1 / 3 | 1, 2 => 1 / 3
    | 2, 0 => 0     | 2, 1 => 1 / 3 | 2, 2 => 2 / 3
    | _, _ => 0

private theorem witnessMatrix_isHermitian : witnessMatrix.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [witnessMatrix]

private theorem witnessMatrix_isMixing :
    IsMixingMatrix (SimpleGraph.pathGraph 3) (1 / 3) witnessMatrix := by
  have hHerm : witnessMatrix.IsHermitian := witnessMatrix_isHermitian
  have hones : witnessMatrix.mulVec (fun _ : Fin 3 ↦ (1 : ℝ)) = fun _ ↦ 1 := by
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, witnessMatrix] <;>
      norm_num
  have hpsd : witnessMatrix.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hHerm, fun x ↦ ?_⟩
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, Pi.star_apply, star_trivial,
      witnessMatrix, Matrix.of_apply, Fin.val_zero, Fin.val_one, Fin.val_two]
    nlinarith [sq_nonneg (x 0 + x 1 + x 2), sq_nonneg (x 0 - x 2)]
  have hone_sub_psd : (1 - witnessMatrix).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨(Matrix.isHermitian_one).sub hHerm, fun x ↦ ?_⟩
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, Pi.star_apply, star_trivial,
      Matrix.sub_apply, Matrix.one_apply, witnessMatrix, Matrix.of_apply, Fin.val_zero,
      Fin.val_one, Fin.val_two]
    norm_num
    nlinarith [sq_nonneg (x 0 - x 1), sq_nonneg (x 1 - x 2)]
  have hpos : ∀ i j : Fin 3,
      0 < witnessMatrix i j ↔ ((SimpleGraph.pathGraph 3).Adj i j ∨ i = j) := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [witnessMatrix, SimpleGraph.pathGraph_adj]
  have hzero : ∀ i j : Fin 3,
      ¬ ((SimpleGraph.pathGraph 3).Adj i j ∨ i = j) → witnessMatrix i j = 0 := by
    intro i j hnot
    fin_cases i <;> fin_cases j <;> simp [witnessMatrix, SimpleGraph.pathGraph_adj] at hnot ⊢
  have hquad_orth : ∀ u : EuclideanSpace ℝ (Fin 3), u 0 + u 1 + u 2 = 0 →
      dotProduct u.ofLp (witnessMatrix.mulVec u.ofLp) ≤ (2 / 3 : ℝ) * ‖u‖ ^ 2 := fun u hu0 ↦ by
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs,
      witnessMatrix, Matrix.of_apply, Fin.val_zero, Fin.val_one, Fin.val_two]
    nlinarith [sq_nonneg (u 0 + u 2)]
  have hlam₂_le : secondEigenvalue witnessMatrix hHerm ≤ 2 / 3 := by
    rw [secondEigenvalue_of_one_lt (by decide)]
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 3)))
    set k0 : Fin (Fintype.card (Fin 3)) := ⟨0, by simp⟩
    set k1 : Fin (Fintype.card (Fin 3)) := ⟨1, by simp⟩
    set j0 := e k0; set j1 := e k1
    have hj_ne : j0 ≠ j1 := fun h ↦ by
      have hk : k0 = k1 := e.injective h; simp [k0, k1] at hk
    have heig0 : Matrix.IsHermitian.eigenvalues hHerm j0 =
        Matrix.IsHermitian.eigenvalues₀ hHerm k0 :=
      Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq hHerm k0
    have heig1 : Matrix.IsHermitian.eigenvalues hHerm j1 =
        Matrix.IsHermitian.eigenvalues₀ hHerm k1 :=
      Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq hHerm k1
    have hanti : Matrix.IsHermitian.eigenvalues hHerm j1 ≤
        Matrix.IsHermitian.eigenvalues hHerm j0 := by
      rw [heig0, heig1]
      exact Matrix.IsHermitian.eigenvalues₀_antitone hHerm (by change (0 : ℕ) ≤ 1; omega)
    set v0 : EuclideanSpace ℝ (Fin 3) := Matrix.IsHermitian.eigenvectorBasis hHerm j0
    set v1 : EuclideanSpace ℝ (Fin 3) := Matrix.IsHermitian.eigenvectorBasis hHerm j1
    have horth := (Matrix.IsHermitian.eigenvectorBasis hHerm).orthonormal
    have hv0_sq : ‖v0‖ ^ 2 = 1 := by rw [horth.1 j0, one_pow]
    have hv1_sq : ‖v1‖ ^ 2 = 1 := by rw [horth.1 j1, one_pow]
    have hv01 : ⟪v0, v1⟫ = 0 := horth.2 hj_ne
    have hv10 : ⟪v1, v0⟫ = 0 := by rw [real_inner_comm, hv01]
    have hdot_eq_inner : ∀ x y : EuclideanSpace ℝ (Fin 3),
        dotProduct x.ofLp y.ofLp = ⟪x, y⟫ := fun x y ↦ by
      simp [dotProduct, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm]
    set s0 := v0 0 + v0 1 + v0 2
    set s1 := v1 0 + v1 1 + v1 2
    rw [← heig1]
    by_cases hs1 : s1 = 0
    · have hq := hquad_orth v1 hs1
      rw [Matrix.IsHermitian.mulVec_eigenvectorBasis hHerm j1, dotProduct_smul, smul_eq_mul,
        hdot_eq_inner, real_inner_self_eq_norm_sq, hv1_sq, mul_one, mul_one] at hq
      exact hq
    · set u : EuclideanSpace ℝ (Fin 3) := s1 • v0 - s0 • v1
      have hu_sum : u 0 + u 1 + u 2 = 0 := by
        change (s1 * v0 0 - s0 * v1 0) + (s1 * v0 1 - s0 * v1 1) + (s1 * v0 2 - s0 * v1 2) = 0
        dsimp [s0, s1]; ring
      have hu_norm : ‖u‖ ^ 2 = s1 ^ 2 + s0 ^ 2 := by
        dsimp [u]
        rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          mul_pow, mul_pow, sq_abs, sq_abs, hv0_sq, hv1_sq, real_inner_smul_left,
          real_inner_smul_right, hv01]
        ring
      have hu_quad : dotProduct u.ofLp (witnessMatrix.mulVec u.ofLp) =
          s1 ^ 2 * Matrix.IsHermitian.eigenvalues hHerm j0 +
            s0 ^ 2 * Matrix.IsHermitian.eigenvalues hHerm j1 := by
        have hmul_u : witnessMatrix.mulVec u.ofLp =
            ((s1 * Matrix.IsHermitian.eigenvalues hHerm j0) • v0 -
              (s0 * Matrix.IsHermitian.eigenvalues hHerm j1) • v1).ofLp := by
          change witnessMatrix.mulVec (s1 • v0.ofLp - s0 • v1.ofLp) = _
          rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul,
            Matrix.IsHermitian.mulVec_eigenvectorBasis hHerm j0,
            Matrix.IsHermitian.mulVec_eigenvectorBasis hHerm j1, smul_smul, smul_smul]
          rfl
        rw [hmul_u, hdot_eq_inner]
        dsimp [u]
        rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left,
          real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
          real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
          real_inner_smul_right, hv01, hv10, real_inner_self_eq_norm_sq,
          real_inner_self_eq_norm_sq, hv0_sq, hv1_sq]
        ring
      have hq := hquad_orth u hu_sum
      rw [hu_quad, hu_norm] at hq
      have hpos_s : 0 < s1 ^ 2 + s0 ^ 2 :=
        add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hs1) (sq_nonneg s0)
      have hlow : Matrix.IsHermitian.eigenvalues hHerm j1 * (s1 ^ 2 + s0 ^ 2) ≤
          s1 ^ 2 * Matrix.IsHermitian.eigenvalues hHerm j0 +
            s0 ^ 2 * Matrix.IsHermitian.eigenvalues hHerm j1 := by
        nlinarith [mul_le_mul_of_nonneg_left hanti (sq_nonneg s1)]
      exact le_of_mul_le_mul_right (hlow.trans (by linarith)) hpos_s
  refine ⟨hHerm, hones, hpsd, hone_sub_psd, hpos, hzero, ⟨by norm_num, by norm_num⟩, ?_⟩
  rw [spectralGap_def]; linarith

private noncomputable def witnessQuad (a c l : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  a * (x 0) ^ 2 + c * (x 1) ^ 2 + l * x 0

private noncomputable def witnessQuadGrad (a c l : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun j : Fin 2 ↦ if j = 0 then 2 * a * x 0 + l else 2 * c * x 1

private theorem hasGradientAt_witnessQuad (a c l : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (witnessQuad a c l) (witnessQuadGrad a c l x) x := by
  let e0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun j ↦ if j = 0 then (1 : ℝ) else 0
  let e1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun j ↦ if j = 1 then (1 : ℝ) else 0
  have hd0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) (innerSL ℝ e0) x := by
    rw [show (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) = ⇑(innerSL ℝ e0) by
      ext y; simp [PiLp.inner_apply, e0]]
    exact (innerSL ℝ e0).hasFDerivAt
  have hd1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1) (innerSL ℝ e1) x := by
    rw [show (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1) = ⇑(innerSL ℝ e1) by
      ext y; simp [PiLp.inner_apply, e1]]
    exact (innerSL ℝ e1).hasFDerivAt
  have hfun : witnessQuad a c l = fun y : EuclideanSpace ℝ (Fin 2) ↦
      a * (y 0 * y 0) + c * (y 1 * y 1) + l * y 0 := by ext y; dsimp [witnessQuad]; ring
  rw [hasGradientAt_iff_hasFDerivAt, hfun]
  refine (((hd0.mul hd0).const_mul a).add ((hd1.mul hd1).const_mul c) |>.add
    (hd0.const_mul l)).congr_fderiv ?_
  ext v; simp [PiLp.inner_apply, Fin.sum_univ_two, e0, e1, witnessQuadGrad]; ring

private theorem isSmooth_witnessQuad {a c l : ℝ} (ha0 : 0 ≤ a) (ha3 : a ≤ 3)
    (hc0 : 0 ≤ c) (hc3 : c ≤ 3) :
    IsSmooth 6 (witnessQuad a c l) ∧ gradient (witnessQuad a c l) = witnessQuadGrad a c l := by
  refine isSmooth_of_hasGradientAt (by norm_num) (hasGradientAt_witnessQuad a c l) fun x y ↦ ?_
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hsq : ‖witnessQuadGrad a c l x - witnessQuadGrad a c l y‖ ^ 2 ≤ (6 * ‖x - y‖) ^ 2 := by
    rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    simp only [Fin.sum_univ_two, WithLp.ofLp_sub, Pi.sub_apply, Real.norm_eq_abs, sq_abs,
      witnessQuadGrad, ↓reduceIte, h10]
    have ha_sq : (2 * a) ^ 2 ≤ 36 := by nlinarith
    have hc_sq : (2 * c) ^ 2 ≤ 36 := by nlinarith
    nlinarith [sq_nonneg (x 0 - y 0), sq_nonneg (x 1 - y 1)]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg _))).mp hsq

private noncomputable def witnessComponents : Fin 3 → EuclideanSpace ℝ (Fin 2) → ℝ
  | 0 => witnessQuad 1 2 1
  | 1 => witnessQuad 2 1 (-1)
  | 2 => witnessQuad (3 / 2) 3 0

/-- Concrete non-degenerate multi-agent intended-domain joint witness (`n = 3` agents, dimension
`d = 2`, 3-node path graph `SimpleGraph.pathGraph 3`, lazy path-walk mixing matrix with
$\gamma = 1/3 \in (0, 1)$, and heterogeneous quadratic components with $0 < \mu = 3 < L = 6$)
simultaneously inhabiting lower boundedness, $L$-mean-squared smoothness, $\mu$-PL, mixing-matrix
compatibility, objective non-constancy, and component heterogeneity. -/
theorem intended_domain_joint_witness :
    ∃ (G : SimpleGraph (Fin 3)) (W : Matrix (Fin 3) (Fin 3) ℝ)
      (f : Fin 3 → EuclideanSpace ℝ (Fin 2) → ℝ) (γ μ L : ℝ),
      G.Adj 0 1 ∧ G.Adj 1 2 ∧ ¬ G.Adj 0 2 ∧
      0 < γ ∧ γ < 1 ∧ 0 < μ ∧ μ < L ∧
      IsLowerBounded (TauCeti.finiteSumObj f) ∧
      IsMeanSquaredSmooth L f ∧
      IsPL μ (TauCeti.finiteSumObj f) ∧
      IsMixingMatrix G γ W ∧
      (∃ x y : EuclideanSpace ℝ (Fin 2),
        TauCeti.finiteSumObj f x ≠ TauCeti.finiteSumObj f y) ∧
      f 0 ≠ f 1 := by
  refine ⟨SimpleGraph.pathGraph 3, witnessMatrix, witnessComponents, 1 / 3, 3, 6,
    by rw [SimpleGraph.pathGraph_adj]; decide,
    by rw [SimpleGraph.pathGraph_adj]; decide,
    by rw [SimpleGraph.pathGraph_adj]; decide,
    by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  have hsm_all : ∀ i : Fin 3, IsSmooth 6 (witnessComponents i) := by
    intro i; fin_cases i
    · exact (isSmooth_witnessQuad (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
    · exact (isSmooth_witnessQuad (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
    · exact (isSmooth_witnessQuad (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
  have hms : IsMeanSquaredSmooth 6 witnessComponents :=
    isMeanSquaredSmooth_of_forall_isSmooth (by norm_num) hsm_all
  have havg_eq : ∀ x : EuclideanSpace ℝ (Fin 2),
      TauCeti.finiteSumObj witnessComponents x = (3 / 2 : ℝ) * (x 0) ^ 2 + 2 * (x 1) ^ 2 := by
    intro x; rw [TauCeti.finiteSumObj_def, Fin.sum_univ_three]
    dsimp [witnessComponents, witnessQuad]; ring
  have hmin0 : ∀ x : EuclideanSpace ℝ (Fin 2),
      TauCeti.finiteSumObj witnessComponents 0 ≤ TauCeti.finiteSumObj witnessComponents x := by
    intro x; rw [havg_eq 0, havg_eq x]; simp only [PiLp.zero_apply]
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  have hbdd : IsLowerBounded (TauCeti.finiteSumObj witnessComponents) :=
    isLowerBounded_of_forall_le hmin0
  have hopt0 : optVal (TauCeti.finiteSumObj witnessComponents) = 0 := by
    rw [optVal_eq_of_isMin hmin0, havg_eq 0]; simp
  have hpl : IsPL 3 (TauCeti.finiteSumObj witnessComponents) := by
    refine IsPL.mk (by norm_num) hbdd (differentiable_finiteSumObj hms.differentiable) fun x ↦ ?_
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    have hg0 := (isSmooth_witnessQuad (a := 1) (c := 2) (l := 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
    have hg1 := (isSmooth_witnessQuad (a := 2) (c := 1) (l := -1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
    have hg2 := (isSmooth_witnessQuad (a := 3 / 2) (c := 3) (l := 0)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
    rw [hopt0, sub_zero, havg_eq x, gradient_finiteSumObj hms.differentiable x,
      TauCeti.finiteSumGrad_def, Fin.sum_univ_three]
    change (3 / 2 : ℝ) * (x 0) ^ 2 + 2 * (x 1) ^ 2 ≤
      ‖((3 : ℕ) : ℝ)⁻¹ • (gradient (witnessQuad 1 2 1) x + gradient (witnessQuad 2 1 (-1)) x +
        gradient (witnessQuad (3 / 2) 3 0) x)‖ ^ 2 / (2 * 3)
    rw [hg0, hg1, hg2, PiLp.norm_sq_eq_of_L2]
    simp only [Fin.sum_univ_two, WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply,
      smul_eq_mul, Real.norm_eq_abs, sq_abs, witnessQuadGrad, ↓reduceIte, h10]
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  let e0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun j ↦ if j = 0 then (1 : ℝ) else 0
  have hnonconst : ∃ x y : EuclideanSpace ℝ (Fin 2),
      TauCeti.finiteSumObj witnessComponents x ≠ TauCeti.finiteSumObj witnessComponents y := by
    refine ⟨0, e0, ?_⟩
    rw [havg_eq 0, havg_eq e0]; simp [e0]; norm_num
  have hhet : witnessComponents 0 ≠ witnessComponents 1 := by
    intro h
    have hval := congr_fun h e0
    dsimp [witnessComponents, witnessQuad, e0] at hval
    norm_num at hval
  exact ⟨hbdd, hms, hpl, witnessMatrix_isMixing, hnonconst, hhet⟩

end JointWitness

end Papers.arxiv_2402_02569
