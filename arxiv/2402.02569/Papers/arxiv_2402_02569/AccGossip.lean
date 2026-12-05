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

public import Papers.arxiv_2402_02569.Scaling
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Gradient Descent, FastMix Accelerated Gossip, DGD-GT, and Centralized GD (`arXiv:2402.02569v1`)

This module formalizes Algorithms 1, 2, 3, and 5 together with their convergence analyses from
Section 5, Appendix C.1, Appendix C.3, and Appendix D of `arXiv:2402.02569v1`:

- **Algorithm 1 (`GD`)** & **Algorithm 5 (`Centralized GD`)**:
  gradient descent linear convergence under $L$-smoothness and $\mu$-PL, exact equivalence of
  Centralized GD to `gdIter` on `TauCeti.finiteSumObj f`, and $\epsilon$-suboptimality bounds.
- **Algorithm 2 (`FastMix`) & Lemma C.1**:
  Chebyshev-accelerated gossip preserves the row mean and contracts consensus error by
  $\rho = \sqrt{14}(1 - (1 - 1/\sqrt{2})\sqrt{1 - \lambda_2(\mathbf{W})})^K$, with round count
  `chebyshevRounds` ensuring $\rho^2 \le 1 / (80 n^2)$ and reusable `DFOStep.comm` trace validity.
- **Algorithm 3 (`DGD-GT`) & Theorem 5.1**:
  decentralized gradient descent with gradient tracking and `FastMix`, deterministic Lyapunov
  contraction (Remark C.7), uniform-agent $\epsilon$-suboptimality, explicit `DFOExecution` trace,
  and non-asymptotic communication, time, and LFO complexity bounds.

## Source correspondence & errata

- `main.tex`, lines 452--488, 516--527, 1236--1244, 1545--1584.
- Algorithm 2 (`main.tex:469-472`) loops `k = 0, ..., K` while outputting `Y^K`; computing `Y^K`
  needs `K` matrix multiplications (`k = 0, ..., K - 1`).
- Theorem 5.1 (`main.tex:520-527`, Remark C.7) counts `S^0 = ∇F(X^0)` plus `T` iterations of `1`
  gradient step and `2` `FastMix` calls: `2 K T` comm rounds, `(T + 1) + 2 K T τ` time, and
  `n (T + 1)` LFO calls.
-/

public section

namespace Papers.arxiv_2402_02569

open Filter Topology BigOperators
open scoped RealInnerProductSpace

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

/-! ### Algorithm 1 (`GD`) and Algorithm 5 (`Centralized GD`) -/

section GDAndCGD

variable {n d : ℕ}

/-- Gradient descent iterate sequence
$\mathbf{x}^{t+1} = \mathbf{x}^t - \eta \nabla g(\mathbf{x}^t)$. -/
noncomputable def gdIter (g : EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) : ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => x₀
  | t + 1 => gdIter g η x₀ t - η • gradient g (gdIter g η x₀ t)

@[simp] theorem gdIter_zero (g : EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) : gdIter g η x₀ 0 = x₀ := by rfl

@[simp] theorem gdIter_succ (g : EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    gdIter g η x₀ (t + 1) = gdIter g η x₀ t - η • gradient g (gdIter g η x₀ t) := by rfl

/-- Linear convergence of gradient descent on an $L$-smooth, $\mu$-PL objective: for $L > 0$ and
$0 < \eta \le 1 / L$, $g(\mathbf{x}^t) - g^* \le (1 - \mu\eta)^t (g(\mathbf{x}^0) - g^*)$ for
every $t \in \mathbb{N}$. -/
theorem gdIter_sub_optVal_le {L μ η : ℝ} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hL : 0 < L) (hsmooth : IsSmooth L g) (hpl : IsPL μ g)
    (hη_pos : 0 < η) (hη_le : η ≤ 1 / L) (x₀ : EuclideanSpace ℝ (Fin d)) :
    ∀ t : ℕ, g (gdIter g η x₀ t) - optVal g ≤ (1 - μ * η) ^ t * (g x₀ - optVal g) := by
  have hLη : L * η ≤ 1 := by linarith [(le_div_iff₀ hL).mp hη_le]
  have hdec_step : ∀ x, g (x - η • gradient g x) ≤ g x - η / 2 * ‖gradient g x‖ ^ 2 := fun x ↦ by
    have hdec := smooth_step_decrease hsmooth hη_pos (x := x) (xNext := x - η • gradient g x)
      (v := gradient g x) rfl
    rw [sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero] at hdec
    have hcoeff : 0 ≤ 1 / (2 * η) - L / 2 := by
      rw [sub_nonneg, div_le_div_iff₀ zero_lt_two (by linarith : (0 : ℝ) < 2 * η)]; nlinarith
    linarith [mul_nonneg hcoeff (sq_nonneg ‖x - η • gradient g x - x‖)]
  by_cases hconst : ∃ u v : EuclideanSpace ℝ (Fin d), g u ≠ g v
  · have hnonneg : 0 ≤ 1 - μ * η := by nlinarith [mu_le_of_isSmooth_of_isPL hsmooth hpl hconst]
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      have hstep : g (gdIter g η x₀ (t + 1)) - optVal g ≤
          (1 - μ * η) * (g (gdIter g η x₀ t) - optVal g) := by
        rw [gdIter_succ]
        nlinarith [hdec_step (gdIter g η x₀ t), hpl.two_mul_sub_le_norm_sq (gdIter g η x₀ t)]
      exact hstep.trans <| (mul_le_mul_of_nonneg_left ih hnonneg).trans (by ring_nf; exact le_rfl)
  · push Not at hconst
    have hopt : optVal g = g x₀ := optVal_eq_of_isMin fun y ↦ (hconst y x₀).ge
    intro t; rw [hconst (gdIter g η x₀ t) x₀, hopt, sub_self, mul_zero]

/-- Iteration complexity of gradient descent to reach $\epsilon$-suboptimality: with $\eta = 1 / L$,
$T \ge \lceil \kappa \log((g(\mathbf{x}^0) - g^*) / \epsilon) \rceil$ iterations suffice. -/
theorem gdIter_eps_suboptimal {L μ ε : ℝ} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hL : 0 < L) (hε : 0 < ε) (hsmooth : IsSmooth L g) (hpl : IsPL μ g)
    (x₀ : EuclideanSpace ℝ (Fin d)) {T : ℕ}
    (hT : Nat.ceil (conditionNumber L μ * Real.log ((g x₀ - optVal g) / ε)) ≤ T) :
    IsEpsSuboptimal ε g (gdIter g (1 / L) x₀ T) := by
  rw [isEpsSuboptimal_iff]; refine ⟨hpl.isLowerBounded, ?_⟩
  by_cases hconst : ∃ u v : EuclideanSpace ℝ (Fin d), g u ≠ g v
  · have hμL := mu_le_of_isSmooth_of_isPL hsmooth hpl hconst
    have hη_pos : 0 < 1 / L := one_div_pos.mpr hL
    have hr_le : μ * (1 / L) ≤ 1 := by simpa [div_eq_mul_inv] using (div_le_one hL).mpr hμL
    rw [show conditionNumber L μ = 1 / (μ * (1 / L)) by
      rw [conditionNumber_def]; field_simp [hL.ne', hpl.pos.ne']] at hT
    exact (gdIter_sub_optVal_le hL hsmooth hpl hη_pos le_rfl x₀ T).trans
      (contraction_pow_mul_le (mul_pos hpl.pos hη_pos) hr_le
        (hpl.isLowerBounded.sub_optVal_nonneg x₀) hε hT)
  · push Not at hconst
    have hopt : optVal g = g x₀ := optVal_eq_of_isMin fun y ↦ (hconst y x₀).ge
    rw [hconst (gdIter g (1 / L) x₀ T) x₀, hopt, sub_self]; exact hε.le

/-- Centralized gradient descent server-client iterates
$\tilde{\mathbf{x}}^{t+1} = \tilde{\mathbf{x}}^t - \eta \cdot \frac{1}{n} \sum_{i=1}^n
\nabla f_i(\tilde{\mathbf{x}}^t)$. -/
noncomputable def centralizedGdIter (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) : ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => x₀
  | t + 1 =>
      let x := centralizedGdIter f η x₀ t
      x - η • ((n : ℝ)⁻¹ • ∑ i : Fin n, gradient (f i) x)

@[simp] theorem centralizedGdIter_zero (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) : centralizedGdIter f η x₀ 0 = x₀ := by rfl

@[simp] theorem centralizedGdIter_succ (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    centralizedGdIter f η x₀ (t + 1) = centralizedGdIter f η x₀ t -
      η • ((n : ℝ)⁻¹ • ∑ i : Fin n, gradient (f i) (centralizedGdIter f η x₀ t)) := by rfl

/-- Exact equivalence between `centralizedGdIter` and `gdIter` applied to the finite-sum objective
`TauCeti.finiteSumObj f`. -/
theorem centralizedGdIter_eq_gdIter {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ i : Fin n, Differentiable ℝ (f i)) (η : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    centralizedGdIter f η x₀ t = gdIter (TauCeti.finiteSumObj f) η x₀ t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [centralizedGdIter_succ, gdIter_succ, ih, gradient_finiteSumObj hf,
      TauCeti.finiteSumGrad_def]

/-- Linear convergence of centralized gradient descent under $L$-mean-squared smoothness and the
$\mu$-PL condition. -/
theorem centralizedGdIter_sub_optVal_le {L μ η : ℝ} {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (hL : 0 < L) (hms : IsMeanSquaredSmooth L f) (hpl : IsPL μ (TauCeti.finiteSumObj f))
    (hη_pos : 0 < η) (hη_le : η ≤ 1 / L) (x₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    TauCeti.finiteSumObj f (centralizedGdIter f η x₀ t) - optVal (TauCeti.finiteSumObj f) ≤
      (1 - μ * η) ^ t * (TauCeti.finiteSumObj f x₀ - optVal (TauCeti.finiteSumObj f)) := by
  rw [centralizedGdIter_eq_gdIter hms.differentiable]
  exact gdIter_sub_optVal_le hL (meanSquaredSmooth_imp_smooth hms).1 hpl hη_pos hη_le x₀ t

/-- $\epsilon$-suboptimality bound for centralized gradient descent: with $\eta = 1 / L$ and
$T \ge \lceil \kappa \log((f(\tilde{\mathbf{x}}^0) - f^*) / \epsilon) \rceil$,
`centralizedGdIter` finds an $\epsilon$-suboptimal point using $n T$ LFO calls. -/
theorem centralizedGdIter_eps_suboptimal {L μ ε : ℝ} {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (hL : 0 < L) (hε : 0 < ε) (hms : IsMeanSquaredSmooth L f)
    (hpl : IsPL μ (TauCeti.finiteSumObj f)) (x₀ : EuclideanSpace ℝ (Fin d)) {T : ℕ}
    (hT : Nat.ceil (conditionNumber L μ *
      Real.log ((TauCeti.finiteSumObj f x₀ - optVal (TauCeti.finiteSumObj f)) / ε)) ≤ T) :
    IsEpsSuboptimal ε (TauCeti.finiteSumObj f) (centralizedGdIter f (1 / L) x₀ T) := by
  rw [centralizedGdIter_eq_gdIter hms.differentiable]
  exact gdIter_eps_suboptimal hL hε (meanSquaredSmooth_imp_smooth hms).1 hpl x₀ hT

end GDAndCGD

/-! ### Algorithm 2 (`FastMix`) and Lemma C.1 -/

section FastMix

variable {n d : ℕ}

/-- Chebyshev momentum parameter $\eta_y = 1 / (1 + \sqrt{1 - \lambda_2(\mathbf{W})^2})$ for
accelerated gossip. -/
noncomputable def accGossipEta (W : Matrix (Fin n) (Fin n) ℝ) (hW : W.IsHermitian) : ℝ :=
  1 / (1 + Real.sqrt (1 - (secondEigenvalue W hW) ^ 2))

theorem accGossipEta_def (W : Matrix (Fin n) (Fin n) ℝ) (hW : W.IsHermitian) :
    accGossipEta W hW = 1 / (1 + Real.sqrt (1 - (secondEigenvalue W hW) ^ 2)) := by rfl

private noncomputable def accGossipPair (Y₀ : AgentMatrix n d)
    (W : Matrix (Fin n) (Fin n) ℝ) (hW : W.IsHermitian) :
    ℕ → AgentMatrix n d × AgentMatrix n d
  | 0 => (Y₀, Y₀)
  | k + 1 =>
      let η := accGossipEta W hW; let p := accGossipPair Y₀ W hW k
      ((1 + η) • mixMul W p.1 - η • p.2, p.1)

/-- Chebyshev-accelerated gossip (`FastMix`) producing $\mathbf{Y}^K$ from
$\mathbf{Y}^{-1} = \mathbf{Y}^0$ via
$\mathbf{Y}^{k+1} = (1 + \eta_y)\mathbf{W}\mathbf{Y}^k - \eta_y \mathbf{Y}^{k-1}$. -/
noncomputable def accGossip (Y₀ : AgentMatrix n d) (W : Matrix (Fin n) (Fin n) ℝ)
    (hW : W.IsHermitian) (K : ℕ) : AgentMatrix n d := (accGossipPair Y₀ W hW K).1

@[simp] theorem accGossip_zero (Y₀ : AgentMatrix n d) (W : Matrix (Fin n) (Fin n) ℝ)
    (hW : W.IsHermitian) : accGossip Y₀ W hW 0 = Y₀ := by rfl

theorem accGossip_one (Y₀ : AgentMatrix n d) (W : Matrix (Fin n) (Fin n) ℝ) (hW : W.IsHermitian) :
    accGossip Y₀ W hW 1 = (1 + accGossipEta W hW) • mixMul W Y₀ - accGossipEta W hW • Y₀ := by rfl

theorem accGossip_add_two (Y₀ : AgentMatrix n d) (W : Matrix (Fin n) (Fin n) ℝ)
    (hW : W.IsHermitian) (k : ℕ) :
    accGossip Y₀ W hW (k + 2) = (1 + accGossipEta W hW) • mixMul W (accGossip Y₀ W hW (k + 1)) -
      accGossipEta W hW • accGossip Y₀ W hW k := by rfl

theorem accGossip_add (X Y : AgentMatrix n d) (W : Matrix (Fin n) (Fin n) ℝ)
    (hW : W.IsHermitian) (K : ℕ) :
    accGossip (X + Y) W hW K = accGossip X W hW K + accGossip Y W hW K := by
  suffices h : accGossipPair (X + Y) W hW K = accGossipPair X W hW K + accGossipPair Y W hW K from
    congrArg Prod.fst h
  induction K with
  | zero => rfl
  | succ k ih =>
    refine Prod.ext ?_ (by simp [accGossipPair, ih])
    simp only [accGossipPair, ih, Prod.fst_add, Prod.snd_add, mixMul_add, smul_add]; abel

theorem accGossip_smul (c : ℝ) (X : AgentMatrix n d) (W : Matrix (Fin n) (Fin n) ℝ)
    (hW : W.IsHermitian) (K : ℕ) :
    accGossip (c • X) W hW K = c • accGossip X W hW K := by
  suffices h : accGossipPair (c • X) W hW K = c • accGossipPair X W hW K from congrArg Prod.fst h
  induction K with
  | zero => rfl
  | succ k ih =>
    refine Prod.ext ?_ (by simp [accGossipPair, ih])
    simp only [accGossipPair, ih, Prod.smul_fst, Prod.smul_snd, mixMul_smul, smul_sub, smul_comm c]

theorem accGossip_sub (X Y : AgentMatrix n d) (W : Matrix (Fin n) (Fin n) ℝ)
    (hW : W.IsHermitian) (K : ℕ) :
    accGossip (X - Y) W hW K = accGossip X W hW K - accGossip Y W hW K := by
  rw [sub_eq_add_neg, accGossip_add, ← neg_one_smul ℝ Y, accGossip_smul, neg_one_smul,
    ← sub_eq_add_neg]

theorem accGossip_onesMul {G : SimpleGraph (Fin n)} {γ : ℝ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : IsMixingMatrix G γ W) (x : EuclideanSpace ℝ (Fin d)) (K : ℕ) :
    accGossip (onesMul x) W hW.isHermitian K = onesMul x := by
  suffices h : accGossipPair (onesMul x) W hW.isHermitian K = (onesMul x, onesMul x) from
    congrArg Prod.fst h
  induction K with
  | zero => rfl
  | succ k ih =>
    refine Prod.ext ?_ (by simp [accGossipPair, ih])
    simp only [accGossipPair, ih, hW.mixMul_onesMul, add_smul, one_smul, add_sub_cancel_right]

/-- Chebyshev consensus contraction factor
$\rho = \sqrt{14}\big(1 - (1 - 1/\sqrt{2})\sqrt{1 - \lambda_2(\mathbf{W})}\big)^K$. -/
noncomputable def chebyshevFactor (W : Matrix (Fin n) (Fin n) ℝ) (hW : W.IsHermitian) (K : ℕ) : ℝ :=
  Real.sqrt 14 * (1 - (1 - 1 / Real.sqrt 2) * Real.sqrt (1 - secondEigenvalue W hW)) ^ K

theorem chebyshevFactor_def (W : Matrix (Fin n) (Fin n) ℝ) (hW : W.IsHermitian) (K : ℕ) :
    chebyshevFactor W hW K =
      Real.sqrt 14 * (1 - (1 - 1 / Real.sqrt 2) * Real.sqrt (1 - secondEigenvalue W hW)) ^ K := by
  rfl

theorem chebyshevFactor_nonneg {G : SimpleGraph (Fin n)} {γ : ℝ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : IsMixingMatrix G γ W) (K : ℕ) : 0 ≤ chebyshevFactor W hW.isHermitian K := by
  rw [chebyshevFactor_def]
  have hsq_le : Real.sqrt (1 - secondEigenvalue W hW.isHermitian) ≤ 1 :=
    Real.sqrt_le_one.mpr (by linarith [hW.secondEigenvalue_nonneg])
  have hc_le : 1 - 1 / Real.sqrt 2 ≤ 1 := by linarith [show 0 ≤ 1 / Real.sqrt 2 by positivity]
  exact mul_nonneg (Real.sqrt_nonneg _)
    (pow_nonneg (by linarith [mul_le_mul hc_le hsq_le (Real.sqrt_nonneg _) zero_le_one]) K)

/-- Chebyshev-accelerated gossip preserves the row-average vector
$\bar{\mathbf{y}}^K = \bar{\mathbf{y}}^0$. -/
theorem meanVec_accGossip {G : SimpleGraph (Fin n)} {γ : ℝ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : IsMixingMatrix G γ W) (Y₀ : AgentMatrix n d) (K : ℕ) :
    meanVec (accGossip Y₀ W hW.isHermitian K) = meanVec Y₀ := by
  suffices h : meanVec (accGossipPair Y₀ W hW.isHermitian K).1 = meanVec Y₀ ∧
      meanVec (accGossipPair Y₀ W hW.isHermitian K).2 = meanVec Y₀ from h.1
  induction K with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    refine ⟨?_, ih.1⟩
    change meanVec ((1 + accGossipEta W hW.isHermitian) •
        mixMul W (accGossipPair Y₀ W hW.isHermitian k).1 -
        accGossipEta W hW.isHermitian • (accGossipPair Y₀ W hW.isHermitian k).2) = meanVec Y₀
    rw [meanVec_sub, meanVec_smul, meanVec_smul, hW.meanVec_mixMul, ih.1, ih.2,
      add_smul, one_smul, add_sub_cancel_right]

private noncomputable def chebPolyPair (η lam : ℝ) : ℕ → ℝ × ℝ
  | 0 => (1, 1)
  | k + 1 => let p := chebPolyPair η lam k; ((1 + η) * lam * p.1 - η * p.2, p.1)

private noncomputable def chebPoly (η lam : ℝ) (k : ℕ) : ℝ := (chebPolyPair η lam k).1

private theorem chebPoly_sq_le_four_mul_pow {lam lam₂ : ℝ}
    (hlam0 : 0 ≤ lam) (hlam_le : lam ≤ lam₂) (hlam₂_lt : lam₂ < 1) (K : ℕ) :
    let s := Real.sqrt (1 - lam₂ ^ 2); let η := 1 / (1 + s)
    (chebPoly η lam K) ^ 2 ≤ 4 * η ^ K := by
  intro s η
  have hlam₂0 : 0 ≤ lam₂ := hlam0.trans hlam_le
  have h1m : 0 < 1 - lam₂ ^ 2 := by nlinarith
  have hs0 : 0 < s := Real.sqrt_pos.mpr h1m
  have hs1 : s ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith)
  have h1s : 0 < 1 + s := by linarith
  have hη0 : 0 < η := one_div_pos.mpr h1s
  rcases K with _ | K
  · simp [chebPoly, chebPolyPair]
  · set b : ℝ := (1 + η) * lam / 2
    let Q : ℝ → ℝ → ℝ := fun u v ↦ u ^ 2 - 2 * b * u * v + η * v ^ 2
    have hQ_step : ∀ u v, Q (2 * b * u - η * v) u = η * Q u v := fun u v ↦ by dsimp [Q]; ring
    have hQ_pair : ∀ k, Q (chebPolyPair η lam (k + 1)).1 (chebPolyPair η lam (k + 1)).2 =
        η ^ (k + 1) * ((1 + η) * (1 - lam)) := fun k ↦ by
      induction k with
      | zero =>
        change Q ((1 + η) * lam * 1 - η * 1) 1 = _
        rw [show (1 + η) * lam * 1 - η * 1 = 2 * b * 1 - η * 1 by dsimp [b]; ring, hQ_step]
        dsimp [Q, b]; ring
      | succ m ih =>
        have hstep : (chebPolyPair η lam (m + 2)).1 =
            2 * b * (chebPolyPair η lam (m + 1)).1 - η * (chebPolyPair η lam (m + 1)).2 := by
          change (1 + η) * lam * _ - η * _ = _; dsimp [b]; ring
        change Q (chebPolyPair η lam (m + 2)).1 (chebPolyPair η lam (m + 1)).1 = _
        rw [hstep, hQ_step, ih]; ring
    have hquad_pos : (1 + η) * (1 - lam) * η ≤ 4 * η - (1 + η) ^ 2 * lam ^ 2 := by
      let g : ℝ → ℝ := fun t ↦ 4 * (1 + s) - (2 + s) ^ 2 * t ^ 2 - (2 + s) * (1 - t)
      have hg0 : 0 ≤ g 0 := by dsimp [g]; nlinarith
      have hglam₂ : 0 ≤ g lam₂ := by
        have hsq : lam₂ ^ 2 = 1 - s ^ 2 := by linarith [Real.sq_sqrt h1m.le]
        have hclean : (1 + lam₂) * g lam₂ =
            s ^ 2 * (1 + 3 * s + s ^ 2 + lam₂ * (3 + 4 * s + s ^ 2)) := by
          dsimp [g]
          have : (1 + lam₂) * (4 * (1 + s) - (2 + s) ^ 2 * (1 - s ^ 2) - (2 + s) * (1 - lam₂)) =
              s ^ 2 * (1 + 3 * s + s ^ 2 + lam₂ * (3 + 4 * s + s ^ 2)) +
              (2 + s) * (lam₂ ^ 2 - (1 - s ^ 2)) := by ring
          rw [hsq] at this ⊢; linarith
        nlinarith [show 0 ≤ s ^ 2 * (1 + 3 * s + s ^ 2 + lam₂ * (3 + 4 * s + s ^ 2)) by positivity]
      have hglam : 0 ≤ g lam := by
        rcases eq_or_lt_of_le hlam₂0 with rfl | hlam₂_pos
        · rw [le_antisymm hlam_le hlam0]; exact hg0
        · set θ := lam / lam₂
          have hθ0 : 0 ≤ θ := div_nonneg hlam0 hlam₂_pos.le
          have hθ1 : θ ≤ 1 := (div_le_one hlam₂_pos).mpr hlam_le
          have hconc : g lam = (1 - θ) * g 0 + θ * g lam₂ +
              (2 + s) ^ 2 * θ * (1 - θ) * lam₂ ^ 2 := by
            rw [← div_mul_cancel₀ lam hlam₂_pos.ne']; dsimp [g, θ]; ring
          linarith [mul_nonneg (by linarith : 0 ≤ 1 - θ) hg0, mul_nonneg hθ0 hglam₂,
            mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg (2 + s)) hθ0) (by linarith : 0 ≤ 1 - θ))
              (sq_nonneg lam₂)]
      have hscale : (4 * η - (1 + η) ^ 2 * lam ^ 2) - (1 + η) * (1 - lam) * η =
          g lam / (1 + s) ^ 2 := by dsimp [g, η]; field_simp [h1s.ne']; ring
      linarith [div_nonneg hglam (sq_nonneg (1 + s))]
    have hcoeff_pos : 0 < 4 * η - (1 + η) ^ 2 * lam ^ 2 := by
      have : 0 < 1 - lam := by linarith
      linarith [show 0 < (1 + η) * (1 - lam) * η by positivity]
    have hmain : 4 * η * (η ^ (K + 1) * ((1 + η) * (1 - lam))) =
        (2 * η * (chebPolyPair η lam (K + 1)).2 - 2 * b * (chebPolyPair η lam (K + 1)).1) ^ 2 +
          (4 * η - (1 + η) ^ 2 * lam ^ 2) * (chebPolyPair η lam (K + 1)).1 ^ 2 := by
      rw [← hQ_pair K]; dsimp [Q, b]; ring
    have hle1 : (4 * η - (1 + η) ^ 2 * lam ^ 2) * (chebPoly η lam (K + 1)) ^ 2 ≤
        4 * η * (η ^ (K + 1) * ((1 + η) * (1 - lam))) := by
      change (4 * η - (1 + η) ^ 2 * lam ^ 2) * (chebPolyPair η lam (K + 1)).1 ^ 2 ≤ _
      nlinarith [sq_nonneg (2 * η * (chebPolyPair η lam (K + 1)).2 -
        2 * b * (chebPolyPair η lam (K + 1)).1)]
    have hle2 := mul_le_mul_of_nonneg_left hquad_pos
      (mul_nonneg zero_le_four (pow_nonneg hη0.le (K + 1)))
    exact le_of_mul_le_mul_left (by linarith) hcoeff_pos

private theorem chebPoly_sq_le_chebyshevFactor_sq {G : SimpleGraph (Fin n)} {γ : ℝ}
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsMixingMatrix G γ W) {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam_le : lam ≤ secondEigenvalue W hW.isHermitian) (K : ℕ) :
    (chebPoly (accGossipEta W hW.isHermitian) lam K) ^ 2 ≤
      (chebyshevFactor W hW.isHermitian K) ^ 2 := by
  set lam₂ := secondEigenvalue W hW.isHermitian
  have hlam₂0 := hW.secondEigenvalue_nonneg; have hlam₂1 := hW.secondEigenvalue_lt_one
  have hbound4 := chebPoly_sq_le_four_mul_pow hlam0 hlam_le hlam₂1 K
  set u := Real.sqrt (1 - lam₂); set c := 1 - 1 / Real.sqrt 2
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have hu1 : u ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
  have hη_le_u : accGossipEta W hW.isHermitian ≤ 1 / (1 + u) := by
    rw [accGossipEta_def]
    exact one_div_le_one_div_of_le (by linarith)
      (add_le_add_right (Real.sqrt_le_sqrt (by nlinarith)) 1)
  have hη0 : 0 ≤ accGossipEta W hW.isHermitian := by rw [accGossipEta_def]; positivity
  have hsec : 1 / (1 + u) ≤ (1 - c * u) ^ 2 := by
    rw [div_le_iff₀ (by linarith)]
    have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have h2s_gt : (5 : ℝ) / 2 < 2 * Real.sqrt 2 := by
      have : ((5 : ℝ) / 2) ^ 2 < (2 * Real.sqrt 2) ^ 2 := by rw [mul_pow, hsq2]; norm_num
      nlinarith
    have hc_val : 1 - 2 * c - c ^ 2 = 2 * Real.sqrt 2 - 5 / 2 := by
      dsimp [c]; field_simp [h2pos.ne']; nlinarith [hsq2]
    have hc2_eq : 2 * c ^ 2 - 4 * c + 1 = 0 := by
      dsimp [c]; field_simp [h2pos.ne']; nlinarith [hsq2]
    have hfactor : (1 - c * u) ^ 2 * (1 + u) - 1 = u * (1 - u) * ((1 - 2 * c) - c ^ 2 * u) := by
      linear_combination u ^ 2 * hc2_eq
    linarith [mul_nonneg (mul_nonneg hu0 (by linarith : 0 ≤ 1 - u))
      (by nlinarith [sq_nonneg c] : 0 ≤ (1 - 2 * c) - c ^ 2 * u)]
  have hpow := pow_le_pow_left₀ hη0 (hη_le_u.trans hsec) K
  rw [chebyshevFactor_def, mul_pow, Real.sq_sqrt (by norm_num), ← pow_mul, mul_comm K 2, pow_mul]
  exact hbound4.trans ((by nlinarith [pow_nonneg hη0 K] :
    4 * (accGossipEta W hW.isHermitian) ^ K ≤ 14 * (accGossipEta W hW.isHermitian) ^ K).trans
    (mul_le_mul_of_nonneg_left hpow (by norm_num)))

private theorem inner_mulVec_symm {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.IsHermitian)
    (u v : EuclideanSpace ℝ (Fin n)) :
    ⟪u, WithLp.toLp 2 (W.mulVec v.ofLp)⟫ = ⟪WithLp.toLp 2 (W.mulVec u.ofLp), v⟫ := by
  have hsym : W.IsSymm := by simpa [Matrix.IsHermitian, Matrix.IsSymm] using hW
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.mulVec, dotProduct,
    Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rw [show W k i = W i k by simpa [Matrix.transpose_apply] using congr_fun (congr_fun hsym i) k]
  ring

private theorem accGossip_col_eq_chebPoly (Z : AgentMatrix n d)
    (W : Matrix (Fin n) (Fin n) ℝ) (hW : W.IsHermitian) (r : Fin d) (j : Fin n) (K : ℕ) :
    let v := hW.eigenvectorBasis j
    let z : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦ Z.ofLp i r
    let yK : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦ (accGossip Z W hW K).ofLp i r
    ⟪v, yK⟫ = chebPoly (accGossipEta W hW) (hW.eigenvalues j) K * ⟪v, z⟫ := by
  intro v z
  let col : AgentMatrix n d → EuclideanSpace ℝ (Fin n) :=
    fun M ↦ WithLp.toLp 2 fun i ↦ M.ofLp i r
  have hcol_mix : ∀ M, ⟪v, col (mixMul W M)⟫ = hW.eigenvalues j * ⟪v, col M⟫ := fun M ↦ by
    rw [show col (mixMul W M) = WithLp.toLp 2 (W.mulVec (col M).ofLp) by
        ext i; simp [col, Matrix.mulVec, dotProduct],
      inner_mulVec_symm hW, hW.mulVec_eigenvectorBasis j,
      show WithLp.toLp 2 (hW.eigenvalues j • v.ofLp) = hW.eigenvalues j • v by ext i; rfl,
      real_inner_smul_left]
  suffices h : ⟪v, col (accGossipPair Z W hW K).1⟫ =
        (chebPolyPair (accGossipEta W hW) (hW.eigenvalues j) K).1 * ⟪v, z⟫ ∧
      ⟪v, col (accGossipPair Z W hW K).2⟫ =
        (chebPolyPair (accGossipEta W hW) (hW.eigenvalues j) K).2 * ⟪v, z⟫ from h.1
  induction K with
  | zero => simp [accGossipPair, chebPolyPair, col, z]
  | succ k ih =>
    refine ⟨?_, ih.1⟩
    rw [show col (accGossipPair Z W hW (k + 1)).1 =
        (1 + accGossipEta W hW) • col (mixMul W (accGossipPair Z W hW k).1) -
          accGossipEta W hW • col (accGossipPair Z W hW k).2 by ext i; rfl,
      inner_sub_right, real_inner_smul_right, real_inner_smul_right, hcol_mix, ih.1, ih.2]
    change _ = ((1 + accGossipEta W hW) * hW.eigenvalues j * _ - accGossipEta W hW * _) * ⟪v, z⟫
    ring

private theorem eig_le_second_or_inner_eq_zero {G : SimpleGraph (Fin n)} {γ : ℝ}
    {W : Matrix (Fin n) (Fin n) ℝ} (hn : 1 < n) (hW : IsMixingMatrix G γ W)
    (z : EuclideanSpace ℝ (Fin n)) (hz : ∑ i : Fin n, z i = 0) (j : Fin n) :
    hW.isHermitian.eigenvalues j ≤ secondEigenvalue W hW.isHermitian ∨
      ⟪hW.isHermitian.eigenvectorBasis j, z⟫ = 0 := by
  by_cases hle : hW.isHermitian.eigenvalues j ≤ secondEigenvalue W hW.isHermitian
  · exact Or.inl hle
  · right; push Not at hle
    let ones : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
    have hinner_ones_z : ⟪ones, z⟫ = 0 := by
      simpa [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, ones] using hz
    have hother_le : ∀ m : Fin n, m ≠ j →
        hW.isHermitian.eigenvalues m ≤ secondEigenvalue W hW.isHermitian := fun m hmj ↦ by
      let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
      have heig : ∀ k, hW.isHermitian.eigenvalues k = hW.isHermitian.eigenvalues₀ (e.symm k) :=
        fun k ↦ by simpa [e] using hW.isHermitian.eigenvalues_apply_equivOfCardEq (e.symm k)
      have hne_val : (e.symm m).val ≠ (e.symm j).val := fun h ↦ hmj (e.symm.injective (Fin.ext h))
      have hj0 : (e.symm j).val = 0 := by
        by_contra hnz
        have h1 : (⟨1, by simpa using hn⟩ : Fin (Fintype.card (Fin n))) ≤ e.symm j := by
          change 1 ≤ (e.symm j).val; omega
        rw [secondEigenvalue_of_one_lt hn, heig j] at hle
        linarith [hW.isHermitian.eigenvalues₀_antitone h1]
      rw [heig m, secondEigenvalue_of_one_lt hn]
      exact hW.isHermitian.eigenvalues₀_antitone
        (show (⟨1, by simpa using hn⟩ : Fin (Fintype.card (Fin n))) ≤ e.symm m by
          change 1 ≤ (e.symm m).val; omega)
    have hinner_other : ∀ m : Fin n, m ≠ j →
        ⟪hW.isHermitian.eigenvectorBasis m, ones⟫ = 0 := fun m hmj ↦ by
      have hm_lt : hW.isHermitian.eigenvalues m < 1 :=
        (hother_le m hmj).trans_lt hW.secondEigenvalue_lt_one
      have h1 := (inner_mulVec_symm hW.isHermitian (hW.isHermitian.eigenvectorBasis m) ones).symm
      rw [hW.isHermitian.mulVec_eigenvectorBasis m,
        show WithLp.toLp 2 (W.mulVec ones.ofLp) = ones by
          ext i; simpa [ones] using congr_fun hW.mulVec_ones i,
        show WithLp.toLp 2 (hW.isHermitian.eigenvalues m •
          (hW.isHermitian.eigenvectorBasis m).ofLp) =
          hW.isHermitian.eigenvalues m • hW.isHermitian.eigenvectorBasis m by ext i; rfl,
        real_inner_smul_left] at h1
      exact (mul_eq_zero.mp (show (1 - hW.isHermitian.eigenvalues m) *
        ⟪hW.isHermitian.eigenvectorBasis m, ones⟫ = 0 by linarith)).resolve_left (by linarith)
    have hones_eq : ones =
        ⟪hW.isHermitian.eigenvectorBasis j, ones⟫ • hW.isHermitian.eigenvectorBasis j := by
      conv_lhs => rw [← hW.isHermitian.eigenvectorBasis.sum_repr' ones]
      exact Finset.sum_eq_single j (fun m _ hmj ↦ by rw [hinner_other m hmj, zero_smul])
        (fun hj ↦ absurd (Finset.mem_univ j) hj)
    have hcoeff_ne : ⟪hW.isHermitian.eigenvectorBasis j, ones⟫ ≠ 0 := fun h0 ↦ by
      rw [h0, zero_smul] at hones_eq
      have h00 := congr_fun (congr_arg WithLp.ofLp hones_eq) ⟨0, by omega⟩; simp [ones] at h00
    rw [hones_eq, real_inner_smul_left] at hinner_ones_z
    exact (mul_eq_zero.mp hinner_ones_z).resolve_left hcoeff_ne

/-- Chebyshev-accelerated gossip contracts the consensus error:
$\|\mathbf{Y}^K - \mathbf{1}\bar{\mathbf{y}}^0\| \le \rho \|\mathbf{Y}^0 -
\mathbf{1}\bar{\mathbf{y}}^0\|$. -/
theorem norm_accGossip_sub_onesMul_le {G : SimpleGraph (Fin n)} {γ : ℝ}
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsMixingMatrix G γ W) (Y₀ : AgentMatrix n d) (K : ℕ) :
    ‖accGossip Y₀ W hW.isHermitian K - onesMul (meanVec Y₀)‖ ≤
      chebyshevFactor W hW.isHermitian K * ‖Y₀ - onesMul (meanVec Y₀)‖ := by
  by_cases hn : 1 < n
  · set Z := Y₀ - onesMul (meanVec Y₀)
    rw [show accGossip Y₀ W hW.isHermitian K - onesMul (meanVec Y₀) =
        accGossip Z W hW.isHermitian K by rw [accGossip_sub, accGossip_onesMul hW]]
    have hsumZ : ∀ r : Fin d, ∑ i : Fin n, Z.ofLp i r = 0 := fun r ↦ by
      have hr : (meanVec Z) r = 0 := by rw [meanVec_sub, meanVec_onesMul (by omega), sub_self]; rfl
      rw [meanVec_def] at hr
      exact (mul_eq_zero.mp (by simpa [PiLp.smul_apply, smul_eq_mul] using hr)).resolve_left
        (inv_ne_zero (Nat.cast_ne_zero.mpr (by omega)))
    have hcol_sq : ∀ r : Fin d, ∑ i : Fin n, ((accGossip Z W hW.isHermitian K).ofLp i r) ^ 2 ≤
        (chebyshevFactor W hW.isHermitian K) ^ 2 * ∑ i : Fin n, (Z.ofLp i r) ^ 2 := fun r ↦ by
      set z : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦ Z.ofLp i r
      set yK : EuclideanSpace ℝ (Fin n) :=
        WithLp.toLp 2 fun i ↦ (accGossip Z W hW.isHermitian K).ofLp i r
      have hparseval : ∀ v : EuclideanSpace ℝ (Fin n),
          ‖v‖ ^ 2 = ∑ j : Fin n, ⟪hW.isHermitian.eigenvectorBasis j, v⟫ ^ 2 := fun v ↦ by
        simpa [Real.norm_eq_abs, sq_abs] using
          (hW.isHermitian.eigenvectorBasis.sum_sq_inner_right v).symm
      rw [show ∑ i : Fin n, ((accGossip Z W hW.isHermitian K).ofLp i r) ^ 2 = ‖yK‖ ^ 2 by
            simp [yK, PiLp.norm_sq_eq_of_L2],
        show ∑ i : Fin n, (Z.ofLp i r) ^ 2 = ‖z‖ ^ 2 by simp [z, PiLp.norm_sq_eq_of_L2],
        hparseval yK, hparseval z, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [accGossip_col_eq_chebPoly Z W hW.isHermitian r j K, mul_pow]
      rcases eig_le_second_or_inner_eq_zero hn hW z (hsumZ r) j with hle | h0
      · exact mul_le_mul_of_nonneg_right
          (chebPoly_sq_le_chebyshevFactor_sq hW (hW.eigenvalues_nonneg j) hle K) (sq_nonneg _)
      · change _ * ⟪hW.isHermitian.eigenvectorBasis j, z⟫ ^ 2 ≤ _; simp [h0]
    have hnorm_sq : ‖accGossip Z W hW.isHermitian K‖ ^ 2 ≤
        (chebyshevFactor W hW.isHermitian K * ‖Z‖) ^ 2 := by
      have hrow_col : ∀ M : AgentMatrix n d,
          ‖M‖ ^ 2 = ∑ r : Fin d, ∑ i : Fin n, (M.ofLp i r) ^ 2 := fun M ↦ by
        rw [norm_agentMatrix_sq]; simp_rw [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]
        exact Finset.sum_comm
      rw [mul_pow, hrow_col (accGossip Z W hW.isHermitian K), hrow_col Z, Finset.mul_sum]
      exact Finset.sum_le_sum fun r _ ↦ hcol_sq r
    exact (sq_le_sq₀ (norm_nonneg _)
      (mul_nonneg (chebyshevFactor_nonneg hW K) (norm_nonneg _))).mp hnorm_sq
  · have hZ0 : Y₀ - onesMul (meanVec Y₀) = 0 := by
      ext i r; have hn_eq : n = 1 := by have hi := i.isLt; omega
      subst hn_eq; have hi0 : i = 0 := Subsingleton.elim i 0; subst hi0; simp [meanVec_def]
    have hacc0 : accGossip Y₀ W hW.isHermitian K - onesMul (meanVec Y₀) = 0 := by
      rw [← accGossip_onesMul hW (meanVec Y₀) K, ← accGossip_sub, hZ0]
      simpa using accGossip_smul (0 : ℝ) (0 : AgentMatrix n d) W hW.isHermitian K
    rw [hacc0, hZ0, norm_zero, mul_zero]

/-- Chebyshev-accelerated gossip (`accGossip`) preserves the row average and contracts the
consensus error by `chebyshevFactor`. -/
theorem accGossip_contraction {G : SimpleGraph (Fin n)} {γ : ℝ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : IsMixingMatrix G γ W) (Y₀ : AgentMatrix n d) (K : ℕ) :
    meanVec (accGossip Y₀ W hW.isHermitian K) = meanVec Y₀ ∧
      ‖accGossip Y₀ W hW.isHermitian K - onesMul (meanVec Y₀)‖ ≤
        chebyshevFactor W hW.isHermitian K * ‖Y₀ - onesMul (meanVec Y₀)‖ :=
  ⟨meanVec_accGossip hW Y₀ K, norm_accGossip_sub_onesMul_le hW Y₀ K⟩

/-- Number of Chebyshev-accelerated gossip communication rounds
$K = \lceil \sqrt{2}(4 + \log n) / ((\sqrt{2} - 1)\sqrt{\gamma}) \rceil$. -/
noncomputable def chebyshevRounds (n : ℕ) (γ : ℝ) : ℕ :=
  Nat.ceil (Real.sqrt 2 * (4 + Real.log n) / ((Real.sqrt 2 - 1) * Real.sqrt γ))

theorem chebyshevRounds_def (n : ℕ) (γ : ℝ) :
    chebyshevRounds n γ =
      Nat.ceil (Real.sqrt 2 * (4 + Real.log n) / ((Real.sqrt 2 - 1) * Real.sqrt γ)) := by rfl

/-- For $n \ge 1$ and $K \ge \mathrm{chebyshevRounds}(n, \gamma)$, the squared Chebyshev-gossip
contraction factor satisfies $\rho^2 \le 1 / (80 n^2)$. -/
theorem chebyshevFactor_sq_le {G : SimpleGraph (Fin n)} {γ : ℝ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hn : 1 ≤ n) (hW : IsMixingMatrix G γ W) {K : ℕ} (hK : chebyshevRounds n γ ≤ K) :
    (chebyshevFactor W hW.isHermitian K) ^ 2 ≤ 1 / (80 * (n : ℝ) ^ 2) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have h2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have h2gt : (1 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt zero_le_one]; norm_num
  have hgap : γ ≤ 1 - secondEigenvalue W hW.isHermitian := by
    simpa [spectralGap_def] using hW.gap_ge
  have hγpos : 0 < Real.sqrt γ := Real.sqrt_pos.mpr hW.gamma_pos
  set x := (1 - 1 / Real.sqrt 2) * Real.sqrt (1 - secondEigenvalue W hW.isHermitian)
  have hx_ge : (Real.sqrt 2 - 1) * Real.sqrt γ / Real.sqrt 2 ≤ x := by
    dsimp [x]
    rw [show 1 - 1 / Real.sqrt 2 = (Real.sqrt 2 - 1) / Real.sqrt 2 by field_simp [h2pos.ne'],
      show (Real.sqrt 2 - 1) * Real.sqrt γ / Real.sqrt 2 =
        (Real.sqrt 2 - 1) / Real.sqrt 2 * Real.sqrt γ by ring]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hgap) (div_nonneg (by linarith) h2pos.le)
  have hKx : 4 + Real.log n ≤ (K : ℝ) * x := by
    have hden : 0 < (Real.sqrt 2 - 1) * Real.sqrt γ := mul_pos (by linarith) hγpos
    have hmul := mul_le_mul_of_nonneg_right ((Nat.le_ceil _).trans (Nat.cast_le.mpr hK))
      (div_nonneg hden.le h2pos.le)
    have hsimp : Real.sqrt 2 * (4 + Real.log n) / ((Real.sqrt 2 - 1) * Real.sqrt γ) *
        ((Real.sqrt 2 - 1) * Real.sqrt γ / Real.sqrt 2) = 4 + Real.log n := by
      field_simp [h2pos.ne', hden.ne']
    exact (by linarith : 4 + Real.log n ≤
      (K : ℝ) * ((Real.sqrt 2 - 1) * Real.sqrt γ / Real.sqrt 2)).trans
      (mul_le_mul_of_nonneg_left hx_ge (Nat.cast_nonneg K))
  have h1mx : 0 ≤ 1 - x := by
    have h1 : Real.sqrt (1 - secondEigenvalue W hW.isHermitian) ≤ 1 :=
      Real.sqrt_le_one.mpr (by linarith [hW.secondEigenvalue_nonneg])
    have hc : 1 - 1 / Real.sqrt 2 ≤ 1 := by linarith [show 0 ≤ 1 / Real.sqrt 2 by positivity]
    linarith [mul_le_mul hc h1 (Real.sqrt_nonneg _) zero_le_one]
  have hpow : (1 - x) ^ K ≤ Real.exp (-(4 + Real.log n)) := by
    calc (1 - x) ^ K ≤ (Real.exp (-x)) ^ K :=
          pow_le_pow_left₀ h1mx (by linarith [Real.add_one_le_exp (-x)]) K
      _ = Real.exp (-((K : ℝ) * x)) := by rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ Real.exp (-(4 + Real.log n)) := Real.exp_le_exp.mpr (neg_le_neg hKx)
  have hexp8 : (1120 : ℝ) ≤ Real.exp 8 := by
    have hpow8 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 27 / 10)
      (by linarith [Real.exp_one_gt_d9] : (27 : ℝ) / 10 ≤ Real.exp 1) 8
    rw [← Real.exp_nat_mul, show (8 : ℕ) * (1 : ℝ) = 8 by norm_num] at hpow8
    exact (by norm_num : (1120 : ℝ) ≤ ((27 : ℝ) / 10) ^ 8).trans hpow8
  rw [chebyshevFactor_def, mul_pow, Real.sq_sqrt (by norm_num)]
  have hexp_simp : (Real.exp (-(4 + Real.log n))) ^ 2 = (Real.exp 8)⁻¹ / (n : ℝ) ^ 2 := by
    rw [← Real.exp_nat_mul,
      show (2 : ℕ) * (-(4 + Real.log n)) = (-8 : ℝ) + (-((2 : ℕ) * Real.log n)) by push_cast; ring,
      Real.exp_add, Real.exp_neg, Real.exp_neg, Real.exp_nat_mul, Real.exp_log hn0, div_eq_mul_inv]
  calc 14 * ((1 - x) ^ K) ^ 2 ≤ 14 * ((Real.exp 8)⁻¹ / (n : ℝ) ^ 2) := by
        rw [← hexp_simp]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (pow_nonneg h1mx K) hpow 2) (by norm_num)
    _ ≤ 1 / (80 * (n : ℝ) ^ 2) := by
        rw [div_eq_mul_inv, ← mul_assoc, one_div, mul_inv]
        exact mul_le_mul_of_nonneg_right
          (by rw [← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos 8)]; nlinarith)
          (inv_nonneg.mpr (sq_nonneg _))

/-! ### Reusable DFO communication-trace validity for `accGossip` -/

/-- One gossip communication step `mixMul W Y` stays inside the single-round neighbor-span
submodule for every mixing matrix `W` over graph `G`. -/
theorem mixMul_mem_commSpan {G : SimpleGraph (Fin n)} {γ : ℝ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : IsMixingMatrix G γ W) {M : Fin n → Submodule ℝ (EuclideanSpace ℝ (Fin d))}
    {Y : AgentMatrix n d} (hY : ∀ i : Fin n, Y.ofLp i ∈ M i) (i : Fin n) :
    (mixMul W Y).ofLp i ∈
      Submodule.span ℝ (⋃ (j : Fin n) (_ : G.Adj i j ∨ j = i), (M j : Set _)) := by
  rw [mixMul_ofLp]; refine Submodule.sum_mem _ fun j _ ↦ ?_
  by_cases hadj : G.Adj i j ∨ i = j
  · exact Submodule.smul_mem _ _ (Submodule.subset_span
      (Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨hadj.imp_right Eq.symm, hY j⟩⟩))
  · rw [hW.entry_eq_zero_of_not i j hadj, zero_smul]; exact Submodule.zero_mem _

/-- Memory evolution under `k` consecutive `DFOStep.comm` rounds starting from `M₀`. -/
noncomputable def commMemory (G : SimpleGraph (Fin n))
    (M₀ : Fin n → Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
    ℕ → Fin n → Submodule ℝ (EuclideanSpace ℝ (Fin d))
  | 0 => M₀
  | k + 1 => fun i ↦
      Submodule.span ℝ (⋃ (j : Fin n) (_ : G.Adj i j ∨ j = i), (commMemory G M₀ k j : Set _))

theorem commMemory_mono (G : SimpleGraph (Fin n))
    (M₀ : Fin n → Submodule ℝ (EuclideanSpace ℝ (Fin d))) (k : ℕ) (i : Fin n) :
    commMemory G M₀ k i ≤ commMemory G M₀ (k + 1) i := fun _ hx ↦
  Submodule.subset_span (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨Or.inr rfl, hx⟩⟩)

theorem accGossip_mem_commMemory {G : SimpleGraph (Fin n)} {γ : ℝ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : IsMixingMatrix G γ W) {M₀ : Fin n → Submodule ℝ (EuclideanSpace ℝ (Fin d))}
    {Y₀ : AgentMatrix n d} (hY₀ : ∀ i : Fin n, Y₀.ofLp i ∈ M₀ i) (K : ℕ) :
    ∀ i : Fin n, (accGossip Y₀ W hW.isHermitian K).ofLp i ∈ commMemory G M₀ K i := by
  suffices h :
      (∀ i, (accGossipPair Y₀ W hW.isHermitian K).1.ofLp i ∈ commMemory G M₀ K i) ∧
      (∀ i, (accGossipPair Y₀ W hW.isHermitian K).2.ofLp i ∈ commMemory G M₀ K i) from h.1
  induction K with | zero => exact ⟨hY₀, hY₀⟩ | succ k ih =>
    refine ⟨fun i ↦ Submodule.sub_mem _ (Submodule.smul_mem _ _ (mixMul_mem_commSpan hW ih.1 i))
      (Submodule.smul_mem _ _ (commMemory_mono G M₀ k i (ih.2 i))),
      fun i ↦ commMemory_mono G M₀ k i (ih.1 i)⟩

/-- Reusable DFO validity for `accGossip`: `K` rounds of `DFOStep.comm` yield a valid
`ValidDFOMemory` sequence whose terminal memory contains both `M₀ i` and
`(accGossip Y₀ W hW.isHermitian K).ofLp i`. -/
theorem accGossip_dfo_valid {G : SimpleGraph (Fin n)} {γ : ℝ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : IsMixingMatrix G γ W) (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (M₀ : Fin n → Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    {Y₀ : AgentMatrix n d} (hY₀ : ∀ i : Fin n, Y₀.ofLp i ∈ M₀ i) (K : ℕ) :
    let steps : List (DFOStep n d) := List.replicate K DFOStep.comm
    let mem : Fin (steps.length + 1) → Fin n → Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
      fun r i ↦ commMemory G M₀ r.val i
    ValidDFOMemory G f steps mem ∧
      (∀ i : Fin n, M₀ i ≤ mem (Fin.last steps.length) i) ∧
      (∀ i : Fin n, (accGossip Y₀ W hW.isHermitian K).ofLp i ∈ mem (Fin.last steps.length) i) := by
  intro steps mem; have hlen : steps.length = K := List.length_replicate
  refine ⟨?_, fun i ↦ ?_, fun i ↦ by simpa [mem, hlen] using accGossip_mem_commMemory hW hY₀ K i⟩
  · rw [validDFOMemory_def]; intro r hr
    rw [show steps[r] = DFOStep.comm by simp [steps]]; intro i; exact le_rfl
  · have hmono : ∀ m : ℕ, M₀ i ≤ commMemory G M₀ m i := fun m ↦ by
      induction m with | zero => exact le_rfl | succ m ihm => exact ihm.trans (commMemory_mono ..)
    simpa [mem] using hmono steps.length

end FastMix

/-! ### Algorithm 3 (`DGD-GT`) and Theorem 5.1 -/

section DgdGt

variable {n d : ℕ}

section DgdGtStateDefs

variable (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
  (hW : W.IsHermitian) (η : ℝ) (K : ℕ) (x₀ : EuclideanSpace ℝ (Fin d))

/-- State sequence $(\mathbf{X}^t, \mathbf{S}^t)$ of decentralized gradient descent with gradient
tracking and Chebyshev-accelerated gossip (`DGD-GT`). -/
noncomputable def dgdGtState : ℕ → AgentMatrix n d × AgentMatrix n d
  | 0 => (onesMul x₀, aggGrad f (onesMul x₀))
  | t + 1 =>
      let p := dgdGtState t; let X' := accGossip (p.1 - η • p.2) W hW K
      (X', accGossip (p.2 + aggGrad f X' - aggGrad f p.1) W hW K)

@[simp] theorem dgdGtState_zero :
    dgdGtState f W hW η K x₀ 0 = (onesMul x₀, aggGrad f (onesMul x₀)) := by rfl

theorem dgdGtState_succ (t : ℕ) :
    dgdGtState f W hW η K x₀ (t + 1) =
      let p := dgdGtState f W hW η K x₀ t; let X' := accGossip (p.1 - η • p.2) W hW K
      (X', accGossip (p.2 + aggGrad f X' - aggGrad f p.1) W hW K) := by rfl

/-- Consensus error potential $C^t = \|\mathbf{X}^t - \mathbf{1}\bar{\mathbf{x}}^t\|^2 +
\eta^2 \|\mathbf{S}^t - \mathbf{1}\bar{\mathbf{s}}^t\|^2$ for `DGD-GT`. -/
noncomputable def dgdGtConsensus (t : ℕ) : ℝ :=
  let p := dgdGtState f W hW η K x₀ t
  ‖p.1 - onesMul (meanVec p.1)‖ ^ 2 + η ^ 2 * ‖p.2 - onesMul (meanVec p.2)‖ ^ 2

end DgdGtStateDefs

/-- Gradient-tracking mean invariant for `DGD-GT`: $\bar{\mathbf{s}}^t =
\frac{1}{n}\sum_{i=1}^n \nabla f_i(\mathbf{x}^t(i))$ for every $t \in \mathbb{N}$. -/
theorem dgdGt_meanVec_S {G : SimpleGraph (Fin n)} {γ : ℝ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : IsMixingMatrix G γ W) (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ) (K : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    meanVec (dgdGtState f W hW.isHermitian η K x₀ t).2 =
      meanVec (aggGrad f (dgdGtState f W hW.isHermitian η K x₀ t).1) := by
  induction t with | zero => rfl | succ t ih =>
    rw [dgdGtState_succ]; dsimp only
    rw [meanVec_accGossip hW, meanVec_sub, meanVec_add, ih, add_sub_cancel_left]

/-- Mean iterate update for `DGD-GT`: $\bar{\mathbf{x}}^{t+1} = \bar{\mathbf{x}}^t - \eta
\bar{\mathbf{s}}^t$. -/
theorem dgdGt_meanVec_X_succ {G : SimpleGraph (Fin n)} {γ : ℝ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : IsMixingMatrix G γ W) (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ) (K : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    meanVec (dgdGtState f W hW.isHermitian η K x₀ (t + 1)).1 =
      meanVec (dgdGtState f W hW.isHermitian η K x₀ t).1 -
        η • meanVec (dgdGtState f W hW.isHermitian η K x₀ t).2 := by
  rw [dgdGtState_succ]; dsimp only; rw [meanVec_accGossip hW, meanVec_sub, meanVec_smul]

/-- Deterministic Lyapunov potential $\Phi_{\mathrm{DGD}}^t = (f(\bar{\mathbf{x}}^t) - f^*) +
L C^t$ for `DGD-GT`. -/
noncomputable def dgdGtLyapunov (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (hW : W.IsHermitian) (L η : ℝ) (K : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) : ℝ :=
  let p := dgdGtState f W hW η K x₀ t
  (TauCeti.finiteSumObj f (meanVec p.1) - optVal (TauCeti.finiteSumObj f)) +
    L * dgdGtConsensus f W hW η K x₀ t

private theorem norm_add_sq_le_two {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b : E) : ‖a + b‖ ^ 2 ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  linarith [norm_add_sq_real a b, norm_sub_sq_real a b, sq_nonneg ‖a - b‖]

private theorem norm_add_add_sq_le_three {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (a b c : E) :
    ‖a + b + c‖ ^ 2 ≤ 3 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2) := by
  have h4 := norm_add_sq_real (a + b) c; rw [inner_add_left] at h4
  linarith [norm_sub_sq_real a b, norm_sub_sq_real b c, norm_sub_sq_real a c,
    norm_add_sq_real a b, sq_nonneg ‖a - b‖, sq_nonneg ‖b - c‖, sq_nonneg ‖a - c‖]

private theorem sum_grad_sub_mean_sq_le {L : ℝ} {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (hn : 1 ≤ n) (hms : IsMeanSquaredSmooth L f) (X : AgentMatrix n d) :
    ∑ i : Fin n, ‖gradient (f i) (X.ofLp i) - gradient (f i) (meanVec X)‖ ^ 2 ≤
      (n : ℝ) * L ^ 2 * ‖X - onesMul (meanVec X)‖ ^ 2 := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hfi := (meanSquaredSmooth_imp_smooth hms).2
  rw [norm_agentMatrix_sq, Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
  have hi := pow_le_pow_left₀ (norm_nonneg _) ((hfi i).lipschitz (X.ofLp i) (meanVec X)) 2
  rw [mul_pow, mul_pow, Real.sq_sqrt hn0.le] at hi
  simpa [WithLp.ofLp_sub, Pi.sub_apply, onesMul_ofLp] using hi

private theorem norm_meanVec_aggGrad_sub_le {L : ℝ} {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (hn : 1 ≤ n) (hms : IsMeanSquaredSmooth L f) (X : AgentMatrix n d) :
    ‖meanVec (aggGrad f X) - gradient (TauCeti.finiteSumObj f) (meanVec X)‖ ^ 2 ≤
      L ^ 2 * ‖X - onesMul (meanVec X)‖ ^ 2 := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  rw [meanVec_def, gradient_finiteSumObj hms.differentiable, TauCeti.finiteSumGrad_def,
    ← smul_sub, ← Finset.sum_sub_distrib]
  have havg : ‖(n : ℝ)⁻¹ • ∑ i : Fin n, ((aggGrad f X).ofLp i - gradient (f i) (meanVec X))‖ ^ 2 ≤
      (n : ℝ)⁻¹ * ∑ i : Fin n, ‖gradient (f i) (X.ofLp i) - gradient (f i) (meanVec X)‖ ^ 2 := by
    simpa [aggGrad_ofLp] using
      norm_avg_sq_le (fun i : Fin n ↦ gradient (f i) (X.ofLp i) - gradient (f i) (meanVec X))
  calc ‖(n : ℝ)⁻¹ • ∑ i : Fin n, ((aggGrad f X).ofLp i - gradient (f i) (meanVec X))‖ ^ 2
      ≤ (n : ℝ)⁻¹ * ((n : ℝ) * L ^ 2 * ‖X - onesMul (meanVec X)‖ ^ 2) :=
        havg.trans (mul_le_mul_of_nonneg_left (sum_grad_sub_mean_sq_le hn hms X)
          (inv_nonneg.mpr hn0.le))
    _ = L ^ 2 * ‖X - onesMul (meanVec X)‖ ^ 2 := by field_simp [hn0.ne']

private theorem norm_aggGrad_sub_sq_le {L : ℝ} {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (hn : 1 ≤ n) (hms : IsMeanSquaredSmooth L f) (X X' : AgentMatrix n d) :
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
  linarith [sum_grad_sub_mean_sq_le hn hms X', sum_grad_sub_mean_sq_le hn hms X]

private theorem dgdGtConsensus_step_le {G : SimpleGraph (Fin n)} {γ L η : ℝ}
    {W : Matrix (Fin n) (Fin n) ℝ} {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (hn : 1 ≤ n) (hms : IsMeanSquaredSmooth L f) (hW : IsMixingMatrix G γ W)
    {K : ℕ} (hK : chebyshevRounds n γ ≤ K) (hη_pos : 0 < η)
    (x₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    let ρ := chebyshevFactor W hW.isHermitian K
    let C := dgdGtConsensus f W hW.isHermitian η K x₀ t
    let X := (dgdGtState f W hW.isHermitian η K x₀ t).1
    let X' := (dgdGtState f W hW.isHermitian η K x₀ (t + 1)).1
    dgdGtConsensus f W hW.isHermitian η K x₀ (t + 1) ≤
      (4 * ρ ^ 2 + 8 * ρ ^ 2 * (n : ℝ) * (L * η) ^ 2) * C +
        6 * ρ ^ 2 * (n : ℝ) * (L * η) ^ 2 * ‖meanVec X' - meanVec X‖ ^ 2 := by
  intro ρ C X X'
  set S := (dgdGtState f W hW.isHermitian η K x₀ t).2
  set S' := (dgdGtState f W hW.isHermitian η K x₀ (t + 1)).2
  have h1n : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hρ_le_180 : ρ ^ 2 ≤ 1 / 80 := (chebyshevFactor_sq_le hn hW hK).trans
    (one_div_le_one_div_of_le (by norm_num) (by nlinarith))
  have hC_eq : C = ‖X - onesMul (meanVec X)‖ ^ 2 + η ^ 2 * ‖S - onesMul (meanVec S)‖ ^ 2 := rfl
  have hacc_sq : ∀ Y : AgentMatrix n d, ‖accGossip Y W hW.isHermitian K -
      onesMul (meanVec (accGossip Y W hW.isHermitian K))‖ ^ 2 ≤
      ρ ^ 2 * ‖Y - onesMul (meanVec Y)‖ ^ 2 := fun Y ↦ by
    rw [meanVec_accGossip hW]
    simpa [mul_pow, ρ] using
      pow_le_pow_left₀ (norm_nonneg _) (norm_accGossip_sub_onesMul_le hW Y K) 2
  have hCX : ‖X' - onesMul (meanVec X')‖ ^ 2 ≤ 2 * ρ ^ 2 * C := by
    have hsq1 := hacc_sq (X - η • S)
    have hsplit : (X - η • S) - onesMul (meanVec (X - η • S)) =
        (X - onesMul (meanVec X)) + (-(η • (S - onesMul (meanVec S)))) := by
      rw [meanVec_sub, meanVec_smul, onesMul_sub, onesMul_smul, smul_sub]; abel
    have h2 := norm_add_sq_le_two (X - onesMul (meanVec X)) (-(η • (S - onesMul (meanVec S))))
    rw [norm_neg, norm_smul, Real.norm_of_nonneg hη_pos.le, mul_pow] at h2; rw [hsplit] at hsq1
    exact hsq1.trans <| (mul_le_mul_of_nonneg_left h2 (sq_nonneg ρ)).trans
      (by rw [hC_eq]; ring_nf; exact le_rfl)
  have hCS : η ^ 2 * ‖S' - onesMul (meanVec S')‖ ^ 2 ≤
      2 * ρ ^ 2 * C + 2 * ρ ^ 2 * η ^ 2 * ‖aggGrad f X' - aggGrad f X‖ ^ 2 := by
    set Y := S + aggGrad f X' - aggGrad f X
    have hsq1 := hacc_sq Y
    have hsplit : Y - onesMul (meanVec Y) = (S - onesMul (meanVec S)) +
        ((aggGrad f X' - aggGrad f X) - onesMul (meanVec (aggGrad f X' - aggGrad f X))) := by
      dsimp [Y]; rw [add_sub_assoc, meanVec_add, onesMul_add]; abel
    have h2 := norm_add_sq_le_two (S - onesMul (meanVec S))
      ((aggGrad f X' - aggGrad f X) - onesMul (meanVec (aggGrad f X' - aggGrad f X)))
    have havg := pow_le_pow_left₀ (norm_nonneg _)
      (norm_sub_onesMul_meanVec_le (aggGrad f X' - aggGrad f X)) 2
    rw [hsplit] at hsq1
    have h2' : ‖S - onesMul (meanVec S) +
        (aggGrad f X' - aggGrad f X - onesMul (meanVec (aggGrad f X' - aggGrad f X)))‖ ^ 2 ≤
        2 * (‖S - onesMul (meanVec S)‖ ^ 2 + ‖aggGrad f X' - aggGrad f X‖ ^ 2) := by linarith
    have h3 : ‖S' - onesMul (meanVec S')‖ ^ 2 ≤
        2 * ρ ^ 2 * ‖S - onesMul (meanVec S)‖ ^ 2 + 2 * ρ ^ 2 * ‖aggGrad f X' - aggGrad f X‖ ^ 2 :=
      (hsq1.trans (mul_le_mul_of_nonneg_left h2' (sq_nonneg ρ))).trans (by ring_nf; exact le_rfl)
    have hmul := mul_le_mul_of_nonneg_left h3 (sq_nonneg η)
    have hC_ge_S : η ^ 2 * ‖S - onesMul (meanVec S)‖ ^ 2 ≤ C := by
      rw [hC_eq]; exact le_add_of_nonneg_left (sq_nonneg _)
    linarith [mul_le_mul_of_nonneg_left hC_ge_S (show 0 ≤ 2 * ρ ^ 2 by positivity)]
  have hCF : ‖aggGrad f X' - aggGrad f X‖ ^ 2 ≤
      4 * (n : ℝ) * L ^ 2 * C + 3 * (n : ℝ) * L ^ 2 * ‖meanVec X' - meanVec X‖ ^ 2 := by
    have hX_le_C : ‖X - onesMul (meanVec X)‖ ^ 2 ≤ C :=
      le_add_of_nonneg_right (mul_nonneg (sq_nonneg η) (sq_nonneg _))
    have hC0 : 0 ≤ C := by rw [hC_eq]; positivity
    have hsum_le : ‖X' - onesMul (meanVec X')‖ ^ 2 + ‖X - onesMul (meanVec X)‖ ^ 2 +
        ‖meanVec X' - meanVec X‖ ^ 2 ≤ (4 / 3 : ℝ) * C + ‖meanVec X' - meanVec X‖ ^ 2 := by
      linarith [mul_le_mul_of_nonneg_right (by linarith : 2 * ρ ^ 2 ≤ 1 / 3) hC0]
    exact ((norm_aggGrad_sub_sq_le hn hms X X').trans
      (mul_le_mul_of_nonneg_left hsum_le (by positivity))).trans (by ring_nf; exact le_rfl)
  have hmul_CF := mul_le_mul_of_nonneg_left hCF (show 0 ≤ 2 * ρ ^ 2 * η ^ 2 by positivity)
  change ‖X' - onesMul (meanVec X')‖ ^ 2 + η ^ 2 * ‖S' - onesMul (meanVec S')‖ ^ 2 ≤ _
  linarith [hCX, hCS, hmul_CF]

/-- One-step deterministic Lyapunov contraction for `DGD-GT`: under $L$-mean-squared smoothness,
$\mu$-PL, and mixing matrix $\mathbf{W}$ with $n \ge 1$, $L > 0$,
$K \ge \mathrm{chebyshevRounds}(n, \gamma)$, and $0 < \eta \le \min(1 / (20 L), 1 / (4 \mu))$,
$\Phi_{\mathrm{DGD}}^{t+1} \le (1 - \mu\eta) \Phi_{\mathrm{DGD}}^t$. -/
theorem dgdGtLyapunov_step_le {G : SimpleGraph (Fin n)} {γ L μ η : ℝ}
    {W : Matrix (Fin n) (Fin n) ℝ} {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (hn : 1 ≤ n) (hL : 0 < L) (hms : IsMeanSquaredSmooth L f)
    (hpl : IsPL μ (TauCeti.finiteSumObj f)) (hW : IsMixingMatrix G γ W)
    {K : ℕ} (hK : chebyshevRounds n γ ≤ K)
    (hη_pos : 0 < η) (hη_L : η ≤ 1 / (20 * L)) (hη_μ : η ≤ 1 / (4 * μ))
    (x₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    dgdGtLyapunov f W hW.isHermitian L η K x₀ (t + 1) ≤
      (1 - μ * η) * dgdGtLyapunov f W hW.isHermitian L η K x₀ t := by
  set X := (dgdGtState f W hW.isHermitian η K x₀ t).1
  set S := (dgdGtState f W hW.isHermitian η K x₀ t).2
  set X' := (dgdGtState f W hW.isHermitian η K x₀ (t + 1)).1
  set ρ := chebyshevFactor W hW.isHermitian K
  set C := dgdGtConsensus f W hW.isHermitian η K x₀ t
  set C' := dgdGtConsensus f W hW.isHermitian η K x₀ (t + 1)
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have h1n : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hρ_n2 : ρ ^ 2 * (n : ℝ) ^ 2 ≤ 1 / 80 := by
    have h := mul_le_mul_of_nonneg_right (chebyshevFactor_sq_le hn hW hK) (sq_nonneg (n : ℝ))
    have hsimp : 1 / (80 * (n : ℝ) ^ 2) * (n : ℝ) ^ 2 = 1 / 80 := by
      field_simp [(sq_pos_of_pos hn0).ne']
    linarith
  have hρ_le_180 : ρ ^ 2 ≤ 1 / 80 := by
    linarith [mul_le_mul_of_nonneg_left (by nlinarith : (1 : ℝ) ≤ (n : ℝ) ^ 2) (sq_nonneg ρ)]
  have hρn_le : ρ ^ 2 * (n : ℝ) ≤ 1 / 80 := by
    linarith [mul_le_mul_of_nonneg_left (by nlinarith : (n : ℝ) ≤ (n : ℝ) ^ 2) (sq_nonneg ρ)]
  have hLη : L * η ≤ 1 / 20 := by linarith [(le_div_iff₀ (by linarith : (0 : ℝ) < 20 * L)).mp hη_L]
  have hμη : μ * η ≤ 1 / 4 := by
    linarith [(le_div_iff₀ (by linarith [hpl.pos] : (0 : ℝ) < 4 * μ)).mp hη_μ]
  have hC0 : 0 ≤ C := add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg η) (sq_nonneg _))
  have hdec := smooth_step_decrease (meanSquaredSmooth_imp_smooth hms).1 hη_pos
    (dgdGt_meanVec_X_succ hW f η K x₀ t)
  have hS_err : ‖meanVec S - gradient (TauCeti.finiteSumObj f) (meanVec X)‖ ^ 2 ≤ L ^ 2 * C := by
    rw [dgdGt_meanVec_S hW f η K x₀ t]
    exact (norm_meanVec_aggGrad_sub_le hn hms X).trans <| mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (mul_nonneg (sq_nonneg η) (sq_nonneg _))) (sq_nonneg L)
  have hf_step : TauCeti.finiteSumObj f (meanVec X') - optVal (TauCeti.finiteSumObj f) ≤
      (1 - μ * η) * (TauCeti.finiteSumObj f (meanVec X) - optVal (TauCeti.finiteSumObj f)) +
        L ^ 2 * η / 2 * C - (1 / (2 * η) - L / 2) * ‖meanVec X' - meanVec X‖ ^ 2 := by
    linarith [mul_le_mul_of_nonneg_left hS_err (by linarith : 0 ≤ η / 2),
      mul_le_mul_of_nonneg_left (hpl.two_mul_sub_le_norm_sq (meanVec X)) (by linarith : 0 ≤ η / 2)]
  have hLC' := mul_le_mul_of_nonneg_left (dgdGtConsensus_step_le hn hms hW hK hη_pos x₀ t) hL.le
  have hρnLη : ρ ^ 2 * (n : ℝ) * (L * η) ^ 2 ≤ 1 / 80 := by
    simpa only [mul_one] using mul_le_mul hρn_le
      (by nlinarith [mul_pos hL hη_pos] : (L * η) ^ 2 ≤ 1) (sq_nonneg _) (by norm_num)
  have hC_coeff : L ^ 2 * η / 2 + L * (4 * ρ ^ 2 + 8 * ρ ^ 2 * (n : ℝ) * (L * η) ^ 2) ≤
      L * (1 - μ * η) := by
    linarith [mul_le_mul_of_nonneg_left
        (by linarith : 4 * ρ ^ 2 + 8 * ρ ^ 2 * (n : ℝ) * (L * η) ^ 2 ≤ 12 / 80) hL.le,
      (by nlinarith : L ^ 2 * η / 2 ≤ L * (1 / 40)),
      mul_le_mul_of_nonneg_left (by linarith : (3 / 4 : ℝ) ≤ 1 - μ * η) hL.le]
  have hdiff_coeff : L * (6 * ρ ^ 2 * (n : ℝ) * (L * η) ^ 2) ≤ 1 / (2 * η) - L / 2 := by
    have hinv : 10 * L ≤ 1 / (2 * η) := by
      rw [le_div_iff₀ (by linarith : (0 : ℝ) < 2 * η)]; nlinarith
    linarith [mul_le_mul_of_nonneg_left
      (by linarith : 6 * ρ ^ 2 * (n : ℝ) * (L * η) ^ 2 ≤ 6 / 80) hL.le]
  have hC_comb := mul_le_mul_of_nonneg_right hC_coeff hC0
  have hd_comb := mul_le_mul_of_nonneg_right hdiff_coeff (sq_nonneg ‖meanVec X' - meanVec X‖)
  change (TauCeti.finiteSumObj f (meanVec X') - optVal (TauCeti.finiteSumObj f)) + L * C' ≤
    (1 - μ * η) * ((TauCeti.finiteSumObj f (meanVec X) - optVal (TauCeti.finiteSumObj f)) + L * C)
  linarith

/-- Iterated Lyapunov contraction for `DGD-GT`: $\Phi_{\mathrm{DGD}}^T \le (1 - \mu\eta)^T
\Phi_{\mathrm{DGD}}^0$. -/
theorem dgdGtLyapunov_pow_le {G : SimpleGraph (Fin n)} {γ L μ η : ℝ}
    {W : Matrix (Fin n) (Fin n) ℝ} {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (hn : 1 ≤ n) (hL : 0 < L) (hms : IsMeanSquaredSmooth L f)
    (hpl : IsPL μ (TauCeti.finiteSumObj f)) (hW : IsMixingMatrix G γ W)
    {K : ℕ} (hK : chebyshevRounds n γ ≤ K)
    (hη_pos : 0 < η) (hη_L : η ≤ 1 / (20 * L)) (hη_μ : η ≤ 1 / (4 * μ))
    (x₀ : EuclideanSpace ℝ (Fin d)) (T : ℕ) :
    dgdGtLyapunov f W hW.isHermitian L η K x₀ T ≤
      (1 - μ * η) ^ T * dgdGtLyapunov f W hW.isHermitian L η K x₀ 0 := by
  have hnonneg : 0 ≤ 1 - μ * η := by
    linarith [(le_div_iff₀ (by linarith [hpl.pos] : (0 : ℝ) < 4 * μ)).mp hη_μ]
  induction T with
  | zero => simp
  | succ t ih =>
    exact (dgdGtLyapunov_step_le hn hL hms hpl hW hK hη_pos hη_L hη_μ x₀ t).trans <|
      (mul_le_mul_of_nonneg_left ih hnonneg).trans (by ring_nf; exact le_rfl)

/-- Uniform-agent average suboptimality of `DGD-GT` is bounded by the Lyapunov potential
$\Phi_{\mathrm{DGD}}^T$. -/
theorem dgdGt_avg_subopt_le_lyapunov {L η : ℝ} {W : Matrix (Fin n) (Fin n) ℝ} {hW : W.IsHermitian}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (hn : 1 ≤ n) (hms : IsMeanSquaredSmooth L f)
    (K : ℕ) (x₀ : EuclideanSpace ℝ (Fin d)) (T : ℕ) :
    (n : ℝ)⁻¹ * ∑ i : Fin n,
        (TauCeti.finiteSumObj f ((dgdGtState f W hW η K x₀ T).1.ofLp i) -
          optVal (TauCeti.finiteSumObj f)) ≤
      dgdGtLyapunov f W hW L η K x₀ T := by
  set X := (dgdGtState f W hW η K x₀ T).1; set xb := meanVec X
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hf_sm := (meanSquaredSmooth_imp_smooth hms).1
  have hsum_quad : ∑ i : Fin n, (TauCeti.finiteSumObj f (X.ofLp i) -
      TauCeti.finiteSumObj f xb) ≤ L / 2 * ‖X - onesMul xb‖ ^ 2 := by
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
    simpa [norm_agentMatrix_sq] using hbd
  have hsplit : (n : ℝ)⁻¹ * ∑ i : Fin n,
      (TauCeti.finiteSumObj f (X.ofLp i) - optVal (TauCeti.finiteSumObj f)) =
      (TauCeti.finiteSumObj f xb - optVal (TauCeti.finiteSumObj f)) +
        (n : ℝ)⁻¹ * ∑ i : Fin n,
          (TauCeti.finiteSumObj f (X.ofLp i) - TauCeti.finiteSumObj f xb) := by
    simp_rw [show ∀ i : Fin n, TauCeti.finiteSumObj f (X.ofLp i) - optVal (TauCeti.finiteSumObj f) =
      (TauCeti.finiteSumObj f xb - optVal (TauCeti.finiteSumObj f)) +
        (TauCeti.finiteSumObj f (X.ofLp i) - TauCeti.finiteSumObj f xb) from fun _ ↦ by ring,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_add]
    congr 1; field_simp [hn0.ne']
  rw [hsplit]
  have hinv_le : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr hn)
  have hterm : (n : ℝ)⁻¹ * ∑ i : Fin n,
      (TauCeti.finiteSumObj f (X.ofLp i) - TauCeti.finiteSumObj f xb) ≤
      L * dgdGtConsensus f W hW η K x₀ T :=
    (mul_le_mul_of_nonneg_left hsum_quad (inv_nonneg.mpr hn0.le)).trans <|
      (by nlinarith [mul_nonneg hms.nonneg (sq_nonneg ‖X - onesMul xb‖)] :
        (n : ℝ)⁻¹ * (L / 2 * ‖X - onesMul xb‖ ^ 2) ≤ L * ‖X - onesMul xb‖ ^ 2).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mul_nonneg (sq_nonneg η) (sq_nonneg _)))
          hms.nonneg)
  change (TauCeti.finiteSumObj f xb - optVal (TauCeti.finiteSumObj f)) + _ ≤
    (TauCeti.finiteSumObj f xb - optVal (TauCeti.finiteSumObj f)) + _
  linarith

/-! ### Explicit `DFOExecution` for Algorithm 3 (`DGD-GT`) -/

private noncomputable def dgdGtIterSteps (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (hW : W.IsHermitian) (η : ℝ) (K : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin d)) : ℕ → List (DFOStep n d)
  | 0 => [DFOStep.comp (fun _ ↦ {x₀})]
  | t + 1 =>
      let X' := (dgdGtState f W hW η K x₀ (t + 1)).1
      dgdGtIterSteps f W hW η K x₀ t ++ List.replicate K DFOStep.comm ++
        [DFOStep.comp (fun i ↦ {X'.ofLp i})] ++ List.replicate K DFOStep.comm

private theorem replicate_comm_counts (K : ℕ) :
    dfoCommRounds (List.replicate K (DFOStep.comm : DFOStep n d)) = K ∧
      (∀ τ : ℝ, dfoTimeCost τ (List.replicate K (DFOStep.comm : DFOStep n d)) = (K : ℝ) * τ) ∧
      dfoLFOCalls (List.replicate K (DFOStep.comm : DFOStep n d)) = 0 := by
  induction K with
  | zero => exact ⟨by simp, fun _ ↦ by simp, by simp⟩
  | succ k ih =>
    obtain ⟨hC, hT, hL⟩ := ih
    refine ⟨by simp [List.replicate_succ, hC], fun τ ↦ ?_, by simp [List.replicate_succ, hL]⟩
    rw [List.replicate_succ, dfoTimeCost_cons_comm, hT τ, Nat.cast_add, Nat.cast_one]; ring

private theorem dgdGtIterSteps_counts (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (hW : W.IsHermitian) (η : ℝ) (K : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (T : ℕ) :
    dfoCommRounds (dgdGtIterSteps f W hW η K x₀ T) = 2 * K * T ∧
      (∀ τ : ℝ, dfoTimeCost τ (dgdGtIterSteps f W hW η K x₀ T) =
        (T + 1 : ℝ) + (2 * K * T : ℝ) * τ) ∧
      dfoLFOCalls (dgdGtIterSteps f W hW η K x₀ T) = n * (T + 1) := by
  obtain ⟨hrepC, hrepT, hrepL⟩ := replicate_comm_counts (n := n) (d := d) K
  induction T with
  | zero => exact ⟨by simp [dgdGtIterSteps], fun _ ↦ by simp [dgdGtIterSteps],
      by simp [dgdGtIterSteps]⟩
  | succ t ih =>
    obtain ⟨ihC, ihT, ihL⟩ := ih
    refine ⟨?_, fun τ ↦ ?_, ?_⟩
    · simp only [dgdGtIterSteps, dfoCommRounds_append, ihC, hrepC, dfoCommRounds_cons_comp,
        dfoCommRounds_nil, add_zero]; ring
    · simp only [dgdGtIterSteps, dfoTimeCost_append, ihT τ, hrepT τ, dfoTimeCost_cons_comp,
        dfoTimeCost_nil, add_zero, Nat.cast_add, Nat.cast_one]; ring
    · simp only [dgdGtIterSteps, dfoLFOCalls_append, ihL, hrepL, dfoLFOCalls_cons_comp,
        dfoLFOCalls_nil, Finset.card_singleton, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul, mul_one, add_zero]; ring

/-- One-step agent-memory transition operator for a single `DFOStep`. -/
noncomputable def dfoStepNext (G : SimpleGraph (Fin n)) (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (M : Fin n → Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
    DFOStep n d → Fin n → Submodule ℝ (EuclideanSpace ℝ (Fin d))
  | DFOStep.comp q => fun i ↦ Submodule.span ℝ ((M i : Set _) ∪ (gradient (f i) '' (q i : Set _)))
  | DFOStep.comm => fun i ↦ Submodule.span ℝ (⋃ (j : Fin n) (_ : G.Adj i j ∨ j = i), (M j : Set _))

/-- Canonical monotone memory evolution along any list of `DFOStep` operations starting from
initial agent subspaces `M₀`. -/
noncomputable def dfoStepMem (G : SimpleGraph (Fin n)) (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (M₀ : Fin n → Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
    (steps : List (DFOStep n d)) →
      Fin (steps.length + 1) → Fin n → Submodule ℝ (EuclideanSpace ℝ (Fin d))
  | [], _ => M₀
  | s :: rest, r =>
      if h : r.val = 0 then M₀
      else dfoStepMem G f (dfoStepNext G f M₀ s) rest
        ⟨r.val - 1, Nat.sub_lt_right_of_lt_add (Nat.pos_of_ne_zero h) r.isLt⟩

section DfoStepMemHelpers

variable (G : SimpleGraph (Fin n)) (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)

private theorem dfoStepMem_zero_eq (M₀ : Fin n → Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (steps : List (DFOStep n d)) (r : Fin (steps.length + 1)) (hr : r.val = 0) :
    dfoStepMem G f M₀ steps r = M₀ := by cases steps <;> simp [dfoStepMem, hr]

private theorem dfoStepMem_succ (M₀ : Fin n → Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (s : DFOStep n d) (rest : List (DFOStep n d)) (k : ℕ) (hk : k + 1 < (s :: rest).length + 1) :
    dfoStepMem G f M₀ (s :: rest) ⟨k + 1, hk⟩ =
      dfoStepMem G f (dfoStepNext G f M₀ s) rest ⟨k, Nat.lt_of_succ_lt_succ hk⟩ := by
  simp [dfoStepMem]

private theorem dfoStepMem_last_cons (M₀ : Fin n → Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (s : DFOStep n d) (rest : List (DFOStep n d)) :
    dfoStepMem G f M₀ (s :: rest) (Fin.last (s :: rest).length) =
      dfoStepMem G f (dfoStepNext G f M₀ s) rest (Fin.last rest.length) := by
  simp [dfoStepMem, Fin.last]

private theorem dfoStepMem_last_append (M₀ : Fin n → Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (s₁ s₂ : List (DFOStep n d)) :
    dfoStepMem G f M₀ (s₁ ++ s₂) (Fin.last (s₁ ++ s₂).length) =
      dfoStepMem G f (dfoStepMem G f M₀ s₁ (Fin.last s₁.length)) s₂ (Fin.last s₂.length) := by
  induction s₁ generalizing M₀ with | nil => simp [dfoStepMem] | cons s rest ih =>
    rw [List.cons_append, dfoStepMem_last_cons, dfoStepMem_last_cons, ih]

private theorem dfoStepMem_last_replicate_comm
    (M₀ : Fin n → Submodule ℝ (EuclideanSpace ℝ (Fin d))) (K : ℕ) :
    dfoStepMem G f M₀ (List.replicate K DFOStep.comm)
      (Fin.last (List.replicate K DFOStep.comm).length) = commMemory G M₀ K := by
  induction K generalizing M₀ with | zero => ext i x; simp [dfoStepMem, commMemory] | succ k ih =>
    rw [List.replicate_succ, dfoStepMem_last_cons, ih]
    have hstep : ∀ m, commMemory G (dfoStepNext G f M₀ DFOStep.comm) m = commMemory G M₀ (m + 1) :=
      fun m ↦ by induction m with | zero => rfl | succ m ihm => ext i x; simp only [commMemory, ihm]
    exact hstep k

private theorem dfoStepMem_le_last (M₀ : Fin n → Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (steps : List (DFOStep n d)) (i : Fin n) :
    M₀ i ≤ dfoStepMem G f M₀ steps (Fin.last steps.length) i := by
  induction steps generalizing M₀ with | nil => exact le_rfl | cons s rest ih =>
    rw [dfoStepMem_last_cons]; refine le_trans ?_ (ih _)
    cases s with
    | comp q => exact fun _ hx ↦ Submodule.subset_span (Or.inl hx)
    | comm => exact fun _ hx ↦
        Submodule.subset_span (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨Or.inr rfl, hx⟩⟩)

private theorem dfoStepMem_valid_cons {M₀ : Fin n → Submodule ℝ (EuclideanSpace ℝ (Fin d))}
    {s : DFOStep n d} {rest : List (DFOStep n d)}
    (hs : ∀ q, s = DFOStep.comp q → ∀ i : Fin n, ∀ x ∈ q i, x ∈ M₀ i)
    (hrest : ValidDFOMemory G f rest (dfoStepMem G f (dfoStepNext G f M₀ s) rest)) :
    ValidDFOMemory G f (s :: rest) (dfoStepMem G f M₀ (s :: rest)) := by
  rw [validDFOMemory_def] at hrest ⊢; intro r hr
  rcases r with _ | r
  · cases s with
    | comp q =>
      intro i; refine ⟨hs q rfl i, ?_⟩
      change dfoStepMem G f M₀ (DFOStep.comp q :: rest) ⟨1, _⟩ i ≤ _
      rw [dfoStepMem_succ, dfoStepMem_zero_eq G f _ _ _ rfl, dfoStepMem_zero_eq G f _ _ _ rfl]
      exact le_rfl
    | comm =>
      intro i; change dfoStepMem G f M₀ (DFOStep.comm :: rest) ⟨1, _⟩ i ≤ _
      rw [dfoStepMem_succ, dfoStepMem_zero_eq G f _ _ _ rfl, dfoStepMem_zero_eq G f _ _ _ rfl]
      exact le_rfl
  · simpa [dfoStepMem_succ G f M₀ s rest r (Nat.lt_succ_of_lt hr),
      dfoStepMem_succ G f M₀ s rest (r + 1) (Nat.succ_lt_succ hr)] using
      hrest r (Nat.lt_of_succ_lt_succ hr)

private theorem dfoStepMem_valid_append {M₀ : Fin n → Submodule ℝ (EuclideanSpace ℝ (Fin d))}
    {s₁ s₂ : List (DFOStep n d)} (h₁ : ValidDFOMemory G f s₁ (dfoStepMem G f M₀ s₁))
    (h₂ : ValidDFOMemory G f s₂ (dfoStepMem G f (dfoStepMem G f M₀ s₁ (Fin.last s₁.length)) s₂)) :
    ValidDFOMemory G f (s₁ ++ s₂) (dfoStepMem G f M₀ (s₁ ++ s₂)) := by
  induction s₁ generalizing M₀ with | nil => simpa [dfoStepMem] using h₂ | cons s rest ih =>
    rw [List.cons_append]; rw [validDFOMemory_def] at h₁
    have hs : ∀ q, s = DFOStep.comp q → ∀ i : Fin n, ∀ x ∈ q i, x ∈ M₀ i := by
      intro q hsq i x hx; subst hsq; simpa [dfoStepMem] using (h₁ 0 (Nat.zero_lt_succ _) i).1 x hx
    have hrest : ValidDFOMemory G f rest (dfoStepMem G f (dfoStepNext G f M₀ s) rest) := by
      rw [validDFOMemory_def]; intro r hr
      simpa [dfoStepMem_succ G f M₀ s rest r (Nat.lt_succ_of_lt (Nat.succ_lt_succ hr)),
        dfoStepMem_succ G f M₀ s rest (r + 1) (Nat.succ_lt_succ (Nat.succ_lt_succ hr))] using
        h₁ (r + 1) (Nat.succ_lt_succ hr)
    rw [dfoStepMem_last_cons] at h₂; exact dfoStepMem_valid_cons G f hs (ih hrest h₂)

private theorem dfoStepMem_valid_replicate_comm
    (M₀ : Fin n → Submodule ℝ (EuclideanSpace ℝ (Fin d))) (K : ℕ) :
    ValidDFOMemory G f (List.replicate K DFOStep.comm)
      (dfoStepMem G f M₀ (List.replicate K DFOStep.comm)) := by
  induction K generalizing M₀ with
  | zero => rw [validDFOMemory_def]; intro r hr; cases hr
  | succ k ih =>
    rw [List.replicate_succ]; exact dfoStepMem_valid_cons G f (fun _ h ↦ by cases h) (ih _)

end DfoStepMemHelpers

private theorem dgdGt_mem_invariant {G : SimpleGraph (Fin n)} {γ : ℝ}
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsMixingMatrix G γ W)
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ) (K : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (T : ℕ) :
    let M₀ : Fin n → Submodule ℝ (EuclideanSpace ℝ (Fin d)) := fun _ ↦ Submodule.span ℝ {x₀}
    let steps := dgdGtIterSteps f W hW.isHermitian η K x₀ T
    let mem := dfoStepMem G f M₀ steps
    ValidDFOMemory G f steps mem ∧
      (∀ i : Fin n,
        (dgdGtState f W hW.isHermitian η K x₀ T).1.ofLp i ∈ mem (Fin.last steps.length) i ∧
        (dgdGtState f W hW.isHermitian η K x₀ T).2.ofLp i ∈ mem (Fin.last steps.length) i ∧
        gradient (f i) ((dgdGtState f W hW.isHermitian η K x₀ T).1.ofLp i) ∈
          mem (Fin.last steps.length) i) := by
  intro M₀
  have hsing : ∀ (M : Fin n → Submodule ℝ (EuclideanSpace ℝ (Fin d)))
      (y : Fin n → EuclideanSpace ℝ (Fin d)), (∀ i, y i ∈ M i) →
      ValidDFOMemory G f [DFOStep.comp fun i ↦ {y i}]
          (dfoStepMem G f M [DFOStep.comp fun i ↦ {y i}]) ∧
        (∀ i, gradient (f i) (y i) ∈ dfoStepMem G f M [DFOStep.comp fun i ↦ {y i}]
          (Fin.last [DFOStep.comp fun i ↦ {y i}].length) i) := fun M y hy ↦ by
    refine ⟨dfoStepMem_valid_cons G f ?_ (by rw [validDFOMemory_def]; intro r hr; cases hr),
      fun i ↦ ?_⟩
    · rintro q ⟨⟩ i x hx; rw [Finset.mem_singleton.mp hx]; exact hy i
    · rw [dfoStepMem_last_cons]; simp only [dfoStepMem, dfoStepNext]
      exact Submodule.subset_span
        (Or.inr ⟨y i, Finset.mem_coe.mpr (Finset.mem_singleton_self _), rfl⟩)
  induction T with
  | zero =>
    have ⟨hval0, hG0⟩ := hsing M₀ (fun _ ↦ x₀) (fun _ ↦ Submodule.subset_span (Set.mem_singleton _))
    refine ⟨hval0, fun i ↦ ?_⟩; simp only [dgdGtState_zero, onesMul_ofLp, aggGrad_ofLp]
    exact ⟨dfoStepMem_le_last G f M₀ _ i (Submodule.subset_span (Set.mem_singleton x₀)),
      hG0 i, hG0 i⟩
  | succ t ih =>
    obtain ⟨hval_t, hmem_t⟩ := ih
    set st := dgdGtIterSteps f W hW.isHermitian η K x₀ t
    set Mt := dfoStepMem G f M₀ st (Fin.last st.length)
    set p := dgdGtState f W hW.isHermitian η K x₀ t
    set X' := accGossip (p.1 - η • p.2) W hW.isHermitian K
    set S' := accGossip (p.2 + aggGrad f X' - aggGrad f p.1) W hW.isHermitian K
    set s1 : List (DFOStep n d) := List.replicate K DFOStep.comm
    set s2 : List (DFOStep n d) := [DFOStep.comp fun i ↦ {X'.ofLp i}]
    have hM1_eq : dfoStepMem G f M₀ (st ++ s1) (Fin.last (st ++ s1).length) =
        commMemory G Mt K := by rw [dfoStepMem_last_append, dfoStepMem_last_replicate_comm]
    have hX'_in_M1 : ∀ i, X'.ofLp i ∈ commMemory G Mt K i := accGossip_mem_commMemory hW
      (fun i ↦ Submodule.sub_mem _ (hmem_t i).1 (Submodule.smul_mem _ _ (hmem_t i).2.1)) K
    have ⟨hval_s2, hG'_s2⟩ := hsing (commMemory G Mt K) (fun i ↦ X'.ofLp i) hX'_in_M1
    have hval_2 := dfoStepMem_valid_append G f
      (dfoStepMem_valid_append G f hval_t (dfoStepMem_valid_replicate_comm G f Mt K))
      (by rwa [hM1_eq])
    set M2 := dfoStepMem G f M₀ ((st ++ s1) ++ s2) (Fin.last ((st ++ s1) ++ s2).length)
    have hM1_le_M2 : ∀ i, commMemory G Mt K i ≤ M2 i := fun i ↦ by
      change _ ≤ dfoStepMem G f M₀ ((st ++ s1) ++ s2) (Fin.last ((st ++ s1) ++ s2).length) i
      rw [dfoStepMem_last_append, hM1_eq]; exact dfoStepMem_le_last G f (commMemory G Mt K) s2 i
    have hMt_le_M1 : ∀ i, Mt i ≤ commMemory G Mt K i := fun i ↦ by
      rw [← hM1_eq, dfoStepMem_last_append]; exact dfoStepMem_le_last G f Mt s1 i
    have hG'_in_M2 : ∀ i, gradient (f i) (X'.ofLp i) ∈ M2 i := fun i ↦ by
      change _ ∈ dfoStepMem G f M₀ ((st ++ s1) ++ s2) (Fin.last ((st ++ s1) ++ s2).length) i
      rw [dfoStepMem_last_append, hM1_eq]; exact hG'_s2 i
    have hM3_eq : dfoStepMem G f M₀ (((st ++ s1) ++ s2) ++ s1)
        (Fin.last (((st ++ s1) ++ s2) ++ s1).length) = commMemory G M2 K := by
      rw [dfoStepMem_last_append, dfoStepMem_last_replicate_comm]
    have hM2_le_M3 : ∀ i, M2 i ≤ commMemory G M2 K i := fun i ↦ by
      rw [← hM3_eq, dfoStepMem_last_append]; exact dfoStepMem_le_last G f M2 s1 i
    have hS'_in_M3 : ∀ i, S'.ofLp i ∈ commMemory G M2 K i := accGossip_mem_commMemory hW (fun i ↦ by
      rw [WithLp.ofLp_sub, Pi.sub_apply, WithLp.ofLp_add, Pi.add_apply, aggGrad_ofLp, aggGrad_ofLp]
      exact Submodule.sub_mem _
        (Submodule.add_mem _ (hM1_le_M2 i (hMt_le_M1 i (hmem_t i).2.1)) (hG'_in_M2 i))
        (hM1_le_M2 i (hMt_le_M1 i (hmem_t i).2.2))) K
    refine ⟨dfoStepMem_valid_append G f hval_2
      (dfoStepMem_valid_replicate_comm G f _ K), fun i ↦ ?_⟩
    change X'.ofLp i ∈ dfoStepMem G f M₀ (((st ++ s1) ++ s2) ++ s1)
          (Fin.last (((st ++ s1) ++ s2) ++ s1).length) i ∧
      S'.ofLp i ∈ dfoStepMem G f M₀ (((st ++ s1) ++ s2) ++ s1)
          (Fin.last (((st ++ s1) ++ s2) ++ s1).length) i ∧
      gradient (f i) (X'.ofLp i) ∈ dfoStepMem G f M₀ (((st ++ s1) ++ s2) ++ s1)
          (Fin.last (((st ++ s1) ++ s2) ++ s1).length) i
    rw [hM3_eq]
    exact ⟨hM2_le_M3 i (hM1_le_M2 i (hX'_in_M1 i)), hS'_in_M3 i, hM2_le_M3 i (hG'_in_M2 i)⟩

section DgdGtExec

variable {G : SimpleGraph (Fin n)} {γ : ℝ} {W : Matrix (Fin n) (Fin n) ℝ}
  (hW : IsMixingMatrix G γ W) (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
  (η : ℝ) (K : ℕ) (x₀ : EuclideanSpace ℝ (Fin d))

/-- Explicit `DFOExecution` realizing $T$ iterations of `DGD-GT`, with exact communication rounds
$2 K T$, time cost $(T + 1) + 2 K T \tau$, and LFO calls $n (T + 1)$. -/
noncomputable def dgdGt_dfoExecution (T : ℕ) : DFOExecution G f x₀ where
  steps := dgdGtIterSteps f W hW.isHermitian η K x₀ T
  mem := dfoStepMem G f (fun _ ↦ Submodule.span ℝ {x₀})
    (dgdGtIterSteps f W hW.isHermitian η K x₀ T)
  init_mem := fun _ ↦ by rw [dfoStepMem_zero_eq G f _ _ 0 rfl]
  valid := (dgdGt_mem_invariant hW f η K x₀ T).1
  outVec := fun i ↦ (dgdGtState f W hW.isHermitian η K x₀ T).1.ofLp i
  out_mem := fun i ↦ ((dgdGt_mem_invariant hW f η K x₀ T).2 i).1

theorem dgdGt_dfoExecution_commRounds (T : ℕ) :
    dfoCommRounds (dgdGt_dfoExecution hW f η K x₀ T).steps = 2 * K * T :=
  (dgdGtIterSteps_counts f W hW.isHermitian η K x₀ T).1

theorem dgdGt_dfoExecution_timeCost (τ : ℝ) (T : ℕ) :
    dfoTimeCost τ (dgdGt_dfoExecution hW f η K x₀ T).steps =
      (T + 1 : ℝ) + (2 * K * T : ℝ) * τ :=
  (dgdGtIterSteps_counts f W hW.isHermitian η K x₀ T).2.1 τ

theorem dgdGt_dfoExecution_lfoCalls (T : ℕ) :
    dfoLFOCalls (dgdGt_dfoExecution hW f η K x₀ T).steps = n * (T + 1) :=
  (dgdGtIterSteps_counts f W hW.isHermitian η K x₀ T).2.2

end DgdGtExec

/-- Non-asymptotic convergence and oracle complexity of `DGD-GT`: under $L$-mean-squared smoothness
(`IsMeanSquaredSmooth L f`), $\mu$-PL (`IsPL μ (TauCeti.finiteSumObj f)`), and mixing matrix
(`IsMixingMatrix G γ W`) with $n \ge 1$, $L > 0$, $\epsilon > 0$, taking
$K = \mathrm{chebyshevRounds}(n, \gamma)$, $\eta = \min(1 / (20 L), 1 / (4 \mu))$, and
$T = \lceil \frac{1}{\mu \eta} \log(\Phi_{\mathrm{DGD}}^0 / \epsilon) \rceil$, `DGD-GT` produces an
explicit `DFOExecution` whose uniform-agent output satisfies
$\frac{1}{n}\sum_{i=1}^n (f(\mathbf{x}^T(i)) - f^*) \le \epsilon$, with exact communication
rounds $2 K T$, time cost $(T + 1) + 2 K T \tau$, LFO calls $n (T + 1)$, and explicit bounds
$\tilde{\mathcal{O}}((\kappa / \sqrt{\gamma})\log(\Phi^0/\epsilon))$,
$\tilde{\mathcal{O}}(\kappa (1 + \tau / \sqrt{\gamma})\log(\Phi^0/\epsilon))$, and
$\mathcal{O}(n \kappa \log(\Phi^0/\epsilon))$. -/
theorem dgdGt_convergence_and_complexity {G : SimpleGraph (Fin n)} {γ L μ ε : ℝ}
    {W : Matrix (Fin n) (Fin n) ℝ} {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (hn : 1 ≤ n) (hL : 0 < L) (hε : 0 < ε) (hms : IsMeanSquaredSmooth L f)
    (hpl : IsPL μ (TauCeti.finiteSumObj f)) (hW : IsMixingMatrix G γ W)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    let K := chebyshevRounds n γ
    let η := min (1 / (20 * L)) (1 / (4 * μ))
    let Φ₀ := dgdGtLyapunov f W hW.isHermitian L η K x₀ 0
    let T := Nat.ceil (1 / (μ * η) * Real.log (Φ₀ / ε))
    let exec := dgdGt_dfoExecution hW f η K x₀ T
    (n : ℝ)⁻¹ * ∑ i : Fin n,
        (TauCeti.finiteSumObj f (exec.outVec i) - optVal (TauCeti.finiteSumObj f)) ≤ ε ∧
      dfoCommRounds exec.steps = 2 * K * T ∧
      (∀ τ : ℝ, dfoTimeCost τ exec.steps = (T + 1 : ℝ) + (2 * K * T : ℝ) * τ) ∧
      dfoLFOCalls exec.steps = n * (T + 1) ∧
      (K : ℝ) ≤ 4 * (4 + Real.log n) / Real.sqrt γ + 1 ∧
      (T : ℝ) ≤ max (20 * conditionNumber L μ) 4 * max (Real.log (Φ₀ / ε)) 0 + 1 := by
  intro K η Φ₀ T exec
  have hη_pos : 0 < η := lt_min (one_div_pos.mpr (by linarith))
    (one_div_pos.mpr (by linarith [hpl.pos]))
  have hη_μ : η ≤ 1 / (4 * μ) := min_le_right _ _
  have hr_pos : 0 < μ * η := mul_pos hpl.pos hη_pos
  have hr_le : μ * η ≤ 1 := by
    linarith [(le_div_iff₀ (by linarith [hpl.pos] : (0 : ℝ) < 4 * μ)).mp hη_μ]
  have hΦ₀_nonneg : 0 ≤ Φ₀ := add_nonneg
    (hpl.isLowerBounded.sub_optVal_nonneg (meanVec (dgdGtState f W hW.isHermitian η K x₀ 0).1))
    (mul_nonneg hL.le (add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg η) (sq_nonneg _))))
  have hsubopt : (n : ℝ)⁻¹ * ∑ i : Fin n,
      (TauCeti.finiteSumObj f (exec.outVec i) - optVal (TauCeti.finiteSumObj f)) ≤ ε :=
    (dgdGt_avg_subopt_le_lyapunov hn hms K x₀ T).trans
      ((dgdGtLyapunov_pow_le hn hL hms hpl hW le_rfl hη_pos (min_le_left _ _) hη_μ
          x₀ T).trans (contraction_pow_mul_le hr_pos hr_le hΦ₀_nonneg hε le_rfl))
  have hK_bound : (K : ℝ) ≤ 4 * (4 + Real.log n) / Real.sqrt γ + 1 := by
    have hsqrt2_gt : (14 : ℝ) / 10 < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hsqrt2_lt : Real.sqrt 2 < (15 : ℝ) / 10 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hsqrtγ_pos : 0 < Real.sqrt γ := Real.sqrt_pos.mpr hW.gamma_pos
    have hlog_nonneg : 0 ≤ Real.log n := Real.log_nonneg (Nat.one_le_cast.mpr hn)
    have hceil : (K : ℝ) ≤
        Real.sqrt 2 * (4 + Real.log n) / ((Real.sqrt 2 - 1) * Real.sqrt γ) + 1 :=
      (Nat.ceil_lt_add_one (div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (by linarith))
        (mul_nonneg (by linarith) hsqrtγ_pos.le))).le
    have hstep : Real.sqrt 2 * (4 + Real.log n) / ((Real.sqrt 2 - 1) * Real.sqrt γ) ≤
        4 * (4 + Real.log n) / Real.sqrt γ := by
      rw [show Real.sqrt 2 * (4 + Real.log n) / ((Real.sqrt 2 - 1) * Real.sqrt γ) =
          (Real.sqrt 2 / (Real.sqrt 2 - 1)) * ((4 + Real.log n) / Real.sqrt γ) by
        field_simp [hsqrtγ_pos.ne', (show Real.sqrt 2 - 1 ≠ 0 by linarith)], mul_div_assoc]
      exact mul_le_mul_of_nonneg_right ((div_le_iff₀ (by linarith)).mpr (by linarith))
        (div_nonneg (by linarith) hsqrtγ_pos.le)
    linarith
  have hT_bound : (T : ℝ) ≤ max (20 * conditionNumber L μ) 4 * max (Real.log (Φ₀ / ε)) 0 + 1 := by
    have hinv_eq : 1 / (μ * η) = max (20 * conditionNumber L μ) 4 := by
      rw [conditionNumber_def]; dsimp [η]
      rcases le_total (1 / (20 * L)) (1 / (4 * μ)) with hle | hle
      · have h1 := (div_le_div_iff₀ (by linarith : (0 : ℝ) < 20 * L)
          (by linarith [hpl.pos] : (0 : ℝ) < 4 * μ)).mp hle
        have hcmp : (4 : ℝ) ≤ 20 * (L / μ) := by
          rw [show (20 : ℝ) * (L / μ) = (20 * L) / μ by ring, le_div_iff₀ hpl.pos]; linarith
        rw [min_eq_left hle, max_eq_left hcmp]; field_simp [hL.ne', hpl.pos.ne']
      · have h1 := (div_le_div_iff₀ (by linarith [hpl.pos] : (0 : ℝ) < 4 * μ)
          (by linarith : (0 : ℝ) < 20 * L)).mp hle
        have hcmp : 20 * (L / μ) ≤ 4 := by
          rw [show (20 : ℝ) * (L / μ) = (20 * L) / μ by ring, div_le_iff₀ hpl.pos]; linarith
        rw [min_eq_right hle, max_eq_right hcmp]; field_simp [hpl.pos.ne']
    by_cases hlog : Real.log (Φ₀ / ε) ≤ 0
    · rw [show T = 0 from Nat.ceil_eq_zero.mpr (mul_nonpos_of_nonneg_of_nonpos
        (one_div_nonneg.mpr hr_pos.le) hlog),
        Nat.cast_zero, max_eq_right hlog, mul_zero, zero_add]; exact zero_le_one
    · push Not at hlog
      have hceil : (T : ℝ) ≤ 1 / (μ * η) * Real.log (Φ₀ / ε) + 1 :=
        (Nat.ceil_lt_add_one (mul_nonneg (one_div_nonneg.mpr hr_pos.le) hlog.le)).le
      rw [hinv_eq] at hceil; rwa [max_eq_left hlog.le]
  exact ⟨hsubopt, dgdGt_dfoExecution_commRounds hW f η K x₀ T,
    fun τ ↦ dgdGt_dfoExecution_timeCost hW f η K x₀ τ T,
    dgdGt_dfoExecution_lfoCalls hW f η K x₀ T, hK_bound, hT_bound⟩

end DgdGt

end Papers.arxiv_2402_02569
