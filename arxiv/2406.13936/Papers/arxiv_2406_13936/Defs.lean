module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim Tsz-Kit Lau, Weijian Li, Chenwei Xu,
   Han Liu, Mladen Kolar, "Communication-Efficient Adaptive Batch Size Strategies for
   Distributed Local Gradient Methods", arXiv:2406.13936 (v1), https://arxiv.org/abs/2406.13936v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticApproximation.VarianceReduction
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Problem Formulation and Local SGD Dynamics (`arXiv:2406.13936v1`)

This module formalizes the distributed empirical optimization problem formulation, minibatch
gradient estimators, synchronized minibatch SGD, single-index and round-indexed Local SGD dynamics,
and virtual averaged consensus iterates from Section 3 and Appendix B of Tim Tsz-Kit Lau,
Weijian Li, Chenwei Xu, Han Liu, and Mladen Kolar, *Communication-Efficient Adaptive Batch Size
Strategies for Distributed Local Gradient Methods* (`arXiv:2406.13936v1`).

## Main declarations

* `Papers.arxiv_2406_13936.empiricalLocalObjective`,
  `Papers.arxiv_2406_13936.empiricalGlobalObjective`,
  `Papers.arxiv_2406_13936.localBatchGrad`:
  distributed empirical local/global objectives and minibatch gradient estimator.
* `Papers.arxiv_2406_13936.minibatchSGDIterate`,
  `Papers.arxiv_2406_13936.localSGDIterate`,
  `Papers.arxiv_2406_13936.localSGDBatchIterate`,
  `Papers.arxiv_2406_13936.localSGDRoundIterate`,
  `Papers.arxiv_2406_13936.localSGDProcess`:
  synchronized minibatch SGD, single-index Local SGD, and two-index
  communication-round Local SGD with proved step-by-step equivalence.
* `Papers.arxiv_2406_13936.virtualAvgIterate`,
  `Papers.arxiv_2406_13936.virtualAvgProcess`,
  `Papers.arxiv_2406_13936.virtualAvgIterate_eq_worker_avg`,
  `Papers.arxiv_2406_13936.localSGDIterate_eq_virtualAvgIterate_of_dvd`,
  `Papers.arxiv_2406_13936.localSGDIterate_sub_epochStart_eq`:
  virtual averaged iterate sequence and its worker-mean and epoch-reset
  identities.

## Source correspondence

* Section 3 (`main_batch_local.tex:761-803`),
  `\label{eqn:local_sgd_alt}`: `empiricalLocalObjective`, `empiricalGlobalObjective`,
  `localBatchGrad`, `gradient_empiricalLocalObjective`, `localBatchGrad_powersetCard_avg_eq`,
  `minibatchSGDIterate`, `localSGDIterate`, `localSGDBatchIterate`, `localSGDRoundIterate`,
  `localSGDRoundIterate_eq_localSGDBatchIterate`.
* Appendix B (`main_batch_local.tex:1244-1249`), `\label{eqn:xbar}`: `virtualAvgIterate`,
  `virtualAvgProcess`, `virtualAvgIterate_eq_worker_avg`,
  `localSGDIterate_eq_virtualAvgIterate_of_dvd`, `localSGDIterate_sub_epochStart_eq`.

## Formalization Notes

None in this module.
-/

public section

open Finset ProbabilityTheory
open scoped Gradient RealInnerProductSpace

namespace Papers.arxiv_2406_13936

/-! ### Section 3.1: Distributed empirical problem formulation and minibatch gradients -/

section ProblemFormulation

variable {d M n : ℕ} {Z : Type*}

/-- Empirical local objective $F_m(x) = \frac{1}{n_m} \sum_{i=1}^{n_m} f_m(x; \xi_i^m)$ on
$\mathbb{R}^d$. -/
noncomputable def empiricalLocalObjective
    (f : EuclideanSpace ℝ (Fin d) → Z → ℝ) (ξ : Fin n → Z)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  miniBatchAvg (fun i ↦ f x (ξ i)) Finset.univ

theorem empiricalLocalObjective_def
    (f : EuclideanSpace ℝ (Fin d) → Z → ℝ) (ξ : Fin n → Z)
    (x : EuclideanSpace ℝ (Fin d)) :
    empiricalLocalObjective f ξ x = (n : ℝ)⁻¹ * ∑ i : Fin n, f x (ξ i) := by
  simp [empiricalLocalObjective, miniBatchAvg_def, smul_eq_mul]

/-- Global distributed objective $F(x) = \frac{1}{M} \sum_{m=1}^M F_m(x)$ across $M$ workers. -/
noncomputable def empiricalGlobalObjective {n : Fin M → ℕ} {Z : Fin M → Type*}
    (f : ∀ m, EuclideanSpace ℝ (Fin d) → Z m → ℝ) (ξ : ∀ m, Fin (n m) → Z m)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  miniBatchAvg (fun m ↦ empiricalLocalObjective (f m) (ξ m) x) Finset.univ

theorem empiricalGlobalObjective_def {n : Fin M → ℕ} {Z : Fin M → Type*}
    (f : ∀ m, EuclideanSpace ℝ (Fin d) → Z m → ℝ) (ξ : ∀ m, Fin (n m) → Z m)
    (x : EuclideanSpace ℝ (Fin d)) :
    empiricalGlobalObjective f ξ x =
      (M : ℝ)⁻¹ * ∑ m : Fin M, empiricalLocalObjective (f m) (ξ m) x := by
  simp [empiricalGlobalObjective, miniBatchAvg_def, smul_eq_mul]

/-- In the homogeneous data setting ($f_m \equiv f$, $\xi^m \equiv \xi$, $M > 0$), the global
objective equals the common local objective $F_m = F$. -/
theorem empiricalGlobalObjective_homogeneous (hM : 0 < M)
    (f : EuclideanSpace ℝ (Fin d) → Z → ℝ) (ξ : Fin n → Z)
    (x : EuclideanSpace ℝ (Fin d)) :
    empiricalGlobalObjective (M := M) (fun _ ↦ f) (fun _ ↦ ξ) x =
      empiricalLocalObjective f ξ x := by
  have hne : (Finset.univ : Finset (Fin M)).Nonempty := by
    have : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
    exact Finset.univ_nonempty
  simpa [empiricalGlobalObjective] using miniBatchAvg_const hne (empiricalLocalObjective f ξ x)

/-- Minibatch gradient estimator $\nabla F_{\mathcal{B}}(x) = \frac{1}{|\mathcal{B}|}
\sum_{i \in \mathcal{B}} \nabla_x f(x; \xi_i)$ corresponding to `\label{eqn:batch_grad}`. -/
noncomputable def localBatchGrad
    (f : EuclideanSpace ℝ (Fin d) → Z → ℝ) (ξ : Fin n → Z) (B : Finset (Fin n))
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  miniBatchAvg (fun i ↦ gradient (fun y ↦ f y (ξ i)) x) B

theorem localBatchGrad_def
    (f : EuclideanSpace ℝ (Fin d) → Z → ℝ) (ξ : Fin n → Z) (B : Finset (Fin n))
    (x : EuclideanSpace ℝ (Fin d)) :
    localBatchGrad f ξ B x =
      (#B : ℝ)⁻¹ • ∑ i ∈ B, gradient (fun y ↦ f y (ξ i)) x := by
  rw [localBatchGrad, miniBatchAvg_def]

@[simp]
theorem localBatchGrad_empty
    (f : EuclideanSpace ℝ (Fin d) → Z → ℝ) (ξ : Fin n → Z)
    (x : EuclideanSpace ℝ (Fin d)) :
    localBatchGrad f ξ ∅ x = 0 := by
  simp [localBatchGrad]

@[simp]
theorem localBatchGrad_singleton
    (f : EuclideanSpace ℝ (Fin d) → Z → ℝ) (ξ : Fin n → Z) (i : Fin n)
    (x : EuclideanSpace ℝ (Fin d)) :
    localBatchGrad f ξ {i} x = gradient (fun y ↦ f y (ξ i)) x := by
  simp [localBatchGrad]

/-- Full-batch evaluation of `localBatchGrad` recovers the exact gradient of
`empiricalLocalObjective` whenever every per-sample loss is differentiable at `x`. -/
theorem gradient_empiricalLocalObjective
    (f : EuclideanSpace ℝ (Fin d) → Z → ℝ) (ξ : Fin n → Z)
    {x : EuclideanSpace ℝ (Fin d)}
    (hf : ∀ i : Fin n, DifferentiableAt ℝ (fun y ↦ f y (ξ i)) x) :
    gradient (empiricalLocalObjective f ξ) x = localBatchGrad f ξ Finset.univ x := by
  let D := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
  have hsum_raw : HasFDerivAt (∑ i ∈ (Finset.univ : Finset (Fin n)), fun y ↦ f y (ξ i))
      (∑ i ∈ (Finset.univ : Finset (Fin n)), D (gradient (fun y ↦ f y (ξ i)) x)) x :=
    HasFDerivAt.sum fun i _ ↦ (hf i).hasGradientAt.hasFDerivAt
  have hfn : (∑ i ∈ (Finset.univ : Finset (Fin n)), fun y ↦ f y (ξ i)) =
      fun y ↦ ∑ i : Fin n, f y (ξ i) := by ext y; simp
  rw [hfn, ← map_sum] at hsum_raw
  have hmul : HasFDerivAt (fun y ↦ (n : ℝ)⁻¹ • ∑ i : Fin n, f y (ξ i))
      ((n : ℝ)⁻¹ • D (∑ i : Fin n, gradient (fun y ↦ f y (ξ i)) x)) x :=
    hsum_raw.const_smul (n : ℝ)⁻¹
  rw [← map_smul] at hmul
  simp only [smul_eq_mul] at hmul
  have hgrad : HasGradientAt (fun y ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f y (ξ i))
      ((n : ℝ)⁻¹ • ∑ i : Fin n, gradient (fun y ↦ f y (ξ i)) x) x :=
    hasGradientAt_iff_hasFDerivAt.mpr hmul
  have heq : empiricalLocalObjective f ξ = fun y ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f y (ξ i) := by
    ext y
    exact empiricalLocalObjective_def f ξ y
  rw [heq, hgrad.gradient, localBatchGrad_def]
  simp

/-- Uniform without-replacement sampling of a minibatch of size $1 \le b \le n$ is an unbiased
estimator of the full empirical local gradient. -/
theorem localBatchGrad_powersetCard_avg_eq
    (f : EuclideanSpace ℝ (Fin d) → Z → ℝ) (ξ : Fin n → Z)
    {b : ℕ} (hb1 : 1 ≤ b) (hbn : b ≤ n)
    {x : EuclideanSpace ℝ (Fin d)}
    (hf : ∀ i : Fin n, DifferentiableAt ℝ (fun y ↦ f y (ξ i)) x) :
    (Nat.choose n b : ℝ)⁻¹ •
        ∑ B ∈ (Finset.univ : Finset (Fin n)).powersetCard b, localBatchGrad f ξ B x =
      gradient (empiricalLocalObjective f ξ) x := by
  rw [gradient_empiricalLocalObjective f ξ hf]
  simpa [localBatchGrad] using
    (miniBatchAvg_powersetCard_eq (S := (Finset.univ : Finset (Fin n)))
      (hb1 := hb1) (hbS := by simpa using hbn)
      (fun i ↦ gradient (fun y ↦ f y (ξ i)) x))

end ProblemFormulation

/-! ### Section 3.2 & Appendix B: Minibatch SGD, Local SGD, and virtual averaged iterates -/

section Dynamics

variable {d M : ℕ}

/-- Synchronized data-parallel minibatch SGD iterate sequence $x_{k+1} = x_k - \alpha_k
\left(\frac{1}{M} \sum_{m=1}^M g_k^m(x_k)\right)$. -/
noncomputable def minibatchSGDIterate
    (x₀ : EuclideanSpace ℝ (Fin d)) (α : ℕ → ℝ)
    (G : ℕ → Fin M → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => x₀
  | k + 1 =>
      let xk := minibatchSGDIterate x₀ α G k
      xk - α k • ((M : ℝ)⁻¹ • ∑ m : Fin M, G k m xk)

@[simp]
theorem minibatchSGDIterate_zero
    (x₀ : EuclideanSpace ℝ (Fin d)) (α : ℕ → ℝ)
    (G : ℕ → Fin M → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    minibatchSGDIterate x₀ α G 0 = x₀ := by rfl

theorem minibatchSGDIterate_succ
    (x₀ : EuclideanSpace ℝ (Fin d)) (α : ℕ → ℝ)
    (G : ℕ → Fin M → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    minibatchSGDIterate x₀ α G (k + 1) =
      minibatchSGDIterate x₀ α G k -
        α k • ((M : ℝ)⁻¹ • ∑ m : Fin M, G k m (minibatchSGDIterate x₀ α G k)) := by rfl

/-- Single-index Local SGD iterate sequence $(x_k^m)$ from `\label{eqn:local_sgd}` driven by
evaluated local batch gradients $g_k^m$. -/
noncomputable def localSGDIterate
    (H : ℕ) (x₀ : EuclideanSpace ℝ (Fin d)) (α : ℕ → ℝ)
    (g : ℕ → Fin M → EuclideanSpace ℝ (Fin d)) :
    ℕ → Fin M → EuclideanSpace ℝ (Fin d)
  | 0, _ => x₀
  | k + 1, m =>
      if H ∣ (k + 1) then
        (M : ℝ)⁻¹ • ∑ m' : Fin M, (localSGDIterate H x₀ α g k m' - α k • g k m')
      else
        localSGDIterate H x₀ α g k m - α k • g k m

@[simp]
theorem localSGDIterate_zero
    (H : ℕ) (x₀ : EuclideanSpace ℝ (Fin d)) (α : ℕ → ℝ)
    (g : ℕ → Fin M → EuclideanSpace ℝ (Fin d)) (m : Fin M) :
    localSGDIterate H x₀ α g 0 m = x₀ := by rfl

theorem localSGDIterate_succ
    (H : ℕ) (x₀ : EuclideanSpace ℝ (Fin d)) (α : ℕ → ℝ)
    (g : ℕ → Fin M → EuclideanSpace ℝ (Fin d)) (k : ℕ) (m : Fin M) :
    localSGDIterate H x₀ α g (k + 1) m =
      if H ∣ (k + 1) then
        (M : ℝ)⁻¹ • ∑ m' : Fin M, (localSGDIterate H x₀ α g k m' - α k • g k m')
      else
        localSGDIterate H x₀ α g k m - α k • g k m := by rfl

/-- Feedback-form single-index Local SGD iterate sequence driven by state-dependent local batch
gradient maps $G_k^m : \mathbb{R}^d \to \mathbb{R}^d$. -/
noncomputable def localSGDBatchIterate
    (H : ℕ) (x₀ : EuclideanSpace ℝ (Fin d)) (α : ℕ → ℝ)
    (G : ℕ → Fin M → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    ℕ → Fin M → EuclideanSpace ℝ (Fin d)
  | 0, _ => x₀
  | k + 1, m =>
      let xk := localSGDBatchIterate H x₀ α G k
      if H ∣ (k + 1) then
        (M : ℝ)⁻¹ • ∑ m' : Fin M, (xk m' - α k • G k m' (xk m'))
      else
        xk m - α k • G k m (xk m)

@[simp]
theorem localSGDBatchIterate_zero
    (H : ℕ) (x₀ : EuclideanSpace ℝ (Fin d)) (α : ℕ → ℝ)
    (G : ℕ → Fin M → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (m : Fin M) :
    localSGDBatchIterate H x₀ α G 0 m = x₀ := by rfl

/-- Evaluating $G_k^m$ along `localSGDBatchIterate` reproduces `localSGDIterate` identically. -/
theorem localSGDBatchIterate_eq_localSGDIterate
    (H : ℕ) (x₀ : EuclideanSpace ℝ (Fin d)) (α : ℕ → ℝ)
    (G : ℕ → Fin M → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    localSGDBatchIterate H x₀ α G =
      localSGDIterate H x₀ α
        (fun k m ↦ G k m (localSGDBatchIterate H x₀ α G k m)) := by
  funext k m
  induction k generalizing m with
  | zero => rfl
  | succ k ih =>
      simp only [localSGDBatchIterate, localSGDIterate]
      split_ifs <;> simp [ih]

/-- Two-index communication-round Local SGD representation $(x_{k, h}^m)$ from
`\label{eqn:local_sgd_alt}` separating outer communication rounds $k$ and $H$ inner local steps. -/
noncomputable def localSGDRoundIterate
    (H : ℕ) (x₀ : EuclideanSpace ℝ (Fin d)) (αRound : ℕ → ℕ → ℝ)
    (GRound : ℕ → ℕ → Fin M → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    ℕ → ℕ → Fin M → EuclideanSpace ℝ (Fin d)
  | 0 => fun h ↦ Nat.rec (fun _ ↦ x₀)
      (fun s prev m ↦ prev m - αRound 0 s • GRound 0 s m (prev m)) h
  | k + 1 =>
      let prevRound := localSGDRoundIterate H x₀ αRound GRound k
      let sync : Fin M → EuclideanSpace ℝ (Fin d) :=
        fun _ ↦ (M : ℝ)⁻¹ • ∑ m' : Fin M, prevRound H m'
      fun h ↦ Nat.rec sync
        (fun s prev m ↦ prev m - αRound (k + 1) s • GRound (k + 1) s m (prev m)) h

@[simp]
theorem localSGDRoundIterate_zero_zero
    (H : ℕ) (x₀ : EuclideanSpace ℝ (Fin d)) (αRound : ℕ → ℕ → ℝ)
    (GRound : ℕ → ℕ → Fin M → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (m : Fin M) :
    localSGDRoundIterate H x₀ αRound GRound 0 0 m = x₀ := by rfl

@[simp]
theorem localSGDRoundIterate_succ_zero
    (H : ℕ) (x₀ : EuclideanSpace ℝ (Fin d)) (αRound : ℕ → ℕ → ℝ)
    (GRound : ℕ → ℕ → Fin M → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (k : ℕ) (m : Fin M) :
    localSGDRoundIterate H x₀ αRound GRound (k + 1) 0 m =
      (M : ℝ)⁻¹ • ∑ m' : Fin M, localSGDRoundIterate H x₀ αRound GRound k H m' := by rfl

@[simp]
theorem localSGDRoundIterate_succ_step
    (H : ℕ) (x₀ : EuclideanSpace ℝ (Fin d)) (αRound : ℕ → ℕ → ℝ)
    (GRound : ℕ → ℕ → Fin M → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (k h : ℕ) (m : Fin M) :
    localSGDRoundIterate H x₀ αRound GRound k (h + 1) m =
      localSGDRoundIterate H x₀ αRound GRound k h m -
        αRound k h • GRound k h m (localSGDRoundIterate H x₀ αRound GRound k h m) := by
  cases k <;> rfl

/-- Exact equivalence between the two-index communication-round Local SGD formulation
`\label{eqn:local_sgd_alt}` and the single-index formulation `\label{eqn:local_sgd}` for all
communication rounds $k \in \mathbb{N}$ and local steps $0 \le h < H$. -/
theorem localSGDRoundIterate_eq_localSGDBatchIterate
    {H : ℕ} (hH : 0 < H) (x₀ : EuclideanSpace ℝ (Fin d))
    (α : ℕ → ℝ)
    (G : ℕ → Fin M → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    ∀ k h : ℕ, h < H → ∀ m : Fin M,
      localSGDRoundIterate H x₀ (fun r s ↦ α (r * H + s))
          (fun r s ↦ G (r * H + s)) k h m =
        localSGDBatchIterate H x₀ α G (k * H + h) m := by
  have inner_step :
      ∀ (k : ℕ) (h0 : ∀ m : Fin M,
          localSGDRoundIterate H x₀ (fun r s ↦ α (r * H + s))
              (fun r s ↦ G (r * H + s)) k 0 m =
            localSGDBatchIterate H x₀ α G (k * H) m)
        (h : ℕ), h < H → ∀ m : Fin M,
        localSGDRoundIterate H x₀ (fun r s ↦ α (r * H + s))
            (fun r s ↦ G (r * H + s)) k h m =
          localSGDBatchIterate H x₀ α G (k * H + h) m := by
    intro k h0 h hh m
    induction h with
    | zero => simpa using h0 m
    | succ h ih =>
        have hh' : h < H := Nat.lt_of_succ_lt hh
        have hndvd : ¬ H ∣ (k * H + h + 1) := by
          intro hdvd
          have hmod : (k * H + (h + 1)) % H = 0 :=
            Nat.mod_eq_zero_of_dvd (by simpa [Nat.add_assoc] using hdvd)
          rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hh] at hmod
          omega
        rw [localSGDRoundIterate_succ_step, ih hh']
        have hidx : k * H + (h + 1) = (k * H + h) + 1 := by omega
        rw [hidx, localSGDBatchIterate]
        simp [hndvd]
  intro k
  induction k with
  | zero =>
      intro h hh m
      exact inner_step 0 (fun _ ↦ by simp) h hh m
  | succ k ih =>
      have hsync : ∀ m : Fin M,
          localSGDRoundIterate H x₀ (fun r s ↦ α (r * H + s))
              (fun r s ↦ G (r * H + s)) (k + 1) 0 m =
            localSGDBatchIterate H x₀ α G ((k + 1) * H) m := by
        intro m
        obtain ⟨H', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hH.ne'
        have hlast := ih H' (Nat.lt_succ_self H')
        have heq_idx : (k + 1) * (H' + 1) = (k * (H' + 1) + H') + 1 := by ring
        have hdvd : (H' + 1) ∣ (k * (H' + 1) + H' + 1) := by
          rw [← heq_idx]
          exact dvd_mul_left (H' + 1) (k + 1)
        rw [localSGDRoundIterate_succ_zero, heq_idx, localSGDBatchIterate]
        simp [hdvd, localSGDRoundIterate_succ_step, hlast]
      intro h hh m
      exact inner_step (k + 1) hsync h hh m

/-- Stochastic Local SGD iterate process $(x_k^m(\omega))$ generated on sample space $\Omega$ from
stochastic local batch gradients $g_k^m : \Omega \to \mathbb{R}^d$. -/
noncomputable def localSGDProcess {Ω : Type*}
    (H : ℕ) (x₀ : EuclideanSpace ℝ (Fin d)) (α : ℕ → ℝ)
    (g : ℕ → Fin M → Ω → EuclideanSpace ℝ (Fin d))
    (k : ℕ) (m : Fin M) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  localSGDIterate H x₀ α (fun j m' ↦ g j m' ω) k m

@[simp]
theorem localSGDProcess_zero {Ω : Type*}
    (H : ℕ) (x₀ : EuclideanSpace ℝ (Fin d)) (α : ℕ → ℝ)
    (g : ℕ → Fin M → Ω → EuclideanSpace ℝ (Fin d)) (m : Fin M) (ω : Ω) :
    localSGDProcess H x₀ α g 0 m ω = x₀ := by rfl

theorem localSGDProcess_succ {Ω : Type*}
    (H : ℕ) (x₀ : EuclideanSpace ℝ (Fin d)) (α : ℕ → ℝ)
    (g : ℕ → Fin M → Ω → EuclideanSpace ℝ (Fin d)) (k : ℕ) (m : Fin M) (ω : Ω) :
    localSGDProcess H x₀ α g (k + 1) m ω =
      if H ∣ (k + 1) then
        (M : ℝ)⁻¹ • ∑ m' : Fin M, (localSGDProcess H x₀ α g k m' ω - α k • g k m' ω)
      else
        localSGDProcess H x₀ α g k m ω - α k • g k m ω := by rfl

/-- Virtual averaged iterate sequence $\bar{x}_0 = x_0$,
$\bar{x}_{k+1} = \bar{x}_k - \alpha_k \bar{g}_k$ with $\bar{g}_k = \frac{1}{M} \sum_{m=1}^M g_k^m$
from `\label{eqn:xbar}`. -/
noncomputable def virtualAvgIterate
    (x₀ : EuclideanSpace ℝ (Fin d)) (α : ℕ → ℝ)
    (g : ℕ → Fin M → EuclideanSpace ℝ (Fin d)) :
    ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => x₀
  | k + 1 => virtualAvgIterate x₀ α g k - α k • ((M : ℝ)⁻¹ • ∑ m : Fin M, g k m)

@[simp]
theorem virtualAvgIterate_zero
    (x₀ : EuclideanSpace ℝ (Fin d)) (α : ℕ → ℝ)
    (g : ℕ → Fin M → EuclideanSpace ℝ (Fin d)) :
    virtualAvgIterate x₀ α g 0 = x₀ := by rfl

theorem virtualAvgIterate_succ
    (x₀ : EuclideanSpace ℝ (Fin d)) (α : ℕ → ℝ)
    (g : ℕ → Fin M → EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    virtualAvgIterate x₀ α g (k + 1) =
      virtualAvgIterate x₀ α g k - α k • ((M : ℝ)⁻¹ • ∑ m : Fin M, g k m) := by rfl

/-- Stochastic virtual averaged iterate process $\bar{x}_k(\omega)$ on sample space $\Omega$. -/
noncomputable def virtualAvgProcess {Ω : Type*}
    (x₀ : EuclideanSpace ℝ (Fin d)) (α : ℕ → ℝ)
    (g : ℕ → Fin M → Ω → EuclideanSpace ℝ (Fin d))
    (k : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  virtualAvgIterate x₀ α (fun j m' ↦ g j m' ω) k

@[simp]
theorem virtualAvgProcess_zero {Ω : Type*}
    (x₀ : EuclideanSpace ℝ (Fin d)) (α : ℕ → ℝ)
    (g : ℕ → Fin M → Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    virtualAvgProcess x₀ α g 0 ω = x₀ := by rfl

theorem virtualAvgProcess_succ {Ω : Type*}
    (x₀ : EuclideanSpace ℝ (Fin d)) (α : ℕ → ℝ)
    (g : ℕ → Fin M → Ω → EuclideanSpace ℝ (Fin d)) (k : ℕ) (ω : Ω) :
    virtualAvgProcess x₀ α g (k + 1) ω =
      virtualAvgProcess x₀ α g k ω - α k • ((M : ℝ)⁻¹ • ∑ m : Fin M, g k m ω) := by rfl

/-- Fundamental Local SGD conservation law: at every iteration $k \in \mathbb{N}$ (both local and
synchronization steps), the virtual iterate $\bar{x}_k$ equals the exact empirical mean
$\frac{1}{M} \sum_{m=1}^M x_k^m$ across the $M > 0$ workers. -/
theorem virtualAvgIterate_eq_worker_avg (hM : 0 < M)
    (H : ℕ) (x₀ : EuclideanSpace ℝ (Fin d)) (α : ℕ → ℝ)
    (g : ℕ → Fin M → EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    virtualAvgIterate x₀ α g k =
      (M : ℝ)⁻¹ • ∑ m : Fin M, localSGDIterate H x₀ α g k m := by
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  induction k with
  | zero =>
      simp [sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hM_ne]
  | succ k ih =>
      rw [virtualAvgIterate_succ, ih]
      simp only [localSGDIterate_succ]
      split_ifs with hdvd
      · have hconst : ∑ _m : Fin M,
            ((M : ℝ)⁻¹ • ∑ m' : Fin M, (localSGDIterate H x₀ α g k m' - α k • g k m')) =
            ∑ m' : Fin M, (localSGDIterate H x₀ α g k m' - α k • g k m') := by
          rw [sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
            smul_smul, mul_inv_cancel₀ hM_ne, one_smul]
        rw [hconst, sum_sub_distrib, smul_sub, ← smul_sum, smul_comm]
      · rw [sum_sub_distrib, smul_sub, ← smul_sum, smul_comm]

/-- At every synchronization step ($H \mid k$), all workers agree with the virtual averaged
iterate: $x_k^m = \bar{x}_k$. -/
theorem localSGDIterate_eq_virtualAvgIterate_of_dvd (hM : 0 < M)
    {H : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) (α : ℕ → ℝ)
    (g : ℕ → Fin M → EuclideanSpace ℝ (Fin d)) {k : ℕ} (hdvd : H ∣ k) (m : Fin M) :
    localSGDIterate H x₀ α g k m = virtualAvgIterate x₀ α g k := by
  cases k with
  | zero => rfl
  | succ k =>
      simp only [localSGDIterate_succ, hdvd, ↓reduceIte]
      rw [virtualAvgIterate_succ, virtualAvgIterate_eq_worker_avg hM H x₀ α g k,
        sum_sub_distrib, smul_sub, ← smul_sum, smul_comm]

/-- Between the most recent synchronization epoch anchor $H \lfloor k / H \rfloor$ and step $k$,
each worker's iterate evolves purely by local steps:
$x_k^m - \bar{x}_{H \lfloor k / H \rfloor} =
-\sum_{j = H \lfloor k / H \rfloor}^{k-1} \alpha_j g_j^m$. -/
theorem localSGDIterate_sub_epochStart_eq (hM : 0 < M) {H : ℕ} (hH : 0 < H)
    (x₀ : EuclideanSpace ℝ (Fin d)) (α : ℕ → ℝ)
    (g : ℕ → Fin M → EuclideanSpace ℝ (Fin d)) (k : ℕ) (m : Fin M) :
    localSGDIterate H x₀ α g k m - virtualAvgIterate x₀ α g (H * (k / H)) =
      -∑ j ∈ Finset.Ico (H * (k / H)) k, α j • g j m := by
  have hgeneral : ∀ n : ℕ, H * (k / H) ≤ n → n ≤ k →
      localSGDIterate H x₀ α g n m - virtualAvgIterate x₀ α g (H * (k / H)) =
        -∑ j ∈ Finset.Ico (H * (k / H)) n, α j • g j m := by
    intro n hlo hhi
    induction n with
    | zero =>
        have h0 : H * (k / H) = 0 := by omega
        simp [h0, localSGDIterate_eq_virtualAvgIterate_of_dvd hM x₀ α g (dvd_zero H) m]
    | succ n ih =>
        rcases eq_or_lt_of_le hlo with heq | hlt
        · rw [← heq]
          simp [localSGDIterate_eq_virtualAvgIterate_of_dvd hM x₀ α g (dvd_mul_right H (k / H)) m]
        · have hn_lo : H * (k / H) ≤ n := Nat.le_of_lt_succ hlt
          have hn_hi : n ≤ k := Nat.le_of_succ_le hhi
          have hlt_upper : n + 1 < H * (k / H + 1) := by
            have hk_lt : k < H * (k / H + 1) := by
              rw [mul_add, mul_one, mul_comm H (k / H)]
              exact Nat.lt_div_mul_add hH
            omega
          have hndvd : ¬ H ∣ (n + 1) := by
            rintro ⟨q, hq⟩
            have hq_gt : k / H < q := by
              by_contra hle
              push Not at hle
              have : H * q ≤ H * (k / H) := Nat.mul_le_mul_left H hle
              omega
            have : H * (k / H + 1) ≤ H * q := Nat.mul_le_mul_left H hq_gt
            omega
          simp only [localSGDIterate_succ, hndvd, ↓reduceIte]
          rw [sub_right_comm, ih hn_lo hn_hi, Finset.sum_Ico_succ_top hn_lo, neg_add,
            sub_eq_add_neg]
  exact hgeneral k (Nat.mul_div_le k H) le_rfl

end Dynamics

end Papers.arxiv_2406_13936
