module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wen Dong, Dongling Wang, "Mittag-Leffler
   stability of complete monotonicity-preserving schemes for time-dependent coefficients
   sub-diffusion equations", arXiv:2407.00893, https://arxiv.org/abs/2407.00893. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_00893.DiscreteBarriers

import Mathlib.Topology.Order.IntermediateValue

/-!
# Discrete Mittag-Leffler Stability of CM-Preserving Schemes

Formalizes Sections 3–4 of Wen Dong and Dongling Wang, *Mittag-Leffler stability of complete
monotonicity-preserving schemes for time-dependent coefficients sub-diffusion equations*
(arXiv:2407.00893, CC BY 4.0) under standard Lean axioms.

## Main declarations

- `l1Weight_of_pos`, `discreteCaputoDelta_l1Weight_eq`, `l1_isCMPreservingWeights`,
  `grunwaldCoeff_of_pos`, `hasSum_grunwaldCoeff_generating`, `grunwald_isCMPreservingWeights`,
  `cmPreservingWeights_properties`: L1 and Grünwald–Letnikov schemes and $\mathcal{CM}$-preserving
  weight properties (Examples 3.1–3.2, Eqs. `\eqref{coe-pro1}`–`\eqref{coe-pro2}`).
- `linearDiscreteSolution`, `linearDiscreteSolution_zero`, `linearDiscreteSolution_succ`,
  `linearDiscreteSolution_eq`, `existsUnique_nonneg_discreteSolution`: explicit linear recursion and
  existence/uniqueness of nonnegative discrete solutions.
- `homogeneous_ml_stability`: uniform two-sided Mittag-Leffler decay for the homogeneous scheme
  (Theorem 4.1).
- `nonhomogeneous_ml_upper_le`, `nonhomogeneous_ml_upper`,
  `nonhomogeneous_lower_bound_counterexample_sign`,
  `nonhomogeneous_lower_bound_counterexample_pos`, `nonhomogeneous_ml_stability_large_init`,
  `nonhomogeneous_ml_stability_of_nonneg_source`: non-homogeneous upper bound, counterexamples to
  the unquantified lower bound, and repaired two-sided bounds (Theorem 4.2).
- `discreteCaputo_lp_norm_ineq`, `pde_semidiscrete_ml_decay`, `pde_semidiscrete_ml_decay_witness`:
  discrete $L^s$-norm inequality (Lemma 4.2, $s > 1$), semi-discrete PDE decay (Theorem 4.3), and
  non-vacuity witness.

## Source correspondence & errata (`CM-preserving_final.tex`, Sections 3–4)
Examples `\ref{exp1}`, `\ref{exp2}`, Eqs. `\eqref{coe-pro1}`, `\eqref{coe-pro2}`,
Lemma `\ref{dis-com-prin}` (Lemma 4.1), Theorem `\ref{uni-decay}` (Theorem 4.1),
Theorem `\ref{dis-nonli-f}` (Theorem 4.2), Lemma `\ref{num-dut}` (Lemma 4.2),
Theorem `\ref{t42}` (Theorem 4.3).
Errata: (1) Theorem 4.1 implicitly assumes small $\tau^{\alpha+\beta}$ ($n_1, n_2 \ge 1$);
taking $n_1 = 0$ / $n_2 = 0$ above threshold yields the uniform bound for all $\tau > 0$.
(2) Theorem 4.2 inherits the assumptions of Theorem `\ref{t-nonli-f}`, under which the
unquantified lower bound fails in general (both sign-changing and strictly positive solutions
witness this); in its proof, line 693 overwrites $\varphi_0^\gamma$ and defines $t_{n_3}$ via
$\min$ with $\ge$, line 717 writes $C_3\varphi_0$ instead of $\nu\varphi_0^\gamma$, and line 759
cites Theorem `\ref{uni-decay}` instead of Lemma `\ref{dis-com-prin}`. Repaired lower bounds hold
under a large initial-datum threshold or $f_n \ge 0$. (3) Theorem 4.3 omits $\nu t_n^\beta / C_N$ in
line 800 and writes $C_N \nu$ instead of $\nu / C_N$ in line 806.
-/

@[expose] public section

open MeasureTheory NumericalAnalysis Set Filter
open scoped ENNReal Topology

namespace Papers.arxiv_2407_00893

section SchemesAndWeights

/-- Explicit formula for the L1 scheme weights at indices $k \ge 1$. -/
theorem l1Weight_of_pos (α : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    l1Weight α k =
      (((k : ℝ) + 1) ^ (1 - α) - 2 * (k : ℝ) ^ (1 - α) + ((k : ℝ) - 1) ^ (1 - α)) /
        Real.Gamma (2 - α) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [l1Weight_succ]; push_cast
  rw [show (m : ℝ) + 1 + 1 = (m : ℝ) + 2 by ring, show (m : ℝ) + 1 - 1 = (m : ℝ) by ring]

/-- Boundary weights $\delta_n$ of the L1 scheme for $n \ge 1$ when $\alpha < 1$. -/
theorem discreteCaputoDelta_l1Weight_eq {α : ℝ} (hα : α < 1) {n : ℕ} (hn : 1 ≤ n) :
    discreteCaputoDelta (l1Weight α) n =
      (((n : ℝ) - 1) ^ (1 - α) - (n : ℝ) ^ (1 - α)) / Real.Gamma (2 - α) :=
  NumericalAnalysis.discreteCaputoDelta_l1Weight hα hn

/-- The classical L1 weights are $\mathcal{CM}$-preserving for $\alpha \in (0, 1)$. -/
theorem l1_isCMPreservingWeights {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    IsCMPreservingWeights (l1Weight α) α :=
  NumericalAnalysis.isCMPreservingWeights_l1Weight hα₀ hα₁

/-- Recurrence for the Grünwald–Letnikov weights at indices $k \ge 1$. -/
theorem grunwaldCoeff_of_pos (α : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    grunwaldCoeff α k = (1 - (α + 1) / (k : ℝ)) * grunwaldCoeff α (k - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [Nat.add_sub_cancel, grunwaldCoeff_succ]; push_cast; rfl

/-- Generating function $(1 - z)^\alpha = \sum_{k=0}^\infty \omega_k z^k$ on the open unit disk. -/
theorem hasSum_grunwaldCoeff_generating (α : ℝ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun k : ℕ ↦ (grunwaldCoeff α k : ℂ) * z ^ k) ((1 - z) ^ (α : ℂ)) :=
  NumericalAnalysis.hasSum_grunwaldCoeff α hz

/-- The Grünwald–Letnikov weights are $\mathcal{CM}$-preserving for $\alpha \in (0, 1)$. -/
theorem grunwald_isCMPreservingWeights {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    IsCMPreservingWeights (grunwaldCoeff α) α :=
  NumericalAnalysis.isCMPreservingWeights_grunwaldCoeff hα₀ hα₁

/-- Summary of monotonicity, conservation, and two-sided algebraic decay properties for any
$\mathcal{CM}$-preserving weight sequence $\omega$ of order $\alpha \in (0, 1)$. -/
theorem cmPreservingWeights_properties {ω : ℕ → ℝ} {α : ℝ}
    (hω : IsCMPreservingWeights ω α) :
    (0 < ω 0 ∧ StrictMonoOn ω (Set.Ici 1) ∧ ∀ k : ℕ, 1 ≤ k → ω k < 0) ∧
      HasSum ω 0 ∧
      ∃ C₃ C₄ : ℝ, 0 < C₃ ∧ C₃ ≤ C₄ ∧
        ∀ n : ℕ, 1 ≤ n →
          C₃ / (n : ℝ) ^ (1 + α) ≤ |ω n| ∧ |ω n| ≤ C₄ / (n : ℝ) ^ (1 + α) ∧
          C₃ / (n : ℝ) ^ α ≤ |discreteCaputoDelta ω n| ∧
            |discreteCaputoDelta ω n| ≤ C₄ / (n : ℝ) ^ α ∧
          C₃ / (n : ℝ) ^ α ≤ ∑' k : ℕ, |ω (n + k)| ∧
            ∑' k : ℕ, |ω (n + k)| ≤ C₄ / (n : ℝ) ^ α := by
  refine ⟨⟨hω.w0_pos, hω.wk_strictMono, hω.wk_neg⟩, hω.hasSum_zero, ?_⟩
  obtain ⟨C₃, C₄, hC₃, hC₃₄, hbd⟩ := hω.exists_bounds
  refine ⟨C₃, C₄, hC₃, hC₃₄, fun n hn ↦ ?_⟩
  obtain ⟨hw1, hw2, hd1, hd2⟩ := hbd n hn
  rw [← hω.abs_discreteCaputoDelta_eq_tsum_abs hn]
  exact ⟨hw1, hw2, hd1, hd2, hd1, hd2⟩

end SchemesAndWeights

section DiscreteSolutions

/-- Explicit recursive discrete solution for the linear ($\gamma = 1$) variable-coefficient scheme
$\mathcal{D}_\tau^\alpha y_n + \nu t_n^\beta y_n = f_n$ with initial value $y_0$. -/
noncomputable def linearDiscreteSolution (ω : ℕ → ℝ) (α τ ν β y₀ : ℝ) (f : ℕ → ℝ) :
    ℕ → ℝ
  | 0 => y₀
  | n + 1 =>
    (-(discreteCaputoDelta ω (n + 1) * y₀ +
        ∑ k ∈ Finset.range n,
          ω (k + 1) * linearDiscreteSolution ω α τ ν β y₀ f (n - k)) +
        τ ^ α * f (n + 1)) /
      (ω 0 + ν * τ ^ α * (((n + 1 : ℕ) : ℝ) * τ) ^ β)
termination_by n => n
decreasing_by exact Nat.lt_succ_of_le (Nat.sub_le _ _)

/-- Initial condition for `linearDiscreteSolution`. -/
@[simp, grind =]
lemma linearDiscreteSolution_zero (ω : ℕ → ℝ) (α τ ν β y₀ : ℝ) (f : ℕ → ℝ) :
    linearDiscreteSolution ω α τ ν β y₀ f 0 = y₀ := by rw [linearDiscreteSolution]

/-- Step recurrence for `linearDiscreteSolution`. -/
lemma linearDiscreteSolution_succ (ω : ℕ → ℝ) (α τ ν β y₀ : ℝ) (f : ℕ → ℝ) (n : ℕ) :
    linearDiscreteSolution ω α τ ν β y₀ f (n + 1) =
      (-(discreteCaputoDelta ω (n + 1) * y₀ +
          ∑ k ∈ Finset.range n,
            ω (k + 1) * linearDiscreteSolution ω α τ ν β y₀ f (n - k)) +
          τ ^ α * f (n + 1)) /
        (ω 0 + ν * τ ^ α * (((n + 1 : ℕ) : ℝ) * τ) ^ β) := by rw [linearDiscreteSolution]

/-- The sequence `linearDiscreteSolution` solves the linear discrete equation
$\mathcal{D}_\tau^\alpha y_n + \nu t_n^\beta y_n = f_n$ for all $n \ge 1$. -/
theorem linearDiscreteSolution_eq {ω : ℕ → ℝ} {α : ℝ} (hω : IsCMPreservingWeights ω α)
    {τ ν : ℝ} (hτ : 0 < τ) (hν : 0 < ν) (β y₀ : ℝ) (f : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    discreteCaputo ω α τ (linearDiscreteSolution ω α τ ν β y₀ f) n +
        ν * ((n : ℝ) * τ) ^ β * linearDiscreteSolution ω α τ ν β y₀ f n =
      f n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  let y := linearDiscreteSolution ω α τ ν β y₀ f
  have hden : 0 < ω 0 + ν * τ ^ α * (((m + 1 : ℕ) : ℝ) * τ) ^ β :=
    add_pos_of_pos_of_nonneg hω.w0_pos (mul_nonneg (mul_nonneg hν.le (Real.rpow_nonneg hτ.le α))
      (Real.rpow_nonneg (mul_pos (Nat.cast_pos.mpr (Nat.succ_pos m)) hτ).le β))
  have hτ_pos : 0 < τ ^ α := Real.rpow_pos_of_pos hτ α
  have hy_eq : (ω 0 + ν * τ ^ α * (((m + 1 : ℕ) : ℝ) * τ) ^ β) * y (m + 1) =
      -(discreteCaputoDelta ω (m + 1) * y₀ +
          ∑ k ∈ Finset.range m, ω (k + 1) * y (m - k)) + τ ^ α * f (m + 1) := by
    dsimp only [y]; rw [linearDiscreteSolution_succ]; exact mul_div_cancel₀ _ hden.ne'
  rw [discreteCaputo_eq_delta_add_sum, smul_eq_mul, smul_eq_mul, linearDiscreteSolution_zero,
    Real.rpow_neg hτ.le α]
  have hsum : ∑ k ∈ Finset.range (m + 1), ω k • y (m + 1 - k) =
      ω 0 * y (m + 1) + ∑ k ∈ Finset.range m, ω (k + 1) * y (m - k) := by
    rw [Finset.sum_range_succ', Nat.sub_zero, smul_eq_mul, add_comm]
    simp only [Nat.succ_sub_succ_eq_sub, smul_eq_mul]
  rw [hsum]
  calc (τ ^ α)⁻¹ * (discreteCaputoDelta ω (m + 1) * y₀ +
          (ω 0 * y (m + 1) + ∑ k ∈ Finset.range m, ω (k + 1) * y (m - k))) +
        ν * (((m + 1 : ℕ) : ℝ) * τ) ^ β * y (m + 1)
      = (τ ^ α)⁻¹ * (discreteCaputoDelta ω (m + 1) * y₀ +
          ∑ k ∈ Finset.range m, ω (k + 1) * y (m - k) +
          (ω 0 + ν * τ ^ α * (((m + 1 : ℕ) : ℝ) * τ) ^ β) * y (m + 1)) := by field_simp; ring
    _ = (τ ^ α)⁻¹ * (τ ^ α * f (m + 1)) := by rw [hy_eq]; ring_nf
    _ = f (m + 1) := by field_simp

private lemma exists_nonnegStep_root {w₀ c γ rhs : ℝ} (hw₀ : 0 < w₀) (hc : 0 ≤ c) (hγ : 0 < γ)
    (hrhs : 0 < rhs) : ∃ x ∈ Set.Icc 0 (rhs / w₀), w₀ * x + c * x ^ γ = rhs := by
  let g : ℝ → ℝ := fun x ↦ w₀ * x + c * x ^ γ
  have hcont : ContinuousOn g (Set.Icc 0 (rhs / w₀)) :=
    ((continuous_const.mul continuous_id).add
      (continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr hγ.le))).continuousOn
  have hgR : rhs ≤ g (rhs / w₀) := by
    dsimp only [g]; linarith [mul_div_cancel₀ rhs hw₀.ne',
      mul_nonneg hc (Real.rpow_nonneg (div_nonneg hrhs.le hw₀.le) γ)]
  simpa [Set.mem_image] using intermediate_value_Icc (div_nonneg hrhs.le hw₀.le) hcont
    ⟨(by simp [g, Real.zero_rpow hγ.ne'] : g 0 = 0).symm ▸ hrhs.le, hgR⟩

private noncomputable def nonnegStep (w₀ c γ rhs : ℝ) : ℝ :=
  if h : 0 < w₀ ∧ 0 ≤ c ∧ 0 < γ ∧ 0 < rhs then
    Classical.choose (exists_nonnegStep_root h.1 h.2.1 h.2.2.1 h.2.2.2)
  else 0

private lemma nonnegStep_spec {w₀ c γ rhs : ℝ} (hw₀ : 0 < w₀) (hc : 0 ≤ c) (hγ : 0 < γ)
    (hrhs : 0 < rhs) :
    nonnegStep w₀ c γ rhs ∈ Set.Icc 0 (rhs / w₀) ∧
      w₀ * nonnegStep w₀ c γ rhs + c * (nonnegStep w₀ c γ rhs) ^ γ = rhs := by
  classical
  dsimp only [nonnegStep]
  split_ifs with h
  · exact Classical.choose_spec (exists_nonnegStep_root h.1 h.2.1 h.2.2.1 h.2.2.2)
  · exact absurd ⟨hw₀, hc, hγ, hrhs⟩ h

/-- Existence and uniqueness of a nonnegative discrete solution for every $\gamma > 0$,
step size $\tau > 0$, initial datum $y_0 > 0$, and nonnegative forcing $f_n \ge 0$. -/
theorem existsUnique_nonneg_discreteSolution {ω : ℕ → ℝ} {α : ℝ}
    (hω : IsCMPreservingWeights ω α) {τ ν γ y₀ : ℝ} (hτ : 0 < τ) (hν : 0 < ν)
    (hγ : 0 < γ) (hy₀ : 0 < y₀) (β : ℝ) {f : ℕ → ℝ} (hf : ∀ n : ℕ, 1 ≤ n → 0 ≤ f n) :
    ∃! y : ℕ → ℝ,
      y 0 = y₀ ∧ (∀ n : ℕ, 0 ≤ y n) ∧
        ∀ n : ℕ, 1 ≤ n →
          discreteCaputo ω α τ y n + ν * ((n : ℝ) * τ) ^ β * (y n) ^ γ = f n := by
  let step : ∀ n : ℕ, (Fin n → ℝ) → ℝ := fun n prev ↦
    if n = 0 then y₀
    else nonnegStep (ω 0) (ν * τ ^ α * ((n : ℝ) * τ) ^ β) γ
      (-(discreteCaputoDelta ω n * y₀ +
        ∑ k : Fin (n - 1), ω (k.1 + 1) * prev ⟨n - 1 - k.1, by omega⟩) + τ ^ α * f n)
  let y : ℕ → ℝ := fun n ↦ Nat.strongRecOn (motive := fun _ ↦ ℝ) n fun m rec ↦
    step m fun i ↦ rec i.1 i.2
  have hy_unfold : ∀ n, y n = step n fun i ↦ y i.1 := fun n ↦ by
    dsimp only [y]; rw [Nat.strongRecOn_eq]
  have hy_prop : ∀ n : ℕ, 0 ≤ y n ∧ (n = 0 → y n = y₀) ∧
      (1 ≤ n → discreteCaputo ω α τ y n + ν * ((n : ℝ) * τ) ^ β * (y n) ^ γ = f n) := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases eq_or_ne n 0 with rfl | hn0
      · have h0 : y 0 = y₀ := by rw [hy_unfold 0]; simp [step]
        exact ⟨h0.symm ▸ hy₀.le, fun _ ↦ h0, fun h1 ↦ by omega⟩
      · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
        have hτ_pos : 0 < τ ^ α := Real.rpow_pos_of_pos hτ α
        have hsum_nonpos : ∑ k : Fin (n - 1), ω (k.1 + 1) * y (n - 1 - k.1) ≤ 0 :=
          Finset.sum_nonpos fun k _ ↦ mul_nonpos_of_nonpos_of_nonneg
            (hω.wk_neg (k.1 + 1) (by omega)).le (ih (n - 1 - k.1) (by omega)).1
        have hrhs : 0 < -(discreteCaputoDelta ω n * y₀ +
            ∑ k : Fin (n - 1), ω (k.1 + 1) * y (n - 1 - k.1)) + τ ^ α * f n := by
          linarith [neg_pos.mpr (mul_neg_of_neg_of_pos (hω.discreteCaputoDelta_neg hn1) hy₀),
            mul_nonneg hτ_pos.le (hf n hn1)]
        have hy_step : y n = nonnegStep (ω 0) (ν * τ ^ α * ((n : ℝ) * τ) ^ β) γ
            (-(discreteCaputoDelta ω n * y₀ +
              ∑ k : Fin (n - 1), ω (k.1 + 1) * y (n - 1 - k.1)) + τ ^ α * f n) := by
          rw [hy_unfold n]; dsimp only [step]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hn0]
        obtain ⟨hy_mem, hy_spec⟩ := nonnegStep_spec hω.w0_pos
          (mul_nonneg (mul_nonneg hν.le hτ_pos.le) (Real.rpow_nonneg (mul_pos
            (Nat.cast_pos.mpr hn1) hτ).le β)) hγ hrhs
        rw [← hy_step] at hy_mem hy_spec
        refine ⟨hy_mem.1, fun h0 ↦ absurd h0 hn0, fun _ ↦ ?_⟩
        rw [discreteCaputo_eq_delta_add_sum, smul_eq_mul, smul_eq_mul, (ih 0 (by omega)).2.1 rfl,
          Real.rpow_neg hτ.le α]
        have hsplit : ∑ k ∈ Finset.range n, ω k • y (n - k) =
            ω 0 * y n + ∑ k : Fin (n - 1), ω (k.1 + 1) * y (n - 1 - k.1) := by
          obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn1
          rw [Finset.sum_range_succ', Nat.sub_zero, smul_eq_mul, add_comm, Nat.add_sub_cancel,
            Fin.sum_univ_eq_sum_range (fun k ↦ ω (k + 1) * y (m - k)) m]
          simp only [Nat.succ_sub_succ_eq_sub, smul_eq_mul]
        rw [hsplit]
        calc (τ ^ α)⁻¹ * (discreteCaputoDelta ω n * y₀ +
              (ω 0 * y n + ∑ k : Fin (n - 1), ω (k.1 + 1) * y (n - 1 - k.1))) +
            ν * ((n : ℝ) * τ) ^ β * (y n) ^ γ
            = (τ ^ α)⁻¹ * (discreteCaputoDelta ω n * y₀ +
                ∑ k : Fin (n - 1), ω (k.1 + 1) * y (n - 1 - k.1) +
                (ω 0 * y n + ν * τ ^ α * ((n : ℝ) * τ) ^ β * (y n) ^ γ)) := by field_simp; ring
          _ = (τ ^ α)⁻¹ * (τ ^ α * f n) := by rw [hy_spec]; ring_nf
          _ = f n := by field_simp
  refine ⟨y, ⟨(hy_prop 0).2.1 rfl, fun n ↦ (hy_prop n).1, fun n hn ↦ (hy_prop n).2.2 hn⟩, ?_⟩
  intro z ⟨hz0, hz_nn, hzeq⟩; ext n; have hy0 : y 0 = y₀ := (hy_prop 0).2.1 rfl
  exact le_antisymm
    (discreteComparison_rpow_le hω hτ hν hγ β hz_nn (fun k ↦ (hy_prop k).1)
      (by rw [hz0, hy0]) (fun k hk ↦ by rw [hzeq k hk, (hy_prop k).2.2 hk]) n)
    (discreteComparison_rpow_le hω hτ hν hγ β (fun k ↦ (hy_prop k).1) hz_nn
      (by rw [hz0, hy0]) (fun k hk ↦ by rw [hzeq k hk, (hy_prop k).2.2 hk]) n)

end DiscreteSolutions

section HomogeneousDecay

/-- Uniform discrete Mittag-Leffler stability for the homogeneous variable-coefficient
$\mathcal{CM}$-preserving scheme
$\mathcal{D}_\tau^\alpha y_n + \nu t_n^\beta y_n^\gamma = 0$: there exist constants
$C_5, C_6 > 0$ independent of $n$ and $\tau$ such that for all step sizes $\tau > 0$ and all
$n \in \mathbb{N}$, $C_5 / (1 + t_n^{(\alpha+\beta)/\gamma}) \le y_n \le
C_6 / (1 + t_n^{(\alpha+\beta)/\gamma})$. -/
theorem homogeneous_ml_stability {ω : ℕ → ℝ} {α β γ ν y₀ : ℝ}
    (hω : IsCMPreservingWeights ω α) (hβ : -α < β) (hγ : 0 < γ) (hν : 0 < ν) (hy₀ : 0 < y₀) :
    ∃ C₅ > 0, ∃ C₆ > 0,
      ∀ τ > 0, ∀ y : ℕ → ℝ,
        y 0 = y₀ → (∀ n : ℕ, 0 ≤ y n) →
        (∀ n : ℕ, 1 ≤ n →
          discreteCaputo ω α τ y n + ν * ((n : ℝ) * τ) ^ β * (y n) ^ γ = 0) →
        ∀ n : ℕ, C₅ / (1 + ((n : ℝ) * τ) ^ ((α + β) / γ)) ≤ y n ∧
          y n ≤ C₆ / (1 + ((n : ℝ) * τ) ^ ((α + β) / γ)) := by
  obtain ⟨C₃, C₄, hC₃_pos, hC₃₄, hbd⟩ := hω.exists_bounds
  have hq : 0 < α + β := by linarith
  obtain ⟨C₅, hC₅_pos, hsub⟩ := exists_subsolution_barrier hω hC₃_pos
    (fun n hn ↦ (hbd n hn).2.2.1) hq hγ hν hy₀ le_rfl (by positivity) (by rw [mul_zero]; positivity)
  obtain ⟨C₆, hC₆_pos, hsup⟩ := exists_supersolution_barrier hω (hC₃_pos.trans_le hC₃₄)
    (fun n hn ↦ (hbd n hn).2.2.2) hq hγ hν hy₀ le_rfl (by positivity)
  refine ⟨C₅, hC₅_pos, C₆, hC₆_pos, fun τ hτ y hy0 hy_nn hy_eq n ↦ ?_⟩
  obtain ⟨u, hu0, hu_pos, hu_bd, hu_sub⟩ := hsub τ hτ
  obtain ⟨w, hw0, hw_pos, hw_bd, hw_sup⟩ := hsup τ hτ
  have hq_sub : α + β - α = β := by ring
  have huy := discreteComparison_rpow_le hω hτ hν hγ β (fun k ↦ (hu_pos k).le) hy_nn (by linarith)
    fun k hk ↦ by
      have h1 := hu_sub k hk; simp only [hq_sub, zero_mul, zero_div, neg_zero] at h1
      linarith [hy_eq k hk]
  have hyw := discreteComparison_rpow_le hω hτ hν hγ β hy_nn (fun k ↦ (hw_pos k).le) (by linarith)
    fun k hk ↦ by
      have h1 := hw_sup k hk; simp only [hq_sub, zero_mul, zero_div] at h1
      linarith [hy_eq k hk]
  exact ⟨(hu_bd n).trans (huy n), (hyw n).trans (hw_bd n)⟩

end HomogeneousDecay

section NonhomogeneousDecay

/-- Unconditional upper decay estimate for nonnegative discrete subsolutions satisfying
$\mathcal{D}_\tau^\alpha \varphi_n + \nu t_n^\beta \varphi_n^\gamma \le
K t_n^\beta / (t_n + 1)^{\alpha+\beta}$ with $0 \le \varphi_0 \le \varphi_0^{\mathrm{bd}}$:
the constant $C_6 > 0$ is independent of $n$, $\tau > 0$, $\varphi$, and $f$. -/
theorem nonhomogeneous_ml_upper_le {ω : ℕ → ℝ} {α β γ ν K φ₀_bd : ℝ}
    (hω : IsCMPreservingWeights ω α) (hβ : -α < β) (hγ : 0 < γ) (hν : 0 < ν)
    (hK : 0 < K) (hφ₀ : 0 < φ₀_bd) :
    ∃ C₆ > 0,
      ∀ τ > 0, ∀ φ : ℕ → ℝ, φ 0 ≤ φ₀_bd → (∀ n : ℕ, 0 ≤ φ n) →
        (∀ n : ℕ, 1 ≤ n →
          discreteCaputo ω α τ φ n + ν * ((n : ℝ) * τ) ^ β * (φ n) ^ γ ≤
            K * ((n : ℝ) * τ) ^ β / ((n : ℝ) * τ + 1) ^ (α + β)) →
        ∀ n : ℕ, φ n ≤ C₆ / (1 + ((n : ℝ) * τ) ^ ((α + β) / γ)) := by
  obtain ⟨_, C₄, hC₃_pos, hC₃₄, hbd⟩ := hω.exists_bounds; have hq : 0 < α + β := by linarith
  let M := max φ₀_bd ((K / ν) ^ (1 / γ))
  have hM_pos : 0 < M := lt_of_lt_of_le hφ₀ (le_max_left _ _)
  obtain ⟨C₆, hC₆_pos, hsup⟩ := exists_supersolution_barrier hω (hC₃_pos.trans_le hC₃₄)
    (fun n hn ↦ (hbd n hn).2.2.2) hq hγ hν hM_pos hK.le
    (le_mul_rpow_of_div_rpow_le hK.le hν hγ (le_max_right _ _))
  refine ⟨C₆, hC₆_pos, fun τ hτ φ hφ0 hφ_nn hφ_ineq n ↦ ?_⟩
  obtain ⟨w, hw0, hw_pos, hw_bd, hw_sup⟩ := hsup τ hτ
  have hq_sub : α + β - α = β := by ring
  exact ((discreteComparison_rpow_le hω hτ hν hγ β hφ_nn (fun k ↦ (hw_pos k).le)
    (hφ0.trans ((le_max_left _ _).trans hw0)) fun k hk ↦ by
      have h1 := hw_sup k hk; rw [hq_sub] at h1; exact (hφ_ineq k hk).trans h1) n).trans (hw_bd n)

/-- Unconditional upper decay estimate for the non-homogeneous $\mathcal{CM}$-preserving scheme
$\mathcal{D}_\tau^\alpha \varphi_n + \nu t_n^\beta \varphi_n^\gamma = f_n$ under
$|f_n| \le K t_n^\beta / (t_n + 1)^{\alpha+\beta}$. -/
theorem nonhomogeneous_ml_upper {ω : ℕ → ℝ} {α β γ ν K φ₀ : ℝ}
    (hω : IsCMPreservingWeights ω α) (hβ : -α < β) (hγ : 0 < γ) (hν : 0 < ν)
    (hK : 0 < K) (hφ₀ : 0 < φ₀) :
    ∃ C₆ > 0,
      ∀ τ > 0, ∀ φ f : ℕ → ℝ, φ 0 = φ₀ → (∀ n : ℕ, 0 ≤ φ n) →
        (∀ n : ℕ, 1 ≤ n → |f n| ≤ K * ((n : ℝ) * τ) ^ β / ((n : ℝ) * τ + 1) ^ (α + β)) →
        (∀ n : ℕ, 1 ≤ n →
          discreteCaputo ω α τ φ n + ν * ((n : ℝ) * τ) ^ β * (φ n) ^ γ = f n) →
        ∀ n : ℕ, φ n ≤ C₆ / (1 + ((n : ℝ) * τ) ^ ((α + β) / γ)) := by
  obtain ⟨C₆, hC₆_pos, hbd⟩ := nonhomogeneous_ml_upper_le hω hβ hγ hν hK hφ₀
  refine ⟨C₆, hC₆_pos, fun τ hτ φ f h0 hnn hf heq n ↦
    hbd τ hτ φ h0.le hnn (fun k hk ↦ (heq k hk).le.trans ((le_abs_self _).trans (hf k hk))) n⟩

/-- Sign-changing counterexample refuting the unquantified lower decay bound for general
$\varphi_0 > 0$ and $K > 0$: with Grünwald–Letnikov weights at $\alpha = 1/2$, $\beta = 0$,
$\gamma = 1$, $\nu = 1$, $\tau = 1$, $\varphi_0 = 1/10$, $K = 4$, and
$f_n = -(n + 1)^{-1/2}$, the exact discrete solution satisfies $\varphi_1 < 0$. -/
theorem nonhomogeneous_lower_bound_counterexample_sign :
    let ω := grunwaldCoeff (1 / 2)
    let α : ℝ := 1 / 2; let β : ℝ := 0; let γ : ℝ := 1; let ν : ℝ := 1
    let τ : ℝ := 1; let φ₀ : ℝ := 1 / 10; let K : ℝ := 4
    let f : ℕ → ℝ := fun n ↦ -(((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)))
    let φ : ℕ → ℝ := linearDiscreteSolution ω α τ ν β φ₀ f
    IsCMPreservingWeights ω α ∧ -α < β ∧ 0 < γ ∧ 0 < ν ∧ 0 < τ ∧ 0 < φ₀ ∧ 0 < K ∧
      φ 0 = φ₀ ∧
      (∀ n : ℕ, 1 ≤ n → |f n| < K * ((n : ℝ) * τ) ^ β / ((n : ℝ) * τ + 1) ^ (α + β)) ∧
      (∀ n : ℕ, 1 ≤ n →
        discreteCaputo ω α τ φ n + ν * ((n : ℝ) * τ) ^ β * (φ n) ^ γ = f n) ∧
      φ 1 < 0 ∧ ¬ ∃ C₅ > 0, ∀ n : ℕ, C₅ / (1 + ((n : ℝ) * τ) ^ ((α + β) / γ)) ≤ φ n := by
  intro ω α β γ ν τ φ₀ K f φ
  have hω : IsCMPreservingWeights ω α := grunwald_isCMPreservingWeights (by norm_num) (by norm_num)
  have hf_bd : ∀ n : ℕ, 1 ≤ n →
      |f n| < K * ((n : ℝ) * τ) ^ β / ((n : ℝ) * τ + 1) ^ (α + β) := by
    intro n _; dsimp only [f, K, τ, β, α]; simp only [mul_one, Real.rpow_zero, add_zero, abs_neg]
    have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [abs_of_pos (Real.rpow_pos_of_pos hn1_pos _), Real.rpow_neg hn1_pos.le,
      ← one_div, div_lt_div_iff_of_pos_right (Real.rpow_pos_of_pos hn1_pos _)]; norm_num
  have hφ_eq : ∀ n : ℕ, 1 ≤ n →
      discreteCaputo ω α τ φ n + ν * ((n : ℝ) * τ) ^ β * (φ n) ^ γ = f n := fun n hn ↦ by
    simpa [γ, Real.rpow_one] using
      linearDiscreteSolution_eq hω (by norm_num) (by norm_num) β φ₀ f hn
  have hφ1_neg : φ 1 < 0 := by
    dsimp only [φ]; rw [linearDiscreteSolution_succ]
    have hδ1 : discreteCaputoDelta ω 1 = -1 := by rw [discreteCaputoDelta_one]; simp [ω]
    simp only [zero_add, hδ1, Finset.range_zero, Finset.sum_empty, add_zero]
    refine div_neg_of_neg_of_pos ?_
      (by dsimp only [ω, ν, τ, α, β]; rw [grunwaldCoeff_zero]; positivity)
    have h2_lt : (2 : ℝ) ^ (1 / 2 : ℝ) < 2 := (Real.rpow_lt_rpow_of_exponent_lt one_lt_two
      (by norm_num : (1 / 2 : ℝ) < 1)).trans_eq (Real.rpow_one 2)
    have hsqrt2 : (1 / 2 : ℝ) < (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [Real.rpow_neg (by norm_num), ← one_div]
      exact one_div_lt_one_div_of_lt (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _) h2_lt
    dsimp only [f, φ₀, τ, α]; norm_num at hsqrt2 ⊢; linarith
  have hno_lb : ¬ ∃ C₅ > 0, ∀ n : ℕ, C₅ / (1 + ((n : ℝ) * τ) ^ ((α + β) / γ)) ≤ φ n := by
    rintro ⟨C₅, hC₅_pos, hbd⟩; linarith [hbd 1, (div_pos hC₅_pos (by positivity) :
      0 < C₅ / (1 + ((1 : ℕ) * τ) ^ ((α + β) / γ)))]
  exact ⟨hω, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    linearDiscreteSolution_zero _ _ _ _ _ φ₀ f, hf_bd, hφ_eq, hφ1_neg, hno_lb⟩

/-- Strictly positive counterexample refuting the unquantified lower decay bound even among
strictly positive solutions $\varphi_n > 0$: with Grünwald–Letnikov weights at $\alpha = 1/2$,
$\beta = 0$, $\gamma = 1$, $\nu = 1$, $\tau = 1$, $\varphi_n = (1 / 2)^n > 0$, and $K = 5$,
the exact forcing $f_n = \mathcal{D}_1^{1/2} \varphi_n + \varphi_n$ satisfies
$|f_n| < 5 / (n + 1)^{1/2}$ for all $n \ge 1$, while $\varphi_n$ decays exponentially faster than
any $C_5 / (1 + n^{1/2})$. -/
theorem nonhomogeneous_lower_bound_counterexample_pos :
    let ω := grunwaldCoeff (1 / 2)
    let α : ℝ := 1 / 2; let β : ℝ := 0; let γ : ℝ := 1; let ν : ℝ := 1
    let τ : ℝ := 1; let φ₀ : ℝ := 1; let K : ℝ := 5
    let φ : ℕ → ℝ := fun n ↦ (1 / 2 : ℝ) ^ n
    let f : ℕ → ℝ := fun n ↦ discreteCaputo ω α τ φ n + ν * ((n : ℝ) * τ) ^ β * (φ n) ^ γ
    IsCMPreservingWeights ω α ∧ -α < β ∧ 0 < γ ∧ 0 < ν ∧ 0 < τ ∧ 0 < φ₀ ∧ 0 < K ∧
      φ 0 = φ₀ ∧ (∀ n : ℕ, 0 < φ n) ∧
      (∀ n : ℕ, 1 ≤ n → |f n| < K * ((n : ℝ) * τ) ^ β / ((n : ℝ) * τ + 1) ^ (α + β)) ∧
      (∀ n : ℕ, 1 ≤ n →
        discreteCaputo ω α τ φ n + ν * ((n : ℝ) * τ) ^ β * (φ n) ^ γ = f n) ∧
      ¬ ∃ C₅ > 0, ∀ n : ℕ, C₅ / (1 + ((n : ℝ) * τ) ^ ((α + β) / γ)) ≤ φ n := by
  intro ω α β γ ν τ φ₀ K φ f
  have hω : IsCMPreservingWeights ω α := grunwald_isCMPreservingWeights (by norm_num) (by norm_num)
  have hφ_pos : ∀ n : ℕ, 0 < φ n := fun n ↦ by positivity
  have hφ_anti : Antitone φ := fun m n hmn ↦ pow_le_pow_of_le_one (by norm_num) (by norm_num) hmn
  have hnat_pow : ∀ r : ℕ, r + 1 ≤ 2 ^ r := fun r ↦ by
    induction r with | zero => norm_num | succ r ih => rw [pow_succ]; omega
  have hhalf_le : ∀ n r : ℕ, n + 1 ≤ 4 ^ r → (1 / 2 : ℝ) ^ r ≤ 1 / ((n : ℝ) + 1) ^ α := by
    intro n r hnr; rw [one_div_pow]
    refine one_div_le_one_div_of_le (Real.rpow_pos_of_pos (by positivity) α) ?_
    have hcast : ((n + 1 : ℕ) : ℝ) ≤ ((4 ^ r : ℕ) : ℝ) := by exact_mod_cast hnr
    have h1 : (n : ℝ) + 1 ≤ ((2 : ℝ) ^ r) ^ (2 : ℝ) := by
      push_cast at hcast; rw [Real.rpow_two]; exact hcast.trans_eq (by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← pow_mul, mul_comm, pow_mul])
    dsimp only [α]; exact (Real.rpow_le_rpow (by positivity) h1 (by norm_num)).trans_eq
      (by rw [← Real.rpow_mul (by positivity)]; norm_num)
  have h4r_ge : ∀ r : ℕ, 1 ≤ r → 2 * r + 1 ≤ 4 ^ r := fun r hr ↦ by
    induction hr with
    | refl => norm_num
    | @step k _ ih => rw [pow_succ]; have hk1 : 1 ≤ 4 ^ k := Nat.one_le_pow _ _ (by norm_num); omega
  have hf_bd : ∀ n : ℕ, 1 ≤ n →
      |f n| < K * ((n : ℝ) * τ) ^ β / ((n : ℝ) * τ + 1) ^ (α + β) := fun n hn ↦ by
    have hδ_bd : ∀ k : ℕ, 1 ≤ k → |discreteCaputoDelta ω k| ≤ 1 / (k : ℝ) ^ α := fun k hk ↦
      (abs_discreteCaputoDelta_grunwaldCoeff_bounds (by norm_num) (by norm_num) hk).2
    have hδ_le1 : ∀ k : ℕ, 1 ≤ k → |discreteCaputoDelta ω k| ≤ 1 := fun k hk ↦
      (hδ_bd k hk).trans (div_le_self zero_le_one
        (Real.one_le_rpow (by exact_mod_cast hk) (by norm_num [α])))
    have hcap_abs : |discreteCaputo ω α τ φ n| ≤
        ∑ k ∈ Finset.Icc 1 n, |discreteCaputoDelta ω k| * (φ (n - k) - φ (n + 1 - k)) := by
      rw [discreteCaputo_eq_sum_delta, show τ ^ (-α) = 1 by simp [τ], one_smul]
      rw [show ∑ k ∈ Finset.Icc 1 n, (-discreteCaputoDelta ω k) • (φ (n + 1 - k) - φ (n - k)) =
          -(∑ k ∈ Finset.Icc 1 n, |discreteCaputoDelta ω k| * (φ (n - k) - φ (n + 1 - k))) by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun k hk ↦ by
          rw [smul_eq_mul, ← hω.abs_delta_eq_neg (Finset.mem_Icc.mp hk).1]; ring]
      rw [abs_neg, abs_of_nonneg (Finset.sum_nonneg fun k _ ↦
        mul_nonneg (abs_nonneg _) (sub_nonneg.mpr (hφ_anti (by omega))))]
    have hcap_le : |discreteCaputo ω α τ φ n| ≤ 3 / ((n : ℝ) + 1) ^ α := by
      rcases eq_or_lt_of_le hn with rfl | hn2
      · refine hcap_abs.trans ?_; simp only [Finset.Icc_self, Finset.sum_singleton, Nat.sub_self,
          Nat.add_sub_cancel, Nat.cast_one]
        have h1 : |discreteCaputoDelta ω 1| * (φ 0 - φ 1) ≤ 1 / 2 := by
          linarith [mul_le_mul (hδ_le1 1 le_rfl) (by dsimp only [φ]; norm_num : φ 0 - φ 1 ≤ 1 / 2)
            (sub_nonneg.mpr (hφ_anti (by omega))) zero_le_one]
        have hsq2 : ((1 : ℝ) + 1) ^ α ≤ 2 := by
          rw [show (1 : ℝ) + 1 = 2 by norm_num]
          exact (Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num [α])).trans_eq
            (Real.rpow_one 2)
        exact h1.trans ((by norm_num : (1 / 2 : ℝ) ≤ 3 / 2).trans
          (div_le_div_of_nonneg_left (by norm_num) (by positivity) hsq2))
      · let m := n / 2
        have hsplit : Finset.Icc 1 n = Finset.Icc 1 m ∪ Finset.Icc (m + 1) n := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
        have hdisj : Disjoint (Finset.Icc 1 m) (Finset.Icc (m + 1) n) := by
          rw [Finset.disjoint_left]; intro k hk1 hk2; simp only [Finset.mem_Icc] at hk1 hk2; omega
        have hI1 : ∑ k ∈ Finset.Icc 1 m,
            |discreteCaputoDelta ω k| * (φ (n - k) - φ (n + 1 - k)) ≤ 1 / ((n : ℝ) + 1) ^ α := by
          have h1 : ∑ k ∈ Finset.Icc 1 m, |discreteCaputoDelta ω k| * (φ (n - k) - φ (n + 1 - k)) ≤
              ∑ k ∈ Finset.Icc 1 m, (φ (n - k) - φ (n + 1 - k)) := Finset.sum_le_sum fun k hk ↦
            mul_le_of_le_one_left (sub_nonneg.mpr (hφ_anti (by omega)))
              (hδ_le1 k (Finset.mem_Icc.mp hk).1)
          rw [sum_Icc_forward_diff_telescope φ (by omega) (by omega),
            show n + 1 - 1 = n by omega] at h1
          exact h1.trans ((by have := hφ_pos n; dsimp only [φ] at this ⊢; linarith :
            φ (n - m) - φ n ≤ (1 / 2 : ℝ) ^ (n - m)).trans (hhalf_le n (n - m) (by
              have hm_def : m = n / 2 := rfl
              exact (by omega : n + 1 ≤ 2 * (n - m) + 1).trans (h4r_ge (n - m) (by omega)))))
        have hI2 : ∑ k ∈ Finset.Icc (m + 1) n,
            |discreteCaputoDelta ω k| * (φ (n - k) - φ (n + 1 - k)) ≤ 2 / ((n : ℝ) + 1) ^ α := by
          have hI2_δ : ∀ k ∈ Finset.Icc (m + 1) n,
              |discreteCaputoDelta ω k| ≤ 2 / ((n : ℝ) + 1) ^ α := fun k hk ↦ by
            have hk_mem := Finset.mem_Icc.mp hk; have h1 := hδ_bd k (by omega)
            rw [div_eq_mul_inv, ← Real.rpow_neg (Nat.cast_nonneg k)] at h1
            have hk_ge : ((n : ℝ) + 1) / 2 ≤ (k : ℝ) := by
              have : (n : ℝ) + 1 ≤ 2 * (k : ℝ) := by exact_mod_cast (by omega : n + 1 ≤ 2 * k)
              linarith
            have h2α_le : (2 : ℝ) ^ α ≤ 2 := (Real.rpow_le_rpow_of_exponent_le one_le_two
              (by norm_num [α])).trans_eq (Real.rpow_one 2)
            exact ((by simpa using h1 : |discreteCaputoDelta ω k| ≤ (k : ℝ) ^ (-α)).trans
              (rpow_half_neg_le (α := α) (by norm_num [α]) (by positivity : (0 : ℝ) < (n : ℝ) + 1)
                hk_ge)).trans ((mul_le_mul_of_nonneg_right h2α_le (by positivity)).trans_eq
                  (by rw [Real.rpow_neg (by positivity), div_eq_mul_inv]))
          have hsum_step : ∑ k ∈ Finset.Icc (m + 1) n, (φ (n - k) - φ (n + 1 - k)) ≤ 1 := by
            rw [sum_Icc_forward_diff_telescope φ (by omega) le_rfl, Nat.sub_self,
              show φ 0 = 1 by dsimp only [φ]; norm_num]; linarith [hφ_pos (n + 1 - (m + 1))]
          calc ∑ k ∈ Finset.Icc (m + 1) n, |discreteCaputoDelta ω k| * (φ (n - k) - φ (n + 1 - k))
                ≤ (2 / ((n : ℝ) + 1) ^ α) *
                    ∑ k ∈ Finset.Icc (m + 1) n, (φ (n - k) - φ (n + 1 - k)) := by
                  rw [Finset.mul_sum]; exact Finset.sum_le_sum fun k hk ↦
                    mul_le_mul_of_nonneg_right (hI2_δ k hk) (sub_nonneg.mpr (hφ_anti (by omega)))
            _ ≤ 2 / ((n : ℝ) + 1) ^ α := by
                simpa using mul_le_mul_of_nonneg_left hsum_step
                  (div_nonneg zero_le_two (Real.rpow_nonneg (by positivity) α))
        refine hcap_abs.trans ?_; rw [hsplit, Finset.sum_union hdisj]
        linarith [show (1 : ℝ) / ((n : ℝ) + 1) ^ α + 2 / ((n : ℝ) + 1) ^ α =
          3 / ((n : ℝ) + 1) ^ α by ring]
    have hφ_le : |ν * ((n : ℝ) * τ) ^ β * (φ n) ^ γ| ≤ 1 / ((n : ℝ) + 1) ^ α := by
      simp only [ν, τ, β, γ, mul_one, Real.rpow_zero, Real.rpow_one, one_mul, abs_of_pos (hφ_pos n)]
      exact hhalf_le n n ((hnat_pow n).trans (Nat.pow_le_pow_left (by norm_num) n))
    dsimp only [f]
    rw [show K * ((n : ℝ) * τ) ^ β / ((n : ℝ) * τ + 1) ^ (α + β) = 5 / ((n : ℝ) + 1) ^ α by
      simp [K, τ, β, α]]
    linarith [abs_add_le (discreteCaputo ω α τ φ n) (ν * ((n : ℝ) * τ) ^ β * (φ n) ^ γ),
      div_lt_div_of_pos_right (by norm_num : (4 : ℝ) < 5)
        (Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1) α),
      show (3 : ℝ) / ((n : ℝ) + 1) ^ α + 1 / ((n : ℝ) + 1) ^ α = 4 / ((n : ℝ) + 1) ^ α by ring]
  have hno_lb : ¬ ∃ C₅ > 0, ∀ n : ℕ, C₅ / (1 + ((n : ℝ) * τ) ^ ((α + β) / γ)) ≤ φ n := by
    rintro ⟨C₅, hC₅_pos, hbd⟩; obtain ⟨N, hN⟩ := exists_nat_gt (3 / C₅ + 1)
    have hbdN := hbd (2 * N)
    dsimp only [φ, τ, α, β, γ] at hbdN; simp only [mul_one, add_zero, div_one] at hbdN
    have hN_nat : 1 < N := by exact_mod_cast
      (by linarith [div_pos (by norm_num : (0 : ℝ) < 3) hC₅_pos] : (1 : ℝ) < 3 / C₅ + 1).trans hN
    have h2N_gt1 : (1 : ℝ) ≤ (2 * N : ℕ) := by exact_mod_cast (by omega : 1 ≤ 2 * N)
    have hsqrt_le : (((2 * N : ℕ) : ℝ)) ^ (1 / 2 : ℝ) ≤ 2 * (N : ℝ) :=
      (Real.rpow_le_rpow_of_exponent_le (z := 1) h2N_gt1 (by norm_num)).trans_eq
        (by rw [Real.rpow_one]; push_cast; rfl)
    have h4N_ge : ((N : ℝ) + 1) ^ (2 : ℕ) ≤ (4 : ℝ) ^ N := by
      have hcast : ((N + 1 : ℕ) : ℝ) ≤ ((2 ^ N : ℕ) : ℝ) := by exact_mod_cast hnat_pow N
      push_cast at hcast; exact (pow_le_pow_left₀ (by positivity) hcast 2).trans_eq
        (by rw [← pow_mul, mul_comm, pow_mul]; norm_num)
    have hφ_le : (1 / 2 : ℝ) ^ (2 * N) ≤ 1 / ((N : ℝ) + 1) ^ (2 : ℕ) := by
      rw [pow_mul, show ((1 / 2 : ℝ) ^ 2) ^ N = 1 / (4 : ℝ) ^ N by norm_num [one_div_pow]]
      exact one_div_le_one_div_of_le (by positivity) h4N_ge
    have h2 : C₅ / (2 * ((N : ℝ) + 1)) ≤ 1 / ((N : ℝ) + 1) ^ (2 : ℕ) :=
      (div_le_div_of_nonneg_left hC₅_pos.le (by positivity) (by linarith [hsqrt_le])).trans
        (hbdN.trans hφ_le)
    rw [div_le_div_iff₀ (by positivity) (by positivity), sq, one_mul] at h2
    have h3 : C₅ * ((N : ℝ) + 1) ≤ 2 := by nlinarith [show (0 : ℝ) < (N : ℝ) + 1 by positivity]
    have h4 : 3 < C₅ * ((N : ℝ) + 1) := by rw [← div_lt_iff₀' hC₅_pos]; linarith
    linarith
  exact ⟨hω, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by simp [φ, φ₀], hφ_pos, hf_bd, fun _ _ ↦ rfl, hno_lb⟩

/-- Repaired two-sided non-homogeneous Mittag-Leffler stability for any $\gamma > 0$ (in
particular for $0 < \gamma < 1$) when the initial value $\varphi_0$ exceeds the sharp data
threshold $\max\{ (K/\nu)^{1/\gamma},\, 2^{\alpha+\beta+2} K / C_3 \}$. -/
theorem nonhomogeneous_ml_stability_large_init {ω : ℕ → ℝ} {α β γ ν K φ₀ : ℝ}
    (hω : IsCMPreservingWeights ω α) (hβ : -α < β) (hγ : 0 < γ) (hν : 0 < ν)
    (hK : 0 < K) (hφ₀ : 0 < φ₀) :
    ∃ C₃ > 0, (∀ n : ℕ, 1 ≤ n → C₃ / (n : ℝ) ^ α ≤ |discreteCaputoDelta ω n|) ∧
      (max ((K / ν) ^ (1 / γ)) (2 ^ (α + β + 2) * K / C₃) ≤ φ₀ →
        ∃ C₅ > 0, ∃ C₆ > 0,
          ∀ τ > 0, ∀ φ f : ℕ → ℝ, φ 0 = φ₀ → (∀ n : ℕ, 0 ≤ φ n) →
            (∀ n : ℕ, 1 ≤ n → |f n| ≤ K * ((n : ℝ) * τ) ^ β / ((n : ℝ) * τ + 1) ^ (α + β)) →
            (∀ n : ℕ, 1 ≤ n →
              discreteCaputo ω α τ φ n + ν * ((n : ℝ) * τ) ^ β * (φ n) ^ γ = f n) →
            ∀ n : ℕ, C₅ / (1 + ((n : ℝ) * τ) ^ ((α + β) / γ)) ≤ φ n ∧
              φ n ≤ C₆ / (1 + ((n : ℝ) * τ) ^ ((α + β) / γ))) := by
  obtain ⟨C₃, _, hC₃_pos, _, hbd⟩ := hω.exists_bounds
  refine ⟨C₃, hC₃_pos, fun n hn ↦ (hbd n hn).2.2.1, fun hthresh ↦ ?_⟩
  have hK1 := le_mul_rpow_of_div_rpow_le hK.le hν hγ ((le_max_left _ _).trans hthresh)
  have hK2 : 2 ^ (α + β + 2) * K ≤ C₃ * φ₀ :=
    ((div_le_iff₀ hC₃_pos).mp ((le_max_right _ _).trans hthresh)).trans_eq (mul_comm _ _)
  have hq : 0 < α + β := by linarith
  obtain ⟨C₅, hC₅_pos, hsub⟩ := exists_subsolution_barrier hω hC₃_pos
    (fun n hn ↦ (hbd n hn).2.2.1) hq hγ hν hφ₀ hK.le hK1 hK2
  obtain ⟨C₆, hC₆_pos, hsup⟩ := nonhomogeneous_ml_upper hω hβ hγ hν hK hφ₀
  refine ⟨C₅, hC₅_pos, C₆, hC₆_pos, fun τ hτ φ f h0 hnn hf heq n ↦ ?_⟩
  obtain ⟨u, hu0, hu_pos, hu_bd, hu_sub⟩ := hsub τ hτ
  have huφ := discreteComparison_rpow_le hω hτ hν hγ β (fun k ↦ (hu_pos k).le) hnn (by linarith)
    fun k hk ↦ by
      have h1 := hu_sub k hk; rw [show α + β - α = β by ring] at h1
      have h2 := neg_le_of_abs_le (hf k hk)
      have hneg : -K * ((k : ℝ) * τ) ^ β / ((k : ℝ) * τ + 1) ^ (α + β) =
          -(K * ((k : ℝ) * τ) ^ β / ((k : ℝ) * τ + 1) ^ (α + β)) := by ring
      linarith [heq k hk]
  exact ⟨(hu_bd n).trans (huφ n), hsup τ hτ φ f h0 hnn hf heq n⟩

/-- Repaired two-sided non-homogeneous Mittag-Leffler stability for arbitrary $\gamma > 0$,
$\varphi_0 > 0$, and $K > 0$ whenever the forcing term is nonnegative ($f_n \ge 0$ for $n \ge 1$).
-/
theorem nonhomogeneous_ml_stability_of_nonneg_source {ω : ℕ → ℝ} {α β γ ν K φ₀ : ℝ}
    (hω : IsCMPreservingWeights ω α) (hβ : -α < β) (hγ : 0 < γ) (hν : 0 < ν)
    (hK : 0 < K) (hφ₀ : 0 < φ₀) :
    ∃ C₅ > 0, ∃ C₆ > 0,
      ∀ τ > 0, ∀ φ f : ℕ → ℝ, φ 0 = φ₀ → (∀ n : ℕ, 0 ≤ φ n) →
        (∀ n : ℕ, 1 ≤ n → 0 ≤ f n) →
        (∀ n : ℕ, 1 ≤ n → |f n| ≤ K * ((n : ℝ) * τ) ^ β / ((n : ℝ) * τ + 1) ^ (α + β)) →
        (∀ n : ℕ, 1 ≤ n →
          discreteCaputo ω α τ φ n + ν * ((n : ℝ) * τ) ^ β * (φ n) ^ γ = f n) →
        ∀ n : ℕ, C₅ / (1 + ((n : ℝ) * τ) ^ ((α + β) / γ)) ≤ φ n ∧
          φ n ≤ C₆ / (1 + ((n : ℝ) * τ) ^ ((α + β) / γ)) := by
  obtain ⟨C₃, _, hC₃_pos, _, hbd⟩ := hω.exists_bounds
  have hq : 0 < α + β := by linarith
  obtain ⟨C₅, hC₅_pos, hsub⟩ := exists_subsolution_barrier hω hC₃_pos
    (fun n hn ↦ (hbd n hn).2.2.1) hq hγ hν hφ₀ le_rfl (by positivity)
    (by rw [mul_zero]; positivity)
  obtain ⟨C₆, hC₆_pos, hsup⟩ := nonhomogeneous_ml_upper hω hβ hγ hν hK hφ₀
  refine ⟨C₅, hC₅_pos, C₆, hC₆_pos, fun τ hτ φ f h0 hnn hf_nn hf heq n ↦ ?_⟩
  obtain ⟨u, hu0, hu_pos, hu_bd, hu_sub⟩ := hsub τ hτ
  have huφ := discreteComparison_rpow_le hω hτ hν hγ β (fun k ↦ (hu_pos k).le) hnn (by linarith)
    fun k hk ↦ by
      have h1 := hu_sub k hk
      simp only [show α + β - α = β by ring, zero_mul, zero_div, neg_zero] at h1
      exact h1.trans (by rw [heq k hk]; exact hf_nn k hk)
  exact ⟨(hu_bd n).trans (huφ n), hsup τ hτ φ f h0 hnn hf heq n⟩

end NonhomogeneousDecay

section PDEDecay

/-- Discrete $L^s$-norm Caputo inequality for nonnegative sequences in
$L^s(\Omega)$ ($s > 1$) under any $\mathcal{CM}$-preserving scheme. -/
theorem discreteCaputo_lp_norm_ineq {X : Type*} [MeasureSpace X] (Ω : Set X)
    {s : ℝ} (hs : 1 < s) (U : ℕ → Lp ℝ (ENNReal.ofReal s) (volume.restrict Ω))
    {ω : ℕ → ℝ} {α : ℝ} (hω : IsCMPreservingWeights ω α) {τ : ℝ} (hτ : 0 < τ)
    {n : ℕ} (hn : 1 ≤ n) (hUn : (0 : X → ℝ) ≤ᵐ[volume.restrict Ω] (U n : X → ℝ)) :
    ‖U n‖ ^ (s - 1) * discreteCaputo ω α τ (fun j ↦ ‖U j‖) n ≤
      ∫ x in Ω, ((U n : X → ℝ) x) ^ (s - 1) * ⇑(discreteCaputo ω α τ U n) x :=
  norm_Lp_rpow_mul_discreteCaputo_le_integral_of_nonneg hs U
    (fun k hk ↦ (hω.wk_neg k hk).le) (fun _ hk ↦ (hω.discreteCaputoDelta_neg hk).le) hτ hn hUn

private lemma integral_rpow_sub_one_mul_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {s : ℝ} (hs : 1 < s) (w g : Lp ℝ (ENNReal.ofReal s) μ)
    (hw_nn : (0 : X → ℝ) ≤ᵐ[μ] (w : X → ℝ)) :
    ∫ x, ((w : X → ℝ) x) ^ (s - 1) * (g : X → ℝ) x ∂μ ≤ ‖w‖ ^ (s - 1) * ‖g‖ := by
  have hp_ge : Fact (1 ≤ ENNReal.ofReal s) :=
    ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hs.le⟩
  have hs_pos : 0 < s := by linarith
  have hs1_pos : 0 < s - 1 := by linarith
  let q := s / (s - 1); have hsq : Real.HolderConjugate s q := Real.HolderConjugate.conjExponent hs
  let v : X → ℝ := fun x ↦ |(w : X → ℝ) x| ^ (s - 1)
  have hcongr : (fun x ↦ ((w : X → ℝ) x) ^ (s - 1) * (g : X → ℝ) x) =ᵐ[μ]
      fun x ↦ v x * (g : X → ℝ) x := by
    filter_upwards [hw_nn] with x hx
    rw [Pi.zero_apply] at hx; dsimp only [v]; rw [abs_of_nonneg hx]
  have hv_norm : ∀ x : X, ‖v x‖ = |(w : X → ℝ) x| ^ (s - 1) := fun x ↦ by
    dsimp only [v]; rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  have hv_mem : MemLp v (ENNReal.ofReal q) μ := by
    have hdiv := (Lp.memLp w).norm_rpow_div (ENNReal.ofReal (s - 1))
    rw [ENNReal.toReal_ofReal hs1_pos.le, ← ENNReal.ofReal_div_of_pos hs1_pos] at hdiv
    have h_abs : ∀ a : ℝ, |(|a| ^ (s - 1))| = |a| ^ (s - 1) :=
      fun _ ↦ abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
    exact (memLp_norm_iff ((Lp.aestronglyMeasurable w).norm.aemeasurable.pow_const
      (s - 1)).aestronglyMeasurable).mp
      (by simpa only [hv_norm, Real.norm_eq_abs, h_abs] using hdiv)
  have norm_rpow_s : ∀ f : Lp ℝ (ENNReal.ofReal s) μ,
      ‖f‖ ^ s = ∫ x, |(f : X → ℝ) x| ^ s ∂μ := fun f ↦ by
    rw [show ‖f‖ = (∫ x, |(f : X → ℝ) x| ^ s ∂μ) ^ s⁻¹ by
      rw [Lp.norm_def, (Lp.memLp f).eLpNorm_eq_integral_rpow_norm (by simp [hs_pos])
          ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by positivity),
        ENNReal.toReal_ofReal hs_pos.le]
      simp_rw [Real.norm_eq_abs]]
    exact Real.rpow_inv_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hs_pos.ne'
  have hv_q_int : (∫ x, ‖v x‖ ^ q ∂μ) ^ (1 / q) = ‖w‖ ^ (s - 1) := by
    have hvq : ∀ x : X, ‖v x‖ ^ q = |(w : X → ℝ) x| ^ s := fun x ↦ by
      rw [hv_norm x, ← Real.rpow_mul (abs_nonneg _), hsq.sub_one_mul_conj]
    simp_rw [hvq, ← norm_rpow_s w, ← Real.rpow_mul (norm_nonneg w)]
    congr 1; rw [one_div, ← hsq.one_sub_inv]; field_simp
  have hg_s_int : (∫ x, ‖(g : X → ℝ) x‖ ^ s ∂μ) ^ (1 / s) = ‖g‖ := by
    simp_rw [Real.norm_eq_abs, ← norm_rpow_s g, ← Real.rpow_mul (norm_nonneg g),
      mul_one_div_cancel hs_pos.ne', Real.rpow_one]
  rw [integral_congr_ae hcongr]
  have hle_abs : ∫ x, v x * (g : X → ℝ) x ∂μ ≤ ∫ x, ‖v x‖ * ‖(g : X → ℝ) x‖ ∂μ :=
    (le_abs_self _).trans ((by rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _ :
      |∫ x, v x * (g : X → ℝ) x ∂μ| ≤ _).trans_eq (integral_congr_ae (ae_of_all μ fun x ↦ by
        dsimp only; rw [_root_.norm_mul])))
  exact hle_abs.trans ((integral_mul_norm_le_Lp_mul_Lq hsq.symm hv_mem (Lp.memLp g)).trans_eq
    (by rw [hv_q_int, hg_s_int]))

/-- Semi-discrete PDE Mittag-Leffler decay estimate for nonnegative solutions
$U_n \in L^s(\Omega)$ ($s > 1$) under structural coercivity with constant $C_N > 0$ (yielding
the effective ODE coercivity ratio $\nu / C_N$): there exists $C > 0$ independent of $n$, $\tau$,
$U$, and $f$ such that $\|U_n\|_{L^s(\Omega)} \le C / (1 + t_n^{(\alpha+\beta)/\gamma})$ for all
$n \in \mathbb{N}$. -/
theorem pde_semidiscrete_ml_decay {X : Type*} [MeasureSpace X] (Ω : Set X)
    {ω : ℕ → ℝ} {α β γ ν s C_N K : ℝ}
    (hω : IsCMPreservingWeights ω α) (hβ : -α < β) (hγ : 0 < γ) (hν : 0 < ν)
    (hs : 1 < s) (hCN : 0 < C_N) (hK : 0 < K)
    (u₀ : Lp ℝ (ENNReal.ofReal s) (volume.restrict Ω))
    (N : Lp ℝ (ENNReal.ofReal s) (volume.restrict Ω) → (X → ℝ))
    (hN : ∀ w : Lp ℝ (ENNReal.ofReal s) (volume.restrict Ω),
      (0 : X → ℝ) ≤ᵐ[volume.restrict Ω] (w : X → ℝ) →
      ‖w‖ ^ (s - 1 + γ) ≤ C_N * ∫ x in Ω, ((w : X → ℝ) x) ^ (s - 1) * N w x) :
    ∃ C > 0,
      ∀ τ > 0, ∀ U f : ℕ → Lp ℝ (ENNReal.ofReal s) (volume.restrict Ω),
        U 0 = u₀ → (∀ n : ℕ, (0 : X → ℝ) ≤ᵐ[volume.restrict Ω] (U n : X → ℝ)) →
        (∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ K * ((n : ℝ) * τ) ^ β / ((n : ℝ) * τ + 1) ^ (α + β)) →
        (∀ n : ℕ, 1 ≤ n →
          (∫ x in Ω, ((U n : X → ℝ) x) ^ (s - 1) * ⇑(discreteCaputo ω α τ U n) x) +
              ν * ((n : ℝ) * τ) ^ β * (∫ x in Ω, ((U n : X → ℝ) x) ^ (s - 1) * N (U n) x) =
            ∫ x in Ω, ((U n : X → ℝ) x) ^ (s - 1) * (f n : X → ℝ) x) →
        ∀ n : ℕ, ‖U n‖ ≤ C / (1 + ((n : ℝ) * τ) ^ ((α + β) / γ)) := by
  have hp_ge : Fact (1 ≤ ENNReal.ofReal s) :=
    ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hs.le⟩
  obtain ⟨C, hC_pos, hupper⟩ := nonhomogeneous_ml_upper_le hω hβ hγ (div_pos hν hCN) hK
    (lt_of_lt_of_le zero_lt_one (le_max_right ‖u₀‖ 1))
  refine ⟨C, hC_pos, fun τ hτ U f hU0 hU_nn hf_bd hweak n ↦ hupper τ hτ (fun k ↦ ‖U k‖)
    (by rw [hU0]; exact le_max_left _ _) (fun k ↦ norm_nonneg _) (fun k hk ↦ ?_) n⟩
  have htk_pos : 0 < (k : ℝ) * τ := mul_pos (Nat.cast_pos.mpr hk) hτ
  rcases eq_or_lt_of_le (norm_nonneg (U k)) with hzero | hpos
  · have hnorm0 : ‖U k‖ = 0 := hzero.symm
    have hcap_nonpos : discreteCaputo ω α τ (fun j ↦ ‖U j‖) k ≤ 0 := by
      rw [discreteCaputo_eq_delta_add_sum, smul_eq_mul]
      refine mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg hτ.le (-α)) ?_
      have h2 : ∑ j ∈ Finset.range k, ω j • ‖U (k - j)‖ ≤ 0 := by
        rw [Finset.sum_range_eq_add_Ico _ hk, Nat.sub_zero, smul_eq_mul, hnorm0, mul_zero, zero_add]
        exact Finset.sum_nonpos fun j hj ↦ mul_nonpos_of_nonpos_of_nonneg
          (hω.wk_neg j (Finset.mem_Ico.mp hj).1).le (norm_nonneg (U (k - j)))
      have h1 : discreteCaputoDelta ω k • ‖U 0‖ ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (hω.discreteCaputoDelta_neg hk).le (norm_nonneg (U 0))
      linarith
    rw [hnorm0, Real.zero_rpow hγ.ne', mul_zero, add_zero]
    exact hcap_nonpos.trans (div_nonneg (mul_nonneg hK.le (Real.rpow_nonneg htk_pos.le β))
      (Real.rpow_nonneg (by linarith) _))
  · have hstruct : (ν / C_N) * ((k : ℝ) * τ) ^ β * ‖U k‖ ^ (s - 1 + γ) ≤
        ν * ((k : ℝ) * τ) ^ β * ∫ x in Ω, ((U k : X → ℝ) x) ^ (s - 1) * N (U k) x :=
      (by ring : (ν / C_N) * ((k : ℝ) * τ) ^ β * ‖U k‖ ^ (s - 1 + γ) =
        ν * ((k : ℝ) * τ) ^ β * (‖U k‖ ^ (s - 1 + γ) / C_N)).trans_le
        (mul_le_mul_of_nonneg_left ((div_le_iff₀' hCN).mpr (hN (U k) (hU_nn k)))
          (mul_nonneg hν.le (Real.rpow_nonneg htk_pos.le β)))
    have hcomb : ‖U k‖ ^ (s - 1) * (discreteCaputo ω α τ (fun j ↦ ‖U j‖) k +
          (ν / C_N) * ((k : ℝ) * τ) ^ β * ‖U k‖ ^ γ) ≤
        ‖U k‖ ^ (s - 1) * (K * ((k : ℝ) * τ) ^ β / ((k : ℝ) * τ + 1) ^ (α + β)) :=
      calc ‖U k‖ ^ (s - 1) * (discreteCaputo ω α τ (fun j ↦ ‖U j‖) k +
              (ν / C_N) * ((k : ℝ) * τ) ^ β * ‖U k‖ ^ γ)
            = ‖U k‖ ^ (s - 1) * discreteCaputo ω α τ (fun j ↦ ‖U j‖) k +
                (ν / C_N) * ((k : ℝ) * τ) ^ β * ‖U k‖ ^ (s - 1 + γ) := by
              rw [Real.rpow_add hpos]; ring
        _ ≤ (∫ x in Ω, ((U k : X → ℝ) x) ^ (s - 1) * ⇑(discreteCaputo ω α τ U k) x) +
              ν * ((k : ℝ) * τ) ^ β * (∫ x in Ω, ((U k : X → ℝ) x) ^ (s - 1) * N (U k) x) :=
            add_le_add (discreteCaputo_lp_norm_ineq Ω hs U hω hτ hk (hU_nn k)) hstruct
        _ = ∫ x in Ω, ((U k : X → ℝ) x) ^ (s - 1) * (f k : X → ℝ) x := hweak k hk
        _ ≤ ‖U k‖ ^ (s - 1) * (K * ((k : ℝ) * τ) ^ β / ((k : ℝ) * τ + 1) ^ (α + β)) :=
            (integral_rpow_sub_one_mul_le hs (U k) (f k) (hU_nn k)).trans
              (mul_le_mul_of_nonneg_left (hf_bd k hk) (Real.rpow_nonneg hpos.le _))
    exact le_of_mul_le_mul_left hcomb (Real.rpow_pos_of_pos hpos (s - 1))

private lemma pde_semidiscrete_ml_decay_witness_aux (Ω : Set ℝ)
    (hvol : (volume.restrict Ω) Set.univ = 1) :
    let ω := grunwaldCoeff (1 / 2); let μ := volume.restrict Ω
    let _ : IsFiniteMeasure μ := ⟨by rw [hvol]; exact ENNReal.one_lt_top⟩
    let _ : Fact (1 ≤ ENNReal.ofReal 2) := ⟨by norm_num⟩
    let u₀ : Lp ℝ (ENNReal.ofReal 2) μ := MemLp.toLp (fun _ : ℝ ↦ (1 : ℝ)) (memLp_const (1 : ℝ))
    let N : Lp ℝ (ENNReal.ofReal 2) μ → (ℝ → ℝ) := fun w x ↦ (w : ℝ → ℝ) x
    (∀ w : Lp ℝ (ENNReal.ofReal 2) μ, (0 : ℝ → ℝ) ≤ᵐ[μ] (w : ℝ → ℝ) →
      ‖w‖ ^ ((2 : ℝ) - 1 + 1) ≤ 1 * ∫ x in Ω, ((w : ℝ → ℝ) x) ^ ((2 : ℝ) - 1) * N w x) ∧
      ∃ τ > 0, ∃ U f : ℕ → Lp ℝ (ENNReal.ofReal 2) μ,
        U 0 = u₀ ∧ (∀ n : ℕ, (0 : ℝ → ℝ) ≤ᵐ[μ] (U n : ℝ → ℝ)) ∧
        (∀ n : ℕ, 1 ≤ n →
          ‖f n‖ ≤ 1 * ((n : ℝ) * τ) ^ (0 : ℝ) / ((n : ℝ) * τ + 1) ^ ((1 / 2 : ℝ) + 0)) ∧
        (∀ n : ℕ, 1 ≤ n →
          (∫ x in Ω, ((U n : ℝ → ℝ) x) ^ ((2 : ℝ) - 1) * ⇑(discreteCaputo ω (1 / 2) τ U n) x) +
              1 * ((n : ℝ) * τ) ^ (0 : ℝ) *
                (∫ x in Ω, ((U n : ℝ → ℝ) x) ^ ((2 : ℝ) - 1) * N (U n) x) =
            ∫ x in Ω, ((U n : ℝ → ℝ) x) ^ ((2 : ℝ) - 1) * (f n : ℝ → ℝ) x) := by
  intro ω μ inst_fin inst_fact u₀ N
  have hvol_real : μ.real Set.univ = 1 := by rw [Measure.real, hvol, ENNReal.toReal_one]
  let constLp : ℝ → Lp ℝ (ENNReal.ofReal 2) μ := fun c ↦ MemLp.toLp (fun _ : ℝ ↦ c) (memLp_const c)
  have hconst_ae : ∀ c : ℝ, (constLp c : ℝ → ℝ) =ᵐ[μ] fun _ ↦ c :=
    fun c ↦ MemLp.coeFn_toLp (memLp_const c)
  have hN : ∀ w : Lp ℝ (ENNReal.ofReal 2) μ, (0 : ℝ → ℝ) ≤ᵐ[μ] (w : ℝ → ℝ) →
      ‖w‖ ^ ((2 : ℝ) - 1 + 1) ≤ 1 * ∫ x in Ω, ((w : ℝ → ℝ) x) ^ ((2 : ℝ) - 1) * N w x := by
    intro w _; rw [show (2 : ℝ) - 1 + 1 = 2 by ring, show (2 : ℝ) - 1 = 1 by ring, one_mul]
    rw [show ‖w‖ ^ (2 : ℝ) = ∫ x, |(w : ℝ → ℝ) x| ^ (2 : ℝ) ∂μ by
      rw [show ‖w‖ = (∫ x, |(w : ℝ → ℝ) x| ^ (2 : ℝ) ∂μ) ^ (2 : ℝ)⁻¹ by
        rw [Lp.norm_def, (Lp.memLp w).eLpNorm_eq_integral_rpow_norm (by simp) ENNReal.ofReal_ne_top,
          ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by norm_num)]
        simp_rw [Real.norm_eq_abs]]
      exact Real.rpow_inv_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
        (by norm_num)]
    exact le_of_eq (integral_congr_ae (ae_of_all μ fun x ↦ by
      dsimp only [N]; rw [Real.rpow_one, Real.rpow_two, sq_abs, sq]))
  refine ⟨hN, 1, zero_lt_one, ?_⟩
  let y := linearDiscreteSolution ω (1 / 2) 1 1 0 1 (fun _ ↦ 0)
  let U : ℕ → Lp ℝ (ENNReal.ofReal 2) μ := fun n ↦ constLp (y n)
  let f : ℕ → Lp ℝ (ENNReal.ofReal 2) μ := fun _ ↦ 0
  have hω : IsCMPreservingWeights ω (1 / 2) :=
    grunwald_isCMPreservingWeights (by norm_num) (by norm_num)
  have hy_nn : ∀ n : ℕ, 0 ≤ y n := discreteComparison_le hω zero_lt_one zero_lt_one 0 monotone_id
    (by dsimp only [y]; norm_num) fun n hn ↦ by
      rw [discreteCaputo_const]; simp only [id_eq, mul_zero, add_zero]
      exact (linearDiscreteSolution_eq hω zero_lt_one zero_lt_one 0 1 (fun _ ↦ 0) hn).ge
  refine ⟨U, f, by dsimp only [U, y]; rw [linearDiscreteSolution_zero], fun n ↦ ?_,
    fun _ _ ↦ by dsimp only [f]; rw [norm_zero]; positivity, fun n hn ↦ ?_⟩
  · filter_upwards [hconst_ae (y n)] with x hx; rw [Pi.zero_apply, hx]; exact hy_nn n
  · have hy_eq := linearDiscreteSolution_eq hω zero_lt_one zero_lt_one 0 1 (fun _ ↦ 0) hn
    have hconst_add : ∀ a b : ℝ, constLp (a + b) = constLp a + constLp b := fun a b ↦ Lp.ext (by
      filter_upwards [hconst_ae (a + b), Lp.coeFn_add (constLp a) (constLp b), hconst_ae a,
        hconst_ae b] with x h1 h2 h3 h4; rw [h1, h2, Pi.add_apply, h3, h4])
    have hconst_sub : ∀ a b : ℝ, constLp (a - b) = constLp a - constLp b := fun a b ↦ Lp.ext (by
      filter_upwards [hconst_ae (a - b), Lp.coeFn_sub (constLp a) (constLp b), hconst_ae a,
        hconst_ae b] with x h1 h2 h3 h4; rw [h1, h2, Pi.sub_apply, h3, h4])
    have hconst_smul : ∀ c a : ℝ, constLp (c * a) = c • constLp a := fun c a ↦ Lp.ext (by
      filter_upwards [hconst_ae (c * a), Lp.coeFn_smul c (constLp a), hconst_ae a] with x h1 h2 h3
      rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3])
    have hconst_zero : constLp 0 = 0 := Lp.ext (by
      filter_upwards [hconst_ae 0, Lp.coeFn_zero ℝ (ENNReal.ofReal 2) μ] with x h1 h2
      rw [h1, h2, Pi.zero_apply])
    have hconst_sum : ∀ s : Finset ℕ, ∀ g : ℕ → ℝ,
        constLp (∑ k ∈ s, g k) = ∑ k ∈ s, constLp (g k) := fun s g ↦ by
      classical induction s using Finset.induction_on with
      | empty => simp [hconst_zero]
      | insert k s hk ih => rw [Finset.sum_insert hk, Finset.sum_insert hk, hconst_add, ih]
    have hcap_ae : ⇑(discreteCaputo ω (1 / 2) 1 U n) =ᵐ[μ]
        fun _ ↦ discreteCaputo ω (1 / 2) 1 y n := by
      rw [show discreteCaputo ω (1 / 2) 1 U n = constLp (discreteCaputo ω (1 / 2) 1 y n) by
        rw [discreteCaputo_def, discreteCaputo_def, smul_eq_mul, hconst_smul, hconst_sum]
        exact congrArg _ (Finset.sum_congr rfl fun k _ ↦ by
          rw [smul_eq_mul, hconst_smul, hconst_sub])]
      exact hconst_ae _
    have hc1 : (fun x ↦ ((U n : ℝ → ℝ) x) ^ ((2 : ℝ) - 1) *
          ⇑(discreteCaputo ω (1 / 2) 1 U n) x) =ᵐ[μ]
        fun _ ↦ y n * discreteCaputo ω (1 / 2) 1 y n := by
      filter_upwards [hconst_ae (y n), hcap_ae] with x h1 h2
      rw [h1, h2, show (2 : ℝ) - 1 = 1 by ring, Real.rpow_one]
    have hc2 : (fun x ↦ ((U n : ℝ → ℝ) x) ^ ((2 : ℝ) - 1) * N (U n) x) =ᵐ[μ]
        fun _ ↦ y n * y n := by
      filter_upwards [hconst_ae (y n)] with x h1
      dsimp only [N]; rw [h1, show (2 : ℝ) - 1 = 1 by ring, Real.rpow_one]
    have hc3 : (fun x ↦ ((U n : ℝ → ℝ) x) ^ ((2 : ℝ) - 1) * (f n : ℝ → ℝ) x) =ᵐ[μ] fun _ ↦ 0 := by
      filter_upwards [Lp.coeFn_zero ℝ (ENNReal.ofReal 2) μ] with x h1
      dsimp only [f]; rw [h1, Pi.zero_apply, mul_zero]
    rw [integral_congr_ae hc1, integral_congr_ae hc2, integral_congr_ae hc3,
      integral_const, integral_const, integral_zero, smul_eq_mul, smul_eq_mul, hvol_real, one_mul]
    have hmul := congr_arg (y n * ·) hy_eq
    simp only [mul_one, Real.rpow_zero, one_mul, mul_zero] at hmul ⊢; linarith

/-- Concrete non-vacuity witness for `pde_semidiscrete_ml_decay` on $L^2((0, 1))$ with linear
coercive operator $\mathcal{N}(w) = w$ ($s = 2$, $\gamma = 1$, $C_N = 1$, $\alpha = 1/2$) and
Grünwald–Letnikov time stepping. -/
theorem pde_semidiscrete_ml_decay_witness :
    let Ω : Set ℝ := Set.Ioo 0 1; let ω := grunwaldCoeff (1 / 2); let μ := volume.restrict Ω
    let _ : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; norm_num⟩
    let _ : Fact (1 ≤ ENNReal.ofReal 2) := ⟨by norm_num⟩
    let u₀ : Lp ℝ (ENNReal.ofReal 2) μ := MemLp.toLp (fun _ : ℝ ↦ (1 : ℝ)) (memLp_const (1 : ℝ))
    let N : Lp ℝ (ENNReal.ofReal 2) μ → (ℝ → ℝ) := fun w x ↦ (w : ℝ → ℝ) x
    (∀ w : Lp ℝ (ENNReal.ofReal 2) μ, (0 : ℝ → ℝ) ≤ᵐ[μ] (w : ℝ → ℝ) →
      ‖w‖ ^ ((2 : ℝ) - 1 + 1) ≤ 1 * ∫ x in Ω, ((w : ℝ → ℝ) x) ^ ((2 : ℝ) - 1) * N w x) ∧
      ∃ τ > 0, ∃ U f : ℕ → Lp ℝ (ENNReal.ofReal 2) μ,
        U 0 = u₀ ∧ (∀ n : ℕ, (0 : ℝ → ℝ) ≤ᵐ[μ] (U n : ℝ → ℝ)) ∧
        (∀ n : ℕ, 1 ≤ n →
          ‖f n‖ ≤ 1 * ((n : ℝ) * τ) ^ (0 : ℝ) / ((n : ℝ) * τ + 1) ^ ((1 / 2 : ℝ) + 0)) ∧
        (∀ n : ℕ, 1 ≤ n →
          (∫ x in Ω, ((U n : ℝ → ℝ) x) ^ ((2 : ℝ) - 1) * ⇑(discreteCaputo ω (1 / 2) τ U n) x) +
              1 * ((n : ℝ) * τ) ^ (0 : ℝ) *
                (∫ x in Ω, ((U n : ℝ → ℝ) x) ^ ((2 : ℝ) - 1) * N (U n) x) =
            ∫ x in Ω, ((U n : ℝ → ℝ) x) ^ ((2 : ℝ) - 1) * (f n : ℝ → ℝ) x) :=
  pde_semidiscrete_ml_decay_witness_aux (Set.Ioo 0 1)
    (by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; norm_num)

end PDEDecay

end Papers.arxiv_2407_00893
