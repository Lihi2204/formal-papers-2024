module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Elfiatoure, Mohammadali Mohammadi,
   Hien Quoc Ngo, Hyundong Shin, Michail Matthaiou, "Multiple-Target Detection in Cell-Free
   Massive MIMO-Assisted ISAC", arXiv:2404.17263 (v1), https://arxiv.org/abs/2404.17263.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_17263.JointOptimizationConvexity
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# JAP-OPA Algorithm Feasibility, Monotonicity, and Convergence

Soundness, feasibility preservation, monotonicity, boundedness above, and convergence of
Algorithm 1 (`JAP-OPA`), together with a non-degenerate `M = 2, K = 2, L = 2, N = 3`
non-vacuity witness for `(P1)`, `(P2)`, and `(P3)` self-feasibility.

## Main declarations

- `Papers.arxiv_2404_17263.IsJAPOPAStep`,
  `Papers.arxiv_2404_17263.japopa_feasible_all`: single-step optimality and iterate feasibility.
- `Papers.arxiv_2404_17263.japopa_penalty_step_le`,
  `Papers.arxiv_2404_17263.japopa_exactPenaltyObj_monotone`: penalized objective monotonicity.
- `Papers.arxiv_2404_17263.sinrFromCoeff_le_of_powerFeasible`,
  `Papers.arxiv_2404_17263.japopa_exactPenaltyObj_bddAbove`: uniform upper bound.
- `Papers.arxiv_2404_17263.japopa_exactPenaltyObj_tendsto_of_bddAbove`,
  `Papers.arxiv_2404_17263.japopa_exactPenaltyObj_tendsto`: convergence of Algorithm 1.
- `Papers.arxiv_2404_17263.exists_jointOpt_nonvacuity_witness`: intended-domain witness.

## Source correspondence

- `Final.tex` (`arXiv:2404.17263v1`, Section IV-A):
  - Algorithm 1: `IsJAPOPAStep`, `japopa_feasible_all`,
    `japopa_exactPenaltyObj_monotone`, `japopa_exactPenaltyObj_tendsto`.
-/

public section

namespace Papers.arxiv_2404_17263

open scoped BigOperators

/-! ### Section 5: Algorithm 1 (`JAP-OPA`) Feasibility, Monotonicity, and Convergence -/

/-- One step of Algorithm 1 (`JAP-OPA`): `(a₁, ηc₁, ηs₁, t₁)` is a `(P3)`-feasible maximizer
of `p2PenaltyObj` centered at `(a₀, ηc₀, ηs₀, t₀)`. -/
def IsJAPOPAStep {M K L : ℕ} (d lam pen : ℝ) (S W : Fin M → Finset (Fin K)) (N : ℕ)
    (ρ : ℝ) (θ : Fin M → Fin L → ℝ) (β γ : Fin M → Fin K → ℝ)
    (ϱ : Fin M → Fin K → Fin K → ℝ) (κ : ℝ)
    (a₀ : Fin M → ℝ) (ηc₀ : Fin M → Fin K → ℝ) (ηs₀ : Fin M → Fin L → ℝ) (t₀ : ℝ)
    (a₁ : Fin M → ℝ) (ηc₁ : Fin M → Fin K → ℝ) (ηs₁ : Fin M → Fin L → ℝ) (t₁ : ℝ) : Prop :=
  IsP3Feasible d lam S W N ρ θ β γ ϱ κ a₀ ηc₀ ηs₀ t₀ a₁ ηc₁ ηs₁ t₁ ∧
    ∀ a' ηc' ηs' t',
      IsP3Feasible d lam S W N ρ θ β γ ϱ κ a₀ ηc₀ ηs₀ t₀ a' ηc' ηs' t' →
        p2PenaltyObj pen a₀ a' t' ≤ p2PenaltyObj pen a₀ a₁ t₁

lemma isJAPOPAStep_def {M K L : ℕ} (d lam pen : ℝ) (S W : Fin M → Finset (Fin K)) (N : ℕ)
    (ρ : ℝ) (θ : Fin M → Fin L → ℝ) (β γ : Fin M → Fin K → ℝ)
    (ϱ : Fin M → Fin K → Fin K → ℝ) (κ : ℝ)
    (a₀ : Fin M → ℝ) (ηc₀ : Fin M → Fin K → ℝ) (ηs₀ : Fin M → Fin L → ℝ) (t₀ : ℝ)
    (a₁ : Fin M → ℝ) (ηc₁ : Fin M → Fin K → ℝ) (ηs₁ : Fin M → Fin L → ℝ) (t₁ : ℝ) :
    IsJAPOPAStep d lam pen S W N ρ θ β γ ϱ κ a₀ ηc₀ ηs₀ t₀ a₁ ηc₁ ηs₁ t₁ ↔
      IsP3Feasible d lam S W N ρ θ β γ ϱ κ a₀ ηc₀ ηs₀ t₀ a₁ ηc₁ ηs₁ t₁ ∧
        ∀ a' ηc' ηs' t',
          IsP3Feasible d lam S W N ρ θ β γ ϱ κ a₀ ηc₀ ηs₀ t₀ a' ηc' ηs' t' →
            p2PenaltyObj pen a₀ a' t' ≤ p2PenaltyObj pen a₀ a₁ t₁ :=
  (Iff.rfl)

theorem isJAPOPAStep_iff {M K L : ℕ} {d lam pen : ℝ} {S W : Fin M → Finset (Fin K)} {N : ℕ}
    {ρ : ℝ} {θ : Fin M → Fin L → ℝ} {β γ : Fin M → Fin K → ℝ}
    {ϱ : Fin M → Fin K → Fin K → ℝ} {κ : ℝ}
    {a₀ : Fin M → ℝ} {ηc₀ : Fin M → Fin K → ℝ} {ηs₀ : Fin M → Fin L → ℝ} {t₀ : ℝ}
    {a₁ : Fin M → ℝ} {ηc₁ : Fin M → Fin K → ℝ} {ηs₁ : Fin M → Fin L → ℝ} {t₁ : ℝ} :
    IsJAPOPAStep d lam pen S W N ρ θ β γ ϱ κ a₀ ηc₀ ηs₀ t₀ a₁ ηc₁ ηs₁ t₁ ↔
      IsP3Feasible d lam S W N ρ θ β γ ϱ κ a₀ ηc₀ ηs₀ t₀ a₁ ηc₁ ηs₁ t₁ ∧
        ∀ a' ηc' ηs' t',
          IsP3Feasible d lam S W N ρ θ β γ ϱ κ a₀ ηc₀ ηs₀ t₀ a' ηc' ηs' t' →
            p2PenaltyObj pen a₀ a' t' ≤ p2PenaltyObj pen a₀ a₁ t₁ :=
  (Iff.rfl)

/-- Every iterate of Algorithm 1 (`JAP-OPA`) starting from a `(P2)`-feasible point with `0 < t 0`
remains `0 < t n`, self-feasible for `(P3)`, `(P2)`-feasible, and relaxed-power feasible. -/
theorem japopa_feasible_all {M K L : ℕ} [NeZero K] {d lam pen : ℝ}
    {S W : Fin M → Finset (Fin K)} {N : ℕ} {ρ : ℝ} {θ : Fin M → Fin L → ℝ}
    {β γ : Fin M → Fin K → ℝ} {ϱ : Fin M → Fin K → Fin K → ℝ} {κ : ℝ}
    {a : ℕ → Fin M → ℝ} {ηc : ℕ → Fin M → Fin K → ℝ} {ηs : ℕ → Fin M → Fin L → ℝ}
    {t : ℕ → ℝ} {aInit : Fin M → ℝ}
    (h0 : IsP2Feasible d lam S W N ρ θ β γ ϱ κ aInit (a 0) (ηc 0) (ηs 0) (t 0))
    (ht0 : 0 < t 0)
    (hstep : ∀ n : ℕ,
      IsJAPOPAStep d lam pen S W N ρ θ β γ ϱ κ (a n) (ηc n) (ηs n) (t n)
        (a (n + 1)) (ηc (n + 1)) (ηs (n + 1)) (t (n + 1)))
    (hP : IsUEPartition S W) (hN : ∀ m, (S m).card < N) (hρ : 0 < ρ)
    (hβ : ∀ m k, 0 ≤ β m k) (hγ : ∀ m k, 0 ≤ γ m k) (hϱ : ∀ m k k', 0 ≤ ϱ m k k') :
    ∀ n : ℕ,
      0 < t n ∧
      IsP3Feasible d lam S W N ρ θ β γ ϱ κ (a n) (ηc n) (ηs n) (t n)
        (a n) (ηc n) (ηs n) (t n) ∧
      IsP2Feasible d lam S W N ρ θ β γ ϱ κ (a n) (a n) (ηc n) (ηs n) (t n) ∧
      (∀ m : Fin M, cAPPowerSum S W N (ηc n) γ m ≤ a n m) ∧
      (∀ m : Fin M, sAPPowerSum (ηs n) m ≤ (1 - a n m ^ 2) / (N : ℝ)) := by
  intro n
  induction n with
  | zero =>
      have hp3_0 := h0.to_isP3Feasible_self hP hN ht0 hρ hβ hγ hϱ
      obtain ⟨hp2_0, hcap_0, hsap_0⟩ :=
        hp3_0.to_isP2Feasible_and_relaxedPower hP hN ht0 hρ hβ hγ hϱ
      exact ⟨ht0, hp3_0, hp2_0, hcap_0, hsap_0⟩
  | succ n ih =>
      obtain ⟨htn, _, _, _, _⟩ := ih
      have hp3_step := (isJAPOPAStep_iff.mp (hstep n)).1
      have htn1 : 0 < t (n + 1) := (isP3Feasible_iff.mp hp3_step).2.2.2.2.2.2.2
      obtain ⟨hp2_n1, hcap_n1, hsap_n1⟩ :=
        hp3_step.to_isP2Feasible_and_relaxedPower hP hN htn hρ hβ hγ hϱ
      have hp3_n1 := hp2_n1.to_isP3Feasible_self hP hN htn1 hρ hβ hγ hϱ
      obtain ⟨hp2_self, _, _⟩ :=
        hp3_n1.to_isP2Feasible_and_relaxedPower hP hN htn1 hρ hβ hγ hϱ
      exact ⟨htn1, hp3_n1, hp2_self, hcap_n1, hsap_n1⟩

/-- One-step inequality chain for the penalized objective along `JAP-OPA`. -/
theorem japopa_penalty_step_le {M K L : ℕ} [NeZero K] {d lam pen : ℝ}
    {S W : Fin M → Finset (Fin K)} {N : ℕ} {ρ : ℝ} {θ : Fin M → Fin L → ℝ}
    {β γ : Fin M → Fin K → ℝ} {ϱ : Fin M → Fin K → Fin K → ℝ} {κ : ℝ}
    {a : ℕ → Fin M → ℝ} {ηc : ℕ → Fin M → Fin K → ℝ} {ηs : ℕ → Fin M → Fin L → ℝ}
    {t : ℕ → ℝ} {aInit : Fin M → ℝ}
    (h0 : IsP2Feasible d lam S W N ρ θ β γ ϱ κ aInit (a 0) (ηc 0) (ηs 0) (t 0))
    (ht0 : 0 < t 0) (hpen : 0 ≤ pen)
    (hstep : ∀ n : ℕ,
      IsJAPOPAStep d lam pen S W N ρ θ β γ ϱ κ (a n) (ηc n) (ηs n) (t n)
        (a (n + 1)) (ηc (n + 1)) (ηs (n + 1)) (t (n + 1)))
    (hP : IsUEPartition S W) (hN : ∀ m, (S m).card < N) (hρ : 0 < ρ)
    (hβ : ∀ m k, 0 ≤ β m k) (hγ : ∀ m k, 0 ≤ γ m k) (hϱ : ∀ m k k', 0 ≤ ϱ m k k')
    (n : ℕ) :
    exactPenaltyObj pen (a n) (t n) ≤ p2PenaltyObj pen (a n) (a (n + 1)) (t (n + 1)) ∧
      p2PenaltyObj pen (a n) (a (n + 1)) (t (n + 1)) ≤
        exactPenaltyObj pen (a (n + 1)) (t (n + 1)) := by
  have hp3_self := (japopa_feasible_all h0 ht0 hstep hP hN hρ hβ hγ hϱ n).2.1
  have hmax := (isJAPOPAStep_iff.mp (hstep n)).2
  constructor
  · rw [← p2PenaltyObj_self pen (a n) (t n)]
    exact hmax (a n) (ηc n) (ηs n) (t n) hp3_self
  · exact p2PenaltyObj_le_exactPenaltyObj hpen (a n) (a (n + 1)) (t (n + 1))

/-- Monotone non-decreasing property of `exactPenaltyObj` across `JAP-OPA` iterations. -/
theorem japopa_exactPenaltyObj_monotone {M K L : ℕ} [NeZero K] {d lam pen : ℝ}
    {S W : Fin M → Finset (Fin K)} {N : ℕ} {ρ : ℝ} {θ : Fin M → Fin L → ℝ}
    {β γ : Fin M → Fin K → ℝ} {ϱ : Fin M → Fin K → Fin K → ℝ} {κ : ℝ}
    {a : ℕ → Fin M → ℝ} {ηc : ℕ → Fin M → Fin K → ℝ} {ηs : ℕ → Fin M → Fin L → ℝ}
    {t : ℕ → ℝ} {aInit : Fin M → ℝ}
    (h0 : IsP2Feasible d lam S W N ρ θ β γ ϱ κ aInit (a 0) (ηc 0) (ηs 0) (t 0))
    (ht0 : 0 < t 0) (hpen : 0 ≤ pen)
    (hstep : ∀ n : ℕ,
      IsJAPOPAStep d lam pen S W N ρ θ β γ ϱ κ (a n) (ηc n) (ηs n) (t n)
        (a (n + 1)) (ηc (n + 1)) (ηs (n + 1)) (t (n + 1)))
    (hP : IsUEPartition S W) (hN : ∀ m, (S m).card < N) (hρ : 0 < ρ)
    (hβ : ∀ m k, 0 ≤ β m k) (hγ : ∀ m k, 0 ≤ γ m k) (hϱ : ∀ m k k', 0 ≤ ϱ m k k') :
    Monotone (fun n : ℕ ↦ exactPenaltyObj pen (a n) (t n)) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  obtain ⟨h1, h2⟩ := japopa_penalty_step_le h0 ht0 hpen hstep hP hN hρ hβ hγ hϱ n
  exact le_trans h1 h2

/-- Uniform upper bound on `sinrFromCoeff` from per-AP C-AP power budget and `[0, 1]` modes. -/
theorem sinrFromCoeff_le_of_powerFeasible {M K L : ℕ} {S W : Fin M → Finset (Fin K)} {N : ℕ}
    {ρ : ℝ} {β γ : Fin M → Fin K → ℝ} {ϱ : Fin M → Fin K → Fin K → ℝ}
    {a : Fin M → ℝ} {ηc : Fin M → Fin K → ℝ} {ηs : Fin M → Fin L → ℝ}
    (hP : IsUEPartition S W) (hN : ∀ m, (S m).card < N) (hρ : 0 ≤ ρ)
    (ha : ∀ m, a m ∈ Set.Icc (0 : ℝ) 1) (hηc : ∀ m k, 0 ≤ ηc m k)
    (hηs : ∀ m l, 0 ≤ ηs m l) (hβ : ∀ m k, 0 ≤ β m k) (hγ : ∀ m k, 0 ≤ γ m k)
    (hϱ : ∀ m k k', 0 ≤ ϱ m k k') (hcap : ∀ m, cAPPowerSum S W N ηc γ m ≤ a m) (k : Fin K) :
    sinrFromCoeff S W N ρ β γ ϱ a ηc ηs k ≤
      ρ * (∑ m : Fin M, Real.sqrt ((N : ℝ) * γ m k) * (1 + (N : ℝ))) ^ 2 := by
  have hden_ge : 1 ≤ sinrDenom ρ N β γ ϱ a ηc ηs k := by
    rw [sinrDenom_def]
    have h1 : 0 ≤ ∑ m : Fin M, ∑ k' : Fin K, a m * ηc m k' * γ m k' * ϱ m k k' :=
      Finset.sum_nonneg fun m _ ↦ Finset.sum_nonneg fun k' _ ↦
        mul_nonneg (mul_nonneg (mul_nonneg (ha m).1 (hηc m k')) (hγ m k')) (hϱ m k k')
    have h2 : 0 ≤ ∑ m : Fin M, ∑ l : Fin L, ηs m l * (N : ℝ) * (1 - a m) * β m k :=
      Finset.sum_nonneg fun m _ ↦ Finset.sum_nonneg fun l _ ↦ by
        have ha1 : 0 ≤ 1 - a m := sub_nonneg.mpr (ha m).2
        have hη : 0 ≤ ηs m l := hηs m l
        have hβmk : 0 ≤ β m k := hβ m k
        positivity
    linarith [mul_nonneg hρ h1, mul_nonneg hρ h2]
  have hnum_le :
      (∑ m : Fin M, Real.sqrt (a m * ηc m k) * γ m k * fCoeff S W N m k) ^ 2 ≤
        (∑ m : Fin M, Real.sqrt ((N : ℝ) * γ m k) * (1 + (N : ℝ))) ^ 2 := by
    have hnonneg :
        0 ≤ ∑ m : Fin M, Real.sqrt (a m * ηc m k) * γ m k * fCoeff S W N m k :=
      Finset.sum_nonneg fun m _ ↦
        mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (hγ m k)) (fCoeff_nonneg S W N m k)
    have hsum_le :
        ∑ m : Fin M, Real.sqrt (a m * ηc m k) * γ m k * fCoeff S W N m k ≤
          ∑ m : Fin M, Real.sqrt ((N : ℝ) * γ m k) * (1 + (N : ℝ)) := by
      refine Finset.sum_le_sum fun m _ ↦ ?_
      have hNpos : 0 < (N : ℝ) :=
        Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le _) (hN m))
      have hterm_le : ηc m k * γ m k * νCoeff S W N m k ≤ 1 := by
        have hs :
            ηc m k * γ m k * νCoeff S W N m k ≤ cAPPowerSum S W N ηc γ m := by
          rw [cAPPowerSum_def]
          exact Finset.single_le_sum (f := fun k' ↦ ηc m k' * γ m k' * νCoeff S W N m k')
            (fun k' _ ↦ mul_nonneg (mul_nonneg (hηc m k') (hγ m k'))
              (νCoeff_pos hP hN m k').le)
            (Finset.mem_univ k)
        exact le_trans hs (le_trans (hcap m) (ha m).2)
      have hinv : ηc m k * γ m k * (N : ℝ)⁻¹ ≤ 1 := by
        have hmul : 0 ≤ ηc m k * γ m k := mul_nonneg (hηc m k) (hγ m k)
        exact le_trans (mul_le_mul_of_nonneg_left (inv_le_νCoeff hP hN m k) hmul) hterm_le
      have hηγ : ηc m k * γ m k ≤ (N : ℝ) := by
        calc
          ηc m k * γ m k = (ηc m k * γ m k * (N : ℝ)⁻¹) * (N : ℝ) := by
              field_simp [hNpos.ne']
          _ ≤ 1 * (N : ℝ) := mul_le_mul_of_nonneg_right hinv hNpos.le
          _ = (N : ℝ) := one_mul _
      have hsq1 : a m * ηc m k * γ m k ^ 2 ≤ (N : ℝ) * γ m k := by
        have h1 : a m * ηc m k * γ m k ^ 2 ≤ 1 * (ηc m k * γ m k * γ m k) := by
          have ha1 : a m ≤ 1 := (ha m).2
          have hnon : 0 ≤ ηc m k * γ m k ^ 2 := mul_nonneg (hηc m k) (sq_nonneg _)
          nlinarith
        have h2 : ηc m k * γ m k * γ m k ≤ (N : ℝ) * γ m k :=
          mul_le_mul_of_nonneg_right hηγ (hγ m k)
        linarith
      have hsqrt_le :
          Real.sqrt (a m * ηc m k) * γ m k ≤ Real.sqrt ((N : ℝ) * γ m k) := by
        have hrew :
            Real.sqrt (a m * ηc m k) * γ m k = Real.sqrt (a m * ηc m k * γ m k ^ 2) := by
          rw [Real.sqrt_mul (mul_nonneg (ha m).1 (hηc m k)), Real.sqrt_sq (hγ m k)]
        rw [hrew]
        exact Real.sqrt_le_sqrt hsq1
      exact mul_le_mul hsqrt_le (fCoeff_le_one_add S W N m k)
        (fCoeff_nonneg S W N m k) (Real.sqrt_nonneg _)
    exact pow_le_pow_left₀ hnonneg hsum_le 2
  rw [sinrFromCoeff_def, ← sinrDenom_def]
  calc
    (ρ * (∑ m : Fin M, Real.sqrt (a m * ηc m k) * γ m k * fCoeff S W N m k) ^ 2) /
          sinrDenom ρ N β γ ϱ a ηc ηs k ≤
        (ρ * (∑ m : Fin M, Real.sqrt (a m * ηc m k) * γ m k * fCoeff S W N m k) ^ 2) / 1 :=
      div_le_div_of_nonneg_left (mul_nonneg hρ (sq_nonneg _)) zero_lt_one hden_ge
    _ = ρ * (∑ m : Fin M, Real.sqrt (a m * ηc m k) * γ m k * fCoeff S W N m k) ^ 2 := div_one _
    _ ≤ ρ * (∑ m : Fin M, Real.sqrt ((N : ℝ) * γ m k) * (1 + (N : ℝ))) ^ 2 :=
      mul_le_mul_of_nonneg_left hnum_le hρ

/-- Boundedness above of `exactPenaltyObj` along `JAP-OPA` iterations. -/
theorem japopa_exactPenaltyObj_bddAbove {M K L : ℕ} [NeZero K] {d lam pen : ℝ}
    {S W : Fin M → Finset (Fin K)} {N : ℕ} {ρ : ℝ} {θ : Fin M → Fin L → ℝ}
    {β γ : Fin M → Fin K → ℝ} {ϱ : Fin M → Fin K → Fin K → ℝ} {κ : ℝ}
    {a : ℕ → Fin M → ℝ} {ηc : ℕ → Fin M → Fin K → ℝ} {ηs : ℕ → Fin M → Fin L → ℝ}
    {t : ℕ → ℝ} {aInit : Fin M → ℝ}
    (h0 : IsP2Feasible d lam S W N ρ θ β γ ϱ κ aInit (a 0) (ηc 0) (ηs 0) (t 0))
    (ht0 : 0 < t 0) (hpen : 0 ≤ pen)
    (hstep : ∀ n : ℕ,
      IsJAPOPAStep d lam pen S W N ρ θ β γ ϱ κ (a n) (ηc n) (ηs n) (t n)
        (a (n + 1)) (ηc (n + 1)) (ηs (n + 1)) (t (n + 1)))
    (hP : IsUEPartition S W) (hN : ∀ m, (S m).card < N) (hρ : 0 < ρ)
    (hβ : ∀ m k, 0 ≤ β m k) (hγ : ∀ m k, 0 ≤ γ m k) (hϱ : ∀ m k k', 0 ≤ ϱ m k k') :
    BddAbove (Set.range (fun n : ℕ ↦ exactPenaltyObj pen (a n) (t n))) := by
  let k₀ : Fin K := 0
  refine ⟨ρ * (∑ m : Fin M, Real.sqrt ((N : ℝ) * γ m k₀) * (1 + (N : ℝ))) ^ 2, ?_⟩
  rintro y ⟨n, rfl⟩
  obtain ⟨_, _, hp2, hcap, _⟩ := japopa_feasible_all h0 ht0 hstep hP hN hρ hβ hγ hϱ n
  obtain ⟨hsinr, _, _, _, ha, hηc, hηs⟩ := (isP2Feasible_iff).mp hp2
  have hpen_le : exactPenaltyObj pen (a n) (t n) ≤ t n := by
    rw [exactPenaltyObj_def]
    have hsum : 0 ≤ ∑ m : Fin M, (a n m - a n m ^ 2) :=
      Finset.sum_nonneg fun m _ ↦ sub_nonneg.mpr (sq_le_self_of_mem_Icc (ha m))
    nlinarith
  have ht_le : t n ≤ sinrFromCoeff S W N ρ β γ ϱ (a n) (ηc n) (ηs n) k₀ := hsinr k₀
  have hsinr_le :=
    sinrFromCoeff_le_of_powerFeasible hP hN hρ.le ha hηc hηs hβ hγ hϱ hcap k₀
  exact le_trans hpen_le (le_trans ht_le hsinr_le)

/-- Convergence of the `JAP-OPA` penalized objective sequence to its supremum given an explicit
upper bound. -/
theorem japopa_exactPenaltyObj_tendsto_of_bddAbove {M K L : ℕ} [NeZero K] {d lam pen : ℝ}
    {S W : Fin M → Finset (Fin K)} {N : ℕ} {ρ : ℝ} {θ : Fin M → Fin L → ℝ}
    {β γ : Fin M → Fin K → ℝ} {ϱ : Fin M → Fin K → Fin K → ℝ} {κ : ℝ}
    {a : ℕ → Fin M → ℝ} {ηc : ℕ → Fin M → Fin K → ℝ} {ηs : ℕ → Fin M → Fin L → ℝ}
    {t : ℕ → ℝ} {aInit : Fin M → ℝ}
    (h0 : IsP2Feasible d lam S W N ρ θ β γ ϱ κ aInit (a 0) (ηc 0) (ηs 0) (t 0))
    (ht0 : 0 < t 0) (hpen : 0 ≤ pen)
    (hstep : ∀ n : ℕ,
      IsJAPOPAStep d lam pen S W N ρ θ β γ ϱ κ (a n) (ηc n) (ηs n) (t n)
        (a (n + 1)) (ηc (n + 1)) (ηs (n + 1)) (t (n + 1)))
    (hP : IsUEPartition S W) (hN : ∀ m, (S m).card < N) (hρ : 0 < ρ)
    (hβ : ∀ m k, 0 ≤ β m k) (hγ : ∀ m k, 0 ≤ γ m k) (hϱ : ∀ m k k', 0 ≤ ϱ m k k')
    (hbdd : BddAbove (Set.range (fun n : ℕ ↦ exactPenaltyObj pen (a n) (t n)))) :
    Filter.Tendsto (fun n : ℕ ↦ exactPenaltyObj pen (a n) (t n)) Filter.atTop
      (nhds (⨆ n : ℕ, exactPenaltyObj pen (a n) (t n))) :=
  tendsto_atTop_ciSup (japopa_exactPenaltyObj_monotone h0 ht0 hpen hstep hP hN hρ hβ hγ hϱ) hbdd

/-- Unconditional convergence of Algorithm 1 (`JAP-OPA`) penalized objective sequence. -/
theorem japopa_exactPenaltyObj_tendsto {M K L : ℕ} [NeZero K] {d lam pen : ℝ}
    {S W : Fin M → Finset (Fin K)} {N : ℕ} {ρ : ℝ} {θ : Fin M → Fin L → ℝ}
    {β γ : Fin M → Fin K → ℝ} {ϱ : Fin M → Fin K → Fin K → ℝ} {κ : ℝ}
    {a : ℕ → Fin M → ℝ} {ηc : ℕ → Fin M → Fin K → ℝ} {ηs : ℕ → Fin M → Fin L → ℝ}
    {t : ℕ → ℝ} {aInit : Fin M → ℝ}
    (h0 : IsP2Feasible d lam S W N ρ θ β γ ϱ κ aInit (a 0) (ηc 0) (ηs 0) (t 0))
    (ht0 : 0 < t 0) (hpen : 0 ≤ pen)
    (hstep : ∀ n : ℕ,
      IsJAPOPAStep d lam pen S W N ρ θ β γ ϱ κ (a n) (ηc n) (ηs n) (t n)
        (a (n + 1)) (ηc (n + 1)) (ηs (n + 1)) (t (n + 1)))
    (hP : IsUEPartition S W) (hN : ∀ m, (S m).card < N) (hρ : 0 < ρ)
    (hβ : ∀ m k, 0 ≤ β m k) (hγ : ∀ m k, 0 ≤ γ m k) (hϱ : ∀ m k k', 0 ≤ ϱ m k k') :
    Filter.Tendsto (fun n : ℕ ↦ exactPenaltyObj pen (a n) (t n)) Filter.atTop
      (nhds (⨆ n : ℕ, exactPenaltyObj pen (a n) (t n))) :=
  japopa_exactPenaltyObj_tendsto_of_bddAbove h0 ht0 hpen hstep hP hN hρ hβ hγ hϱ
    (japopa_exactPenaltyObj_bddAbove h0 ht0 hpen hstep hP hN hρ hβ hγ hϱ)

/-! ### Section 6: Intended-Domain Non-Vacuity Witness -/

/-- Non-degenerate `M = 2, K = 2, L = 2, N = 3` witness proving joint non-vacuity of `(P1)`,
`(P2)`, and `(P3)` self-feasibility under positive `t > 0`, `κ > 0`, and `0 < |S 0| < K`. -/
theorem exists_jointOpt_nonvacuity_witness :
    ∃ (β : Fin 2 → Fin 2 → ℝ) (θ : Fin 2 → Fin 2 → ℝ) (S W : Fin 2 → Finset (Fin 2))
      (a : Fin 2 → ℝ) (ηc ηs : Fin 2 → Fin 2 → ℝ) (t κ : ℝ),
      (∀ m k, 0 < β m k) ∧
      IsUEPartition S W ∧
      (0 < (S 0).card ∧ (S 0).card < 2) ∧
      (∀ m, (S m).card < 3) ∧
      0 < t ∧
      0 < κ ∧
      IsP1Feasible 1 2 S W 3 θ (fun m k ↦ mmseGain 4 1 (β m k)) κ a ηc ηs ∧
      IsP2Feasible 1 2 S W 3 1 θ β (fun m k ↦ mmseGain 4 1 (β m k))
        (ϱTrueCoeff S W 3 β (fun m k ↦ mmseGain 4 1 (β m k))) κ a a ηc ηs t ∧
      IsP3Feasible 1 2 S W 3 1 θ β (fun m k ↦ mmseGain 4 1 (β m k))
        (ϱTrueCoeff S W 3 β (fun m k ↦ mmseGain 4 1 (β m k))) κ a ηc ηs t a ηc ηs t := by
  let β : Fin 2 → Fin 2 → ℝ := fun _ k ↦ if k = 0 then 2 else 1 / 2
  let θ : Fin 2 → Fin 2 → ℝ := fun _ l ↦ if l = 0 then 0 else Real.pi / 2
  let S : Fin 2 → Finset (Fin 2) := fun _ ↦ {0}
  let W : Fin 2 → Finset (Fin 2) := fun _ ↦ {1}
  let a : Fin 2 → ℝ := ![1, 0]
  let ηc : Fin 2 → Fin 2 → ℝ := fun m _ ↦ if m = 0 then 1 / 12 else 0
  let ηs : Fin 2 → Fin 2 → ℝ := fun m _ ↦ if m = 1 then 1 / 6 else 0
  let γ : Fin 2 → Fin 2 → ℝ := fun m k ↦ mmseGain 4 1 (β m k)
  let t : ℝ := p1Objective S W 3 1 β γ (ϱTrueCoeff S W 3 β γ) a ηc ηs
  let κ : ℝ := Finset.univ.inf' Finset.univ_nonempty
    (fun l : Fin 2 ↦ masrClosed 1 2 S W 3 θ a ηc ηs γ l)
  have hβ : ∀ m k, 0 < β m k := fun m k ↦ by fin_cases k <;> simp [β]
  have hP : IsUEPartition S W := (isUEPartition_iff).mpr fun m ↦ ⟨by decide, by decide⟩
  have hN : ∀ m, (S m).card < 3 := fun m ↦ by decide
  have hγpos : ∀ m k, 0 < γ m k := fun m k ↦ mmseGain_pos (by norm_num) (by norm_num) (hβ m k)
  have hγle : ∀ m k, γ m k ≤ β m k :=
    fun m k ↦ mmseGain_le (by norm_num) (by norm_num) (hβ m k).le
  have hϱ : ∀ m k₁ k₂, 0 ≤ ϱTrueCoeff S W 3 β γ m k₁ k₂ :=
    fun m k₁ k₂ ↦ ϱTrueCoeff_nonneg hN (fun m k ↦ (hβ m k).le) hγle m k₁ k₂
  have hηc0 : ∀ m k, 0 ≤ ηc m k := fun m k ↦ by fin_cases m <;> norm_num [ηc]
  have hηs0 : ∀ m l, 0 ≤ ηs m l := fun m l ↦ by fin_cases m <;> norm_num [ηs]
  have hbin : ∀ m : Fin 2, a m = 0 ∨ a m = 1 := fun m ↦ by fin_cases m <;> simp [a]
  have ha01 : ∀ m : Fin 2, a m ∈ Set.Icc (0 : ℝ) 1 := by
    intro m
    rcases hbin m with ha0 | ha1
    · simp [ha0]
    · simp [ha1]
  have hsinr : ∀ k : Fin 2, 0 < sinrFromCoeff S W 3 1 β γ (ϱTrueCoeff S W 3 β γ) a ηc ηs k := by
    intro k
    rw [sinrFromCoeff_def, ← sinrDenom_def]
    refine div_pos ?_ (sinrDenom_pos zero_le_one ha01 hηc0 hηs0
      (fun m k ↦ (hβ m k).le) (fun m k ↦ (hγpos m k).le) hϱ k)
    have hs : 0 < ∑ m : Fin 2, Real.sqrt (a m * ηc m k) * γ m k * fCoeff S W 3 m k := by
      have hterm0 : 0 < Real.sqrt (a 0 * ηc 0 k) * γ 0 k * fCoeff S W 3 0 k := by
        have ha0 : a 0 = 1 := rfl
        have hη0 : ηc 0 k = 1 / 12 := rfl
        rw [ha0, hη0]
        exact mul_pos (mul_pos (Real.sqrt_pos.mpr (by norm_num)) (hγpos 0 k))
          (fCoeff_pos hP (by norm_num) 0 k)
      have hterm1 : 0 ≤ Real.sqrt (a 1 * ηc 1 k) * γ 1 k * fCoeff S W 3 1 k :=
        mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (hγpos 1 k).le) (fCoeff_nonneg S W 3 1 k)
      rw [Fin.sum_univ_two]
      linarith
    exact mul_pos one_pos (sq_pos_of_pos hs)
  have hmasr : ∀ l : Fin 2, 0 < masrClosed 1 2 S W 3 θ a ηc ηs γ l := by
    intro l
    rw [masrClosed_def]
    refine div_pos ?_ ?_
    · fin_cases l <;> simp [a, ηs]
    · have hcom : 0 < ∑ m : Fin 2, ∑ k : Fin 2, a m * ηc m k * γ m k * νCoeff S W 3 m k := by
        have h00 : 0 < a 0 * ηc 0 0 * γ 0 0 * νCoeff S W 3 0 0 := by
          have ha0 : a 0 = 1 := rfl
          have hη0 : ηc 0 0 = 1 / 12 := rfl
          rw [ha0, hη0]
          exact mul_pos (mul_pos (by norm_num) (hγpos 0 0)) (νCoeff_pos hP hN 0 0)
        have hnn : ∀ m k, 0 ≤ a m * ηc m k * γ m k * νCoeff S W 3 m k := fun m k ↦
          mul_nonneg (mul_nonneg (mul_nonneg (ha01 m).1 (hηc0 m k)) (hγpos m k).le)
            (νCoeff_pos hP hN m k).le
        have hsum0 : a 0 * ηc 0 0 * γ 0 0 * νCoeff S W 3 0 0 ≤
            ∑ k : Fin 2, a 0 * ηc 0 k * γ 0 k * νCoeff S W 3 0 k :=
          Finset.single_le_sum (fun k _ ↦ hnn 0 k) (Finset.mem_univ 0)
        have hsumM : (∑ k : Fin 2, a 0 * ηc 0 k * γ 0 k * νCoeff S W 3 0 k) ≤
            ∑ m : Fin 2, ∑ k : Fin 2, a m * ηc m k * γ m k * νCoeff S W 3 m k :=
          Finset.single_le_sum (fun m _ ↦ Finset.sum_nonneg fun k _ ↦ hnn m k) (Finset.mem_univ 0)
        linarith
      have hsdl : 0 ≤ ∑ m : Fin 2, ∑ l' ∈ Finset.univ.erase l,
          (1 - a m) * ηs m l' *
            ‖star (ulaResponse 1 2 (θ m l) 3) ⬝ᵥ ulaResponse 1 2 (θ m l') 3‖ ^ 2 :=
        Finset.sum_nonneg fun m _ ↦ Finset.sum_nonneg fun l' _ ↦ by
          have ha1 : 0 ≤ 1 - a m := sub_nonneg.mpr (ha01 m).2
          have hη : 0 ≤ ηs m l' := hηs0 m l'
          positivity
      linarith
  have ht : 0 < t := by
    dsimp only [t]
    rw [p1Objective_def, Finset.lt_inf'_iff]
    intro k _
    exact hsinr k
  have hκ : 0 < κ := by
    dsimp only [κ]
    rw [Finset.lt_inf'_iff]
    intro l _
    exact hmasr l
  have hpow : IsPowerFeasible S W 3 γ a ηc ηs := by
    rw [isPowerFeasible_iff]
    constructor
    · intro m
      fin_cases m
      · simp [cAPPowerSum_def, νCoeff_def, β, S, W, a, ηc, γ, mmseGain_def]
        norm_num
      · simp [cAPPowerSum_def, νCoeff_def, β, S, W, a, ηc, γ, mmseGain_def]
    · intro m
      fin_cases m
      · simp [sAPPowerSum_def, a, ηs]
      · simp [sAPPowerSum_def, a, ηs]
        norm_num
  have hp1 : IsP1Feasible 1 2 S W 3 θ γ κ a ηc ηs :=
    (isP1Feasible_iff).mpr ⟨fun l ↦ Finset.inf'_le _ (Finset.mem_univ l), hpow, hbin, hηc0, hηs0⟩
  have htsinr : ∀ k : Fin 2, t ≤ sinrFromCoeff S W 3 1 β γ (ϱTrueCoeff S W 3 β γ) a ηc ηs k :=
    le_p1Objective_iff.mp le_rfl
  refine ⟨β, θ, S, W, a, ηc, ηs, t, κ, hβ, hP, by decide, hN, ht, hκ, hp1,
    hp1.to_isP2Feasible_self htsinr, ?_⟩
  exact hp1.to_isP3Feasible_self htsinr hP hN ht zero_lt_one
    (fun m k ↦ (hβ m k).le) (fun m k ↦ (hγpos m k).le) hϱ

end Papers.arxiv_2404_17263
