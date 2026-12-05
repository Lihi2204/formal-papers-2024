module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Slavomír Hanzely, Farshed Abdukhakimov,
   Martin Takáč, "Newton Method Revisited: Global Convergence Rates up to $\mathcal
   {O}\left(k^{-3} \right)$ for Stepsize Schedules and Linesearch Procedures", arXiv:2405.18926
   (v1), https://arxiv.org/abs/2405.18926. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_18926.LocalNorms

/-!
# One-Step Decrease Telescoping and Global Convergence Rate Lemma

Reciprocal-power telescoping bounds, consecutive dual-norm arithmetic-geometric mean chains, and
the global sublinear-plus-linear convergence rate for second-order methods satisfying a power
one-step objective decrease condition on `EuclideanSpace ℝ (Fin d)`
(`UN.tex`, `arXiv:2405.18926v1`).

## Main declarations

- **One-step decrease predicates and sublevel-set invariance**:
  - `Papers.arxiv_2405_18926.HasOneStepDecrease`,
    `Papers.arxiv_2405_18926.hasOneStepDecrease_def`,
    `Papers.arxiv_2405_18926.hasOneStepDecrease_iff`,
    `Papers.arxiv_2405_18926.HasOneStepDecrease.le_sub`,
    `Papers.arxiv_2405_18926.HasOneStepDecrease.apply_succ_le`,
    `Papers.arxiv_2405_18926.HasOneStepDecrease.antitone`,
    `Papers.arxiv_2405_18926.HasOneStepDecrease.mem_initialLevelSet`.
  - `Papers.arxiv_2405_18926.HasOneStepDecreaseUpTo`,
    `Papers.arxiv_2405_18926.hasOneStepDecreaseUpTo_def`,
    `Papers.arxiv_2405_18926.hasOneStepDecreaseUpTo_iff`,
    `Papers.arxiv_2405_18926.hasOneStepDecreaseUpTo_zero`,
    `Papers.arxiv_2405_18926.HasOneStepDecreaseUpTo.le_sub`,
    `Papers.arxiv_2405_18926.HasOneStepDecreaseUpTo.mono`,
    `Papers.arxiv_2405_18926.HasOneStepDecrease.upTo`,
    `Papers.arxiv_2405_18926.HasOneStepDecreaseUpTo.apply_succ_le`,
    `Papers.arxiv_2405_18926.HasOneStepDecreaseUpTo.antitone`,
    `Papers.arxiv_2405_18926.HasOneStepDecreaseUpTo.mem_initialLevelSet`.
  - `Papers.arxiv_2405_18926.HasBoundedHessianChange.shift`.
- **Concave power inequality and telescoping dual-norm sums**:
  - `Papers.arxiv_2405_18926.rpow_sub_rpow_ge_of_pos`,
    `Papers.arxiv_2405_18926.rpow_sub_rpow_ge_of_mem_Icc`.
  - `Papers.arxiv_2405_18926.sum_dualNorm_ratio_le_inv_rpow_sub`.
  - `Papers.arxiv_2405_18926.sum_dualNorm_ratio_ge_of_hasBoundedHessianChange`,
    `Papers.arxiv_2405_18926.sum_dualNorm_ratio_ge_sub_two_mul_log`,
    `Papers.arxiv_2405_18926.sum_dualNorm_ratio_ge_sub_two_mul_log_diam`.
- **Global convergence rate and statement sharpness**:
  - `Papers.arxiv_2405_18926.suboptimality_le_of_one_step_decrease`,
    `Papers.arxiv_2405_18926.HasOneStepDecrease.suboptimality_le`.
  - `Papers.arxiv_2405_18926.exists_counterexample_lemma_six_gamma_numerator`.

## Source correspondence

- `UN.tex` (`arXiv:2405.18926v1`):
  - Section 4 (`\label{le:one_step_to_rate}`,
    lines 517–527): `HasOneStepDecrease`, `HasOneStepDecreaseUpTo`,
    `suboptimality_le_of_one_step_decrease`, `HasOneStepDecrease.suboptimality_le`,
    `exists_counterexample_lemma_six_gamma_numerator`.
  - Appendix proof of `\label{le:one_step_to_rate}` (`\label{eq:concave}`, lines 1751–1795):
    `rpow_sub_rpow_ge_of_pos`,
    `rpow_sub_rpow_ge_of_mem_Icc`, `sum_dualNorm_ratio_le_inv_rpow_sub`,
    `sum_dualNorm_ratio_ge_of_hasBoundedHessianChange`,
    `sum_dualNorm_ratio_ge_sub_two_mul_log`,
    `sum_dualNorm_ratio_ge_sub_two_mul_log_diam`.

## Formalization notes

- **Placement of the Hessian-change constant `γ` in `\label{le:one_step_to_rate}`
  (`arXiv:2405.18926v1`, `UN.tex` line 525 and proof lines 1774, 1792)**:
  In `\label{def:cbound}` (line 489), the Hessian-change parameter `0 < γ` is defined as a lower
  bound `γ ≤ ‖∇f(x^{k+1})‖_{x^k}^{*2} / ‖∇f(x^{k+1})‖_{x^{k+1}}^{*2}` (for example `γ = μ / L` on
  `μ`-strongly convex `L`-smooth objectives, line 494). In the proof step
  `\label{eq:one_step_universal}` (line 1774), the geometric mean of those consecutive dual-norm
  ratios is bounded below by `1 / γ` rather than `γ`, placing `(2 * γ * (q - 1)) ^ (q - 1)` in the
  numerator of line 525 (alongside a minor index typo `exp(-k / 4)` for `exp(-n / 4)`) in place
  of `(2 * γ⁻¹ * (q - 1)) ^ (q - 1)`. `exists_counterexample_lemma_six_gamma_numerator`
  constructs a smooth strictly convex quadratic objective on `EuclideanSpace ℝ (Fin 1)` and a
  damped Newton iterate sequence satisfying all hypotheses of `\label{le:one_step_to_rate}` (with
  exact diameter `D = levelSetDiam f (x 0)`) on which the un-inverted formula fails strictly, while
  `suboptimality_le_of_one_step_decrease` proves the repaired rate bound with `γ⁻¹`.
-/

public section

open Optimization Set
open scoped Gradient

namespace Papers.arxiv_2405_18926

/-! ### One-step decrease predicates and sublevel-set invariance -/

section OneStepDecrease

variable {d : ℕ}

/-- Uniform one-step objective-decrease condition with smoothness parameter `q` and constant `c₅`
for an infinite iterate sequence `x : ℕ → EuclideanSpace ℝ (Fin d)`. -/
def HasOneStepDecrease (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin d)) (q c₅ : ℝ) : Prop :=
  ∀ k : ℕ,
    c₅ * (localDualNorm f (x k) (gradient f (x (k + 1))) ^ 2 /
      localDualNorm f (x k) (gradient f (x k)) ^ ((q - 2) / (q - 1))) ≤
      f (x k) - f (x (k + 1))

lemma hasOneStepDecrease_def (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin d)) (q c₅ : ℝ) :
    HasOneStepDecrease f x q c₅ =
      ∀ k : ℕ,
        c₅ * (localDualNorm f (x k) (gradient f (x (k + 1))) ^ 2 /
          localDualNorm f (x k) (gradient f (x k)) ^ ((q - 2) / (q - 1))) ≤
          f (x k) - f (x (k + 1)) := by
  unfold HasOneStepDecrease; rfl

@[grind =]
lemma hasOneStepDecrease_iff {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin d)} {q c₅ : ℝ} :
    HasOneStepDecrease f x q c₅ ↔
      ∀ k : ℕ,
        c₅ * (localDualNorm f (x k) (gradient f (x (k + 1))) ^ 2 /
          localDualNorm f (x k) (gradient f (x k)) ^ ((q - 2) / (q - 1))) ≤
          f (x k) - f (x (k + 1)) := by
  rw [hasOneStepDecrease_def]

/-- Finite-horizon one-step objective-decrease condition on the first `n` steps `k < n` of an
iterate sequence `x : ℕ → EuclideanSpace ℝ (Fin d)`. -/
def HasOneStepDecreaseUpTo (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin d)) (n : ℕ) (q c₅ : ℝ) : Prop :=
  ∀ k < n,
    c₅ * (localDualNorm f (x k) (gradient f (x (k + 1))) ^ 2 /
      localDualNorm f (x k) (gradient f (x k)) ^ ((q - 2) / (q - 1))) ≤
      f (x k) - f (x (k + 1))

lemma hasOneStepDecreaseUpTo_def (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin d)) (n : ℕ) (q c₅ : ℝ) :
    HasOneStepDecreaseUpTo f x n q c₅ =
      ∀ k < n,
        c₅ * (localDualNorm f (x k) (gradient f (x (k + 1))) ^ 2 /
          localDualNorm f (x k) (gradient f (x k)) ^ ((q - 2) / (q - 1))) ≤
          f (x k) - f (x (k + 1)) := by
  unfold HasOneStepDecreaseUpTo; rfl

@[grind =]
lemma hasOneStepDecreaseUpTo_iff {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin d)} {n : ℕ} {q c₅ : ℝ} :
    HasOneStepDecreaseUpTo f x n q c₅ ↔
      ∀ k < n,
        c₅ * (localDualNorm f (x k) (gradient f (x (k + 1))) ^ 2 /
          localDualNorm f (x k) (gradient f (x k)) ^ ((q - 2) / (q - 1))) ≤
          f (x k) - f (x (k + 1)) := by
  rw [hasOneStepDecreaseUpTo_def]

lemma hasOneStepDecreaseUpTo_zero (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin d)) (q c₅ : ℝ) :
    HasOneStepDecreaseUpTo f x 0 q c₅ := by
  intro k hk
  exact False.elim (Nat.not_lt_zero k hk)

/-- One-step objective decrease at step `k` from `HasOneStepDecrease`. -/
theorem HasOneStepDecrease.le_sub {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin d)} {q c₅ : ℝ}
    (hdec : HasOneStepDecrease f x q c₅) (k : ℕ) :
    c₅ * (localDualNorm f (x k) (gradient f (x (k + 1))) ^ 2 /
      localDualNorm f (x k) (gradient f (x k)) ^ ((q - 2) / (q - 1))) ≤
      f (x k) - f (x (k + 1)) :=
  hdec k

/-- One-step objective decrease at step `k < n` from `HasOneStepDecreaseUpTo`. -/
theorem HasOneStepDecreaseUpTo.le_sub {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin d)} {n : ℕ} {q c₅ : ℝ}
    (hdec : HasOneStepDecreaseUpTo f x n q c₅) {k : ℕ} (hk : k < n) :
    c₅ * (localDualNorm f (x k) (gradient f (x (k + 1))) ^ 2 /
      localDualNorm f (x k) (gradient f (x k)) ^ ((q - 2) / (q - 1))) ≤
      f (x k) - f (x (k + 1)) :=
  hdec k hk

/-- Horizon monotonicity of `HasOneStepDecreaseUpTo`. -/
theorem HasOneStepDecreaseUpTo.mono {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin d)} {m n : ℕ} {q c₅ : ℝ}
    (hdec : HasOneStepDecreaseUpTo f x n q c₅) (hmn : m ≤ n) :
    HasOneStepDecreaseUpTo f x m q c₅ :=
  fun k hk ↦ hdec k (lt_of_lt_of_le hk hmn)

/-- Restriction of an infinite `HasOneStepDecrease` sequence to any finite horizon `n`. -/
theorem HasOneStepDecrease.upTo {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin d)} {q c₅ : ℝ}
    (hdec : HasOneStepDecrease f x q c₅) (n : ℕ) :
    HasOneStepDecreaseUpTo f x n q c₅ :=
  fun k _ ↦ hdec k

/-- For `0 ≤ c₅`, `HasOneStepDecreaseUpTo` implies `f (x (k + 1)) ≤ f (x k)` for all `k < n`. -/
theorem HasOneStepDecreaseUpTo.apply_succ_le {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin d)} {n : ℕ} {q c₅ : ℝ}
    (hdec : HasOneStepDecreaseUpTo f x n q c₅) (hc₅ : 0 ≤ c₅) {k : ℕ} (hk : k < n) :
    f (x (k + 1)) ≤ f (x k) := by
  have hstep := hdec.le_sub hk
  have hnum : 0 ≤ localDualNorm f (x k) (gradient f (x (k + 1))) ^ 2 := sq_nonneg _
  have hden : 0 ≤ localDualNorm f (x k) (gradient f (x k)) ^ ((q - 2) / (q - 1)) :=
    Real.rpow_nonneg (localDualNorm_nonneg f (x k) (gradient f (x k))) _
  have hnonneg : 0 ≤ c₅ * (localDualNorm f (x k) (gradient f (x (k + 1))) ^ 2 /
      localDualNorm f (x k) (gradient f (x k)) ^ ((q - 2) / (q - 1))) :=
    mul_nonneg hc₅ (div_nonneg hnum hden)
  linarith

/-- Under `0 ≤ c₅`, `HasOneStepDecreaseUpTo f x n q c₅` makes `k ↦ f (x k)` antitone on
`Set.Iic n`. -/
theorem HasOneStepDecreaseUpTo.antitone {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin d)} {n : ℕ} {q c₅ : ℝ}
    (hdec : HasOneStepDecreaseUpTo f x n q c₅) (hc₅ : 0 ≤ c₅) :
    AntitoneOn (fun k ↦ f (x k)) (Set.Iic n) := by
  intro i hi j hj hij
  rw [mem_Iic] at hi hj
  induction j with
  | zero =>
    have hi0 : i = 0 := Nat.eq_zero_of_le_zero hij
    subst hi0
    exact le_rfl
  | succ m ih =>
    rcases eq_or_lt_of_le hij with rfl | him
    · exact le_rfl
    · have hm_lt : m < n := Nat.lt_of_succ_le hj
      have hm_le : m ≤ n := hm_lt.le
      exact (hdec.apply_succ_le hc₅ hm_lt).trans (ih hm_le (Nat.le_of_lt_succ him))

/-- Under `0 ≤ c₅` and `HasOneStepDecreaseUpTo f x n q c₅`, every iterate `x k` with `k ≤ n`
remains in `initialLevelSet f (x 0)`. -/
theorem HasOneStepDecreaseUpTo.mem_initialLevelSet {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin d)} {n : ℕ} {q c₅ : ℝ}
    (hdec : HasOneStepDecreaseUpTo f x n q c₅) (hc₅ : 0 ≤ c₅) {k : ℕ} (hk : k ≤ n) :
    x k ∈ initialLevelSet f (x 0) :=
  mem_initialLevelSet_iff.mpr (hdec.antitone hc₅ (Nat.zero_le n) hk (Nat.zero_le k))

/-- For `0 ≤ c₅`, `HasOneStepDecrease` implies `f (x (k + 1)) ≤ f (x k)` at every step `k`. -/
theorem HasOneStepDecrease.apply_succ_le {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin d)} {q c₅ : ℝ}
    (hdec : HasOneStepDecrease f x q c₅) (hc₅ : 0 ≤ c₅) (k : ℕ) :
    f (x (k + 1)) ≤ f (x k) :=
  (hdec.upTo (k + 1)).apply_succ_le hc₅ (Nat.lt_succ_self k)

/-- Under `0 ≤ c₅`, `HasOneStepDecrease f x q c₅` makes `k ↦ f (x k)` globally antitone on `ℕ`. -/
theorem HasOneStepDecrease.antitone {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin d)} {q c₅ : ℝ}
    (hdec : HasOneStepDecrease f x q c₅) (hc₅ : 0 ≤ c₅) :
    Antitone (fun k ↦ f (x k)) :=
  antitone_nat_of_succ_le (hdec.apply_succ_le hc₅)

/-- Under `0 ≤ c₅` and `HasOneStepDecrease f x q c₅`, every iterate `x k` belongs to
`initialLevelSet f (x 0)`. -/
theorem HasOneStepDecrease.mem_initialLevelSet {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin d)} {q c₅ : ℝ}
    (hdec : HasOneStepDecrease f x q c₅) (hc₅ : 0 ≤ c₅) (k : ℕ) :
    x k ∈ initialLevelSet f (x 0) :=
  mem_initialLevelSet_iff.mpr (hdec.antitone hc₅ (Nat.zero_le k))

/-- Shift invariance of `HasBoundedHessianChange`: shifting an iterate sequence by `m` steps
preserves the consecutive Hessian-change constant `γ`. -/
theorem HasBoundedHessianChange.shift {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin d)} {γ : ℝ}
    (hγ : HasBoundedHessianChange f x γ) (m : ℕ) :
    HasBoundedHessianChange f (fun k ↦ x (m + k)) γ :=
  hasBoundedHessianChange_iff.mpr ⟨hγ.pos, fun k ↦ by
    simpa only [Nat.add_assoc] using hγ.localDualNorm_sq_ge (m + k)⟩

end OneStepDecrease

/-! ### Concave power inequality and telescoping dual-norm sums -/

section ConcavePowerAndTelescoping

/-- Concave tangent upper-bound inequality `(β / a ^ (1 - β)) * (a - b) ≤ a ^ β - b ^ β` for any
exponent `β ∈ Set.Icc 0 1` and reals `0 ≤ b` and `0 < a`. -/
theorem rpow_sub_rpow_ge_of_pos {β a b : ℝ}
    (hβ : β ∈ Set.Icc 0 1) (hb : 0 ≤ b) (ha : 0 < a) :
    (β / a ^ (1 - β)) * (a - b) ≤ a ^ β - b ^ β := by
  have hw₁ : 0 ≤ 1 - β := sub_nonneg.mpr hβ.2
  have hw₂ : 0 ≤ β := hβ.1
  have hw : (1 - β) + β = 1 := sub_add_cancel 1 β
  have hag := Real.geom_mean_le_arith_mean2_weighted hw₁ hw₂ zero_le_one (div_nonneg hb ha.le) hw
  rw [Real.one_rpow, one_mul, mul_one, Real.div_rpow hb ha.le β] at hag
  have haβ_pos : 0 < a ^ β := Real.rpow_pos_of_pos ha β
  have ha1β_pos : 0 < a ^ (1 - β) := Real.rpow_pos_of_pos ha (1 - β)
  have ha_split : a ^ (1 - β) * a ^ β = a := by
    rw [← Real.rpow_add ha, sub_add_cancel, Real.rpow_one]
  have hmul := mul_le_mul_of_nonneg_right hag haβ_pos.le
  rw [div_mul_cancel₀ _ haβ_pos.ne'] at hmul
  have hrhs : (1 - β + β * (b / a)) * a ^ β = a ^ β - (β / a ^ (1 - β)) * (a - b) := by
    have ha_ne : a ≠ 0 := ha.ne'
    have ha1β_ne : a ^ (1 - β) ≠ 0 := ha1β_pos.ne'
    field_simp [ha_ne, ha1β_ne]
    calc ((1 - β) * a + β * b) * a ^ β * a ^ (1 - β)
        = ((1 - β) * a + β * b) * (a ^ (1 - β) * a ^ β) := by ring
      _ = ((1 - β) * a + β * b) * a := by rw [ha_split]
      _ = (a - β * (a - b)) * a := by ring
      _ = (a ^ (1 - β) * a ^ β - β * (a - b)) * a := by rw [ha_split]
      _ = a * (a ^ β * a ^ (1 - β) - β * (a - b)) := by ring
  linarith

/-- Concave first-order lower bound `(β / a ^ (1 - β)) * (a - b) ≤ a ^ β - b ^ β` for any
exponent `β ∈ Set.Icc 0 1` and reals `0 ≤ b < a`. -/
theorem rpow_sub_rpow_ge_of_mem_Icc {β a b : ℝ}
    (hβ : β ∈ Set.Icc 0 1) (hb : 0 ≤ b) (hab : b < a) :
    (β / a ^ (1 - β)) * (a - b) ≤ a ^ β - b ^ β :=
  rpow_sub_rpow_ge_of_pos hβ hb (lt_of_le_of_lt hb hab)

/-- Reciprocal-power telescoping bound from `HasOneStepDecreaseUpTo`: when `0 < f (x n) - f x_star`
and `2 ≤ q`, summing the one-step decrease inequalities over `k ∈ Finset.range n` bounds the sum
of squared consecutive dual-norm ratios by the change in `(f (x k) - f x_star) ^ (-1 / (q - 1))`. -/
theorem sum_dualNorm_ratio_le_inv_rpow_sub {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin d)}
    {x_star : EuclideanSpace ℝ (Fin d)}
    {n : ℕ} {q c₅ D : ℝ}
    (hf : HasPosDefHessian f)
    (hmin : IsMinOn f Set.univ x_star)
    (hD : HasBoundedLevelSet f (x 0) D)
    (hq : 2 ≤ q)
    (hc₅ : 0 < c₅)
    (hdec : HasOneStepDecreaseUpTo f x n q c₅)
    (hfn : 0 < f (x n) - f x_star) :
    ((1 / (q - 1)) * c₅ / D ^ (q / (q - 1))) *
      (∑ k ∈ Finset.range n,
        localDualNorm f (x k) (gradient f (x (k + 1))) ^ 2 /
          localDualNorm f (x k) (gradient f (x k)) ^ 2) ≤
      1 / (f (x n) - f x_star) ^ (1 / (q - 1)) -
        1 / (f (x 0) - f x_star) ^ (1 / (q - 1)) := by
  let β : ℝ := 1 / (q - 1)
  have hq1_pos : 0 < q - 1 := by linarith
  have hβ_pos : 0 < β := div_pos one_pos hq1_pos
  have hβ_le_one : β ≤ 1 := by
    rw [div_le_iff₀ hq1_pos]
    linarith
  have hβ_mem : β ∈ Set.Icc 0 1 := ⟨hβ_pos.le, hβ_le_one⟩
  have hfk_pos : ∀ k ≤ n, 0 < f (x k) - f x_star := by
    intro k hk
    have hle : f (x n) ≤ f (x k) :=
      hdec.antitone hc₅.le (mem_Iic.mpr hk) (mem_Iic.mpr le_rfl) hk
    linarith
  have hfk_diam : ∀ k ≤ n, f (x k) - f x_star ≤ D * localDualNorm f (x k) (gradient f (x k)) :=
    fun k hk ↦ hf.sub_min_le_diam_mul_localDualNorm hmin hD (hdec.mem_initialLevelSet hc₅.le hk)
  have hD_pos : 0 < D := by
    have h0 := (hfk_pos 0 (Nat.zero_le n)).trans_le (hfk_diam 0 (Nat.zero_le n))
    rcases eq_or_lt_of_le hD.nonneg with hD0 | hD_pos
    · exfalso
      rw [← hD0, zero_mul] at h0
      exact lt_irrefl 0 h0
    · exact hD_pos
  have hgk_pos : ∀ k ≤ n, 0 < localDualNorm f (x k) (gradient f (x k)) := by
    intro k hk
    have hk_prod := (hfk_pos k hk).trans_le (hfk_diam k hk)
    exact pos_of_mul_pos_right hk_prod hD.nonneg
  have h1β : 1 + β = q / (q - 1) := by
    dsimp only [β]
    field_simp [hq1_pos.ne']
    ring
  have hexp_sum : (q - 2) / (q - 1) + q / (q - 1) = 2 := by
    field_simp [hq1_pos.ne']
    ring
  have hq_div_nonneg : 0 ≤ q / (q - 1) := div_nonneg (by linarith) hq1_pos.le
  have hstep : ∀ k ∈ Finset.range n,
      (β * c₅ / D ^ (q / (q - 1))) *
        (localDualNorm f (x k) (gradient f (x (k + 1))) ^ 2 /
          localDualNorm f (x k) (gradient f (x k)) ^ 2) ≤
      1 / (f (x (k + 1)) - f x_star) ^ β - 1 / (f (x k) - f x_star) ^ β := by
    intro k hk
    rw [Finset.mem_range] at hk
    let a : ℝ := f (x k) - f x_star
    let b : ℝ := f (x (k + 1)) - f x_star
    let gk : ℝ := localDualNorm f (x k) (gradient f (x k))
    let uk : ℝ := localDualNorm f (x k) (gradient f (x (k + 1)))
    have ha_pos : 0 < a := hfk_pos k hk.le
    have hb_pos : 0 < b := hfk_pos (k + 1) hk
    have hab : b ≤ a := by
      dsimp only [a, b]
      linarith [hdec.apply_succ_le hc₅.le hk]
    have haβ_pos : 0 < a ^ β := Real.rpow_pos_of_pos ha_pos β
    have hbβ_pos : 0 < b ^ β := Real.rpow_pos_of_pos hb_pos β
    have hconc : (β / a ^ (1 - β)) * (f (x k) - f (x (k + 1))) ≤ a ^ β - b ^ β := by
      have hsub : a - b = f (x k) - f (x (k + 1)) := by dsimp only [a, b]; ring
      rw [← hsub]
      exact rpow_sub_rpow_ge_of_pos hβ_mem hb_pos.le ha_pos
    have ha_split : a ^ (1 - β) * a ^ β = a := by
      rw [← Real.rpow_add ha_pos, sub_add_cancel, Real.rpow_one]
    have hinv_diff : 1 / b ^ β - 1 / a ^ β = (a ^ β - b ^ β) / (a ^ β * b ^ β) := by
      field_simp [haβ_pos.ne', hbβ_pos.ne']
    have hstep1 : β * (f (x k) - f (x (k + 1))) / (a * b ^ β) ≤ 1 / b ^ β - 1 / a ^ β := by
      rw [hinv_diff]
      have hdiv := div_le_div_of_nonneg_right hconc (mul_pos haβ_pos hbβ_pos).le
      have hlhs : ((β / a ^ (1 - β)) * (f (x k) - f (x (k + 1)))) / (a ^ β * b ^ β) =
          β * (f (x k) - f (x (k + 1))) / (a * b ^ β) := by
        rw [div_mul_eq_mul_div, div_div, ← mul_assoc (a ^ (1 - β)) (a ^ β) (b ^ β), ha_split]
      rwa [hlhs] at hdiv
    have hbβ_le_aβ : b ^ β ≤ a ^ β := Real.rpow_le_rpow hb_pos.le hab hβ_pos.le
    have hab_pow : a * b ^ β ≤ a ^ (q / (q - 1)) := by
      calc a * b ^ β
          ≤ a * a ^ β := mul_le_mul_of_nonneg_left hbβ_le_aβ ha_pos.le
        _ = a ^ (1 : ℝ) * a ^ β := by rw [Real.rpow_one]
        _ = a ^ (1 + β) := (Real.rpow_add ha_pos 1 β).symm
        _ = a ^ (q / (q - 1)) := by rw [h1β]
    have hnum_nonneg : 0 ≤ β * (f (x k) - f (x (k + 1))) :=
      mul_nonneg hβ_pos.le (sub_nonneg.mpr (hdec.apply_succ_le hc₅.le hk))
    have hstep2 : β * (f (x k) - f (x (k + 1))) / a ^ (q / (q - 1)) ≤ 1 / b ^ β - 1 / a ^ β :=
      (div_le_div_of_nonneg_left hnum_nonneg (mul_pos ha_pos hbβ_pos) hab_pow).trans hstep1
    have haq_pos : 0 < a ^ (q / (q - 1)) := Real.rpow_pos_of_pos ha_pos _
    have hstep3 :
        β * (c₅ * (uk ^ 2 / gk ^ ((q - 2) / (q - 1)))) / a ^ (q / (q - 1)) ≤
          1 / b ^ β - 1 / a ^ β := by
      refine (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hdec.le_sub hk) hβ_pos.le) haq_pos.le).trans hstep2
    have hgk_pos_k : 0 < gk := hgk_pos k hk.le
    have hgk_split : gk ^ ((q - 2) / (q - 1)) * gk ^ (q / (q - 1)) = gk ^ 2 := by
      rw [← Real.rpow_add hgk_pos_k, hexp_sum, Real.rpow_two]
    have ha_le_Dgk : a ^ (q / (q - 1)) ≤ D ^ (q / (q - 1)) * gk ^ (q / (q - 1)) := by
      calc a ^ (q / (q - 1))
          ≤ (D * gk) ^ (q / (q - 1)) :=
            Real.rpow_le_rpow ha_pos.le (hfk_diam k hk.le) hq_div_nonneg
        _ = D ^ (q / (q - 1)) * gk ^ (q / (q - 1)) :=
            Real.mul_rpow hD.nonneg hgk_pos_k.le
    have hgk_q2_pos : 0 < gk ^ ((q - 2) / (q - 1)) := Real.rpow_pos_of_pos hgk_pos_k _
    have hden_le : gk ^ ((q - 2) / (q - 1)) * a ^ (q / (q - 1)) ≤ D ^ (q / (q - 1)) * gk ^ 2 := by
      calc gk ^ ((q - 2) / (q - 1)) * a ^ (q / (q - 1))
          ≤ gk ^ ((q - 2) / (q - 1)) * (D ^ (q / (q - 1)) * gk ^ (q / (q - 1))) :=
            mul_le_mul_of_nonneg_left ha_le_Dgk hgk_q2_pos.le
        _ = D ^ (q / (q - 1)) * (gk ^ ((q - 2) / (q - 1)) * gk ^ (q / (q - 1))) := by ring
        _ = D ^ (q / (q - 1)) * gk ^ 2 := by rw [hgk_split]
    have hrew_lhs :
        (β * c₅ / D ^ (q / (q - 1))) * (uk ^ 2 / gk ^ 2) =
          (β * c₅ * uk ^ 2) / (D ^ (q / (q - 1)) * gk ^ 2) := by
      ring
    have hrew_mid :
        β * (c₅ * (uk ^ 2 / gk ^ ((q - 2) / (q - 1)))) / a ^ (q / (q - 1)) =
          (β * c₅ * uk ^ 2) / (gk ^ ((q - 2) / (q - 1)) * a ^ (q / (q - 1))) := by
      ring
    rw [hrew_lhs]
    rw [hrew_mid] at hstep3
    exact (div_le_div_of_nonneg_left
      (mul_nonneg (mul_nonneg hβ_pos.le hc₅.le) (sq_nonneg uk))
      (mul_pos hgk_q2_pos haq_pos) hden_le).trans hstep3
  calc ((1 / (q - 1)) * c₅ / D ^ (q / (q - 1))) *
        (∑ k ∈ Finset.range n,
          localDualNorm f (x k) (gradient f (x (k + 1))) ^ 2 /
            localDualNorm f (x k) (gradient f (x k)) ^ 2)
      = ∑ k ∈ Finset.range n,
          (β * c₅ / D ^ (q / (q - 1))) *
            (localDualNorm f (x k) (gradient f (x (k + 1))) ^ 2 /
              localDualNorm f (x k) (gradient f (x k)) ^ 2) := by
        dsimp only [β]
        rw [Finset.mul_sum]
    _ ≤ ∑ k ∈ Finset.range n,
          (1 / (f (x (k + 1)) - f x_star) ^ β - 1 / (f (x k) - f x_star) ^ β) :=
        Finset.sum_le_sum hstep
    _ = 1 / (f (x n) - f x_star) ^ β - 1 / (f (x 0) - f x_star) ^ β :=
        Finset.sum_range_sub (fun k ↦ 1 / (f (x k) - f x_star) ^ β) n

/-- Telescoping product helper `(∏ k ∈ Finset.range n, a (k + 1) / a k) = a n / a 0` for positive
sequences up to `n`. -/
private lemma prod_range_div_of_pos {a : ℕ → ℝ} {n : ℕ} (ha : ∀ k ≤ n, 0 < a k) :
    (∏ k ∈ Finset.range n, a (k + 1) / a k) = a n / a 0 := by
  induction n with
  | zero =>
    rw [Finset.range_zero, Finset.prod_empty, div_self (ha 0 le_rfl).ne']
  | succ m ih =>
    rw [Finset.prod_range_succ, ih (fun k hk ↦ ha k (Nat.le_succ_of_le hk))]
    have hm : a m ≠ 0 := (ha m (Nat.le_succ m)).ne'
    have h0 : a 0 ≠ 0 := (ha 0 (Nat.zero_le (m + 1))).ne'
    field_simp [hm, h0]

/-- Product power helper `(∏ k ∈ Finset.range n, a k ^ p) = (∏ k ∈ Finset.range n, a k) ^ p` for
nonnegative factors. -/
private lemma prod_range_rpow_of_nonneg {a : ℕ → ℝ} {n : ℕ} (p : ℝ)
    (ha : ∀ k ∈ Finset.range n, 0 ≤ a k) :
    (∏ k ∈ Finset.range n, a k ^ p) = (∏ k ∈ Finset.range n, a k) ^ p := by
  induction n with
  | zero => simp [Real.one_rpow]
  | succ m ih =>
    have ha_prev : ∀ k ∈ Finset.range m, 0 ≤ a k :=
      fun k hk ↦ ha k (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hk)))
    rw [Finset.prod_range_succ, Finset.prod_range_succ, ih ha_prev,
      Real.mul_rpow (Finset.prod_nonneg ha_prev) (ha m (Finset.mem_range.mpr (Nat.lt_succ_self m)))]

/-- Arithmetic-geometric mean lower bound on consecutive dual-norm ratios under
`HasBoundedHessianChange`: when `1 ≤ n` and `0 < localDualNorm f (x k) (gradient f (x k))` for all
`k ≤ n`, the sum of squared consecutive dual-norm ratios is at least
`γ * (n * (g_n / g_0) ^ (2 / n))`. -/
theorem sum_dualNorm_ratio_ge_of_hasBoundedHessianChange {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin d)}
    {n : ℕ} {γ : ℝ}
    (hn : 1 ≤ n)
    (hγ : HasBoundedHessianChange f x γ)
    (hg_pos : ∀ k ≤ n, 0 < localDualNorm f (x k) (gradient f (x k))) :
    γ * ((n : ℝ) * (localDualNorm f (x n) (gradient f (x n)) /
      localDualNorm f (x 0) (gradient f (x 0))) ^ ((2 : ℝ) / (n : ℝ))) ≤
      ∑ k ∈ Finset.range n,
        localDualNorm f (x k) (gradient f (x (k + 1))) ^ 2 /
          localDualNorm f (x k) (gradient f (x k)) ^ 2 := by
  let g : ℕ → ℝ := fun k ↦ localDualNorm f (x k) (gradient f (x k))
  let r : ℕ → ℝ := fun k ↦ localDualNorm f (x k) (gradient f (x (k + 1))) ^ 2 / g k ^ 2
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  have hw_nonneg : ∀ k ∈ Finset.range n, 0 ≤ (1 / (n : ℝ)) :=
    fun _ _ ↦ div_nonneg zero_le_one hn_pos.le
  have hw_sum : ∑ _k ∈ Finset.range n, (1 / (n : ℝ)) = 1 := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one_div_cancel hn_pos.ne']
  have hr_nonneg : ∀ k ∈ Finset.range n, 0 ≤ r k :=
    fun k _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _)
  have hag := Real.geom_mean_le_arith_mean_weighted (Finset.range n) (fun _ ↦ 1 / (n : ℝ)) r
    hw_nonneg hw_sum hr_nonneg
  rw [prod_range_rpow_of_nonneg (1 / (n : ℝ)) hr_nonneg, ← Finset.mul_sum] at hag
  have hfactor : ∀ k ∈ Finset.range n, γ * (g (k + 1) ^ 2 / g k ^ 2) ≤ r k := by
    intro k hk
    rw [Finset.mem_range] at hk
    have hgk_sq : 0 < g k ^ 2 := sq_pos_of_pos (hg_pos k hk.le)
    rw [mul_div_assoc']
    exact div_le_div_of_nonneg_right (hγ.localDualNorm_sq_ge k) hgk_sq.le
  have hprod_ge : γ ^ n * (g n / g 0) ^ 2 ≤ ∏ k ∈ Finset.range n, r k := by
    calc γ ^ n * (g n / g 0) ^ 2
        = (∏ _k ∈ Finset.range n, γ) * (g n ^ 2 / g 0 ^ 2) := by
          rw [Finset.prod_const, Finset.card_range, div_pow]
      _ = (∏ _k ∈ Finset.range n, γ) * (∏ k ∈ Finset.range n, g (k + 1) ^ 2 / g k ^ 2) := by
          rw [prod_range_div_of_pos (fun k hk ↦ sq_pos_of_pos (hg_pos k hk))]
      _ = ∏ k ∈ Finset.range n, (γ * (g (k + 1) ^ 2 / g k ^ 2)) :=
          Finset.prod_mul_distrib.symm
      _ ≤ ∏ k ∈ Finset.range n, r k := by
          gcongr with k hk
          · exact fun _ _ ↦ mul_nonneg hγ.pos.le (div_nonneg (sq_nonneg _) (sq_nonneg _))
          · exact hfactor k hk
  have hratio_pos : 0 < g n / g 0 := div_pos (hg_pos n le_rfl) (hg_pos 0 (Nat.zero_le n))
  have hlhs_rpow :
      (γ ^ n * (g n / g 0) ^ 2) ^ (1 / (n : ℝ)) = γ * (g n / g 0) ^ ((2 : ℝ) / (n : ℝ)) := by
    rw [Real.mul_rpow (pow_nonneg hγ.pos.le n) (sq_nonneg _)]
    have hγ_pow : (γ ^ n) ^ (1 / (n : ℝ)) = γ := by
      rw [← Real.rpow_natCast γ n, ← Real.rpow_mul hγ.pos.le,
        mul_one_div_cancel hn_pos.ne', Real.rpow_one]
    have hg_pow : ((g n / g 0) ^ 2) ^ (1 / (n : ℝ)) = (g n / g 0) ^ ((2 : ℝ) / (n : ℝ)) := by
      rw [← Real.rpow_two (g n / g 0), ← Real.rpow_mul hratio_pos.le, mul_one_div]
    rw [hγ_pow, hg_pow]
  have hrpow_le :
      γ * (g n / g 0) ^ ((2 : ℝ) / (n : ℝ)) ≤ (1 / (n : ℝ)) * ∑ k ∈ Finset.range n, r k := by
    rw [← hlhs_rpow]
    exact (Real.rpow_le_rpow (mul_nonneg (pow_nonneg hγ.pos.le n) (sq_nonneg _))
      hprod_ge (div_nonneg zero_le_one hn_pos.le)).trans hag
  have hmul := mul_le_mul_of_nonneg_left hrpow_le hn_pos.le
  rw [← mul_assoc (n : ℝ) (1 / (n : ℝ)), mul_one_div_cancel hn_pos.ne', one_mul] at hmul
  calc γ * ((n : ℝ) * (g n / g 0) ^ ((2 : ℝ) / (n : ℝ)))
      = (n : ℝ) * (γ * (g n / g 0) ^ ((2 : ℝ) / (n : ℝ))) := by ring
    _ ≤ ∑ k ∈ Finset.range n, r k := hmul

/-- Linearized logarithm lower bound on consecutive dual-norm ratios under
`HasBoundedHessianChange`, derived from `sum_dualNorm_ratio_ge_of_hasBoundedHessianChange` via
`1 + u ≤ Real.exp u`. -/
theorem sum_dualNorm_ratio_ge_sub_two_mul_log {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin d)}
    {n : ℕ} {γ : ℝ}
    (hn : 1 ≤ n)
    (hγ : HasBoundedHessianChange f x γ)
    (hg_pos : ∀ k ≤ n, 0 < localDualNorm f (x k) (gradient f (x k))) :
    γ * ((n : ℝ) - 2 * Real.log (localDualNorm f (x 0) (gradient f (x 0)) /
      localDualNorm f (x n) (gradient f (x n)))) ≤
      ∑ k ∈ Finset.range n,
        localDualNorm f (x k) (gradient f (x (k + 1))) ^ 2 /
          localDualNorm f (x k) (gradient f (x k)) ^ 2 := by
  let g₀ : ℝ := localDualNorm f (x 0) (gradient f (x 0))
  let gₙ : ℝ := localDualNorm f (x n) (gradient f (x n))
  have hg₀_pos : 0 < g₀ := hg_pos 0 (Nat.zero_le n)
  have hgₙ_pos : 0 < gₙ := hg_pos n le_rfl
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  have hratio_pos : 0 < gₙ / g₀ := div_pos hgₙ_pos hg₀_pos
  have hlog_inv : Real.log (gₙ / g₀) = -Real.log (g₀ / gₙ) := by
    rw [← inv_div, Real.log_inv]
  have hrpow_ge : 1 - (2 / (n : ℝ)) * Real.log (g₀ / gₙ) ≤ (gₙ / g₀) ^ ((2 : ℝ) / (n : ℝ)) := by
    rw [Real.rpow_def_of_pos hratio_pos, hlog_inv]
    have hexp := Real.add_one_le_exp (-(Real.log (g₀ / gₙ)) * ((2 : ℝ) / (n : ℝ)))
    linarith
  have hmul_n : (n : ℝ) - 2 * Real.log (g₀ / gₙ) ≤ (n : ℝ) * (gₙ / g₀) ^ ((2 : ℝ) / (n : ℝ)) := by
    have h := mul_le_mul_of_nonneg_left hrpow_ge hn_pos.le
    have hlhs : (n : ℝ) * (1 - (2 / (n : ℝ)) * Real.log (g₀ / gₙ)) =
        (n : ℝ) - 2 * Real.log (g₀ / gₙ) := by
      field_simp [hn_pos.ne']
    rwa [hlhs] at h
  exact (mul_le_mul_of_nonneg_left hmul_n hγ.pos.le).trans
    (sum_dualNorm_ratio_ge_of_hasBoundedHessianChange hn hγ hg_pos)

/-- Suboptimality-diameter linearized logarithm lower bound on consecutive dual-norm ratios when
all iterates `x k` (`k ≤ n`) lie in `initialLevelSet f (x 0)` and have strictly positive
suboptimality `0 < f (x k) - f x_star`. -/
theorem sum_dualNorm_ratio_ge_sub_two_mul_log_diam {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin d)}
    {x_star : EuclideanSpace ℝ (Fin d)}
    {n : ℕ} {γ D : ℝ}
    (hf : HasPosDefHessian f)
    (hmin : IsMinOn f Set.univ x_star)
    (hD : HasBoundedLevelSet f (x 0) D)
    (hn : 1 ≤ n)
    (hγ : HasBoundedHessianChange f x γ)
    (hmem : ∀ k ≤ n, x k ∈ initialLevelSet f (x 0))
    (hf_pos : ∀ k ≤ n, 0 < f (x k) - f x_star) :
    γ * ((n : ℝ) - 2 * Real.log (localDualNorm f (x 0) (gradient f (x 0)) * D /
      (f (x n) - f x_star))) ≤
      ∑ k ∈ Finset.range n,
        localDualNorm f (x k) (gradient f (x (k + 1))) ^ 2 /
          localDualNorm f (x k) (gradient f (x k)) ^ 2 := by
  have hfk_diam : ∀ k ≤ n, f (x k) - f x_star ≤ D * localDualNorm f (x k) (gradient f (x k)) :=
    fun k hk ↦ hf.sub_min_le_diam_mul_localDualNorm hmin hD (hmem k hk)
  have hD_pos : 0 < D := by
    have h0 := (hf_pos 0 (Nat.zero_le n)).trans_le (hfk_diam 0 (Nat.zero_le n))
    rcases eq_or_lt_of_le hD.nonneg with hD0 | hD_pos
    · exfalso
      rw [← hD0, zero_mul] at h0
      exact lt_irrefl 0 h0
    · exact hD_pos
  have hg_pos : ∀ k ≤ n, 0 < localDualNorm f (x k) (gradient f (x k)) :=
    fun k hk ↦ pos_of_mul_pos_right ((hf_pos k hk).trans_le (hfk_diam k hk)) hD.nonneg
  let g₀ : ℝ := localDualNorm f (x 0) (gradient f (x 0))
  let gₙ : ℝ := localDualNorm f (x n) (gradient f (x n))
  have hg₀_pos : 0 < g₀ := hg_pos 0 (Nat.zero_le n)
  have hgₙ_pos : 0 < gₙ := hg_pos n le_rfl
  have hfn_pos : 0 < f (x n) - f x_star := hf_pos n le_rfl
  have hfn_le : f (x n) - f x_star ≤ gₙ * D := by
    dsimp only [gₙ]
    linarith [hfk_diam n le_rfl]
  have hdiv_le : g₀ / gₙ ≤ g₀ * D / (f (x n) - f x_star) := by
    calc g₀ / gₙ
        = (g₀ * D) / (gₙ * D) := (mul_div_mul_right g₀ gₙ hD_pos.ne').symm
      _ ≤ (g₀ * D) / (f (x n) - f x_star) :=
          div_le_div_of_nonneg_left (mul_nonneg hg₀_pos.le hD.nonneg) hfn_pos hfn_le
  have hlog_le : Real.log (g₀ / gₙ) ≤ Real.log (g₀ * D / (f (x n) - f x_star)) :=
    Real.log_le_log (div_pos hg₀_pos hgₙ_pos) hdiv_le
  have hlin : (n : ℝ) - 2 * Real.log (g₀ * D / (f (x n) - f x_star)) ≤
      (n : ℝ) - 2 * Real.log (g₀ / gₙ) := by
    linarith
  exact (mul_le_mul_of_nonneg_left hlin hγ.pos.le).trans
    (sum_dualNorm_ratio_ge_sub_two_mul_log hn hγ hg_pos)

end ConcavePowerAndTelescoping

/-! ### Global convergence rate and statement sharpness -/

section GlobalConvergenceRate

/-- Global suboptimality bound after `1 ≤ n` steps under `HasOneStepDecreaseUpTo`,
`HasBoundedLevelSet`, and `HasBoundedHessianChange` (with the repaired `γ⁻¹` factor in the
sublinear rate term). -/
theorem suboptimality_le_of_one_step_decrease {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin d)}
    {x_star : EuclideanSpace ℝ (Fin d)}
    {n : ℕ} {q c₅ D γ : ℝ}
    (hf : HasPosDefHessian f)
    (hmin : IsMinOn f Set.univ x_star)
    (hD : HasBoundedLevelSet f (x 0) D)
    (hγ : HasBoundedHessianChange f x γ)
    (hn : 1 ≤ n)
    (hq : 2 ≤ q)
    (hc₅ : 0 < c₅)
    (hdec : HasOneStepDecreaseUpTo f x n q c₅) :
    f (x n) - f x_star ≤
      D ^ q * (2 * γ⁻¹ * (q - 1)) ^ (q - 1) /
          (c₅ ^ (q - 1) * (n : ℝ) ^ (q - 1)) +
        localDualNorm f (x 0) (gradient f (x 0)) * D * Real.exp (-(n : ℝ) / 4) := by
  let fₙ : ℝ := f (x n) - f x_star
  let g₀ : ℝ := localDualNorm f (x 0) (gradient f (x 0))
  let T₁ : ℝ := D ^ q * (2 * γ⁻¹ * (q - 1)) ^ (q - 1) / (c₅ ^ (q - 1) * (n : ℝ) ^ (q - 1))
  let T₂ : ℝ := g₀ * D * Real.exp (-(n : ℝ) / 4)
  have hD_nonneg : 0 ≤ D := hD.nonneg
  have hγ_pos : 0 < γ := hγ.pos
  have hg₀_nonneg : 0 ≤ g₀ := localDualNorm_nonneg f (x 0) (gradient f (x 0))
  have hq1_pos : 0 < q - 1 := by linarith
  have hT₁_nonneg : 0 ≤ T₁ := by
    dsimp only [T₁]
    positivity
  have hT₂_nonneg : 0 ≤ T₂ := by
    dsimp only [T₂]
    positivity
  have hfₙ_nonneg : 0 ≤ fₙ := sub_nonneg.mpr (hmin (mem_univ (x n)))
  rcases eq_or_lt_of_le hfₙ_nonneg with hfₙ_zero | hfₙ_pos
  · change fₙ ≤ T₁ + T₂
    rw [← hfₙ_zero]
    exact add_nonneg hT₁_nonneg hT₂_nonneg
  · have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
    have hmem : ∀ k ≤ n, x k ∈ initialLevelSet f (x 0) :=
      fun k hk ↦ hdec.mem_initialLevelSet hc₅.le hk
    have hf_pos : ∀ k ≤ n, 0 < f (x k) - f x_star := by
      intro k hk
      have hle : f (x n) ≤ f (x k) :=
        hdec.antitone hc₅.le (mem_Iic.mpr hk) (mem_Iic.mpr le_rfl) hk
      linarith
    have hf₀_diam : f (x 0) - f x_star ≤ D * g₀ :=
      hf.sub_min_le_diam_mul_localDualNorm hmin hD (hmem 0 (Nat.zero_le n))
    have hDg₀_pos : 0 < D * g₀ := (hf_pos 0 (Nat.zero_le n)).trans_le hf₀_diam
    have hD_pos : 0 < D := pos_of_mul_pos_left hDg₀_pos hg₀_nonneg
    have hg₀_pos : 0 < g₀ := pos_of_mul_pos_right hDg₀_pos hD_nonneg
    rcases le_or_gt (1 / 2 : ℝ) ((2 / (n : ℝ)) * Real.log (g₀ * D / fₙ)) with hlog_ge | hlog_lt
    · have hlog_bound : (n : ℝ) / 4 ≤ Real.log (g₀ * D / fₙ) := by
        have hmul := mul_le_mul_of_nonneg_left hlog_ge (div_nonneg hn_pos.le zero_le_two)
        have hrhs : ((n : ℝ) / 2) * ((2 / (n : ℝ)) * Real.log (g₀ * D / fₙ)) =
            Real.log (g₀ * D / fₙ) := by
          field_simp [hn_pos.ne']
        have hlhs : ((n : ℝ) / 2) * (1 / 2) = (n : ℝ) / 4 := by ring
        rwa [hlhs, hrhs] at hmul
      have hneg_log : Real.log (fₙ / (g₀ * D)) ≤ -(n : ℝ) / 4 := by
        have hinv : Real.log (fₙ / (g₀ * D)) = -Real.log (g₀ * D / fₙ) := by
          rw [← inv_div, Real.log_inv]
        linarith
      have hexp_le : fₙ / (g₀ * D) ≤ Real.exp (-(n : ℝ) / 4) := by
        have h := Real.exp_le_exp.mpr hneg_log
        rwa [Real.exp_log (div_pos hfₙ_pos (mul_pos hg₀_pos hD_pos))] at h
      have hfₙ_le_T₂ : fₙ ≤ T₂ := by
        have h := mul_le_mul_of_nonneg_left hexp_le (mul_pos hg₀_pos hD_pos).le
        have hlhs : (g₀ * D) * (fₙ / (g₀ * D)) = fₙ :=
          mul_div_cancel₀ fₙ (mul_pos hg₀_pos hD_pos).ne'
        rw [hlhs] at h
        exact h
      change fₙ ≤ T₁ + T₂
      linarith
    · let β : ℝ := 1 / (q - 1)
      have hβ_pos : 0 < β := div_pos one_pos hq1_pos
      have hsum_upper := sum_dualNorm_ratio_le_inv_rpow_sub hf hmin hD hq hc₅ hdec hfₙ_pos
      have hsum_lower := sum_dualNorm_ratio_ge_sub_two_mul_log_diam hf hmin hD hn hγ hmem hf_pos
      have hcoeff_pos : 0 < β * c₅ / D ^ (q / (q - 1)) :=
        div_pos (mul_pos hβ_pos hc₅) (Real.rpow_pos_of_pos hD_pos _)
      have hchain :
          (β * c₅ / D ^ (q / (q - 1))) * (γ * ((n : ℝ) - 2 * Real.log (g₀ * D / fₙ))) ≤
            1 / fₙ ^ β := by
        have h1 := (mul_le_mul_of_nonneg_left hsum_lower hcoeff_pos.le).trans hsum_upper
        have hf₀_rpow_pos : 0 < 1 / (f (x 0) - f x_star) ^ β :=
          div_pos one_pos (Real.rpow_pos_of_pos (hf_pos 0 (Nat.zero_le n)) β)
        dsimp only [β, fₙ, g₀] at h1 ⊢
        linarith
      have hlog_half : (n : ℝ) / 2 ≤ (n : ℝ) - 2 * Real.log (g₀ * D / fₙ) := by
        have hmul := mul_lt_mul_of_pos_left hlog_lt hn_pos
        have hlhs : (n : ℝ) * ((2 / (n : ℝ)) * Real.log (g₀ * D / fₙ)) =
            2 * Real.log (g₀ * D / fₙ) := by
          field_simp [hn_pos.ne']
        rw [hlhs] at hmul
        linarith
      have hhalf_le : (β * c₅ / D ^ (q / (q - 1))) * (γ * ((n : ℝ) / 2)) ≤ 1 / fₙ ^ β :=
        (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hlog_half hγ_pos.le) hcoeff_pos.le).trans hchain
      let A : ℝ := (β * c₅ / D ^ (q / (q - 1))) * (γ * ((n : ℝ) / 2))
      have hA_pos : 0 < A := mul_pos hcoeff_pos (mul_pos hγ_pos (half_pos hn_pos))
      have hfₙβ_pos : 0 < fₙ ^ β := Real.rpow_pos_of_pos hfₙ_pos β
      have hfₙβ_le_invA : fₙ ^ β ≤ 1 / A := by
        have hmul : A * fₙ ^ β ≤ 1 := by
          have h := mul_le_mul_of_nonneg_right hhalf_le hfₙβ_pos.le
          rwa [one_div_mul_cancel hfₙβ_pos.ne'] at h
        exact (le_div_iff₀' hA_pos).mpr hmul
      have hinvA_eq :
          1 / A = D ^ (q / (q - 1)) * (2 * γ⁻¹ * (q - 1)) / (c₅ * (n : ℝ)) := by
        dsimp only [A, β]
        have hDq_ne : D ^ (q / (q - 1)) ≠ 0 := (Real.rpow_pos_of_pos hD_pos _).ne'
        field_simp [hq1_pos.ne', hc₅.ne', hγ_pos.ne', hn_pos.ne', hDq_ne]
      rw [hinvA_eq] at hfₙβ_le_invA
      have hrpow := Real.rpow_le_rpow hfₙβ_pos.le hfₙβ_le_invA hq1_pos.le
      have hlhs_rpow : (fₙ ^ β) ^ (q - 1) = fₙ := by
        dsimp only [β]
        rw [← Real.rpow_mul hfₙ_pos.le, one_div_mul_cancel hq1_pos.ne', Real.rpow_one]
      have hnum_nonneg : 0 ≤ D ^ (q / (q - 1)) * (2 * γ⁻¹ * (q - 1)) := by positivity
      have hden_nonneg : 0 ≤ c₅ * (n : ℝ) := by positivity
      have hrhs_rpow :
          (D ^ (q / (q - 1)) * (2 * γ⁻¹ * (q - 1)) / (c₅ * (n : ℝ))) ^ (q - 1) = T₁ := by
        dsimp only [T₁]
        rw [Real.div_rpow hnum_nonneg hden_nonneg (q - 1),
          Real.mul_rpow (Real.rpow_nonneg hD_nonneg _) (by positivity),
          ← Real.rpow_mul hD_nonneg, div_mul_cancel₀ q hq1_pos.ne',
          Real.mul_rpow hc₅.le hn_pos.le]
      rw [hlhs_rpow, hrhs_rpow] at hrpow
      change fₙ ≤ T₁ + T₂
      linarith

/-- Infinite-sequence specialization of `suboptimality_le_of_one_step_decrease` under
`HasOneStepDecrease f x q c₅`. -/
theorem HasOneStepDecrease.suboptimality_le {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin d)}
    {x_star : EuclideanSpace ℝ (Fin d)}
    {n : ℕ} {q c₅ D γ : ℝ}
    (hdec : HasOneStepDecrease f x q c₅)
    (hf : HasPosDefHessian f)
    (hmin : IsMinOn f Set.univ x_star)
    (hD : HasBoundedLevelSet f (x 0) D)
    (hγ : HasBoundedHessianChange f x γ)
    (hn : 1 ≤ n)
    (hq : 2 ≤ q)
    (hc₅ : 0 < c₅) :
    f (x n) - f x_star ≤
      D ^ q * (2 * γ⁻¹ * (q - 1)) ^ (q - 1) /
          (c₅ ^ (q - 1) * (n : ℝ) ^ (q - 1)) +
        localDualNorm f (x 0) (gradient f (x 0)) * D * Real.exp (-(n : ℝ) / 4) :=
  suboptimality_le_of_one_step_decrease hf hmin hD hγ hn hq hc₅ (hdec.upTo n)

/-- Genuine counterexample on `EuclideanSpace ℝ (Fin 1)` refuting the un-inverted
`(2 * γ * (q - 1))` numerator: for `f w = (1 / 2) * ‖w‖ ^ 2`, global minimizer `x_star = 0`, exact
initial level-set diameter `D = levelSetDiam f (x 0) = 2`, damped Newton sequence
`x k = (19 / 20) ^ k • e₀`, `q = 2`, `c₅ = 1 / 20`, `γ = 1 / 1000`, and `n = 20`, all standing and
local hypotheses hold while the bound with `2 * γ * (q - 1)` in the numerator is strictly less than
`f (x n) - f x_star`. -/
theorem exists_counterexample_lemma_six_gamma_numerator :
    ∃ (d : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
      (x : ℕ → EuclideanSpace ℝ (Fin d)) (x_star : EuclideanSpace ℝ (Fin d))
      (n : ℕ) (q c₅ D γ : ℝ),
      HasPosDefHessian f ∧
      IsMinOn f Set.univ x_star ∧
      D = levelSetDiam f (x 0) ∧
      HasBoundedLevelSet f (x 0) D ∧
      HasBoundedHessianChange f x γ ∧
      1 ≤ n ∧ 2 ≤ q ∧ 0 < c₅ ∧
      HasOneStepDecrease f x q c₅ ∧
      D ^ q * (2 * γ * (q - 1)) ^ (q - 1) /
          (c₅ ^ (q - 1) * (n : ℝ) ^ (q - 1)) +
        localDualNorm f (x 0) (gradient f (x 0)) * D * Real.exp (-(n : ℝ) / 4) <
        f (x n) - f x_star := by
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun w ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let x : ℕ → EuclideanSpace ℝ (Fin 1) := fun k ↦ ((19 / 20 : ℝ) ^ k) • e₀
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hx_norm : ∀ k : ℕ, ‖x k‖ = (19 / 20 : ℝ) ^ k := by
    intro k
    rw [norm_smul, he₀_norm, mul_one, Real.norm_of_nonneg (pow_nonneg (by norm_num) k)]
  have hx0_norm : ‖x 0‖ = 1 := by simpa using hx_norm 0
  have hf_localNorm : ∀ y v : EuclideanSpace ℝ (Fin 1), localNorm f y v = ‖v‖ := by
    intro y v
    rw [localNorm_def, (gradHessian_half_norm_sq y).2, opNormCLM_id]
  have hf_localDualNorm : ∀ y g : EuclideanSpace ℝ (Fin 1), localDualNorm f y g = ‖g‖ := by
    intro y g
    rw [localDualNorm_def, (gradHessian_half_norm_sq y).2, dualOpNormCLM_id]
  have hf_grad : ∀ y : EuclideanSpace ℝ (Fin 1), gradient f y = y :=
    fun y ↦ (gradHessian_half_norm_sq y).1
  have hD : HasBoundedLevelSet f (x 0) 2 := by
    rw [hasBoundedLevelSet_iff]
    refine ⟨by norm_num, fun y hy z hz ↦ ?_⟩
    rw [mem_initialLevelSet_iff] at hy hz
    have hfx0 : f (x 0) = 1 / 2 := by simp [f, hx0_norm]
    rw [hfx0] at hy hz
    have hy_sq : ‖y‖ ^ 2 ≤ 1 := by dsimp only [f] at hy; linarith
    have hz_sq : ‖z‖ ^ 2 ≤ 1 := by dsimp only [f] at hz; linarith
    have hy_le : ‖y‖ ≤ 1 := by nlinarith [norm_nonneg y]
    have hz_le : ‖z‖ ≤ 1 := by nlinarith [norm_nonneg z]
    rw [hf_localNorm]
    linarith [norm_sub_le y z]
  have hD_eq : (2 : ℝ) = levelSetDiam f (x 0) := by
    have hle : levelSetDiam f (x 0) ≤ 2 := hD.levelSetDiam_le
    have hneg_mem : -x 0 ∈ initialLevelSet f (x 0) := by
      rw [mem_initialLevelSet_iff]
      simp [f]
    have hge : 2 ≤ levelSetDiam f (x 0) := by
      have hpair := (hasBoundedLevelSet_levelSetDiam hD.bddAbove_localLevelDiamSet).localNorm_sub_le
        (self_mem_initialLevelSet f (x 0)) hneg_mem
      rw [hf_localNorm, sub_neg_eq_add, ← two_smul ℝ (x 0), norm_smul, hx0_norm] at hpair
      norm_num at hpair
      exact hpair
    linarith
  have hγ : HasBoundedHessianChange f x (1 / 1000) := by
    rw [hasBoundedHessianChange_iff]
    refine ⟨by norm_num, fun k ↦ ?_⟩
    rw [hf_localDualNorm, hf_localDualNorm, hf_grad]
    nlinarith [sq_nonneg ‖x (k + 1)‖]
  have hdec : HasOneStepDecrease f x 2 (1 / 20) := by
    rw [hasOneStepDecrease_iff]
    intro k
    rw [show ((2 : ℝ) - 2) / (2 - 1) = 0 by norm_num, Real.rpow_zero, div_one,
      hf_localDualNorm, hf_grad, hx_norm]
    dsimp only [f]
    rw [hx_norm k, hx_norm (k + 1)]
    calc (1 / 20 : ℝ) * ((19 / 20 : ℝ) ^ (k + 1)) ^ 2
        = (361 / 8000 : ℝ) * ((19 / 20 : ℝ) ^ k) ^ 2 := by
          rw [pow_succ (19 / 20 : ℝ) k]; ring
      _ ≤ (39 / 800 : ℝ) * ((19 / 20 : ℝ) ^ k) ^ 2 :=
          mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
      _ = 1 / 2 * ((19 / 20 : ℝ) ^ k) ^ 2 - 1 / 2 * ((19 / 20 : ℝ) ^ (k + 1)) ^ 2 := by
          rw [pow_succ (19 / 20 : ℝ) k]; ring
  have hmin : IsMinOn f Set.univ 0 := by
    intro y _
    change (1 / 2 : ℝ) * ‖(0 : EuclideanSpace ℝ (Fin 1))‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖y‖ ^ 2
    rw [norm_zero]
    nlinarith [sq_nonneg ‖y‖]
  refine ⟨1, f, x, 0, 20, 2, 1 / 20, 2, 1 / 1000,
    hasPosDefHessian_half_norm_sq, hmin,
    hD_eq, hD, hγ, by decide, by norm_num, by norm_num, hdec, ?_⟩
  have hexp_half : (3 / 2 : ℝ) ≤ Real.exp (1 / 2) := by
    linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
  have hexp5 : (3 / 2 : ℝ) ^ 10 ≤ Real.exp 5 := by
    calc (3 / 2 : ℝ) ^ 10
        ≤ (Real.exp (1 / 2)) ^ 10 := pow_le_pow_left₀ (by norm_num) hexp_half 10
      _ = Real.exp ((10 : ℕ) * (1 / 2 : ℝ)) := (Real.exp_nat_mul (1 / 2 : ℝ) 10).symm
      _ = Real.exp 5 := by norm_num
  have hexp_neg5 : Real.exp (-(20 : ℝ) / 4) ≤ 1024 / 59049 := by
    rw [show -(20 : ℝ) / 4 = -5 by norm_num, Real.exp_neg]
    have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < (3 / 2) ^ 10) hexp5
    norm_num at hinv
    exact hinv
  rw [hf_localDualNorm, hf_grad, hx0_norm,
    show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, Real.rpow_one, Real.rpow_one,
    Real.rpow_two]
  dsimp only [f]
  rw [hx_norm 20, norm_zero]
  have hnum :
      (2 : ℝ) ^ 2 * (2 * (1 / 1000) * 1) / (1 / 20 * (20 : ℕ)) + 1 * 2 * (1024 / 59049) <
        1 / 2 * ((19 / 20 : ℝ) ^ 20) ^ 2 - 1 / 2 * 0 ^ 2 := by
    norm_num
  linarith

end GlobalConvergenceRate

end Papers.arxiv_2405_18926
