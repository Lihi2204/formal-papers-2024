module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Eduarda Pinheiro, Geovani Nunes
   Grapiglia, "Universal nonmonotone line search method for nonconvex multiobjective
   optimization problems with convex constraints", arXiv:2411.09466,
   https://arxiv.org/abs/2411.09466. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Multiobjective.SteepestDescent
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2411_09466.Algorithm
public import Papers.arxiv_2411_09466.ConstrainedCriticality

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Particular Cases of the Universal Nonmonotone Line Search Method (Section 4)

Formalization under standard Lean axioms of Section 4 ("Particular Cases") of Maria Eduarda
Pinheiro and Geovani Nunes Grapiglia, *"Universal nonmonotone line search method for nonconvex
multiobjective optimization problems with convex constraints"*, `arXiv:2411.09466` (2024-11-14).

## Main declarations

- **Monotone case**: `assumptionA3_zero`, `assumptionA3_zero_threshold`,
  `UniversalNonmonotoneState.monotone_assumptionA3`, `UniversalNonmonotoneState.monotone_armijo_le`,
  `UniversalNonmonotoneState.monotone_steps_bound`,
  `UniversalNonmonotoneState.monotone_steps_bound_rpow`,
  `UniversalNonmonotoneState.monotone_exists_eps_critical`.
- **Recursive rule & summability**: `nonmonotoneNu`, `nonmonotoneNu_zero`, `nonmonotoneNu_succ`,
  `nonmonotoneNu_nonneg`, `UniversalNonmonotoneState.nu_eq_nonmonotoneNu`,
  `UniversalNonmonotoneState.nu_succ_ge_of_rec`, `UniversalNonmonotoneState.nu_nonneg_of_rec`,
  `UniversalNonmonotoneState.sum_nu_le_of_rec`, `UniversalNonmonotoneState.summable_nu_of_rec`,
  `UniversalNonmonotoneState.tsum_nu_le_of_rec`,
  `UniversalNonmonotoneState.cesaro_threshold_of_rec`,
  `UniversalNonmonotoneState.assumptionA3_of_rec`,
  `UniversalNonmonotoneState.nonmonotone_steps_bound_of_rec`,
  `UniversalNonmonotoneState.nonmonotone_exists_eps_critical_of_rec`.
- **Zhang–Hager, Fazzio–Schuverdt, Mita–Fukuda–Yamashita**: `zhangHagerQ`, `zhangHagerDelta`,
  `zhangHagerC`, `zhangHagerQ_ge_one`, `zhangHagerQ_pos`, `zhangHagerQ_eq_one_add_sum_prod`,
  `zhangHagerQ_le`, `zhangHagerDelta_bounds`,
  `UniversalNonmonotoneState.zhangHager_affine_identity`,
  `UniversalNonmonotoneState.zhangHager_armijo_iff`,
  `UniversalNonmonotoneState.zhangHager_steps_bound`,
  `UniversalNonmonotoneState.zhangHager_exists_eps_critical`,
  `UniversalNonmonotoneState.fazzioSchuverdt_armijo_minimal`, `fazzioSchuverdt_steps_bound`,
  `fazzioSchuverdt_exists_eps_critical`,
  `UniversalNonmonotoneState.mitaFukudaYamashita_steps_bound`,
  `UniversalNonmonotoneState.mitaFukudaYamashita_exists_eps_critical`.
- **Grippo term & witness**: `grippoNu`, `grippoNu_nonneg`, `grippoNu_armijo_iff`,
  `zhangHager_nonmonotone_trajectory_witness`.

## Source correspondence

Anchored to `preprint.tex`, Section 4 (`\label{sec3}`, lines
586–711): monotone choice (eq. (35) `\label{eq:4.1}`), recursive rule (eqs. (36)–(37)
`\label{eq:4.2}`–`\label{eq:4.3}`), Lemma 4.1 (`\label{lem:4.1}`, eqs. (38)–(39)
`\label{eq:4.4}`–`\label{eq:extra4}`), Zhang–Hager (eqs. (40)–(42)
`\label{eq:4.6}`–`\label{eq:4.8}`), Fazzio–Schuverdt (`m_k = 0`), Mita–Fukuda–Yamashita
(`Ω = ℝ^n`), and Grippo's term (lines 705–709). Lemma 4.1 holds strictly under A2 and the
Algorithm 1 recurrence for all `δ_min ∈ (0, 1]`.

## Formalization Notes

None. Line 674 prints `\prod_{i=0}^{j} \eta_{k-j}` for the product over `r = 0, ..., j` of
`\eta_{k-r}`, confirmed by `\label{eq:4.7}` (`zhangHagerQ_eq_one_add_sum_prod`).
-/

@[expose] public section

namespace Papers.arxiv_2411_09466

open Filter Set Topology
open scoped InnerProductSpace

/-! ### Monotone specialization (`ν ≡ 0`) -/

section MonotoneCase

variable {n m : ℕ}

/-- The zero nonmonotonicity sequence satisfies Assumption A3. -/
theorem assumptionA3_zero : AssumptionA3 (fun _ (_ : Fin m) ↦ (0 : ℝ)) := fun _ ↦
  ⟨fun _ ↦ le_rfl, by simpa only [Finset.sum_const_zero, mul_zero] using tendsto_const_nhds⟩

/-- The constant threshold `C_thresh i δ = 1` satisfies the Cesàro condition for `ν ≡ 0`. -/
theorem assumptionA3_zero_threshold :
    let C_thresh : Fin m → ℝ → ℝ := fun _ _ ↦ (1 : ℝ)
    ∀ i : Fin m, ∀ δ > 0, ∀ T : ℕ, C_thresh i δ ≤ (T : ℝ) →
      (1 / (T : ℝ)) * ∑ k ∈ Finset.range T, (fun _ (_ : Fin m) ↦ (0 : ℝ)) k i ≤ δ := by
  intro _ i δ hδ T _; simp only [Finset.sum_const_zero, mul_zero]; exact hδ.le

variable [NeZero m] {Ω : Set (EuclideanSpace ℝ (Fin n))}
  {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
  {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {d : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {c₁ c₂ β ρ : ℝ}

/-- Any universal nonmonotone trajectory with `S.nu k i = 0` satisfies Assumption A3. -/
theorem UniversalNonmonotoneState.monotone_assumptionA3
    (S : UniversalNonmonotoneState Ω f g d c₁ c₂ β ρ) (hnu : ∀ k i, S.nu k i = 0) :
    AssumptionA3 S.nu := by
  have heq : S.nu = fun _ (_ : Fin m) ↦ (0 : ℝ) := funext fun k ↦ funext fun i ↦ hnu k i
  simpa only [heq] using assumptionA3_zero (m := m)

/-- When `S.nu k i = 0`, the accepted step satisfies the monotone Armijo condition. -/
theorem UniversalNonmonotoneState.monotone_armijo_le
    (S : UniversalNonmonotoneState Ω f g d c₁ c₂ β ρ) (hnu : ∀ k i, S.nu k i = 0)
    (k : ℕ) (i : Fin m) :
    f i (S.x (k + 1)) ≤ f i (S.x k) + ρ * S.alpha k * ⟪g i (S.x k), d (S.x k)⟫_ℝ := by
  have h := S.h_armijo k i
  change f i (S.x k + β ^ (S.ℓ_step k) • d (S.x k)) ≤
    f i (S.x k) + ρ * S.alpha k * ⟪g i (S.x k), d (S.x k)⟫_ℝ + S.nu k i at h
  rwa [← S.hx_succ k, hnu k i, add_zero] at h

/-- Worst-case iteration complexity bound for the monotone specialization (`ν ≡ 0`). -/
theorem UniversalNonmonotoneState.monotone_steps_bound
    (S : UniversalNonmonotoneState Ω f g d c₁ c₂ β ρ)
    {θ H fStar : Fin m → ℝ} (hA1 : AssumptionA1 Ω f g θ H) (hA2 : AssumptionA2 Ω f fStar)
    (hnu : ∀ k i, S.nu k i = 0) {T : ℕ} {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    (hgrad : ∀ k < T, ε < ‖constrainedSteepestDir Ω g (S.x k)‖) :
    (T : ℝ) ≤ Finset.univ.inf' Finset.univ_nonempty fun i ↦
      max 1 ((2 * (f i (S.x 0) - fStar i) / kappa2 θ H c₁ c₂ β ρ) *
        ε ^ (-(1 + 1 / thetaMin θ))) := by
  refine S.steps_bound hA1 hA2 (fun _ _ ↦ (1 : ℝ)) (fun i δ hδ T _ ↦ ?_) hε₀ hε₁ hgrad
  simp only [hnu, Finset.sum_const_zero, mul_zero]; exact hδ.le

private lemma exists_eps_critical_of_steps_bound
    (S : UniversalNonmonotoneState Ω f g d c₁ c₂ β ρ) {B : ℝ} (hB_nn : 0 ≤ B) {ε : ℝ}
    (hsteps : ∀ T : ℕ, (∀ k < T, ε < ‖constrainedSteepestDir Ω g (S.x k)‖) → (T : ℝ) ≤ B) :
    ∃ k : ℕ, (k : ℝ) ≤ B ∧ IsEpsParetoCritical Ω g ε (S.x k) := by
  have hB_lt : B < ((Nat.floor B + 1 : ℕ) : ℝ) := by
    simpa only [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one B
  have hnot : ¬ ∀ k < Nat.floor B + 1, ε < ‖constrainedSteepestDir Ω g (S.x k)‖ :=
    fun hall ↦ by linarith [hsteps (Nat.floor B + 1) hall]
  push Not at hnot; obtain ⟨k, hk_lt, hk_le⟩ := hnot
  exact ⟨k, (Nat.cast_le (α := ℝ).mpr (Nat.lt_succ_iff.mp hk_lt)).trans (Nat.floor_le hB_nn),
    S.iter_mem_Ω k, hk_le⟩

/-- Explicit `O(ε ^ (-(1 + 1 / θ_min)))` bound for the monotone case (`ε ∈ (0, 1)`). -/
theorem UniversalNonmonotoneState.monotone_steps_bound_rpow
    (S : UniversalNonmonotoneState Ω f g d c₁ c₂ β ρ)
    {θ H fStar : Fin m → ℝ} (hA1 : AssumptionA1 Ω f g θ H) (hA2 : AssumptionA2 Ω f fStar)
    (hnu : ∀ k i, S.nu k i = 0) {T : ℕ} {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    (hgrad : ∀ k < T, ε < ‖constrainedSteepestDir Ω g (S.x k)‖) :
    (T : ℝ) ≤ (Finset.univ.inf' Finset.univ_nonempty fun i ↦
      max 1 (2 * (f i (S.x 0) - fStar i) / kappa2 θ H c₁ c₂ β ρ)) *
        ε ^ (-(1 + 1 / thetaMin θ)) := by
  have hθ := thetaMin_pos hA1.hθ_pos
  have h1_le : (1 : ℝ) ≤ 1 * ε ^ (-(1 + 1 / thetaMin θ)) := by
    rw [one_mul, Real.rpow_neg hε₀.le]
    exact one_le_inv_iff₀.mpr ⟨Real.rpow_pos_of_pos hε₀ _,
      Real.rpow_le_one hε₀.le hε₁.le (by positivity)⟩
  let c : Fin m → ℝ := fun i ↦ max 1 (2 * (f i (S.x 0) - fStar i) / kappa2 θ H c₁ c₂ β ρ)
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty c
  have hinf_le := (Finset.inf'_le (fun i ↦ max 1 ((2 * (f i (S.x 0) - fStar i) /
    kappa2 θ H c₁ c₂ β ρ) * ε ^ (-(1 + 1 / thetaMin θ)))) (Finset.mem_univ i₀)).trans
    ((max_le_max h1_le le_rfl).trans_eq (max_mul_of_nonneg _ _ (Real.rpow_nonneg hε₀.le _)).symm)
  exact (S.monotone_steps_bound hA1 hA2 hnu hε₀ hε₁ hgrad).trans (hinf_le.trans (by rw [hi₀]))

/-- Existence of an `ε`-approximate Pareto critical iterate within the monotone budget. -/
theorem UniversalNonmonotoneState.monotone_exists_eps_critical
    (S : UniversalNonmonotoneState Ω f g d c₁ c₂ β ρ)
    {θ H fStar : Fin m → ℝ} (hA1 : AssumptionA1 Ω f g θ H) (hA2 : AssumptionA2 Ω f fStar)
    (hnu : ∀ k i, S.nu k i = 0) {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    ∃ k : ℕ, (k : ℝ) ≤ (Finset.univ.inf' Finset.univ_nonempty fun i ↦
      max 1 (2 * (f i (S.x 0) - fStar i) / kappa2 θ H c₁ c₂ β ρ)) *
        ε ^ (-(1 + 1 / thetaMin θ)) ∧ IsEpsParetoCritical Ω g ε (S.x k) :=
  exists_eps_critical_of_steps_bound S (mul_nonneg (Finset.le_inf' Finset.univ_nonempty _
    fun _ _ ↦ zero_le_one.trans (le_max_left _ _)) (Real.rpow_nonneg hε₀.le _))
    fun _ hall ↦ S.monotone_steps_bound_rpow hA1 hA2 hnu hε₀ hε₁ hall

end MonotoneCase

/-! ### Recursive nonmonotone rule and summability -/

section RecursiveRule

variable {n m : ℕ}

/-- Recursive nonmonotonicity sequence `ν` (`ν 0 = 0`,
`ν (k + 1) i = (1 - δSeq (k + 1)) * (f i (x k) + ν k i - f i (x (k + 1)))`). -/
def nonmonotoneNu (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (δSeq : ℕ → ℝ) : ℕ → Fin m → ℝ
  | 0 => fun _ ↦ 0
  | k + 1 => fun i ↦ (1 - δSeq (k + 1)) * (f i (x k) + nonmonotoneNu f x δSeq k i - f i (x (k + 1)))

/-- Definitional base value `nonmonotoneNu f x δSeq 0 i = 0`. -/
@[simp, grind =] theorem nonmonotoneNu_zero (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (δSeq : ℕ → ℝ) (i : Fin m) :
    nonmonotoneNu f x δSeq 0 i = 0 := rfl

/-- Definitional recurrence step for `nonmonotoneNu`. -/
@[simp, grind =] theorem nonmonotoneNu_succ (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (δSeq : ℕ → ℝ) (k : ℕ) (i : Fin m) :
    nonmonotoneNu f x δSeq (k + 1) i =
      (1 - δSeq (k + 1)) * (f i (x k) + nonmonotoneNu f x δSeq k i - f i (x (k + 1))) := rfl

/-- Componentwise nonnegativity of `nonmonotoneNu` along any feasible descent trajectory. -/
theorem nonmonotoneNu_nonneg [NeZero m] {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {d : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {c₁ c₂ ρ : ℝ}
    (hdir : SearchDirectionConds Ω g d c₁ c₂) (hρ : 0 < ρ)
    {x : ℕ → EuclideanSpace ℝ (Fin n)} (hx : ∀ k, x k ∈ Ω) {α : ℕ → ℝ} (hα : ∀ k, 0 ≤ α k)
    {δSeq : ℕ → ℝ} (hδ_le : ∀ k, δSeq k ≤ 1) (harm : ∀ k i, f i (x (k + 1)) ≤
      f i (x k) + ρ * α k * ⟪g i (x k), d (x k)⟫_ℝ + nonmonotoneNu f x δSeq k i)
    (k : ℕ) (i : Fin m) : 0 ≤ nonmonotoneNu f x δSeq k i := by
  induction k with
  | zero => simp only [nonmonotoneNu_zero, le_rfl]
  | succ k _ =>
    have hc1 := hdir.hc₁
    have hdesc_le := (Finset.le_sup' (fun j ↦ ⟪g j (x k), d (x k)⟫_ℝ) (Finset.mem_univ i)).trans
      (hdir.desc (x k) (hx k))
    have hstep_np := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hρ.le (hα k))
      (by nlinarith [sq_nonneg ‖constrainedSteepestDir Ω g (x k)‖] : ⟪g i (x k), d (x k)⟫_ℝ ≤ 0)
    rw [nonmonotoneNu_succ]
    exact mul_nonneg (sub_nonneg.mpr (hδ_le (k + 1))) (by linarith [harm k i])

variable [NeZero m] {Ω : Set (EuclideanSpace ℝ (Fin n))}
  {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
  {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {d : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {c₁ c₂ β ρ : ℝ}

/-- If `S.nu` satisfies the recursive initialization and update, then `S.nu = nonmonotoneNu`. -/
theorem UniversalNonmonotoneState.nu_eq_nonmonotoneNu
    (S : UniversalNonmonotoneState Ω f g d c₁ c₂ β ρ) {δSeq : ℕ → ℝ}
    (hnu0 : ∀ i, S.nu 0 i = 0) (hnu_succ : ∀ k i,
      S.nu (k + 1) i = (1 - δSeq (k + 1)) * (f i (S.x k) + S.nu k i - f i (S.x (k + 1))))
    (k : ℕ) (i : Fin m) : S.nu k i = nonmonotoneNu f S.x δSeq k i := by
  induction k with
  | zero => rw [hnu0 i, nonmonotoneNu_zero]
  | succ k ih => rw [hnu_succ k i, ih, nonmonotoneNu_succ]

private lemma armijo_diff_ge_descent
    (S : UniversalNonmonotoneState Ω f g d c₁ c₂ β ρ) (k : ℕ) (i : Fin m) :
    c₁ * ρ * S.alpha k * ‖constrainedSteepestDir Ω g (S.x k)‖ ^ 2 ≤
      f i (S.x k) + S.nu k i - f i (S.x (k + 1)) := by
  have harm := S.h_armijo k i
  change f i (S.x k + β ^ (S.ℓ_step k) • d (S.x k)) ≤
    f i (S.x k) + ρ * S.alpha k * ⟪g i (S.x k), d (S.x k)⟫_ℝ + S.nu k i at harm
  rw [← S.hx_succ k] at harm
  have hdesc_i : c₁ * ‖constrainedSteepestDir Ω g (S.x k)‖ ^ 2 ≤ -⟪g i (S.x k), d (S.x k)⟫_ℝ := by
    linarith [Finset.le_sup' (fun j ↦ ⟪g j (S.x k), d (S.x k)⟫_ℝ) (Finset.mem_univ i),
      S.hdir.desc (S.x k) (S.iter_mem_Ω k)]
  linarith [mul_le_mul_of_nonneg_left hdesc_i (mul_nonneg S.hρ_pos.le (S.alpha_pos k).le)]

/-- Per-step lower bound `S.nu (k + 1) i ≥ c₁ * (1 - δ_{k+1}) * ρ * α_k * ‖s(x_k)‖^2`
under the recursive nonmonotonicity update, without assuming A1 or A3. -/
theorem UniversalNonmonotoneState.nu_succ_ge_of_rec
    (S : UniversalNonmonotoneState Ω f g d c₁ c₂ β ρ) {δSeq : ℕ → ℝ} (hδ_le : ∀ k, δSeq k ≤ 1)
    (hnu_succ : ∀ k i,
      S.nu (k + 1) i = (1 - δSeq (k + 1)) * (f i (S.x k) + S.nu k i - f i (S.x (k + 1))))
    (k : ℕ) (i : Fin m) :
    c₁ * (1 - δSeq (k + 1)) * ρ * S.alpha k * ‖constrainedSteepestDir Ω g (S.x k)‖ ^ 2 ≤
      S.nu (k + 1) i := by
  rw [hnu_succ k i]
  linarith [mul_le_mul_of_nonneg_left (armijo_diff_ge_descent S k i)
    (sub_nonneg.mpr (hδ_le (k + 1)))]

/-- Nonnegativity `0 ≤ S.nu k i` proved directly from the recursive update and `δSeq ≤ 1`. -/
theorem UniversalNonmonotoneState.nu_nonneg_of_rec
    (S : UniversalNonmonotoneState Ω f g d c₁ c₂ β ρ) {δSeq : ℕ → ℝ} (hδ_le : ∀ k, δSeq k ≤ 1)
    (hnu0 : ∀ i, S.nu 0 i = 0) (hnu_succ : ∀ k i,
      S.nu (k + 1) i = (1 - δSeq (k + 1)) * (f i (S.x k) + S.nu k i - f i (S.x (k + 1))))
    (k : ℕ) (i : Fin m) : 0 ≤ S.nu k i := by
  cases k with
  | zero => rw [hnu0 i]
  | succ k =>
    have := S.hdir.hc₁; have := sub_nonneg.mpr (hδ_le (k + 1))
    have := S.hρ_pos; have := S.alpha_pos k
    exact (by positivity : 0 ≤ c₁ * (1 - δSeq (k + 1)) * ρ * S.alpha k *
      ‖constrainedSteepestDir Ω g (S.x k)‖ ^ 2).trans (S.nu_succ_ge_of_rec hδ_le hnu_succ k i)

/-- Partial-sum upper bound `∑ k < N, S.nu k i ≤ ((1 - δ_min) / δ_min) * (f_i(x_0) - f_i^*)`
under Assumption A2 (without requiring A1 or A3). -/
theorem UniversalNonmonotoneState.sum_nu_le_of_rec
    (S : UniversalNonmonotoneState Ω f g d c₁ c₂ β ρ) {fStar : Fin m → ℝ}
    (hA2 : AssumptionA2 Ω f fStar) {δSeq : ℕ → ℝ} {δMin : ℝ} (hδMin_pos : 0 < δMin)
    (hδ : ∀ k, δMin ≤ δSeq k ∧ δSeq k ≤ 1) (hnu0 : ∀ i, S.nu 0 i = 0) (hnu_succ : ∀ k i,
      S.nu (k + 1) i = (1 - δSeq (k + 1)) * (f i (S.x k) + S.nu k i - f i (S.x (k + 1))))
    (N : ℕ) (i : Fin m) :
    ∑ k ∈ Finset.range N, S.nu k i ≤ ((1 - δMin) / δMin) * (f i (S.x 0) - fStar i) := by
  have h1δMin_nn : 0 ≤ 1 - δMin := sub_nonneg.mpr ((hδ 0).1.trans (hδ 0).2)
  have hterm_le : ∀ k : ℕ, S.nu (k + 1) i ≤
      (1 - δMin) * ((f i (S.x k) - f i (S.x (k + 1))) + S.nu k i) := fun k ↦ by
    have := S.hdir.hc₁; have := S.hρ_pos; have := S.alpha_pos k
    have hdiff_nn : 0 ≤ f i (S.x k) + S.nu k i - f i (S.x (k + 1)) :=
      (by positivity : 0 ≤ c₁ * ρ * S.alpha k * ‖constrainedSteepestDir Ω g (S.x k)‖ ^ 2).trans
        (armijo_diff_ge_descent S k i)
    rw [hnu_succ k i]
    exact (mul_le_mul_of_nonneg_right (sub_le_sub_left (hδ (k + 1)).1 1) hdiff_nn).trans_eq
      (by ring)
  have hsum_succ : ∑ k ∈ Finset.range N, S.nu (k + 1) i ≤
      (1 - δMin) * (f i (S.x 0) - fStar i) + (1 - δMin) * ∑ k ∈ Finset.range N, S.nu k i :=
    ((Finset.sum_le_sum fun k _ ↦ hterm_le k).trans_eq (by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_range_sub' (fun k ↦ f i (S.x k)) N,
        mul_add])).trans (by gcongr; exact hA2 i (S.x N) (S.iter_mem_Ω N))
  have hsum_range_le : ∑ k ∈ Finset.range N, S.nu k i ≤ ∑ k ∈ Finset.range N, S.nu (k + 1) i := by
    have hnn := S.nu_nonneg_of_rec (fun k ↦ (hδ k).2) hnu0 hnu_succ N i
    refine (le_add_of_nonneg_right hnn).trans_eq ?_
    rw [← Finset.sum_range_succ, Finset.sum_range_succ' _ N, hnu0 i, add_zero]
  exact ((le_div_iff₀ hδMin_pos).mpr (by linarith)).trans_eq (mul_div_right_comm _ _ _)

/-- Summability of `{S.nu k i}_{k ≥ 0}` under Assumption A2 and the recursive update. -/
theorem UniversalNonmonotoneState.summable_nu_of_rec
    (S : UniversalNonmonotoneState Ω f g d c₁ c₂ β ρ) {fStar : Fin m → ℝ}
    (hA2 : AssumptionA2 Ω f fStar) {δSeq : ℕ → ℝ} {δMin : ℝ} (hδMin_pos : 0 < δMin)
    (hδ : ∀ k, δMin ≤ δSeq k ∧ δSeq k ≤ 1) (hnu0 : ∀ i, S.nu 0 i = 0) (hnu_succ : ∀ k i,
      S.nu (k + 1) i = (1 - δSeq (k + 1)) * (f i (S.x k) + S.nu k i - f i (S.x (k + 1))))
    (i : Fin m) : Summable (fun k ↦ S.nu k i) :=
  summable_of_sum_range_le (fun k ↦ S.nu_nonneg_of_rec (fun r ↦ (hδ r).2) hnu0 hnu_succ k i)
    (fun N ↦ S.sum_nu_le_of_rec hA2 hδMin_pos hδ hnu0 hnu_succ N i)

/-- Infinite-series upper bound `∑' k, S.nu k i ≤ ((1 - δ_min) / δ_min) * (f_i(x_0) - f_i^*)`
under Assumption A2 and the recursive update. -/
theorem UniversalNonmonotoneState.tsum_nu_le_of_rec
    (S : UniversalNonmonotoneState Ω f g d c₁ c₂ β ρ) {fStar : Fin m → ℝ}
    (hA2 : AssumptionA2 Ω f fStar) {δSeq : ℕ → ℝ} {δMin : ℝ} (hδMin_pos : 0 < δMin)
    (hδ : ∀ k, δMin ≤ δSeq k ∧ δSeq k ≤ 1) (hnu0 : ∀ i, S.nu 0 i = 0) (hnu_succ : ∀ k i,
      S.nu (k + 1) i = (1 - δSeq (k + 1)) * (f i (S.x k) + S.nu k i - f i (S.x (k + 1))))
    (i : Fin m) : ∑' k : ℕ, S.nu k i ≤ ((1 - δMin) / δMin) * (f i (S.x 0) - fStar i) :=
  Real.tsum_le_of_sum_range_le (fun k ↦ S.nu_nonneg_of_rec (fun r ↦ (hδ r).2) hnu0 hnu_succ k i)
    (fun N ↦ S.sum_nu_le_of_rec hA2 hδMin_pos hδ hnu0 hnu_succ N i)

/-- Explicit Cesàro threshold bound `C_i δ = ((1 - δ_min) / δ_min) * (f_i(x_0) - f_i^*) / δ`
under Assumption A2. -/
theorem UniversalNonmonotoneState.cesaro_threshold_of_rec
    (S : UniversalNonmonotoneState Ω f g d c₁ c₂ β ρ) {fStar : Fin m → ℝ}
    (hA2 : AssumptionA2 Ω f fStar) {δSeq : ℕ → ℝ} {δMin : ℝ} (hδMin_pos : 0 < δMin)
    (hδ : ∀ k, δMin ≤ δSeq k ∧ δSeq k ≤ 1) (hnu0 : ∀ i, S.nu 0 i = 0) (hnu_succ : ∀ k i,
      S.nu (k + 1) i = (1 - δSeq (k + 1)) * (f i (S.x k) + S.nu k i - f i (S.x (k + 1)))) :
    ∀ i : Fin m, ∀ δ > 0, ∀ T : ℕ, (((1 - δMin) / δMin) * (f i (S.x 0) - fStar i) / δ) ≤
      (T : ℝ) → (1 / (T : ℝ)) * ∑ k ∈ Finset.range T, S.nu k i ≤ δ := by
  intro i δ hδ_pos T hT
  by_cases hT0 : T = 0
  · subst hT0; simp only [Nat.cast_zero, div_zero, zero_mul]; exact hδ_pos.le
  · have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hT0)
    have hdiv := mul_le_mul_of_nonneg_left ((S.sum_nu_le_of_rec hA2 hδMin_pos hδ hnu0 hnu_succ T
      i).trans ((div_le_iff₀ hδ_pos).mp hT)) (one_div_nonneg.mpr hT_pos.le)
    rwa [← mul_assoc, one_div_mul_cancel hT_pos.ne', one_mul] at hdiv

/-- Assumption A3 holds for the recursive nonmonotonicity sequence under Assumption A2. -/
theorem UniversalNonmonotoneState.assumptionA3_of_rec
    (S : UniversalNonmonotoneState Ω f g d c₁ c₂ β ρ) {fStar : Fin m → ℝ}
    (hA2 : AssumptionA2 Ω f fStar) {δSeq : ℕ → ℝ} {δMin : ℝ} (hδMin_pos : 0 < δMin)
    (hδ : ∀ k, δMin ≤ δSeq k ∧ δSeq k ≤ 1) (hnu0 : ∀ i, S.nu 0 i = 0) (hnu_succ : ∀ k i,
      S.nu (k + 1) i = (1 - δSeq (k + 1)) * (f i (S.x k) + S.nu k i - f i (S.x (k + 1)))) :
    AssumptionA3 S.nu := fun i ↦ by
  refine ⟨fun k ↦ S.nu_nonneg_of_rec (fun r ↦ (hδ r).2) hnu0 hnu_succ k i,
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((tendsto_const_nhds (x := ((1 - δMin) / δMin) * (f i (S.x 0) - fStar i))).div_atTop
        tendsto_natCast_atTop_atTop)
      (Eventually.of_forall fun T ↦ mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg T))
        (Finset.sum_nonneg fun k _ ↦ S.nu_nonneg_of_rec (fun r ↦ (hδ r).2) hnu0 hnu_succ k i))
      (Eventually.of_forall fun T ↦ ?_)⟩
  rw [one_div, inv_mul_eq_div]
  exact div_le_div_of_nonneg_right (S.sum_nu_le_of_rec hA2 hδMin_pos hδ hnu0 hnu_succ T i)
    (Nat.cast_nonneg T)

/-- Worst-case `O(ε ^ (-(1 + 1 / θ_min)))` iteration complexity bound for the recursive
nonmonotonicity sequence under Assumptions A1 and A2. -/
theorem UniversalNonmonotoneState.nonmonotone_steps_bound_of_rec
    (S : UniversalNonmonotoneState Ω f g d c₁ c₂ β ρ) {θ H fStar : Fin m → ℝ}
    (hA1 : AssumptionA1 Ω f g θ H) (hA2 : AssumptionA2 Ω f fStar) {δSeq : ℕ → ℝ} {δMin : ℝ}
    (hδMin_pos : 0 < δMin) (hδ : ∀ k, δMin ≤ δSeq k ∧ δSeq k ≤ 1) (hnu0 : ∀ i, S.nu 0 i = 0)
    (hnu_succ : ∀ k i,
      S.nu (k + 1) i = (1 - δSeq (k + 1)) * (f i (S.x k) + S.nu k i - f i (S.x (k + 1))))
    {T : ℕ} {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    (hgrad : ∀ k < T, ε < ‖constrainedSteepestDir Ω g (S.x k)‖) :
    (T : ℝ) ≤ (Finset.univ.inf' Finset.univ_nonempty fun i ↦ max ((1 - δMin) / δMin) 1 *
      (2 * (f i (S.x 0) - fStar i) / kappa2 θ H c₁ c₂ β ρ)) * ε ^ (-(1 + 1 / thetaMin θ)) := by
  let C_thresh : Fin m → ℝ → ℝ := fun i δ ↦ ((1 - δMin) / δMin) * (f i (S.x 0) - fStar i) / δ
  have hκ₂_pos := kappa2_pos hA1.hθ_pos hA1.hH_pos S.hdir.hc₁ S.hdir.hc₂ S.hβ_pos S.hρ_pos S.hρ_lt
  have hrpow_pos : 0 < ε ^ (1 + 1 / thetaMin θ) := Real.rpow_pos_of_pos hε₀ _
  let c : Fin m → ℝ := fun i ↦
    max ((1 - δMin) / δMin) 1 * (2 * (f i (S.x 0) - fStar i) / kappa2 θ H c₁ c₂ β ρ)
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty c
  let A : ℝ := (2 * (f i₀ (S.x 0) - fStar i₀) / kappa2 θ H c₁ c₂ β ρ) *
    ε ^ (-(1 + 1 / thetaMin θ))
  have hC_eq : C_thresh i₀ ((kappa2 θ H c₁ c₂ β ρ / 2) * ε ^ (1 + 1 / thetaMin θ)) =
      ((1 - δMin) / δMin) * A := by
    dsimp only [C_thresh, A]; rw [Real.rpow_neg hε₀.le]; field_simp [hκ₂_pos.ne', hrpow_pos.ne']
  have hterm_eq : max (C_thresh i₀ ((kappa2 θ H c₁ c₂ β ρ / 2) * ε ^ (1 + 1 / thetaMin θ))) A =
      c i₀ * ε ^ (-(1 + 1 / thetaMin θ)) := by
    have hA_nn : 0 ≤ A := mul_nonneg (div_nonneg (by linarith [hA2 i₀ (S.x 0) S.hx₀])
      hκ₂_pos.le) (Real.rpow_nonneg hε₀.le _)
    rw [hC_eq]; nth_rw 2 [← one_mul A]; rw [← max_mul_of_nonneg _ _ hA_nn]; dsimp only [c, A]; ring
  exact (S.steps_bound hA1 hA2 C_thresh (S.cesaro_threshold_of_rec hA2 hδMin_pos hδ hnu0 hnu_succ)
    hε₀ hε₁ hgrad).trans ((Finset.inf'_le _ (Finset.mem_univ i₀)).trans (by rw [hterm_eq, hi₀]))

/-- Existence of an `ε`-approximate Pareto critical iterate within the
`O(ε ^ (-(1 + 1 / θ_min)))` budget under Assumptions A1, A2, and the recursive rule. -/
theorem UniversalNonmonotoneState.nonmonotone_exists_eps_critical_of_rec
    (S : UniversalNonmonotoneState Ω f g d c₁ c₂ β ρ) {θ H fStar : Fin m → ℝ}
    (hA1 : AssumptionA1 Ω f g θ H) (hA2 : AssumptionA2 Ω f fStar) {δSeq : ℕ → ℝ} {δMin : ℝ}
    (hδMin_pos : 0 < δMin) (hδ : ∀ k, δMin ≤ δSeq k ∧ δSeq k ≤ 1) (hnu0 : ∀ i, S.nu 0 i = 0)
    (hnu_succ : ∀ k i,
      S.nu (k + 1) i = (1 - δSeq (k + 1)) * (f i (S.x k) + S.nu k i - f i (S.x (k + 1))))
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    ∃ k : ℕ, (k : ℝ) ≤ (Finset.univ.inf' Finset.univ_nonempty fun i ↦ max ((1 - δMin) / δMin) 1 *
      (2 * (f i (S.x 0) - fStar i) / kappa2 θ H c₁ c₂ β ρ)) * ε ^ (-(1 + 1 / thetaMin θ)) ∧
      IsEpsParetoCritical Ω g ε (S.x k) := by
  have hκ₂_pos := kappa2_pos hA1.hθ_pos hA1.hH_pos S.hdir.hc₁ S.hdir.hc₂ S.hβ_pos S.hρ_pos S.hρ_lt
  have hinf_nn := Finset.le_inf' Finset.univ_nonempty
    (fun i ↦ max ((1 - δMin) / δMin) 1 * (2 * (f i (S.x 0) - fStar i) / kappa2 θ H c₁ c₂ β ρ))
    fun i _ ↦ mul_nonneg (zero_le_one.trans (le_max_right _ _))
      (div_nonneg (by linarith [hA2 i (S.x 0) S.hx₀]) hκ₂_pos.le)
  exact exists_eps_critical_of_steps_bound S (mul_nonneg hinf_nn (Real.rpow_nonneg hε₀.le _))
    fun _ hall ↦ S.nonmonotone_steps_bound_of_rec hA1 hA2 hδMin_pos hδ hnu0 hnu_succ hε₀ hε₁ hall

end RecursiveRule

/-! ### Zhang–Hager, Fazzio–Schuverdt, and Mita–Fukuda–Yamashita specializations -/

section ZhangHagerSpecialization

variable {n m : ℕ}

/-- Zhang–Hager normalization sequence `Q_0 = 1`, `Q_{k+1} = η_k * Q_k + 1`. -/
def zhangHagerQ (η : ℕ → ℝ) : ℕ → ℝ | 0 => 1 | k + 1 => η k * zhangHagerQ η k + 1

/-- Base case `zhangHagerQ η 0 = 1`. -/
@[simp, grind =] theorem zhangHagerQ_zero (η : ℕ → ℝ) : zhangHagerQ η 0 = 1 := rfl

/-- Recurrence step `zhangHagerQ η (k + 1) = η k * zhangHagerQ η k + 1`. -/
@[simp, grind =] theorem zhangHagerQ_succ (η : ℕ → ℝ) (k : ℕ) :
    zhangHagerQ η (k + 1) = η k * zhangHagerQ η k + 1 := rfl

/-- Weight sequence `δ_k = 1 / Q_k` associated with `zhangHagerQ`. -/
noncomputable def zhangHagerDelta (η : ℕ → ℝ) (k : ℕ) : ℝ := 1 / zhangHagerQ η k

/-- Definitional equality for `zhangHagerDelta`. -/
theorem zhangHagerDelta_def (η : ℕ → ℝ) (k : ℕ) : zhangHagerDelta η k = 1 / zhangHagerQ η k := rfl

/-- Base value `zhangHagerDelta η 0 = 1`. -/
@[simp, grind =] theorem zhangHagerDelta_zero (η : ℕ → ℝ) : zhangHagerDelta η 0 = 1 := by
  simp [zhangHagerDelta]

/-- Zhang–Hager reference objective values `C_k i = f_i(x_k) + ν_k i`. -/
def zhangHagerC (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (x : ℕ → EuclideanSpace ℝ (Fin n))
    (ν : ℕ → Fin m → ℝ) (k : ℕ) (i : Fin m) : ℝ := f i (x k) + ν k i

/-- Definitional equality for `zhangHagerC`. -/
theorem zhangHagerC_def (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (ν : ℕ → Fin m → ℝ) (k : ℕ) (i : Fin m) :
    zhangHagerC f x ν k i = f i (x k) + ν k i := rfl

/-- Lower bound `1 ≤ zhangHagerQ η k` whenever `∀ k, 0 ≤ η k`. -/
theorem zhangHagerQ_ge_one {η : ℕ → ℝ} (hη : ∀ k, 0 ≤ η k) (k : ℕ) : 1 ≤ zhangHagerQ η k :=
  Nat.rec (by simp) (fun _ ih ↦ le_add_of_nonneg_left (mul_nonneg (hη _) (zero_le_one.trans ih))) k

/-- Positivity `0 < zhangHagerQ η k` whenever `∀ k, 0 ≤ η k`. -/
theorem zhangHagerQ_pos {η : ℕ → ℝ} (hη : ∀ k, 0 ≤ η k) (k : ℕ) : 0 < zhangHagerQ η k :=
  lt_of_lt_of_le one_pos (zhangHagerQ_ge_one hη k)

/-- Closed-form sum-of-products expansion `Q_{k+1} = 1 + ∑_{j=0}^k ∏_{r=0}^j η_{k-r}`. -/
theorem zhangHagerQ_eq_one_add_sum_prod (η : ℕ → ℝ) (k : ℕ) :
    zhangHagerQ η (k + 1) =
      1 + ∑ j ∈ Finset.range (k + 1), ∏ r ∈ Finset.range (j + 1), η (k - r) := by
  induction k with
  | zero => simp [zhangHagerQ]; ring
  | succ k ih =>
    rw [zhangHagerQ_succ, ih, Finset.sum_range_succ' _ (k + 1)]
    have hprod : ∀ j ∈ Finset.range (k + 1), ∏ r ∈ Finset.range (j + 2), η (k + 1 - r) =
        η (k + 1) * ∏ r ∈ Finset.range (j + 1), η (k - r) := fun j _ ↦ by
      rw [Finset.prod_range_succ' _ (j + 1), Nat.sub_zero, mul_comm _ (η (k + 1))]
      congr 1; exact Finset.prod_congr rfl fun r _ ↦ by rw [Nat.succ_sub_succ]
    rw [show ∏ r ∈ Finset.range 1, η (k + 1 - r) = η (k + 1) by simp,
      Finset.sum_congr rfl hprod, ← Finset.mul_sum]; ring

/-- Upper bound `zhangHagerQ η k ≤ 1 / (1 - η_max)` when `η_k ∈ [η_min, η_max] ⊂ [0, 1)`. -/
theorem zhangHagerQ_le {η : ℕ → ℝ} {ηMin ηMax : ℝ} (hηMin : 0 ≤ ηMin) (hη_le : ηMin ≤ ηMax)
    (hηMax : ηMax < 1) (hη : ∀ k, ηMin ≤ η k ∧ η k ≤ ηMax) (k : ℕ) :
    zhangHagerQ η k ≤ 1 / (1 - ηMax) := by
  have h1η_pos : 0 < 1 - ηMax := sub_pos.mpr hηMax
  induction k with
  | zero => rw [zhangHagerQ_zero, le_div_iff₀ h1η_pos, one_mul]; linarith [hηMin.trans hη_le]
  | succ k ih =>
    rw [zhangHagerQ_succ]
    have hmul := mul_le_mul (hη k).2 ih
      (zhangHagerQ_pos (fun r ↦ hηMin.trans (hη r).1) k).le (hηMin.trans hη_le)
    have heq : ηMax * (1 / (1 - ηMax)) + 1 = 1 / (1 - ηMax) := by field_simp [h1η_pos.ne']; ring
    linarith

/-- Uniform bounds `1 - η_max ≤ zhangHagerDelta η k ≤ 1` with `δ_min = 1 - η_max > 0`. -/
theorem zhangHagerDelta_bounds {η : ℕ → ℝ} {ηMin ηMax : ℝ} (hηMin : 0 ≤ ηMin)
    (hη_le : ηMin ≤ ηMax) (hηMax : ηMax < 1) (hη : ∀ k, ηMin ≤ η k ∧ η k ≤ ηMax) (k : ℕ) :
    1 - ηMax ≤ zhangHagerDelta η k ∧ zhangHagerDelta η k ≤ 1 := by
  have hQ1 := zhangHagerQ_ge_one (fun r ↦ hηMin.trans (hη r).1) k
  have hQ_pos : 0 < zhangHagerQ η k := lt_of_lt_of_le one_pos hQ1
  have hQ_le := (le_div_iff₀ (sub_pos.mpr hηMax)).mp (zhangHagerQ_le hηMin hη_le hηMax hη k)
  exact ⟨(le_div_iff₀ hQ_pos).mpr (by linarith), (div_le_one hQ_pos).mpr hQ1⟩

variable [NeZero m] {Ω : Set (EuclideanSpace ℝ (Fin n))}
  {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
  {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {d : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {c₁ c₂ β ρ : ℝ}

/-- Convex-combination identity and Zhang–Hager recurrence for `C_k = F(x_k) + ν_k`. -/
theorem UniversalNonmonotoneState.zhangHager_affine_identity
    (S : UniversalNonmonotoneState Ω f g d c₁ c₂ β ρ) {η : ℕ → ℝ} (hη_nn : ∀ k, 0 ≤ η k)
    (hnu_succ : ∀ k i, S.nu (k + 1) i =
      (1 - zhangHagerDelta η (k + 1)) * (f i (S.x k) + S.nu k i - f i (S.x (k + 1))))
    (k : ℕ) (i : Fin m) :
    f i (S.x (k + 1)) + S.nu (k + 1) i = (1 - zhangHagerDelta η (k + 1)) * (f i (S.x k) +
      S.nu k i) + zhangHagerDelta η (k + 1) * f i (S.x (k + 1)) ∧
    zhangHagerC f S.x S.nu (k + 1) i = (η k * zhangHagerQ η k * zhangHagerC f S.x S.nu k i +
      f i (S.x (k + 1))) / zhangHagerQ η (k + 1) := by
  refine ⟨by rw [hnu_succ k i]; ring, ?_⟩
  have hden : η k * zhangHagerQ η k + 1 ≠ 0 := by
    simpa only [zhangHagerQ_succ] using (zhangHagerQ_pos hη_nn (k + 1)).ne'
  dsimp only [zhangHagerC]; rw [hnu_succ k i, zhangHagerDelta_def, zhangHagerQ_succ]
  field_simp [hden]; ring

/-- Equivalence between the relaxed Armijo condition and the Zhang–Hager reference inequality. -/
theorem UniversalNonmonotoneState.zhangHager_armijo_iff
    (S : UniversalNonmonotoneState Ω f g d c₁ c₂ β ρ)
    (y : EuclideanSpace ℝ (Fin n)) (α : ℝ) (k : ℕ) (i : Fin m) :
    f i y ≤ f i (S.x k) + ρ * α * ⟪g i (S.x k), d (S.x k)⟫_ℝ + S.nu k i ↔
      f i y ≤ zhangHagerC f S.x S.nu k i + ρ * α * ⟪g i (S.x k), d (S.x k)⟫_ℝ := by
  rw [zhangHagerC_def]; constructor <;> intro h <;> linarith

/-- General `O(ε ^ (-(1 + 1 / θ_min)))` complexity bound for the Zhang–Hager parameterization
`δ_k = 1 / Q_k` with `η_k ∈ [η_min, η_max] ⊂ [0, 1)`. -/
theorem UniversalNonmonotoneState.zhangHager_steps_bound
    (S : UniversalNonmonotoneState Ω f g d c₁ c₂ β ρ) {θ H fStar : Fin m → ℝ}
    (hA1 : AssumptionA1 Ω f g θ H) (hA2 : AssumptionA2 Ω f fStar) {η : ℕ → ℝ} {ηMin ηMax : ℝ}
    (hηMin : 0 ≤ ηMin) (hη_le : ηMin ≤ ηMax) (hηMax : ηMax < 1) (hη : ∀ k, ηMin ≤ η k ∧ η k ≤ ηMax)
    (hnu0 : ∀ i, S.nu 0 i = 0) (hnu_succ : ∀ k i, S.nu (k + 1) i =
      (1 - zhangHagerDelta η (k + 1)) * (f i (S.x k) + S.nu k i - f i (S.x (k + 1))))
    {T : ℕ} {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    (hgrad : ∀ k < T, ε < ‖constrainedSteepestDir Ω g (S.x k)‖) :
    (T : ℝ) ≤ (Finset.univ.inf' Finset.univ_nonempty fun i ↦ max (ηMax / (1 - ηMax)) 1 *
      (2 * (f i (S.x 0) - fStar i) / kappa2 θ H c₁ c₂ β ρ)) * ε ^ (-(1 + 1 / thetaMin θ)) := by
  simpa only [show (1 - (1 - ηMax)) / (1 - ηMax) = ηMax / (1 - ηMax) by ring] using
    S.nonmonotone_steps_bound_of_rec hA1 hA2 (sub_pos.mpr hηMax)
      (zhangHagerDelta_bounds hηMin hη_le hηMax hη) hnu0 hnu_succ hε₀ hε₁ hgrad

/-- Existence of an `ε`-approximate Pareto critical iterate within the Zhang–Hager
`O(ε ^ (-(1 + 1 / θ_min)))` complexity budget. -/
theorem UniversalNonmonotoneState.zhangHager_exists_eps_critical
    (S : UniversalNonmonotoneState Ω f g d c₁ c₂ β ρ) {θ H fStar : Fin m → ℝ}
    (hA1 : AssumptionA1 Ω f g θ H) (hA2 : AssumptionA2 Ω f fStar) {η : ℕ → ℝ} {ηMin ηMax : ℝ}
    (hηMin : 0 ≤ ηMin) (hη_le : ηMin ≤ ηMax) (hηMax : ηMax < 1) (hη : ∀ k, ηMin ≤ η k ∧ η k ≤ ηMax)
    (hnu0 : ∀ i, S.nu 0 i = 0) (hnu_succ : ∀ k i, S.nu (k + 1) i =
      (1 - zhangHagerDelta η (k + 1)) * (f i (S.x k) + S.nu k i - f i (S.x (k + 1))))
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    ∃ k : ℕ, (k : ℝ) ≤ (Finset.univ.inf' Finset.univ_nonempty fun i ↦ max (ηMax / (1 - ηMax)) 1 *
      (2 * (f i (S.x 0) - fStar i) / kappa2 θ H c₁ c₂ β ρ)) * ε ^ (-(1 + 1 / thetaMin θ)) ∧
      IsEpsParetoCritical Ω g ε (S.x k) := by
  simpa only [show (1 - (1 - ηMax)) / (1 - ηMax) = ηMax / (1 - ηMax) by ring] using
    S.nonmonotone_exists_eps_critical_of_rec hA1 hA2 (sub_pos.mpr hηMax)
      (zhangHagerDelta_bounds hηMin hη_le hηMax hη) hnu0 hnu_succ hε₀ hε₁

/-- When `m_k = 0` and `ν_cand k ℓ = S.nu k`, the Armijo and backtracking minimality conditions
reduce to the Fazzio–Schuverdt criterion with reference values `zhangHagerC`. -/
theorem UniversalNonmonotoneState.fazzioSchuverdt_armijo_minimal
    (S : UniversalNonmonotoneState Ω f g d c₁ c₂ β ρ)
    (hm : ∀ k, S.m_k k = 0) (hν_const : ∀ k ℓ i, S.ν_cand k ℓ i = S.nu k i) (k : ℕ) :
    (∀ i, f i (S.x k + β ^ (S.ℓ_step k) • d (S.x k)) ≤
      zhangHagerC f S.x S.nu k i + ρ * β ^ (S.ℓ_step k) * ⟪g i (S.x k), d (S.x k)⟫_ℝ) ∧
    (∀ ℓ < S.ℓ_step k, ¬ ∀ i, f i (S.x k + β ^ ℓ • d (S.x k)) ≤
      zhangHagerC f S.x S.nu k i + ρ * β ^ ℓ * ⟪g i (S.x k), d (S.x k)⟫_ℝ) := by
  refine ⟨fun i ↦ (S.zhangHager_armijo_iff _ (β ^ (S.ℓ_step k)) k i).mp (S.h_armijo k i),
    fun ℓ hℓ hall ↦ S.h_minimal_ℓ k ℓ hℓ ⟨by rw [hm k]; exact Nat.zero_le _, fun i ↦ ?_⟩⟩
  rw [hν_const k ℓ i]; exact (S.zhangHager_armijo_iff _ (β ^ ℓ) k i).mpr (hall i)

private noncomputable def buildFazzioSchuverdtState (hΩ_ne : Ω.Nonempty) (hΩ_closed : IsClosed Ω)
    (hΩ_conv : Convex ℝ Ω) (hdir : SearchDirectionConds Ω g d c₁ c₂) (hβ_pos : 0 < β)
    (hβ_lt : β < 1) (hρ_pos : 0 < ρ) (hρ_lt : ρ < 1) {x : ℕ → EuclideanSpace ℝ (Fin n)}
    (hx₀ : x 0 ∈ Ω) {ℓ_step : ℕ → ℕ} (hx_succ : ∀ k, x (k + 1) = x k + β ^ (ℓ_step k) • d (x k))
    (η : ℕ → ℝ) {ηMin ηMax : ℝ} (hηMin : 0 ≤ ηMin) (hη_le : ηMin ≤ ηMax) (hηMax : ηMax < 1)
    (hη : ∀ k, ηMin ≤ η k ∧ η k ≤ ηMax) (harm : ∀ k i, f i (x k + β ^ (ℓ_step k) • d (x k)) ≤
      zhangHagerC f x (nonmonotoneNu f x (zhangHagerDelta η)) k i +
        ρ * β ^ (ℓ_step k) * ⟪g i (x k), d (x k)⟫_ℝ) (hmin : ∀ k, ∀ ℓ < ℓ_step k, ¬ ∀ i,
      f i (x k + β ^ ℓ • d (x k)) ≤ zhangHagerC f x (nonmonotoneNu f x (zhangHagerDelta η)) k i +
        ρ * β ^ ℓ * ⟪g i (x k), d (x k)⟫_ℝ) : UniversalNonmonotoneState Ω f g d c₁ c₂ β ρ :=
  have hx_mem : ∀ k, x k ∈ Ω := fun k ↦ Nat.rec hx₀ (fun k ih ↦ by
    rw [hx_succ k]
    exact (by module : (1 - β ^ (ℓ_step k)) • x k + β ^ (ℓ_step k) • (x k + d (x k)) =
        x k + β ^ (ℓ_step k) • d (x k)) ▸ hΩ_conv ih (hdir.mem (x k) ih)
      (sub_nonneg.mpr (pow_le_one₀ hβ_pos.le hβ_lt.le)) (pow_pos hβ_pos _).le
      (sub_add_cancel 1 _)) k
  { hΩ_ne, hΩ_closed, hΩ_conv, hdir, hβ_pos, hβ_lt, hρ_pos, hρ_lt, x, hx₀, m_k := fun _ ↦ 0,
    hm_k := fun _ ↦ Nat.zero_le m, ν_cand := fun k _ ↦ nonmonotoneNu f x (zhangHagerDelta η) k,
    hν_cand_nonneg := fun k _ i ↦ nonmonotoneNu_nonneg hdir hρ_pos hx_mem
      (fun r ↦ (pow_pos hβ_pos _).le) (fun r ↦ (zhangHagerDelta_bounds hηMin hη_le hηMax hη r).2)
      (fun r j ↦ by rw [hx_succ r]; have h := harm r j; rw [zhangHagerC_def] at h; linarith) k i,
    ℓ_step, hcard := fun _ ↦ Nat.zero_le _, hx_succ,
    h_armijo := fun k i ↦ by have h := harm k i; rw [zhangHagerC_def] at h; linarith,
    h_minimal_ℓ := fun k ℓ hℓ ⟨_, hall⟩ ↦
      hmin k ℓ hℓ fun i ↦ by rw [zhangHagerC_def]; linarith [hall i] }

/-- Worst-case `O(ε ^ (-(1 + 1 / θ_min)))` iteration complexity bound for the Fazzio–Schuverdt
nonmonotone projected gradient method (`m_k = 0`, Zhang–Hager reference values `C_k`). -/
theorem fazzioSchuverdt_steps_bound (hΩ_ne : Ω.Nonempty) (hΩ_closed : IsClosed Ω)
    (hΩ_conv : Convex ℝ Ω) (hdir : SearchDirectionConds Ω g d c₁ c₂) (hβ_pos : 0 < β)
    (hβ_lt : β < 1) (hρ_pos : 0 < ρ) (hρ_lt : ρ < 1) {x : ℕ → EuclideanSpace ℝ (Fin n)}
    (hx₀ : x 0 ∈ Ω) {ℓ_step : ℕ → ℕ} (hx_succ : ∀ k, x (k + 1) = x k + β ^ (ℓ_step k) • d (x k))
    {η : ℕ → ℝ} {ηMin ηMax : ℝ} (hηMin : 0 ≤ ηMin) (hη_le : ηMin ≤ ηMax) (hηMax : ηMax < 1)
    (hη : ∀ k, ηMin ≤ η k ∧ η k ≤ ηMax) (harm : ∀ k i, f i (x k + β ^ (ℓ_step k) • d (x k)) ≤
      zhangHagerC f x (nonmonotoneNu f x (zhangHagerDelta η)) k i +
        ρ * β ^ (ℓ_step k) * ⟪g i (x k), d (x k)⟫_ℝ) (hmin : ∀ k, ∀ ℓ < ℓ_step k, ¬ ∀ i,
      f i (x k + β ^ ℓ • d (x k)) ≤ zhangHagerC f x (nonmonotoneNu f x (zhangHagerDelta η)) k i +
        ρ * β ^ ℓ * ⟪g i (x k), d (x k)⟫_ℝ) {θ H fStar : Fin m → ℝ}
    (hA1 : AssumptionA1 Ω f g θ H) (hA2 : AssumptionA2 Ω f fStar) {T : ℕ} {ε : ℝ}
    (hε₀ : 0 < ε) (hε₁ : ε < 1) (hgrad : ∀ k < T, ε < ‖constrainedSteepestDir Ω g (x k)‖) :
    (T : ℝ) ≤ (Finset.univ.inf' Finset.univ_nonempty fun i ↦ max (ηMax / (1 - ηMax)) 1 *
      (2 * (f i (x 0) - fStar i) / kappa2 θ H c₁ c₂ β ρ)) * ε ^ (-(1 + 1 / thetaMin θ)) :=
  (buildFazzioSchuverdtState hΩ_ne hΩ_closed hΩ_conv hdir hβ_pos hβ_lt hρ_pos hρ_lt hx₀ hx_succ η
    hηMin hη_le hηMax hη harm hmin).zhangHager_steps_bound hA1 hA2 hηMin hη_le hηMax hη
    (fun i ↦ nonmonotoneNu_zero f x (zhangHagerDelta η) i)
    (fun k i ↦ nonmonotoneNu_succ f x (zhangHagerDelta η) k i) hε₀ hε₁ hgrad

/-- Existence of an `ε`-approximate Pareto critical iterate within the
`O(ε ^ (-(1 + 1 / θ_min)))` budget for the Fazzio–Schuverdt projected gradient method. -/
theorem fazzioSchuverdt_exists_eps_critical (hΩ_ne : Ω.Nonempty) (hΩ_closed : IsClosed Ω)
    (hΩ_conv : Convex ℝ Ω) (hdir : SearchDirectionConds Ω g d c₁ c₂) (hβ_pos : 0 < β)
    (hβ_lt : β < 1) (hρ_pos : 0 < ρ) (hρ_lt : ρ < 1) {x : ℕ → EuclideanSpace ℝ (Fin n)}
    (hx₀ : x 0 ∈ Ω) {ℓ_step : ℕ → ℕ} (hx_succ : ∀ k, x (k + 1) = x k + β ^ (ℓ_step k) • d (x k))
    {η : ℕ → ℝ} {ηMin ηMax : ℝ} (hηMin : 0 ≤ ηMin) (hη_le : ηMin ≤ ηMax) (hηMax : ηMax < 1)
    (hη : ∀ k, ηMin ≤ η k ∧ η k ≤ ηMax) (harm : ∀ k i, f i (x k + β ^ (ℓ_step k) • d (x k)) ≤
      zhangHagerC f x (nonmonotoneNu f x (zhangHagerDelta η)) k i +
        ρ * β ^ (ℓ_step k) * ⟪g i (x k), d (x k)⟫_ℝ) (hmin : ∀ k, ∀ ℓ < ℓ_step k, ¬ ∀ i,
      f i (x k + β ^ ℓ • d (x k)) ≤ zhangHagerC f x (nonmonotoneNu f x (zhangHagerDelta η)) k i +
        ρ * β ^ ℓ * ⟪g i (x k), d (x k)⟫_ℝ) {θ H fStar : Fin m → ℝ}
    (hA1 : AssumptionA1 Ω f g θ H) (hA2 : AssumptionA2 Ω f fStar) {ε : ℝ} (hε₀ : 0 < ε)
    (hε₁ : ε < 1) :
    ∃ k : ℕ, (k : ℝ) ≤ (Finset.univ.inf' Finset.univ_nonempty fun i ↦ max (ηMax / (1 - ηMax)) 1 *
      (2 * (f i (x 0) - fStar i) / kappa2 θ H c₁ c₂ β ρ)) * ε ^ (-(1 + 1 / thetaMin θ)) ∧
      IsEpsParetoCritical Ω g ε (x k) :=
  (buildFazzioSchuverdtState hΩ_ne hΩ_closed hΩ_conv hdir hβ_pos hβ_lt hρ_pos hρ_lt hx₀ hx_succ η
    hηMin hη_le hηMax hη harm hmin).zhangHager_exists_eps_critical hA1 hA2 hηMin hη_le hηMax hη
    (fun i ↦ nonmonotoneNu_zero f x (zhangHagerDelta η) i)
    (fun k i ↦ nonmonotoneNu_succ f x (zhangHagerDelta η) k i) hε₀ hε₁

/-- Worst-case `O(ε ^ (-(1 + 1 / θ_min)))` iteration complexity bound for the unconstrained
(`Ω = Set.univ`) hybrid Zhang–Hager variant of Mita, Fukuda, and Yamashita. -/
theorem UniversalNonmonotoneState.mitaFukudaYamashita_steps_bound
    (S : UniversalNonmonotoneState (Set.univ : Set (EuclideanSpace ℝ (Fin n))) f g d c₁ c₂ β ρ)
    {θ H fStar : Fin m → ℝ}
    (hA1 : AssumptionA1 (Set.univ : Set (EuclideanSpace ℝ (Fin n))) f g θ H)
    (hA2 : AssumptionA2 (Set.univ : Set (EuclideanSpace ℝ (Fin n))) f fStar)
    {η : ℕ → ℝ} {ηMin ηMax : ℝ} (hηMin : 0 ≤ ηMin) (hη_le : ηMin ≤ ηMax) (hηMax : ηMax < 1)
    (hη : ∀ k, ηMin ≤ η k ∧ η k ≤ ηMax) (hnu0 : ∀ i, S.nu 0 i = 0) (hnu_succ : ∀ k i,
      S.nu (k + 1) i =
        (1 - zhangHagerDelta η (k + 1)) * (f i (S.x k) + S.nu k i - f i (S.x (k + 1))))
    {T : ℕ} {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    (hgrad : ∀ k < T, ε < ‖Multiobjective.steepestDescentDir (fun i ↦ g i (S.x k))‖) :
    (T : ℝ) ≤ (Finset.univ.inf' Finset.univ_nonempty fun i ↦ max (ηMax / (1 - ηMax)) 1 *
      (2 * (f i (S.x 0) - fStar i) / kappa2 θ H c₁ c₂ β ρ)) * ε ^ (-(1 + 1 / thetaMin θ)) :=
  S.zhangHager_steps_bound hA1 hA2 hηMin hη_le hηMax hη hnu0 hnu_succ hε₀ hε₁ fun k hk ↦ by
    rw [constrainedSteepestDir_univ_eq]; exact hgrad k hk

/-- Existence of an `ε`-approximate Pareto critical iterate within the
`O(ε ^ (-(1 + 1 / θ_min)))` budget for the unconstrained hybrid Zhang–Hager variant of Mita,
Fukuda, and Yamashita. -/
theorem UniversalNonmonotoneState.mitaFukudaYamashita_exists_eps_critical
    (S : UniversalNonmonotoneState (Set.univ : Set (EuclideanSpace ℝ (Fin n))) f g d c₁ c₂ β ρ)
    {θ H fStar : Fin m → ℝ}
    (hA1 : AssumptionA1 (Set.univ : Set (EuclideanSpace ℝ (Fin n))) f g θ H)
    (hA2 : AssumptionA2 (Set.univ : Set (EuclideanSpace ℝ (Fin n))) f fStar)
    {η : ℕ → ℝ} {ηMin ηMax : ℝ} (hηMin : 0 ≤ ηMin) (hη_le : ηMin ≤ ηMax) (hηMax : ηMax < 1)
    (hη : ∀ k, ηMin ≤ η k ∧ η k ≤ ηMax) (hnu0 : ∀ i, S.nu 0 i = 0) (hnu_succ : ∀ k i,
      S.nu (k + 1) i =
        (1 - zhangHagerDelta η (k + 1)) * (f i (S.x k) + S.nu k i - f i (S.x (k + 1))))
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    ∃ k : ℕ, (k : ℝ) ≤ (Finset.univ.inf' Finset.univ_nonempty fun i ↦ max (ηMax / (1 - ηMax)) 1 *
      (2 * (f i (S.x 0) - fStar i) / kappa2 θ H c₁ c₂ β ρ)) * ε ^ (-(1 + 1 / thetaMin θ)) ∧
      ‖Multiobjective.steepestDescentDir (fun i ↦ g i (S.x k))‖ ≤ ε := by
  obtain ⟨k, hk_le, hcrit⟩ :=
    S.zhangHager_exists_eps_critical hA1 hA2 hηMin hη_le hηMax hη hnu0 hnu_succ hε₀ hε₁
  exact ⟨k, hk_le, by simpa only [constrainedSteepestDir_univ_eq] using hcrit.norm_le⟩

end ZhangHagerSpecialization

/-! ### Grippo nonmonotone term -/

section GrippoTerm

variable {n m : ℕ}

/-- Nonmonotone slack term `max_{0 ≤ j ≤ min k M} f_i(x_{k-j}) - f_i(x_k)` with window `M`. -/
def grippoNu (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (M k : ℕ) (i : Fin m) : ℝ :=
  ((Finset.range (min k M + 1)).sup' (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero _))
    fun j ↦ f i (x (k - j))) - f i (x k)

/-- Definitional equality for `grippoNu`. -/
theorem grippoNu_def (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (x : ℕ → EuclideanSpace ℝ (Fin n))
    (M k : ℕ) (i : Fin m) : grippoNu f x M k i = ((Finset.range (min k M + 1)).sup'
      (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero _)) fun j ↦ f i (x (k - j))) -
      f i (x k) := rfl

/-- Nonnegativity `0 ≤ grippoNu f x M k i`. -/
theorem grippoNu_nonneg (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (M k : ℕ) (i : Fin m) : 0 ≤ grippoNu f x M k i := by
  rw [grippoNu_def, sub_nonneg]
  simpa only [Nat.sub_zero] using Finset.le_sup' (fun j ↦ f i (x (k - j)))
    (Finset.mem_range.mpr (Nat.succ_pos _))

/-- With window size `M = 0`, the Grippo term vanishes identically. -/
@[simp, grind =] theorem grippoNu_zero_window (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (k : ℕ) (i : Fin m) : grippoNu f x 0 k i = 0 := by
  simp [grippoNu]

/-- At the initial iterate `k = 0`, the Grippo term vanishes. -/
@[simp, grind =] theorem grippoNu_zero_step (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (M : ℕ) (i : Fin m) : grippoNu f x M 0 i = 0 := by
  simp [grippoNu]

/-- Equivalence between the relaxed Armijo condition with `grippoNu` and the max-window
Armijo condition. -/
theorem grippoNu_armijo_iff (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n))
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (d y : EuclideanSpace ℝ (Fin n)) (ρ α : ℝ) (M k : ℕ) (i : Fin m) :
    f i y ≤ f i (x k) + ρ * α * ⟪g i (x k), d⟫_ℝ + grippoNu f x M k i ↔
      f i y ≤ ((Finset.range (min k M + 1)).sup' (Finset.nonempty_range_iff.mpr
        (Nat.succ_ne_zero _)) fun j ↦ f i (x (k - j))) + ρ * α * ⟪g i (x k), d⟫_ℝ := by
  rw [grippoNu_def]; constructor <;> intro h <;> linarith

end GrippoTerm

/-! ### Non-degenerate `n = 2, m = 2` Zhang–Hager nonmonotone witness -/

section Witnesses

private lemma inner_eucl2_pc (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp only [star_trivial, mul_comm]

private lemma norm_sq_eucl2_pc (u : EuclideanSpace ℝ (Fin 2)) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eucl2_pc]; ring

private lemma toLp2_zero (a b : ℝ) : (WithLp.toLp 2 ![a, b]) 0 = a := rfl
private lemma toLp2_one (a b : ℝ) : (WithLp.toLp 2 ![a, b]) 1 = b := rfl

/-- Non-degenerate `n = 2, m = 2` Zhang–Hager nonmonotone trajectory witness on the quadrant
`Ω = {x | 0 ≤ x 0 ∧ 0 ≤ x 1}` with coupled quadratic objectives, `η_k = 1 / 2` (`Q_0 = 1`,
`Q_1 = 3 / 2`), `S.nu 1 i > 0`, `1 ≤ ‖s(S.x 0)‖`, and joint partial-sum and complexity bounds. -/
theorem zhangHager_nonmonotone_trajectory_witness :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := {x | 0 ≤ x 0 ∧ 0 ≤ x 1}
    let f : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := fun i x ↦
      if i = 0 then (x 0 - 1) ^ 2 + x 1 ^ 2 else x 0 ^ 2 + (x 1 - 1) ^ 2
    let g : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun i x ↦
      if i = 0 then WithLp.toLp 2 ![2 * (x 0 - 1), 2 * x 1]
      else WithLp.toLp 2 ![2 * x 0, 2 * (x 1 - 1)]
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 2]
    let η : ℕ → ℝ := fun _ ↦ (1 / 2 : ℝ)
    let δSeq : ℕ → ℝ := zhangHagerDelta η
    zhangHagerQ η 0 = 1 ∧ zhangHagerQ η 1 = (3 / 2 : ℝ) ∧
    AssumptionA1 Ω f g (fun (_ : Fin 2) ↦ 1) (fun (_ : Fin 2) ↦ 2) ∧
    AssumptionA2 Ω f (fun (_ : Fin 2) ↦ 0) ∧
    ∃ S : UniversalNonmonotoneState Ω f g (constrainedSteepestDir Ω g) 1 1 (1 / 2) (1 / 2),
      S.x 0 = x₀ ∧ (∀ i, S.nu 0 i = 0) ∧
      (∀ k i, S.nu (k + 1) i =
        (1 - δSeq (k + 1)) * (f i (S.x k) + S.nu k i - f i (S.x (k + 1)))) ∧
      (∀ i, 0 < S.nu 1 i) ∧ 1 ≤ ‖constrainedSteepestDir Ω g (S.x 0)‖ ∧
      (∀ N i, ∑ k ∈ Finset.range N, S.nu k i ≤ f i x₀) ∧
      (∀ {T : ℕ} {ε : ℝ}, 0 < ε → ε < 1 →
        (∀ k < T, ε < ‖constrainedSteepestDir Ω g (S.x k)‖) →
        (T : ℝ) ≤ (Finset.univ.inf' Finset.univ_nonempty fun i ↦
          max ((1 - (1 / 2 : ℝ)) / (1 / 2 : ℝ)) 1 * (2 * (f i (S.x 0) - 0) /
            kappa2 (fun (_ : Fin 2) ↦ 1) (fun (_ : Fin 2) ↦ 2) 1 1 (1 / 2) (1 / 2))) *
          ε ^ (-(1 + 1 / thetaMin (fun (_ : Fin 2) ↦ (1 : ℝ))))) := by
  intro Ω f g x₀ η δSeq
  have hx₀_mem : x₀ ∈ Ω := by simp [Ω, x₀]
  have hΩ_ne : Ω.Nonempty := ⟨x₀, hx₀_mem⟩
  have hΩ_closed : IsClosed Ω :=
    (isClosed_le continuous_const (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0)).inter
      (isClosed_le continuous_const (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1))
  have hΩ_conv : Convex ℝ Ω := fun x hx y hy a b ha hb _ ↦
    ⟨add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1),
      add_nonneg (mul_nonneg ha hx.2) (mul_nonneg hb hy.2)⟩
  have hA1 : AssumptionA1 Ω f g (fun _ ↦ 1) (fun _ ↦ 2) := by
    refine ⟨fun _ ↦ one_pos, fun _ ↦ le_rfl, fun _ ↦ two_pos, fun i x _ ↦ ?_, fun i x _ y _ ↦ ?_⟩
    · rw [hasFDerivAt_iff_tendsto]
      have hsub : ∀ y : EuclideanSpace ℝ (Fin 2), f i y - f i x - ⟪g i x, y - x⟫_ℝ =
          ‖y - x‖ ^ 2 := fun y ↦ by
        rw [inner_eucl2_pc, norm_sq_eucl2_pc]; dsimp only [f, g]; split_ifs <;>
          (rw [toLp2_zero, toLp2_one]; simp only [PiLp.sub_apply]; ring)
      refine Tendsto.congr' (Eventually.of_forall fun y ↦ ?_)
        (by simpa only [sub_self, norm_zero] using (continuous_sub_right x).norm.tendsto x)
      by_cases hy : y = x
      · subst hy; simp [sub_self]
      · have hne : ‖y - x‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hy)
        have hsub' : ‖f i y - f i x - (innerSL ℝ (g i x)) (y - x)‖ = ‖y - x‖ ^ 2 := by
          rw [innerSL_apply_apply, hsub y, Real.norm_of_nonneg (sq_nonneg _)]
        change ‖y - x‖ = ‖y - x‖⁻¹ * ‖f i y - f i x - (innerSL ℝ (g i x)) (y - x)‖
        rw [hsub', sq, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
    · rw [Real.rpow_one, norm_sub_rev y x]
      refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (by norm_num) (norm_nonneg _)) ?_
      rw [norm_sq_eucl2_pc]
      have hxy : (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 = ‖x - y‖ ^ 2 := by
        simpa only [PiLp.sub_apply] using (norm_sq_eucl2_pc (x - y)).symm
      dsimp only [g]; split_ifs <;>
        · simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; nlinarith [hxy]
  have hA2 : AssumptionA2 Ω f (fun _ ↦ 0) := fun i x _ ↦ by
    fin_cases i <;> simp only [f] <;> positivity
  have hQ0 : zhangHagerQ η 0 = 1 := rfl
  have hQ1 : zhangHagerQ η 1 = (3 / 2 : ℝ) := by
    rw [zhangHagerQ_succ, zhangHagerQ_zero]; dsimp only [η]; norm_num
  have hδ_bounds : ∀ k, (1 / 2 : ℝ) ≤ δSeq k ∧ δSeq k ≤ 1 := fun k ↦ by
    simpa only [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] using zhangHagerDelta_bounds
      (η := η) (ηMin := 1 / 2) (ηMax := 1 / 2) (by norm_num) le_rfl (by norm_num)
      (fun _ ↦ ⟨le_rfl, le_rfl⟩) k
  have hdir := SearchDirectionConds.steepest hΩ_ne hΩ_closed hΩ_conv g
  let d := constrainedSteepestDir Ω g; classical
  have hex_step : ∀ (x : EuclideanSpace ℝ (Fin 2)) (_ : x ∈ Ω) (v : Fin 2 → ℝ)
      (_ : ∀ i, 0 ≤ v i), ∃ ℓ : ℕ, ∀ i : Fin 2, f i (x + (1 / 2 : ℝ) ^ ℓ • d x) ≤
        f i x + (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ ℓ * ⟪g i x, d x⟫_ℝ + v i := fun x hx v hv ↦ by
    by_cases hs : d x = 0
    · exact ⟨0, fun i ↦ by simp [hs, hv i]⟩
    · obtain ⟨ℓ, hℓ⟩ := exists_armijo_step_index (β := (1 / 2 : ℝ)) (ρ := (1 / 2 : ℝ))
        hA1 hdir (by norm_num) (by norm_num) (by norm_num) hx hs
      exact ⟨ℓ, fun i ↦ (hℓ i).trans (le_add_of_nonneg_right (hv i))⟩
  let St := { x : EuclideanSpace ℝ (Fin 2) // x ∈ Ω } × { v : Fin 2 → ℝ // ∀ i, 0 ≤ v i }
  let stepIdx : St → ℕ := fun st ↦ Nat.find (hex_step st.1.1 st.1.2 st.2.1 st.2.2)
  let stepFn : ℕ → St → St := fun k st ↦
    let ℓ := stepIdx st; let xNext := st.1.1 + (1 / 2 : ℝ) ^ ℓ • d st.1.1
    have hxNext : xNext ∈ Ω := (by dsimp only [xNext]; module :
        (1 - (1 / 2 : ℝ) ^ ℓ) • st.1.1 + (1 / 2 : ℝ) ^ ℓ • (st.1.1 + d st.1.1) = xNext) ▸
      hΩ_conv st.1.2 (hdir.mem st.1.1 st.1.2) (sub_nonneg.mpr (pow_le_one₀ (by positivity)
        (by norm_num))) (by positivity) (sub_add_cancel _ _)
    have hvNext : ∀ i, 0 ≤ (1 - δSeq (k + 1)) * (f i st.1.1 + st.2.1 i - f i xNext) := fun i ↦ by
      have hspec := Nat.find_spec (hex_step st.1.1 st.1.2 st.2.1 st.2.2) i
      have hdesc := (Finset.le_sup' (fun j ↦ ⟪g j st.1.1, d st.1.1⟫_ℝ)
        (Finset.mem_univ i)).trans (hdir.desc st.1.1 st.1.2)
      have hdesc_np : ⟪g i st.1.1, d st.1.1⟫_ℝ ≤ 0 := by nlinarith [sq_nonneg ‖d st.1.1‖]
      have hprod_np := mul_nonpos_of_nonneg_of_nonpos
        (by positivity : 0 ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ ℓ) hdesc_np
      exact mul_nonneg (sub_nonneg.mpr (hδ_bounds (k + 1)).2) (by linarith)
    ⟨⟨xNext, hxNext⟩, ⟨_, hvNext⟩⟩
  let traj : ℕ → St := Nat.rec ⟨⟨x₀, hx₀_mem⟩, ⟨0, fun _ ↦ le_rfl⟩⟩ stepFn
  let S : UniversalNonmonotoneState Ω f g d 1 1 (1 / 2) (1 / 2) :=
    { hΩ_ne, hΩ_closed, hΩ_conv, hdir, hβ_pos := by norm_num, hβ_lt := by norm_num,
      hρ_pos := by norm_num, hρ_lt := by norm_num, x := fun k ↦ (traj k).1.1, hx₀ := hx₀_mem,
      m_k := fun _ ↦ 0, hm_k := fun _ ↦ Nat.zero_le 2, ν_cand := fun k _ ↦ (traj k).2.1,
      hν_cand_nonneg := fun k _ i ↦ (traj k).2.2 i, ℓ_step := fun k ↦ stepIdx (traj k),
      hcard := fun _ ↦ Nat.zero_le _, hx_succ := fun _ ↦ rfl,
      h_armijo := fun k i ↦
        Nat.find_spec (hex_step (traj k).1.1 (traj k).1.2 (traj k).2.1 (traj k).2.2) i,
      h_minimal_ℓ := fun k ℓ hℓ ⟨_, hall⟩ ↦
        Nat.find_min (hex_step (traj k).1.1 (traj k).1.2 (traj k).2.1 (traj k).2.2) hℓ hall }
  have hS_nu0 : ∀ i, S.nu 0 i = 0 := fun _ ↦ rfl
  have hS_nu_succ : ∀ k i, S.nu (k + 1) i =
      (1 - δSeq (k + 1)) * (f i (S.x k) + S.nu k i - f i (S.x (k + 1))) := fun _ _ ↦ rfl
  have hs0_norm : 1 ≤ ‖d x₀‖ := by
    let y₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    have hinner_eval : ∀ i : Fin 2, ⟪g i x₀, y₁ - x₀⟫_ℝ = -6 := fun i ↦ by
      rw [inner_eucl2_pc]; dsimp only [g]; split_ifs <;>
        · simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, x₀, y₁]; norm_num
    have hsup : (Finset.univ.sup' Finset.univ_nonempty fun i : Fin 2 ↦ ⟪g i x₀, y₁ - x₀⟫_ℝ) = -6 :=
      le_antisymm (Finset.sup'_le _ _ fun i _ ↦ (hinner_eval i).le)
        ((hinner_eval 0).ge.trans (Finset.le_sup' (fun i : Fin 2 ↦ ⟪g i x₀, y₁ - x₀⟫_ℝ)
          (Finset.mem_univ (0 : Fin 2))))
    have hnorm : ‖y₁ - x₀‖ ^ 2 = 2 := by
      rw [norm_sq_eucl2_pc]; simp only [PiLp.sub_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, x₀, y₁]; norm_num
    have hmin_le := isMinOn_constrainedSteepestDir hΩ_ne hΩ_closed hΩ_conv g x₀
      (by simp [Ω, y₁] : x₀ + (y₁ - x₀) ∈ Ω)
    have hobj_y₁ : subproblemObj g x₀ (y₁ - x₀) = -5 := by
      rw [subproblemObj_apply, hsup, hnorm]; norm_num
    have hinner_le : ⟪g 0 x₀, d x₀⟫_ℝ ≤ -5 := ((Finset.le_sup' (fun i : Fin 2 ↦ ⟪g i x₀, d x₀⟫_ℝ)
      (Finset.mem_univ 0)).trans (by rw [subproblemObj_apply]; linarith [sq_nonneg ‖d x₀‖])).trans
      (hmin_le.trans hobj_y₁.le)
    have hg0_norm : ‖g 0 x₀‖ ≤ 5 := le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) (by
      have h0 : (g 0 x₀) 0 = 2 := by simp [g, x₀]; norm_num
      have h1 : (g 0 x₀) 1 = 4 := by simp [g, x₀]; norm_num
      rw [norm_sq_eucl2_pc, h0, h1]; norm_num)
    have hcs := abs_le.mp (abs_real_inner_le_norm (g 0 x₀) (d x₀)); nlinarith [norm_nonneg (d x₀)]
  have hnu1_pos : ∀ i : Fin 2, 0 < S.nu 1 i := fun i ↦ by
    have h1δ1_pos : 0 < 1 - δSeq 1 := by dsimp only [δSeq]; rw [zhangHagerDelta_def, hQ1]; norm_num
    exact (mul_pos (mul_pos (mul_pos (mul_pos one_pos h1δ1_pos) (by norm_num)) (S.alpha_pos 0))
      (by nlinarith : 0 < ‖d x₀‖ ^ 2)).trans_le
      (S.nu_succ_ge_of_rec (fun k ↦ (hδ_bounds k).2) hS_nu_succ 0 i)
  refine ⟨hQ0, hQ1, hA1, hA2, S, rfl, hS_nu0, hS_nu_succ, hnu1_pos, hs0_norm, fun N i ↦ ?_,
    fun {T ε} hε₀ hε₁ hgrad ↦ S.nonmonotone_steps_bound_of_rec hA1 hA2 (δMin := 1 / 2)
      (by norm_num) hδ_bounds hS_nu0 hS_nu_succ hε₀ hε₁ hgrad⟩
  simpa only [show S.x 0 = x₀ from rfl, show ((1 - (1 / 2 : ℝ)) / (1 / 2 : ℝ)) = 1 by norm_num,
    one_mul, sub_zero] using S.sum_nu_le_of_rec hA2 (δMin := 1 / 2) (by norm_num) hδ_bounds
    hS_nu0 hS_nu_succ N i

end Witnesses

end Papers.arxiv_2411_09466
