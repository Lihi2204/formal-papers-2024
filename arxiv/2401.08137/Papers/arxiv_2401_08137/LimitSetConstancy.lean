module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mengmeng Gao, Dun Zhou, "Dynamics of a
   class of time-period strongly 2-cooperative system: Integer-valued Lyapunov function and
   embedding property of limit sets", arXiv:2401.08137, https://arxiv.org/abs/2401.08137, DOI:
   https://doi.org/10.1016/j.jde.2025.01.004. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_08137.InvariantEmbedding
public import Papers.arxiv_2401_08137.LimitSetOrbitClosure
public import Papers.arxiv_2401_08137.NaturalSubsets

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Algebra.Order.Floor

/-!
# Limit-Set Sign-Variation Constancy

This module formalizes Proposition `\ref{prop3}` and Theorem `\ref{changzhixing-th}` from Section 4
of Gao–Zhou (`arXiv:2401.08137`, `main.tex` L876–881, L910–921, L1142–1285) under standard Lean
axioms, in both sign-parameterized (`simpleSign Δ`, `Δ ∈ {1, -1}`) and reduced negative cyclic
feedback (`Δ = -1`) forms, together with intrinsic cutoff-free limit-set formulations and a
4-dimensional oscillatory non-vacuity witness:

1. **Mutually `α`-recurrent limit-set constancy**
   (`prop4_5_alphaRecurrent_with`, `prop4_5_alphaRecurrent`):
   for distinct `x, y ∈ ω^P(x₀)` satisfying `x ∈ alphaLimit P x` and `y ∈ alphaLimit P y`, the
   difference trajectory `nonautFlow g 0 t x - nonautFlow g 0 t y` stays in
   `lambdaSetWith (simpleSign Δ)` with constant `sigmaWith (simpleSign Δ)` on all of `ℝ` (the
   proof holds for arbitrary `x₀` without requiring `x₀ ∉ ω^P(x₀)`).
2. **Unconditional limit-set sign-variation constancy**
   (`thm4_1_limitSet_constancy_with`, `thm4_1_limitSet_constancy`):
   for all distinct `x, y ∈ ω^P(x₀)`, combining the `x₀ ∈ ω^P(x₀)` orbit-closure branch with the
   `x₀ ∉ ω^P(x₀)` split into `α`-recurrent and non-`α`-recurrent pairs yields global membership in
   `lambdaSetWith (simpleSign Δ)` and constancy of `sigmaWith (simpleSign Δ)` on `ℝ`, with sharp
   range and parity bounds (`1 ≤ C ≤ tildeN n` odd when `Δ = -1`, even `C ≤ n` when `Δ = 1`).
3. **Intrinsic cutoff-free limit-set constancy**
   (`thm4_1_limitSet_constancy_intrinsic_with`, `thm4_1_limitSet_constancy_intrinsic`):
   stated directly in terms of `IsSimpleCyclicFeedbackField`, a forward solution `φ₀` on `[0, ∞)`
   with compact forward-orbit closure inside `Ω`, and distinct cluster points `x, y` of the
   stroboscopic sequence `m ↦ φ₀ (m * T)`.
4. **Intended-domain non-vacuity witness** (`exists_fin4_thm4_1_intrinsic_witness`):
   explicit 4-dimensional negative cyclic feedback system on a proper open ball `Ω ⊂ ℝ⁴` with a
   period-`2` stroboscopic limit set realizing distinct limit points.

## Source correspondence

Corresponds to `main.tex` (Section 4, L876–881, L910–921,
L1142–1285): `\label{prop3}` and `\label{changzhixing-th}`.
-/

public section

namespace Papers.arxiv_2401_08137

open Filter Function Metric Set Topology
open scoped NNReal

/-! ### Part 1: Discrete Recurrence Helpers and Five-Stage Finite Induction -/

section DiscreteInductionHelpers

private lemma infinite_visit_open_of_mem_discreteOmegaLimit {X : Type*} [TopologicalSpace X]
    {f : X → X} {x : X} (hx : x ∈ Dynamics.discreteOmegaLimit f x)
    {U : Set X} (hU : IsOpen U) (hxU : x ∈ U) (K : ℕ) :
    {m : ℕ | K ≤ m ∧ f^[m] x ∈ U}.Infinite := by
  refine Set.infinite_of_forall_exists_gt fun B ↦ ?_
  obtain ⟨m, hm_ge, hm_U⟩ := Filter.frequently_atTop.mp (mapClusterPt_iff_frequently.mp
    (Dynamics.mem_discreteOmegaLimit_iff_mapClusterPt.mp hx) U (hU.mem_nhds hxU)) (max K (B + 1))
  exact ⟨m, ⟨(le_max_left _ _).trans hm_ge, hm_U⟩,
    Nat.lt_of_succ_le ((le_max_right _ _).trans hm_ge)⟩

private lemma iterate_mem_discreteOmegaLimit {X : Type*} [TopologicalSpace X]
    {P : X ≃ₜ X} {z y : X} (hy : y ∈ Dynamics.discreteOmegaLimit ⇑P z) (m : ℕ) :
    (⇑P)^[m] y ∈ Dynamics.discreteOmegaLimit ⇑P z := by
  rw [← Dynamics.homeomorph_zpow_natCast_eq_iterate]
  exact zpow_mem_discreteOmegaLimit hy m

private lemma zpow_mem_alphaLimit {X : Type*} [TopologicalSpace X]
    {P : X ≃ₜ X} {w z : X} (hz : z ∈ alphaLimit P w) (m : ℤ) :
    (P ^ m) z ∈ alphaLimit P w := by
  have heq : (P ^ m) z = (P.symm ^ (-m)) z := by
    rw [Dynamics.homeomorph_symm_zpow_apply, neg_neg]
  rw [alphaLimit_def] at hz ⊢; rw [heq]
  exact zpow_mem_discreteOmegaLimit hz (-m)

private lemma iter_right_step_le {n : ℕ} [NeZero n] {δ : Fin n → ℝ}
    {P : (Fin n → ℝ) ≃ₜ (Fin n → ℝ)} {U : Set (Fin n → ℝ)} {N C₁ m : ℕ} {x s₀ y₀ : Fin n → ℝ}
    (hy_self : y₀ ∈ Dynamics.discreteOmegaLimit ⇑P y₀)
    (hU_om : ∀ xStar ∈ U, ∀ yStar ∈ Dynamics.discreteOmegaLimit ⇑P y₀, ∀ r ≥ N,
      sigmaMinWith δ ((P^[r]) x - (P^[r]) yStar) ≤ sigmaMinWith δ (xStar - yStar))
    (hm_N : N ≤ m) (hm_U : (P^[m]) x ∈ U) {a : ℕ} (hs₀ : s₀ ∈ U)
    (hinit : sigmaMinWith δ (s₀ - (P^[a]) y₀) ≤ C₁) {k : ℕ} (hk : 1 ≤ k) :
    sigmaMinWith δ ((P^[m]) x - (P^[k * m + a]) y₀) ≤ C₁ := by
  induction k with
  | zero => omega
  | succ r ih =>
    rcases r with _ | r'
    · have hstep := hU_om s₀ hs₀ ((P^[a]) y₀) (iterate_mem_discreteOmegaLimit hy_self a) m hm_N
      rw [← Function.iterate_add_apply, show m + a = 1 * m + a by ring] at hstep
      exact hstep.trans hinit
    · have hstep := hU_om ((P^[m]) x) hm_U ((P^[(r' + 1) * m + a]) y₀)
        (iterate_mem_discreteOmegaLimit hy_self _) m hm_N
      rw [← Function.iterate_add_apply,
        show m + ((r' + 1) * m + a) = (r' + 1 + 1) * m + a by ring] at hstep
      exact hstep.trans (ih (by omega))

private lemma iter_left_step_le {n : ℕ} [NeZero n] {δ : Fin n → ℝ}
    {P : (Fin n → ℝ) ≃ₜ (Fin n → ℝ)} {V : Set (Fin n → ℝ)} {N C₁ m : ℕ} {x₀' y t₀' : Fin n → ℝ}
    (hx_self : x₀' ∈ Dynamics.discreteOmegaLimit ⇑P x₀')
    (hV_om : ∀ xPrime ∈ Dynamics.discreteOmegaLimit ⇑P x₀', ∀ yPrime ∈ V, ∀ r ≥ N,
      sigmaMinWith δ ((P^[r]) xPrime - (P^[r]) y) ≤ sigmaMinWith δ (xPrime - yPrime))
    (hm_N : N ≤ m) (hm_V : (P^[m]) y ∈ V) {a : ℕ} (ht₀ : t₀' ∈ V)
    (hinit : sigmaMinWith δ ((P^[a]) x₀' - t₀') ≤ C₁) {l : ℕ} (hl : 1 ≤ l) :
    sigmaMinWith δ ((P^[l * m + a]) x₀' - (P^[m]) y) ≤ C₁ := by
  induction l with
  | zero => omega
  | succ r ih =>
    rcases r with _ | r'
    · have hstep := hV_om ((P^[a]) x₀') (iterate_mem_discreteOmegaLimit hx_self a) t₀' ht₀ m hm_N
      rw [← Function.iterate_add_apply, show m + a = 1 * m + a by ring] at hstep
      exact hstep.trans hinit
    · have hstep := hV_om ((P^[(r' + 1) * m + a]) x₀')
        (iterate_mem_discreteOmegaLimit hx_self _) ((P^[m]) y) hm_V m hm_N
      rw [← Function.iterate_add_apply,
        show m + ((r' + 1) * m + a) = (r' + 1 + 1) * m + a by ring] at hstep
      exact hstep.trans (ih (by omega))

private lemma five_stage_induction_le {n : ℕ} [NeZero n] {δ : Fin n → ℝ}
    {P : (Fin n → ℝ) ≃ₜ (Fin n → ℝ)} {U V : Set (Fin n → ℝ)} {N K₀ C₁ : ℕ} {x y : Fin n → ℝ}
    (hUo : IsOpen U) (hxU : x ∈ U) (hVo : IsOpen V) (hyV : y ∈ V)
    (hx_self : x ∈ Dynamics.discreteOmegaLimit ⇑P x)
    (hy_self : y ∈ Dynamics.discreteOmegaLimit ⇑P y)
    (hbase : ∀ m ≥ K₀, sigmaMinWith δ ((P^[m]) x - (P^[m]) y) ≤ C₁)
    (hUV : ∀ xBar ∈ U, ∀ yBar ∈ V,
      xBar - yBar ∈ lambdaSetWith δ ∧ sigmaWith δ (xBar - yBar) = sigmaWith δ (x - y))
    (hU_om : ∀ xStar ∈ U, ∀ yStar ∈ Dynamics.discreteOmegaLimit ⇑P y, ∀ m ≥ N,
      sigmaMinWith δ ((P^[m]) x - (P^[m]) yStar) ≤ sigmaMinWith δ (xStar - yStar))
    (hV_om : ∀ xPrime ∈ Dynamics.discreteOmegaLimit ⇑P x, ∀ yPrime ∈ V, ∀ m ≥ N,
      sigmaMinWith δ ((P^[m]) xPrime - (P^[m]) y) ≤ sigmaMinWith δ (xPrime - yPrime)) :
    sigmaWith δ (x - y) ≤ C₁ := by
  obtain ⟨m₁, hm₁M, m₂, hm₂M, m₃, hm₃M, n₁, hn₁N, n₂, hn₂N, n₃, hn₃N,
      k₁, k₂, l₁, l₂, -, -, -, -, hk₁, hk₂, hl₁, hl₂, hk_lt_n₃, hm₃_int⟩ :=
    exist_k (infinite_visit_open_of_mem_discreteOmegaLimit hx_self hUo hxU (max N K₀))
      (infinite_visit_open_of_mem_discreteOmegaLimit hy_self hVo hyV (max N K₀))
  have hm₁_N : N ≤ m₁ := (le_max_left N K₀).trans hm₁M.1
  have hm₂_N : N ≤ m₂ := (le_max_left N K₀).trans hm₂M.1
  have hn₁_N : N ≤ n₁ := (le_max_left N K₀).trans hn₁N.1
  have hn₂_N : N ≤ n₂ := (le_max_left N K₀).trans hn₂N.1
  let d : ℕ := n₃ - (k₁ * m₁ + k₂ * m₂)
  have hStage1 : sigmaMinWith δ ((P^[m₁]) x - (P^[k₁ * m₁]) y) ≤ C₁ := by
    rcases Nat.eq_or_lt_of_le hk₁ with rfl | hk₁_gt
    · simpa only [one_mul] using hbase m₁ ((le_max_right N K₀).trans hm₁M.1)
    · have h := iter_right_step_le hy_self hU_om hm₁_N hm₁M.2 hm₁M.2
        (hbase m₁ ((le_max_right N K₀).trans hm₁M.1)) (k := k₁ - 1) (by omega)
      rwa [show (k₁ - 1) * m₁ + m₁ = k₁ * m₁ by
        calc (k₁ - 1) * m₁ + m₁ = ((k₁ - 1) + 1) * m₁ := by ring
          _ = k₁ * m₁ := by rw [Nat.sub_add_cancel hk₁]] at h
  have hStage2 : sigmaMinWith δ ((P^[m₂]) x - (P^[k₂ * m₂ + k₁ * m₁]) y) ≤ C₁ :=
    iter_right_step_le hy_self hU_om hm₂_N hm₂M.2 hm₁M.2 hStage1 hk₂
  have hStage3 : sigmaMinWith δ ((P^[d]) x - (P^[n₃]) y) ≤ C₁ := by
    have hstep := hU_om ((P^[m₂]) x) hm₂M.2 ((P^[k₂ * m₂ + k₁ * m₁]) y)
      (iterate_mem_discreteOmegaLimit hy_self _) d (by omega)
    rw [← Function.iterate_add_apply, show d + (k₂ * m₂ + k₁ * m₁) = n₃ by omega] at hstep
    exact hstep.trans hStage2
  have hStage4 : sigmaMinWith δ ((P^[l₁ * n₁ + d]) x - (P^[n₁]) y) ≤ C₁ :=
    iter_left_step_le hx_self hV_om hn₁_N hn₁N.2 hn₃N.2 hStage3 hl₁
  have hend : sigmaMinWith δ ((P^[l₂ * n₂ + (l₁ * n₁ + d)]) x - (P^[n₂]) y) ≤ C₁ :=
    iter_left_step_le hx_self hV_om hn₂_N hn₂N.2 hn₁N.2 hStage4 hl₂
  rw [show l₂ * n₂ + (l₁ * n₁ + d) = m₃ by omega] at hend
  obtain ⟨hm₃_n₂_lam, hm₃_n₂_sig⟩ := hUV ((P^[m₃]) x) hm₃M.2 ((P^[n₂]) y) hn₂N.2
  rwa [sigmaMinWith_eq_sigmaWith_of_mem_lambdaSetWith hm₃_n₂_lam, hm₃_n₂_sig] at hend

end DiscreteInductionHelpers

/-! ### Part 2: Mutually `α`-Recurrent Limit-Set Constancy and Unconditional Limit-Set Constancy -/

section CutoffConstancy

variable {n : ℕ} [NeZero n] {Ω : Set (Fin n → ℝ)} {T Δ ε : ℝ}
  {f : ℝ → (Fin n → ℝ) → (Fin n → ℝ)} {L : ℝ≥0} {φ₀ : ℝ → Fin n → ℝ} {x₀ : Fin n → ℝ}

local notation "cutoffK" => closure (φ₀ '' Set.Ici (0 : ℝ))
local notation "cutoffG" => cutoffField Ω cutoffK ε f

section WithDelta

/-- For any reduced cyclic feedback field `IsSimpleCyclicFeedbackField Ω T Δ f` and any distinct
points `x, y ∈ ω^P(x₀)` satisfying `x ∈ alphaLimit P x` and `y ∈ alphaLimit P y`, the difference
trajectory `nonautFlow g 0 t x - nonautFlow g 0 t y` stays in `lambdaSetWith (simpleSign Δ)` with
constant `sigmaWith (simpleSign Δ)` for all `t : ℝ`. Note that the proof holds unconditionally
for arbitrary `x₀` without assuming `x₀ ∉ ω^P(x₀)`. -/
theorem prop4_5_alphaRecurrent_with
    (hf : IsSimpleCyclicFeedbackField Ω T Δ f)
    (hε : 0 < ε) (hT : 0 < T) (hcthick : Metric.cthickening ε cutoffK ⊆ Ω)
    (hg_per : ∀ t z, cutoffG (t + T) z = cutoffG t z)
    (hg_cont : ∀ z, Continuous (fun t ↦ cutoffG t z)) (hg_lip : ∀ t, LipschitzWith L (cutoffG t))
    (hφ₀_init : φ₀ 0 = x₀) (hφ₀_cont : ContinuousOn φ₀ (Set.Ici 0))
    (hφ₀_deriv : ∀ t ∈ Set.Ioi 0, HasDerivAt φ₀ (f t (φ₀ t)) t) (hK_comp : IsCompact cutoffK)
    {x y : Fin n → ℝ}
    (hx : x ∈
      Dynamics.discreteOmegaLimit ⇑(poincareHomeomorph cutoffG T hT hg_per hg_cont hg_lip) x₀)
    (hy : y ∈
      Dynamics.discreteOmegaLimit ⇑(poincareHomeomorph cutoffG T hT hg_per hg_cont hg_lip) x₀)
    (hxy : x ≠ y)
    (hx_rec : x ∈ alphaLimit (poincareHomeomorph cutoffG T hT hg_per hg_cont hg_lip) x)
    (hy_rec : y ∈ alphaLimit (poincareHomeomorph cutoffG T hT hg_per hg_cont hg_lip) y) :
    ∃ C : ℕ, ∀ t : ℝ,
      nonautFlow cutoffG 0 t x - nonautFlow cutoffG 0 t y ∈ lambdaSetWith (simpleSign Δ) ∧
      sigmaWith (simpleSign Δ) (nonautFlow cutoffG 0 t x - nonautFlow cutoffG 0 t y) = C := by
  let cutoffP := poincareHomeomorph cutoffG T hT hg_per hg_cont hg_lip
  let δ : Fin n → ℝ := simpleSign Δ
  have hcomp_om := isCompact_omegaLimit hε hT hcthick hg_per hg_cont hg_lip
    hφ₀_init hφ₀_cont hφ₀_deriv hK_comp
  have hx'_sol := nonautFlow_mem_orbitClosure_of_mem_omegaLimit hε hT hcthick hg_per hg_cont
    hg_lip hφ₀_init hφ₀_cont hφ₀_deriv hx
  have hy'_sol := nonautFlow_mem_orbitClosure_of_mem_omegaLimit hε hT hcthick hg_per hg_cont
    hg_lip hφ₀_init hφ₀_cont hφ₀_deriv hy
  have hflow_ne : (fun t ↦ nonautFlow cutoffG 0 t x) ≠ (fun t ↦ nonautFlow cutoffG 0 t y) :=
    fun h ↦ hxy (by simpa only [nonautFlow_self] using congrFun h 0)
  obtain ⟨_, _, _, _, t₀, _, C₁, C₂, hC₁₂, _, _, _, hpos, hneg⟩ :=
    cor3_2_with hf (fun t ↦ (hx'_sol t).2.1) (fun t ↦ (hy'_sol t).2.1)
      (fun t ↦ (hx'_sol t).2.2) (fun t ↦ (hy'_sol t).2.2) hflow_ne
  rcases hC₁₂.eq_or_lt with rfl | hC₁_lt_C₂
  · exact ⟨C₁, const_sigmaWith_of_asymptotic_eq hf
      (fun t ↦ (hx'_sol t).2.1) (fun t ↦ (hy'_sol t).2.1)
      (fun t ↦ (hx'_sol t).2.2) (fun t ↦ (hy'_sol t).2.2) hflow_ne hpos hneg⟩
  exfalso
  have hx'_not_y' : x ∉ alphaLimit cutoffP y := fun hmem ↦ by
    obtain ⟨C, hC⟩ := prop4_3_orbitClosure_with hf hε hT hcthick hg_per hg_cont hg_lip
      hφ₀_init hφ₀_cont hφ₀_deriv hy
      (alphaLimit_subset_closure_fullOrbit cutoffP y hmem)
      (subset_closure (mem_fullOrbit_self cutoffP y)) hxy
    have := (hpos t₀ le_rfl).2.symm.trans (hC t₀).2
    have := (hneg (-t₀) le_rfl).2.symm.trans (hC (-t₀)).2; omega
  have hy'_not_x' : y ∉ alphaLimit cutoffP x := fun hmem ↦ by
    obtain ⟨C, hC⟩ := prop4_3_orbitClosure_with hf hε hT hcthick hg_per hg_cont hg_lip
      hφ₀_init hφ₀_cont hφ₀_deriv hx
      (subset_closure (mem_fullOrbit_self cutoffP x))
      (alphaLimit_subset_closure_fullOrbit cutoffP x hmem) hxy
    have := (hpos t₀ le_rfl).2.symm.trans (hC t₀).2
    have := (hneg (-t₀) le_rfl).2.symm.trans (hC (-t₀)).2; omega
  let n₀ : ℕ := Nat.ceil (t₀ / T) + 1
  have hn₀_ge : t₀ ≤ (n₀ : ℝ) * T := (div_le_iff₀ hT).mp <|
    (Nat.le_ceil (t₀ / T)).trans (by dsimp [n₀]; push_cast; linarith)
  let xStar : Fin n → ℝ := (cutoffP ^ (-(n₀ : ℤ))) x
  let yStar : Fin n → ℝ := (cutoffP ^ (-(n₀ : ℤ))) y
  have hxS_rec : xStar ∈ alphaLimit cutoffP xStar := by
    rw [alphaLimit_zpow_eq]; exact zpow_mem_alphaLimit hx_rec _
  have hyS_rec : yStar ∈ alphaLimit cutoffP yStar := by
    rw [alphaLimit_zpow_eq]; exact zpow_mem_alphaLimit hy_rec _
  have hshift_not : ∀ {u v : Fin n → ℝ}, u ∉ alphaLimit cutoffP v →
      (cutoffP ^ (-(n₀ : ℤ))) u ∉ alphaLimit cutoffP ((cutoffP ^ (-(n₀ : ℤ))) v) :=
    fun {u v} huv hmem ↦ by
      rw [alphaLimit_zpow_eq] at hmem
      have hb : (cutoffP ^ (n₀ : ℤ)) ((cutoffP ^ (-(n₀ : ℤ))) u) = u := by
        rw [← Dynamics.homeomorph_zpow_add_apply, add_neg_cancel, homeomorph_zpow_zero_apply]
      exact huv (hb ▸ zpow_mem_alphaLimit hmem (n₀ : ℤ))
  have hxS_yS_C₂ : xStar - yStar ∈ lambdaSetWith δ ∧ sigmaWith δ (xStar - yStar) = C₂ := by
    have heq : xStar - yStar =
        nonautFlow cutoffG 0 (-(n₀ : ℝ) * T) x - nonautFlow cutoffG 0 (-(n₀ : ℝ) * T) y := by
      dsimp [xStar, yStar]
      rw [poincareHomeomorph_zpow_apply, poincareHomeomorph_zpow_apply]; push_cast; ring_nf
    rw [heq]; exact hneg (-(n₀ : ℝ) * T) (by linarith)
  have h2n₀_xS_yS_C₁ : (cutoffP^[2 * n₀]) xStar - (cutoffP^[2 * n₀]) yStar ∈ lambdaSetWith δ ∧
      sigmaWith δ ((cutoffP^[2 * n₀]) xStar - (cutoffP^[2 * n₀]) yStar) = C₁ := by
    have h2 : ∀ z : Fin n → ℝ, (cutoffP^[2 * n₀]) ((cutoffP ^ (-(n₀ : ℤ))) z) =
        nonautFlow cutoffG 0 ((n₀ : ℝ) * T) z := fun z ↦ by
      dsimp [cutoffP]; rw [poincareHomeomorph_iterate_apply, nonautFlow_poincareHomeomorph_zpow]
      congr 1; push_cast; ring
    rw [h2 x, h2 y]; exact hpos ((n₀ : ℝ) * T) hn₀_ge
  obtain ⟨hαx_sub, hαx_comp, _⟩ :=
    alphaLimit_subset_omegaLimit hcomp_om (zpow_mem_discreteOmegaLimit hx _)
  obtain ⟨hαy_sub, hαy_comp, _⟩ :=
    alphaLimit_subset_omegaLimit hcomp_om (zpow_mem_discreteOmegaLimit hy _)
  obtain ⟨x'', hx''_mem, hx''_eq⟩ :=
    exists_discreteOmegaLimit_eq_alphaLimit cutoffP hαx_comp hxS_rec
  obtain ⟨y'', hy''_mem, hy''_eq⟩ :=
    exists_discreteOmegaLimit_eq_alphaLimit cutoffP hαy_comp hyS_rec
  obtain ⟨rx, _, hrx_tend⟩ :=
    mem_discreteOmegaLimit_iff_exists_strictMono_tendsto.mp (hx''_eq.symm ▸ hxS_rec)
  obtain ⟨ry, _, hry_tend⟩ :=
    mem_discreteOmegaLimit_iff_exists_strictMono_tendsto.mp (hy''_eq.symm ▸ hyS_rec)
  obtain ⟨W₀, hW₀_o, hxSyS_W₀, hW₀_sub, hW₀_const⟩ :=
    locally_constant_sigmaWith_on_lambdaSetWith hxS_yS_C₂.1
  obtain ⟨W₂, hW₂_o, hxSyS_W₂, hW₂_sub, hW₂_const⟩ :=
    locally_constant_sigmaWith_on_lambdaSetWith h2n₀_xS_yS_C₁.1
  have hev₁ := hrx_tend.eventually
    ((isClosed_alphaLimit cutoffP yStar).isOpen_compl.mem_nhds (hshift_not hx'_not_y'))
  have hev₂ := hry_tend.eventually
    ((isClosed_alphaLimit cutoffP xStar).isOpen_compl.mem_nhds (hshift_not hy'_not_x'))
  have hev₃ := (hrx_tend.sub hry_tend).eventually (hW₀_o.mem_nhds hxSyS_W₀)
  have hev₄ := (((cutoffP.continuous.iterate (2 * n₀)).continuousAt.tendsto.comp hrx_tend).sub
    ((cutoffP.continuous.iterate (2 * n₀)).continuousAt.tendsto.comp hry_tend)).eventually
    (hW₂_o.mem_nhds hxSyS_W₂)
  obtain ⟨k, hk₁, hk₂, hk₃, hk₄⟩ := (hev₁.and (hev₂.and (hev₃.and hev₄))).exists
  let x₀_k : Fin n → ℝ := (cutoffP^[rx k]) x''
  let y₀_k : Fin n → ℝ := (cutoffP^[ry k]) y''
  have hx_om : x₀_k ∈ Dynamics.discreteOmegaLimit ⇑cutoffP x₀ :=
    iterate_mem_discreteOmegaLimit (hαx_sub hx''_mem) (rx k)
  have hy_om : y₀_k ∈ Dynamics.discreteOmegaLimit ⇑cutoffP x₀ :=
    iterate_mem_discreteOmegaLimit (hαy_sub hy''_mem) (ry k)
  have hx_om_eq : Dynamics.discreteOmegaLimit ⇑cutoffP x₀_k = alphaLimit cutoffP xStar := by
    dsimp [x₀_k]; rw [discreteOmegaLimit_iterate_eq, hx''_eq]
  have hy_om_eq : Dynamics.discreteOmegaLimit ⇑cutoffP y₀_k = alphaLimit cutoffP yStar := by
    dsimp [y₀_k]; rw [discreteOmegaLimit_iterate_eq, hy''_eq]
  have hx_self : x₀_k ∈ Dynamics.discreteOmegaLimit ⇑cutoffP x₀_k := by
    rw [hx_om_eq, ← hx''_eq]; exact iterate_mem_discreteOmegaLimit (hx''_eq.symm ▸ hx''_mem) _
  have hy_self : y₀_k ∈ Dynamics.discreteOmegaLimit ⇑cutoffP y₀_k := by
    rw [hy_om_eq, ← hy''_eq]; exact iterate_mem_discreteOmegaLimit (hy''_eq.symm ▸ hy''_mem) _
  have hxy_lam : x₀_k - y₀_k ∈ lambdaSetWith δ := hW₀_sub hk₃
  have hxy_sig : sigmaWith δ (x₀_k - y₀_k) = C₂ := (hW₀_const _ hk₃).trans hxS_yS_C₂.2
  have h2n₀_lam : (cutoffP^[2 * n₀]) x₀_k - (cutoffP^[2 * n₀]) y₀_k ∈ lambdaSetWith δ :=
    hW₂_sub hk₄
  have h2n₀_sig : sigmaWith δ ((cutoffP^[2 * n₀]) x₀_k - (cutoffP^[2 * n₀]) y₀_k) = C₁ :=
    (hW₂_const _ hk₄).trans h2n₀_xS_yS_C₁.2
  obtain ⟨U, V, N, hUo, hxU, hVo, hyV, hUV, hU_om, hV_om⟩ :=
    lemma4_6_large_xy_with hf hε hT hcthick hg_per hg_cont hg_lip hφ₀_init hφ₀_cont hφ₀_deriv
      hK_comp hx_om hy_om (hy_om_eq.symm ▸ hk₁) (hx_om_eq.symm ▸ hk₂) hxy_lam
  have hx_sol := nonautFlow_mem_orbitClosure_of_mem_omegaLimit hε hT hcthick hg_per hg_cont
    hg_lip hφ₀_init hφ₀_cont hφ₀_deriv hx_om
  have hy_sol := nonautFlow_mem_orbitClosure_of_mem_omegaLimit hε hT hcthick hg_per hg_cont
    hg_lip hφ₀_init hφ₀_cont hφ₀_deriv hy_om
  have huv_ne : ∃ s ∈ Set.Ioi (-T), nonautFlow cutoffG 0 s x₀_k ≠ nonautFlow cutoffG 0 s y₀_k :=
    ⟨0, Set.mem_Ioi.mpr (by linarith), fun h ↦ ne_zero_of_mem_lambdaSetWith hxy_lam
      (sub_eq_zero.mpr (by simpa only [nonautFlow_self] using h))⟩
  have hanti := (cor3_2_forward_Ioi hf (fun t _ ↦ (hx_sol t).2.1) (fun t _ ↦ (hy_sol t).2.1)
    (fun t _ ↦ (hx_sol t).2.2) (fun t _ ↦ (hy_sol t).2.2) huv_ne).2.1
  have hbase : ∀ m ≥ 2 * n₀, sigmaMinWith δ ((cutoffP^[m]) x₀_k - (cutoffP^[m]) y₀_k) ≤ C₁ := by
    intro m hm
    have hle := (hanti (Set.mem_Ioi.mpr (by nlinarith : -T < ((2 * n₀ : ℕ) : ℝ) * T))
      (Set.mem_Ioi.mpr (by nlinarith : -T < (m : ℝ) * T))
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hm) hT.le)).1
    dsimp only [cutoffP] at h2n₀_lam h2n₀_sig ⊢
    rwa [← poincareHomeomorph_iterate_apply cutoffG T hT hg_per hg_cont hg_lip m x₀_k,
      ← poincareHomeomorph_iterate_apply cutoffG T hT hg_per hg_cont hg_lip m y₀_k,
      ← poincareHomeomorph_iterate_apply cutoffG T hT hg_per hg_cont hg_lip (2 * n₀) x₀_k,
      ← poincareHomeomorph_iterate_apply cutoffG T hT hg_per hg_cont hg_lip (2 * n₀) y₀_k,
      sigmaMinWith_eq_sigmaWith_of_mem_lambdaSetWith h2n₀_lam, h2n₀_sig] at hle
  have := five_stage_induction_le hUo hxU hVo hyV hx_self hy_self hbase hUV hU_om hV_om
  omega

/-- For any reduced cyclic feedback field `IsSimpleCyclicFeedbackField Ω T Δ f` and any distinct
points `x, y ∈ ω^P(x₀)`, there exists a natural number `C ≤ n` (with `1 ≤ C ≤ tildeN n` odd when
`Δ = -1` and `C` even when `Δ = 1`) such that `nonautFlow g 0 t x - nonautFlow g 0 t y` stays in
`lambdaSetWith (simpleSign Δ)` with `sigmaWith (simpleSign Δ)` identically equal to `C` on `ℝ`. -/
theorem thm4_1_limitSet_constancy_with
    (hf : IsSimpleCyclicFeedbackField Ω T Δ f)
    (hε : 0 < ε) (hT : 0 < T) (hcthick : Metric.cthickening ε cutoffK ⊆ Ω)
    (hg_per : ∀ t z, cutoffG (t + T) z = cutoffG t z)
    (hg_cont : ∀ z, Continuous (fun t ↦ cutoffG t z)) (hg_lip : ∀ t, LipschitzWith L (cutoffG t))
    (hφ₀_init : φ₀ 0 = x₀) (hφ₀_cont : ContinuousOn φ₀ (Set.Ici 0))
    (hφ₀_deriv : ∀ t ∈ Set.Ioi 0, HasDerivAt φ₀ (f t (φ₀ t)) t) (hK_comp : IsCompact cutoffK)
    {x y : Fin n → ℝ}
    (hx : x ∈
      Dynamics.discreteOmegaLimit ⇑(poincareHomeomorph cutoffG T hT hg_per hg_cont hg_lip) x₀)
    (hy : y ∈
      Dynamics.discreteOmegaLimit ⇑(poincareHomeomorph cutoffG T hT hg_per hg_cont hg_lip) x₀)
    (hxy : x ≠ y) :
    ∃ C : ℕ, C ≤ n ∧
      (Δ = -1 → 1 ≤ C ∧ C ≤ tildeN n ∧ Odd C) ∧
      (Δ = 1 → Even C) ∧
      ∀ t : ℝ,
        nonautFlow cutoffG 0 t x - nonautFlow cutoffG 0 t y ∈ lambdaSetWith (simpleSign Δ) ∧
        sigmaWith (simpleSign Δ) (nonautFlow cutoffG 0 t x - nonautFlow cutoffG 0 t y) = C := by
  let cutoffP := poincareHomeomorph cutoffG T hT hg_per hg_cont hg_lip
  have hex : ∃ C : ℕ, ∀ t : ℝ,
      nonautFlow cutoffG 0 t x - nonautFlow cutoffG 0 t y ∈ lambdaSetWith (simpleSign Δ) ∧
      sigmaWith (simpleSign Δ) (nonautFlow cutoffG 0 t x - nonautFlow cutoffG 0 t y) = C := by
    rcases Classical.em (x₀ ∈ Dynamics.discreteOmegaLimit ⇑cutoffP x₀) with hx₀_om | _
    · exact prop4_3_orbitClosure_with hf hε hT hcthick hg_per hg_cont hg_lip
        hφ₀_init hφ₀_cont hφ₀_deriv hx₀_om
        (discreteOmegaLimit_subset_closure_fullOrbit cutoffP x₀ hx)
        (discreteOmegaLimit_subset_closure_fullOrbit cutoffP x₀ hy) hxy
    · by_cases hrec : x ∈ alphaLimit cutoffP x ∧ y ∈ alphaLimit cutoffP y
      · exact prop4_5_alphaRecurrent_with hf hε hT hcthick hg_per hg_cont hg_lip
          hφ₀_init hφ₀_cont hφ₀_deriv hK_comp hx hy hxy hrec.1 hrec.2
      · exact prop4_4_nonAlphaRecurrent_with hf hε hT hcthick hg_per hg_cont hg_lip
          hφ₀_init hφ₀_cont hφ₀_deriv hK_comp hx hy hxy (not_and_or.mp hrec)
  obtain ⟨C, hC⟩ := hex
  have h0_lam : x - y ∈ lambdaSetWith (simpleSign Δ) := by
    simpa only [nonautFlow_self] using (hC 0).1
  have h0_eq : C = sigmaWith (simpleSign Δ) (x - y) := by
    simpa only [nonautFlow_self] using (hC 0).2.symm
  refine ⟨C, h0_eq ▸ sigmaWith_le_n (simpleSign Δ) (x - y), ?_, ?_, hC⟩
  · intro hΔneg
    have hsim : simpleSign (-1 : ℝ) = (feedbackSign : Fin n → ℝ) :=
      funext simpleSign_neg_one_eq_feedbackSign
    have hlam' : x - y ∈ lambdaSet := by
      simpa only [hΔneg, hsim, lambdaSetWith_feedbackSign] using h0_lam
    have hC' : C = sigma (x - y) := by
      simpa only [hΔneg, hsim, sigmaWith_feedbackSign] using h0_eq
    exact ⟨hC' ▸ one_le_sigma_of_mem_lambdaSet hlam',
      hC' ▸ sigma_le_tildeN_of_mem_lambdaSet hlam',
      hC' ▸ odd_sigma_of_mem_lambdaSet hlam'⟩
  · intro hΔpos
    have hlam' : x - y ∈ lambdaSetWith (simpleSign 1) := by simpa only [hΔpos] using h0_lam
    have hC' : C = sigmaWith (simpleSign 1) (x - y) := by simpa only [hΔpos] using h0_eq
    exact hC' ▸ even_sigmaWith_of_simpleSign_one hlam'

end WithDelta

/-! ### Part 3: Negative Cyclic Feedback (`Δ = -1`) and Intrinsic Cutoff-Free Formulations -/

section NegativeAndIntrinsic

local notation "cutoffNegG" => cutoffField Ω cutoffK ε f

/-- Mutually `α`-recurrent limit-set sign-variation constancy in `lambdaSet` with respect to
`sigma` for reduced negative cyclic feedback fields (`Δ = -1`). -/
theorem prop4_5_alphaRecurrent
    (hf : IsSimpleCyclicFeedbackField Ω T (-1) f)
    (hε : 0 < ε) (hT : 0 < T) (hcthick : Metric.cthickening ε cutoffK ⊆ Ω)
    (hg_per : ∀ t z, cutoffNegG (t + T) z = cutoffNegG t z)
    (hg_cont : ∀ z, Continuous (fun t ↦ cutoffNegG t z))
    (hg_lip : ∀ t, LipschitzWith L (cutoffNegG t))
    (hφ₀_init : φ₀ 0 = x₀) (hφ₀_cont : ContinuousOn φ₀ (Set.Ici 0))
    (hφ₀_deriv : ∀ t ∈ Set.Ioi 0, HasDerivAt φ₀ (f t (φ₀ t)) t) (hK_comp : IsCompact cutoffK)
    {x y : Fin n → ℝ}
    (hx : x ∈
      Dynamics.discreteOmegaLimit ⇑(poincareHomeomorph cutoffNegG T hT hg_per hg_cont hg_lip) x₀)
    (hy : y ∈
      Dynamics.discreteOmegaLimit ⇑(poincareHomeomorph cutoffNegG T hT hg_per hg_cont hg_lip) x₀)
    (hxy : x ≠ y)
    (hx_rec : x ∈ alphaLimit (poincareHomeomorph cutoffNegG T hT hg_per hg_cont hg_lip) x)
    (hy_rec : y ∈ alphaLimit (poincareHomeomorph cutoffNegG T hT hg_per hg_cont hg_lip) y) :
    ∃ C : ℕ, ∀ t : ℝ,
      nonautFlow cutoffNegG 0 t x - nonautFlow cutoffNegG 0 t y ∈ lambdaSet ∧
      sigma (nonautFlow cutoffNegG 0 t x - nonautFlow cutoffNegG 0 t y) = C := by
  have hsim : simpleSign (-1 : ℝ) = (feedbackSign : Fin n → ℝ) :=
    funext simpleSign_neg_one_eq_feedbackSign
  obtain ⟨C, hC⟩ := prop4_5_alphaRecurrent_with hf hε hT hcthick hg_per hg_cont hg_lip
    hφ₀_init hφ₀_cont hφ₀_deriv hK_comp hx hy hxy hx_rec hy_rec
  exact ⟨C, fun t ↦ by
    simpa only [hsim, lambdaSetWith_feedbackSign, sigmaWith_feedbackSign] using hC t⟩

/-- Unconditional limit-set sign-variation constancy in `lambdaSet` with respect to `sigma` for
reduced negative cyclic feedback fields (`Δ = -1`): for all distinct `x, y ∈ ω^P(x₀)`, there
exists an odd natural number `C ∈ [1, tildeN n]` such that
`nonautFlow g 0 t x - nonautFlow g 0 t y ∈ lambdaSet` and
`sigma (nonautFlow g 0 t x - nonautFlow g 0 t y) = C` for all `t : ℝ`. -/
theorem thm4_1_limitSet_constancy
    (hf : IsSimpleCyclicFeedbackField Ω T (-1) f)
    (hε : 0 < ε) (hT : 0 < T) (hcthick : Metric.cthickening ε cutoffK ⊆ Ω)
    (hg_per : ∀ t z, cutoffNegG (t + T) z = cutoffNegG t z)
    (hg_cont : ∀ z, Continuous (fun t ↦ cutoffNegG t z))
    (hg_lip : ∀ t, LipschitzWith L (cutoffNegG t))
    (hφ₀_init : φ₀ 0 = x₀) (hφ₀_cont : ContinuousOn φ₀ (Set.Ici 0))
    (hφ₀_deriv : ∀ t ∈ Set.Ioi 0, HasDerivAt φ₀ (f t (φ₀ t)) t) (hK_comp : IsCompact cutoffK)
    {x y : Fin n → ℝ}
    (hx : x ∈
      Dynamics.discreteOmegaLimit ⇑(poincareHomeomorph cutoffNegG T hT hg_per hg_cont hg_lip) x₀)
    (hy : y ∈
      Dynamics.discreteOmegaLimit ⇑(poincareHomeomorph cutoffNegG T hT hg_per hg_cont hg_lip) x₀)
    (hxy : x ≠ y) :
    ∃ C : ℕ, 1 ≤ C ∧ C ≤ tildeN n ∧ Odd C ∧
      ∀ t : ℝ,
        nonautFlow cutoffNegG 0 t x - nonautFlow cutoffNegG 0 t y ∈ lambdaSet ∧
        sigma (nonautFlow cutoffNegG 0 t x - nonautFlow cutoffNegG 0 t y) = C := by
  have hsim : simpleSign (-1 : ℝ) = (feedbackSign : Fin n → ℝ) :=
    funext simpleSign_neg_one_eq_feedbackSign
  obtain ⟨C, _, hneg, _, hC⟩ := thm4_1_limitSet_constancy_with hf hε hT hcthick hg_per hg_cont
    hg_lip hφ₀_init hφ₀_cont hφ₀_deriv hK_comp hx hy hxy
  obtain ⟨h1, hle, hodd⟩ := hneg rfl
  exact ⟨C, h1, hle, hodd, fun t ↦ by
    simpa only [hsim, lambdaSetWith_feedbackSign, sigmaWith_feedbackSign] using hC t⟩

/-- Intrinsic cutoff-free sign-parameterized limit-set constancy: for any reduced cyclic feedback
field `IsSimpleCyclicFeedbackField Ω T Δ f`, forward solution `φ₀` on `[0, ∞)` starting at `x₀`
with compact forward-orbit closure inside `Ω`, and distinct cluster points `x, y` of the
stroboscopic sequence `m ↦ φ₀ (m * T)`, there exist global two-sided trajectories `φ_x, φ_y` of `f`
in `closure (φ₀ '' Set.Ici 0) ⊆ Ω` starting at `x, y` whose difference stays in
`lambdaSetWith (simpleSign Δ)` with constant `sigmaWith (simpleSign Δ)` on all of `ℝ`. -/
theorem thm4_1_limitSet_constancy_intrinsic_with
    (hf : IsSimpleCyclicFeedbackField Ω T Δ f)
    (hφ₀_init : φ₀ 0 = x₀) (hφ₀_cont : ContinuousOn φ₀ (Set.Ici 0))
    (hφ₀_deriv : ∀ t ∈ Set.Ioi 0, HasDerivAt φ₀ (f t (φ₀ t)) t)
    (hK_comp : IsCompact (closure (φ₀ '' Set.Ici 0))) (hK_sub : closure (φ₀ '' Set.Ici 0) ⊆ Ω)
    {x y : Fin n → ℝ}
    (hx : x ∈ {z : Fin n → ℝ | MapClusterPt z Filter.atTop (fun m : ℕ ↦ φ₀ ((m : ℝ) * T))})
    (hy : y ∈ {z : Fin n → ℝ | MapClusterPt z Filter.atTop (fun m : ℕ ↦ φ₀ ((m : ℝ) * T))})
    (hxy : x ≠ y) :
    ∃ φ_x φ_y : ℝ → Fin n → ℝ,
      φ_x 0 = x ∧ φ_y 0 = y ∧
      (∀ t : ℝ, φ_x t ∈ closure (φ₀ '' Set.Ici 0) ∧ φ_x t ∈ Ω ∧
        HasDerivAt φ_x (f t (φ_x t)) t) ∧
      (∀ t : ℝ, φ_y t ∈ closure (φ₀ '' Set.Ici 0) ∧ φ_y t ∈ Ω ∧
        HasDerivAt φ_y (f t (φ_y t)) t) ∧
      ∃ C : ℕ, C ≤ n ∧
        (Δ = -1 → 1 ≤ C ∧ C ≤ tildeN n ∧ Odd C) ∧
        (Δ = 1 → Even C) ∧
        ∀ t : ℝ,
          φ_x t - φ_y t ∈ lambdaSetWith (simpleSign Δ) ∧
          sigmaWith (simpleSign Δ) (φ_x t - φ_y t) = C := by
  rcases isCyclicFeedbackField_iff.mp (isSimpleCyclicFeedbackField_iff.mp hf).2 with
    ⟨hT, hΩ_open, _, _, _, hf_c1, hf_per, _, _, _⟩
  obtain ⟨ε, hε, hcthick, L, hg_per, hg_cont, hg_lip, _, hiter_eq, _, _, _, _, _, hglobal, _⟩ :=
    omega_limit_global_sol_of_compact_forwardOrbit hΩ_open hf_c1 hT hf_per
      hφ₀_init hφ₀_cont hφ₀_deriv hK_comp hK_sub
  let g := cutoffField Ω (closure (φ₀ '' Set.Ici 0)) ε f
  let P := poincareHomeomorph g T hT hg_per hg_cont hg_lip
  have hseq : (fun m : ℕ ↦ (P^[m]) x₀) = fun m : ℕ ↦ φ₀ ((m : ℝ) * T) := funext hiter_eq
  have hx_om : x ∈ Dynamics.discreteOmegaLimit ⇑P x₀ :=
    Dynamics.mem_discreteOmegaLimit_iff_mapClusterPt.mpr (hseq.symm ▸ hx)
  have hy_om : y ∈ Dynamics.discreteOmegaLimit ⇑P x₀ :=
    Dynamics.mem_discreteOmegaLimit_iff_mapClusterPt.mpr (hseq.symm ▸ hy)
  exact ⟨fun t ↦ nonautFlow g 0 t x, fun t ↦ nonautFlow g 0 t y,
    nonautFlow_self g 0 x, nonautFlow_self g 0 y,
    hglobal x hx_om, hglobal y hy_om,
    thm4_1_limitSet_constancy_with hf hε hT hcthick hg_per hg_cont hg_lip
      hφ₀_init hφ₀_cont hφ₀_deriv hK_comp hx_om hy_om hxy⟩

/-- Intrinsic cutoff-free limit-set sign-variation constancy for reduced negative cyclic feedback
fields (`Δ = -1`): for any forward solution `φ₀` on `[0, ∞)` starting at `x₀` with compact
forward-orbit closure inside `Ω` and any distinct stroboscopic limit points `x, y` of
`m ↦ φ₀ (m * T)`, there exist global two-sided trajectories `φ_x, φ_y` of `f` in
`closure (φ₀ '' Set.Ici 0) ⊆ Ω` starting at `x, y` and an odd integer `C ∈ [1, tildeN n]` such
that `φ_x t - φ_y t ∈ lambdaSet` and `sigma (φ_x t - φ_y t) = C` for all `t : ℝ`. -/
theorem thm4_1_limitSet_constancy_intrinsic
    (hf : IsSimpleCyclicFeedbackField Ω T (-1) f)
    (hφ₀_init : φ₀ 0 = x₀) (hφ₀_cont : ContinuousOn φ₀ (Set.Ici 0))
    (hφ₀_deriv : ∀ t ∈ Set.Ioi 0, HasDerivAt φ₀ (f t (φ₀ t)) t)
    (hK_comp : IsCompact (closure (φ₀ '' Set.Ici 0))) (hK_sub : closure (φ₀ '' Set.Ici 0) ⊆ Ω)
    {x y : Fin n → ℝ}
    (hx : x ∈ {z : Fin n → ℝ | MapClusterPt z Filter.atTop (fun m : ℕ ↦ φ₀ ((m : ℝ) * T))})
    (hy : y ∈ {z : Fin n → ℝ | MapClusterPt z Filter.atTop (fun m : ℕ ↦ φ₀ ((m : ℝ) * T))})
    (hxy : x ≠ y) :
    ∃ φ_x φ_y : ℝ → Fin n → ℝ,
      φ_x 0 = x ∧ φ_y 0 = y ∧
      (∀ t : ℝ, φ_x t ∈ closure (φ₀ '' Set.Ici 0) ∧ φ_x t ∈ Ω ∧
        HasDerivAt φ_x (f t (φ_x t)) t) ∧
      (∀ t : ℝ, φ_y t ∈ closure (φ₀ '' Set.Ici 0) ∧ φ_y t ∈ Ω ∧
        HasDerivAt φ_y (f t (φ_y t)) t) ∧
      ∃ C : ℕ, 1 ≤ C ∧ C ≤ tildeN n ∧ Odd C ∧
        ∀ t : ℝ, φ_x t - φ_y t ∈ lambdaSet ∧ sigma (φ_x t - φ_y t) = C := by
  have hsim : simpleSign (-1 : ℝ) = (feedbackSign : Fin n → ℝ) :=
    funext simpleSign_neg_one_eq_feedbackSign
  obtain ⟨φ_x, φ_y, hx0, hy0, hx_sol, hy_sol, C, _, hneg, _, hC⟩ :=
    thm4_1_limitSet_constancy_intrinsic_with hf hφ₀_init hφ₀_cont hφ₀_deriv hK_comp hK_sub
      hx hy hxy
  obtain ⟨h1, hle, hodd⟩ := hneg rfl
  exact ⟨φ_x, φ_y, hx0, hy0, hx_sol, hy_sol, C, h1, hle, hodd, fun t ↦ by
    simpa only [hsim, lambdaSetWith_feedbackSign, sigmaWith_feedbackSign] using hC t⟩

end NegativeAndIntrinsic

end CutoffConstancy

/-! ### Part 4: Intended-Domain 4D Oscillatory Non-Vacuity Witness -/

section Witnesses

private noncomputable def oscField4 : ℝ → (Fin 4 → ℝ) → (Fin 4 → ℝ) :=
  fun _ x i ↦ -x i + Real.sqrt 2 * simpleSign (-1) i * x (ODE.cyclicPrev i)

private noncomputable def oscSol4 (t : ℝ) (i : Fin 4) : ℝ :=
  match i with
  | ⟨0, _⟩ => Real.cos t
  | ⟨1, _⟩ => (Real.sqrt 2 / 2) * (Real.cos t + Real.sin t)
  | ⟨2, _⟩ => Real.sin t
  | ⟨3, _⟩ => (Real.sqrt 2 / 2) * (-Real.cos t + Real.sin t)

private lemma partialDeriv_oscField4 (t : ℝ) (v : Fin 4 → ℝ) (i j : Fin 4) :
    partialDeriv oscField4 t v i j =
      (if j = i then -1 else 0) +
        (if j = ODE.cyclicPrev i then Real.sqrt 2 * simpleSign (-1) i else 0) := by
  let pi := ContinuousLinearMap.proj (R := ℝ) (ι := Fin 4) (φ := fun _ ↦ ℝ) i
  let pp := ContinuousLinearMap.proj (R := ℝ) (ι := Fin 4) (φ := fun _ ↦ ℝ) (ODE.cyclicPrev i)
  have hfd : HasFDerivAt (fun y : Fin 4 → ℝ ↦ oscField4 t y i)
      (-pi + (Real.sqrt 2 * simpleSign (-1) i) • pp) v :=
    pi.hasFDerivAt.neg.add (pp.hasFDerivAt.const_mul (Real.sqrt 2 * simpleSign (-1) i))
  rw [partialDeriv_eq_of_hasFDerivAt_coord hfd j]
  simp only [add_apply, neg_apply, smul_apply, smul_eq_mul, pi, pp,
    ContinuousLinearMap.proj_apply, Pi.single_apply]
  congr 1
  · by_cases h : j = i
    · subst h; simp
    · simp [h, Ne.symm h]
  · by_cases h : j = ODE.cyclicPrev i
    · subst h; simp
    · simp [h, Ne.symm h]

/-- Concrete 4-dimensional non-vacuity witness for `thm4_1_limitSet_constancy_intrinsic` on the
proper open ball `Metric.ball 0 3 ⊂ (Fin 4 → ℝ)` with period `T = π`: the damped cyclic harmonic
oscillator `x_i' = -x_i + √2 · δ_i · x_{i-1}` admits an explicit bounded periodic trajectory whose
stroboscopic sequence `m ↦ φ₀ (m * π)` alternates between two distinct limit points `x ≠ y`,
yielding global limit trajectories with constant odd `sigma ∈ {1, 3}` on all of `ℝ`. -/
theorem exists_fin4_thm4_1_intrinsic_witness :
    ∃ (Ω : Set (Fin 4 → ℝ)) (T : ℝ) (f : ℝ → (Fin 4 → ℝ) → (Fin 4 → ℝ))
      (φ₀ : ℝ → Fin 4 → ℝ) (x₀ x y : Fin 4 → ℝ),
      Ω ≠ Set.univ ∧ IsSimpleCyclicFeedbackField Ω T (-1) f ∧
      φ₀ 0 = x₀ ∧ ContinuousOn φ₀ (Set.Ici 0) ∧
      (∀ t ∈ Set.Ioi 0, HasDerivAt φ₀ (f t (φ₀ t)) t) ∧
      IsCompact (closure (φ₀ '' Set.Ici 0)) ∧ closure (φ₀ '' Set.Ici 0) ⊆ Ω ∧
      MapClusterPt x Filter.atTop (fun m : ℕ ↦ φ₀ ((m : ℝ) * T)) ∧
      MapClusterPt y Filter.atTop (fun m : ℕ ↦ φ₀ ((m : ℝ) * T)) ∧ x ≠ y ∧
      ∃ φ_x φ_y : ℝ → Fin 4 → ℝ,
        φ_x 0 = x ∧ φ_y 0 = y ∧
        (∀ t : ℝ, φ_x t ∈ closure (φ₀ '' Set.Ici 0) ∧ φ_x t ∈ Ω ∧
          HasDerivAt φ_x (f t (φ_x t)) t) ∧
        (∀ t : ℝ, φ_y t ∈ closure (φ₀ '' Set.Ici 0) ∧ φ_y t ∈ Ω ∧
          HasDerivAt φ_y (f t (φ_y t)) t) ∧
        ∃ C : ℕ, 1 ≤ C ∧ C ≤ tildeN 4 ∧ Odd C ∧
          ∀ t : ℝ, φ_x t - φ_y t ∈ lambdaSet ∧ sigma (φ_x t - φ_y t) = C := by
  let Ω : Set (Fin 4 → ℝ) := Metric.ball 0 3
  have hΩ_ne : Ω ≠ Set.univ := fun h ↦ by
    have hmem : (fun _ : Fin 4 ↦ (4 : ℝ)) ∈ Ω := h.symm ▸ Set.mem_univ _
    have h0 := (norm_le_pi_norm (fun _ : Fin 4 ↦ (4 : ℝ)) 0).trans_lt
      (by simpa [Ω, dist_zero_right] using hmem : ‖(fun _ : Fin 4 ↦ (4 : ℝ))‖ < 3)
    norm_num at h0
  have hf_cyc : IsSimpleCyclicFeedbackField Ω Real.pi (-1) oscField4 := by
    refine isSimpleCyclicFeedbackField_iff.mpr
      ⟨Or.inr rfl, isCyclicFeedbackField_iff.mpr
        ⟨Real.pi_pos, Metric.isOpen_ball, convex_ball 0 3,
          ⟨0, Metric.mem_ball_self (by norm_num)⟩, ?_, ?_, fun _ _ _ ↦ rfl, ?_, ?_, ?_⟩⟩
    · intro i; fin_cases i <;> simp [simpleSign_def]
    · refine ContDiff.contDiffOn (contDiff_pi.mpr fun i ↦ ?_)
      simp only [Function.uncurry_def, oscField4]
      exact ((contDiff_apply ℝ (fun _ : Fin 4 ↦ ℝ) i).comp contDiff_snd).neg.add
        (contDiff_const.mul
          ((contDiff_apply ℝ (fun _ : Fin 4 ↦ ℝ) (ODE.cyclicPrev i)).comp contDiff_snd))
    · intro t v _ i j hji hjp _; rw [partialDeriv_oscField4]; simp [hji, hjp]
    · intro t v _ i
      rw [partialDeriv_oscField4]
      simp only [cyclicPrev_ne_self (by decide) i, ↓reduceIte, zero_add]
      have hsq : simpleSign (-1) i * (Real.sqrt 2 * simpleSign (-1) i) = Real.sqrt 2 := by
        fin_cases i <;> simp [simpleSign_def]
      rw [hsq]; exact Real.sqrt_pos.mpr two_pos
    · intro t v _ i
      rw [partialDeriv_oscField4]
      simp [cyclicNext_ne_self (by decide) i, cyclicNext_ne_cyclicPrev (by decide) i]
  have hsqrt : Real.sqrt 2 * (Real.sqrt 2 / 2) = 1 := by
    nlinarith [Real.mul_self_sqrt (zero_le_two : (0 : ℝ) ≤ 2)]
  have hφ₀_deriv : ∀ t : ℝ, HasDerivAt oscSol4 (oscField4 t (oscSol4 t)) t := fun t ↦ by
    rw [hasDerivAt_pi]; intro i; fin_cases i
    · refine (Real.hasDerivAt_cos t).congr_deriv ?_
      change -Real.sin t = -oscSol4 t 0 + Real.sqrt 2 * simpleSign (-1) 0 * oscSol4 t 3
      simp only [oscSol4, simpleSign_zero]
      calc -Real.sin t
          = -Real.cos t - (Real.sqrt 2 * (Real.sqrt 2 / 2)) * (-Real.cos t + Real.sin t) := by
            rw [hsqrt]; ring
        _ = -Real.cos t + Real.sqrt 2 * -1 * (Real.sqrt 2 / 2 * (-Real.cos t + Real.sin t)) := by
            ring
    · refine (((Real.hasDerivAt_cos t).add (Real.hasDerivAt_sin t)).const_mul
        (Real.sqrt 2 / 2)).congr_deriv ?_
      change (Real.sqrt 2 / 2) * (-Real.sin t + Real.cos t) =
        -oscSol4 t 1 + Real.sqrt 2 * simpleSign (-1) 1 * oscSol4 t 0
      rw [simpleSign_of_ne_zero (-1) (by decide)]; simp only [oscSol4]; ring
    · refine (Real.hasDerivAt_sin t).congr_deriv ?_
      change Real.cos t = -oscSol4 t 2 + Real.sqrt 2 * simpleSign (-1) 2 * oscSol4 t 1
      rw [simpleSign_of_ne_zero (-1) (by decide)]; simp only [oscSol4]
      calc Real.cos t
          = -Real.sin t + (Real.sqrt 2 * (Real.sqrt 2 / 2)) * (Real.cos t + Real.sin t) := by
            rw [hsqrt]; ring
        _ = -Real.sin t + Real.sqrt 2 * 1 * (Real.sqrt 2 / 2 * (Real.cos t + Real.sin t)) := by
            ring
    · refine (((Real.hasDerivAt_cos t).neg.add (Real.hasDerivAt_sin t)).const_mul
        (Real.sqrt 2 / 2)).congr_deriv ?_
      change (Real.sqrt 2 / 2) * (- -Real.sin t + Real.cos t) =
        -oscSol4 t 3 + Real.sqrt 2 * simpleSign (-1) 3 * oscSol4 t 2
      rw [simpleSign_of_ne_zero (-1) (by decide)]; simp only [oscSol4]; ring
  have hφ₀_cont : Continuous oscSol4 :=
    continuous_iff_continuousAt.mpr fun t ↦ (hφ₀_deriv t).continuousAt
  have hsqrt_le : Real.sqrt 2 / 2 ≤ 1 := by
    linarith [(Real.sqrt_le_iff).mpr ⟨by norm_num, (by norm_num : (2 : ℝ) ≤ 2 ^ 2)⟩]
  have hsub_ball : closure (oscSol4 '' Set.Ici (0 : ℝ)) ⊆ Metric.closedBall 0 2 := by
    refine closure_minimal (fun _ ⟨t, _, ht⟩ ↦ ht ▸ ?_) isClosed_closedBall
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_two]
    intro i
    have hc : |Real.cos t| ≤ 1 := Real.abs_cos_le_one t
    have hs : |Real.sin t| ≤ 1 := Real.abs_sin_le_one t
    have hp : 0 ≤ Real.sqrt 2 / 2 := by positivity
    fin_cases i
    · simpa [oscSol4] using hc.trans (by norm_num)
    · change |(Real.sqrt 2 / 2) * (Real.cos t + Real.sin t)| ≤ 2
      rw [abs_mul, abs_of_nonneg hp]; nlinarith [abs_add_le (Real.cos t) (Real.sin t)]
    · simpa [oscSol4] using hs.trans (by norm_num)
    · change |(Real.sqrt 2 / 2) * (-Real.cos t + Real.sin t)| ≤ 2
      rw [abs_mul, abs_of_nonneg hp]
      nlinarith [abs_add_le (-Real.cos t) (Real.sin t), abs_neg (Real.cos t)]
  have hK_comp : IsCompact (closure (oscSol4 '' Set.Ici (0 : ℝ))) :=
    (isCompact_closedBall 0 2).of_isClosed_subset isClosed_closure hsub_ball
  have hK_sub : closure (oscSol4 '' Set.Ici (0 : ℝ)) ⊆ Ω :=
    hsub_ball.trans (Metric.closedBall_subset_ball (by norm_num : (2 : ℝ) < 3))
  let x : Fin 4 → ℝ := oscSol4 0
  let y : Fin 4 → ℝ := -oscSol4 0
  have hx_cl : MapClusterPt x Filter.atTop (fun m : ℕ ↦ oscSol4 ((m : ℝ) * Real.pi)) := by
    rw [mapClusterPt_iff_frequently]; simp_rw [Filter.frequently_atTop]
    intro U hU M; refine ⟨2 * M, by omega, ?_⟩
    have harg : ((2 * M : ℕ) : ℝ) * Real.pi = 0 + (M : ℝ) * (2 * Real.pi) := by push_cast; ring
    have hc : Real.cos (((2 * M : ℕ) : ℝ) * Real.pi) = 1 := by
      rw [harg, Real.cos_add_nat_mul_two_pi, Real.cos_zero]
    have hs : Real.sin (((2 * M : ℕ) : ℝ) * Real.pi) = 0 := by
      rw [harg, Real.sin_add_nat_mul_two_pi, Real.sin_zero]
    have heq : oscSol4 (((2 * M : ℕ) : ℝ) * Real.pi) = x := by
      ext i; fin_cases i
      · dsimp [oscSol4, x]; rw [hc, Real.cos_zero]
      · dsimp [oscSol4, x]; rw [hc, hs, Real.cos_zero, Real.sin_zero]
      · dsimp [oscSol4, x]; rw [hs, Real.sin_zero]
      · dsimp [oscSol4, x]; rw [hc, hs, Real.cos_zero, Real.sin_zero]
    rw [heq]; exact mem_of_mem_nhds hU
  have hy_cl : MapClusterPt y Filter.atTop (fun m : ℕ ↦ oscSol4 ((m : ℝ) * Real.pi)) := by
    rw [mapClusterPt_iff_frequently]; simp_rw [Filter.frequently_atTop]
    intro U hU M; refine ⟨2 * M + 1, by omega, ?_⟩
    have harg : ((2 * M + 1 : ℕ) : ℝ) * Real.pi = Real.pi + (M : ℝ) * (2 * Real.pi) := by
      push_cast; ring
    have hc : Real.cos (((2 * M + 1 : ℕ) : ℝ) * Real.pi) = -1 := by
      rw [harg, Real.cos_add_nat_mul_two_pi, Real.cos_pi]
    have hs : Real.sin (((2 * M + 1 : ℕ) : ℝ) * Real.pi) = 0 := by
      rw [harg, Real.sin_add_nat_mul_two_pi, Real.sin_pi]
    have heq : oscSol4 (((2 * M + 1 : ℕ) : ℝ) * Real.pi) = y := by
      ext i; fin_cases i
      · dsimp [oscSol4, y]; rw [hc, Real.cos_zero]
      · dsimp [oscSol4, y]; rw [hc, hs, Real.cos_zero, Real.sin_zero]; ring
      · dsimp [oscSol4, y]; rw [hs, Real.sin_zero]; ring
      · dsimp [oscSol4, y]; rw [hc, hs, Real.cos_zero, Real.sin_zero]; ring
    rw [heq]; exact mem_of_mem_nhds hU
  have hxy : x ≠ y := fun h ↦ by have h0 := congrFun h 0; norm_num [x, y, oscSol4] at h0
  exact ⟨Ω, Real.pi, oscField4, oscSol4, x, x, y, hΩ_ne, hf_cyc, rfl, hφ₀_cont.continuousOn,
    fun t _ ↦ hφ₀_deriv t, hK_comp, hK_sub, hx_cl, hy_cl, hxy,
    thm4_1_limitSet_constancy_intrinsic hf_cyc rfl hφ₀_cont.continuousOn
      (fun t _ ↦ hφ₀_deriv t) hK_comp hK_sub hx_cl hy_cl hxy⟩

end Witnesses

end Papers.arxiv_2401_08137
