module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ying Wang, Mirko Pasquini, Kévin Colin,
   Håkan Hjalmarsson, "Regret Minimization in Scalar, Static, Non-linear Optimization Problems",
   arXiv:2403.15344 (v2), https://arxiv.org/abs/2403.15344. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2403_15344/README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Order.Filter.Extr
public import PaperLib.Optimization.NonlinearProgramming.KarushKuhnTucker

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Topology.Compactness.Compact
import Papers.arxiv_2403_15344.RegretAndFisher

/-!
# Optimal Exploration Strategies (Lazy vs. Immediate Excitation)

Formalizes Section IV and Appendix B of Wang, Pasquini, Colin, and Hjalmarsson
(`arXiv:2403.15344v2`) under standard Lean axioms:

1. **Excitation families (Definition 1)**: immediate excitation `IsImmediateExcitation`
   (`x_1 > 0` and `x_2 = ⋯ = x_{T-1} = 0`) and lazy excitation `IsLazyExcitation` (`x_k = 0` for
   all `k`).
2. **Reduced exploration optimization problem (eq. (17))**:
   objective function `explorationObjective`, non-negative orthant `feasibleExcitationSet`, and
   compactness-based existence of a global minimizer `exists_isMinOn_explorationObjective`.
3. **Antitone ordering of optimal exploration (Lemma 1)**: `optimal_excitation_antitone`
   (`x_1^* ≥ x_2^* ≥ ⋯ ≥ x_{T-1}^* ≥ 0`), handling both strict adjacent swaps and plateau
   reductions where `i(x_j^*) = i(x_{j+1}^*)`.
4. **KKT necessity via `Optimization.NonlinearProgram` (Appendix B)**: formulation as
   `explorationNLP` on `EuclideanSpace ℝ (Fin (T - 1))`, linear independence constraint
   qualification `explorationNLP_hasLICQ`, and first-order KKT conditions
   `kkt_necessity_explorationObjective` (eqs. (22)–(24)), requiring only right-differentiability
   on `[0, ∞)` (`HasDerivWithinAt`).
5. **Main optimality dichotomy (Theorem 1)**: `optimal_excitation_lazy_or_immediate` (every
   optimal variance sequence is either lazy or immediate, including the boundary case
   `i'(x_1^*) = 0`) and `optimal_excitation_immediate_of_sum_gt_one` (sufficient condition
   eq. (18) guaranteeing immediate excitation).

## Main declarations

- `Papers.arxiv_2403_15344.IsImmediateExcitation`, `IsLazyExcitation`,
  `IsLazyExcitation.not_isImmediateExcitation`, `IsImmediateExcitation.not_isLazyExcitation`.
- `Papers.arxiv_2403_15344.explorationObjective`, `feasibleExcitationSet`,
  `exists_isMinOn_explorationObjective`, `optimal_excitation_antitone`.
- `Papers.arxiv_2403_15344.explorationNLP`, `explorationNLP_hasLICQ`,
  `kkt_necessity_explorationObjective`.
- `Papers.arxiv_2403_15344.optimal_excitation_lazy_or_immediate`,
  `optimal_excitation_immediate_of_sum_gt_one`.

## Source correspondence

Anchored to `main_cdc_latex.tex` (`arXiv:2403.15344v2`):

- Definition 1 (lines 428–442): `IsImmediateExcitation`, `IsLazyExcitation`,
  `IsLazyExcitation.not_isImmediateExcitation`, `IsImmediateExcitation.not_isLazyExcitation`.
- Problem (17) (lines 449–455): `explorationObjective`,
  `feasibleExcitationSet`, `exists_isMinOn_explorationObjective`.
- Lemma 1 (lines 750–764): `optimal_excitation_antitone` (extended to handle flat
  plateaus `i(x_j^*) = i(x_{j+1}^*)` when `x_j^* < x_{j+1}^*` by replacing `x_{j+1}^*` with
  `x_j^*`).
- Appendix B, eqs. (22)–(24) (lines 770–791): `explorationNLP`,
  `explorationNLP_hasLICQ`, `kkt_necessity_explorationObjective`.
- Theorem 1, eq. (18) (lines 445–465, 796–826):
  `optimal_excitation_lazy_or_immediate` (also covering the zero-derivative case `i'(x_1^*) = 0`
  where `λ_k^* = λ_1^* = 1 > 0`), `optimal_excitation_immediate_of_sum_gt_one`.
-/

@[expose] public section

noncomputable section

open Filter Set Optimization
open scoped Topology BigOperators

namespace Papers.arxiv_2403_15344

/-! ### 1. Excitation Families (`\label{def1}`) -/

/-- Immediate excitation (`\label{def1}`): positive exploration variance at the first step
(`x_1 > 0`) and zero exploration variance at all subsequent steps (`x_2 = ⋯ = x_{T-1} = 0`). -/
def IsImmediateExcitation {T : ℕ} (x : Fin (T - 1) → ℝ) : Prop :=
  (∃ h0 : 0 < T - 1, 0 < x ⟨0, h0⟩) ∧ ∀ k : Fin (T - 1), 0 < k.1 → x k = 0

/-- Definitional unfolding of `IsImmediateExcitation`. -/
theorem isImmediateExcitation_def {T : ℕ} (x : Fin (T - 1) → ℝ) :
    IsImmediateExcitation x =
      ((∃ h0 : 0 < T - 1, 0 < x ⟨0, h0⟩) ∧ ∀ k : Fin (T - 1), 0 < k.1 → x k = 0) :=
  rfl

@[simp, grind =] theorem isImmediateExcitation_iff {T : ℕ} (x : Fin (T - 1) → ℝ) :
    IsImmediateExcitation x ↔
      (∃ h0 : 0 < T - 1, 0 < x ⟨0, h0⟩) ∧ ∀ k : Fin (T - 1), 0 < k.1 → x k = 0 :=
  Iff.rfl

/-- Lazy excitation (`\label{def1}`): zero exploration variance at every step
(`x_1 = ⋯ = x_{T-1} = 0`). -/
def IsLazyExcitation {T : ℕ} (x : Fin (T - 1) → ℝ) : Prop :=
  ∀ k : Fin (T - 1), x k = 0

/-- Definitional unfolding of `IsLazyExcitation`. -/
theorem isLazyExcitation_def {T : ℕ} (x : Fin (T - 1) → ℝ) :
    IsLazyExcitation x = ∀ k : Fin (T - 1), x k = 0 :=
  rfl

@[simp, grind =] theorem isLazyExcitation_iff {T : ℕ} (x : Fin (T - 1) → ℝ) :
    IsLazyExcitation x ↔ ∀ k : Fin (T - 1), x k = 0 :=
  Iff.rfl

/-- Lazy excitation and immediate excitation are mutually exclusive. -/
theorem IsLazyExcitation.not_isImmediateExcitation {T : ℕ} {x : Fin (T - 1) → ℝ}
    (hlazy : IsLazyExcitation x) : ¬ IsImmediateExcitation x := by
  rintro ⟨⟨h0, hx0⟩, _⟩
  exact ne_of_gt hx0 (hlazy ⟨0, h0⟩)

/-- Immediate excitation and lazy excitation are mutually exclusive. -/
theorem IsImmediateExcitation.not_isLazyExcitation {T : ℕ} {x : Fin (T - 1) → ℝ}
    (himm : IsImmediateExcitation x) : ¬ IsLazyExcitation x :=
  fun hlazy ↦ hlazy.not_isImmediateExcitation himm

private lemma lazy_or_immediate_of_nonneg_of_tail_zero {T : ℕ} {x : Fin (T - 1) → ℝ}
    (hx_nonneg : ∀ k : Fin (T - 1), 0 ≤ x k)
    (htail : ∀ k : Fin (T - 1), 0 < k.1 → x k = 0) :
    IsLazyExcitation x ∨ IsImmediateExcitation x := by
  by_cases h0 : 0 < T - 1
  · rcases eq_or_lt_of_le (hx_nonneg ⟨0, h0⟩) with hx0 | hx0
    · left
      intro k
      rcases Nat.eq_zero_or_pos k.1 with hk0 | hkpos
      · have hk_eq : k = ⟨0, h0⟩ := Fin.ext hk0
        rw [hk_eq, ← hx0]
      · exact htail k hkpos
    · exact Or.inr ⟨⟨h0, hx0⟩, htail⟩
  · left
    intro k
    exact absurd k.2 (by omega)

/-! ### 2. Reduced Optimization Problem and Existence (`\eqref{eq:optimization_problem_theorem}`) -/

/-- Reduced exploration objective (`\eqref{eq:optimization_problem_theorem}`):
`∑_{t=1}^{T-1} (i₀ + ∑_{s=1}^t i(x_s))⁻¹ + ∑_{t=1}^{T-1} x_t`. -/
def explorationObjective (i : ℝ → ℝ) (i₀ : ℝ) (T : ℕ) (x : Fin (T - 1) → ℝ) : ℝ :=
  (∑ t : Fin (T - 1), 1 / (i₀ + ∑ s ∈ Finset.univ.filter (· ≤ t), i (x s))) +
    ∑ t : Fin (T - 1), x t

/-- Definitional unfolding of `explorationObjective`. -/
theorem explorationObjective_def (i : ℝ → ℝ) (i₀ : ℝ) (T : ℕ) (x : Fin (T - 1) → ℝ) :
    explorationObjective i i₀ T x =
      (∑ t : Fin (T - 1), 1 / (i₀ + ∑ s ∈ Finset.univ.filter (· ≤ t), i (x s))) +
        ∑ t : Fin (T - 1), x t :=
  rfl

@[simp, grind =] theorem explorationObjective_apply (i : ℝ → ℝ) (i₀ : ℝ) (T : ℕ)
    (x : Fin (T - 1) → ℝ) :
    explorationObjective i i₀ T x =
      (∑ t : Fin (T - 1), 1 / (i₀ + ∑ s ∈ Finset.univ.filter (· ≤ t), i (x s))) +
        ∑ t : Fin (T - 1), x t :=
  rfl

/-- Feasible set `{x ∈ ℝ^{T-1} | ∀ k, 0 ≤ x k}` for `\eqref{eq:optimization_problem_theorem}`. -/
def feasibleExcitationSet (T : ℕ) : Set (Fin (T - 1) → ℝ) :=
  {x | ∀ k, 0 ≤ x k}

/-- Definitional unfolding of `feasibleExcitationSet`. -/
theorem feasibleExcitationSet_def (T : ℕ) :
    feasibleExcitationSet T = {x | ∀ k, 0 ≤ x k} :=
  rfl

@[simp, grind =] theorem mem_feasibleExcitationSet_iff {T : ℕ} {x : Fin (T - 1) → ℝ} :
    x ∈ feasibleExcitationSet T ↔ ∀ k, 0 ≤ x k :=
  Iff.rfl

private lemma info_denom_pos {i : ℝ → ℝ} {i₀ : ℝ} (hi₀ : 0 < i₀)
    (hi_nonneg : ∀ x ∈ Ici (0 : ℝ), 0 ≤ i x) {T : ℕ} {x : Fin (T - 1) → ℝ}
    (hx : ∀ k, 0 ≤ x k) (t : Fin (T - 1)) :
    0 < i₀ + ∑ s ∈ Finset.univ.filter (· ≤ t), i (x s) :=
  add_pos_of_pos_of_nonneg hi₀
    (Finset.sum_nonneg fun s _ ↦ hi_nonneg (x s) (hx s))

private lemma continuousOn_sum {α ι : Type*} [TopologicalSpace α] (S : Set α)
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ j ∈ s, ContinuousOn (f j) S) :
    ContinuousOn (fun x ↦ ∑ j ∈ s, f j x) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | @insert a s' ha ih =>
    have hfun : (fun x ↦ ∑ j ∈ insert a s', f j x) = fun x ↦ f a x + ∑ j ∈ s', f j x := by
      ext x; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s')).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma continuousOn_explorationObjective {i : ℝ → ℝ} {i₀ : ℝ} (hi₀ : 0 < i₀)
    (hi_nonneg : ∀ x ∈ Ici (0 : ℝ), 0 ≤ i x) (hi_cont : ContinuousOn i (Ici 0)) (T : ℕ) :
    ContinuousOn (explorationObjective i i₀ T) (feasibleExcitationSet T) := by
  have hcoord : ∀ s : Fin (T - 1),
      ContinuousOn (fun x : Fin (T - 1) → ℝ ↦ i (x s)) (feasibleExcitationSet T) := fun s ↦
    hi_cont.comp (continuous_apply s).continuousOn fun x hx ↦ hx s
  have hfirst : ContinuousOn
      (fun x : Fin (T - 1) → ℝ ↦
        ∑ t : Fin (T - 1), 1 / (i₀ + ∑ s ∈ Finset.univ.filter (· ≤ t), i (x s)))
      (feasibleExcitationSet T) := by
    refine continuousOn_sum (feasibleExcitationSet T) Finset.univ fun t _ ↦ ?_
    refine continuousOn_const.div ?_ fun x hx ↦ ne_of_gt (info_denom_pos hi₀ hi_nonneg hx t)
    exact continuousOn_const.add
      (continuousOn_sum (feasibleExcitationSet T) _ fun s _ ↦ hcoord s)
  have hsecond : ContinuousOn (fun x : Fin (T - 1) → ℝ ↦ ∑ t : Fin (T - 1), x t)
      (feasibleExcitationSet T) :=
    continuousOn_sum (feasibleExcitationSet T) Finset.univ fun t _ ↦
      (continuous_apply t).continuousOn
  exact hfirst.add hsecond

/-- **Existence of a global minimizer** for `\eqref{eq:optimization_problem_theorem}`: when
`i₀ > 0` and `i` is non-negative and continuous on `[0, ∞)`, `explorationObjective i i₀ T`
attains its minimum on `feasibleExcitationSet T` by coercivity and compactness. -/
theorem exists_isMinOn_explorationObjective {i : ℝ → ℝ} {i₀ : ℝ} (hi₀ : 0 < i₀)
    (hi_nonneg : ∀ x ∈ Ici (0 : ℝ), 0 ≤ i x) (hi_cont : ContinuousOn i (Ici 0)) (T : ℕ) :
    ∃ xStar ∈ feasibleExcitationSet T,
      IsMinOn (explorationObjective i i₀ T) (feasibleExcitationSet T) xStar := by
  have h0_feas : (0 : Fin (T - 1) → ℝ) ∈ feasibleExcitationSet T := fun _ ↦ le_rfl
  let M : ℝ := explorationObjective i i₀ T 0
  have hM_nonneg : 0 ≤ M := by
    dsimp only [M]
    rw [explorationObjective_apply]
    refine add_nonneg (Finset.sum_nonneg fun t _ ↦ ?_) (by simp)
    exact one_div_nonneg.2 (le_of_lt (info_denom_pos hi₀ hi_nonneg h0_feas t))
  let K : Set (Fin (T - 1) → ℝ) := univ.pi fun _ ↦ Icc (0 : ℝ) M
  have hK_compact : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have h0_mem_K : (0 : Fin (T - 1) → ℝ) ∈ K := fun _ _ ↦ ⟨le_rfl, hM_nonneg⟩
  have hK_sub : K ⊆ feasibleExcitationSet T := fun x hx k ↦ (hx k trivial).1
  obtain ⟨xStar, hxStar_K, hxStar_min⟩ :=
    hK_compact.exists_isMinOn ⟨0, h0_mem_K⟩
      ((continuousOn_explorationObjective hi₀ hi_nonneg hi_cont T).mono hK_sub)
  refine ⟨xStar, hK_sub hxStar_K, fun x hx ↦ ?_⟩
  by_cases hle : explorationObjective i i₀ T x ≤ M
  · refine hxStar_min fun k _ ↦ ⟨hx k, ?_⟩
    have hfirst_nonneg :
        0 ≤ ∑ t : Fin (T - 1), 1 / (i₀ + ∑ s ∈ Finset.univ.filter (· ≤ t), i (x s)) :=
      Finset.sum_nonneg fun t _ ↦
        one_div_nonneg.2 (le_of_lt (info_denom_pos hi₀ hi_nonneg hx t))
    have hsingle : x k ≤ ∑ t : Fin (T - 1), x t :=
      Finset.single_le_sum (fun t _ ↦ hx t) (Finset.mem_univ k)
    rw [explorationObjective_apply] at hle
    linarith
  · push Not at hle
    exact le_trans (hxStar_min h0_mem_K) (le_of_lt hle)

/-! ### 3. Antitone Ordering of Optimal Exploration (`\label{lemma1}`) -/

private lemma sum_filter_le_swap_eq_of_lt {T : ℕ} {u v t : Fin (T - 1)}
    (huv : u < v) (htu : t < u) (f : Fin (T - 1) → ℝ) :
    ∑ s ∈ Finset.univ.filter (· ≤ t), f (Equiv.swap u v s) =
      ∑ s ∈ Finset.univ.filter (· ≤ t), f s := by
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hst : s ≤ t := (Finset.mem_filter.1 hs).2
  have hsu : s ≠ u := ne_of_lt (lt_of_le_of_lt hst htu)
  have hsv : s ≠ v := ne_of_lt (lt_of_le_of_lt hst (lt_trans htu huv))
  rw [Equiv.swap_apply_of_ne_of_ne hsu hsv]

private lemma sum_filter_le_swap_eq_of_ge {T : ℕ} {u v t : Fin (T - 1)}
    (huv : u < v) (hvt : v ≤ t) (f : Fin (T - 1) → ℝ) :
    ∑ s ∈ Finset.univ.filter (· ≤ t), f (Equiv.swap u v s) =
      ∑ s ∈ Finset.univ.filter (· ≤ t), f s := by
  refine Finset.sum_bij (fun s _ ↦ Equiv.swap u v s)
    (fun s hs ↦ ?_) (fun _ _ _ _ h ↦ (Equiv.swap u v).injective h)
    (fun s hs ↦ ⟨Equiv.swap u v s, ?_, Equiv.swap_apply_self u v s⟩)
    (fun _ _ ↦ rfl)
  · have hst : s ≤ t := (Finset.mem_filter.1 hs).2
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    by_cases hsu : s = u
    · subst hsu; rw [Equiv.swap_apply_left]; exact hvt
    · by_cases hsv : s = v
      · subst hsv; rw [Equiv.swap_apply_right]; exact le_trans (le_of_lt huv) hvt
      · rw [Equiv.swap_apply_of_ne_of_ne hsu hsv]; exact hst
  · have hst : s ≤ t := (Finset.mem_filter.1 hs).2
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    by_cases hsu : s = u
    · subst hsu; rw [Equiv.swap_apply_left]; exact hvt
    · by_cases hsv : s = v
      · subst hsv; rw [Equiv.swap_apply_right]; exact le_trans (le_of_lt huv) hvt
      · rw [Equiv.swap_apply_of_ne_of_ne hsu hsv]; exact hst

private lemma sum_filter_le_at_left_lt_swap {T : ℕ} {u v : Fin (T - 1)}
    (huv : u < v) {f : Fin (T - 1) → ℝ} (hf : f u < f v) :
    ∑ s ∈ Finset.univ.filter (· ≤ u), f s <
      ∑ s ∈ Finset.univ.filter (· ≤ u), f (Equiv.swap u v s) := by
  have hsplit : Finset.univ.filter (· ≤ u) = insert u (Finset.univ.filter (· < u)) := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    exact le_iff_eq_or_lt
  have hnot_mem : u ∉ Finset.univ.filter (· < u) := by simp
  rw [hsplit, Finset.sum_insert hnot_mem, Finset.sum_insert hnot_mem, Equiv.swap_apply_left]
  have hrest : ∑ s ∈ Finset.univ.filter (· < u), f (Equiv.swap u v s) =
      ∑ s ∈ Finset.univ.filter (· < u), f s := by
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hsu : s < u := (Finset.mem_filter.1 hs).2
    rw [Equiv.swap_apply_of_ne_of_ne (ne_of_lt hsu) (ne_of_lt (lt_trans hsu huv))]
  rw [hrest]
  linarith

/-- **Lemma 1 (`\label{lemma1}`)**: when `i₀ > 0` and `i` is non-negative and monotonically
increasing on `[0, ∞)`, every optimal exploration variance vector `xStar` is antitone
(`x_1^* ≥ x_2^* ≥ ⋯ ≥ x_{T-1}^* ≥ 0`). -/
theorem optimal_excitation_antitone {i : ℝ → ℝ} {i₀ : ℝ} (hi₀ : 0 < i₀)
    (hi_nonneg : ∀ x ∈ Ici (0 : ℝ), 0 ≤ i x) (hi_mono : MonotoneOn i (Ici 0))
    {T : ℕ} {xStar : Fin (T - 1) → ℝ} (hxStar_feas : xStar ∈ feasibleExcitationSet T)
    (hxStar_min : IsMinOn (explorationObjective i i₀ T) (feasibleExcitationSet T) xStar) :
    Antitone xStar := by
  have hadj : ∀ (j : ℕ) (hj1 : j + 1 < T - 1),
      xStar ⟨j + 1, hj1⟩ ≤ xStar ⟨j, by omega⟩ := by
    intro j hj1
    by_contra hlt
    push Not at hlt
    let u : Fin (T - 1) := ⟨j, by omega⟩
    let v : Fin (T - 1) := ⟨j + 1, hj1⟩
    have huv : u < v := Nat.lt_succ_self j
    have hile : i (xStar u) ≤ i (xStar v) :=
      hi_mono (hxStar_feas u) (hxStar_feas v) (le_of_lt hlt)
    rcases lt_or_eq_of_le hile with hilt | hieq
    · let σ := Equiv.swap u v
      let xTilde : Fin (T - 1) → ℝ := fun k ↦ xStar (σ k)
      have hxTilde_feas : xTilde ∈ feasibleExcitationSet T := fun k ↦ hxStar_feas (σ k)
      have hlin : ∑ t : Fin (T - 1), xTilde t = ∑ t : Fin (T - 1), xStar t :=
        Equiv.sum_comp σ xStar
      have hterm_le : ∀ t : Fin (T - 1),
          1 / (i₀ + ∑ s ∈ Finset.univ.filter (· ≤ t), i (xTilde s)) ≤
            1 / (i₀ + ∑ s ∈ Finset.univ.filter (· ≤ t), i (xStar s)) := by
        intro t
        have hpos : 0 < i₀ + ∑ s ∈ Finset.univ.filter (· ≤ t), i (xStar s) :=
          info_denom_pos hi₀ hi_nonneg hxStar_feas t
        refine one_div_le_one_div_of_le hpos (by
          rcases lt_trichotomy t u with htu | rfl | hut
          · have heq := sum_filter_le_swap_eq_of_lt huv htu (fun k ↦ i (xStar k))
            linarith
          · have hlt_u := sum_filter_le_at_left_lt_swap huv (f := fun k ↦ i (xStar k)) hilt
            linarith
          · have hvt : v ≤ t := Nat.succ_le_of_lt hut
            have heq := sum_filter_le_swap_eq_of_ge huv hvt (fun k ↦ i (xStar k))
            linarith)
      have hterm_lt :
          1 / (i₀ + ∑ s ∈ Finset.univ.filter (· ≤ u), i (xTilde s)) <
            1 / (i₀ + ∑ s ∈ Finset.univ.filter (· ≤ u), i (xStar s)) :=
        one_div_lt_one_div_of_lt (info_denom_pos hi₀ hi_nonneg hxStar_feas u)
          (by have hlt_u := sum_filter_le_at_left_lt_swap huv (f := fun k ↦ i (xStar k)) hilt
              linarith)
      have hsum_lt :
          ∑ t : Fin (T - 1), 1 / (i₀ + ∑ s ∈ Finset.univ.filter (· ≤ t), i (xTilde s)) <
            ∑ t : Fin (T - 1), 1 / (i₀ + ∑ s ∈ Finset.univ.filter (· ≤ t), i (xStar s)) :=
        Finset.sum_lt_sum (fun t _ ↦ hterm_le t) ⟨u, Finset.mem_univ u, hterm_lt⟩
      have hobj_lt : explorationObjective i i₀ T xTilde < explorationObjective i i₀ T xStar := by
        rw [explorationObjective_apply, explorationObjective_apply, hlin]
        linarith
      exact not_lt_of_ge (hxStar_min hxTilde_feas) hobj_lt
    · let xFlat : Fin (T - 1) → ℝ := Function.update xStar v (xStar u)
      have hxFlat_feas : xFlat ∈ feasibleExcitationSet T := by
        intro k
        by_cases hk : k = v
        · subst hk; simp [xFlat, hxStar_feas u]
        · simp [xFlat, hk, hxStar_feas k]
      have hi_eq : ∀ s : Fin (T - 1), i (xFlat s) = i (xStar s) := by
        intro s
        by_cases hs : s = v
        · subst hs; simp [xFlat, hieq]
        · simp [xFlat, hs]
      have hfirst_eq :
          ∑ t : Fin (T - 1), 1 / (i₀ + ∑ s ∈ Finset.univ.filter (· ≤ t), i (xFlat s)) =
            ∑ t : Fin (T - 1), 1 / (i₀ + ∑ s ∈ Finset.univ.filter (· ≤ t), i (xStar s)) := by
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        congr 2
        exact Finset.sum_congr rfl fun s _ ↦ hi_eq s
      have hlin_lt : ∑ t : Fin (T - 1), xFlat t < ∑ t : Fin (T - 1), xStar t := by
        refine Finset.sum_lt_sum (fun t _ ↦ ?_) ⟨v, Finset.mem_univ v, ?_⟩
        · by_cases ht : t = v
          · subst ht; dsimp only [xFlat]; rw [Function.update_self]; exact le_of_lt hlt
          · simp [xFlat, ht]
        · simpa [xFlat] using hlt
      have hobj_lt : explorationObjective i i₀ T xFlat < explorationObjective i i₀ T xStar := by
        rw [explorationObjective_apply, explorationObjective_apply, hfirst_eq]
        linarith
      exact not_lt_of_ge (hxStar_min hxFlat_feas) hobj_lt
  intro a b hab
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hab
  induction d generalizing b with
  | zero =>
    have heq : a = b := Fin.ext (by omega)
    subst heq; exact le_rfl
  | succ d ih =>
    let b' : Fin (T - 1) := ⟨a.1 + d, by omega⟩
    have hb_eq : b = ⟨(a.1 + d) + 1, by omega⟩ := Fin.ext hd
    rw [hb_eq]
    exact le_trans (hadj (a.1 + d) (by omega))
      (ih (Fin.le_def.2 (Nat.le_add_right a.1 d)) rfl)

/-! ### 4. KKT Necessity via `Optimization.NonlinearProgram` (`\label{sec:app2}`) -/

/-- Nonlinear programming formulation of `\eqref{eq:optimization_problem_theorem}` on
`EuclideanSpace ℝ (Fin (T - 1))` with no equality constraints and coordinate lower bounds
`0 ≤ x k`. -/
def explorationNLP (i : ℝ → ℝ) (i₀ : ℝ) (T : ℕ) :
    NonlinearProgram (EuclideanSpace ℝ (Fin (T - 1))) Empty (Fin (T - 1)) where
  obj := fun x ↦ explorationObjective i i₀ T (fun k ↦ x k)
  eqCon := fun e _ ↦ Empty.elim e
  ineqCon := fun k x ↦ x k

/-- Definitional unfolding of `explorationNLP`. -/
theorem explorationNLP_def (i : ℝ → ℝ) (i₀ : ℝ) (T : ℕ) :
    explorationNLP i i₀ T =
      ⟨fun x ↦ explorationObjective i i₀ T (fun k ↦ x k),
       fun e _ ↦ Empty.elim e, fun k x ↦ x k⟩ :=
  rfl

@[simp, grind =] theorem explorationNLP_obj (i : ℝ → ℝ) (i₀ : ℝ) (T : ℕ)
    (x : EuclideanSpace ℝ (Fin (T - 1))) :
    (explorationNLP i i₀ T).obj x = explorationObjective i i₀ T (fun k ↦ x k) :=
  rfl

@[simp, grind =] theorem explorationNLP_eqCon (i : ℝ → ℝ) (i₀ : ℝ) (T : ℕ) (e : Empty)
    (x : EuclideanSpace ℝ (Fin (T - 1))) :
    (explorationNLP i i₀ T).eqCon e x = Empty.elim e :=
  rfl

@[simp, grind =] theorem explorationNLP_ineqCon (i : ℝ → ℝ) (i₀ : ℝ) (T : ℕ) (k : Fin (T - 1))
    (x : EuclideanSpace ℝ (Fin (T - 1))) :
    (explorationNLP i i₀ T).ineqCon k x = x k :=
  rfl

private noncomputable def coordProj {T : ℕ} (k : Fin (T - 1)) :
    StrongDual ℝ (EuclideanSpace ℝ (Fin (T - 1))) :=
  EuclideanSpace.proj (𝕜 := ℝ) k

private lemma coordProj_apply {T : ℕ} (k : Fin (T - 1))
    (x : EuclideanSpace ℝ (Fin (T - 1))) :
    coordProj k x = x k :=
  rfl

private lemma fderiv_ineqCon_explorationNLP (i : ℝ → ℝ) (i₀ : ℝ) (T : ℕ) (k : Fin (T - 1))
    (x : EuclideanSpace ℝ (Fin (T - 1))) :
    fderiv ℝ ((explorationNLP i i₀ T).ineqCon k) x = coordProj k :=
  (coordProj k).hasFDerivAt.fderiv

private lemma hasStrictFDerivAt_ineqCon_explorationNLP (i : ℝ → ℝ) (i₀ : ℝ) (T : ℕ)
    (k : Fin (T - 1)) (x : EuclideanSpace ℝ (Fin (T - 1))) :
    HasStrictFDerivAt ((explorationNLP i i₀ T).ineqCon k)
      (fderiv ℝ ((explorationNLP i i₀ T).ineqCon k) x) x := by
  rw [fderiv_ineqCon_explorationNLP]
  exact (coordProj k).hasStrictFDerivAt

/-- Linear independence constraint qualification (`HasLICQ`) holds at every point
`x : EuclideanSpace ℝ (Fin (T - 1))` for `explorationNLP`, since the active constraint
gradients are a subset of the canonical coordinate projections. -/
theorem explorationNLP_hasLICQ (i : ℝ → ℝ) (i₀ : ℝ) (T : ℕ)
    (x : EuclideanSpace ℝ (Fin (T - 1))) :
    (explorationNLP i i₀ T).HasLICQ x := by
  rw [(explorationNLP i i₀ T).hasLICQ_iff_forall_sum_eq_zero x]
  intro μ lam _ hsum
  refine ⟨funext fun e ↦ Empty.elim e, funext fun k ↦ ?_⟩
  let vk : EuclideanSpace ℝ (Fin (T - 1)) :=
    WithLp.toLp 2 (Pi.single (M := fun _ ↦ ℝ) k (1 : ℝ))
  have heval := congr_arg (fun L : StrongDual ℝ (EuclideanSpace ℝ (Fin (T - 1))) ↦ L vk) hsum
  simp only [Fintype.sum_empty, zero_add, fderiv_ineqCon_explorationNLP,
    sum_apply, smul_apply, coordProj_apply, zero_apply, smul_eq_mul] at heval
  have hvk : ∀ j : Fin (T - 1), vk j = Pi.single (M := fun _ ↦ ℝ) k (1 : ℝ) j := fun _ ↦ rfl
  simp only [hvk] at heval
  rw [Finset.sum_eq_single k (fun j _ hj ↦ by simp [hj])
    (fun hk_mem ↦ absurd (Finset.mem_univ k) hk_mem), Pi.single_eq_same, mul_one] at heval
  exact heval

private lemma hasFDerivAt_explorationNLP_obj {i i' : ℝ → ℝ} {i₀ : ℝ} (hi₀ : 0 < i₀)
    (hi_nonneg : ∀ x ∈ Ici (0 : ℝ), 0 ≤ i x)
    (hi_deriv : ∀ x ∈ Ici (0 : ℝ), HasDerivAt i (i' x) x)
    {T : ℕ} {x : EuclideanSpace ℝ (Fin (T - 1))} (hx : ∀ k, 0 ≤ x k) :
    HasFDerivAt (explorationNLP i i₀ T).obj
      ((∑ t : Fin (T - 1),
          -((i₀ + ∑ s ∈ Finset.univ.filter (· ≤ t), i (x s)) ^ 2)⁻¹ •
            ∑ s ∈ Finset.univ.filter (· ≤ t), i' (x s) • coordProj s) +
        ∑ t : Fin (T - 1), coordProj t) x := by
  have hcoord : ∀ s : Fin (T - 1),
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin (T - 1)) ↦ i (y s))
        (i' (x s) • coordProj s) x := fun s ↦
    (hi_deriv (x s) (hx s)).comp_hasFDerivAt x (coordProj s).hasFDerivAt
  have hterm : ∀ t : Fin (T - 1),
      HasFDerivAt
        (fun y : EuclideanSpace ℝ (Fin (T - 1)) ↦
          1 / (i₀ + ∑ s ∈ Finset.univ.filter (· ≤ t), i (y s)))
        (-((i₀ + ∑ s ∈ Finset.univ.filter (· ≤ t), i (x s)) ^ 2)⁻¹ •
          ∑ s ∈ Finset.univ.filter (· ≤ t), i' (x s) • coordProj s) x := by
    intro t
    have hden : HasFDerivAt
        (fun y : EuclideanSpace ℝ (Fin (T - 1)) ↦
          i₀ + ∑ s ∈ Finset.univ.filter (· ≤ t), i (y s))
        (∑ s ∈ Finset.univ.filter (· ≤ t), i' (x s) • coordProj s) x :=
      (HasFDerivAt.fun_sum fun s _ ↦ hcoord s).const_add i₀
    have hne : i₀ + ∑ s ∈ Finset.univ.filter (· ≤ t), i (x s) ≠ 0 :=
      ne_of_gt (info_denom_pos hi₀ hi_nonneg hx t)
    convert (hasDerivAt_inv hne).comp_hasFDerivAt x hden using 1
    ext y
    simp [one_div]
  have hfirst : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin (T - 1)) ↦
        ∑ t : Fin (T - 1), 1 / (i₀ + ∑ s ∈ Finset.univ.filter (· ≤ t), i (y s)))
      (∑ t : Fin (T - 1),
        -((i₀ + ∑ s ∈ Finset.univ.filter (· ≤ t), i (x s)) ^ 2)⁻¹ •
          ∑ s ∈ Finset.univ.filter (· ≤ t), i' (x s) • coordProj s) x :=
    HasFDerivAt.fun_sum fun t _ ↦ hterm t
  have hsecond : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin (T - 1)) ↦ ∑ t : Fin (T - 1), y t)
      (∑ t : Fin (T - 1), coordProj t) x :=
    HasFDerivAt.fun_sum fun t _ ↦ (coordProj t).hasFDerivAt
  have htotal : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin (T - 1)) ↦
        (∑ t : Fin (T - 1), 1 / (i₀ + ∑ s ∈ Finset.univ.filter (· ≤ t), i (y s))) +
          ∑ t : Fin (T - 1), y t)
      ((∑ t : Fin (T - 1),
          -((i₀ + ∑ s ∈ Finset.univ.filter (· ≤ t), i (x s)) ^ 2)⁻¹ •
            ∑ s ∈ Finset.univ.filter (· ≤ t), i' (x s) • coordProj s) +
        ∑ t : Fin (T - 1), coordProj t) x :=
    hfirst.add hsecond
  exact htotal

private def rightTangentExt (i i' : ℝ → ℝ) (y : ℝ) : ℝ :=
  if 0 ≤ y then i y else i' 0 * y + i 0

private lemma rightTangentExt_of_nonneg (i i' : ℝ → ℝ) {y : ℝ} (hy : 0 ≤ y) :
    rightTangentExt i i' y = i y := by
  simp [rightTangentExt, hy]

private lemma hasDerivAt_rightTangentExt {i i' : ℝ → ℝ}
    (hi_deriv : ∀ x ∈ Ici (0 : ℝ), HasDerivWithinAt i (i' x) (Ici 0) x)
    {x : ℝ} (hx : x ∈ Ici (0 : ℝ)) :
    HasDerivAt (rightTangentExt i i') (i' x) x := by
  rcases eq_or_lt_of_le (mem_Ici.1 hx) with rfl | hx_pos
  · have hright : HasDerivWithinAt (rightTangentExt i i') (i' 0) (Ici 0) 0 :=
      (hi_deriv 0 le_rfl).congr (fun z hz ↦ rightTangentExt_of_nonneg i i' hz)
        (rightTangentExt_of_nonneg i i' le_rfl)
    have hlin : HasDerivAt (fun z : ℝ ↦ i' 0 * z + i 0) (i' 0) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (i' 0)).add_const (i 0)
    have hleft : HasDerivWithinAt (rightTangentExt i i') (i' 0) (Iic 0) 0 := by
      refine hlin.hasDerivWithinAt.congr (fun z hz ↦ ?_) (by simp [rightTangentExt])
      by_cases h0 : 0 ≤ z
      · have hz0 : z = 0 := le_antisymm (mem_Iic.1 hz) h0
        subst hz0
        simp [rightTangentExt]
      · simp [rightTangentExt, h0]
    have huniv : Iic (0 : ℝ) ∪ Ici (0 : ℝ) = univ := by
      ext z; simp
    have hsup : 𝓝[Iic (0 : ℝ)] 0 ⊔ 𝓝[Ici (0 : ℝ)] 0 = 𝓝 0 := by
      rw [← nhdsWithin_union, huniv, nhdsWithin_univ]
    rw [hasDerivAt_iff_tendsto]
    have h := (hasDerivWithinAt_iff_tendsto.1 hleft).sup (hasDerivWithinAt_iff_tendsto.1 hright)
    rwa [hsup] at h
  · have hmem : Ici (0 : ℝ) ∈ 𝓝 x := Ici_mem_nhds hx_pos
    have hd : HasDerivAt i (i' x) x := (hi_deriv x hx).hasDerivAt hmem
    exact hd.congr_of_eventuallyEq
      (eventually_of_mem hmem fun z hz ↦ rightTangentExt_of_nonneg i i' hz)

/-- **First-order KKT necessity conditions (Appendix B, eqs. (22)–(24))**:
deduced directly from `Optimization.NonlinearProgram.exists_isKKTPoint_of_isLocalMinOn_hasLICQ`
via a tangent-line extension at `0`, requiring only right-differentiability (`HasDerivWithinAt`)
on `[0, ∞)`. At any minimizer `xStar ∈ feasibleExcitationSet T`, the dual multiplier
`λ_k^* = 1 - ∑_{t=k}^{T-1} i'(x_k^*) / (i₀ + ∑_{s=1}^t i(x_s^*))^2` satisfies `λ_k^* ≥ 0` and
complementary slackness `λ_k^* x_k^* = 0` for every `k`. -/
theorem kkt_necessity_explorationObjective {i i' : ℝ → ℝ} {i₀ : ℝ} (hi₀ : 0 < i₀)
    (hi_nonneg : ∀ x ∈ Ici (0 : ℝ), 0 ≤ i x)
    (hi_deriv : ∀ x ∈ Ici (0 : ℝ), HasDerivWithinAt i (i' x) (Ici 0) x)
    {T : ℕ} {xStar : Fin (T - 1) → ℝ} (hxStar_feas : xStar ∈ feasibleExcitationSet T)
    (hxStar_min : IsMinOn (explorationObjective i i₀ T) (feasibleExcitationSet T) xStar)
    (k : Fin (T - 1)) :
    (0 ≤ 1 - ∑ t ∈ Finset.univ.filter (k ≤ ·),
      i' (xStar k) / (i₀ + ∑ s ∈ Finset.univ.filter (· ≤ t), i (xStar s)) ^ 2) ∧
    ((1 - ∑ t ∈ Finset.univ.filter (k ≤ ·),
      i' (xStar k) / (i₀ + ∑ s ∈ Finset.univ.filter (· ≤ t), i (xStar s)) ^ 2) *
      xStar k = 0) := by
  let iExt := rightTangentExt i i'
  have hiExt_nonneg : ∀ z ∈ Ici (0 : ℝ), 0 ≤ iExt z := fun z hz ↦ by
    change 0 ≤ rightTangentExt i i' z
    rw [rightTangentExt_of_nonneg i i' hz]
    exact hi_nonneg z hz
  have hiExt_deriv : ∀ z ∈ Ici (0 : ℝ), HasDerivAt iExt (i' z) z := fun z hz ↦
    hasDerivAt_rightTangentExt hi_deriv hz
  have hobj_eq : ∀ y ∈ feasibleExcitationSet T,
      explorationObjective iExt i₀ T y = explorationObjective i i₀ T y := by
    intro y hy
    simp only [explorationObjective_apply]
    congr 1
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    congr 2
    refine Finset.sum_congr rfl fun s _ ↦ rightTangentExt_of_nonneg i i' (hy s)
  have hxStar_min_ext :
      IsMinOn (explorationObjective iExt i₀ T) (feasibleExcitationSet T) xStar := by
    intro y hy
    change explorationObjective iExt i₀ T xStar ≤ explorationObjective iExt i₀ T y
    rw [hobj_eq xStar hxStar_feas, hobj_eq y hy]
    exact hxStar_min hy
  let P := explorationNLP iExt i₀ T
  let x : EuclideanSpace ℝ (Fin (T - 1)) := WithLp.toLp 2 xStar
  have hx_coord : ∀ j : Fin (T - 1), x j = xStar j := fun j ↦ by simp [x]
  have hx_feas : P.IsFeasible x :=
    ⟨fun e ↦ Empty.elim e, fun j ↦ by simp [P, hx_coord, hxStar_feas j]⟩
  have hx_min : IsLocalMinOn P.obj P.feasibleSet x :=
    IsMinOn.isLocalMinOn fun y hy ↦ hxStar_min_ext fun j ↦ by simpa [P] using hy.2 j
  have hfderiv := hasFDerivAt_explorationNLP_obj hi₀ hiExt_nonneg hiExt_deriv
    (fun j ↦ by rw [hx_coord]; exact hxStar_feas j)
  obtain ⟨μ, lam, hkkt⟩ := P.exists_isKKTPoint_of_isLocalMinOn_hasLICQ hx_feas hx_min
    hfderiv.differentiableAt (fun e ↦ Empty.elim e)
    (fun j ↦ hasStrictFDerivAt_ineqCon_explorationNLP iExt i₀ T j x)
    (explorationNLP_hasLICQ iExt i₀ T x)
  let vk : EuclideanSpace ℝ (Fin (T - 1)) :=
    WithLp.toLp 2 (Pi.single (M := fun _ ↦ ℝ) k (1 : ℝ))
  have hvk : ∀ j : Fin (T - 1), vk j = Pi.single (M := fun _ ↦ ℝ) k (1 : ℝ) j := fun _ ↦ rfl
  have hstat := congr_arg (fun L : StrongDual ℝ (EuclideanSpace ℝ (Fin (T - 1))) ↦ L vk)
    hkkt.stationarity
  rw [hfderiv.fderiv] at hstat
  simp only [P, fderiv_ineqCon_explorationNLP, Fintype.sum_empty, sub_zero, sub_apply, add_apply,
    sum_apply, smul_apply, coordProj_apply, zero_apply, smul_eq_mul, hx_coord, hvk] at hstat
  have hlin_vk : ∑ t : Fin (T - 1), Pi.single (M := fun _ ↦ ℝ) k (1 : ℝ) t = 1 := by
    rw [Finset.sum_eq_single k (fun t _ ht ↦ by simp [ht])
      (fun hk_mem ↦ absurd (Finset.mem_univ k) hk_mem), Pi.single_eq_same]
  have hlam_vk : ∑ j : Fin (T - 1), lam j * Pi.single (M := fun _ ↦ ℝ) k (1 : ℝ) j = lam k := by
    rw [Finset.sum_eq_single k (fun j _ hj ↦ by simp [hj])
      (fun hk_mem ↦ absurd (Finset.mem_univ k) hk_mem), Pi.single_eq_same, mul_one]
  have hterm_vk : ∀ t : Fin (T - 1),
      -((i₀ + ∑ s ∈ Finset.univ.filter (· ≤ t), iExt (xStar s)) ^ 2)⁻¹ *
        ∑ s ∈ Finset.univ.filter (· ≤ t),
          i' (xStar s) * Pi.single (M := fun _ ↦ ℝ) k (1 : ℝ) s =
      if k ≤ t then
        -(i' (xStar k) / (i₀ + ∑ s ∈ Finset.univ.filter (· ≤ t), iExt (xStar s)) ^ 2)
      else 0 := by
    intro t
    by_cases hkt : k ≤ t
    · have hinner :
          ∑ s ∈ Finset.univ.filter (· ≤ t),
            i' (xStar s) * Pi.single (M := fun _ ↦ ℝ) k (1 : ℝ) s = i' (xStar k) := by
        rw [Finset.sum_eq_single k (fun s _ hsk ↦ by simp [hsk])
          (fun hk_mem ↦ absurd (Finset.mem_filter.2 ⟨Finset.mem_univ k, hkt⟩) hk_mem),
          Pi.single_eq_same, mul_one]
      rw [hinner, ite_eq_left_iff.mpr fun hnot ↦ absurd hkt hnot]
      ring
    · have hinner :
          ∑ s ∈ Finset.univ.filter (· ≤ t),
            i' (xStar s) * Pi.single (M := fun _ ↦ ℝ) k (1 : ℝ) s = 0 :=
        Finset.sum_eq_zero fun s hs ↦ by
          have hsk : s ≠ k := fun h ↦ hkt (h ▸ (Finset.mem_filter.1 hs).2)
          simp [hsk]
      rw [hinner, ite_eq_right_iff.mpr fun hle ↦ absurd hle hkt]
      simp
  have hsum_vk :
      (∑ t : Fin (T - 1),
        -((i₀ + ∑ s ∈ Finset.univ.filter (· ≤ t), iExt (xStar s)) ^ 2)⁻¹ *
          ∑ s ∈ Finset.univ.filter (· ≤ t),
            i' (xStar s) * Pi.single (M := fun _ ↦ ℝ) k (1 : ℝ) s) =
      -(∑ t ∈ Finset.univ.filter (k ≤ ·),
        i' (xStar k) / (i₀ + ∑ s ∈ Finset.univ.filter (· ≤ t), iExt (xStar s)) ^ 2) := by
    simp_rw [hterm_vk, ← Finset.sum_filter, Finset.sum_neg_distrib]
  rw [hsum_vk, hlin_vk, hlam_vk] at hstat
  have hiExt_xStar : ∀ s : Fin (T - 1), iExt (xStar s) = i (xStar s) := fun s ↦
    rightTangentExt_of_nonneg i i' (hxStar_feas s)
  simp_rw [hiExt_xStar] at hstat
  have hlam_eq : lam k = 1 - ∑ t ∈ Finset.univ.filter (k ≤ ·),
      i' (xStar k) / (i₀ + ∑ s ∈ Finset.univ.filter (· ≤ t), i (xStar s)) ^ 2 := by
    linarith
  refine ⟨?_, ?_⟩
  · rw [← hlam_eq]
    exact hkkt.2.1 k
  · rw [← hlam_eq]
    simpa [P, explorationNLP_ineqCon, hx_coord] using hkkt.compl_slackness k

/-! ### 5. Main Optimality Theorem (Theorem 1) -/

private lemma deriv_nonneg_of_monotoneOn {i i' : ℝ → ℝ}
    (hi_mono : MonotoneOn i (Ici 0))
    (hi_deriv : ∀ x ∈ Ici (0 : ℝ), HasDerivWithinAt i (i' x) (Ici 0) x)
    {x : ℝ} (hx : x ∈ Ici (0 : ℝ)) :
    0 ≤ i' x := by
  have hslope : Tendsto
      (fun t : ℝ ↦ (rightTangentExt i i' (x + t) - rightTangentExt i i' x) / t)
      (𝓝[>] (0 : ℝ)) (𝓝 (i' x)) := by
    have h1 := ((hasDerivAt_rightTangentExt hi_deriv hx).tendsto_slope_zero).mono_left
      (nhdsWithin_mono 0 fun y hy ↦ ne_of_gt (Set.mem_Ioi.1 hy))
    convert h1 using 1
    ext t
    simp [smul_eq_mul, div_eq_inv_mul]
  refine ge_of_tendsto hslope ?_
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
  have ht_pos : 0 < t := ht
  have hxt : x + t ∈ Ici (0 : ℝ) := add_nonneg hx (le_of_lt ht_pos)
  rw [rightTangentExt_of_nonneg i i' hxt, rightTangentExt_of_nonneg i i' hx]
  exact div_nonneg (sub_nonneg.2 (hi_mono hx hxt (le_add_of_nonneg_right (le_of_lt ht_pos))))
    (le_of_lt ht_pos)

private lemma deriv_le_of_convexOn {i i' : ℝ → ℝ}
    (hi_conv : ConvexOn ℝ (Ici 0) i)
    (hi_deriv : ∀ x ∈ Ici (0 : ℝ), HasDerivWithinAt i (i' x) (Ici 0) x)
    {x y : ℝ} (hx : x ∈ Ici (0 : ℝ)) (hy : y ∈ Ici (0 : ℝ)) (hxy : x ≤ y) :
    i' x ≤ i' y := by
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · exact le_rfl
  · have hconv_ext : ConvexOn ℝ (Ici 0) (rightTangentExt i i') := by
      refine ⟨convex_Ici (0 : ℝ), fun u hu v hv a b ha hb hab ↦ ?_⟩
      have huv : a • u + b • v ∈ Ici (0 : ℝ) :=
        convex_Ici (0 : ℝ) hu hv ha hb hab
      rw [rightTangentExt_of_nonneg i i' huv, rightTangentExt_of_nonneg i i' hu,
        rightTangentExt_of_nonneg i i' hv]
      exact hi_conv.2 hu hv ha hb hab
    exact le_trans
      (hconv_ext.le_slope_of_hasDerivAt hx hy hlt (hasDerivAt_rightTangentExt hi_deriv hx))
      (hconv_ext.slope_le_of_hasDerivAt hx hy hlt (hasDerivAt_rightTangentExt hi_deriv hy))

/-- **Theorem 1, Part 1**: when `i₀ > 0` and `i` is non-negative, monotonically increasing,
convex, and differentiable on `[0, ∞)` (with `HasDerivWithinAt` at `0`), every optimal
exploration variance vector `xStar` of eq. (17) is either a lazy excitation or an immediate
excitation. -/
theorem optimal_excitation_lazy_or_immediate {i i' : ℝ → ℝ} {i₀ : ℝ} (hi₀ : 0 < i₀)
    (hi_nonneg : ∀ x ∈ Ici (0 : ℝ), 0 ≤ i x) (hi_mono : MonotoneOn i (Ici 0))
    (hi_conv : ConvexOn ℝ (Ici 0) i)
    (hi_deriv : ∀ x ∈ Ici (0 : ℝ), HasDerivWithinAt i (i' x) (Ici 0) x)
    {T : ℕ} {xStar : Fin (T - 1) → ℝ} (hxStar_feas : xStar ∈ feasibleExcitationSet T)
    (hxStar_min : IsMinOn (explorationObjective i i₀ T) (feasibleExcitationSet T) xStar) :
    IsLazyExcitation xStar ∨ IsImmediateExcitation xStar := by
  refine lazy_or_immediate_of_nonneg_of_tail_zero hxStar_feas fun k hk ↦ ?_
  have h0 : 0 < T - 1 := Nat.lt_of_le_of_lt (Nat.zero_le k.1) k.2
  let k0 : Fin (T - 1) := ⟨0, h0⟩
  have hanti : Antitone xStar :=
    optimal_excitation_antitone hi₀ hi_nonneg hi_mono hxStar_feas hxStar_min
  have hxk_le : xStar k ≤ xStar k0 := hanti (Nat.zero_le k.1)
  have hderiv_k_nonneg : 0 ≤ i' (xStar k) :=
    deriv_nonneg_of_monotoneOn hi_mono hi_deriv (hxStar_feas k)
  have hderiv_k0_nonneg : 0 ≤ i' (xStar k0) :=
    deriv_nonneg_of_monotoneOn hi_mono hi_deriv (hxStar_feas k0)
  have hderiv_le : i' (xStar k) ≤ i' (xStar k0) :=
    deriv_le_of_convexOn hi_conv hi_deriv (hxStar_feas k) (hxStar_feas k0) hxk_le
  obtain ⟨_, hslack_k⟩ :=
    kkt_necessity_explorationObjective hi₀ hi_nonneg hi_deriv hxStar_feas hxStar_min k
  obtain ⟨hdual_k0, _⟩ :=
    kkt_necessity_explorationObjective hi₀ hi_nonneg hi_deriv hxStar_feas hxStar_min k0
  rcases eq_or_lt_of_le hderiv_k0_nonneg with h0_eq | h0_pos
  · have hderiv_k_zero : i' (xStar k) = 0 := le_antisymm (h0_eq ▸ hderiv_le) hderiv_k_nonneg
    simp only [hderiv_k_zero, zero_div, Finset.sum_const_zero, sub_zero, one_mul] at hslack_k
    exact hslack_k
  · have hfilter_k0 : Finset.univ.filter (k0 ≤ ·) = (Finset.univ : Finset (Fin (T - 1))) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      change (0 : ℕ) ≤ t.1
      exact Nat.zero_le t.1
    have hsub : Finset.univ.filter (k ≤ ·) ⊆ (Finset.univ : Finset (Fin (T - 1))) :=
      Finset.filter_subset _ _
    have hk0_not_mem : k0 ∉ Finset.univ.filter (k ≤ ·) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le]
      change (0 : ℕ) < k.1
      exact hk
    have hinv_lt :
        (∑ t ∈ Finset.univ.filter (k ≤ ·),
          1 / (i₀ + ∑ s ∈ Finset.univ.filter (· ≤ t), i (xStar s)) ^ 2) <
        ∑ t : Fin (T - 1),
          1 / (i₀ + ∑ s ∈ Finset.univ.filter (· ≤ t), i (xStar s)) ^ 2 := by
      refine Finset.sum_lt_sum_of_subset hsub (Finset.mem_univ k0) hk0_not_mem ?_ fun t _ _ ↦ ?_
      · exact one_div_pos.2 (sq_pos_of_pos (info_denom_pos hi₀ hi_nonneg hxStar_feas k0))
      · exact one_div_nonneg.2 (sq_nonneg _)
    have hsum_k_le :
        (∑ t ∈ Finset.univ.filter (k ≤ ·),
          i' (xStar k) / (i₀ + ∑ s ∈ Finset.univ.filter (· ≤ t), i (xStar s)) ^ 2) ≤
        ∑ t ∈ Finset.univ.filter (k ≤ ·),
          i' (xStar k0) / (i₀ + ∑ s ∈ Finset.univ.filter (· ≤ t), i (xStar s)) ^ 2 := by
      refine Finset.sum_le_sum fun t _ ↦ ?_
      exact div_le_div_of_nonneg_right hderiv_le (sq_nonneg _)
    have hfactor : ∀ s : Finset (Fin (T - 1)),
        (∑ t ∈ s,
          i' (xStar k0) / (i₀ + ∑ r ∈ Finset.univ.filter (· ≤ t), i (xStar r)) ^ 2) =
        i' (xStar k0) * ∑ t ∈ s,
          1 / (i₀ + ∑ r ∈ Finset.univ.filter (· ≤ t), i (xStar r)) ^ 2 := by
      intro s
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      ring
    have hsum_k0_lt :
        (∑ t ∈ Finset.univ.filter (k ≤ ·),
          i' (xStar k0) / (i₀ + ∑ s ∈ Finset.univ.filter (· ≤ t), i (xStar s)) ^ 2) <
        ∑ t : Fin (T - 1),
          i' (xStar k0) / (i₀ + ∑ s ∈ Finset.univ.filter (· ≤ t), i (xStar s)) ^ 2 := by
      rw [hfactor, hfactor]
      exact mul_lt_mul_of_pos_left hinv_lt h0_pos
    rw [hfilter_k0] at hdual_k0
    have hlam_k_pos :
        0 < 1 - ∑ t ∈ Finset.univ.filter (k ≤ ·),
          i' (xStar k) / (i₀ + ∑ s ∈ Finset.univ.filter (· ≤ t), i (xStar s)) ^ 2 := by
      linarith
    exact (mul_eq_zero.1 hslack_k).resolve_left (ne_of_gt hlam_k_pos)

/-- **Theorem 1, Part 2 (eq. (18))**: if in addition
`∑_{t=1}^{T-1} i'(0) / (i₀ + t ⋅ i(0))^2 > 1`, then lazy excitation is ruled out and every
optimal exploration variance vector `xStar` is an immediate excitation. -/
theorem optimal_excitation_immediate_of_sum_gt_one {i i' : ℝ → ℝ} {i₀ : ℝ} (hi₀ : 0 < i₀)
    (hi_nonneg : ∀ x ∈ Ici (0 : ℝ), 0 ≤ i x) (hi_mono : MonotoneOn i (Ici 0))
    (hi_conv : ConvexOn ℝ (Ici 0) i)
    (hi_deriv : ∀ x ∈ Ici (0 : ℝ), HasDerivWithinAt i (i' x) (Ici 0) x)
    {T : ℕ} {xStar : Fin (T - 1) → ℝ} (hxStar_feas : xStar ∈ feasibleExcitationSet T)
    (hxStar_min : IsMinOn (explorationObjective i i₀ T) (feasibleExcitationSet T) xStar)
    (hsum_gt : 1 < ∑ t : Fin (T - 1), i' 0 / (i₀ + ((t.1 : ℝ) + 1) * i 0) ^ 2) :
    IsImmediateExcitation xStar := by
  rcases optimal_excitation_lazy_or_immediate hi₀ hi_nonneg hi_mono hi_conv hi_deriv
      hxStar_feas hxStar_min with hlazy | himm
  · exfalso
    have h0 : 0 < T - 1 := by
      by_contra hle
      have hzero : T - 1 = 0 := by omega
      have hempty : IsEmpty (Fin (T - 1)) := hzero ▸ inferInstance
      simp at hsum_gt
      linarith
    let k0 : Fin (T - 1) := ⟨0, h0⟩
    obtain ⟨hdual_k0, _⟩ :=
      kkt_necessity_explorationObjective hi₀ hi_nonneg hi_deriv hxStar_feas hxStar_min k0
    have hfilter_k0 : Finset.univ.filter (k0 ≤ ·) = (Finset.univ : Finset (Fin (T - 1))) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      change (0 : ℕ) ≤ t.1
      exact Nat.zero_le t.1
    have hprefix_zero : ∀ t : Fin (T - 1),
        ∑ s ∈ Finset.univ.filter (· ≤ t), i (xStar s) = ((t.1 : ℝ) + 1) * i 0 := by
      intro t
      have hcard : (Finset.univ.filter (· ≤ t)).card = t.1 + 1 := by
        have hIic : Finset.univ.filter (· ≤ t) = Finset.Iic t := by
          ext s; simp
        rw [hIic, Fin.card_Iic]
      simp_rw [hlazy _]
      rw [Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    rw [hfilter_k0, hlazy k0] at hdual_k0
    simp_rw [hprefix_zero] at hdual_k0
    linarith
  · exact himm

end Papers.arxiv_2403_15344
