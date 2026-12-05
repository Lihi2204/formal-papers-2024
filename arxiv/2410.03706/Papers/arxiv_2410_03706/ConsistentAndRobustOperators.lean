module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Krame Kadurha, "Topological
   Foundations of Reinforcement Learning", arXiv:2410.03706 (v1),
   https://arxiv.org/abs/2410.03706. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Decision.MarkovDecisionProcess.ActionValue
public import Papers.arxiv_2410_03706.BellmanExpectationIteration

import Mathlib.Data.Fintype.Pi
import Papers.arxiv_2410_03706.MonteCarloTD
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Consistent Bellman Operator and Modified Robust Stochastic Operator

Formalization of Chapter 5, Subsections 5.1.1–5.1.3 (up to Proposition 5.1.7) of David Krame
Kadurha, *Topological Foundations of Reinforcement Learning*, `arXiv:2410.03706v1`
(`chapter4.tex`, lines 1–144, compiled as
Chapter 5 in `main.tex`), under standard Lean axioms.

## Main declarations

- **Subsection 5.1.2 — Consistent Bellman Operator**: `localQRefinement`, `consistentBellmanOp`,
  `consistentBellmanOp_eq_localQRefinement`, `consistentBellmanOp_mono`,
  `norm_consistentBellmanOp_sub_le`, `isNormContraction_consistentBellmanOp`,
  `consistentBellmanFixedPoint`, `tendsto_iterate_consistentBellmanOp`,
  `mul_consistentBellmanFixedPoint_eq`, `sup'_consistentBellmanFixedPoint_eq`,
  `mul_sub_consistentBellmanFixedPoint_eq`, `consistentBellmanFixedPoint_eq_opt_iff`,
  `sub_bellmanOptQFixedPoint_le_sub_consistentBellmanFixedPoint`,
  `consistentBellmanFixedPoint_le_bellmanOptQFixedPoint`.
- **Subsection 5.1.3 & Proposition 5.1.4 — Advantage & Modified Robust Operators**:
  `policyStateAvg`, `advantageOp`, `policyStateAvg_advantageOp`,
  `advantageOp_bellmanExpQFixedPoint`, `norm_advantageOp_sub_le`,
  `exists_ne_zero_policyStateAvg_eq_zero`, `smallBellmanQLinear`,
  `norm_smallBellmanQLinear_le_abs`, `modifiedRobustOp`,
  `not_exists_isNormContraction_modifiedRobustOp_of_le_abs`,
  `not_forall_exists_isNormContraction_modifiedRobustOp`, `norm_modifiedRobustOp_sub_le`,
  `isNormContraction_modifiedRobustOp`.
- **Iterate Dynamics, Definitions 5.1.5–5.1.6 & Proposition 5.1.7**:
  `policyStateAvg_iterate_modifiedRobustOp`, `bellmanExpQOp_iterate_modifiedRobustOp`,
  `advantageOp_iterate_modifiedRobustOp_succ`, `modifiedRobustFixedPoint`,
  `modifiedRobustOp_eq_self_iff`, `tendsto_zero_of_contracting_step`,
  `tendsto_advantageOp_iterate_modifiedRobustOp`, `tendsto_iterate_modifiedRobustOp`,
  `IsOptimalityPreserving`, `IsGapIncreasing`, `isOptimalityPreserving_modifiedRobustOp`,
  `eventually_lt_policyStateAvg_iterate_modifiedRobustOp`,
  `exists_eventually_lt_policyStateAvg_iterate_modifiedRobustOp_fin_two`,
  `isGapIncreasing_modifiedRobustOp`,
  `exists_not_isNormContraction_and_wellBehaving_fin_two`,
  `exists_neg_beta_not_isGapIncreasing_fin_two`,
  `exists_gt_one_beta_stationary_sign_flip_fin_two`.

## Source correspondence

- Subsection 5.1.2 (`chapter4.tex:10–61`): `localQRefinement`, `consistentBellmanOp`,
  `isNormContraction_consistentBellmanOp`, `consistentBellmanOp_mono`,
  `consistentBellmanFixedPoint`, `sup'_consistentBellmanFixedPoint_eq`,
  `consistentBellmanFixedPoint_eq_opt_iff`,
  `sub_bellmanOptQFixedPoint_le_sub_consistentBellmanFixedPoint`.
- Subsection 5.1.3 & Proposition 5.1.4 (`chapter4.tex:62–85`,
  Eq. (5.1.6)): `policyStateAvg`, `advantageOp`, `modifiedRobustOp`,
  `not_exists_isNormContraction_modifiedRobustOp_of_le_abs`, `isNormContraction_modifiedRobustOp`.
- Definitions 5.1.5–5.1.6 & Proposition 5.1.7 (`chapter4.tex:86–144`): `IsOptimalityPreserving`,
  `IsGapIncreasing`,
  `tendsto_iterate_modifiedRobustOp`, `isOptimalityPreserving_modifiedRobustOp`,
  `isGapIncreasing_modifiedRobustOp`, and the explicit `Fin 2` witnesses.

## Formalization Notes

- **Proposition 5.1.4 (`chapter4.tex:84`)**: Non-contraction holds universally for $|\beta| \ge 1$
  on `[Nonempty S] [Nontrivial A]`, whereas for $0 \le \gamma$ and $\gamma + 2|\beta| < 1$,
  $\mathcal{T}_a(\beta)$ is a $(\gamma + 2|\beta|)$-contraction for every $P, r, \pi$.
- **Proposition 5.1.7 (`chapter4.tex:73, 103–142`)**: Optimality preservation and gap increasing
  hold unconditionally for $\beta \in [0, 1)$, whereas $\beta < 0$ shrinks asymptotic gaps and
  $\beta > 1$ flips stationary advantage signs and shrinks gaps.
-/

public section
noncomputable section
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2410_03706

/-! ### Subsection 5.1.2: The Consistent Bellman Operator -/

section LocalQRefinement
variable {S A : Type*}

/-- Local action-value refinement $f_{s, a}(s', a')$, equal to $f(s', a')$ for $s \ne s'$ and
$f(s, a)$ for $s = s'$. -/
def localQRefinement (f : S × A → ℝ) (s : S) (a : A) (s' : S) (a' : A) : ℝ :=
  Set.indicator {x : S | s ≠ x} (fun x ↦ f (x, a')) s' +
    Set.indicator {x : S | s = x} (fun _ ↦ f (s, a)) s'

lemma localQRefinement_def (f : S × A → ℝ) (s : S) (a : A) (s' : S) (a' : A) :
    localQRefinement f s a s' a' = Set.indicator {x : S | s ≠ x} (fun x ↦ f (x, a')) s' +
      Set.indicator {x : S | s = x} (fun _ ↦ f (s, a)) s' := (rfl)

@[simp, grind =] lemma localQRefinement_of_ne (f : S × A → ℝ) {s s' : S} (h : s ≠ s')
    (a a' : A) : localQRefinement f s a s' a' = f (s', a') := by
  have hm : s' ∈ {x : S | s ≠ x} := h; have hnm : s' ∉ {x : S | s = x} := h
  rw [localQRefinement_def, Set.indicator_of_mem hm, Set.indicator_of_notMem hnm, add_zero]

@[simp, grind =] lemma localQRefinement_same (f : S × A → ℝ) (s : S) (a a' : A) :
    localQRefinement f s a s a' = f (s, a) := by simp [localQRefinement]

/-- Pointwise monotonicity of $f \mapsto f_{s, a}$. -/
lemma localQRefinement_mono {u v : S × A → ℝ} (huv : u ≤ v) (s : S) (a : A) (s' : S) (a' : A) :
    localQRefinement u s a s' a' ≤ localQRefinement v s a s' a' := by
  by_cases h : s = s'
  · subst h; simpa using huv (s, a)
  · simpa [h] using huv (s', a')

end LocalQRefinement

section ConsistentBellmanHelpers

private lemma one_sub_gamma_mul_self_pos {S A : Type*} (P : S → A → PMF S) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (s : S) (a : A) : 0 < 1 - γ * (P s a s).toReal := by
  have hp : (P s a s).toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top ((P s a).coe_le_one s)
  nlinarith

private lemma sum_indicator_ne_add_same {S A : Type*} [Fintype S] (P : S → A → PMF S)
    (v : S → ℝ) (s : S) (a : A) :
    (∑ s' : S, (P s a s').toReal * Set.indicator {x : S | s ≠ x} v s') +
      (P s a s).toReal * v s = ∑ s' : S, (P s a s').toReal * v s' := by
  classical
  rw [show (P s a s).toReal * v s = ∑ s' : S, (if s' = s then (P s a s).toReal * v s else 0)
    by simp, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s' _ ↦ ?_
  by_cases hs : s' = s
  · subst hs; simp
  · have hm : s' ∈ {x : S | s ≠ x} := Ne.symm hs
    simp only [Set.indicator_of_mem hm, hs, ↓reduceIte, add_zero]

private lemma indicator_continuation_eq_sup'_localQRefinement {S A : Type*} [Fintype A]
    [Nonempty A] (f : S × A → ℝ) (s : S) (a : A) (s' : S) :
    Set.indicator {x : S | s ≠ x}
        (fun x ↦ Finset.univ.sup' Finset.univ_nonempty (fun a' : A ↦ f (x, a'))) s' +
      Set.indicator {x : S | s = x} (fun _ ↦ f (s, a)) s' =
      Finset.univ.sup' Finset.univ_nonempty (fun a' : A ↦ localQRefinement f s a s' a') := by
  by_cases h : s = s'
  · subst h; simp
  · have hm : s' ∈ {x : S | s ≠ x} := h; have hnm : s' ∉ {x : S | s = x} := h
    rw [Set.indicator_of_mem hm, Set.indicator_of_notMem hnm, add_zero]
    simp_rw [localQRefinement_of_ne f h a]

/-- Pointwise bound $|u_{s, a}(s', a') - v_{s, a}(s', a')| \le \|u - v\|_\infty$. -/
lemma abs_localQRefinement_sub_le {S A : Type*} [Fintype S] [Fintype A] (u v : S × A → ℝ)
    (s : S) (a : A) (s' : S) (a' : A) :
    |localQRefinement u s a s' a' - localQRefinement v s a s' a'| ≤ ‖u - v‖ := by
  by_cases h : s = s'
  · subst h; simpa [Real.norm_eq_abs] using norm_le_pi_norm (u - v) (s, a)
  · simpa [h, Real.norm_eq_abs] using norm_le_pi_norm (u - v) (s', a')

end ConsistentBellmanHelpers

section ConsistentBellmanOperator
variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A] (P : S → A → PMF S) (r : S → A → ℝ)

/-- Consistent Bellman operator $\mathcal{T}_c : \mathcal{Q} \to \mathcal{Q}$:
$(\mathcal{T}_c f)(s, a) = r(s, a) + \gamma \sum_{s' \in S} p(s' \mid s, a)
[\mathbb{I}_{s \ne s'} \max_{a' \in A} f(s', a') + \mathbb{I}_{s = s'} f(s, a)]$. -/
def consistentBellmanOp (γ : ℝ) (f : S × A → ℝ) : S × A → ℝ :=
  fun sa ↦ r sa.1 sa.2 + γ * ∑ s' : S, (P sa.1 sa.2 s').toReal *
    (Set.indicator {s' : S | sa.1 ≠ s'}
      (fun s' ↦ Finset.univ.sup' Finset.univ_nonempty (fun a' : A ↦ f (s', a'))) s' +
    Set.indicator {s' : S | sa.1 = s'} (fun _ ↦ f sa) s')

lemma consistentBellmanOp_def (γ : ℝ) (f : S × A → ℝ) :
    consistentBellmanOp P r γ f = fun sa ↦ r sa.1 sa.2 + γ * ∑ s' : S, (P sa.1 sa.2 s').toReal *
      (Set.indicator {s' : S | sa.1 ≠ s'}
        (fun s' ↦ Finset.univ.sup' Finset.univ_nonempty (fun a' : A ↦ f (s', a'))) s' +
      Set.indicator {s' : S | sa.1 = s'} (fun _ ↦ f sa) s') := (rfl)

@[simp, grind =] lemma consistentBellmanOp_apply (γ : ℝ) (f : S × A → ℝ) (sa : S × A) :
    consistentBellmanOp P r γ f sa = r sa.1 sa.2 + γ * ∑ s' : S, (P sa.1 sa.2 s').toReal *
      (Set.indicator {s' : S | sa.1 ≠ s'}
        (fun s' ↦ Finset.univ.sup' Finset.univ_nonempty (fun a' : A ↦ f (s', a'))) s' +
      Set.indicator {s' : S | sa.1 = s'} (fun _ ↦ f sa) s') := (rfl)

/-- Refined expectation form of `consistentBellmanOp` via `localQRefinement`. -/
theorem consistentBellmanOp_eq_localQRefinement (γ : ℝ) (f : S × A → ℝ) (s : S) (a : A) :
    consistentBellmanOp P r γ f (s, a) = r s a + γ * ∑ s' : S, (P s a s').toReal *
      Finset.univ.sup' Finset.univ_nonempty (fun a' : A ↦ localQRefinement f s a s' a') := by
  rw [consistentBellmanOp_apply]; simp_rw [indicator_continuation_eq_sup'_localQRefinement f s a]

/-- For $\gamma \ge 0$, the consistent Bellman operator $\mathcal{T}_c$ is monotonic. -/
theorem consistentBellmanOp_mono {γ : ℝ} (hγ₀ : 0 ≤ γ) : Monotone (consistentBellmanOp P r γ) := by
  intro u v huv ⟨s, a⟩
  rw [consistentBellmanOp_eq_localQRefinement, consistentBellmanOp_eq_localQRefinement]
  refine add_le_add_right (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s' _ ↦ ?_) hγ₀) _
  refine mul_le_mul_of_nonneg_left (Finset.sup'_le Finset.univ_nonempty _ fun a' ha' ↦ ?_)
    ENNReal.toReal_nonneg
  exact (localQRefinement_mono huv s a s' a').trans
    (Finset.le_sup' (fun b : A ↦ localQRefinement v s a s' b) ha')

/-- Norm bound $\|\mathcal{T}_c u - \mathcal{T}_c v\|_\infty \le \gamma \|u - v\|_\infty$. -/
theorem norm_consistentBellmanOp_sub_le {γ : ℝ} (hγ₀ : 0 ≤ γ) (u v : S × A → ℝ) :
    ‖consistentBellmanOp P r γ u - consistentBellmanOp P r γ v‖ ≤ γ * ‖u - v‖ := by
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hγ₀ (norm_nonneg (u - v)))).mpr fun ⟨s, a⟩ ↦ ?_
  rw [Pi.sub_apply, Real.norm_eq_abs, consistentBellmanOp_eq_localQRefinement,
    consistentBellmanOp_eq_localQRefinement, show r s a + γ * ∑ s' : S, (P s a s').toReal *
        Finset.univ.sup' Finset.univ_nonempty (fun a' : A ↦ localQRefinement u s a s' a') -
      (r s a + γ * ∑ s' : S, (P s a s').toReal *
        Finset.univ.sup' Finset.univ_nonempty (fun a' : A ↦ localQRefinement v s a s' a')) =
      γ * ∑ s' : S, (P s a s').toReal *
        (Finset.univ.sup' Finset.univ_nonempty (fun a' : A ↦ localQRefinement u s a s' a') -
         Finset.univ.sup' Finset.univ_nonempty (fun a' : A ↦ localQRefinement v s a s' a'))
      by simp only [mul_sub, Finset.sum_sub_distrib]; ring, abs_mul, abs_of_nonneg hγ₀]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) hγ₀
  refine (Finset.sum_le_sum fun s' _ ↦ ?_).trans_eq
    (by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one (P s a), one_mul])
  rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  exact mul_le_mul_of_nonneg_left ((abs_sup'_sub_sup'_le _ _).trans
    (Finset.sup'_le Finset.univ_nonempty _ fun a' _ ↦ abs_localQRefinement_sub_le u v s a s' a'))
    ENNReal.toReal_nonneg

/-- For $\gamma \in [0, 1)$, $\mathcal{T}_c$ is a $\gamma$-contraction on $\mathcal{Q}$. -/
theorem isNormContraction_consistentBellmanOp {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    IsNormContraction γ (consistentBellmanOp P r γ) :=
  isNormContraction_iff.mpr ⟨hγ₀, hγ₁, norm_consistentBellmanOp_sub_le P r hγ₀⟩

/-- Unique consistent action-value fixed point $q_c^* \in \mathcal{Q}$ of $\mathcal{T}_c$. -/
def consistentBellmanFixedPoint {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) : S × A → ℝ :=
  (isNormContraction_consistentBellmanOp P r hγ₀ hγ₁).fixedPoint

lemma consistentBellmanFixedPoint_def {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    consistentBellmanFixedPoint P r hγ₀ hγ₁ =
      (isNormContraction_consistentBellmanOp P r hγ₀ hγ₁).fixedPoint := (rfl)

/-- Consistent Bellman fixed-point equation $\mathcal{T}_c q_c^* = q_c^*$. -/
@[simp, grind =] theorem consistentBellmanOp_consistentBellmanFixedPoint {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    consistentBellmanOp P r γ (consistentBellmanFixedPoint P r hγ₀ hγ₁) =
      consistentBellmanFixedPoint P r hγ₀ hγ₁ :=
  (isNormContraction_consistentBellmanOp P r hγ₀ hγ₁).isFixedPt_fixedPoint

/-- Uniqueness of the fixed point $q_c^*$ of $\mathcal{T}_c$. -/
theorem consistentBellmanFixedPoint_unique {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {q : S × A → ℝ}
    (hq : consistentBellmanOp P r γ q = q) : q = consistentBellmanFixedPoint P r hγ₀ hγ₁ :=
  (isNormContraction_consistentBellmanOp P r hγ₀ hγ₁).eq_fixedPoint_of_isFixedPt hq

/-- Geometric iterate convergence $(\mathcal{T}_c)^{[n]} q_0 \to q_c^*$. -/
theorem tendsto_iterate_consistentBellmanOp {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (q₀ : S × A → ℝ) :
    Filter.Tendsto (fun n ↦ (consistentBellmanOp P r γ)^[n] q₀) Filter.atTop
      (𝓝 (consistentBellmanFixedPoint P r hγ₀ hγ₁)) :=
  (isNormContraction_consistentBellmanOp P r hγ₀ hγ₁).tendsto_iterate_fixedPoint q₀

private def consistentCandidateQ {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) : S × A → ℝ :=
  fun sa ↦ (r sa.1 sa.2 + γ * ∑ s' : S, (P sa.1 sa.2 s').toReal *
    Set.indicator {x : S | sa.1 ≠ x} (bellmanOptVFixedPoint P r hγ₀ hγ₁) s') /
    (1 - γ * (P sa.1 sa.2 sa.1).toReal)

private lemma mul_consistentCandidateQ {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (s : S) (a : A) :
    (1 - γ * (P s a s).toReal) * consistentCandidateQ P r hγ₀ hγ₁ (s, a) =
      r s a + γ * ∑ s' : S, (P s a s').toReal *
        Set.indicator {x : S | s ≠ x} (bellmanOptVFixedPoint P r hγ₀ hγ₁) s' :=
  mul_div_cancel₀ _ (ne_of_gt (one_sub_gamma_mul_self_pos P hγ₀ hγ₁ s a))

private lemma sub_consistentCandidateQ_eq {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (s : S) (a : A) :
    (1 - γ * (P s a s).toReal) * (bellmanOptVFixedPoint P r hγ₀ hγ₁ s -
      consistentCandidateQ P r hγ₀ hγ₁ (s, a)) =
      bellmanOptVFixedPoint P r hγ₀ hγ₁ s - bellmanOptQFixedPoint P r hγ₀ hγ₁ (s, a) := by
  have hq := bellmanOptQFixedPoint_apply P r hγ₀ hγ₁ s a
  rw [← sum_indicator_ne_add_same P (bellmanOptVFixedPoint P r hγ₀ hγ₁) s a, mul_add] at hq
  rw [mul_sub, mul_consistentCandidateQ P r hγ₀ hγ₁ s a]; linarith

private lemma consistentCandidateQ_le_optV {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (s : S) (a : A) :
    consistentCandidateQ P r hγ₀ hγ₁ (s, a) ≤ bellmanOptVFixedPoint P r hγ₀ hγ₁ s := by
  have hq : bellmanOptQFixedPoint P r hγ₀ hγ₁ (s, a) ≤ bellmanOptVFixedPoint P r hγ₀ hγ₁ s := by
    rw [← sup'_bellmanOptQFixedPoint_eq P r hγ₀ hγ₁ s]
    exact Finset.le_sup' (fun b : A ↦ bellmanOptQFixedPoint P r hγ₀ hγ₁ (s, b)) (Finset.mem_univ a)
  have hprod : 0 ≤ (1 - γ * (P s a s).toReal) *
      (bellmanOptVFixedPoint P r hγ₀ hγ₁ s - consistentCandidateQ P r hγ₀ hγ₁ (s, a)) := by
    rw [sub_consistentCandidateQ_eq]; linarith
  linarith [nonneg_of_mul_nonneg_right hprod (one_sub_gamma_mul_self_pos P hγ₀ hγ₁ s a)]

private lemma sup'_consistentCandidateQ_eq {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (s : S) :
    Finset.univ.sup' Finset.univ_nonempty
      (fun a : A ↦ consistentCandidateQ P r hγ₀ hγ₁ (s, a)) =
      bellmanOptVFixedPoint P r hγ₀ hγ₁ s := by
  refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun a _ ↦
    consistentCandidateQ_le_optV P r hγ₀ hγ₁ s a) ?_
  obtain ⟨aStar, haStar, hmax⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun a : A ↦ bellmanOptQFixedPoint P r hγ₀ hγ₁ (s, a))
  have hpos := one_sub_gamma_mul_self_pos P hγ₀ hγ₁ s aStar
  have hprod := sub_consistentCandidateQ_eq P r hγ₀ hγ₁ s aStar
  rw [hmax.symm.trans (sup'_bellmanOptQFixedPoint_eq P r hγ₀ hγ₁ s), sub_self] at hprod
  have hcand_eq : consistentCandidateQ P r hγ₀ hγ₁ (s, aStar) =
      bellmanOptVFixedPoint P r hγ₀ hγ₁ s := by
    rcases mul_eq_zero.mp hprod with hzero | hzero <;> linarith
  rw [← hcand_eq]
  exact Finset.le_sup' (fun a : A ↦ consistentCandidateQ P r hγ₀ hγ₁ (s, a)) haStar

private lemma consistentCandidateQ_eq_fixedPoint {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    consistentCandidateQ P r hγ₀ hγ₁ = consistentBellmanFixedPoint P r hγ₀ hγ₁ := by
  apply consistentBellmanFixedPoint_unique P r hγ₀ hγ₁; ext ⟨s, a⟩
  rw [consistentBellmanOp_apply, show (fun x : S ↦ Finset.univ.sup' Finset.univ_nonempty
    (fun a' : A ↦ consistentCandidateQ P r hγ₀ hγ₁ (x, a'))) = bellmanOptVFixedPoint P r hγ₀ hγ₁
    from funext (sup'_consistentCandidateQ_eq P r hγ₀ hγ₁)]
  have hsame : ∑ s' : S, (P s a s').toReal * Set.indicator {x : S | s = x}
      (fun _ ↦ consistentCandidateQ P r hγ₀ hγ₁ (s, a)) s' =
      (P s a s).toReal * consistentCandidateQ P r hγ₀ hγ₁ (s, a) := by
    rw [Finset.sum_eq_single s (fun s' _ hs' ↦ by
      rw [Set.indicator_of_notMem (Ne.symm hs'), mul_zero]) (fun h ↦ (h (Finset.mem_univ s)).elim)]
    simp
  simp only [mul_add, Finset.sum_add_distrib, hsame]
  nlinarith [mul_consistentCandidateQ P r hγ₀ hγ₁ s a]

/-- Algebraic relation $(1 - \gamma P(s \mid s, a)) q_c^*(s, a) = r(s, a) + \gamma
\sum_{s' \ne s} P(s' \mid s, a) v^*(s')$. -/
theorem mul_consistentBellmanFixedPoint_eq {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (s : S) (a : A) :
    (1 - γ * (P s a s).toReal) * consistentBellmanFixedPoint P r hγ₀ hγ₁ (s, a) =
      r s a + γ * ∑ s' : S, (P s a s').toReal *
        Set.indicator {x : S | s ≠ x} (bellmanOptVFixedPoint P r hγ₀ hγ₁) s' := by
  rw [← consistentCandidateQ_eq_fixedPoint]; exact mul_consistentCandidateQ P r hγ₀ hγ₁ s a

/-- State-value coincidence (Bellemare et al., 2016): $\max_{a \in A} q_c^*(s, a) = v^*(s)$. -/
theorem sup'_consistentBellmanFixedPoint_eq {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (s : S) :
    Finset.univ.sup' Finset.univ_nonempty
      (fun a : A ↦ consistentBellmanFixedPoint P r hγ₀ hγ₁ (s, a)) =
      bellmanOptVFixedPoint P r hγ₀ hγ₁ s := by
  rw [← consistentCandidateQ_eq_fixedPoint]; exact sup'_consistentCandidateQ_eq P r hγ₀ hγ₁ s

/-- Action-gap scaling $(1 - \gamma P(s \mid s, a))(v^*(s) - q_c^*(s, a)) = v^*(s) - q^*(s, a)$. -/
theorem mul_sub_consistentBellmanFixedPoint_eq {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (s : S) (a : A) :
    (1 - γ * (P s a s).toReal) * (bellmanOptVFixedPoint P r hγ₀ hγ₁ s -
      consistentBellmanFixedPoint P r hγ₀ hγ₁ (s, a)) =
      bellmanOptVFixedPoint P r hγ₀ hγ₁ s - bellmanOptQFixedPoint P r hγ₀ hγ₁ (s, a) := by
  rw [← consistentCandidateQ_eq_fixedPoint]; exact sub_consistentCandidateQ_eq P r hγ₀ hγ₁ s a

/-- Consistent action-optimality preservation: $q_c^*(s, a) = v^*(s) \iff q^*(s, a) = v^*(s)$. -/
theorem consistentBellmanFixedPoint_eq_opt_iff {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (s : S) (a : A) :
    consistentBellmanFixedPoint P r hγ₀ hγ₁ (s, a) = bellmanOptVFixedPoint P r hγ₀ hγ₁ s ↔
      bellmanOptQFixedPoint P r hγ₀ hγ₁ (s, a) = bellmanOptVFixedPoint P r hγ₀ hγ₁ s := by
  have hpos := one_sub_gamma_mul_self_pos P hγ₀ hγ₁ s a
  have hrel := mul_sub_consistentBellmanFixedPoint_eq P r hγ₀ hγ₁ s a
  constructor <;> intro h
  · rw [h, sub_self, mul_zero] at hrel; linarith
  · rw [h, sub_self] at hrel; rcases mul_eq_zero.mp hrel with hzero | hzero <;> linarith

/-- Consistent action-gap amplification: $v^*(s) - q^*(s, a) \le v^*(s) - q_c^*(s, a)$. -/
theorem sub_bellmanOptQFixedPoint_le_sub_consistentBellmanFixedPoint {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (s : S) (a : A) :
    bellmanOptVFixedPoint P r hγ₀ hγ₁ s - bellmanOptQFixedPoint P r hγ₀ hγ₁ (s, a) ≤
      bellmanOptVFixedPoint P r hγ₀ hγ₁ s - consistentBellmanFixedPoint P r hγ₀ hγ₁ (s, a) := by
  rw [← mul_sub_consistentBellmanFixedPoint_eq P r hγ₀ hγ₁ s a]
  have hmul : 0 ≤ γ * (P s a s).toReal := mul_nonneg hγ₀ ENNReal.toReal_nonneg
  have hgap : 0 ≤ bellmanOptVFixedPoint P r hγ₀ hγ₁ s -
      consistentBellmanFixedPoint P r hγ₀ hγ₁ (s, a) := by
    rw [← consistentCandidateQ_eq_fixedPoint]
    linarith [consistentCandidateQ_le_optV P r hγ₀ hγ₁ s a]
  nlinarith

/-- Pointwise dominance $q_c^*(s, a) \le q^*(s, a)$ (suboptimal consistent action values are pushed
further below $v^*(s)$). -/
theorem consistentBellmanFixedPoint_le_bellmanOptQFixedPoint {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    consistentBellmanFixedPoint P r hγ₀ hγ₁ ≤ bellmanOptQFixedPoint P r hγ₀ hγ₁ := fun ⟨s, a⟩ ↦ by
  linarith [sub_bellmanOptQFixedPoint_le_sub_consistentBellmanFixedPoint P r hγ₀ hγ₁ s a]

end ConsistentBellmanOperator

/-! ### Subsection 5.1.3: Advantage Learning and Modified Robust Stochastic Operator -/

section PolicyStateAvgAndAdvantage
variable {S A : Type*} [Fintype A]

/-- State-wise policy expectation $(V_\pi f)(s) = \sum_{a \in A} \pi(a \mid s) f(s, a)$. -/
def policyStateAvg (π : S → PMF A) (f : S × A → ℝ) (s : S) : ℝ :=
  ∑ a : A, (π s a).toReal * f (s, a)

lemma policyStateAvg_def (π : S → PMF A) (f : S × A → ℝ) (s : S) :
    policyStateAvg π f s = ∑ a : A, (π s a).toReal * f (s, a) := (rfl)

@[simp, grind =] lemma policyStateAvg_zero (π : S → PMF A) (s : S) :
    policyStateAvg π (0 : S × A → ℝ) s = 0 := by simp [policyStateAvg]

/-- Additivity of `policyStateAvg` in its action-value argument. -/
lemma policyStateAvg_add (π : S → PMF A) (u v : S × A → ℝ) (s : S) :
    policyStateAvg π (u + v) s = policyStateAvg π u s + policyStateAvg π v s := by
  simp [policyStateAvg, mul_add, Finset.sum_add_distrib]

/-- Subtraction compatibility of `policyStateAvg`. -/
lemma policyStateAvg_sub (π : S → PMF A) (u v : S × A → ℝ) (s : S) :
    policyStateAvg π (u - v) s = policyStateAvg π u s - policyStateAvg π v s := by
  simp [policyStateAvg, mul_sub, Finset.sum_sub_distrib]

/-- Scalar-homogeneity of `policyStateAvg`. -/
lemma policyStateAvg_smul (π : S → PMF A) (c : ℝ) (f : S × A → ℝ) (s : S) :
    policyStateAvg π (c • f) s = c * policyStateAvg π f s := by
  simp only [policyStateAvg, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Advantage operator $(A_\pi f)(s, a) = f(s, a) - \sum_{a' \in A} \pi(a' \mid s) f(s, a')$. -/
def advantageOp (π : S → PMF A) (f : S × A → ℝ) : S × A → ℝ :=
  fun sa ↦ f sa - policyStateAvg π f sa.1

lemma advantageOp_def (π : S → PMF A) (f : S × A → ℝ) :
    advantageOp π f = fun sa ↦ f sa - policyStateAvg π f sa.1 := (rfl)

@[simp, grind =] lemma advantageOp_apply (π : S → PMF A) (f : S × A → ℝ) (sa : S × A) :
    advantageOp π f sa = f sa - policyStateAvg π f sa.1 := (rfl)

@[simp, grind =] lemma advantageOp_zero (π : S → PMF A) : advantageOp π (0 : S × A → ℝ) = 0 := by
  ext sa; simp [advantageOp]

lemma advantageOp_sub (π : S → PMF A) (u v : S × A → ℝ) :
    advantageOp π (u - v) = advantageOp π u - advantageOp π v := by
  ext ⟨s, a⟩; simp only [advantageOp_apply, Pi.sub_apply, policyStateAvg_sub]; ring

/-- Policy expectation of `advantageOp` vanishes at every state. -/
@[simp, grind =] theorem policyStateAvg_advantageOp (π : S → PMF A) (f : S × A → ℝ) (s : S) :
    policyStateAvg π (advantageOp π f) s = 0 := by
  simp only [policyStateAvg, advantageOp_apply, mul_sub, Finset.sum_sub_distrib,
    ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul, sub_self]

/-- Evaluating `advantageOp` at $q_\pi$ yields the classical advantage $q_\pi(s, a) - v_\pi(s)$. -/
theorem advantageOp_bellmanExpQFixedPoint [Fintype S] (P : S → A → PMF S) (r : S → A → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A) (s : S) (a : A) :
    advantageOp π (bellmanExpQFixedPoint P r hγ₀ hγ₁ π) (s, a) =
      bellmanExpQFixedPoint P r hγ₀ hγ₁ π (s, a) - bellmanExpVFixedPoint P r hγ₀ hγ₁ π s := by
  rw [advantageOp_apply, policyStateAvg_def, sum_bellmanExpQFixedPoint_eq]

/-- Supremum-norm bound $|(V_\pi f)(s)| \le \|f\|_\infty$. -/
lemma abs_policyStateAvg_le [Fintype S] (π : S → PMF A) (f : S × A → ℝ) (s : S) :
    |policyStateAvg π f s| ≤ ‖f‖ := by
  rw [policyStateAvg_def]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun a _ ↦ ?_).trans_eq
    (by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one (π s), one_mul]))
  rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  exact mul_le_mul_of_nonneg_left
    (by simpa [Real.norm_eq_abs] using norm_le_pi_norm f (s, a)) ENNReal.toReal_nonneg

/-- Supremum-norm bound $\|A_\pi u - A_\pi v\|_\infty \le 2 \|u - v\|_\infty$. -/
theorem norm_advantageOp_sub_le [Fintype S] (π : S → PMF A) (u v : S × A → ℝ) :
    ‖advantageOp π u - advantageOp π v‖ ≤ 2 * ‖u - v‖ := by
  rw [← advantageOp_sub]
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (by norm_num) (norm_nonneg (u - v)))).mpr
    fun ⟨s, a⟩ ↦ ?_
  rw [advantageOp_apply, Real.norm_eq_abs]
  have h1 : |(u - v) (s, a)| ≤ ‖u - v‖ := by
    simpa only [Real.norm_eq_abs] using norm_le_pi_norm (u - v) (s, a)
  linarith [abs_sub ((u - v) (s, a)) (policyStateAvg π (u - v) s),
    abs_policyStateAvg_le π (u - v) s]

/-- On `[Nonempty S] [Nontrivial A]`, every $\pi$ admits $u \ne 0$ with `policyStateAvg π u = 0`. -/
theorem exists_ne_zero_policyStateAvg_eq_zero [Nonempty S] [Nontrivial A] (π : S → PMF A) :
    ∃ u : S × A → ℝ, u ≠ 0 ∧ ∀ s : S, policyStateAvg π u s = 0 := by
  classical
  obtain ⟨s₀⟩ := ‹Nonempty S›; obtain ⟨a₀, a₁, ha⟩ := exists_pair_ne A
  by_cases h0 : (π s₀ a₀).toReal = 0
  · refine ⟨fun sa ↦ if sa = (s₀, a₀) then 1 else 0,
      fun hz ↦ by have := congr_fun hz (s₀, a₀); norm_num at this, fun s ↦ ?_⟩
    rw [policyStateAvg_def]; refine Finset.sum_eq_zero fun a _ ↦ ?_
    by_cases hsa : (s, a) = (s₀, a₀)
    · cases hsa; simp [h0]
    · simp [hsa]
  · let u : S × A → ℝ := fun sa ↦ (if sa = (s₀, a₀) then (π s₀ a₁).toReal else 0) -
      (if sa = (s₀, a₁) then (π s₀ a₀).toReal else 0)
    refine ⟨u, fun hz ↦ ?_, fun s ↦ ?_⟩
    · have hval := congr_fun hz (s₀, a₁)
      simp only [u, Prod.mk.injEq, true_and, Ne.symm ha, ↓reduceIte, zero_sub, Pi.zero_apply,
        neg_eq_zero] at hval; exact h0 hval
    · simp only [policyStateAvg_def, u, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero,
        Prod.mk.injEq]
      by_cases hs : s = s₀ <;> simp [hs, mul_comm]

end PolicyStateAvgAndAdvantage

section ModifiedRobustOperator
variable {S A : Type*} [Fintype S] [Fintype A] (P : S → A → PMF S) (r : S → A → ℝ)

/-- Underlying linear map of $\mathcal{T}_{\mathrm{small}}$ on action-value functions, wrapping
`γ • ProbabilityTheory.saTransitionOp P π`:
$(f) \mapsto \gamma \sum_{s' \in S} p(s' \mid s, a) \sum_{a' \in A} \pi(a' \mid s') f(s', a')$. -/
def smallBellmanQLinear (γ : ℝ) (π : S → PMF A) : (S × A → ℝ) →ₗ[ℝ] (S × A → ℝ) :=
  γ • ProbabilityTheory.saTransitionOp P π

lemma smallBellmanQLinear_def (γ : ℝ) (π : S → PMF A) :
    smallBellmanQLinear P γ π = γ • ProbabilityTheory.saTransitionOp P π := (rfl)

@[simp, grind =] lemma smallBellmanQLinear_apply (γ : ℝ) (π : S → PMF A) (f : S × A → ℝ)
    (sa : S × A) : smallBellmanQLinear P γ π f sa =
      γ * ∑ s' : S, (P sa.1 sa.2 s').toReal * policyStateAvg π f s' := by
  rw [smallBellmanQLinear_def, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul,
    ProbabilityTheory.saTransitionOp_apply]
  congr 1; refine Finset.sum_congr rfl fun s' _ ↦ ?_
  rw [policyStateAvg_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _

/-- Supremum-norm bound $\|\mathcal{T}_{\mathrm{small}} f\|_\infty \le |\gamma| \|f\|_\infty$. -/
lemma norm_smallBellmanQLinear_le_abs (γ : ℝ) (π : S → PMF A) (f : S × A → ℝ) :
    ‖smallBellmanQLinear P γ π f‖ ≤ |γ| * ‖f‖ := by
  rw [smallBellmanQLinear_def, LinearMap.smul_apply, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (ProbabilityTheory.norm_saTransitionOp_le P π f) (abs_nonneg γ)

/-- Affine decomposition $\mathcal{T}^\pi_Q f = r + \mathcal{T}_{\mathrm{small}} f$. -/
lemma bellmanExpQOp_eq_uncurry_add_smallBellmanQLinear (γ : ℝ) (π : S → PMF A)
    (f : S × A → ℝ) :
    bellmanExpQOp P r γ π f = Function.uncurry r + smallBellmanQLinear P γ π f := by
  rw [bellmanExpQOp_def, smallBellmanQLinear_def, LinearMap.smul_apply]
  exact ProbabilityTheory.randPolicyQBellmanOp_eq_uncurry_add_smul_saTransitionOp P r γ π f

/-- Modified robust stochastic operator $\mathcal{T}_a(\beta) f = \mathcal{T}^\pi_Q f +
\beta A_\pi f$. -/
def modifiedRobustOp (γ : ℝ) (π : S → PMF A) (β : ℝ) (f : S × A → ℝ) : S × A → ℝ :=
  fun sa ↦ bellmanExpQOp P r γ π f sa + β * advantageOp π f sa

lemma modifiedRobustOp_def (γ : ℝ) (π : S → PMF A) (β : ℝ) (f : S × A → ℝ) :
    modifiedRobustOp P r γ π β f =
      fun sa ↦ bellmanExpQOp P r γ π f sa + β * advantageOp π f sa := (rfl)

@[simp, grind =] lemma modifiedRobustOp_apply (γ : ℝ) (π : S → PMF A) (β : ℝ)
    (f : S × A → ℝ) (sa : S × A) :
    modifiedRobustOp P r γ π β f sa = bellmanExpQOp P r γ π f sa + β * advantageOp π f sa := (rfl)

@[simp, grind =] lemma modifiedRobustOp_zero_beta (γ : ℝ) (π : S → PMF A) :
    modifiedRobustOp P r γ π 0 = bellmanExpQOp P r γ π := by ext f sa; simp [modifiedRobustOp]

/-- Explicit sum expansion of `modifiedRobustOp` in terms of transition and policy probabilities. -/
theorem modifiedRobustOp_apply_sum (γ : ℝ) (π : S → PMF A) (β : ℝ) (f : S × A → ℝ) (s : S) (a : A) :
    modifiedRobustOp P r γ π β f (s, a) =
      r s a + γ * ∑ s' : S, (P s a s').toReal * (∑ a' : A, (π s' a').toReal * f (s', a')) +
        β * (f (s, a) - ∑ a' : A, (π s a').toReal * f (s, a')) := by
  rw [modifiedRobustOp_apply, bellmanExpQOp_apply, advantageOp_apply, policyStateAvg_def]

/-- On `policyStateAvg π u = 0`, $\mathcal{T}_a(\beta) u - \mathcal{T}_a(\beta) 0 = \beta u$. -/
theorem modifiedRobustOp_sub_zero_of_policyStateAvg_eq_zero (γ : ℝ) (π : S → PMF A)
    (β : ℝ) {u : S × A → ℝ} (hu : ∀ s : S, policyStateAvg π u s = 0) :
    modifiedRobustOp P r γ π β u - modifiedRobustOp P r γ π β 0 = β • u := by
  ext ⟨s, a⟩
  have hexp : bellmanExpQOp P r γ π u (s, a) = r s a := by
    simp only [bellmanExpQOp_apply, ← policyStateAvg_def, hu, mul_zero,
      Finset.sum_const_zero, add_zero]
  have hexp0 : bellmanExpQOp P r γ π 0 (s, a) = r s a := by simp
  rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, modifiedRobustOp_apply, modifiedRobustOp_apply,
    hexp, hexp0, advantageOp_apply, advantageOp_zero, Pi.zero_apply, hu s]; ring

/-- Exact norm scaling $\|\mathcal{T}_a(\beta) u - \mathcal{T}_a(\beta) 0\|_\infty =
|\beta| \|u - 0\|_\infty$ on `policyStateAvg π u = 0`. -/
theorem norm_modifiedRobustOp_sub_zero_of_policyStateAvg_eq_zero (γ : ℝ) (π : S → PMF A)
    (β : ℝ) {u : S × A → ℝ} (hu : ∀ s : S, policyStateAvg π u s = 0) :
    ‖modifiedRobustOp P r γ π β u - modifiedRobustOp P r γ π β 0‖ = |β| * ‖u - 0‖ := by
  rw [modifiedRobustOp_sub_zero_of_policyStateAvg_eq_zero P r γ π β hu, sub_zero, norm_smul,
    Real.norm_eq_abs]

/-- For $|\beta| \ge 1$ on `[Nonempty S] [Nontrivial A]`, $\mathcal{T}_a(\beta)$ is not a
contraction. -/
theorem not_exists_isNormContraction_modifiedRobustOp_of_le_abs [Nonempty S] [Nontrivial A]
    (γ : ℝ) (π : S → PMF A) {β : ℝ} (hβ : 1 ≤ |β|) :
    ¬ ∃ α : ℝ, IsNormContraction α (modifiedRobustOp P r γ π β) := by
  rintro ⟨α, hcontr⟩; rcases isNormContraction_iff.mp hcontr with ⟨_, hα₁, hlip⟩
  obtain ⟨u, hu_ne, hu_avg⟩ := exists_ne_zero_policyStateAvg_eq_zero (S := S) π
  have hnorm_pos : 0 < ‖u - 0‖ := by simpa using norm_pos_iff.mpr hu_ne
  have hbound := hlip u 0
  rw [norm_modifiedRobustOp_sub_zero_of_policyStateAvg_eq_zero P r γ π β hu_avg] at hbound
  nlinarith

/-- Non-contraction of $\mathcal{T}_a(\beta)$ across $\beta$ on `[Nonempty S] [Nontrivial A]`. -/
theorem not_forall_exists_isNormContraction_modifiedRobustOp [Nonempty S] [Nontrivial A]
    (γ : ℝ) (π : S → PMF A) :
    ¬ ∀ β : ℝ, ∃ α : ℝ, IsNormContraction α (modifiedRobustOp P r γ π β) :=
  fun h ↦ not_exists_isNormContraction_modifiedRobustOp_of_le_abs P r γ π (β := 1) (by norm_num)
    (h 1)

/-- General Lipschitz bound $\|\mathcal{T}_a(\beta) u - \mathcal{T}_a(\beta) v\|_\infty \le
(|\gamma| + 2 |\beta|) \|u - v\|_\infty$ for arbitrary $\gamma, \beta \in \mathbb{R}$. -/
lemma norm_modifiedRobustOp_sub_le_abs (γ : ℝ) (π : S → PMF A) (β : ℝ) (u v : S × A → ℝ) :
    ‖modifiedRobustOp P r γ π β u - modifiedRobustOp P r γ π β v‖ ≤
      (|γ| + 2 * |β|) * ‖u - v‖ := by
  have hsplit : modifiedRobustOp P r γ π β u - modifiedRobustOp P r γ π β v =
      smallBellmanQLinear P γ π (u - v) + β • (advantageOp π u - advantageOp π v) :=
    calc
      modifiedRobustOp P r γ π β u - modifiedRobustOp P r γ π β v
        = (bellmanExpQOp P r γ π u - bellmanExpQOp P r γ π v) +
            β • (advantageOp π u - advantageOp π v) := by
          ext sa; simp [modifiedRobustOp_apply]; ring
      _ = smallBellmanQLinear P γ π (u - v) + β • (advantageOp π u - advantageOp π v) := by
          rw [bellmanExpQOp_eq_uncurry_add_smallBellmanQLinear,
            bellmanExpQOp_eq_uncurry_add_smallBellmanQLinear, add_sub_add_left_eq_sub, ← map_sub]
  rw [hsplit]
  have hadv : ‖β • (advantageOp π u - advantageOp π v)‖ ≤ |β| * (2 * ‖u - v‖) := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (norm_advantageOp_sub_le π u v) (abs_nonneg β)
  have htri := norm_add_le (smallBellmanQLinear P γ π (u - v))
    (β • (advantageOp π u - advantageOp π v))
  linarith [norm_smallBellmanQLinear_le_abs P γ π (u - v)]

/-- Lipschitz bound $\|\mathcal{T}_a(\beta) u - \mathcal{T}_a(\beta) v\|_\infty \le
(\gamma + 2 |\beta|) \|u - v\|_\infty$ for $\gamma \ge 0$. -/
theorem norm_modifiedRobustOp_sub_le {γ : ℝ} (hγ₀ : 0 ≤ γ) (π : S → PMF A) (β : ℝ)
    (u v : S × A → ℝ) : ‖modifiedRobustOp P r γ π β u - modifiedRobustOp P r γ π β v‖ ≤
      (γ + 2 * |β|) * ‖u - v‖ := by
  simpa only [abs_of_nonneg hγ₀] using norm_modifiedRobustOp_sub_le_abs P r γ π β u v

/-- For $\gamma \ge 0$ and $\gamma + 2 |\beta| < 1$, $\mathcal{T}_a(\beta)$ is a
$(\gamma + 2 |\beta|)$-contraction. -/
theorem isNormContraction_modifiedRobustOp {γ : ℝ} (hγ₀ : 0 ≤ γ) (π : S → PMF A) {β : ℝ}
    (hγβ : γ + 2 * |β| < 1) : IsNormContraction (γ + 2 * |β|) (modifiedRobustOp P r γ π β) :=
  isNormContraction_iff.mpr ⟨by linarith [abs_nonneg β], hγβ,
    norm_modifiedRobustOp_sub_le P r hγ₀ π β⟩

/-! ### Exact Iterate Dynamics, Stationary Fixed Point, and Well-Behaving Properties -/

/-- Policy averaging satisfies $V_\pi(\mathcal{T}_a(\beta) f) = \mathcal{T}^\pi_v(V_\pi f)$. -/
theorem policyStateAvg_modifiedRobustOp (γ : ℝ) (π : S → PMF A) (β : ℝ) (f : S × A → ℝ) :
    policyStateAvg π (modifiedRobustOp P r γ π β f) =
      bellmanExpVOp P r γ π (policyStateAvg π f) := by
  ext s
  have hdecomp : modifiedRobustOp P r γ π β f = bellmanExpQOp P r γ π f + β • advantageOp π f := rfl
  rw [hdecomp, policyStateAvg_add, policyStateAvg_smul, policyStateAvg_advantageOp, mul_zero,
    add_zero]
  simp only [policyStateAvg, bellmanExpQOp_apply, bellmanExpVOp_apply]

/-- State-value projection of $(\mathcal{T}_a(\beta))^{[k]} q_0$ equals
$(\mathcal{T}^\pi_v)^{[k]} (V_\pi q_0)$. -/
theorem policyStateAvg_iterate_modifiedRobustOp_eq_bellmanExpVOp (γ : ℝ) (π : S → PMF A)
    (β : ℝ) (q₀ : S × A → ℝ) (k : ℕ) :
    policyStateAvg π ((modifiedRobustOp P r γ π β)^[k] q₀) =
      (bellmanExpVOp P r γ π)^[k] (policyStateAvg π q₀) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      policyStateAvg_modifiedRobustOp, ih]

/-- State-average invariance $V_\pi((\mathcal{T}_a(\beta))^{[k]} q_0) =
V_\pi((\mathcal{T}^\pi_Q)^{[k]} q_0)$. -/
theorem policyStateAvg_iterate_modifiedRobustOp (γ : ℝ) (π : S → PMF A) (β : ℝ)
    (q₀ : S × A → ℝ) (k : ℕ) : policyStateAvg π ((modifiedRobustOp P r γ π β)^[k] q₀) =
      policyStateAvg π ((bellmanExpQOp P r γ π)^[k] q₀) := by
  rw [policyStateAvg_iterate_modifiedRobustOp_eq_bellmanExpVOp P r γ π β q₀ k]
  have hzero := policyStateAvg_iterate_modifiedRobustOp_eq_bellmanExpVOp P r γ π 0 q₀ k
  rw [modifiedRobustOp_zero_beta] at hzero; exact hzero.symm

/-- Applying $\mathcal{T}^\pi_Q$ to $(\mathcal{T}_a(\beta))^{[k]} q_0$ recovers
$(\mathcal{T}^\pi_Q)^{[k+1]} q_0$. -/
theorem bellmanExpQOp_iterate_modifiedRobustOp (γ : ℝ) (π : S → PMF A) (β : ℝ)
    (q₀ : S × A → ℝ) (k : ℕ) : bellmanExpQOp P r γ π ((modifiedRobustOp P r γ π β)^[k] q₀) =
      (bellmanExpQOp P r γ π)^[k + 1] q₀ := by
  ext ⟨s, a⟩; rw [Function.iterate_succ_apply']
  simp only [bellmanExpQOp_apply, ← policyStateAvg_def,
    policyStateAvg_iterate_modifiedRobustOp P r γ π β q₀ k]

/-- One-step linear recurrence for the advantage of iterates of $\mathcal{T}_a(\beta)$. -/
theorem advantageOp_iterate_modifiedRobustOp_succ (γ : ℝ) (π : S → PMF A) (β : ℝ)
    (q₀ : S × A → ℝ) (k : ℕ) (sa : S × A) :
    advantageOp π ((modifiedRobustOp P r γ π β)^[k + 1] q₀) sa =
      advantageOp π ((bellmanExpQOp P r γ π)^[k + 1] q₀) sa +
        β * advantageOp π ((modifiedRobustOp P r γ π β)^[k] q₀) sa := by
  have hq : (modifiedRobustOp P r γ π β)^[k + 1] q₀ sa =
      (bellmanExpQOp P r γ π)^[k + 1] q₀ sa +
        β * advantageOp π ((modifiedRobustOp P r γ π β)^[k] q₀) sa := by
    rw [Function.iterate_succ_apply', modifiedRobustOp_apply,
      congr_fun (bellmanExpQOp_iterate_modifiedRobustOp P r γ π β q₀ k) sa]
  have hv := congr_fun (policyStateAvg_iterate_modifiedRobustOp P r γ π β q₀ (k + 1)) sa.1
  rw [advantageOp_apply, advantageOp_apply]; linarith

/-- Stationary fixed point
$q_{a,\beta}^*(s, a) = v_\pi(s) + (q_\pi(s, a) - v_\pi(s)) / (1 - \beta)$ of
$\mathcal{T}_a(\beta)$ for $\beta \ne 1$. -/
def modifiedRobustFixedPoint {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A)
    (β : ℝ) : S × A → ℝ :=
  fun sa ↦ bellmanExpVFixedPoint P r hγ₀ hγ₁ π sa.1 +
    advantageOp π (bellmanExpQFixedPoint P r hγ₀ hγ₁ π) sa / (1 - β)

lemma modifiedRobustFixedPoint_def {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A) (β : ℝ) :
    modifiedRobustFixedPoint P r hγ₀ hγ₁ π β = fun sa ↦ bellmanExpVFixedPoint P r hγ₀ hγ₁ π sa.1 +
      advantageOp π (bellmanExpQFixedPoint P r hγ₀ hγ₁ π) sa / (1 - β) := (rfl)

@[simp, grind =] lemma modifiedRobustFixedPoint_apply {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : S → PMF A) (β : ℝ) (sa : S × A) :
    modifiedRobustFixedPoint P r hγ₀ hγ₁ π β sa = bellmanExpVFixedPoint P r hγ₀ hγ₁ π sa.1 +
      advantageOp π (bellmanExpQFixedPoint P r hγ₀ hγ₁ π) sa / (1 - β) := (rfl)

@[simp, grind =] theorem policyStateAvg_modifiedRobustFixedPoint {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (π : S → PMF A) (β : ℝ) :
    policyStateAvg π (modifiedRobustFixedPoint P r hγ₀ hγ₁ π β) =
      bellmanExpVFixedPoint P r hγ₀ hγ₁ π := by
  ext s
  simp only [policyStateAvg_def, modifiedRobustFixedPoint_apply, mul_add, Finset.sum_add_distrib,
    ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
  have hadv : ∑ a : A, (π s a).toReal *
      (advantageOp π (bellmanExpQFixedPoint P r hγ₀ hγ₁ π) (s, a) / (1 - β)) =
      (policyStateAvg π (advantageOp π (bellmanExpQFixedPoint P r hγ₀ hγ₁ π)) s) / (1 - β) := by
    simp only [policyStateAvg_def, div_eq_mul_inv, Finset.sum_mul, mul_assoc]
  rw [hadv, policyStateAvg_advantageOp, zero_div, add_zero]

@[grind =] theorem advantageOp_modifiedRobustFixedPoint {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (π : S → PMF A) (β : ℝ) (sa : S × A) :
    advantageOp π (modifiedRobustFixedPoint P r hγ₀ hγ₁ π β) sa =
      advantageOp π (bellmanExpQFixedPoint P r hγ₀ hγ₁ π) sa / (1 - β) := by simp

/-- Fixed-point equivalence ($\gamma \in [0, 1)$, $\beta \ne 1$):
$\mathcal{T}_a(\beta) q = q \iff q = q_{a,\beta}^*$. -/
theorem modifiedRobustOp_eq_self_iff {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A)
    {β : ℝ} (hβ : β ≠ 1) {q : S × A → ℝ} :
    modifiedRobustOp P r γ π β q = q ↔ q = modifiedRobustFixedPoint P r hγ₀ hγ₁ π β := by
  have h1β : 1 - β ≠ 0 := sub_ne_zero.mpr hβ.symm
  constructor
  · intro hfix
    have hv_eq : policyStateAvg π q = bellmanExpVFixedPoint P r hγ₀ hγ₁ π :=
      bellmanExpVFixedPoint_unique P r hγ₀ hγ₁ π
        (by rw [← policyStateAvg_modifiedRobustOp P r γ π β q, hfix])
    have hbell : bellmanExpQOp P r γ π q = bellmanExpQFixedPoint P r hγ₀ hγ₁ π := by
      ext ⟨s, a⟩; simp only [bellmanExpQOp_apply, ← policyStateAvg_def, hv_eq,
        bellmanExpQFixedPoint_apply]
    ext sa; have hpt := congr_fun hfix sa
    rw [modifiedRobustOp_apply, hbell, advantageOp_apply, hv_eq] at hpt
    have hadv_q := advantageOp_bellmanExpQFixedPoint P r hγ₀ hγ₁ π sa.1 sa.2
    have hmul : (1 - β) * (q sa - bellmanExpVFixedPoint P r hγ₀ hγ₁ π sa.1) =
        advantageOp π (bellmanExpQFixedPoint P r hγ₀ hγ₁ π) sa := by
      rcases sa with ⟨s, a⟩; linarith
    rw [modifiedRobustFixedPoint_apply, ← hmul, mul_div_cancel_left₀ _ h1β]; ring
  · rintro rfl; ext ⟨s, a⟩
    rw [modifiedRobustOp_apply, advantageOp_modifiedRobustFixedPoint, bellmanExpQOp_apply]
    simp only [← policyStateAvg_def, policyStateAvg_modifiedRobustFixedPoint]
    rw [← bellmanExpQFixedPoint_apply P r hγ₀ hγ₁ π s a, modifiedRobustFixedPoint_apply,
      advantageOp_bellmanExpQFixedPoint]
    field_simp [h1β]; ring

/-- Input-to-state stability lemma for contracting linear recurrences: if $0 \le \alpha < 1$,
$0 \le e_k$, $e_{k+1} \le d_k + \alpha e_k$, and $d_k \to 0$, then $e_k \to 0$. -/
lemma tendsto_zero_of_contracting_step {e d : ℕ → ℝ} {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (he_nonneg : ∀ k, 0 ≤ e k) (hstep : ∀ k, e (k + 1) ≤ d k + α * e k)
    (hd : Filter.Tendsto d Filter.atTop (𝓝 0)) : Filter.Tendsto e Filter.atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop] at hd ⊢; intro ε hε
  obtain ⟨N, hN⟩ := hd ((1 - α) * (ε / 2)) (mul_pos (sub_pos.mpr hα₁) (half_pos hε))
  have hbd : ∀ m : ℕ, e (N + m) ≤ ε / 2 + α ^ m * e N := fun m ↦ by
    induction m with
    | zero => simp only [Nat.add_zero, pow_zero, one_mul]; linarith
    | succ m ih =>
      have hdist := hN (N + m) (Nat.le_add_right N m); rw [Real.dist_eq, sub_zero] at hdist
      calc
        e (N + (m + 1)) = e (N + m + 1) := by rw [Nat.add_assoc]
        _ ≤ d (N + m) + α * e (N + m) := hstep (N + m)
        _ ≤ (1 - α) * (ε / 2) + α * (ε / 2 + α ^ m * e N) :=
            add_le_add ((le_abs_self _).trans hdist.le) (mul_le_mul_of_nonneg_left ih hα₀)
        _ = ε / 2 + α ^ (m + 1) * e N := by rw [pow_succ']; ring
  have hpow : Filter.Tendsto (fun m : ℕ ↦ α ^ m * e N) Filter.atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hα₀ hα₁).mul_const (e N)
  rw [Metric.tendsto_atTop] at hpow; obtain ⟨M, hM⟩ := hpow (ε / 2) (half_pos hε)
  refine ⟨N + M, fun k hk ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_trans (Nat.le_add_right N M) hk)
  have hdist := hM m (by omega); rw [Real.dist_eq, sub_zero] at hdist
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (he_nonneg (N + m))]
  linarith [hbd m, (le_abs_self (α ^ m * e N)).trans_lt hdist]

/-- Asymptotic advantage scaling for $|\beta| < 1$: $A_\pi((\mathcal{T}_a(\beta))^{[k]} q_0)(s, a)
\to (q_\pi(s, a) - v_\pi(s)) / (1 - \beta)$. -/
theorem tendsto_advantageOp_iterate_modifiedRobustOp {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : S → PMF A) {β : ℝ} (hβ : |β| < 1) (q₀ : S × A → ℝ) (sa : S × A) :
    Filter.Tendsto (fun k ↦ advantageOp π ((modifiedRobustOp P r γ π β)^[k] q₀) sa) Filter.atTop
      (𝓝 (advantageOp π (bellmanExpQFixedPoint P r hγ₀ hγ₁ π) sa / (1 - β))) := by
  let c := advantageOp π (bellmanExpQFixedPoint P r hγ₀ hγ₁ π) sa; let L := c / (1 - β)
  have h1β : 1 - β ≠ 0 := by linarith [(le_abs_self β).trans_lt hβ]
  have hL : c + β * L = L := by dsimp [L]; field_simp [h1β]; ring
  let a : ℕ → ℝ := fun k ↦ advantageOp π ((modifiedRobustOp P r γ π β)^[k] q₀) sa
  let b : ℕ → ℝ := fun k ↦ advantageOp π ((bellmanExpQOp P r γ π)^[k + 1] q₀) sa
  have hd : Filter.Tendsto (fun k ↦ |b k - c|) Filter.atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ abs_nonneg _) (fun k ↦ ?_)
      (by simpa using ((tendsto_iff_norm_sub_tendsto_zero.mp
        (tendsto_iterate_bellmanExpQOp P r hγ₀ hγ₁ π q₀)).comp
        (Filter.tendsto_add_atTop_nat 1)).const_mul (2 : ℝ))
    have hpt : |b k - c| ≤ ‖advantageOp π ((bellmanExpQOp P r γ π)^[k + 1] q₀) -
        advantageOp π (bellmanExpQFixedPoint P r hγ₀ hγ₁ π)‖ := by
      simpa only [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm
        (advantageOp π ((bellmanExpQOp P r γ π)^[k + 1] q₀) -
          advantageOp π (bellmanExpQFixedPoint P r hγ₀ hγ₁ π)) sa
    exact hpt.trans (norm_advantageOp_sub_le π _ _)
  have he : Filter.Tendsto (fun k ↦ |a k - L|) Filter.atTop (𝓝 0) := by
    refine tendsto_zero_of_contracting_step (abs_nonneg β) hβ (fun _ ↦ abs_nonneg _) (fun k ↦ ?_) hd
    have hs := advantageOp_iterate_modifiedRobustOp_succ P r γ π β q₀ k sa
    rw [show a (k + 1) - L = (b k - c) + β * (a k - L) by dsimp [a, b] at hs ⊢; linarith [hL],
      ← abs_mul]
    exact abs_add_le _ _
  rw [tendsto_iff_norm_sub_tendsto_zero]; simpa only [Real.norm_eq_abs] using he

/-- Unconditional iterate convergence $(\mathcal{T}_a(\beta))^{[k]} q_0 \to q_{a,\beta}^*$ for
$|\beta| < 1$. -/
theorem tendsto_iterate_modifiedRobustOp {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : S → PMF A) {β : ℝ} (hβ : |β| < 1) (q₀ : S × A → ℝ) :
    Filter.Tendsto (fun k ↦ (modifiedRobustOp P r γ π β)^[k] q₀) Filter.atTop
      (𝓝 (modifiedRobustFixedPoint P r hγ₀ hγ₁ π β)) := by
  refine tendsto_pi_nhds.mpr fun sa ↦ ?_
  have hv : Filter.Tendsto (fun k ↦ policyStateAvg π ((modifiedRobustOp P r γ π β)^[k] q₀) sa.1)
      Filter.atTop (𝓝 (bellmanExpVFixedPoint P r hγ₀ hγ₁ π sa.1)) := by
    simp_rw [policyStateAvg_iterate_modifiedRobustOp_eq_bellmanExpVOp]
    exact (tendsto_pi_nhds.mp
      (tendsto_iterate_bellmanExpVOp P r hγ₀ hγ₁ π (policyStateAvg π q₀))) sa.1
  exact (hv.add (tendsto_advantageOp_iterate_modifiedRobustOp P r hγ₀ hγ₁ π hβ q₀ sa)).congr
    fun k ↦ by simp [advantageOp_apply]

/-- Optimality preservation: asymptotic advantage limits exist for all $q_0, (s, a)$ and preserve
strict negativity $L_b < 0 \implies L_a < 0$. -/
def IsOptimalityPreserving (γ : ℝ) (π : S → PMF A) (Ta : (S × A → ℝ) → (S × A → ℝ)) : Prop :=
  (∀ q₀ sa, ∃ La : ℝ, Filter.Tendsto
    (fun k ↦ Ta^[k] q₀ sa - policyStateAvg π (Ta^[k] q₀) sa.1) Filter.atTop (𝓝 La)) ∧
  ∀ q₀ sa Lb La,
    Filter.Tendsto (fun k ↦ (bellmanExpQOp P r γ π)^[k] q₀ sa -
      policyStateAvg π ((bellmanExpQOp P r γ π)^[k] q₀) sa.1) Filter.atTop (𝓝 Lb) →
    Filter.Tendsto (fun k ↦ Ta^[k] q₀ sa - policyStateAvg π (Ta^[k] q₀) sa.1)
      Filter.atTop (𝓝 La) → Lb < 0 → La < 0

@[simp, grind =] lemma isOptimalityPreserving_iff {γ : ℝ} {π : S → PMF A}
    {Ta : (S × A → ℝ) → (S × A → ℝ)} : IsOptimalityPreserving P r γ π Ta ↔
      (∀ q₀ sa, ∃ La : ℝ, Filter.Tendsto
        (fun k ↦ Ta^[k] q₀ sa - policyStateAvg π (Ta^[k] q₀) sa.1) Filter.atTop (𝓝 La)) ∧
      ∀ q₀ sa Lb La,
        Filter.Tendsto (fun k ↦ (bellmanExpQOp P r γ π)^[k] q₀ sa -
          policyStateAvg π ((bellmanExpQOp P r γ π)^[k] q₀) sa.1) Filter.atTop (𝓝 Lb) →
        Filter.Tendsto (fun k ↦ Ta^[k] q₀ sa - policyStateAvg π (Ta^[k] q₀) sa.1)
          Filter.atTop (𝓝 La) → Lb < 0 → La < 0 := Iff.rfl

/-- Gap-increasing property: asymptotic advantage limits exist for all $q_0, (s, a)$ and satisfy
$|L_b| \le |L_a|$. -/
def IsGapIncreasing (γ : ℝ) (π : S → PMF A) (Ta : (S × A → ℝ) → (S × A → ℝ)) : Prop :=
  (∀ q₀ sa, ∃ La : ℝ, Filter.Tendsto
    (fun k ↦ Ta^[k] q₀ sa - policyStateAvg π (Ta^[k] q₀) sa.1) Filter.atTop (𝓝 La)) ∧
  ∀ q₀ sa Lb La,
    Filter.Tendsto (fun k ↦ (bellmanExpQOp P r γ π)^[k] q₀ sa -
      policyStateAvg π ((bellmanExpQOp P r γ π)^[k] q₀) sa.1) Filter.atTop (𝓝 Lb) →
    Filter.Tendsto (fun k ↦ Ta^[k] q₀ sa - policyStateAvg π (Ta^[k] q₀) sa.1)
      Filter.atTop (𝓝 La) → |Lb| ≤ |La|

@[simp, grind =] lemma isGapIncreasing_iff {γ : ℝ} {π : S → PMF A}
    {Ta : (S × A → ℝ) → (S × A → ℝ)} : IsGapIncreasing P r γ π Ta ↔
      (∀ q₀ sa, ∃ La : ℝ, Filter.Tendsto
        (fun k ↦ Ta^[k] q₀ sa - policyStateAvg π (Ta^[k] q₀) sa.1) Filter.atTop (𝓝 La)) ∧
      ∀ q₀ sa Lb La,
        Filter.Tendsto (fun k ↦ (bellmanExpQOp P r γ π)^[k] q₀ sa -
          policyStateAvg π ((bellmanExpQOp P r γ π)^[k] q₀) sa.1) Filter.atTop (𝓝 Lb) →
        Filter.Tendsto (fun k ↦ Ta^[k] q₀ sa - policyStateAvg π (Ta^[k] q₀) sa.1)
          Filter.atTop (𝓝 La) → |Lb| ≤ |La| := Iff.rfl

/-- Classical Bellman advantage convergence to $q_\pi(s, a) - v_\pi(s)$. -/
theorem tendsto_advantageOp_iterate_bellmanExpQOp {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : S → PMF A) (q₀ : S × A → ℝ) (sa : S × A) :
    Filter.Tendsto (fun k ↦ advantageOp π ((bellmanExpQOp P r γ π)^[k] q₀) sa) Filter.atTop
      (𝓝 (advantageOp π (bellmanExpQFixedPoint P r hγ₀ hγ₁ π) sa)) := by
  simpa [modifiedRobustOp_zero_beta] using
    tendsto_advantageOp_iterate_modifiedRobustOp P r hγ₀ hγ₁ π (β := 0) (by norm_num) q₀ sa

/-- For $\beta \in [0, 1)$ and $\gamma \in [0, 1)$, $\mathcal{T}_a(\beta)$ is optimality
preserving. -/
theorem isOptimalityPreserving_modifiedRobustOp {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : S → PMF A) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) :
    IsOptimalityPreserving P r γ π (modifiedRobustOp P r γ π β) := by
  have hβabs : |β| < 1 := by rwa [abs_of_nonneg hβ₀]
  refine ⟨fun q₀ sa ↦ ⟨_, tendsto_advantageOp_iterate_modifiedRobustOp P r hγ₀ hγ₁ π hβabs q₀ sa⟩,
    fun q₀ sa Lb La hLb hLa hneg ↦ ?_⟩
  rw [tendsto_nhds_unique hLa
      (tendsto_advantageOp_iterate_modifiedRobustOp P r hγ₀ hγ₁ π hβabs q₀ sa),
    ← tendsto_nhds_unique hLb (tendsto_advantageOp_iterate_bellmanExpQOp P r hγ₀ hγ₁ π q₀ sa)]
  exact div_neg_of_neg_of_pos hneg (sub_pos.mpr hβ₁)

/-- Eventual strict suboptimality preservation for $\beta \in [0, 1)$ when $L_b < 0$. -/
theorem eventually_lt_policyStateAvg_iterate_modifiedRobustOp {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : S → PMF A) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (q₀ : S × A → ℝ) {sa : S × A} {Lb : ℝ}
    (hLb : Filter.Tendsto (fun k ↦ (bellmanExpQOp P r γ π)^[k] q₀ sa -
      policyStateAvg π ((bellmanExpQOp P r γ π)^[k] q₀) sa.1) Filter.atTop (𝓝 Lb))
    (hneg : Lb < 0) : ∀ᶠ k in Filter.atTop, (modifiedRobustOp P r γ π β)^[k] q₀ sa <
      policyStateAvg π ((modifiedRobustOp P r γ π β)^[k] q₀) sa.1 := by
  have hβabs : |β| < 1 := by rwa [abs_of_nonneg hβ₀]
  have hLa := tendsto_advantageOp_iterate_modifiedRobustOp P r hγ₀ hγ₁ π hβabs q₀ sa
  exact ((tendsto_order.mp hLa).2 0 ((isOptimalityPreserving_modifiedRobustOp P r hγ₀ hγ₁ π
    hβ₀ hβ₁).2 q₀ sa Lb _ hLb hLa hneg)).mono fun _ hk ↦ sub_neg.mp hk

/-- For $\beta \in [0, 1)$ and $\gamma \in [0, 1)$, $\mathcal{T}_a(\beta)$ is gap increasing. -/
theorem isGapIncreasing_modifiedRobustOp {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : S → PMF A) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) :
    IsGapIncreasing P r γ π (modifiedRobustOp P r γ π β) := by
  have hβabs : |β| < 1 := by rwa [abs_of_nonneg hβ₀]
  refine ⟨fun q₀ sa ↦ ⟨_, tendsto_advantageOp_iterate_modifiedRobustOp P r hγ₀ hγ₁ π hβabs q₀ sa⟩,
    fun q₀ sa Lb La hLb hLa ↦ ?_⟩
  have hpos : 0 < 1 - β := sub_pos.mpr hβ₁
  rw [tendsto_nhds_unique hLa
      (tendsto_advantageOp_iterate_modifiedRobustOp P r hγ₀ hγ₁ π hβabs q₀ sa),
    ← tendsto_nhds_unique hLb (tendsto_advantageOp_iterate_bellmanExpQOp P r hγ₀ hγ₁ π q₀ sa),
    abs_div, abs_of_pos hpos, le_div_iff₀ hpos]; nlinarith [abs_nonneg Lb]

end ModifiedRobustOperator

section ModifiedRobustFinTwoBenchmarks

private def uniformPolicyFinTwo : Fin 2 → PMF (Fin 2) :=
  epsGreedyPolicy (fun _ _ ↦ 0) (ε := 1) zero_le_one le_rfl

@[simp] private lemma uniformPolicyFinTwo_toReal (s a : Fin 2) :
    (uniformPolicyFinTwo s a).toReal = 1 / 2 := by
  have h := policyProb_epsGreedyPolicy (S := Fin 2) (A := Fin 2) (fun _ _ ↦ 0)
    zero_le_one le_rfl s a
  rw [policyProb_def, epsGreedyProb_one] at h; simpa [uniformPolicyFinTwo] using h

private def benchmarkActionMDP (γ₀ : ℝ) (hγ₀ : 0 ≤ γ₀) (hγ₁ : γ₀ < 1) : MDP (Fin 2) (Fin 2) :=
  { P := fun _ _ ↦ PMF.pure 1, rTrans := fun _ a _ ↦ if a = 0 then 0 else 2,
    γ := γ₀, γ_nonneg := hγ₀, γ_lt_one := hγ₁ }

@[simp] private lemma benchmarkActionMDP_P (γ₀ : ℝ) (hγ₀ : 0 ≤ γ₀) (hγ₁ : γ₀ < 1) (s a : Fin 2) :
    (benchmarkActionMDP γ₀ hγ₀ hγ₁).P s a = PMF.pure 1 := rfl

@[simp] private lemma benchmarkActionMDP_γ (γ₀ : ℝ) (hγ₀ : 0 ≤ γ₀) (hγ₁ : γ₀ < 1) :
    (benchmarkActionMDP γ₀ hγ₀ hγ₁).γ = γ₀ := rfl

@[simp] private lemma benchmarkActionMDP_reward (γ₀ : ℝ) (hγ₀ : 0 ≤ γ₀) (hγ₁ : γ₀ < 1)
    (s a : Fin 2) : (benchmarkActionMDP γ₀ hγ₀ hγ₁).reward s a = if a = 0 then 0 else 2 := by
  simpa [benchmarkActionMDP] using (benchmarkActionMDP γ₀ hγ₀ hγ₁).reward_of_nextState_indep
    (fun _ a₀ ↦ if a₀ = 0 then (0 : ℝ) else 2) (fun _ _ _ ↦ rfl) s a

private lemma benchmarkActionMDP_advantage_zero_zero (γ₀ : ℝ) (hγ₀ : 0 ≤ γ₀) (hγ₁ : γ₀ < 1) :
    advantageOp uniformPolicyFinTwo
      (bellmanExpQFixedPoint (benchmarkActionMDP γ₀ hγ₀ hγ₁).P
        (benchmarkActionMDP γ₀ hγ₀ hγ₁).reward (benchmarkActionMDP γ₀ hγ₀ hγ₁).γ_nonneg
        (benchmarkActionMDP γ₀ hγ₀ hγ₁).γ_lt_one uniformPolicyFinTwo) (0, 0) = -1 := by
  have h1γ : 1 - γ₀ ≠ 0 := sub_ne_zero.mpr (ne_of_gt hγ₁)
  have hv : bellmanExpVFixedPoint (benchmarkActionMDP γ₀ hγ₀ hγ₁).P
      (benchmarkActionMDP γ₀ hγ₀ hγ₁).reward (benchmarkActionMDP γ₀ hγ₀ hγ₁).γ_nonneg
      (benchmarkActionMDP γ₀ hγ₀ hγ₁).γ_lt_one uniformPolicyFinTwo = fun _ ↦ 1 / (1 - γ₀) := by
    symm; apply bellmanExpVFixedPoint_unique; ext s; rw [bellmanExpVOp_apply, Fin.sum_univ_two]
    simp only [uniformPolicyFinTwo_toReal, benchmarkActionMDP_reward, benchmarkActionMDP_P,
      benchmarkActionMDP_γ, Fin.sum_univ_two, PMF.pure_apply]; norm_num; field_simp [h1γ]; ring
  rw [advantageOp_bellmanExpQFixedPoint, bellmanExpQFixedPoint_apply, hv, Fin.sum_univ_two]
  simp only [benchmarkActionMDP_reward, benchmarkActionMDP_P, benchmarkActionMDP_γ, PMF.pure_apply]
  norm_num; field_simp [h1γ]; ring

/-- Non-vacuity witness for `eventually_lt_policyStateAvg_iterate_modifiedRobustOp` on `Fin 2`:
for `benchmarkActionMDP (1 / 2)` under `uniformPolicyFinTwo` initialized at `q₀ = 0` at `(0, 0)`,
the classical Bellman advantage limit is `Lb = -1 < 0` and every $\beta \in [0, 1)$ satisfies
eventual strict suboptimality along iterates of $\mathcal{T}_a(\beta)$. -/
theorem exists_eventually_lt_policyStateAvg_iterate_modifiedRobustOp_fin_two :
    ∃ (M : MDP (Fin 2) (Fin 2)) (π : Fin 2 → PMF (Fin 2)) (q₀ : Fin 2 × Fin 2 → ℝ)
      (sa : Fin 2 × Fin 2) (Lb : ℝ),
      Lb < 0 ∧
      Filter.Tendsto (fun k ↦ (bellmanExpQOp M.P M.reward M.γ π)^[k] q₀ sa -
        policyStateAvg π ((bellmanExpQOp M.P M.reward M.γ π)^[k] q₀) sa.1)
        Filter.atTop (𝓝 Lb) ∧
      ∀ β : ℝ, 0 ≤ β → β < 1 →
        ∀ᶠ k in Filter.atTop, (modifiedRobustOp M.P M.reward M.γ π β)^[k] q₀ sa <
          policyStateAvg π ((modifiedRobustOp M.P M.reward M.γ π β)^[k] q₀) sa.1 := by
  let M := benchmarkActionMDP (1 / 2) (by norm_num) (by norm_num)
  have hadv0 := benchmarkActionMDP_advantage_zero_zero (1 / 2) (by norm_num) (by norm_num)
  have hLb : Filter.Tendsto (fun k ↦ (bellmanExpQOp M.P M.reward M.γ uniformPolicyFinTwo)^[k]
      0 (0, 0) - policyStateAvg uniformPolicyFinTwo
      ((bellmanExpQOp M.P M.reward M.γ uniformPolicyFinTwo)^[k] 0) 0)
      Filter.atTop (𝓝 (-1)) := by
    have h := tendsto_advantageOp_iterate_bellmanExpQOp M.P M.reward M.γ_nonneg M.γ_lt_one
      uniformPolicyFinTwo 0 (0, 0)
    rw [hadv0] at h
    simpa only [advantageOp_apply] using h
  refine ⟨M, uniformPolicyFinTwo, 0, (0, 0), -1, by norm_num, hLb, fun β hβ₀ hβ₁ ↦ ?_⟩
  exact eventually_lt_policyStateAvg_iterate_modifiedRobustOp M.P M.reward M.γ_nonneg M.γ_lt_one
    uniformPolicyFinTwo hβ₀ hβ₁ 0 hLb (by norm_num)

/-- Non-contraction yet well-behaving witness on `Fin 2` ($\gamma = 3 / 4$, $\beta = 3 / 4$). -/
theorem exists_not_isNormContraction_and_wellBehaving_fin_two :
    ∃ (M : MDP (Fin 2) (Fin 2)) (π : Fin 2 → PMF (Fin 2)) (β : ℝ), 0 ≤ β ∧ β < 1 ∧
      (¬ ∃ α : ℝ, IsNormContraction α (modifiedRobustOp M.P M.reward M.γ π β)) ∧
      IsOptimalityPreserving M.P M.reward M.γ π (modifiedRobustOp M.P M.reward M.γ π β) ∧
      IsGapIncreasing M.P M.reward M.γ π (modifiedRobustOp M.P M.reward M.γ π β) := by
  let M := benchmarkActionMDP (3 / 4) (by norm_num) (by norm_num)
  refine ⟨M, uniformPolicyFinTwo, 3 / 4, by norm_num, by norm_num, ?_,
    isOptimalityPreserving_modifiedRobustOp M.P M.reward M.γ_nonneg M.γ_lt_one
      uniformPolicyFinTwo (by norm_num) (by norm_num),
    isGapIncreasing_modifiedRobustOp M.P M.reward M.γ_nonneg M.γ_lt_one
      uniformPolicyFinTwo (by norm_num) (by norm_num)⟩
  rintro ⟨α, hcontr⟩; rcases isNormContraction_iff.mp hcontr with ⟨hα₀, hα₁, hlip⟩
  let u : Fin 2 × Fin 2 → ℝ := fun sa ↦ if sa = (0, 1) then -1 else 1
  have hu_norm : ‖u - 0‖ ≤ 1 := by
    rw [sub_zero]; refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun ⟨s, a⟩ ↦ ?_
    fin_cases s <;> fin_cases a <;> simp [u]
  have hdiff : (modifiedRobustOp M.P M.reward M.γ uniformPolicyFinTwo (3 / 4) u -
      modifiedRobustOp M.P M.reward M.γ uniformPolicyFinTwo (3 / 4) 0) (0, 0) = 3 / 2 := by
    simp only [Pi.sub_apply, modifiedRobustOp_apply, bellmanExpQOp_apply, advantageOp_apply,
      policyStateAvg_def, Fin.sum_univ_two, uniformPolicyFinTwo_toReal, M, benchmarkActionMDP_P,
      benchmarkActionMDP_reward, benchmarkActionMDP_γ, PMF.pure_apply, u]; norm_num
  have hn := norm_le_pi_norm (modifiedRobustOp M.P M.reward M.γ uniformPolicyFinTwo (3 / 4) u -
    modifiedRobustOp M.P M.reward M.γ uniformPolicyFinTwo (3 / 4) 0) (0, 0)
  rw [hdiff, Real.norm_eq_abs] at hn
  linarith [le_abs_self (3 / 2 : ℝ), (hlip u 0).trans (mul_le_mul_of_nonneg_left hu_norm hα₀)]

/-- Negative-$\beta$ counterexample on `Fin 2`: $\mathcal{T}_a(-1 / 2)$ shrinks asymptotic gaps and
reverses one-step optimality sign on an explicit $q_0$. -/
theorem exists_neg_beta_not_isGapIncreasing_fin_two :
    ∃ (M : MDP (Fin 2) (Fin 2)) (π : Fin 2 → PMF (Fin 2)) (q₀ : Fin 2 × Fin 2 → ℝ),
      ¬ IsGapIncreasing M.P M.reward M.γ π (modifiedRobustOp M.P M.reward M.γ π (-1 / 2)) ∧
      advantageOp π (bellmanExpQOp M.P M.reward M.γ π q₀) (0, 0) < 0 ∧
      0 < advantageOp π (modifiedRobustOp M.P M.reward M.γ π (-1 / 2) q₀) (0, 0) := by
  let M := benchmarkActionMDP (1 / 2) (by norm_num) (by norm_num)
  let q₀ : Fin 2 × Fin 2 → ℝ := fun sa ↦ if sa = (0, 0) then -4 else if sa = (0, 1) then 4 else 0
  have hadv0 := benchmarkActionMDP_advantage_zero_zero (1 / 2) (by norm_num) (by norm_num)
  refine ⟨M, uniformPolicyFinTwo, q₀, fun hgap ↦ ?_, ?_, ?_⟩
  · have hLb := tendsto_advantageOp_iterate_bellmanExpQOp M.P M.reward M.γ_nonneg M.γ_lt_one
      uniformPolicyFinTwo 0 (0, 0)
    have hLa := tendsto_advantageOp_iterate_modifiedRobustOp M.P M.reward M.γ_nonneg M.γ_lt_one
      uniformPolicyFinTwo (β := -1 / 2) (by norm_num) 0 (0, 0)
    rw [hadv0] at hLb hLa
    have hineq := hgap.2 0 (0, 0) (-1) ((-1 : ℝ) / (1 - (-1 / 2))) hLb hLa; norm_num at hineq
  · simp only [advantageOp_apply, policyStateAvg_def, bellmanExpQOp_apply, Fin.sum_univ_two,
      uniformPolicyFinTwo_toReal, M, benchmarkActionMDP_P, benchmarkActionMDP_reward,
      benchmarkActionMDP_γ, PMF.pure_apply, q₀]; norm_num
  · simp only [advantageOp_apply, policyStateAvg_def, modifiedRobustOp_apply, bellmanExpQOp_apply,
      Fin.sum_univ_two, uniformPolicyFinTwo_toReal, M, benchmarkActionMDP_P,
      benchmarkActionMDP_reward, benchmarkActionMDP_γ, PMF.pure_apply, q₀]; norm_num

/-- Super-unit-$\beta$ counterexample on `Fin 2`: along $q_0 = q_{a,3}^*$, $L_b = -1 < 0$ whereas
$L_a = 1 / 2 > 0$. -/
theorem exists_gt_one_beta_stationary_sign_flip_fin_two :
    ∃ (M : MDP (Fin 2) (Fin 2)) (π : Fin 2 → PMF (Fin 2)) (q₀ : Fin 2 × Fin 2 → ℝ),
      Filter.Tendsto (fun k ↦ (bellmanExpQOp M.P M.reward M.γ π)^[k] q₀ (0, 0) -
        policyStateAvg π ((bellmanExpQOp M.P M.reward M.γ π)^[k] q₀) 0) Filter.atTop (𝓝 (-1)) ∧
      Filter.Tendsto (fun k ↦ (modifiedRobustOp M.P M.reward M.γ π 3)^[k] q₀ (0, 0) -
        policyStateAvg π ((modifiedRobustOp M.P M.reward M.γ π 3)^[k] q₀) 0) Filter.atTop
        (𝓝 (1 / 2)) ∧
      ¬ IsOptimalityPreserving M.P M.reward M.γ π (modifiedRobustOp M.P M.reward M.γ π 3) ∧
      ¬ IsGapIncreasing M.P M.reward M.γ π (modifiedRobustOp M.P M.reward M.γ π 3) := by
  let M := benchmarkActionMDP (1 / 2) (by norm_num) (by norm_num)
  let q₀ := modifiedRobustFixedPoint M.P M.reward M.γ_nonneg M.γ_lt_one uniformPolicyFinTwo 3
  have hadv0 := benchmarkActionMDP_advantage_zero_zero (1 / 2) (by norm_num) (by norm_num)
  have hLb : Filter.Tendsto (fun k ↦ advantageOp uniformPolicyFinTwo
      ((bellmanExpQOp M.P M.reward M.γ uniformPolicyFinTwo)^[k] q₀) (0, 0))
      Filter.atTop (𝓝 (-1)) :=
    hadv0 ▸ tendsto_advantageOp_iterate_bellmanExpQOp M.P M.reward M.γ_nonneg M.γ_lt_one
      uniformPolicyFinTwo q₀ (0, 0)
  have hfix : Function.IsFixedPt (modifiedRobustOp M.P M.reward M.γ uniformPolicyFinTwo 3) q₀ :=
    (modifiedRobustOp_eq_self_iff M.P M.reward M.γ_nonneg M.γ_lt_one uniformPolicyFinTwo
      (by norm_num)).mpr rfl
  have hLa : Filter.Tendsto (fun k ↦ advantageOp uniformPolicyFinTwo
      ((modifiedRobustOp M.P M.reward M.γ uniformPolicyFinTwo 3)^[k] q₀) (0, 0))
      Filter.atTop (𝓝 (1 / 2)) :=
    tendsto_const_nhds.congr fun k ↦ by
      rw [hfix.iterate k, show q₀ = modifiedRobustFixedPoint M.P M.reward M.γ_nonneg M.γ_lt_one
        uniformPolicyFinTwo 3 from rfl, advantageOp_modifiedRobustFixedPoint, hadv0]; norm_num
  refine ⟨M, uniformPolicyFinTwo, q₀, hLb, hLa,
    fun hopt ↦ by have := hopt.2 q₀ (0, 0) (-1) (1 / 2) hLb hLa (by norm_num); linarith,
    fun hgap ↦ by have := hgap.2 q₀ (0, 0) (-1) (1 / 2) hLb hLa; norm_num at this⟩

end ModifiedRobustFinTwoBenchmarks

end Papers.arxiv_2410_03706
end
end
