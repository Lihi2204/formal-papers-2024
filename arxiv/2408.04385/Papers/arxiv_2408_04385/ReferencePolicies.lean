module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Dima, Simon Fischer, Jobst Heitzig,
   Joss Oliver, "Non-maximizing policies that fulfill multi-criterion aspirations in
   expectation", arXiv:2408.04385 (v1), https://arxiv.org/abs/2408.04385, DOI:
   https://doi.org/10.1007/978-3-031-73903-3_8. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Cone.Basic
public import Papers.arxiv_2408_04385.Feasibility

import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Reference Policy Search, Cone Criterion, Loop Analysis, and Wendel Iteration Sums

Greedy backwards-induction directional policy (Equation 11), iterative
direction-averaging sequence, cone sufficiency criterion for convex hull containment, refutation
of the Equation (11) non-looping claim (`MAIN.tex` line 551) paired with sharp global cosine
maximization analysis, and the Footnote 3 Wendel random-direction expected iteration identities
($\sum_{k=d+1}^\infty f(k) = d$ and $\mathbb{E}[K] = 2d + 1$), formalizing Section 5 (lines
536–571) of Dima, Fischer, Heitzig, and Oliver (`arXiv:2408.04385v1`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2408_04385.cosineScore`, `stepOffsetFactor`, `greedyDirectionalVal`,
  `greedyDirectionalPolicy`, `greedyRefIter`, `greedyRefPoint`, `greedyRefDir`: Equation (11)
  greedy backwards-induction policy and iterative direction averaging.
- `Papers.arxiv_2408_04385.mem_convexHull_snoc_of_sub_mem_convexCone`: cone sufficiency
  criterion for $x \in \mathrm{conv}\{v_1, \dots, v_k, w\}$.
- `Papers.arxiv_2408_04385.twoStepLoopEnv`, `twoStepLoopEval`,
  `exists_greedyDirectional_loop_twoStep2D`: deterministic two-step 2D counterexample showing
  Equation (11) loops indefinitely with $v_{l+1} = v_l$.
- `Papers.arxiv_2408_04385.IsGlobalCosineMax`, `IsStrictGlobalCosineMax`,
  `globalCosine_step2_ne`, `globalCosine_step3_ne`, `globalCosine_succ_ne_of_strict`,
  `exists_globalCosine_revisit_step4_eq_step1_in_fin3`, `not_forall_ge_globalCosine_eq`: sharp
  global cosine maximization analysis.
- `Papers.arxiv_2408_04385.wendelF`, `wendelF_diag`, `wendelF_sub_succ`,
  `hasSum_choose_pow_two`, `hasSum_wendelF`, `hasSum_wendel_expected`: Footnote 3 Wendel
  identities.

## Source correspondence

`MAIN.tex` (`arXiv:2408.04385v1`, Section 5, lines 536–571):
- Equation (11) (`\label{refpol}`, lines 541–551): `greedyDirectionalPolicy`,
  `pureStateVal_greedyDirectionalPolicy_eq`, `cosineScore_le_greedyDirectionalPolicy`,
  `greedyRefIter`, `greedyRefPoint`, `greedyRefDir`.
- Cone criterion (line 551): `mem_convexHull_snoc_of_sub_mem_convexCone`.
- Loop claim refutation & global cosine repair (line 551):
  `exists_greedyDirectional_loop_twoStep2D`, `globalCosine_step2_ne`, `globalCosine_step3_ne`,
  `globalCosine_succ_ne_of_strict`, `exists_globalCosine_revisit_step4_eq_step1_in_fin3`,
  `not_forall_ge_globalCosine_eq`.
- Footnote 3 (lines 568–571): `wendelF_diag`, `wendelF_sub_succ`, `hasSum_choose_pow_two`,
  `hasSum_wendelF`, `hasSum_wendel_expected`.

## Formalization Notes

1. Line 551 of `MAIN.tex` claims that hyperplane separation prevents $v_{l+1} = v_l$ for the
   Equation (11) backwards-induction policy when $x \in \mathcal{V}(s_0)$. In fact, Equation (11)
   only maximizes the local state-level cosine rather than the global cosine of $V^\pi(s_0) - x$,
   and can loop forever with $v_{k+1} = v_k$ even when $x \in \mathrm{int}\,\mathcal{V}(s_0)$
   (`exists_greedyDirectional_loop_twoStep2D`). Under exact global cosine maximization over
   $S \subseteq \mathbb{R}^d$ with $x \in \mathrm{int}\,\mathrm{conv}(S)$, immediate repetition
   at steps 2 and 3 is impossible (`globalCosine_step2_ne`, `globalCosine_step3_ne`), strict
   global maximizers never repeat consecutively (`globalCosine_succ_ne_of_strict`),
   non-consecutive revisits $v_4 = v_1$ can still occur in 3D
   (`exists_globalCosine_revisit_step4_eq_step1_in_fin3`), and eventual stabilization
   $\forall m \ge l,\, v_m = v_l$ is impossible even without tie-breaking uniqueness
   (`not_forall_ge_globalCosine_eq`).
-/

public section

namespace Papers.arxiv_2408_04385

open Filter Set
open scoped RealInnerProductSpace Topology

/-! ### 1. Cosine Score, Step Offset Factor, and Equation (11) Policy -/

section CosineAndGreedyPolicy

/-- Normalized directional inner product (cosine similarity)
`if z = 0 then 0 else ⟪y, z⟫ / ‖z‖`. -/
noncomputable def cosineScore {d : ℕ} (y z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if z = 0 then 0 else ⟪y, z⟫ / ‖z‖

theorem cosineScore_def {d : ℕ} (y z : EuclideanSpace ℝ (Fin d)) :
    cosineScore y z = if z = 0 then 0 else ⟪y, z⟫ / ‖z‖ := by
  rfl

@[simp]
theorem cosineScore_zero {d : ℕ} (y : EuclideanSpace ℝ (Fin d)) : cosineScore y 0 = 0 := by
  simp [cosineScore_def]

@[simp]
theorem cosineScore_zero_left {d : ℕ} (z : EuclideanSpace ℝ (Fin d)) : cosineScore 0 z = 0 := by
  rw [cosineScore_def]; split_ifs <;> simp

theorem cosineScore_of_ne_zero {d : ℕ} (y : EuclideanSpace ℝ (Fin d))
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ≠ 0) : cosineScore y z = ⟪y, z⟫ / ‖z‖ := by
  rw [cosineScore_def, ite_eq_right_iff.mpr fun h ↦ False.elim (hz h)]

theorem cosineScore_neg_right {d : ℕ} (y z : EuclideanSpace ℝ (Fin d)) :
    cosineScore y (-z) = -cosineScore y z := by
  by_cases hz : z = 0
  · subst hz; simp
  · rw [cosineScore_of_ne_zero y (neg_ne_zero.mpr hz), cosineScore_of_ne_zero y hz,
      inner_neg_right, norm_neg, neg_div]

theorem cosineScore_smul_right {d : ℕ} (y : EuclideanSpace ℝ (Fin d))
    {c : ℝ} (hc : 0 < c) (z : EuclideanSpace ℝ (Fin d)) :
    cosineScore y (c • z) = cosineScore y z := by
  by_cases hz : z = 0
  · subst hz; simp
  · rw [cosineScore_of_ne_zero y (smul_ne_zero hc.ne' hz), cosineScore_of_ne_zero y hz,
      inner_smul_right, norm_smul, Real.norm_of_nonneg hc.le, mul_div_mul_left _ _ hc.ne']

theorem cosineScore_le_norm {d : ℕ} (y z : EuclideanSpace ℝ (Fin d)) :
    cosineScore y z ≤ ‖y‖ := by
  by_cases hz : z = 0
  · rw [hz, cosineScore_zero]; exact norm_nonneg y
  · rw [cosineScore_of_ne_zero y hz, div_le_iff₀ (norm_pos_iff.mpr hz)]
    exact real_inner_le_norm y z

theorem cosineScore_unit_self {d : ℕ} {z : EuclideanSpace ℝ (Fin d)} (hz : z ≠ 0) :
    cosineScore (‖z‖⁻¹ • z) z = 1 := by
  rw [cosineScore_of_ne_zero _ hz, inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq,
    inv_mul_eq_div, div_div, ← sq, div_self (pow_ne_zero 2 (norm_ne_zero_iff.mpr hz))]

theorem continuous_cosineScore_left {d : ℕ} (z : EuclideanSpace ℝ (Fin d)) :
    Continuous (fun y ↦ cosineScore y z) := by
  by_cases hz : z = 0
  · simp_rw [hz, cosineScore_zero]; exact continuous_const
  · simp_rw [cosineScore_of_ne_zero _ hz]
    exact (continuous_inner.comp (continuous_id.prodMk continuous_const)).div_const _

/-- Backwards-induction aspiration offset ratio $\frac{\ell(s)}{\rho(s) + \ell(s)}$ in Equation
(11). -/
noncomputable def stepOffsetFactor {S A : Type*} (E : Environment S A) [Finite S] (s : S) : ℝ :=
  (E.maxStepsToTerm s : ℝ) / ((E.minStepsFromInit s : ℝ) + (E.maxStepsToTerm s : ℝ))

theorem stepOffsetFactor_def {S A : Type*} (E : Environment S A) [Finite S] (s : S) :
    stepOffsetFactor E s =
      (E.maxStepsToTerm s : ℝ) / ((E.minStepsFromInit s : ℝ) + (E.maxStepsToTerm s : ℝ)) := by rfl

theorem add_minStepsFromInit_maxStepsToTerm_pos {S A : Type*} (E : Environment S A) [Finite S]
    {s : S} (hs : s ∉ E.termStates) :
    0 < (E.minStepsFromInit s : ℝ) + (E.maxStepsToTerm s : ℝ) := by
  have h1 : (1 : ℝ) ≤ (E.maxStepsToTerm s : ℝ) := mod_cast E.one_le_maxStepsToTerm_of_notMem hs
  linarith [show (0 : ℝ) ≤ (E.minStepsFromInit s : ℝ) from Nat.cast_nonneg _]

theorem stepOffsetFactor_pos {S A : Type*} (E : Environment S A) [Finite S]
    {s : S} (hs : s ∉ E.termStates) : 0 < stepOffsetFactor E s := by
  rw [stepOffsetFactor_def]
  have h1 : (1 : ℝ) ≤ (E.maxStepsToTerm s : ℝ) := mod_cast E.one_le_maxStepsToTerm_of_notMem hs
  exact div_pos (by linarith) (add_minStepsFromInit_maxStepsToTerm_pos E hs)

@[simp]
theorem stepOffsetFactor_of_mem_termStates {S A : Type*} (E : Environment S A) [Finite S]
    {s : S} (hs : s ∈ E.termStates) : stepOffsetFactor E s = 0 := by
  simp [stepOffsetFactor_def, hs]

@[simp]
theorem stepOffsetFactor_initState {S A : Type*} (E : Environment S A) [Finite S]
    (hs₀ : E.initState ∉ E.termStates) : stepOffsetFactor E E.initState = 1 := by
  rw [stepOffsetFactor_def, E.minStepsFromInit_initState, Nat.cast_zero, zero_add]
  have hpos : (0 : ℝ) < (E.maxStepsToTerm E.initState : ℝ) := by
    exact_mod_cast E.one_le_maxStepsToTerm_of_notMem hs₀
  exact div_self hpos.ne'

section GreedyBackwardsInduction

variable {S A : Type*} [Finite S] [Finite A] [Nonempty A] {d : ℕ}

private noncomputable def chooseMaxCosineAction
    (x y : EuclideanSpace ℝ (Fin d)) (factor : ℝ) (q : A → EuclideanSpace ℝ (Fin d)) : A := by
  classical
  let _ : Fintype A := Fintype.ofFinite A
  exact (Finset.exists_max_image Finset.univ
    (fun a ↦ cosineScore y (q a - factor • x)) Finset.univ_nonempty).choose

private lemma le_chooseMaxCosineAction
    (x y : EuclideanSpace ℝ (Fin d)) (factor : ℝ) (q : A → EuclideanSpace ℝ (Fin d)) (a : A) :
    cosineScore y (q a - factor • x) ≤
      cosineScore y (q (chooseMaxCosineAction x y factor q) - factor • x) := by
  classical
  let _ : Fintype A := Fintype.ofFinite A
  exact (Finset.exists_max_image Finset.univ
    (fun b ↦ cosineScore y (q b - factor • x)) Finset.univ_nonempty).choose_spec.2
    a (Finset.mem_univ a)

private noncomputable def greedyDirectionalStep (E : Environment S A) (f : EvalFn E d)
    (x y : EuclideanSpace ℝ (Fin d)) (u : S)
    (rec : ∀ w : S, E.Step u w → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) := by
  classical
  exact if hu : u ∈ E.termStates then 0
  else
    let q : A → EuclideanSpace ℝ (Fin d) := fun a ↦
      pmfExpect (E.trans ⟨u, hu⟩ a) fun s' ↦
        f ⟨u, hu⟩ a s' +
          if htr : E.trans ⟨u, hu⟩ a s' ≠ 0 then
            rec s'.1 (E.step_of_trans_ne_zero ⟨u, hu⟩ a s' htr)
          else 0
    q (chooseMaxCosineAction x y (stepOffsetFactor E u) q)

/-- State value function calculated by backwards induction along Equation (11).
-/
noncomputable def greedyDirectionalVal (E : Environment S A) (f : EvalFn E d)
    (x y : EuclideanSpace ℝ (Fin d)) : S → EuclideanSpace ℝ (Fin d) :=
  E.wellFounded_inv_step.fix (greedyDirectionalStep E f x y)

@[simp]
theorem greedyDirectionalVal_of_mem_termStates (E : Environment S A) (f : EvalFn E d)
    (x y : EuclideanSpace ℝ (Fin d)) {s : S} (hs : s ∈ E.termStates) :
    greedyDirectionalVal E f x y s = 0 := by
  rw [greedyDirectionalVal, WellFounded.fix_eq, greedyDirectionalStep]
  split_ifs; rfl

/-- Greedy backwards-induction directional policy $\pi$ of Equation (11) (`\label{refpol}`,
`MAIN.tex` lines 543–548). -/
noncomputable def greedyDirectionalPolicy (E : Environment S A) (f : EvalFn E d)
    (x y : EuclideanSpace ℝ (Fin d)) : PureMarkovPolicy E :=
  fun s ↦ chooseMaxCosineAction x y (stepOffsetFactor E s.1) fun a ↦
    pmfExpect (E.trans s a) fun s' ↦ f s a s' + greedyDirectionalVal E f x y s'.1

/-- The expected Total of `greedyDirectionalPolicy E f x y` coincides at every state with
`greedyDirectionalVal E f x y`. -/
theorem pureStateVal_greedyDirectionalPolicy_eq (E : Environment S A) (f : EvalFn E d)
    (x y : EuclideanSpace ℝ (Fin d)) (s : S) :
    pureStateVal (greedyDirectionalPolicy E f x y) f s = greedyDirectionalVal E f x y s := by
  set π := greedyDirectionalPolicy E f x y
  refine E.wellFounded_inv_step.induction
    (C := fun z ↦ pureStateVal π f z = greedyDirectionalVal E f x y z) s fun z ih ↦ ?_
  have hfix : greedyDirectionalVal E f x y z =
      greedyDirectionalStep E f x y z (fun w _ ↦ greedyDirectionalVal E f x y w) :=
    WellFounded.fix_eq E.wellFounded_inv_step (greedyDirectionalStep E f x y) z
  by_cases hz : z ∈ E.termStates
  · rw [pureStateVal_of_mem_termStates π f hz, greedyDirectionalVal_of_mem_termStates E f x y hz]
  · classical
    rw [pureStateVal_eq_pureActionVal π f ⟨z, hz⟩, pureActionVal_eq_expect, hfix,
      greedyDirectionalStep]
    split_ifs
    dsimp only
    have hq_eq : (fun a : A ↦ pmfExpect (E.trans ⟨z, hz⟩ a) fun s' ↦
        f ⟨z, hz⟩ a s' +
          if _ : E.trans ⟨z, hz⟩ a s' ≠ 0 then greedyDirectionalVal E f x y s'.1 else 0) =
        fun a : A ↦ pmfExpect (E.trans ⟨z, hz⟩ a) fun s' ↦
          f ⟨z, hz⟩ a s' + greedyDirectionalVal E f x y s'.1 :=
      funext fun a ↦ pmfExpect_congr_support fun s' hs' ↦ by
        rw [dite_eq_left_of_eq_true (eq_true hs')]
    have ha_eq : chooseMaxCosineAction x y (stepOffsetFactor E z)
        (fun a : A ↦ pmfExpect (E.trans ⟨z, hz⟩ a) fun s' ↦
          f ⟨z, hz⟩ a s' +
            if _ : E.trans ⟨z, hz⟩ a s' ≠ 0 then greedyDirectionalVal E f x y s'.1 else 0) =
        π ⟨z, hz⟩ := congrArg (chooseMaxCosineAction x y (stepOffsetFactor E z)) hq_eq
    rw [congrFun hq_eq, ha_eq]
    exact pmfExpect_congr_support fun s' hs' ↦
      congrArg (f ⟨z, hz⟩ (π ⟨z, hz⟩) s' + ·)
        (ih s'.1 (E.step_of_trans_ne_zero ⟨z, hz⟩ _ s' hs'))

/-- Equation (11) greedy optimality: at every non-terminal state $s$, the
action chosen by `greedyDirectionalPolicy E f x y` maximizes the normalized inner product with
`y` of $Q^\pi(s, a) - \frac{\ell(s)}{\rho(s) + \ell(s)} x$. -/
theorem cosineScore_le_greedyDirectionalPolicy (E : Environment S A) (f : EvalFn E d)
    (x y : EuclideanSpace ℝ (Fin d)) (s : E.NonTerminal) (a : A) :
    let π := greedyDirectionalPolicy E f x y
    cosineScore y (pureActionVal π f s a - stepOffsetFactor E s.1 • x) ≤
      cosineScore y (pureActionVal π f s (π s) - stepOffsetFactor E s.1 • x) := by
  dsimp only
  set π := greedyDirectionalPolicy E f x y
  have hq : ∀ b : A, pureActionVal π f s b =
      pmfExpect (E.trans s b) fun s' ↦ f s b s' + greedyDirectionalVal E f x y s'.1 := by
    intro b; rw [pureActionVal_eq_expect]
    exact pmfExpect_congr_support fun s' _ ↦ by rw [pureStateVal_greedyDirectionalPolicy_eq]
  rw [hq a, hq (π s)]
  exact le_chooseMaxCosineAction x y (stepOffsetFactor E s.1)
    (fun b ↦ pmfExpect (E.trans s b) fun s' ↦ f s b s' + greedyDirectionalVal E f x y s'.1) a

private noncomputable def greedyRefAccum (E : Environment S A) (f : EvalFn E d)
    (x y₁ : EuclideanSpace ℝ (Fin d)) :
    ℕ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)
  | 0 => (y₁, 0)
  | k + 1 =>
    let prev := greedyRefAccum E f x y₁ k
    let vk := pureStateVal (greedyDirectionalPolicy E f x prev.1) f E.initState
    let ek := ‖x - vk‖⁻¹ • (x - vk)
    let sk1 := prev.2 + ek
    (((k + 1 : ℕ) : ℝ)⁻¹ • sk1, sk1)

/-- Iterative target direction sequence $y_k$ generated by Section 5 (0-indexed: `y 0 = y₁`, and
`y (k + 1) = (k + 1)⁻¹ • ∑ i : Fin (k + 1), e_i`). -/
noncomputable def greedyRefIter (E : Environment S A) (f : EvalFn E d)
    (x y₁ : EuclideanSpace ℝ (Fin d)) (k : ℕ) : EuclideanSpace ℝ (Fin d) :=
  (greedyRefAccum E f x y₁ k).1

/-- Candidate reference value $v_k = V^{\pi_k}(s_0)$ at step `k` of the Section 5 iteration. -/
noncomputable def greedyRefPoint (E : Environment S A) (f : EvalFn E d)
    (x y₁ : EuclideanSpace ℝ (Fin d)) (k : ℕ) : EuclideanSpace ℝ (Fin d) :=
  pureStateVal (greedyDirectionalPolicy E f x (greedyRefIter E f x y₁ k)) f E.initState

/-- Unit residual direction $e_k = (x - v_k) / \|x - v_k\|_2$ at step `k` of the Section 5
iteration. -/
noncomputable def greedyRefDir (E : Environment S A) (f : EvalFn E d)
    (x y₁ : EuclideanSpace ℝ (Fin d)) (k : ℕ) : EuclideanSpace ℝ (Fin d) :=
  ‖x - greedyRefPoint E f x y₁ k‖⁻¹ • (x - greedyRefPoint E f x y₁ k)

theorem greedyRefPoint_def (E : Environment S A) (f : EvalFn E d)
    (x y₁ : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    greedyRefPoint E f x y₁ k =
      pureStateVal (greedyDirectionalPolicy E f x (greedyRefIter E f x y₁ k)) f E.initState := by
  rfl

theorem greedyRefDir_def (E : Environment S A) (f : EvalFn E d)
    (x y₁ : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    greedyRefDir E f x y₁ k =
      ‖x - greedyRefPoint E f x y₁ k‖⁻¹ • (x - greedyRefPoint E f x y₁ k) := by
  rfl

@[simp]
theorem greedyRefIter_zero (E : Environment S A) (f : EvalFn E d)
    (x y₁ : EuclideanSpace ℝ (Fin d)) : greedyRefIter E f x y₁ 0 = y₁ := by
  rfl

private lemma greedyRefAccum_snd_eq_sum (E : Environment S A) (f : EvalFn E d)
    (x y₁ : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    (greedyRefAccum E f x y₁ k).2 = ∑ i : Fin k, greedyRefDir E f x y₁ i.1 := by
  induction k with
  | zero => simp [greedyRefAccum]
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [← ih]
    rfl

theorem greedyRefIter_succ (E : Environment S A) (f : EvalFn E d)
    (x y₁ : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    greedyRefIter E f x y₁ (k + 1) =
      ((k + 1 : ℕ) : ℝ)⁻¹ • ∑ i : Fin (k + 1), greedyRefDir E f x y₁ i.1 := by
  change (greedyRefAccum E f x y₁ (k + 1)).1 = _
  rw [← greedyRefAccum_snd_eq_sum E f x y₁ (k + 1)]
  rfl

end GreedyBackwardsInduction

end CosineAndGreedyPolicy

/-! ### 2. Cone Sufficiency Criterion (`MAIN.tex` line 551) -/

section ConeCriterion

/-- Cone sufficiency criterion (`MAIN.tex` line 551): if
$w - x \in \mathrm{cone}\{x - v_1, \dots, x - v_k\}$, then
$x \in \mathrm{conv}\{v_1, \dots, v_k, w\}$. -/
theorem mem_convexHull_snoc_of_sub_mem_convexCone {V : Type*} [AddCommGroup V] [Module ℝ V]
    {k : ℕ} {x w : V} {v : Fin k → V}
    (hw : w - x ∈ (ConvexCone.hull ℝ (Set.range fun i ↦ x - v i) : Set V)) :
    x ∈ convexHull ℝ (Set.range (Fin.snoc v w)) := by
  let C : ConvexCone ℝ V :=
    { carrier := {z : V | ∃ r : ℝ, 0 < r ∧ ∃ y ∈ convexHull ℝ (Set.range v), z = r • (x - y)}
      smul_mem' := fun c hc z ⟨r, hr, y, hy, hz⟩ ↦
        ⟨c * r, mul_pos hc hr, y, hy, by rw [hz, mul_smul]⟩
      add_mem' := fun z₁ ⟨r₁, hr₁, y₁, hy₁, hz₁⟩ z₂ ⟨r₂, hr₂, y₂, hy₂, hz₂⟩ ↦ by
        have hpos : 0 < r₁ + r₂ := add_pos hr₁ hr₂
        refine ⟨r₁ + r₂, hpos, (r₁ / (r₁ + r₂)) • y₁ + (r₂ / (r₁ + r₂)) • y₂,
          (convex_convexHull ℝ (Set.range v)) hy₁ hy₂ (div_nonneg hr₁.le hpos.le)
            (div_nonneg hr₂.le hpos.le) (by rw [← add_div, div_self hpos.ne']), ?_⟩
        rw [hz₁, hz₂]
        simp only [smul_sub, smul_add, smul_smul, mul_div_cancel₀ _ hpos.ne']
        rw [add_smul]; abel }
  have hsub : (Set.range fun i : Fin k ↦ x - v i) ⊆ (C : Set V) := by
    rintro _ ⟨i, rfl⟩
    exact ⟨1, one_pos, v i, subset_convexHull ℝ _ ⟨i, rfl⟩, by rw [one_smul]⟩
  obtain ⟨r, hr, y, hy, heq⟩ := ConvexCone.hull_min hsub hw
  have hpos : 0 < 1 + r := by linarith
  have hy_snoc : y ∈ convexHull ℝ (Set.range (Fin.snoc v w)) :=
    convexHull_mono (by rintro _ ⟨i, rfl⟩; exact ⟨i.castSucc, by simp⟩) hy
  have hw_snoc : w ∈ convexHull ℝ (Set.range (Fin.snoc v w)) :=
    subset_convexHull ℝ _ ⟨Fin.last k, by simp⟩
  have hx1 : (1 + r) • x = r • y + w := by
    rw [add_smul, one_smul]
    calc
      x + r • x = x + r • (x - y) + r • y := by rw [smul_sub]; abel
      _ = x + (w - x) + r • y := by rw [heq]
      _ = r • y + w := by abel
  have hcomb : x = (r / (1 + r)) • y + (1 / (1 + r)) • w := by
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_comm r _, mul_comm (1 : ℝ) _, ← smul_smul,
      ← smul_smul, ← smul_add, one_smul, ← hx1, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]
  rw [hcomb]
  exact (convex_convexHull ℝ (Set.range (Fin.snoc v w))) hy_snoc hw_snoc
    (div_nonneg hr.le hpos.le) (div_nonneg zero_le_one hpos.le)
    (by rw [← add_div, add_comm r 1, div_self hpos.ne'])

end ConeCriterion

/-! ### 3. Erratum #1: Equation (11) Loop Counterexample and Sharp Global-Cosine Analysis -/

section LoopCounterexample

private def vec2 (a b : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![a, b]

private lemma inner_vec2 (a₁ a₂ b₁ b₂ : ℝ) :
    ⟪vec2 a₁ a₂, vec2 b₁ b₂⟫ = a₁ * b₁ + a₂ * b₂ := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [vec2, RCLike.inner_apply, mul_comm]

private lemma norm_vec2_sq (a b : ℝ) : ‖vec2 a b‖ ^ 2 = a * a + b * b := by
  rw [← real_inner_self_eq_norm_sq, inner_vec2]

private lemma affineIndependent_vec2_of_det {p : Fin 3 → EuclideanSpace ℝ (Fin 2)}
    (hdet : ((p 1 - p 0).ofLp 0) * ((p 2 - p 0).ofLp 1) -
      ((p 1 - p 0).ofLp 1) * ((p 2 - p 0).ofLp 0) ≠ 0) :
    AffineIndependent ℝ p := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ p 0, Fintype.linearIndependent_iff]
  intro g hg j
  let e : Fin 2 ≃ {x : Fin 3 // x ≠ 0} :=
    { toFun := fun i ↦ ⟨i.succ, Fin.succ_ne_zero i⟩
      invFun := fun x ↦ x.1.pred x.2
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun x ↦ by
        rcases x with ⟨k, hk⟩; fin_cases k <;> [exact False.elim (hk rfl); rfl; rfl] }
  rw [← e.sum_comp, Fin.sum_univ_two] at hg
  have hg0 : g ⟨1, by decide⟩ * (p 1 - p 0).ofLp 0 +
      g ⟨2, by decide⟩ * (p 2 - p 0).ofLp 0 = 0 := by
    simpa [e] using congrFun (congrArg WithLp.ofLp hg) 0
  have hg1 : g ⟨1, by decide⟩ * (p 1 - p 0).ofLp 1 +
      g ⟨2, by decide⟩ * (p 2 - p 0).ofLp 1 = 0 := by
    simpa [e] using congrFun (congrArg WithLp.ofLp hg) 1
  have h1 : g ⟨1, by decide⟩ = 0 := (mul_eq_zero.mp (by
    linear_combination (p 2 - p 0).ofLp 1 * hg0 - (p 2 - p 0).ofLp 0 * hg1)).resolve_right hdet
  have h2 : g ⟨2, by decide⟩ = 0 := (mul_eq_zero.mp (by
    linear_combination (p 1 - p 0).ofLp 0 * hg1 - (p 1 - p 0).ofLp 1 * hg0)).resolve_right hdet
  rcases j with ⟨k, hk⟩; fin_cases k <;> [exact False.elim (hk rfl); exact h1; exact h2]

/-- Deterministic two-step acyclic environment on `Fin 3` (`0` initial, `1` intermediate, `2`
terminal) with three actions (`Fin 3`), refuting the Equation (11) non-looping claim (`MAIN.tex`
line 551). -/
noncomputable def twoStepLoopEnv : Environment (Fin 3) (Fin 3) where
  initState := 0
  termStates := {2}
  termStates_nonempty := ⟨2, rfl⟩
  trans s _ := if s.1 = 0 then PMF.pure ⟨1, by decide⟩ else PMF.pure ⟨2, by decide⟩
  acyclic := by
    intro s hs
    have hlt : ∀ {u v : Fin 3},
        (∃ (hu : u ∉ ({2} : Set (Fin 3))) (_ : Fin 3) (hv : v ≠ (0 : Fin 3)),
          (if (⟨u, hu⟩ : {s : Fin 3 // s ∉ ({2} : Set (Fin 3))}).1 = 0 then
            (PMF.pure ⟨1, by decide⟩ : PMF {s' : Fin 3 // s' ≠ 0})
          else PMF.pure ⟨2, by decide⟩) ⟨v, hv⟩ ≠ 0) → u < v := by
      rintro u v ⟨hu, _, hv, hne⟩
      by_cases hu0 : u = 0
      · subst hu0; simp only [↓reduceIte] at hne
        have hv1 : v = 1 := by by_contra h; exact hne (by simp [h])
        rw [hv1]; decide
      · have hu1 : u = 1 := by have : u ≠ 2 := hu; omega
        simp only [hu0, ↓reduceIte] at hne
        have hv2 : v = 2 := by by_contra h; exact hne (by simp [h])
        rw [hu1, hv2]; decide
    have htr : ∀ {u v : Fin 3},
        Relation.TransGen (fun u v ↦
          ∃ (hu : u ∉ ({2} : Set (Fin 3))) (_ : Fin 3) (hv : v ≠ (0 : Fin 3)),
            (if (⟨u, hu⟩ : {s : Fin 3 // s ∉ ({2} : Set (Fin 3))}).1 = 0 then
              (PMF.pure ⟨1, by decide⟩ : PMF {s' : Fin 3 // s' ≠ 0})
            else PMF.pure ⟨2, by decide⟩) ⟨v, hv⟩ ≠ 0) u v → u < v := by
      intro u v h; induction h with
      | single h1 => exact hlt h1
      | tail _ h2 ih => exact ih.trans (hlt h2)
    exact lt_irrefl s (htr hs)

@[simp]
theorem twoStepLoopEnv_initState : twoStepLoopEnv.initState = 0 := by rfl

@[simp]
theorem twoStepLoopEnv_termStates : twoStepLoopEnv.termStates = {2} := by rfl

/-- Evaluation function on `twoStepLoopEnv`: `f(0, _, 1) = (-20, 0)`, `f(1, 0, 2) = (10, 0)`,
`f(1, 1, 2) = (40, 1)`, and `f(1, 2, 2) = (40, -1)`. -/
def twoStepLoopEval : EvalFn twoStepLoopEnv 2 := fun s a _ ↦
  if s.1 = 0 then vec2 (-20) 0
  else match a with | 0 => vec2 10 0 | 1 => vec2 40 1 | 2 => vec2 40 (-1)

private lemma twoStepLoopEnv_trans_zero (hs : (0 : Fin 3) ∉ twoStepLoopEnv.termStates)
    (a : Fin 3) : twoStepLoopEnv.trans ⟨0, hs⟩ a = PMF.pure ⟨1, by decide⟩ := by
  simp [twoStepLoopEnv]

private lemma twoStepLoopEnv_trans_one (hs : (1 : Fin 3) ∉ twoStepLoopEnv.termStates)
    (a : Fin 3) : twoStepLoopEnv.trans ⟨1, hs⟩ a = PMF.pure ⟨2, by decide⟩ := by
  simp [twoStepLoopEnv]

private lemma stepOffsetFactor_twoStepLoopEnv_one :
    stepOffsetFactor twoStepLoopEnv 1 = 1 / 2 := by
  have h1 : (1 : Fin 3) ∉ twoStepLoopEnv.termStates := by simp
  have h2 : (2 : Fin 3) ∈ twoStepLoopEnv.termStates := by simp
  have h01 : twoStepLoopEnv.Step 0 1 := twoStepLoopEnv.step_iff.mpr
    ⟨by simp, 0, by decide, by rw [twoStepLoopEnv_trans_zero (by simp) 0]; simp [PMF.pure_apply]⟩
  have h12 : twoStepLoopEnv.Step 1 2 := twoStepLoopEnv.step_iff.mpr
    ⟨h1, 0, by decide, by rw [twoStepLoopEnv_trans_one h1 0]; simp [PMF.pure_apply]⟩
  have hmax1 : twoStepLoopEnv.maxStepsToTerm 1 = 1 := by
    refine twoStepLoopEnv.maxStepsToTerm_eq_succ_of_step_of_forall h12
      (twoStepLoopEnv.maxStepsToTerm_of_mem_termStates h2) fun v hv ↦ ?_
    obtain ⟨_, a, hv0, htr⟩ := twoStepLoopEnv.step_iff.mp hv
    rw [twoStepLoopEnv_trans_one h1 a] at htr
    have hv2 : v = 2 := by
      by_contra hne; exact htr (by simp [PMF.pure_apply, Subtype.ext_iff, hne])
    rw [hv2, twoStepLoopEnv.maxStepsToTerm_of_mem_termStates h2]
  have hmin1 : twoStepLoopEnv.minStepsFromInit 1 = 1 := by
    refine twoStepLoopEnv.minStepsFromInit_eq_of_reachableInSteps
      (Environment.ReachableInSteps.zero.succ h01) fun m hm ↦ ?_
    have hm0 : m = 0 := by omega
    subst hm0; rintro hr; cases hr
  rw [stepOffsetFactor_def, hmax1, hmin1]; norm_num

private lemma pureActionVal_twoStepLoop_one (π : PureMarkovPolicy twoStepLoopEnv)
    (h1 : (1 : Fin 3) ∉ twoStepLoopEnv.termStates) (a : Fin 3) :
    pureActionVal π twoStepLoopEval ⟨1, h1⟩ a = twoStepLoopEval ⟨1, h1⟩ a ⟨2, by decide⟩ := by
  rw [pureActionVal_eq_expect, twoStepLoopEnv_trans_one h1 a, pmfExpect_pure,
    pureStateVal_of_mem_termStates π twoStepLoopEval (by simp), add_zero]

private lemma pureStateVal_twoStepLoop_zero (π : PureMarkovPolicy twoStepLoopEnv) :
    pureStateVal π twoStepLoopEval 0 =
      vec2 (-20) 0 + twoStepLoopEval ⟨1, by simp⟩ (π ⟨1, by simp⟩) ⟨2, by decide⟩ := by
  have h0 : (0 : Fin 3) ∉ twoStepLoopEnv.termStates := by simp
  have h1 : (1 : Fin 3) ∉ twoStepLoopEnv.termStates := by simp
  rw [pureStateVal_eq_pureActionVal π twoStepLoopEval ⟨0, h0⟩, pureActionVal_eq_expect,
    twoStepLoopEnv_trans_zero h0 _, pmfExpect_pure]
  have h1val : pureStateVal π twoStepLoopEval 1 =
      twoStepLoopEval ⟨1, h1⟩ (π ⟨1, h1⟩) ⟨2, by decide⟩ := by
    change pureStateVal π twoStepLoopEval (⟨1, h1⟩ : twoStepLoopEnv.NonTerminal).1 = _
    rw [pureStateVal_eq_pureActionVal, pureActionVal_twoStepLoop_one]
  rw [h1val]; rfl

private lemma mem_interior_stateFeasibilitySet_twoStepLoop :
    vec2 10 0 ∈ interior (stateFeasibilitySet twoStepLoopEnv twoStepLoopEval 0) := by
  let πs : Fin 3 → PureMarkovPolicy twoStepLoopEnv := fun j _ ↦ j
  let pts : Fin 3 → EuclideanSpace ℝ (Fin 2) := fun j ↦ pureStateVal (πs j) twoStepLoopEval 0
  have hpts0 : pts 0 = vec2 (-10) 0 := by
    rw [show pts 0 = pureStateVal (πs 0) twoStepLoopEval 0 from rfl,
      pureStateVal_twoStepLoop_zero]
    ext k; fin_cases k <;> simp [πs, twoStepLoopEval, vec2]; norm_num
  have hpts1 : pts 1 = vec2 20 1 := by
    rw [show pts 1 = pureStateVal (πs 1) twoStepLoopEval 0 from rfl,
      pureStateVal_twoStepLoop_zero]
    ext k; fin_cases k <;> simp [πs, twoStepLoopEval, vec2]; norm_num
  have hpts2 : pts 2 = vec2 20 (-1) := by
    rw [show pts 2 = pureStateVal (πs 2) twoStepLoopEval 0 from rfl,
      pureStateVal_twoStepLoop_zero]
    ext k; fin_cases k <;> simp [πs, twoStepLoopEval, vec2]; norm_num
  have haff : AffineIndependent ℝ pts := by
    refine affineIndependent_vec2_of_det ?_
    rw [hpts0, hpts1, hpts2]; simp [vec2]; norm_num
  let b : AffineBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 2)) :=
    ⟨pts, haff, haff.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr
      (by simp [finrank_euclideanSpace])⟩
  have hb : ∀ i : Fin 3, b i = pts i := fun _ ↦ rfl
  have hcent : Finset.univ.centroid ℝ b = vec2 10 0 := by
    rw [Finset.centroid_def, Finset.univ.affineCombination_eq_linear_combination _ _
      (Finset.sum_centroidWeights_eq_one_of_nonempty _ _ Finset.univ_nonempty),
      Fin.sum_univ_three, hb 0, hb 1, hb 2, hpts0, hpts1, hpts2]
    ext k; fin_cases k <;> simp [vec2]; norm_num
  have hsub : convexHull ℝ (Set.range b) ⊆
      stateFeasibilitySet twoStepLoopEnv twoStepLoopEval 0 :=
    convexHull_min (by rintro _ ⟨j, rfl⟩; exact pureStateVal_mem_stateFeasibilitySet _ _ 0)
      (convex_stateFeasibilitySet twoStepLoopEnv twoStepLoopEval 0)
  have hmem := b.centroid_mem_interior_convexHull
  rw [hcent] at hmem; exact interior_mono hsub hmem

private lemma pureStateVal_twoStepLoop_eq_of_eq11 (π : PureMarkovPolicy twoStepLoopEnv)
    (hopt : ∀ (s : twoStepLoopEnv.NonTerminal) (a : Fin 3),
      cosineScore (vec2 1 0) (pureActionVal π twoStepLoopEval s a -
        stepOffsetFactor twoStepLoopEnv s.1 • vec2 10 0) ≤
      cosineScore (vec2 1 0) (pureActionVal π twoStepLoopEval s (π s) -
        stepOffsetFactor twoStepLoopEnv s.1 • vec2 10 0)) :
    pureStateVal π twoStepLoopEval 0 = vec2 (-10) 0 := by
  have h1 : (1 : Fin 3) ∉ twoStepLoopEnv.termStates := by simp
  have hscore0 : cosineScore (vec2 1 0)
      (pureActionVal π twoStepLoopEval ⟨1, h1⟩ 0 -
        stepOffsetFactor twoStepLoopEnv 1 • vec2 10 0) = 1 := by
    rw [pureActionVal_twoStepLoop_one, stepOffsetFactor_twoStepLoopEnv_one]
    have hz : twoStepLoopEval ⟨1, h1⟩ 0 ⟨2, by decide⟩ - (1 / 2 : ℝ) • vec2 10 0 =
        vec2 5 0 := by ext k; fin_cases k <;> simp [twoStepLoopEval, vec2]; norm_num
    have hne : vec2 5 0 ≠ 0 := fun h ↦ by
      have h0 := congrFun (congrArg WithLp.ofLp h) 0; simp [vec2] at h0
    have hnorm : ‖vec2 5 0‖ = 5 := by
      have hsq : ‖vec2 5 0‖ ^ 2 = 25 := by rw [norm_vec2_sq]; norm_num
      nlinarith [norm_nonneg (vec2 5 0)]
    rw [hz, cosineScore_of_ne_zero _ hne, inner_vec2, hnorm]; norm_num
  have hscore_lt : ∀ {a : Fin 3} (y₂ : ℝ),
      twoStepLoopEval ⟨1, h1⟩ a ⟨2, by decide⟩ - (1 / 2 : ℝ) • vec2 10 0 = vec2 35 y₂ →
      y₂ ^ 2 = 1 →
      cosineScore (vec2 1 0) (pureActionVal π twoStepLoopEval ⟨1, h1⟩ a -
        stepOffsetFactor twoStepLoopEnv 1 • vec2 10 0) < 1 := by
    intro a y₂ hz hy2
    rw [pureActionVal_twoStepLoop_one, stepOffsetFactor_twoStepLoopEnv_one, hz]
    have hne : vec2 35 y₂ ≠ 0 := fun h ↦ by
      have h0 := congrFun (congrArg WithLp.ofLp h) 0; simp [vec2] at h0
    have hnorm : 35 < ‖vec2 35 y₂‖ := by
      have hsq : ‖vec2 35 y₂‖ ^ 2 = 1226 := by rw [norm_vec2_sq]; linarith
      nlinarith [norm_nonneg (vec2 35 y₂)]
    rw [cosineScore_of_ne_zero _ hne, inner_vec2, div_lt_one (norm_pos_iff.mpr hne)]; linarith
  have hscore1 : cosineScore (vec2 1 0) (pureActionVal π twoStepLoopEval ⟨1, h1⟩ 1 -
      stepOffsetFactor twoStepLoopEnv 1 • vec2 10 0) < 1 :=
    hscore_lt 1 (by ext k; fin_cases k <;> simp [twoStepLoopEval, vec2]; norm_num) (by norm_num)
  have hscore2 : cosineScore (vec2 1 0) (pureActionVal π twoStepLoopEval ⟨1, h1⟩ 2 -
      stepOffsetFactor twoStepLoopEnv 1 • vec2 10 0) < 1 :=
    hscore_lt (-1) (by ext k; fin_cases k <;> simp [twoStepLoopEval, vec2]; norm_num)
      (by norm_num)
  have hπ1 : π ⟨1, h1⟩ = 0 := by
    have hle := hopt ⟨1, h1⟩ 0; rw [hscore0] at hle
    have hfin : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2 := by decide
    rcases hfin (π ⟨1, h1⟩) with ha | ha | ha
    · exact ha
    · rw [ha] at hle; linarith
    · rw [ha] at hle; linarith
  rw [pureStateVal_twoStepLoop_zero, hπ1]
  ext k; fin_cases k <;> simp [twoStepLoopEval, vec2]; norm_num

/-- **Erratum #1 refutation** (`MAIN.tex` line 551): on `twoStepLoopEnv` with `twoStepLoopEval`,
`x = (10, 0) ∈ interior (stateFeasibilitySet E f 0)` and `y₁ = (1, 0)` (unit vector), every pure
policy satisfying Equation (11) at `y₁` yields `(-10, 0)` at `s₀`, and the Section 5 iteration
loops forever at `v_k = (-10, 0)` and `y_k = (1, 0)` for all `k`. -/
theorem exists_greedyDirectional_loop_twoStep2D :
    let E := twoStepLoopEnv
    let f := twoStepLoopEval
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![10, 0]
    let y₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let v₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-10, 0]
    x ∈ interior (stateFeasibilitySet E f E.initState) ∧
    ‖y₁‖ = 1 ∧
    (∀ π : PureMarkovPolicy E,
      (∀ (s : E.NonTerminal) (a : Fin 3),
        cosineScore y₁ (pureActionVal π f s a - stepOffsetFactor E s.1 • x) ≤
          cosineScore y₁ (pureActionVal π f s (π s) - stepOffsetFactor E s.1 • x)) →
      pureStateVal π f E.initState = v₀) ∧
    (∀ k : ℕ, greedyRefIter E f x y₁ k = y₁ ∧ greedyRefPoint E f x y₁ k = v₀) ∧
    (∀ l : ℕ, greedyRefPoint E f x y₁ (l + 1) = greedyRefPoint E f x y₁ l ∧
      greedyRefPoint E f x y₁ l ≠ x) := by
  dsimp only
  change vec2 10 0 ∈ interior (stateFeasibilitySet twoStepLoopEnv twoStepLoopEval 0) ∧
    ‖vec2 1 0‖ = 1 ∧ (∀ π : PureMarkovPolicy twoStepLoopEnv,
      (∀ (s : twoStepLoopEnv.NonTerminal) (a : Fin 3),
        cosineScore (vec2 1 0) (pureActionVal π twoStepLoopEval s a -
          stepOffsetFactor twoStepLoopEnv s.1 • vec2 10 0) ≤
        cosineScore (vec2 1 0) (pureActionVal π twoStepLoopEval s (π s) -
          stepOffsetFactor twoStepLoopEnv s.1 • vec2 10 0)) →
      pureStateVal π twoStepLoopEval 0 = vec2 (-10) 0) ∧
    (∀ k : ℕ, greedyRefIter twoStepLoopEnv twoStepLoopEval (vec2 10 0) (vec2 1 0) k = vec2 1 0 ∧
      greedyRefPoint twoStepLoopEnv twoStepLoopEval (vec2 10 0) (vec2 1 0) k = vec2 (-10) 0) ∧
    (∀ l : ℕ, greedyRefPoint twoStepLoopEnv twoStepLoopEval (vec2 10 0) (vec2 1 0) (l + 1) =
        greedyRefPoint twoStepLoopEnv twoStepLoopEval (vec2 10 0) (vec2 1 0) l ∧
      greedyRefPoint twoStepLoopEnv twoStepLoopEval (vec2 10 0) (vec2 1 0) l ≠ vec2 10 0)
  have hy1_norm : ‖vec2 1 0‖ = 1 := by
    have hsq : ‖vec2 1 0‖ ^ 2 = 1 := by rw [norm_vec2_sq]; norm_num
    nlinarith [norm_nonneg (vec2 1 0)]
  have hstep_v : pureStateVal
      (greedyDirectionalPolicy twoStepLoopEnv twoStepLoopEval (vec2 10 0) (vec2 1 0))
      twoStepLoopEval 0 = vec2 (-10) 0 :=
    pureStateVal_twoStepLoop_eq_of_eq11 _
      (cosineScore_le_greedyDirectionalPolicy twoStepLoopEnv twoStepLoopEval _ _)
  have he : ‖vec2 10 0 - vec2 (-10) 0‖⁻¹ • (vec2 10 0 - vec2 (-10) 0) = vec2 1 0 := by
    have hdiff : vec2 10 0 - vec2 (-10) 0 = vec2 20 0 := by
      ext k; fin_cases k <;> simp [vec2]; norm_num
    have hnorm : ‖vec2 20 0‖ = 20 := by
      have hsq : ‖vec2 20 0‖ ^ 2 = 400 := by rw [norm_vec2_sq]; norm_num
      nlinarith [norm_nonneg (vec2 20 0)]
    rw [hdiff, hnorm]; ext k; fin_cases k <;> simp [vec2]
  have hiter : ∀ k : ℕ,
      greedyRefIter twoStepLoopEnv twoStepLoopEval (vec2 10 0) (vec2 1 0) k = vec2 1 0 ∧
      greedyRefPoint twoStepLoopEnv twoStepLoopEval (vec2 10 0) (vec2 1 0) k = vec2 (-10) 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      cases k with
      | zero => refine ⟨rfl, ?_⟩; rw [greedyRefPoint_def, greedyRefIter_zero]; exact hstep_v
      | succ n =>
        have hy_succ : greedyRefIter twoStepLoopEnv twoStepLoopEval
            (vec2 10 0) (vec2 1 0) (n + 1) = vec2 1 0 := by
          rw [greedyRefIter_succ]
          have hdir : ∀ i : Fin (n + 1),
              greedyRefDir twoStepLoopEnv twoStepLoopEval (vec2 10 0) (vec2 1 0) i.1 =
                vec2 1 0 := fun i ↦ by rw [greedyRefDir_def, (ih i.1 i.2).2, he]
          have hsum_dir : (∑ i : Fin (n + 1),
              greedyRefDir twoStepLoopEnv twoStepLoopEval (vec2 10 0) (vec2 1 0) i.1) =
              ((n + 1 : ℕ) : ℝ) • vec2 1 0 := by
            simp_rw [hdir, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              ← Nat.cast_smul_eq_nsmul ℝ]
          rw [hsum_dir, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)),
            one_smul]
        refine ⟨hy_succ, ?_⟩; rw [greedyRefPoint_def, hy_succ]; exact hstep_v
  refine ⟨mem_interior_stateFeasibilitySet_twoStepLoop, hy1_norm,
    pureStateVal_twoStepLoop_eq_of_eq11, hiter, fun l ↦ ⟨?_, ?_⟩⟩
  · rw [(hiter (l + 1)).2, (hiter l).2]
  · rw [(hiter l).2]; intro h
    have h0 := congrFun (congrArg WithLp.ofLp h) 0; simp [vec2] at h0; linarith

end LoopCounterexample

/-! ### Sharp Global Cosine Maximization Analysis -/

section GlobalCosineAnalysis

/-- `v` is a global cosine maximizer over `S \ {x}` from reference center `x` in direction `y`. -/
def IsGlobalCosineMax {d : ℕ} (S : Set (EuclideanSpace ℝ (Fin d)))
    (x y v : EuclideanSpace ℝ (Fin d)) : Prop :=
  v ∈ S ∧ v ≠ x ∧ ∀ w ∈ S, w ≠ x → cosineScore y (w - x) ≤ cosineScore y (v - x)

theorem isGlobalCosineMax_def {d : ℕ} (S : Set (EuclideanSpace ℝ (Fin d)))
    (x y v : EuclideanSpace ℝ (Fin d)) : IsGlobalCosineMax S x y v =
      (v ∈ S ∧ v ≠ x ∧ ∀ w ∈ S, w ≠ x → cosineScore y (w - x) ≤ cosineScore y (v - x)) := by rfl

@[simp]
theorem isGlobalCosineMax_iff {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    {x y v : EuclideanSpace ℝ (Fin d)} : IsGlobalCosineMax S x y v ↔
      v ∈ S ∧ v ≠ x ∧ ∀ w ∈ S, w ≠ x → cosineScore y (w - x) ≤ cosineScore y (v - x) := by rfl

/-- `v` is a strict (unique) global cosine maximizer over `S \ {x}` from reference center `x` in
direction `y`. -/
def IsStrictGlobalCosineMax {d : ℕ} (S : Set (EuclideanSpace ℝ (Fin d)))
    (x y v : EuclideanSpace ℝ (Fin d)) : Prop :=
  v ∈ S ∧ v ≠ x ∧ ∀ w ∈ S, w ≠ x → w ≠ v → cosineScore y (w - x) < cosineScore y (v - x)

theorem isStrictGlobalCosineMax_def {d : ℕ} (S : Set (EuclideanSpace ℝ (Fin d)))
    (x y v : EuclideanSpace ℝ (Fin d)) : IsStrictGlobalCosineMax S x y v =
      (v ∈ S ∧ v ≠ x ∧
        ∀ w ∈ S, w ≠ x → w ≠ v → cosineScore y (w - x) < cosineScore y (v - x)) := by rfl

@[simp]
theorem isStrictGlobalCosineMax_iff {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    {x y v : EuclideanSpace ℝ (Fin d)} : IsStrictGlobalCosineMax S x y v ↔
      v ∈ S ∧ v ≠ x ∧
        ∀ w ∈ S, w ≠ x → w ≠ v → cosineScore y (w - x) < cosineScore y (v - x) := by rfl

theorem IsStrictGlobalCosineMax.isGlobalCosineMax {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    {x y v : EuclideanSpace ℝ (Fin d)} (h : IsStrictGlobalCosineMax S x y v) :
    IsGlobalCosineMax S x y v := by
  refine ⟨h.1, h.2.1, fun w hw hwx ↦ ?_⟩
  by_cases hwv : w = v
  · rw [hwv]
  · exact (h.2.2 w hw hwx hwv).le

/-- Whenever $x \in \mathrm{int}\,\mathrm{conv}(S)$ and $y \ne 0$, some $w \in S \setminus \{x\}$
has strictly positive cosine similarity with $y$. -/
theorem exists_pos_cosineScore_of_mem_interior_convexHull {d : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin d))} {x y : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ interior (convexHull ℝ S)) (hy : y ≠ 0) :
    ∃ w ∈ S, w ≠ x ∧ 0 < cosineScore y (w - x) := by
  by_contra hno
  push Not at hno
  have hS : S ⊆ {p : EuclideanSpace ℝ (Fin d) | ⟪y, p⟫ ≤ ⟪y, x⟫} := by
    intro w hw
    by_cases hwx : w = x
    · rw [hwx]; exact (le_rfl : ⟪y, x⟫ ≤ ⟪y, x⟫)
    · have hle : cosineScore y (w - x) ≤ 0 := hno w hw hwx
      have hne : w - x ≠ 0 := sub_ne_zero.mpr hwx
      rw [cosineScore_of_ne_zero y hne, div_nonpos_iff] at hle
      rcases hle with ⟨_, hnorm⟩ | ⟨hinner, _⟩
      · exact False.elim ((norm_pos_iff.mpr hne).not_ge hnorm)
      · rw [inner_sub_right] at hinner; change ⟪y, w⟫ ≤ ⟪y, x⟫; linarith
  have hconv : Convex ℝ {p : EuclideanSpace ℝ (Fin d) | ⟪y, p⟫ ≤ ⟪y, x⟫} := by
    intro p₁ hp₁ p₂ hp₂ a b ha hb hab
    change ⟪y, p₁⟫ ≤ ⟪y, x⟫ at hp₁; change ⟪y, p₂⟫ ≤ ⟪y, x⟫ at hp₂
    change ⟪y, a • p₁ + b • p₂⟫ ≤ ⟪y, x⟫
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    calc a * ⟪y, p₁⟫ + b * ⟪y, p₂⟫ ≤ a * ⟪y, x⟫ + b * ⟪y, x⟫ := by gcongr
      _ = (a + b) * ⟪y, x⟫ := by ring
      _ = ⟪y, x⟫ := by rw [hab, one_mul]
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy
  let t : ℝ := r / (2 * ‖y‖)
  have ht : 0 < t := div_pos hr (by positivity)
  have hp_ball : x + t • y ∈ Metric.ball x r := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le]
    calc t * ‖y‖ = r / 2 := by dsimp only [t]; field_simp [hyn.ne']
      _ < r := half_lt_self hr
  have hp_le : ⟪y, x + t • y⟫ ≤ ⟪y, x⟫ := convexHull_min hS hconv (hball hp_ball)
  rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq] at hp_le
  nlinarith [sq_pos_of_pos hyn]

theorem globalCosine_pos_of_isGlobalCosineMax {d : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin d))} {x y v : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ interior (convexHull ℝ S)) (hy : y ≠ 0) (hmax : IsGlobalCosineMax S x y v) :
    0 < cosineScore y (v - x) := by
  obtain ⟨w, hw, hwx, hwpos⟩ := exists_pos_cosineScore_of_mem_interior_convexHull hx hy
  exact hwpos.trans_le (hmax.2.2 w hw hwx)

/-- If the average of $m \ge 1$ unit residual directions $(x - v_i) / \|x - v_i\|_2$ vanishes,
then $x \in \mathrm{conv}\{v_0, \dots, v_{m-1}\}$. -/
theorem mem_convexHull_of_avgUnitDir_eq_zero {d m : ℕ} (hm : 1 ≤ m)
    {x : EuclideanSpace ℝ (Fin d)} {v : Fin m → EuclideanSpace ℝ (Fin d)}
    (hsum : ((m : ℝ)⁻¹ • ∑ i : Fin m, ‖x - v i‖⁻¹ • (x - v i)) = 0) :
    x ∈ convexHull ℝ (Set.range v) := by
  by_cases hex : ∃ i : Fin m, v i = x
  · obtain ⟨i, hi⟩ := hex; exact subset_convexHull ℝ _ ⟨i, hi⟩
  · push Not at hex
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hsum0 : ∑ i : Fin m, ‖x - v i‖⁻¹ • (x - v i) = 0 := by
      have h1 := congrArg ((m : ℝ) • ·) hsum
      rwa [smul_smul, mul_inv_cancel₀ hm_pos.ne', one_smul, smul_zero] at h1
    let r : Fin m → ℝ := fun i ↦ ‖x - v i‖⁻¹
    have hr_pos : ∀ i : Fin m, 0 < r i := fun i ↦
      inv_pos.mpr (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm (hex i))))
    let R : ℝ := ∑ i : Fin m, r i
    have hR_pos : 0 < R := Finset.sum_pos (fun i _ ↦ hr_pos i) ⟨⟨0, hm⟩, Finset.mem_univ _⟩
    have hcomb : (∑ i : Fin m, (r i / R) • v i) = x := by
      have hx_eq : ∑ i : Fin m, r i • v i = R • x := (sub_eq_zero.mp (by
        simpa [R, Finset.sum_smul, ← Finset.sum_sub_distrib, smul_sub, r] using hsum0)).symm
      calc ∑ i : Fin m, (r i / R) • v i = ∑ i : Fin m, R⁻¹ • (r i • v i) :=
            Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul, div_eq_inv_mul]
        _ = R⁻¹ • ∑ i : Fin m, r i • v i := by rw [← Finset.smul_sum]
        _ = R⁻¹ • (R • x) := by rw [hx_eq]
        _ = x := by rw [smul_smul, inv_mul_cancel₀ hR_pos.ne', one_smul]
    rw [← hcomb]
    exact (convex_convexHull ℝ (Set.range v)).sum_mem
      (fun i _ ↦ div_nonneg (hr_pos i).le hR_pos.le)
      (by rw [← Finset.sum_div, div_self hR_pos.ne'])
      (fun i _ ↦ subset_convexHull ℝ _ ⟨i, rfl⟩)

theorem mem_convexHull_pair_of_avgUnitDir_eq_zero {d : ℕ}
    {x v₁ v₂ : EuclideanSpace ℝ (Fin d)}
    (hsum : (1 / 2 : ℝ) • (‖x - v₁‖⁻¹ • (x - v₁) + ‖x - v₂‖⁻¹ • (x - v₂)) = 0) :
    x ∈ convexHull ℝ ({v₁, v₂} : Set (EuclideanSpace ℝ (Fin d))) := by
  let v : Fin 2 → EuclideanSpace ℝ (Fin d) := ![v₁, v₂]
  have hmem := mem_convexHull_of_avgUnitDir_eq_zero (show 1 ≤ 2 by decide) (v := v) (by
    simpa [v, Fin.sum_univ_two, one_div] using hsum)
  have hrng : Set.range v = ({v₁, v₂} : Set (EuclideanSpace ℝ (Fin d))) := by
    ext z; constructor
    · rintro ⟨i, rfl⟩; fin_cases i <;> simp [v]
    · rintro (rfl | rfl) <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩]
  rwa [hrng] at hmem

private lemma unitDir_norm_eq_one {d : ℕ} {x w : EuclideanSpace ℝ (Fin d)} (hwx : w ≠ x) :
    ‖‖x - w‖⁻¹ • (x - w)‖ = 1 := by
  have hxw : x - w ≠ 0 := sub_ne_zero.mpr (Ne.symm hwx)
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hxw)]

private lemma cosineScore_unit_eq_neg_inner {d : ℕ} {x w : EuclideanSpace ℝ (Fin d)}
    (hwx : w ≠ x) (y : EuclideanSpace ℝ (Fin d)) :
    cosineScore y (w - x) = -⟪y, ‖x - w‖⁻¹ • (x - w)⟫ := by
  have hxw : x - w ≠ 0 := sub_ne_zero.mpr (Ne.symm hwx)
  have hnw : 0 < ‖x - w‖ := norm_pos_iff.mpr hxw
  have he_norm := unitDir_norm_eq_one hwx
  have he_ne : ‖x - w‖⁻¹ • (x - w) ≠ 0 := fun h ↦ by
    rw [h, norm_zero] at he_norm; norm_num at he_norm
  have hwx_eq : w - x = -(‖x - w‖ • (‖x - w‖⁻¹ • (x - w))) := by
    rw [smul_smul, mul_inv_cancel₀ hnw.ne', one_smul, neg_sub]
  rw [hwx_eq, cosineScore_neg_right, cosineScore_smul_right _ hnw,
    cosineScore_of_ne_zero _ he_ne, he_norm, div_one]

/-- Step 2 of exact global cosine maximization never repeats `v₁`. -/
theorem globalCosine_step2_ne {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    {x v₁ v₂ y₂ : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ interior (convexHull ℝ S)) (hv₁x : v₁ ≠ x)
    (hy₂ : y₂ = ‖x - v₁‖⁻¹ • (x - v₁)) (hmax : IsGlobalCosineMax S x y₂ v₂) :
    v₂ ≠ v₁ := by
  have hdiff : x - v₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hv₁x)
  have hy₂_ne : y₂ ≠ 0 := hy₂ ▸ smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hdiff)) hdiff
  have hpos : 0 < cosineScore y₂ (v₂ - x) :=
    globalCosine_pos_of_isGlobalCosineMax hx hy₂_ne hmax
  have hneg : cosineScore y₂ (v₁ - x) = -1 := by
    rw [hy₂, show v₁ - x = -(x - v₁) from (neg_sub x v₁).symm, cosineScore_neg_right,
      cosineScore_unit_self hdiff]
  intro heq; rw [heq, hneg] at hpos; linarith

/-- Step 3 of exact global cosine maximization (when `y₃ ≠ 0`) never repeats `v₂`. -/
theorem globalCosine_step3_ne {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    {x v₁ v₂ v₃ y₃ : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ interior (convexHull ℝ S)) (hv₁x : v₁ ≠ x) (hv₂x : v₂ ≠ x)
    (hy₃ : y₃ = (1 / 2 : ℝ) • (‖x - v₁‖⁻¹ • (x - v₁) + ‖x - v₂‖⁻¹ • (x - v₂)))
    (hy₃_ne : y₃ ≠ 0) (hmax : IsGlobalCosineMax S x y₃ v₃) :
    v₃ ≠ v₂ := by
  have hpos : 0 < cosineScore y₃ (v₃ - x) :=
    globalCosine_pos_of_isGlobalCosineMax hx hy₃_ne hmax
  let e₁ : EuclideanSpace ℝ (Fin d) := ‖x - v₁‖⁻¹ • (x - v₁)
  let e₂ : EuclideanSpace ℝ (Fin d) := ‖x - v₂‖⁻¹ • (x - v₂)
  have he₁ := unitDir_norm_eq_one hv₁x; have he₂ := unitDir_norm_eq_one hv₂x
  have hcs : -1 ≤ ⟪e₁, e₂⟫ := by
    have habs : |⟪e₁, e₂⟫| ≤ 1 := (abs_real_inner_le_norm e₁ e₂).trans (by rw [he₁, he₂, mul_one])
    linarith [neg_abs_le ⟪e₁, e₂⟫]
  have hsc : cosineScore y₃ (v₂ - x) = -(1 / 2 : ℝ) * (⟪e₁, e₂⟫ + 1) := by
    rw [cosineScore_unit_eq_neg_inner hv₂x, hy₃]
    change -⟪(1 / 2 : ℝ) • (e₁ + e₂), e₂⟫ = _
    rw [inner_smul_left, conj_trivial, inner_add_left, real_inner_self_eq_norm_sq, he₂, one_pow]
    ring
  intro heq; rw [heq, hsc] at hpos; nlinarith

private lemma sum_unitDir_step_eq {V : Type*} [AddCommMonoid V] (e : ℕ → V) (n : ℕ) :
    (∑ i : Fin (n + 1), e i.1) = (∑ i : Fin n, e i.1) + e n := by
  rw [Fin.sum_univ_castSucc]; rfl

private lemma sum_fin_split2 {V : Type*} [AddCommMonoid V] (f : ℕ → V) {n k : ℕ}
    (hk : k = n + 2) : (∑ i : Fin k, f i.1) = (∑ i : Fin n, f i.1) + f n + f (n + 1) := by
  subst hk; rw [sum_unitDir_step_eq, sum_unitDir_step_eq]

private lemma sum_fin_split3 {V : Type*} [AddCommMonoid V] (f : ℕ → V) {n k : ℕ}
    (hk : k = n + 3) :
    (∑ i : Fin k, f i.1) = (∑ i : Fin n, f i.1) + f n + f (n + 1) + f (n + 2) := by
  subst hk; rw [sum_unitDir_step_eq, sum_unitDir_step_eq, sum_unitDir_step_eq]

private lemma inner_lin3_left {d : ℕ} (a c : ℝ) (y u v w : EuclideanSpace ℝ (Fin d)) :
    ⟪a • y + u + c • v, w⟫ = a * ⟪y, w⟫ + ⟪u, w⟫ + c * ⟪v, w⟫ := by
  rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left]

/-- Strong-induction non-repetition for global cosine maximization (`MAIN.tex` line 551,
repaired): for every $k \ge 1$ (0-indexed: `v 0, ..., v k ∈ S \ {x}` and `y m` the average of
the first `m` unit residuals for `1 ≤ m ≤ k`), if `v j` is a strict global cosine maximizer for
`y j` whenever `1 ≤ j ≤ k - 2`, each `y j ≠ 0` for `1 ≤ j ≤ k`, and `v k` is a global cosine
maximizer for `y k`, then `v k ≠ v (k - 1)`. -/
theorem globalCosine_succ_ne_of_strict {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ interior (convexHull ℝ S))
    (v y : ℕ → EuclideanSpace ℝ (Fin d)) :
    ∀ k : ℕ, 1 ≤ k →
      (∀ i : ℕ, i ≤ k → v i ∈ S ∧ v i ≠ x) →
      (∀ m : ℕ, 1 ≤ m → m ≤ k →
        y m = (m : ℝ)⁻¹ • ∑ i : Fin m, ‖x - v i.1‖⁻¹ • (x - v i.1)) →
      (∀ j : ℕ, 1 ≤ j → j + 2 ≤ k → IsStrictGlobalCosineMax S x (y j) (v j)) →
      (∀ j : ℕ, 1 ≤ j → j ≤ k → y j ≠ 0) →
      IsGlobalCosineMax S x (y k) (v k) →
      v k ≠ v (k - 1) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk hv_mem hy hstrict hy_ne hmax
    rcases (show k = 1 ∨ k = 2 ∨ 3 ≤ k by omega) with rfl | rfl | hk3
    · exact globalCosine_step2_ne hx (hv_mem 0 (by decide)).2
        (by simpa [Fin.sum_univ_one] using hy 1 le_rfl le_rfl) hmax
    · exact globalCosine_step3_ne hx (hv_mem 0 (by decide)).2 (hv_mem 1 (by decide)).2
        (by simpa [Fin.sum_univ_two, one_div] using hy 2 (by decide) le_rfl)
        (hy_ne 2 (by decide) le_rfl) hmax
    · let e : ℕ → EuclideanSpace ℝ (Fin d) := fun i ↦ ‖x - v i‖⁻¹ • (x - v i)
      have he_norm : ∀ i ≤ k, ‖e i‖ = 1 := fun i hi ↦ unitDir_norm_eq_one (hv_mem i hi).2
      have hsum : ∀ m, 1 ≤ m → m ≤ k → (m : ℝ) • y m = ∑ i : Fin m, e i.1 := fun m hm1 hm2 ↦ by
        rw [hy m hm1 hm2, smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), one_smul]
      by_cases hneq : v (k - 1) ≠ v (k - 2)
      · have hlt := (hstrict (k - 2) (by omega) (by omega)).2.2 (v (k - 1))
          (hv_mem (k - 1) (Nat.sub_le k 1)).1 (hv_mem (k - 1) (Nat.sub_le k 1)).2 hneq
        rw [cosineScore_unit_eq_neg_inner (hv_mem (k - 1) (Nat.sub_le k 1)).2,
          cosineScore_unit_eq_neg_inner (hv_mem (k - 2) (Nat.sub_le k 2)).2] at hlt
        have hinner_lt : ⟪y (k - 2), e (k - 2)⟫ < ⟪y (k - 2), e (k - 1)⟫ := by
          change -⟪y (k - 2), e (k - 1)⟫ < -⟪y (k - 2), e (k - 2)⟫ at hlt; linarith
        have hk_split : (k : ℝ) • y k =
            ((k - 2 : ℕ) : ℝ) • y (k - 2) + e (k - 2) + (1 : ℝ) • e (k - 1) := by
          rw [one_smul, hsum k (by omega) le_rfl, hsum (k - 2) (by omega) (Nat.sub_le k 2),
            sum_fin_split2 e (show k = k - 2 + 2 by omega), show k - 2 + 1 = k - 1 by omega]
        have hke1 : (k : ℝ) * ⟪y k, e (k - 1)⟫ =
            ((k - 2 : ℕ) : ℝ) * ⟪y (k - 2), e (k - 1)⟫ + ⟪e (k - 2), e (k - 1)⟫ + 1 := by
          rw [← real_inner_smul_left, hk_split, inner_lin3_left, real_inner_self_eq_norm_sq,
            he_norm (k - 1) (Nat.sub_le k 1), one_pow, mul_one]
        have hke2 : (k : ℝ) * ⟪y k, e (k - 2)⟫ =
            ((k - 2 : ℕ) : ℝ) * ⟪y (k - 2), e (k - 2)⟫ + 1 + ⟪e (k - 1), e (k - 2)⟫ := by
          rw [← real_inner_smul_left, hk_split, inner_lin3_left, real_inner_self_eq_norm_sq,
            he_norm (k - 2) (Nat.sub_le k 2), one_pow, one_mul]
        have hinner_k : (k : ℝ) * (⟪y k, e (k - 1)⟫ - ⟪y k, e (k - 2)⟫) =
            ((k - 2 : ℕ) : ℝ) * (⟪y (k - 2), e (k - 1)⟫ - ⟪y (k - 2), e (k - 2)⟫) := by
          rw [mul_sub, hke1, hke2, real_inner_comm (e (k - 1)) (e (k - 2))]; ring
        have hkm2_pos : (0 : ℝ) < ((k - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - 2)
        have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
        have hdiff_pos : 0 < ⟪y k, e (k - 1)⟫ - ⟪y k, e (k - 2)⟫ := by
          nlinarith [mul_pos hkm2_pos (sub_pos.mpr hinner_lt)]
        have hscore_lt : cosineScore (y k) (v (k - 1) - x) <
            cosineScore (y k) (v (k - 2) - x) := by
          rw [cosineScore_unit_eq_neg_inner (hv_mem (k - 1) (Nat.sub_le k 1)).2,
            cosineScore_unit_eq_neg_inner (hv_mem (k - 2) (Nat.sub_le k 2)).2]
          change -⟪y k, e (k - 1)⟫ < -⟪y k, e (k - 2)⟫; linarith
        have hle := hmax.2.2 (v (k - 2)) (hv_mem (k - 2) (Nat.sub_le k 2)).1
          (hv_mem (k - 2) (Nat.sub_le k 2)).2
        intro heq; rw [heq] at hle; linarith
      · push Not at hneq
        have he_eq : e (k - 1) = e (k - 2) := by simp [e, hneq]
        rcases (show k = 3 ∨ 4 ≤ k by omega) with rfl | hk4
        · have h3in : (3 : ℝ) * ⟪y 3, e 2⟫ = ⟪e 0, e 1⟫ + 2 := by
            have hk_split : (3 : ℝ) • y 3 = e 0 + (2 : ℝ) • e 1 := by
              have h3s := hsum 3 (by decide) le_rfl
              rw [Fin.sum_univ_three] at h3s
              simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at h3s
              rw [show ((3 : ℕ) : ℝ) = (3 : ℝ) by norm_num] at h3s
              rw [h3s, show e 2 = e (3 - 1) from rfl, he_eq, show e (3 - 2) = e 1 from rfl,
                two_smul]; abel
            rw [← real_inner_smul_left, hk_split, show e 2 = e (3 - 1) from rfl, he_eq,
              show e (3 - 2) = e 1 from rfl, inner_add_left,
              show ⟪(2 : ℝ) • e 1, e 1⟫ = 2 * ⟪e 1, e 1⟫ from real_inner_smul_left _ _ _,
              real_inner_self_eq_norm_sq, he_norm 1 (by decide), one_pow]
            ring
          have hcs : -1 ≤ ⟪e 0, e 1⟫ := by
            have habs : |⟪e 0, e 1⟫| ≤ 1 := (abs_real_inner_le_norm (e 0) (e 1)).trans
              (by rw [he_norm 0 (by decide), he_norm 1 (by decide), mul_one])
            linarith [neg_abs_le ⟪e 0, e 1⟫]
          have hpos : 0 < cosineScore (y 3) (v 3 - x) :=
            globalCosine_pos_of_isGlobalCosineMax hx (hy_ne 3 (by decide) le_rfl) hmax
          intro heq; rw [show (3 - 1 : ℕ) = 2 from rfl] at heq
          rw [heq, cosineScore_unit_eq_neg_inner (hv_mem 2 (by decide)).2] at hpos
          change -⟪y 3, e 2⟫ > 0 at hpos; linarith
        · have hkm2_le : k - 2 ≤ k := Nat.sub_le k 2
          have hkm3_le : k - 3 ≤ k := Nat.sub_le k 3
          have hne_km2 : v (k - 2) ≠ v (k - 3) := by
            simpa [show k - 2 - 1 = k - 3 by omega] using ih (k - 2) (by omega) (by omega)
              (fun i hi ↦ hv_mem i (hi.trans hkm2_le))
              (fun m hm1 hm2 ↦ hy m hm1 (hm2.trans hkm2_le))
              (fun j hj1 hj2 ↦ hstrict j hj1 (by omega))
              (fun j hj1 hj2 ↦ hy_ne j hj1 (hj2.trans hkm2_le))
              (hstrict (k - 2) (by omega) (by omega)).isGlobalCosineMax
          have hlt := (hstrict (k - 3) (by omega) (by omega)).2.2 (v (k - 2))
            (hv_mem (k - 2) hkm2_le).1 (hv_mem (k - 2) hkm2_le).2 hne_km2
          rw [cosineScore_unit_eq_neg_inner (hv_mem (k - 2) hkm2_le).2,
            cosineScore_unit_eq_neg_inner (hv_mem (k - 3) hkm3_le).2] at hlt
          have hinner_lt : ⟪y (k - 3), e (k - 3)⟫ < ⟪y (k - 3), e (k - 2)⟫ := by
            change -⟪y (k - 3), e (k - 2)⟫ < -⟪y (k - 3), e (k - 3)⟫ at hlt; linarith
          have hk_split : (k : ℝ) • y k =
              ((k - 3 : ℕ) : ℝ) • y (k - 3) + e (k - 3) + (2 : ℝ) • e (k - 2) := by
            rw [hsum k (by omega) le_rfl, hsum (k - 3) (by omega) hkm3_le,
              sum_fin_split3 e (show k = k - 3 + 3 by omega), show k - 3 + 1 = k - 2 by omega,
              show k - 3 + 2 = k - 1 by omega, he_eq, two_smul]; abel
          have hcs_ge : 0 ≤ 1 - ⟪e (k - 3), e (k - 2)⟫ := by
            have hle1 : ⟪e (k - 3), e (k - 2)⟫ ≤ 1 := by
              calc ⟪e (k - 3), e (k - 2)⟫ ≤ ‖e (k - 3)‖ * ‖e (k - 2)‖ :=
                  real_inner_le_norm (e (k - 3)) (e (k - 2))
                _ = 1 := by rw [he_norm (k - 3) hkm3_le, he_norm (k - 2) hkm2_le, mul_one]
            linarith
          have hke1 : (k : ℝ) * ⟪y k, e (k - 1)⟫ =
              ((k - 3 : ℕ) : ℝ) * ⟪y (k - 3), e (k - 2)⟫ + ⟪e (k - 3), e (k - 2)⟫ + 2 := by
            rw [← real_inner_smul_left, hk_split, he_eq, inner_lin3_left,
              real_inner_self_eq_norm_sq, he_norm (k - 2) hkm2_le, one_pow, mul_one]
          have hke3 : (k : ℝ) * ⟪y k, e (k - 3)⟫ =
              ((k - 3 : ℕ) : ℝ) * ⟪y (k - 3), e (k - 3)⟫ + 1 + 2 * ⟪e (k - 2), e (k - 3)⟫ := by
            rw [← real_inner_smul_left, hk_split, inner_lin3_left, real_inner_self_eq_norm_sq,
              he_norm (k - 3) hkm3_le, one_pow]
          have hinner_k : (k : ℝ) * (⟪y k, e (k - 1)⟫ - ⟪y k, e (k - 3)⟫) =
              ((k - 3 : ℕ) : ℝ) * (⟪y (k - 3), e (k - 2)⟫ - ⟪y (k - 3), e (k - 3)⟫) +
                (1 - ⟪e (k - 3), e (k - 2)⟫) := by
            rw [mul_sub, hke1, hke3, real_inner_comm (e (k - 2)) (e (k - 3))]; ring
          have hkm3_pos : (0 : ℝ) < ((k - 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - 3)
          have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
          have hdiff_pos : 0 < ⟪y k, e (k - 1)⟫ - ⟪y k, e (k - 3)⟫ := by
            nlinarith [mul_pos hkm3_pos (sub_pos.mpr hinner_lt)]
          have hscore_lt : cosineScore (y k) (v (k - 1) - x) <
              cosineScore (y k) (v (k - 3) - x) := by
            rw [cosineScore_unit_eq_neg_inner (hv_mem (k - 1) (Nat.sub_le k 1)).2,
              cosineScore_unit_eq_neg_inner (hv_mem (k - 3) hkm3_le).2]
            change -⟪y k, e (k - 1)⟫ < -⟪y k, e (k - 3)⟫; linarith
          have hle := hmax.2.2 (v (k - 3)) (hv_mem (k - 3) hkm3_le).1 (hv_mem (k - 3) hkm3_le).2
          intro heq; rw [heq] at hle; linarith

private def vec3 (a b c : ℝ) : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![a, b, c]

private lemma inner_vec3 (a₁ a₂ a₃ b₁ b₂ b₃ : ℝ) :
    ⟪vec3 a₁ a₂ a₃, vec3 b₁ b₂ b₃⟫ = a₁ * b₁ + a₂ * b₂ + a₃ * b₃ := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [vec3, RCLike.inner_apply, mul_comm]

private lemma norm_vec3_eq_nine {a b c : ℝ} (h : a * a + b * b + c * c = 81) :
    ‖vec3 a b c‖ = 9 := by
  have hsq : ‖vec3 a b c‖ ^ 2 = 81 := by rw [← real_inner_self_eq_norm_sq, inner_vec3, h]
  nlinarith [norm_nonneg (vec3 a b c)]

private lemma vec3_fst_ne {a₁ a₂ b₁ b₂ c₁ c₂ : ℝ} (h : a₁ ≠ a₂) :
    vec3 a₁ b₁ c₁ ≠ vec3 a₂ b₂ c₂ := fun heq ↦
  h (by simpa [vec3] using congrFun (congrArg WithLp.ofLp heq) 0)

/-- Explicit 4-vertex tetrahedron in $\mathbb{R}^3$ (`u₁ = (9, 0, 0)`, `u₂ = (-8, 1, -4)`,
`u₃ = (-7, -4, 4)`, `u₄ = (-7, 4, 4)`) with `0 ∈ interior (convexHull ℝ {u₁, u₂, u₃, u₄})`
where strict global cosine maximizers from `y₁ = (1, 0, 0)` produce `v₁ = u₁, v₂ = u₂, v₃ = u₃`,
and a non-consecutive revisit **`v₄ = u₁ = v₁`**. -/
theorem exists_globalCosine_revisit_step4_eq_step1_in_fin3 :
    let u₁ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![9, 0, 0]
    let u₂ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![-8, 1, -4]
    let u₃ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![-7, -4, 4]
    let u₄ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![-7, 4, 4]
    let S : Set (EuclideanSpace ℝ (Fin 3)) := {u₁, u₂, u₃, u₄}
    let y₁ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
    let y₂ := ‖0 - u₁‖⁻¹ • (0 - u₁)
    let y₃ := (2 : ℝ)⁻¹ • (‖0 - u₁‖⁻¹ • (0 - u₁) + ‖0 - u₂‖⁻¹ • (0 - u₂))
    let y₄ := (3 : ℝ)⁻¹ •
      (‖0 - u₁‖⁻¹ • (0 - u₁) + ‖0 - u₂‖⁻¹ • (0 - u₂) + ‖0 - u₃‖⁻¹ • (0 - u₃))
    (0 : EuclideanSpace ℝ (Fin 3)) ∈ interior (convexHull ℝ S) ∧ ‖y₁‖ = 1 ∧
    IsStrictGlobalCosineMax S 0 y₁ u₁ ∧ IsStrictGlobalCosineMax S 0 y₂ u₂ ∧
    IsStrictGlobalCosineMax S 0 y₃ u₃ ∧ IsStrictGlobalCosineMax S 0 y₄ u₁ ∧
    u₁ ≠ u₂ ∧ u₁ ≠ u₃ ∧ u₂ ≠ u₃ := by
  dsimp only
  let u₁ := vec3 9 0 0; let u₂ := vec3 (-8) 1 (-4)
  let u₃ := vec3 (-7) (-4) 4; let u₄ := vec3 (-7) 4 4
  let S : Set (EuclideanSpace ℝ (Fin 3)) := {u₁, u₂, u₃, u₄}
  let y₁ := vec3 1 0 0; let y₂ := ‖0 - u₁‖⁻¹ • (0 - u₁)
  let y₃ := (2 : ℝ)⁻¹ • (‖0 - u₁‖⁻¹ • (0 - u₁) + ‖0 - u₂‖⁻¹ • (0 - u₂))
  let y₄ := (3 : ℝ)⁻¹ •
    (‖0 - u₁‖⁻¹ • (0 - u₁) + ‖0 - u₂‖⁻¹ • (0 - u₂) + ‖0 - u₃‖⁻¹ • (0 - u₃))
  change (0 : EuclideanSpace ℝ (Fin 3)) ∈ interior (convexHull ℝ S) ∧ ‖y₁‖ = 1 ∧
    IsStrictGlobalCosineMax S 0 y₁ u₁ ∧ IsStrictGlobalCosineMax S 0 y₂ u₂ ∧
    IsStrictGlobalCosineMax S 0 y₃ u₃ ∧ IsStrictGlobalCosineMax S 0 y₄ u₁ ∧
    u₁ ≠ u₂ ∧ u₁ ≠ u₃ ∧ u₂ ≠ u₃
  have hu1_norm : ‖u₁‖ = 9 := norm_vec3_eq_nine (by norm_num)
  have hu2_norm : ‖u₂‖ = 9 := norm_vec3_eq_nine (by norm_num)
  have hu3_norm : ‖u₃‖ = 9 := norm_vec3_eq_nine (by norm_num)
  have hu4_norm : ‖u₄‖ = 9 := norm_vec3_eq_nine (by norm_num)
  have hne0 : ∀ {z : EuclideanSpace ℝ (Fin 3)}, ‖z‖ = 9 → z ≠ 0 := fun hz h ↦ by
    rw [h, norm_zero] at hz; norm_num at hz
  have hu12 : u₁ ≠ u₂ := vec3_fst_ne (by norm_num)
  have hu13 : u₁ ≠ u₃ := vec3_fst_ne (by norm_num)
  have hu23 : u₂ ≠ u₃ := vec3_fst_ne (by norm_num)
  have hint : (0 : EuclideanSpace ℝ (Fin 3)) ∈ interior (convexHull ℝ S) := by
    let p : Fin 4 → EuclideanSpace ℝ (Fin 3) := ![u₁, u₂, u₃, u₄]
    have haff : AffineIndependent ℝ p := by
      rw [affineIndependent_iff_linearIndependent_vsub ℝ p 0, Fintype.linearIndependent_iff]
      intro g hg j
      let e : Fin 3 ≃ {x : Fin 4 // x ≠ 0} :=
        { toFun := fun i ↦ ⟨i.succ, Fin.succ_ne_zero i⟩
          invFun := fun x ↦ x.1.pred x.2
          left_inv := fun i ↦ by fin_cases i <;> rfl
          right_inv := fun x ↦ by
            rcases x with ⟨k, hk⟩
            fin_cases k <;> [exact False.elim (hk rfl); rfl; rfl; rfl] }
      rw [← e.sum_comp, Fin.sum_univ_three] at hg
      have hg' : g ⟨1, by decide⟩ • (u₂ - u₁) + g ⟨2, by decide⟩ • (u₃ - u₁) +
          g ⟨3, by decide⟩ • (u₄ - u₁) = 0 := hg
      have hc0 := congrFun (congrArg WithLp.ofLp hg') 0
      have hc1 := congrFun (congrArg WithLp.ofLp hg') 1
      have hc2 := congrFun (congrArg WithLp.ofLp hg') 2
      simp only [WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_sub, WithLp.ofLp_zero,
        Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.zero_apply, smul_eq_mul,
        u₁, u₂, u₃, u₄, vec3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        at hc0 hc1 hc2
      have h1 : g ⟨1, by decide⟩ = 0 := by linarith
      have h2 : g ⟨2, by decide⟩ = 0 := by linarith
      have h3 : g ⟨3, by decide⟩ = 0 := by linarith
      rcases j with ⟨m, hm⟩
      fin_cases m <;> [exact False.elim (hm rfl); exact h1; exact h2; exact h3]
    let b : AffineBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 3)) :=
      ⟨p, haff, haff.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr
        (by simp [finrank_euclideanSpace])⟩
    have hb : ∀ i : Fin 4, b i = p i := fun _ ↦ rfl
    let w : Fin 4 → ℝ := ![40 / 88, 24 / 88, 15 / 88, 9 / 88]
    have hw_sum : ∑ i : Fin 4, w i = 1 := by rw [Fin.sum_univ_four]; norm_num [w]
    have hw_comb : Finset.univ.affineCombination ℝ b w = 0 := by
      rw [Finset.univ.affineCombination_eq_linear_combination _ _ hw_sum]
      change ∑ i : Fin 4, w i • b i = 0
      rw [Fin.sum_univ_four, hb 0, hb 1, hb 2, hb 3]
      ext k; fin_cases k <;> simp [p, w, u₁, u₂, u₃, u₄, vec3] <;> norm_num
    have hcoord : ∀ i : Fin 4, 0 < b.coord i 0 := fun i ↦ by
      rw [← hw_comb, b.coord_apply_combination_of_mem (Finset.mem_univ i) hw_sum]
      fin_cases i <;> norm_num [w]
    have hmem : (0 : EuclideanSpace ℝ (Fin 3)) ∈ interior (convexHull ℝ (Set.range b)) :=
      b.interior_convexHull ▸ hcoord
    have hrng : Set.range b = S := by
      ext z; constructor
      · rintro ⟨i, rfl⟩; rw [hb i]; fin_cases i <;> simp [p, S]
      · rintro (rfl | rfl | rfl | rfl) <;>
          [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩; exact ⟨3, rfl⟩]
    rwa [hrng] at hmem
  have hstrict_from_inner : ∀ (y v : EuclideanSpace ℝ (Fin 3)), v ∈ S → ‖v‖ = 9 →
      (∀ w ∈ S, w ≠ v → ⟪y, w⟫ < ⟪y, v⟫) → IsStrictGlobalCosineMax S 0 y v := by
    intro y v hv hv9 hall
    refine ⟨hv, hne0 hv9, fun w hw _ hwv ↦ ?_⟩
    have hw9 : ‖w‖ = 9 := by rcases hw with rfl | rfl | rfl | rfl <;> assumption
    rw [sub_zero, sub_zero, cosineScore_of_ne_zero y (hne0 hw9),
      cosineScore_of_ne_zero y (hne0 hv9), hw9, hv9]
    exact div_lt_div_of_pos_right (hall w hw hwv) (by norm_num)
  have hy1_norm : ‖y₁‖ = 1 := by
    have hsq : ‖y₁‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, inner_vec3]; norm_num
    nlinarith [norm_nonneg y₁]
  have hy2_eq : y₂ = vec3 (-1) 0 0 := by
    dsimp only [y₂]; rw [show ‖0 - u₁‖ = 9 by simpa using hu1_norm, zero_sub]
    ext k; fin_cases k <;> simp [u₁, vec3]
  have hy3_eq : y₃ = vec3 (-1 / 18) (-1 / 18) (4 / 18) := by
    dsimp only [y₃]
    rw [show ‖0 - u₁‖⁻¹ • (0 - u₁) = y₂ from rfl, hy2_eq,
      show ‖0 - u₂‖ = 9 by simpa using hu2_norm, zero_sub]
    ext k; fin_cases k <;> simp [u₂, vec3] <;> norm_num
  have hy4_eq : y₄ = vec3 (2 / 9) (1 / 9) 0 := by
    dsimp only [y₄]
    rw [show ‖0 - u₁‖⁻¹ • (0 - u₁) = y₂ from rfl, hy2_eq,
      show ‖0 - u₂‖ = 9 by simpa using hu2_norm, show ‖0 - u₃‖ = 9 by simpa using hu3_norm,
      zero_sub, zero_sub]
    ext k; fin_cases k <;> simp [u₂, u₃, vec3] <;> norm_num
  refine ⟨hint, hy1_norm, ?_, ?_, ?_, ?_, hu12, hu13, hu23⟩
  · refine hstrict_from_inner y₁ u₁ (by simp [S]) hu1_norm fun w hw hne ↦ ?_
    rcases hw with rfl | rfl | rfl | rfl <;>
      first | exact False.elim (hne rfl) | (rw [inner_vec3, inner_vec3]; norm_num)
  · rw [hy2_eq]; refine hstrict_from_inner _ u₂ (by simp [S]) hu2_norm fun w hw hne ↦ ?_
    rcases hw with rfl | rfl | rfl | rfl <;>
      first | exact False.elim (hne rfl) | (rw [inner_vec3, inner_vec3]; norm_num)
  · rw [hy3_eq]; refine hstrict_from_inner _ u₃ (by simp [S]) hu3_norm fun w hw hne ↦ ?_
    rcases hw with rfl | rfl | rfl | rfl <;>
      first | exact False.elim (hne rfl) | (rw [inner_vec3, inner_vec3]; norm_num)
  · rw [hy4_eq]; refine hstrict_from_inner _ u₁ (by simp [S]) hu1_norm fun w hw hne ↦ ?_
    rcases hw with rfl | rfl | rfl | rfl <;>
      first | exact False.elim (hne rfl) | (rw [inner_vec3, inner_vec3]; norm_num)

/-- Even without tie-breaking uniqueness, no sequence of global cosine maximizers over `S \ {x}`
(for $x \in \mathrm{int}\,\mathrm{conv}(S)$) can stabilize at $\forall m \ge l,\, v_m = v_l$. -/
theorem not_forall_ge_globalCosine_eq {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ interior (convexHull ℝ S))
    (v y : ℕ → EuclideanSpace ℝ (Fin d))
    (hv₀ : v 0 ∈ S ∧ v 0 ≠ x)
    (hy : ∀ k : ℕ, 1 ≤ k → y k = (k : ℝ)⁻¹ • ∑ i : Fin k, ‖x - v i.1‖⁻¹ • (x - v i.1))
    (hmax : ∀ k : ℕ, 1 ≤ k → IsGlobalCosineMax S x (y k) (v k)) :
    ¬ ∃ l : ℕ, ∀ m : ℕ, l ≤ m → v m = v l := by
  rintro ⟨l, hl⟩
  have hvl_ne : v l ≠ x := by
    rcases Nat.eq_zero_or_pos l with rfl | hpos <;> [exact hv₀.2; exact (hmax l hpos).2.1]
  let e : ℕ → EuclideanSpace ℝ (Fin d) := fun i ↦ ‖x - v i‖⁻¹ • (x - v i)
  let el : EuclideanSpace ℝ (Fin d) := e l
  have hdiff : x - v l ≠ 0 := sub_ne_zero.mpr (Ne.symm hvl_ne)
  have hel_ne : el ≠ 0 := smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hdiff)) hdiff
  have hel_norm : ‖el‖ = 1 := unitDir_norm_eq_one hvl_ne
  let Sl : EuclideanSpace ℝ (Fin d) := ∑ i : Fin l, e i.1
  have hy_tail : ∀ m : ℕ, 1 ≤ m →
      y (l + m) = ((l + m : ℕ) : ℝ)⁻¹ • Sl + ((m : ℝ) / ((l + m : ℕ) : ℝ)) • el := by
    intro m hm; rw [hy (l + m) (by omega)]
    have hconst : ∑ i : Fin m, e (Fin.natAdd l i).1 = (m : ℝ) • el := by
      have hi : ∀ i : Fin m, e (Fin.natAdd l i).1 = el := fun i ↦ by
        dsimp only [el, e]; rw [Fin.val_natAdd, hl (l + i.1) (Nat.le_add_right l i.1)]
      simp_rw [hi, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        ← Nat.cast_smul_eq_nsmul ℝ]
    have hsplit : ∑ i : Fin (l + m), e i.1 = Sl + (m : ℝ) • el := by
      rw [Fin.sum_univ_add, hconst]; simp [Sl]
    rw [hsplit, smul_add, smul_smul, div_eq_inv_mul, mul_comm ((l + m : ℕ) : ℝ)⁻¹ (m : ℝ)]
  have ht1 : Tendsto (fun m : ℕ ↦ ((l + m : ℕ) : ℝ)⁻¹ • Sl) atTop (𝓝 0) := by
    have hadd_l : Tendsto (fun m : ℕ ↦ l + m) atTop atTop :=
      (tendsto_add_atTop_nat l).congr fun m ↦ Nat.add_comm m l
    simpa using (tendsto_inv_atTop_zero.comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hadd_l)).smul_const Sl
  have ht2 : Tendsto (fun m : ℕ ↦ ((m : ℝ) / ((l + m : ℕ) : ℝ)) • el) atTop (𝓝 el) := by
    have hrat : Tendsto (fun m : ℕ ↦ (m : ℝ) / ((l + m : ℕ) : ℝ)) atTop (𝓝 1) := by
      have heq : ∀ m : ℕ, 1 ≤ m → (m : ℝ) / ((l + m : ℕ) : ℝ) = (1 + (l : ℝ) / (m : ℝ))⁻¹ :=
        fun m hm ↦ by
          have hm_pos : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          push_cast; field_simp [hm_pos]; ring
      have hlm : Tendsto (fun m : ℕ ↦ (l : ℝ) / (m : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have hrat0 : Tendsto (fun m : ℕ ↦ (1 + (l : ℝ) / (m : ℝ))⁻¹) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds.add hlm).inv₀ (by norm_num : (1 : ℝ) + 0 ≠ 0)
      exact hrat0.congr' (eventually_atTop.mpr ⟨1, fun m hm ↦ (heq m hm).symm⟩)
    simpa using hrat.smul_const el
  have hty : Tendsto (fun m : ℕ ↦ y (l + m)) atTop (𝓝 el) := by
    have hsum := ht1.add ht2; rw [zero_add] at hsum
    exact hsum.congr' (eventually_atTop.mpr ⟨1, fun m hm ↦ (hy_tail m hm).symm⟩)
  obtain ⟨w, hw, hwx, hwpos⟩ := exists_pos_cosineScore_of_mem_interior_convexHull hx hel_ne
  have hev_w : ∀ᶠ m in atTop, 0 < cosineScore (y (l + m)) (w - x) :=
    ((continuous_cosineScore_left (w - x)).continuousAt.tendsto.comp hty).eventually
      (eventually_gt_nhds hwpos)
  have hneg : cosineScore el (v l - x) = -1 := by
    rw [cosineScore_unit_eq_neg_inner hvl_ne]
    change -⟪el, el⟫ = -1; rw [real_inner_self_eq_norm_sq, hel_norm, one_pow]
  have hev_v : ∀ᶠ m in atTop, cosineScore (y (l + m)) (v l - x) < 0 :=
    ((continuous_cosineScore_left (v l - x)).continuousAt.tendsto.comp hty).eventually
      (eventually_lt_nhds (by linarith))
  obtain ⟨m, hm1, hmw, hmv⟩ := ((eventually_ge_atTop 1).and (hev_w.and hev_v)).exists
  have hle := (hmax (l + m) (by omega)).2.2 w hw hwx
  rw [hl (l + m) (Nat.le_add_right l m)] at hle; linarith

end GlobalCosineAnalysis

/-! ### 4. Footnote 3 Wendel Sums (`MAIN.tex` lines 568–571) -/

section WendelSums

/-- Wendel survival probability $f_d(k) = 2^{1 - k} \sum_{\ell = 0}^{d - 1} \binom{k - 1}{\ell}$
(`MAIN.tex` lines 569–570). -/
noncomputable def wendelF (d k : ℕ) : ℝ :=
  (2 : ℝ) ^ (1 - (k : ℤ)) * ∑ l ∈ Finset.range d, (((k - 1).choose l : ℕ) : ℝ)

theorem wendelF_def (d k : ℕ) : wendelF d k =
    (2 : ℝ) ^ (1 - (k : ℤ)) * ∑ l ∈ Finset.range d, (((k - 1).choose l : ℕ) : ℝ) := by rfl

theorem wendelF_nonneg (d k : ℕ) : 0 ≤ wendelF d k :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)

/-- Diagonal value $f_d(d) = 1$ for $d \ge 1$. -/
theorem wendelF_diag {d : ℕ} (hd : 1 ≤ d) : wendelF d d = 1 := by
  rw [wendelF_def]
  have hsum : ∑ l ∈ Finset.range d, ((d - 1).choose l : ℝ) = (2 : ℝ) ^ (d - 1) := by
    have hnat := Nat.sum_range_choose (d - 1)
    rw [Nat.sub_add_cancel hd] at hnat; exact_mod_cast hnat
  rw [hsum, ← zpow_natCast (2 : ℝ) (d - 1), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
    show (1 - (d : ℤ)) + ((d - 1 : ℕ) : ℤ) = 0 by omega, zpow_zero]

/-- One-step difference $f_d(k) - f_d(k + 1) = 2^{-k} \binom{k - 1}{d - 1}$ for $d \ge 1$ and
$k \ge 1$ (`MAIN.tex` line 569). -/
theorem wendelF_sub_succ {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) :
    wendelF d k - wendelF d (k + 1) =
      (2 : ℝ) ^ (-(k : ℤ)) * (((k - 1).choose (d - 1) : ℕ) : ℝ) := by
  rw [wendelF_def, wendelF_def]
  obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  have hsum_succ : (∑ l ∈ Finset.range (d' + 1), (((n + 1).choose l : ℕ) : ℝ)) =
      2 * (∑ l ∈ Finset.range (d' + 1), ((n.choose l : ℕ) : ℝ)) - ((n.choose d' : ℕ) : ℝ) := by
    rw [Finset.sum_range_succ']
    have h1 : ∀ x ∈ Finset.range d', (((n + 1).choose (x + 1) : ℕ) : ℝ) =
        ((n.choose x : ℕ) : ℝ) + ((n.choose (x + 1) : ℕ) : ℝ) := fun x _ ↦ by
      exact_mod_cast Nat.choose_succ_succ n x
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
    have h0 : (((n + 1).choose 0 : ℕ) : ℝ) = ((n.choose 0 : ℕ) : ℝ) := by simp
    have hs1 : (∑ x ∈ Finset.range d', ((n.choose x : ℕ) : ℝ)) + ((n.choose d' : ℕ) : ℝ) =
        ∑ l ∈ Finset.range (d' + 1), ((n.choose l : ℕ) : ℝ) :=
      (Finset.sum_range_succ (fun l ↦ ((n.choose l : ℕ) : ℝ)) d').symm
    have hs2 : (∑ x ∈ Finset.range d', ((n.choose (x + 1) : ℕ) : ℝ)) + ((n.choose 0 : ℕ) : ℝ) =
        ∑ l ∈ Finset.range (d' + 1), ((n.choose l : ℕ) : ℝ) :=
      (Finset.sum_range_succ' (fun l ↦ ((n.choose l : ℕ) : ℝ)) d').symm
    rw [h0]; linarith
  have hpow1 : (2 : ℝ) ^ (1 - ((n : ℤ) + 1)) = 2 * (2 : ℝ) ^ (-((n : ℤ) + 1)) := by
    rw [mul_comm, ← zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]
    exact congrArg ((2 : ℝ) ^ ·) (by ring)
  have hpow2 : (2 : ℝ) ^ (1 - (((n : ℤ) + 1) + 1)) = (2 : ℝ) ^ (-((n : ℤ) + 1)) :=
    congrArg ((2 : ℝ) ^ ·) (by ring)
  rw [hsum_succ, hpow1, hpow2]; ring

private lemma tendsto_nat_pow_mul_inv_two (k d : ℕ) :
    Tendsto (fun m : ℕ ↦ ((m + k : ℕ) : ℝ) ^ d * (2 : ℝ) ^ (-((m + k : ℕ) : ℤ))) atTop (𝓝 0) :=
  ((tendsto_pow_const_mul_const_pow_of_lt_one d (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    ).comp (tendsto_add_atTop_nat k)).congr fun m ↦ by
      dsimp only [Function.comp_apply]; rw [zpow_neg, zpow_natCast, one_div, inv_pow]

/-- Exact binomial geometric series $\sum_{m=0}^\infty 2^{-(m+d)} \binom{m+d}{d} = 2$. -/
theorem hasSum_choose_pow_two (d : ℕ) :
    HasSum (fun m : ℕ ↦ (2 : ℝ) ^ (-((m + d : ℕ) : ℤ)) * (((m + d).choose d : ℕ) : ℝ)) 2 := by
  induction d with
  | zero =>
    have h := hasSum_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    norm_num at h; exact h.congr_fun fun m ↦ by simp [zpow_neg, one_div]
  | succ d ih =>
    let a : ℕ → ℝ := fun m ↦ (2 : ℝ) ^ (-((m + d : ℕ) : ℤ)) * (((m + d).choose d : ℕ) : ℝ)
    let b : ℕ → ℝ := fun m ↦
      (2 : ℝ) ^ (-((m + (d + 1) : ℕ) : ℤ)) * (((m + (d + 1)).choose (d + 1) : ℕ) : ℝ)
    have hnonneg : ∀ m : ℕ, 0 ≤ b m := fun m ↦ mul_nonneg (by positivity) (Nat.cast_nonneg _)
    rw [hasSum_iff_tendsto_nat_of_nonneg hnonneg]
    have hb0 : 2 * b 0 = a 0 := by
      dsimp only [a, b]; simp only [zero_add, Nat.choose_self, Nat.cast_one, mul_one]
      rw [mul_comm, ← zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]
      exact congrArg ((2 : ℝ) ^ ·) (by omega)
    have hbsucc : ∀ m : ℕ, 2 * b (m + 1) = a (m + 1) + b m := fun m ↦ by
      dsimp only [a, b]
      have hbinom : (((m + 1 + (d + 1)).choose (d + 1) : ℕ) : ℝ) =
          (((m + 1 + d).choose d : ℕ) : ℝ) + (((m + (d + 1)).choose (d + 1) : ℕ) : ℝ) := by
        exact_mod_cast (by simpa [Nat.add_assoc, Nat.add_comm d 1] using
          Nat.choose_succ_succ (m + d + 1) d :
          (m + 1 + (d + 1)).choose (d + 1) =
            (m + 1 + d).choose d + (m + (d + 1)).choose (d + 1))
      have hpow : (2 : ℝ) * (2 : ℝ) ^ (-((m + 1 + (d + 1) : ℕ) : ℤ)) =
          (2 : ℝ) ^ (-((m + 1 + d : ℕ) : ℤ)) := by
        rw [mul_comm, ← zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]
        exact congrArg ((2 : ℝ) ^ ·) (by omega)
      have hpow2 : (2 : ℝ) ^ (-((m + 1 + d : ℕ) : ℤ)) =
          (2 : ℝ) ^ (-((m + (d + 1) : ℕ) : ℤ)) := congrArg ((2 : ℝ) ^ ·) (by omega)
      calc 2 * ((2 : ℝ) ^ (-((m + 1 + (d + 1) : ℕ) : ℤ)) *
            (((m + 1 + (d + 1)).choose (d + 1) : ℕ) : ℝ))
          = (2 * (2 : ℝ) ^ (-((m + 1 + (d + 1) : ℕ) : ℤ))) *
              (((m + 1 + d).choose d : ℕ) : ℝ) +
            (2 * (2 : ℝ) ^ (-((m + 1 + (d + 1) : ℕ) : ℤ))) *
              (((m + (d + 1)).choose (d + 1) : ℕ) : ℝ) := by rw [hbinom]; ring
        _ = _ := by rw [hpow, hpow2]
    have hpartial : ∀ N : ℕ,
        ∑ m ∈ Finset.range (N + 1), b m = (∑ m ∈ Finset.range (N + 1), a m) - b N := fun N ↦ by
      induction N with
      | zero => simp only [zero_add, Finset.sum_range_one]; linarith
      | succ n ihn =>
        rw [Finset.sum_range_succ b (n + 1), ihn, Finset.sum_range_succ a (n + 1)]
        linarith [hbsucc n]
    have hA : Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.range (N + 1), a m) atTop (𝓝 2) :=
      ((hasSum_iff_tendsto_nat_of_nonneg (fun m ↦
        mul_nonneg (by positivity) (Nat.cast_nonneg _)) 2).mp ih).comp (tendsto_add_atTop_nat 1)
    have hb_lim : Tendsto b atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (tendsto_nat_pow_mul_inv_two (d + 1) (d + 1)) hnonneg fun m ↦ by
          dsimp only [b]; rw [mul_comm]
          exact mul_le_mul_of_nonneg_right
            (by exact_mod_cast Nat.choose_le_pow (m + (d + 1)) (d + 1)) (by positivity)
    have hsub : Tendsto (fun N : ℕ ↦ (∑ m ∈ Finset.range (N + 1), a m) - b N) atTop (𝓝 2) := by
      simpa using hA.sub hb_lim
    exact (tendsto_add_atTop_iff_nat 1).mp (hsub.congr fun N ↦ (hpartial N).symm)

/-- Footnote 3 survival sum identity (`MAIN.tex` line 570): for $d \ge 1$,
$\sum_{m=0}^\infty f_d(m + d + 1) = d$. -/
theorem hasSum_wendelF {d : ℕ} (hd : 1 ≤ d) :
    HasSum (fun m : ℕ ↦ wendelF d (m + d + 1)) (d : ℝ) := by
  induction d, hd using Nat.le_induction with
  | base =>
    have h1_shift := (hasSum_nat_add_iff' 1).mpr (hasSum_choose_pow_two 0)
    have htarget : (2 - ∑ i ∈ Finset.range 1, (2 : ℝ) ^ (-((i + 0 : ℕ) : ℤ)) *
        (((i + 0).choose 0 : ℕ) : ℝ)) = ((1 : ℕ) : ℝ) := by norm_num
    rw [htarget] at h1_shift
    exact h1_shift.congr_fun fun m ↦ by simp [wendelF_def, Finset.range_one]
  | succ d hd ih =>
    have hsub_d : wendelF d (d + 1) = 1 - (2 : ℝ) ^ (-(d : ℤ)) := by
      have h2 := wendelF_sub_succ hd hd
      simp only [Nat.choose_self, Nat.cast_one, mul_one, wendelF_diag hd] at h2; linarith
    have hs1 : HasSum (fun m : ℕ ↦ wendelF d (m + d + 2))
        ((d : ℝ) - (1 - (2 : ℝ) ^ (-(d : ℤ)))) := by
      have hs := (hasSum_nat_add_iff' 1).mpr ih
      simp only [Finset.sum_range_one, zero_add, hsub_d] at hs
      exact hs.congr_fun fun m ↦ congrArg (wendelF d) (by omega)
    have hs2 : HasSum (fun m : ℕ ↦
        (2 : ℝ) ^ (-((m + 1 + d : ℕ) : ℤ)) * (((m + 1 + d).choose d : ℕ) : ℝ))
        (2 - (2 : ℝ) ^ (-(d : ℤ))) := by
      have hs := (hasSum_nat_add_iff' 1).mpr (hasSum_choose_pow_two d)
      simpa [Finset.sum_range_one, Nat.choose_self, Nat.cast_one, mul_one] using hs
    have hadd := hs1.add hs2
    have hsum_val : ((d : ℝ) - (1 - (2 : ℝ) ^ (-(d : ℤ)))) + (2 - (2 : ℝ) ^ (-(d : ℤ))) =
        ((d + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hsum_val] at hadd
    refine hadd.congr_fun fun m ↦ ?_
    rw [wendelF_def, wendelF_def, Finset.sum_range_succ, mul_add]
    have hpow1 : (2 : ℝ) ^ (1 - ((m + d + 2 : ℕ) : ℤ)) =
        (2 : ℝ) ^ (1 - ((m + (d + 1) + 1 : ℕ) : ℤ)) := congrArg ((2 : ℝ) ^ ·) (by omega)
    have hpow2 : (2 : ℝ) ^ (-((m + 1 + d : ℕ) : ℤ)) =
        (2 : ℝ) ^ (1 - ((m + (d + 1) + 1 : ℕ) : ℤ)) := congrArg ((2 : ℝ) ^ ·) (by omega)
    rw [hpow1, hpow2, show m + d + 2 - 1 = m + (d + 1) + 1 - 1 by omega,
      show m + 1 + d = m + (d + 1) + 1 - 1 by omega]

/-- Footnote 3 Wendel expected iteration identity (`MAIN.tex` lines 569–571): for $d \ge 1$,
$\sum_{m=0}^\infty (m + d + 1)\,(f_d(m + d) - f_d(m + d + 1)) = 2d + 1$. -/
theorem hasSum_wendel_expected {d : ℕ} (hd : 1 ≤ d) :
    HasSum (fun m : ℕ ↦
      ((m + d + 1 : ℕ) : ℝ) * (wendelF d (m + d) - wendelF d (m + d + 1))) (2 * (d : ℝ) + 1) := by
  let g : ℕ → ℝ := fun m ↦ ((m + d + 1 : ℕ) : ℝ) * (wendelF d (m + d) - wendelF d (m + d + 1))
  have hg_nonneg : ∀ m : ℕ, 0 ≤ g m := fun m ↦ mul_nonneg (Nat.cast_nonneg _) (by
    rw [wendelF_sub_succ hd (by omega : 1 ≤ m + d)]
    exact mul_nonneg (by positivity) (Nat.cast_nonneg _))
  rw [hasSum_iff_tendsto_nat_of_nonneg hg_nonneg]
  have hpartial : ∀ n : ℕ, ∑ m ∈ Finset.range (n + 1), g m =
      ((d + 1 : ℕ) : ℝ) * wendelF d d - ((n + d + 1 : ℕ) : ℝ) * wendelF d (n + d + 1) +
        ∑ m ∈ Finset.range n, wendelF d (m + d + 1) := fun n ↦ by
    induction n with
    | zero =>
      rw [zero_add, Finset.sum_range_one]
      simp only [zero_add, Finset.range_zero, Finset.sum_empty, add_zero, g]; push_cast; ring
    | succ n ihn =>
      rw [Finset.sum_range_succ, ihn, Finset.sum_range_succ]; dsimp only [g]
      have hc1 : ((n + 1 + d + 1 : ℕ) : ℝ) = ((n + d + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [hc1, show n + 1 + d = n + d + 1 by omega]; ring
  have htail_lim : Tendsto (fun n : ℕ ↦ ((n + d + 1 : ℕ) : ℝ) * wendelF d (n + d + 1))
      atTop (𝓝 0) := by
    have hzero : Tendsto (fun n : ℕ ↦ (2 * (d : ℝ)) * (((n + (d + 1) : ℕ) : ℝ) ^ (d + 1) *
        (2 : ℝ) ^ (-((n + (d + 1) : ℕ) : ℤ)))) atTop (𝓝 0) := by
      simpa using (tendsto_nat_pow_mul_inv_two (d + 1) (d + 1)).const_mul (2 * (d : ℝ))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hzero
      (fun n ↦ mul_nonneg (Nat.cast_nonneg _) (wendelF_nonneg d (n + d + 1))) fun n ↦ ?_
    rw [wendelF_def]
    have hpow : (2 : ℝ) ^ (1 - ((n + d + 1 : ℕ) : ℤ)) =
        2 * (2 : ℝ) ^ (-((n + (d + 1) : ℕ) : ℤ)) := by
      rw [mul_comm, ← zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]
      exact congrArg ((2 : ℝ) ^ ·) (by omega)
    have hsum_le : ∑ l ∈ Finset.range d, (((n + d + 1 - 1).choose l : ℕ) : ℝ) ≤
        (d : ℝ) * ((n + (d + 1) : ℕ) : ℝ) ^ d := by
      calc ∑ l ∈ Finset.range d, (((n + d + 1 - 1).choose l : ℕ) : ℝ)
          ≤ ∑ _ ∈ Finset.range d, ((n + (d + 1) : ℕ) : ℝ) ^ d := Finset.sum_le_sum fun l hl ↦ by
            have h1 : (n + d + 1 - 1).choose l ≤ (n + (d + 1)) ^ l :=
              (Nat.choose_le_pow _ l).trans (Nat.pow_le_pow_left (by omega) l)
            exact_mod_cast h1.trans (Nat.pow_le_pow_right (by omega) (Finset.mem_range.mp hl).le)
        _ = (d : ℝ) * ((n + (d + 1) : ℕ) : ℝ) ^ d := by simp [Finset.sum_const, nsmul_eq_mul]
    rw [hpow, show ((n + d + 1 : ℕ) : ℝ) = ((n + (d + 1) : ℕ) : ℝ) from
      congrArg (fun k : ℕ ↦ (k : ℝ)) (by omega)]
    calc ((n + (d + 1) : ℕ) : ℝ) * ((2 * (2 : ℝ) ^ (-((n + (d + 1) : ℕ) : ℤ))) * _)
        ≤ ((n + (d + 1) : ℕ) : ℝ) * ((2 * (2 : ℝ) ^ (-((n + (d + 1) : ℕ) : ℤ))) *
            ((d : ℝ) * ((n + (d + 1) : ℕ) : ℝ) ^ d)) := by gcongr
      _ = (2 * (d : ℝ)) * (((n + (d + 1) : ℕ) : ℝ) ^ (d + 1) *
            (2 : ℝ) ^ (-((n + (d + 1) : ℕ) : ℤ))) := by rw [pow_succ]; ring
  have hsum_lim := (hasSum_iff_tendsto_nat_of_nonneg
    (fun m ↦ wendelF_nonneg d (m + d + 1)) (d : ℝ)).mp (hasSum_wendelF hd)
  have hlim_succ : Tendsto (fun n : ℕ ↦ ∑ m ∈ Finset.range (n + 1), g m)
      atTop (𝓝 (2 * (d : ℝ) + 1)) := by
    have hlim :=
      ((tendsto_const_nhds (x := ((d + 1 : ℕ) : ℝ) * wendelF d d)).sub htail_lim).add hsum_lim
    rw [show ((d + 1 : ℕ) : ℝ) * wendelF d d - 0 + (d : ℝ) = 2 * (d : ℝ) + 1 by
      rw [wendelF_diag hd]; push_cast; ring] at hlim
    exact hlim.congr fun n ↦ (hpartial n).symm
  exact (tendsto_add_atTop_iff_nat 1).mp hlim_succ

end WendelSums

end Papers.arxiv_2408_04385
