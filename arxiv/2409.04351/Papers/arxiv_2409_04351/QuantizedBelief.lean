module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunus Emre Demirci, Ali Devran Kara, Serdar
   Yüksel, "Refined Bounds on Near Optimality Finite Window Policies in POMDPs and Their
   Reinforcement Learning", arXiv:2409.04351, https://arxiv.org/abs/2409.04351v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_04351.FiniteWindow

/-!
# Quantized Belief MDP Value and Policy-Loss Bounds

Formalizes the quantized belief MDP comparison (`Theorem L_uniform_thm`, `L1125–1141` of
`Refined_Window_L.tex`, quoting Kara & Yüksel 2022 Theorem 17)
under standard Lean axioms:

- `BeliefBL`, `beliefTransitionMeasure`, `integral_beliefTransitionMeasure`: bounded-Lipschitz
  belief space $(\mathcal{P}(\mathbb{X}), \rho_{BL})$, transition kernel $\eta(\cdot \mid z, u)$,
  and expectation formula.
- `beliefCost_sub_le_of_bounded_lipschitz`, `optimalBeliefValue_lipschitz_boundedLipschitzDist`:
  bounded-Lipschitz regularity of $\tilde{c}(z, u)$ and $J_\beta^*$ via value iteration.
- `finiteWindowBeliefGrid`, `nearestBeliefQuantizer`, `quantizedGridBellmanOp`,
  `quantizedGridOptimalValue`, `quantizedOptimalValue`, `quantizedGridOptimalPolicy`,
  `quantizedOptimalPolicy`, `beliefPolicyBoundedOp`, `beliefPolicyValue`: finite belief grid,
  nearest-neighbor $\rho_{BL}$ quantizer, quantized belief MDP fixed point, and policy value.
- `quantizedOptimalValue_diff_le`, `quantizedPolicy_loss_le`,
  `quantizedOptimalValue_diff_le_uniform`, `quantizedPolicy_loss_le_uniform`: uniform value and
  policy-loss bounds in terms of the quantization radius $\varepsilon_N$ and $C_{BL}$.

## Source correspondence

Labels refer to `Refined_Window_L.tex` (`arXiv:2409.04351v1`):
- Equation `\label{Z_set}` and Section 5.2 (`L1121–1141`): `finiteWindowBeliefGrid`,
  `nearestBeliefQuantizer`, `quantizedOptimalValue`, `quantizedOptimalPolicy`.
- Theorem `\label{L_uniform_thm}` (`L1125–1141`, quoting Kara & Yüksel 2022 Theorem 17):
  `quantizedOptimalValue_diff_le`, `quantizedPolicy_loss_le`,
  `quantizedOptimalValue_diff_le_uniform`, `quantizedPolicy_loss_le_uniform`.

## Formalization Notes

- In `L1125–1141`, the paper quotes Kara & Yüksel (2022) Theorem 17
  without defining $q$, $J_\beta^N(z)$, $\gamma_N$, or $\tilde{\delta}(\mathcal{T})$, writes
  $\bar{L}_{TV}^N$ instead of the quantization cell radius $\varepsilon_N$ (taking $\sup_z$ against
  $\bar{L}_{TV}^N$ alone is disproved in `Errata.lean`), and writes $\|c\|_\infty$ instead of a
  bounded-Lipschitz cost bound $C_{BL} = \max(\|c\|_\infty, L_c)$. The theorems below prove the
  rigorous bounds in terms of $\varepsilon_N$ and $C_{BL} = \max(\|c\|_\infty, L_c)$.
-/

public section

namespace Papers.arxiv_2409_04351

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology BoundedContinuousFunction

/-! ### Bounded-Lipschitz Belief Space and Transition Measure -/

section BeliefBLSpace

/-- Wrapper around `BeliefSpace X` equipped with the bounded-Lipschitz pseudometric $\rho_{BL}$
and its induced Borel measurable structure. -/
@[ext]
structure BeliefBL (X : Type*) [MeasurableSpace X] [PseudoMetricSpace X] where
  /-- Underlying probability measure in $\mathcal{P}(\mathbb{X})$. -/
  val : BeliefSpace X

variable {X : Type*} [MeasurableSpace X] [PseudoMetricSpace X]

noncomputable instance instPseudoMetricSpaceBeliefBL : PseudoMetricSpace (BeliefBL X) where
  dist z z' := boundedLipschitzDist z.val z'.val
  dist_self z := boundedLipschitzDist_self z.val
  dist_comm z z' := boundedLipschitzDist_comm z.val z'.val
  dist_triangle z₁ z₂ z₃ := boundedLipschitzDist_triangle z₁.val z₂.val z₃.val

/-- Distance on `BeliefBL X` coincides with `boundedLipschitzDist`. -/
@[simp]
lemma BeliefBL.dist_eq (z z' : BeliefBL X) :
    dist z z' = boundedLipschitzDist z.val z'.val := by rfl

noncomputable instance instMeasurableSpaceBeliefBL : MeasurableSpace (BeliefBL X) :=
  borel (BeliefBL X)

instance instBorelSpaceBeliefBL : BorelSpace (BeliefBL X) := ⟨rfl⟩

end BeliefBLSpace

section BeliefTransition

variable {X Y U : Type*} [MeasurableSpace X] [PseudoMetricSpace X]
variable [MeasurableSpace Y] [Fintype Y] [MeasurableSingletonClass Y] [MeasurableSpace U]

/-- Controlled belief-MDP transition probability measure $\eta(\cdot \mid z, u)$ on `BeliefBL X`
supported on Bayesian filter updates `bayesFilter m z u y'` with weights `obsProb m z u y'`. -/
noncomputable def beliefTransitionMeasure (m : POMDPModel X Y U) (z : BeliefSpace X) (u : U) :
    BeliefSpace (BeliefBL X) :=
  ⟨∑ y' : Y, ENNReal.ofReal (obsProb m z u y') • Measure.dirac ⟨bayesFilter m z u y'⟩, ⟨by
    have huniv : (∑ y' : Y, ENNReal.ofReal (obsProb m z u y') •
        Measure.dirac (⟨bayesFilter m z u y'⟩ : BeliefBL X)) Set.univ =
        ∑ y' : Y, ENNReal.ofReal (obsProb m z u y') := by
      simp [Measure.dirac_apply_of_mem (Set.mem_univ _)]
    rw [huniv, ← ENNReal.ofReal_sum_of_nonneg (fun y' _ ↦ obsProb_nonneg m z u y'), sum_obsProb,
      ENNReal.ofReal_one]⟩⟩

/-- Underlying measure of `beliefTransitionMeasure`. -/
@[simp]
lemma beliefTransitionMeasure_coe (m : POMDPModel X Y U) (z : BeliefSpace X) (u : U) :
    ((beliefTransitionMeasure m z u : BeliefSpace (BeliefBL X)) : Measure (BeliefBL X)) =
      ∑ y' : Y, ENNReal.ofReal (obsProb m z u y') • Measure.dirac ⟨bayesFilter m z u y'⟩ := by
  unfold beliefTransitionMeasure; rfl

/-- Integration against $\eta(\cdot \mid z, u)$ evaluates to the observation-weighted sum over
Bayesian filter updates. -/
theorem integral_beliefTransitionMeasure (m : POMDPModel X Y U) (z : BeliefSpace X) (u : U)
    {g : BeliefBL X → ℝ} (hg : Measurable g) :
    ∫ w, g w ∂((beliefTransitionMeasure m z u : BeliefSpace (BeliefBL X)) : Measure (BeliefBL X)) =
      ∑ y' : Y, obsProb m z u y' * g ⟨bayesFilter m z u y'⟩ := by
  classical
  rw [beliefTransitionMeasure_coe]
  have hsum : ∀ s : Finset Y,
      Integrable g (∑ y' ∈ s, ENNReal.ofReal (obsProb m z u y') •
        Measure.dirac (⟨bayesFilter m z u y'⟩ : BeliefBL X)) ∧
      ∫ w, g w ∂(∑ y' ∈ s, ENNReal.ofReal (obsProb m z u y') •
          Measure.dirac (⟨bayesFilter m z u y'⟩ : BeliefBL X)) =
        ∑ y' ∈ s, obsProb m z u y' * g ⟨bayesFilter m z u y'⟩ := by
    intro s; induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact ⟨integrable_zero_measure, by simp⟩
    | @insert a s ha ih =>
        have ha_int : Integrable g (ENNReal.ofReal (obsProb m z u a) •
            Measure.dirac (⟨bayesFilter m z u a⟩ : BeliefBL X)) :=
          (integrable_dirac' hg.stronglyMeasurable eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        refine ⟨ha_int.add_measure ih.1, ?_⟩
        rw [integral_add_measure ha_int ih.1, ih.2, integral_smul_measure,
          integral_dirac' g ⟨bayesFilter m z u a⟩ hg.stronglyMeasurable,
          ENNReal.toReal_ofReal (obsProb_nonneg m z u a), smul_eq_mul]
  exact (hsum Finset.univ).2

end BeliefTransition

/-! ### Bounded-Lipschitz Regularity of the Optimal Belief Value Function -/

section BeliefValueRegularity

private lemma inf'_sub_inf'_le {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (f g : ι → ℝ) :
    |s.inf' hs f - s.inf' hs g| ≤ s.sup' hs fun i ↦ |f i - g i| := by
  rw [abs_le]; refine ⟨?_, ?_⟩
  · suffices h : s.inf' hs g - (s.sup' hs fun i ↦ |f i - g i|) ≤ s.inf' hs f by linarith
    refine Finset.le_inf' hs f fun i hi ↦ ?_
    have hdiff : g i - f i ≤ s.sup' hs fun j ↦ |f j - g j| := (le_abs_self (g i - f i)).trans
      (by simpa only [abs_sub_comm] using Finset.le_sup' (fun j ↦ |f j - g j|) hi)
    linarith [Finset.inf'_le g hi]
  · suffices h : s.inf' hs f - (s.sup' hs fun i ↦ |f i - g i|) ≤ s.inf' hs g by linarith
    refine Finset.le_inf' hs g fun i hi ↦ ?_
    have hdiff : f i - g i ≤ s.sup' hs fun j ↦ |f j - g j| :=
      (le_abs_self (f i - g i)).trans (Finset.le_sup' (fun j ↦ |f j - g j|) hi)
    linarith [Finset.inf'_le f hi]

private lemma abs_sum_mul_obsProb_sub_le {X Y U : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] [Fintype Y] [MeasurableSingletonClass Y] [MeasurableSpace U]
    (m : POMDPModel X Y U) (z : BeliefSpace X) (u : U)
    (f g : Y → ℝ) {B : ℝ} (hle : ∀ y' : Y, |f y' - g y'| ≤ B) :
    |∑ y' : Y, f y' * obsProb m z u y' - ∑ y' : Y, g y' * obsProb m z u y'| ≤ B := by
  have h1 : ∑ y' : Y, f y' * obsProb m z u y' - ∑ y' : Y, g y' * obsProb m z u y' =
      ∑ y' : Y, (f y' - g y') * obsProb m z u y' := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun y' _ ↦ by ring
  have h2 : ∑ y' : Y, |(f y' - g y') * obsProb m z u y'| ≤ ∑ y' : Y, B * obsProb m z u y' :=
    Finset.sum_le_sum fun y' _ ↦ by
      rw [abs_mul, abs_of_nonneg (obsProb_nonneg m z u y')]
      exact mul_le_mul_of_nonneg_right (hle y') (obsProb_nonneg m z u y')
  rw [h1]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (h2.trans_eq (by rw [← Finset.mul_sum, sum_obsProb, mul_one]))

private lemma abs_sum_mul_obsProb_le {X Y U : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] [Fintype Y] [MeasurableSingletonClass Y] [MeasurableSpace U]
    (m : POMDPModel X Y U) (z : BeliefSpace X) (u : U)
    (f : Y → ℝ) {B : ℝ} (hle : ∀ y' : Y, |f y'| ≤ B) :
    |∑ y' : Y, f y' * obsProb m z u y'| ≤ B := by
  simpa using abs_sum_mul_obsProb_sub_le m z u f (fun _ ↦ 0) (fun y' ↦ by simpa using hle y')

/-- Bounded-Lipschitz continuity of the expected stage cost $\tilde{c}(z, u)$ when the stage
cost $c(x, u)$ is uniformly bounded by `C` and `K₁`-Lipschitz in `x`. -/
theorem beliefCost_sub_le_of_bounded_lipschitz {X Y U : Type*}
    [MeasurableSpace X] [PseudoMetricSpace X] [MeasurableSpace Y] [MeasurableSpace U]
    (m : POMDPModel X Y U) {C : ℝ} {K₁ : ℝ≥0}
    (hbound : ∀ x u, |m.cost x u| ≤ C)
    (hlip : ∀ x x' u, |m.cost x u - m.cost x' u| ≤ (K₁ : ℝ) * dist x x')
    (z z' : BeliefSpace X) (u : U) :
    |beliefCost m z u - beliefCost m z' u| ≤ (C + (K₁ : ℝ)) * boundedLipschitzDist z z' := by
  rw [beliefCost_def, beliefCost_def]
  exact abs_integral_sub_integral_le_mul_boundedLipschitzDist z z'
    (m.measurable_cost.comp (measurable_id.prodMk measurable_const)) (fun x ↦ hbound x u)
    (LipschitzWith.of_dist_le_mul fun x x' ↦ by rw [Real.dist_eq]; exact hlip x x' u)

variable {X Y U : Type*} [MeasurableSpace X] [PseudoMetricSpace X]
variable [MeasurableSpace Y] [Fintype Y] [MeasurableSingletonClass Y] [MeasurableSpace U]

private lemma beliefActionStep_sub_le (m : POMDPModel X Y U)
    {β αz Lc M L : ℝ} (hβ₀ : 0 ≤ β) (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hcost_bl : ∀ z z' u, |beliefCost m z u - beliefCost m z' u| ≤ Lc * boundedLipschitzDist z z')
    (hαz : ∀ z z' u,
      boundedLipschitzDist (beliefTransitionMeasure m z u) (beliefTransitionMeasure m z' u) ≤
        αz * boundedLipschitzDist z z')
    (V : BeliefSpace X → ℝ) (hV_bound : ∀ z, |V z| ≤ M)
    (hV_lip : ∀ z z', |V z - V z'| ≤ L * boundedLipschitzDist z z')
    (z z' : BeliefSpace X) (u : U) :
    |(beliefCost m z u + β * ∑ y' : Y, V (bayesFilter m z u y') * obsProb m z u y') -
        (beliefCost m z' u + β * ∑ y' : Y, V (bayesFilter m z' u y') * obsProb m z' u y')| ≤
      (Lc + αz * β * (M + L)) * boundedLipschitzDist z z' := by
  let g : BeliefBL X → ℝ := fun w ↦ V w.val
  have hg_lip : LipschitzWith (⟨L, hL⟩ : ℝ≥0) g :=
    LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ by
      rw [Real.dist_eq, BeliefBL.dist_eq]; exact hV_lip w₁.val w₂.val
  have hg_meas : Measurable g := hg_lip.continuous.measurable
  have hint : ∀ z₀ : BeliefSpace X,
      ∑ y' : Y, V (bayesFilter m z₀ u y') * obsProb m z₀ u y' =
        ∫ w, g w ∂((beliefTransitionMeasure m z₀ u : BeliefSpace (BeliefBL X)) :
          Measure (BeliefBL X)) := fun z₀ ↦ by
    rw [integral_beliefTransitionMeasure m z₀ u hg_meas]
    exact Finset.sum_congr rfl fun y' _ ↦ mul_comm _ _
  have htrans : |∫ w, g w ∂((beliefTransitionMeasure m z u : BeliefSpace (BeliefBL X)) :
        Measure (BeliefBL X)) - ∫ w, g w ∂((beliefTransitionMeasure m z' u :
        BeliefSpace (BeliefBL X)) : Measure (BeliefBL X))| ≤
      (M + L) * (αz * boundedLipschitzDist z z') :=
    (abs_integral_sub_integral_le_mul_boundedLipschitzDist (beliefTransitionMeasure m z u)
      (beliefTransitionMeasure m z' u) hg_meas (fun w ↦ hV_bound w.val) hg_lip).trans
      (mul_le_mul_of_nonneg_left (hαz z z' u) (add_nonneg hM hL))
  have heq : (beliefCost m z u + β * ∑ y' : Y, V (bayesFilter m z u y') * obsProb m z u y') -
        (beliefCost m z' u + β * ∑ y' : Y, V (bayesFilter m z' u y') * obsProb m z' u y') =
      (beliefCost m z u - beliefCost m z' u) +
        β * (∫ w, g w ∂((beliefTransitionMeasure m z u : BeliefSpace (BeliefBL X)) :
              Measure (BeliefBL X)) -
            ∫ w, g w ∂((beliefTransitionMeasure m z' u : BeliefSpace (BeliefBL X)) :
              Measure (BeliefBL X))) := by rw [hint z, hint z']; ring
  rw [heq]; refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_of_nonneg hβ₀]
  exact (add_le_add (hcost_bl z z' u) (mul_le_mul_of_nonneg_left htrans hβ₀)).trans_eq (by ring)

variable [Fintype U] [Nonempty U]

omit [PseudoMetricSpace X] in
private lemma optimalBeliefValue_eq_fixedPoint (m : POMDPModel X Y U)
    {β C : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hbound : ∀ x u, |m.cost x u| ≤ C)
    (z : BeliefSpace X) :
    optimalBeliefValue m β C z =
      (ContractingWith.fixedPoint (beliefBellmanBoundedOp m (β := β) hbound)
        (contractingWith_beliefBellmanBoundedOp m hβ₀ hβ₁ hbound)) ⟨z⟩ := by
  classical
  change (if h : (0 ≤ β ∧ β < 1) ∧ ∀ x u, |m.cost x u| ≤ C then
    (ContractingWith.fixedPoint (beliefBellmanBoundedOp m h.2)
      (contractingWith_beliefBellmanBoundedOp m h.1.1 h.1.2 h.2)) ⟨z⟩ else 0) = _
  split_ifs with hcond
  · rfl
  · exact False.elim (hcond ⟨⟨hβ₀, hβ₁⟩, hbound⟩)

private lemma optimalBeliefValue_bound_and_lip (m : POMDPModel X Y U)
    {β C αz Lc : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hαz₀ : 0 ≤ αz) (hαzβ : αz * β < 1)
    (hbound : ∀ x u, |m.cost x u| ≤ C) (hLc : 0 ≤ Lc)
    (hcost_bl : ∀ z z' u, |beliefCost m z u - beliefCost m z' u| ≤ Lc * boundedLipschitzDist z z')
    (hαz : ∀ z z' u,
      boundedLipschitzDist (beliefTransitionMeasure m z u) (beliefTransitionMeasure m z' u) ≤
        αz * boundedLipschitzDist z z') :
    (∀ z : BeliefSpace X, |optimalBeliefValue m β C z| ≤ C / (1 - β)) ∧
      (∀ z z' : BeliefSpace X,
        |optimalBeliefValue m β C z - optimalBeliefValue m β C z'| ≤
          ((Lc + αz * β * (C / (1 - β))) / (1 - αz * β)) * boundedLipschitzDist z z') := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ₁
  have h1αzβ : 0 < 1 - αz * β := sub_pos.mpr hαzβ
  set T := beliefBellmanBoundedOp m (β := β) hbound
  set M : ℝ := C / (1 - β)
  set L_J : ℝ := (Lc + αz * β * M) / (1 - αz * β)
  have hiter : ∀ (x₀ : BeliefSpace X) (n : ℕ),
      (∀ w : DiscreteBelief X, |(T^[n] 0) w| ≤ M) ∧
        (∀ z z' : BeliefSpace X, |(T^[n] 0) ⟨z⟩ - (T^[n] 0) ⟨z'⟩| ≤
          L_J * boundedLipschitzDist z z') := by
    intro x₀ n; have : Nonempty X := nonempty_of_isProbabilityMeasure (x₀ : Measure X)
    have hM : 0 ≤ M := div_nonneg ((abs_nonneg (m.cost (Classical.arbitrary X)
      (Classical.arbitrary U))).trans (hbound _ _)) h1β.le
    have hLJ : 0 ≤ L_J :=
      div_nonneg (add_nonneg hLc (mul_nonneg (mul_nonneg hαz₀ hβ₀) hM)) h1αzβ.le
    induction n with
    | zero => exact ⟨fun _ ↦ by simpa using hM, fun z z' ↦ by
        simpa using mul_nonneg hLJ (boundedLipschitzDist_nonneg z z')⟩
    | @succ n ih =>
        rcases ih with ⟨ih_bound, ih_lip⟩; set V := T^[n] 0; rw [Function.iterate_succ_apply']
        refine ⟨fun w ↦ ?_, fun z z' ↦ ?_⟩
        · have hsub := inf'_sub_inf'_le Finset.univ Finset.univ_nonempty
            (fun u ↦ beliefCost m w.val u +
              β * ∑ y' : Y, V ⟨bayesFilter m w.val u y'⟩ * obsProb m w.val u y') (fun _ ↦ 0)
          rw [Finset.inf'_const Finset.univ_nonempty 0, sub_zero] at hsub
          refine hsub.trans (Finset.sup'_le Finset.univ_nonempty _ fun u _ ↦ ?_)
          rw [sub_zero]
          have hsum := abs_sum_mul_obsProb_le m w.val u
            (fun y' ↦ V ⟨bayesFilter m w.val u y'⟩) (fun y' ↦ ih_bound _)
          refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_of_nonneg hβ₀]
          refine (add_le_add (abs_beliefCost_le m w.val u fun x ↦ hbound x u)
            (mul_le_mul_of_nonneg_left hsum hβ₀)).trans_eq ?_
          dsimp only [M]; field_simp [h1β.ne']; ring
        · refine (inf'_sub_inf'_le Finset.univ Finset.univ_nonempty _ _).trans
            (Finset.sup'_le Finset.univ_nonempty _ fun u _ ↦ ?_)
          have hstep := beliefActionStep_sub_le m hβ₀ hM hLJ hcost_bl hαz
            (fun w ↦ V ⟨w⟩) (fun w ↦ ih_bound ⟨w⟩) ih_lip z z' u
          have hcoeff : Lc + αz * β * (M + L_J) = L_J := by
            dsimp only [L_J]; field_simp [h1αzβ.ne']; ring
          rwa [hcoeff] at hstep
  have hc := contractingWith_beliefBellmanBoundedOp m hβ₀ hβ₁ hbound
  have heval : ∀ w : BeliefSpace X, Filter.Tendsto (fun n ↦ (T^[n] 0) ⟨w⟩) Filter.atTop
      (𝓝 ((ContractingWith.fixedPoint T hc) ⟨w⟩)) := fun w ↦ by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ ↦ dist_nonneg)
      (fun n ↦ BoundedContinuousFunction.dist_coe_le_dist (⟨w⟩ : DiscreteBelief X))
      (tendsto_iff_dist_tendsto_zero.mp (hc.tendsto_iterate_fixedPoint 0))
  refine ⟨fun z ↦ ?_, fun z z' ↦ ?_⟩
  · rw [optimalBeliefValue_eq_fixedPoint m hβ₀ hβ₁ hbound z]
    exact le_of_tendsto (heval z).abs (Filter.Eventually.of_forall fun n ↦ (hiter z n).1 ⟨z⟩)
  · rw [optimalBeliefValue_eq_fixedPoint m hβ₀ hβ₁ hbound z,
      optimalBeliefValue_eq_fixedPoint m hβ₀ hβ₁ hbound z']
    exact le_of_tendsto ((heval z).sub (heval z')).abs
      (Filter.Eventually.of_forall fun n ↦ (hiter z n).2 z z')

/-- Bounded-Lipschitz regularity of the optimal belief value function $J_\beta^*$ under
$\rho_{BL}$-Lipschitz stage cost and $\alpha_z$-Lipschitz belief transition kernel $\eta$ with
$\alpha_z \beta < 1$. -/
theorem optimalBeliefValue_lipschitz_boundedLipschitzDist (m : POMDPModel X Y U)
    {β C αz Lc : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hαz₀ : 0 ≤ αz) (hαzβ : αz * β < 1)
    (hbound : ∀ x u, |m.cost x u| ≤ C) (hLc : 0 ≤ Lc)
    (hcost_bl : ∀ z z' u, |beliefCost m z u - beliefCost m z' u| ≤ Lc * boundedLipschitzDist z z')
    (hαz : ∀ z z' u,
      boundedLipschitzDist (beliefTransitionMeasure m z u) (beliefTransitionMeasure m z' u) ≤
        αz * boundedLipschitzDist z z') :
    ∀ z z' : BeliefSpace X,
      |optimalBeliefValue m β C z - optimalBeliefValue m β C z'| ≤
        ((Lc + αz * β * (C / (1 - β))) / (1 - αz * β)) * boundedLipschitzDist z z' :=
  (optimalBeliefValue_bound_and_lip m hβ₀ hβ₁ hαz₀ hαzβ hbound hLc hcost_bl hαz).2

end BeliefValueRegularity

/-! ### Finite-Window Belief Grid and Nearest Quantizer -/

section BeliefQuantizer

/-- Finite belief grid $\mathcal{Z}_N = \{\psi(z^*, I^N) : I^N \in \mathbb{Y}^{N+1} \times
\mathbb{U}^N\}$ generated by the fixed reference predictor $z^*$. -/
noncomputable def finiteWindowBeliefGrid {X Y U : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace U] (m : POMDPModel X Y U) [Fintype Y] [MeasurableSingletonClass Y]
    [Fintype U] (zStar : BeliefSpace X) (N : ℕ) : Finset (BeliefSpace X) := by
  classical
  exact Finset.univ.image (fun I : InfoWindow Y U N ↦ windowBelief m zStar I)

/-- Membership characterization for `finiteWindowBeliefGrid`. -/
@[simp]
lemma mem_finiteWindowBeliefGrid {X Y U : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace U] (m : POMDPModel X Y U) [Fintype Y] [MeasurableSingletonClass Y]
    [Fintype U] (zStar : BeliefSpace X) (N : ℕ) {w : BeliefSpace X} :
    w ∈ finiteWindowBeliefGrid m zStar N ↔ ∃ I : InfoWindow Y U N, windowBelief m zStar I = w := by
  classical
  unfold finiteWindowBeliefGrid
  simp

/-- For `N = 0`, `finiteWindowBeliefGrid` is nonempty whenever `Y` is nonempty. -/
lemma finiteWindowBeliefGrid_zero_nonempty {X Y U : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace U] (m : POMDPModel X Y U) [Fintype Y]
    [MeasurableSingletonClass Y] [Fintype U] [Nonempty Y] (zStar : BeliefSpace X) :
    (finiteWindowBeliefGrid m zStar 0).Nonempty := by
  classical
  exact Finset.Nonempty.image
    ⟨((fun _ ↦ Classical.arbitrary Y, Fin.elim0) : InfoWindow Y U 0), Finset.mem_univ _⟩ _

/-- For arbitrary horizon `N`, `finiteWindowBeliefGrid` is nonempty whenever `Y` and `U` are
nonempty. -/
lemma finiteWindowBeliefGrid_nonempty {X Y U : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace U] (m : POMDPModel X Y U) [Fintype Y] [MeasurableSingletonClass Y]
    [Fintype U] [Nonempty Y] [Nonempty U] (zStar : BeliefSpace X) (N : ℕ) :
    (finiteWindowBeliefGrid m zStar N).Nonempty := by
  classical
  exact Finset.Nonempty.image
    ⟨((fun _ ↦ Classical.arbitrary Y, fun _ ↦ Classical.arbitrary U) : InfoWindow Y U N),
      Finset.mem_univ _⟩ _

/-- Subtype nonemptiness from finset nonemptiness. -/
lemma nonempty_subtype_of_finset_nonempty {α : Type*} {s : Finset α} (hs : s.Nonempty) :
    Nonempty {x // x ∈ s} := ⟨⟨hs.choose, hs.choose_spec⟩⟩

/-- Nearest-neighbor quantizer on $\mathcal{P}(\mathbb{X})$ mapping $z$ to a minimizer of
$\rho_{BL}(z, w)$ over $w \in Z_N$. -/
noncomputable def nearestBeliefQuantizer {X : Type*} [MeasurableSpace X] [PseudoMetricSpace X]
    (Z_N : Finset (BeliefSpace X)) (hZ : Z_N.Nonempty) (z : BeliefSpace X) : BeliefSpace X :=
  Classical.choose (Z_N.exists_min_image (fun w ↦ boundedLipschitzDist z w) hZ)

/-- The image of `nearestBeliefQuantizer` always belongs to `Z_N`. -/
lemma nearestBeliefQuantizer_mem {X : Type*} [MeasurableSpace X] [PseudoMetricSpace X]
    (Z_N : Finset (BeliefSpace X)) (hZ : Z_N.Nonempty) (z : BeliefSpace X) :
    nearestBeliefQuantizer Z_N hZ z ∈ Z_N := by
  unfold nearestBeliefQuantizer
  exact (Classical.choose_spec (Z_N.exists_min_image (fun w ↦ boundedLipschitzDist z w) hZ)).1

/-- Optimality property of `nearestBeliefQuantizer`: no grid point in `Z_N` is closer to `z` in
the bounded-Lipschitz metric. -/
lemma boundedLipschitzDist_nearestBeliefQuantizer_le {X : Type*} [MeasurableSpace X]
    [PseudoMetricSpace X] (Z_N : Finset (BeliefSpace X)) (hZ : Z_N.Nonempty)
    (z : BeliefSpace X) {w : BeliefSpace X} (hw : w ∈ Z_N) :
    boundedLipschitzDist z (nearestBeliefQuantizer Z_N hZ z) ≤ boundedLipschitzDist z w := by
  unfold nearestBeliefQuantizer
  exact (Classical.choose_spec (Z_N.exists_min_image (fun w ↦ boundedLipschitzDist z w) hZ)).2 w hw

end BeliefQuantizer

/-! ### Quantized Finite Belief MDP and Belief Policy Evaluation -/

section QuantizedMDP

variable {X Y U : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U]
variable [Fintype Y] [MeasurableSingletonClass Y] [Fintype U] [Nonempty U]

/-- Bellman optimality operator $T^N$ on the finite quantized belief space `Z_N`. -/
noncomputable def quantizedGridBellmanOp (m : POMDPModel X Y U) (Z_N : Finset (BeliefSpace X))
    (q : BeliefSpace X → BeliefSpace X) (hq : ∀ z, q z ∈ Z_N) (β : ℝ)
    (V : {w : BeliefSpace X // w ∈ Z_N} → ℝ) (w : {w : BeliefSpace X // w ∈ Z_N}) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun u ↦
    beliefCost m w.val u +
      β * ∑ y' : Y, V ⟨q (bayesFilter m w.val u y'), hq _⟩ * obsProb m w.val u y'

/-- Contraction property of `quantizedGridBellmanOp` with Lipschitz constant $\beta \in [0, 1)$. -/
theorem contractingWith_quantizedGridBellmanOp (m : POMDPModel X Y U)
    (Z_N : Finset (BeliefSpace X)) (q : BeliefSpace X → BeliefSpace X)
    (hq : ∀ z, q z ∈ Z_N) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) :
    ContractingWith ⟨β, hβ₀⟩ (quantizedGridBellmanOp m Z_N q hq β) := by
  refine ⟨hβ₁, LipschitzWith.of_dist_le_mul fun V W ↦ ?_⟩
  change dist (quantizedGridBellmanOp m Z_N q hq β V) (quantizedGridBellmanOp m Z_N q hq β W) ≤
    β * dist V W
  rw [dist_pi_le_iff (mul_nonneg hβ₀ dist_nonneg)]; intro w; rw [Real.dist_eq]
  refine (inf'_sub_inf'_le Finset.univ Finset.univ_nonempty _ _).trans
    (Finset.sup'_le Finset.univ_nonempty _ fun u _ ↦ ?_)
  rw [add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_nonneg hβ₀]
  refine mul_le_mul_of_nonneg_left (abs_sum_mul_obsProb_sub_le m w.val u _ _ fun y' ↦ ?_) hβ₀
  rw [← Real.dist_eq]; exact dist_le_pi_dist V W ⟨q (bayesFilter m w.val u y'), hq _⟩

/-- Optimal discounted value function $V^N : Z_N \to \mathbb{R}$ of the quantized finite belief
MDP, obtained as the unique Banach fixed point of `quantizedGridBellmanOp`. -/
noncomputable def quantizedGridOptimalValue (m : POMDPModel X Y U)
    (Z_N : Finset (BeliefSpace X)) (q : BeliefSpace X → BeliefSpace X)
    (β : ℝ) (w : {w : BeliefSpace X // w ∈ Z_N}) : ℝ := by
  classical
  exact if h : (0 ≤ β ∧ β < 1) ∧ ∀ z, q z ∈ Z_N then
    ContractingWith.fixedPoint (quantizedGridBellmanOp m Z_N q h.2 β)
      (contractingWith_quantizedGridBellmanOp m Z_N q h.2 h.1.1 h.1.2) w
  else 0

private lemma quantizedGridOptimalValue_eq_fixedPoint (m : POMDPModel X Y U)
    (Z_N : Finset (BeliefSpace X)) (q : BeliefSpace X → BeliefSpace X) (hq : ∀ z, q z ∈ Z_N)
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (w : {w : BeliefSpace X // w ∈ Z_N}) :
    quantizedGridOptimalValue m Z_N q β w =
      ContractingWith.fixedPoint (quantizedGridBellmanOp m Z_N q hq β)
        (contractingWith_quantizedGridBellmanOp m Z_N q hq hβ₀ hβ₁) w := by
  classical
  unfold quantizedGridOptimalValue
  split_ifs with hcond
  · rfl
  · exact False.elim (hcond ⟨⟨hβ₀, hβ₁⟩, hq⟩)

/-- Bellman optimality fixed-point equation for `quantizedGridOptimalValue`. -/
theorem quantizedGridOptimalValue_eq_inf (m : POMDPModel X Y U)
    (Z_N : Finset (BeliefSpace X)) (q : BeliefSpace X → BeliefSpace X) (hq : ∀ z, q z ∈ Z_N)
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (w : {w : BeliefSpace X // w ∈ Z_N}) :
    quantizedGridOptimalValue m Z_N q β w =
      Finset.univ.inf' Finset.univ_nonempty fun u ↦
        beliefCost m w.val u + β * ∑ y' : Y,
          quantizedGridOptimalValue m Z_N q β ⟨q (bayesFilter m w.val u y'), hq _⟩ *
            obsProb m w.val u y' := by
  have hfp := ContractingWith.fixedPoint_isFixedPt
    (contractingWith_quantizedGridBellmanOp m Z_N q hq hβ₀ hβ₁)
  have hval := quantizedGridOptimalValue_eq_fixedPoint m Z_N q hq hβ₀ hβ₁
  rw [hval w]; conv_lhs => rw [← hfp]
  simp only [quantizedGridBellmanOp, hval]

/-- Quantized belief-MDP value function $J_\beta^N(z) := V^N(q(z))$ extended to
$\mathcal{P}(\mathbb{X})$. -/
noncomputable def quantizedOptimalValue (m : POMDPModel X Y U) (Z_N : Finset (BeliefSpace X))
    (q : BeliefSpace X → BeliefSpace X) (β : ℝ) (z : BeliefSpace X) : ℝ := by
  classical
  exact if hq : ∀ z', q z' ∈ Z_N then quantizedGridOptimalValue m Z_N q β ⟨q z, hq z⟩ else 0

/-- Evaluation of `quantizedOptimalValue` when `q` maps into `Z_N`. -/
lemma quantizedOptimalValue_eq (m : POMDPModel X Y U) (Z_N : Finset (BeliefSpace X))
    (q : BeliefSpace X → BeliefSpace X) (hq : ∀ z', q z' ∈ Z_N) (β : ℝ) (z : BeliefSpace X) :
    quantizedOptimalValue m Z_N q β z = quantizedGridOptimalValue m Z_N q β ⟨q z, hq z⟩ := by
  classical
  unfold quantizedOptimalValue; split_ifs; rfl

/-- Optimal stationary greedy policy $\varphi^N : Z_N \to \mathbb{U}$ on the quantized finite
belief grid. -/
noncomputable def quantizedGridOptimalPolicy (m : POMDPModel X Y U)
    (Z_N : Finset (BeliefSpace X)) (q : BeliefSpace X → BeliefSpace X)
    (β : ℝ) (w : {w : BeliefSpace X // w ∈ Z_N}) : U := by
  classical
  exact if hq : ∀ z', q z' ∈ Z_N then
    Classical.choose (Finset.exists_min_image Finset.univ (fun u : U ↦
      beliefCost m w.val u + β * ∑ y' : Y,
        quantizedGridOptimalValue m Z_N q β ⟨q (bayesFilter m w.val u y'), hq _⟩ *
          obsProb m w.val u y') Finset.univ_nonempty)
  else Classical.arbitrary U

/-- Bellman attainment by the greedy policy `quantizedGridOptimalPolicy` on `Z_N`. -/
theorem quantizedGridOptimalValue_eq_policy (m : POMDPModel X Y U)
    (Z_N : Finset (BeliefSpace X)) (q : BeliefSpace X → BeliefSpace X) (hq : ∀ z', q z' ∈ Z_N)
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (w : {w : BeliefSpace X // w ∈ Z_N}) :
    quantizedGridOptimalValue m Z_N q β w =
      let uN := quantizedGridOptimalPolicy m Z_N q β w
      beliefCost m w.val uN + β * ∑ y' : Y,
        quantizedGridOptimalValue m Z_N q β ⟨q (bayesFilter m w.val uN y'), hq _⟩ *
          obsProb m w.val uN y' := by
  classical
  let obj : U → ℝ := fun u ↦ beliefCost m w.val u + β * ∑ y' : Y,
    quantizedGridOptimalValue m Z_N q β ⟨q (bayesFilter m w.val u y'), hq _⟩ *
      obsProb m w.val u y'
  have hpol : quantizedGridOptimalPolicy m Z_N q β w =
      Classical.choose (Finset.exists_min_image Finset.univ obj Finset.univ_nonempty) := by
    unfold quantizedGridOptimalPolicy; split_ifs; rfl
  have hspec :=
    (Classical.choose_spec (Finset.exists_min_image Finset.univ obj Finset.univ_nonempty)).2
  rw [quantizedGridOptimalValue_eq_inf m Z_N q hq hβ₀ hβ₁ w]; dsimp only; rw [hpol]
  exact le_antisymm (Finset.inf'_le obj (Finset.mem_univ _))
    (Finset.le_inf' Finset.univ_nonempty obj fun u hu ↦ hspec u hu)

/-- Quantized stationary belief policy $\gamma_N(z) := \varphi^N(q(z))$ on
$\mathcal{P}(\mathbb{X})$. -/
noncomputable def quantizedOptimalPolicy (m : POMDPModel X Y U) (Z_N : Finset (BeliefSpace X))
    (q : BeliefSpace X → BeliefSpace X) (β : ℝ) (z : BeliefSpace X) : U := by
  classical
  exact if hq : ∀ z', q z' ∈ Z_N then quantizedGridOptimalPolicy m Z_N q β ⟨q z, hq z⟩
  else Classical.arbitrary U

/-- Evaluation of `quantizedOptimalPolicy` when `q` maps into `Z_N`. -/
lemma quantizedOptimalPolicy_eq (m : POMDPModel X Y U) (Z_N : Finset (BeliefSpace X))
    (q : BeliefSpace X → BeliefSpace X) (hq : ∀ z', q z' ∈ Z_N) (β : ℝ) (z : BeliefSpace X) :
    quantizedOptimalPolicy m Z_N q β z = quantizedGridOptimalPolicy m Z_N q β ⟨q z, hq z⟩ := by
  classical
  unfold quantizedOptimalPolicy; split_ifs; rfl

omit [Fintype U] [Nonempty U] in
/-- Linear policy-evaluation Bellman operator on `DiscreteBelief X →ᵇ ℝ` induced by a stationary
belief policy $\gamma : \mathcal{P}(\mathbb{X}) \to \mathbb{U}$. -/
noncomputable def beliefPolicyBoundedOp (m : POMDPModel X Y U) {β C : ℝ}
    (hbound : ∀ x u, |m.cost x u| ≤ C) (γ : BeliefSpace X → U)
    (V : DiscreteBelief X →ᵇ ℝ) : DiscreteBelief X →ᵇ ℝ where
  toFun z := beliefCost m z.val (γ z.val) +
    β * ∑ y' : Y, V ⟨bayesFilter m z.val (γ z.val) y'⟩ * obsProb m z.val (γ z.val) y'
  continuous_toFun := continuous_of_discreteTopology
  map_bounded' := by
    refine ⟨2 * (max C 0 + |β| * ‖V‖), fun z₁ z₂ ↦ ?_⟩
    have hsingle : ∀ z : DiscreteBelief X, |beliefCost m z.val (γ z.val) + β * ∑ y' : Y,
        V ⟨bayesFilter m z.val (γ z.val) y'⟩ * obsProb m z.val (γ z.val) y'| ≤
        max C 0 + |β| * ‖V‖ := fun z ↦ by
      have hsum := abs_sum_mul_obsProb_le m z.val (γ z.val)
        (fun y' ↦ V ⟨bayesFilter m z.val (γ z.val) y'⟩) (fun y' ↦ V.norm_coe_le_norm _)
      refine (abs_add_le _ _).trans (add_le_add
        ((abs_beliefCost_le m z.val (γ z.val) fun x ↦ hbound x _).trans (le_max_left C 0)) ?_)
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hsum (abs_nonneg β)
    rw [Real.dist_eq]; exact (abs_sub _ _).trans (by linarith [hsingle z₁, hsingle z₂])

omit [Fintype U] [Nonempty U] in
/-- Pointwise evaluation of `beliefPolicyBoundedOp`. -/
@[simp]
lemma beliefPolicyBoundedOp_apply (m : POMDPModel X Y U) {β C : ℝ}
    (hbound : ∀ x u, |m.cost x u| ≤ C) (γ : BeliefSpace X → U)
    (V : DiscreteBelief X →ᵇ ℝ) (z : DiscreteBelief X) :
    beliefPolicyBoundedOp m (β := β) hbound γ V z = beliefCost m z.val (γ z.val) +
      β * ∑ y' : Y, V ⟨bayesFilter m z.val (γ z.val) y'⟩ * obsProb m z.val (γ z.val) y' := by
  unfold beliefPolicyBoundedOp; rfl

omit [Fintype U] [Nonempty U] in
/-- Contraction property of `beliefPolicyBoundedOp` with Lipschitz constant $\beta \in [0, 1)$. -/
theorem contractingWith_beliefPolicyBoundedOp (m : POMDPModel X Y U) {β C : ℝ}
    (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hbound : ∀ x u, |m.cost x u| ≤ C) (γ : BeliefSpace X → U) :
    ContractingWith ⟨β, hβ₀⟩ (beliefPolicyBoundedOp m (β := β) hbound γ) := by
  refine ⟨hβ₁, LipschitzWith.of_dist_le_mul fun V W ↦ ?_⟩
  change dist (beliefPolicyBoundedOp m hbound γ V) (beliefPolicyBoundedOp m hbound γ W) ≤
    β * dist V W
  rw [BoundedContinuousFunction.dist_le (mul_nonneg hβ₀ dist_nonneg)]; intro z
  rw [Real.dist_eq, beliefPolicyBoundedOp_apply, beliefPolicyBoundedOp_apply,
    add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_nonneg hβ₀]
  refine mul_le_mul_of_nonneg_left (abs_sum_mul_obsProb_sub_le m z.val (γ z.val) _ _
    fun y' ↦ ?_) hβ₀
  rw [← Real.dist_eq]; exact BoundedContinuousFunction.dist_coe_le_dist _

omit [Fintype U] [Nonempty U] in
/-- Infinite-horizon discounted cost $J_\beta(z, \gamma)$ incurred by a stationary belief policy
$\gamma : \mathcal{P}(\mathbb{X}) \to \mathbb{U}$. -/
noncomputable def beliefPolicyValue (m : POMDPModel X Y U)
    (γ : BeliefSpace X → U) (β C : ℝ) (z : BeliefSpace X) : ℝ := by
  classical
  exact if h : (0 ≤ β ∧ β < 1) ∧ ∀ x u, |m.cost x u| ≤ C then
    have : Nonempty (DiscreteBelief X) := ⟨⟨z⟩⟩
    (ContractingWith.fixedPoint (beliefPolicyBoundedOp m (β := β) h.2 γ)
      (contractingWith_beliefPolicyBoundedOp m h.1.1 h.1.2 h.2 γ)) ⟨z⟩
  else 0

omit [Fintype U] [Nonempty U] in
private lemma beliefPolicyValue_eq_fixedPoint (m : POMDPModel X Y U) (γ : BeliefSpace X → U)
    {β C : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hbound : ∀ x u, |m.cost x u| ≤ C)
    (z : BeliefSpace X) :
    beliefPolicyValue m γ β C z =
      (ContractingWith.fixedPoint (beliefPolicyBoundedOp m (β := β) hbound γ)
        (contractingWith_beliefPolicyBoundedOp m hβ₀ hβ₁ hbound γ)) ⟨z⟩ := by
  classical
  have : Nonempty (DiscreteBelief X) := ⟨⟨z⟩⟩
  change (if h : (0 ≤ β ∧ β < 1) ∧ ∀ x u, |m.cost x u| ≤ C then
    (ContractingWith.fixedPoint (beliefPolicyBoundedOp m (β := β) h.2 γ)
      (contractingWith_beliefPolicyBoundedOp m h.1.1 h.1.2 h.2 γ)) ⟨z⟩ else 0) = _
  split_ifs with hcond
  · rfl
  · exact False.elim (hcond ⟨⟨hβ₀, hβ₁⟩, hbound⟩)

omit [Fintype U] [Nonempty U] in
/-- One-step policy-evaluation Bellman equation for `beliefPolicyValue`. -/
theorem beliefPolicyValue_eq (m : POMDPModel X Y U) (γ : BeliefSpace X → U) {β C : ℝ}
    (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hbound : ∀ x u, |m.cost x u| ≤ C) (z : BeliefSpace X) :
    beliefPolicyValue m γ β C z = beliefCost m z (γ z) + β * ∑ y' : Y,
      beliefPolicyValue m γ β C (bayesFilter m z (γ z) y') * obsProb m z (γ z) y' := by
  have : Nonempty (DiscreteBelief X) := ⟨⟨z⟩⟩
  have hfp := ContractingWith.fixedPoint_isFixedPt
    (contractingWith_beliefPolicyBoundedOp m hβ₀ hβ₁ hbound γ)
  have hval := beliefPolicyValue_eq_fixedPoint m γ hβ₀ hβ₁ hbound
  rw [hval z]; conv_lhs => rw [← hfp]
  simp only [beliefPolicyBoundedOp_apply, hval]

end QuantizedMDP

/-! ### Uniform Quantization Value and Policy-Loss Bounds (`Theorem L_uniform_thm`) -/

section UniformQuantizationBounds

variable {X Y U : Type*} [MeasurableSpace X] [PseudoMetricSpace X]
variable [MeasurableSpace Y] [Fintype Y] [MeasurableSingletonClass Y]
variable [MeasurableSpace U] [Fintype U] [Nonempty U]

/-- Grid-point value difference bound between $V^N(w)$ and $J_\beta^*(w)$ on $Z_N$. -/
theorem quantizedGridOptimalValue_sub_optimalBeliefValue_le (m : POMDPModel X Y U)
    (Z_N : Finset (BeliefSpace X)) (q : BeliefSpace X → BeliefSpace X) (hq_mem : ∀ z, q z ∈ Z_N)
    {β C αz Lc εN : ℝ} (hq_err : ∀ z, boundedLipschitzDist z (q z) ≤ εN) (hβ₀ : 0 ≤ β)
    (hβ₁ : β < 1) (hαz₀ : 0 ≤ αz) (hαzβ : αz * β < 1) (hbound : ∀ x u, |m.cost x u| ≤ C)
    (hLc : 0 ≤ Lc) (hcost_bl : ∀ z z' u,
      |beliefCost m z u - beliefCost m z' u| ≤ Lc * boundedLipschitzDist z z')
    (hαz : ∀ z z' u, boundedLipschitzDist (beliefTransitionMeasure m z u)
      (beliefTransitionMeasure m z' u) ≤ αz * boundedLipschitzDist z z')
    (w : {w : BeliefSpace X // w ∈ Z_N}) :
    |quantizedGridOptimalValue m Z_N q β w - optimalBeliefValue m β C w.val| ≤
      (β * ((Lc + αz * β * (C / (1 - β))) / (1 - αz * β)) / (1 - β)) * εN := by
  have : Nonempty X := nonempty_of_isProbabilityMeasure (w.val : Measure X)
  have h1β : 0 < 1 - β := sub_pos.mpr hβ₁
  set L_J : ℝ := (Lc + αz * β * (C / (1 - β))) / (1 - αz * β)
  have hLJ : 0 ≤ L_J := div_nonneg (add_nonneg hLc (mul_nonneg (mul_nonneg hαz₀ hβ₀)
    (div_nonneg ((abs_nonneg (m.cost (Classical.arbitrary X)
      (Classical.arbitrary U))).trans (hbound _ _)) h1β.le))) (sub_pos.mpr hαzβ).le
  have hlip := optimalBeliefValue_lipschitz_boundedLipschitzDist m hβ₀ hβ₁ hαz₀ hαzβ hbound
    hLc hcost_bl hαz
  have hne : (Finset.univ : Finset {w : BeliefSpace X // w ∈ Z_N}).Nonempty :=
    ⟨w, Finset.mem_univ w⟩
  let err : {w : BeliefSpace X // w ∈ Z_N} → ℝ :=
    fun w' ↦ |quantizedGridOptimalValue m Z_N q β w' - optimalBeliefValue m β C w'.val|
  set Δ : ℝ := Finset.univ.sup' hne err
  have hle_Δ : ∀ w', err w' ≤ Δ := fun w' ↦ Finset.le_sup' err (Finset.mem_univ w')
  have hΔ_le : Δ ≤ β * (Δ + L_J * εN) := by
    refine Finset.sup'_le hne _ fun w' _ ↦ ?_; dsimp only [err]
    rw [quantizedGridOptimalValue_eq_inf m Z_N q hq_mem hβ₀ hβ₁ w',
      optimalBeliefValue_eq_inf m hβ₀ hβ₁ hbound w'.val]
    refine (inf'_sub_inf'_le Finset.univ Finset.univ_nonempty _ _).trans
      (Finset.sup'_le Finset.univ_nonempty _ fun u _ ↦ ?_)
    rw [add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_nonneg hβ₀]
    refine mul_le_mul_of_nonneg_left (abs_sum_mul_obsProb_sub_le m w'.val u _ _ fun y' ↦ ?_) hβ₀
    set z' := bayesFilter m w'.val u y'
    exact (abs_sub_le _ (optimalBeliefValue m β C (q z')) _).trans (add_le_add
      (hle_Δ ⟨q z', hq_mem z'⟩) ((hlip (q z') z').trans (mul_le_mul_of_nonneg_left
        (by rw [boundedLipschitzDist_comm]; exact hq_err z') hLJ)))
  have hΔ : Δ ≤ (β * L_J * εN) / (1 - β) := (le_div_iff₀ h1β).mpr (by linarith)
  exact (hle_Δ w).trans (hΔ.trans_eq (by ring))

/-- **Theorem `L_uniform_thm`, part (i)**: uniform value-function approximation error
$|J_\beta^N(z) - J_\beta^*(z)| \le \frac{L_J}{1 - \beta} \varepsilon_N$ for the quantized belief
MDP under bounded-Lipschitz cost and kernel regularity. -/
theorem quantizedOptimalValue_diff_le (m : POMDPModel X Y U)
    (Z_N : Finset (BeliefSpace X)) (q : BeliefSpace X → BeliefSpace X) (hq_mem : ∀ z, q z ∈ Z_N)
    {β C αz Lc εN : ℝ} (hq_err : ∀ z, boundedLipschitzDist z (q z) ≤ εN) (hβ₀ : 0 ≤ β)
    (hβ₁ : β < 1) (hαz₀ : 0 ≤ αz) (hαzβ : αz * β < 1) (hbound : ∀ x u, |m.cost x u| ≤ C)
    (hLc : 0 ≤ Lc) (hcost_bl : ∀ z z' u,
      |beliefCost m z u - beliefCost m z' u| ≤ Lc * boundedLipschitzDist z z')
    (hαz : ∀ z z' u, boundedLipschitzDist (beliefTransitionMeasure m z u)
      (beliefTransitionMeasure m z' u) ≤ αz * boundedLipschitzDist z z')
    (z : BeliefSpace X) :
    |quantizedOptimalValue m Z_N q β z - optimalBeliefValue m β C z| ≤
      (((Lc + αz * β * (C / (1 - β))) / (1 - αz * β)) / (1 - β)) * εN := by
  have : Nonempty X := nonempty_of_isProbabilityMeasure (z : Measure X)
  have h1β : 0 < 1 - β := sub_pos.mpr hβ₁
  set L_J : ℝ := (Lc + αz * β * (C / (1 - β))) / (1 - αz * β)
  have hLJ : 0 ≤ L_J := div_nonneg (add_nonneg hLc (mul_nonneg (mul_nonneg hαz₀ hβ₀)
    (div_nonneg ((abs_nonneg (m.cost (Classical.arbitrary X)
      (Classical.arbitrary U))).trans (hbound _ _)) h1β.le))) (sub_pos.mpr hαzβ).le
  have hgrid : |quantizedGridOptimalValue m Z_N q β ⟨q z, hq_mem z⟩ -
      optimalBeliefValue m β C (q z)| ≤ (β * L_J / (1 - β)) * εN :=
    quantizedGridOptimalValue_sub_optimalBeliefValue_le m Z_N q hq_mem hq_err
      hβ₀ hβ₁ hαz₀ hαzβ hbound hLc hcost_bl hαz ⟨q z, hq_mem z⟩
  have hlip : |optimalBeliefValue m β C (q z) - optimalBeliefValue m β C z| ≤ L_J * εN :=
    (optimalBeliefValue_lipschitz_boundedLipschitzDist m hβ₀ hβ₁ hαz₀ hαzβ hbound
      hLc hcost_bl hαz (q z) z).trans
      (mul_le_mul_of_nonneg_left (by rw [boundedLipschitzDist_comm]; exact hq_err z) hLJ)
  rw [quantizedOptimalValue_eq m Z_N q hq_mem β z]
  refine (abs_sub_le _ (optimalBeliefValue m β C (q z)) _).trans
    ((add_le_add hgrid hlip).trans_eq ?_)
  field_simp [h1β.ne']; ring

/-- **Theorem `L_uniform_thm`, part (ii)**: uniform policy-loss bound
$|J_\beta(z, \gamma_N) - J_\beta^*(z)| \le \frac{2 L_J}{(1 - \beta)^2} \varepsilon_N$ for the
quantized optimal policy $\gamma_N(z) = \varphi^N(q(z))$. -/
theorem quantizedPolicy_loss_le (m : POMDPModel X Y U)
    (Z_N : Finset (BeliefSpace X)) (q : BeliefSpace X → BeliefSpace X) (hq_mem : ∀ z, q z ∈ Z_N)
    {β C αz Lc εN : ℝ} (hq_err : ∀ z, boundedLipschitzDist z (q z) ≤ εN) (hβ₀ : 0 ≤ β)
    (hβ₁ : β < 1) (hαz₀ : 0 ≤ αz) (hαzβ : αz * β < 1) (hbound : ∀ x u, |m.cost x u| ≤ C)
    (hLc : 0 ≤ Lc) (hcost_bl : ∀ z z' u,
      |beliefCost m z u - beliefCost m z' u| ≤ Lc * boundedLipschitzDist z z')
    (hαz : ∀ z z' u, boundedLipschitzDist (beliefTransitionMeasure m z u)
      (beliefTransitionMeasure m z' u) ≤ αz * boundedLipschitzDist z z')
    (z : BeliefSpace X) :
    |beliefPolicyValue m (quantizedOptimalPolicy m Z_N q β) β C z -
        optimalBeliefValue m β C z| ≤
      (2 * ((Lc + αz * β * (C / (1 - β))) / (1 - αz * β)) / (1 - β) ^ 2) * εN := by
  have : Nonempty X := nonempty_of_isProbabilityMeasure (z : Measure X)
  have h1β : 0 < 1 - β := sub_pos.mpr hβ₁
  have h1αzβ : 0 < 1 - αz * β := sub_pos.mpr hαzβ
  have hεN : 0 ≤ εN := (boundedLipschitzDist_nonneg z (q z)).trans (hq_err z)
  have hM : 0 ≤ C / (1 - β) := div_nonneg ((abs_nonneg (m.cost (Classical.arbitrary X)
    (Classical.arbitrary U))).trans (hbound _ _)) h1β.le
  set L_J : ℝ := (Lc + αz * β * (C / (1 - β))) / (1 - αz * β)
  have hLJ : 0 ≤ L_J := div_nonneg (add_nonneg hLc (mul_nonneg (mul_nonneg hαz₀ hβ₀) hM)) h1αzβ.le
  set γ := quantizedOptimalPolicy m Z_N q β
  have hc_pol := contractingWith_beliefPolicyBoundedOp m hβ₀ hβ₁ hbound γ
  set Tγ := beliefPolicyBoundedOp m (β := β) hbound γ
  set Jpol := ContractingWith.fixedPoint Tγ hc_pol
  set Jopt := ContractingWith.fixedPoint (beliefBellmanBoundedOp m (β := β) hbound)
    (contractingWith_beliefBellmanBoundedOp m hβ₀ hβ₁ hbound)
  have hpol_val := beliefPolicyValue_eq_fixedPoint m γ hβ₀ hβ₁ hbound
  have hopt_val := optimalBeliefValue_eq_fixedPoint m hβ₀ hβ₁ hbound
  obtain ⟨hopt_bound, hopt_lip⟩ :=
    optimalBeliefValue_bound_and_lip m hβ₀ hβ₁ hαz₀ hαzβ hbound hLc hcost_bl hαz
  have hval_diff := quantizedOptimalValue_diff_le m Z_N q hq_mem hq_err hβ₀ hβ₁ hαz₀ hαzβ
    hbound hLc hcost_bl hαz
  have hgreedy_dist : dist (Tγ Jopt) Jopt ≤ (2 * L_J / (1 - β)) * εN := by
    rw [BoundedContinuousFunction.dist_le
      (mul_nonneg (div_nonneg (mul_nonneg zero_le_two hLJ) h1β.le) hεN)]
    intro w; rw [Real.dist_eq, beliefPolicyBoundedOp_apply, ← hopt_val w.val]
    set uN := γ w.val
    have hq_pol : quantizedGridOptimalValue m Z_N q β ⟨q w.val, hq_mem w.val⟩ =
        beliefCost m (q w.val) uN + β * ∑ y' : Y,
          quantizedGridOptimalValue m Z_N q β ⟨q (bayesFilter m (q w.val) uN y'), hq_mem _⟩ *
            obsProb m (q w.val) uN y' := by
      simpa only [uN, γ, quantizedOptimalPolicy_eq m Z_N q hq_mem β w.val] using
        quantizedGridOptimalValue_eq_policy m Z_N q hq_mem hβ₀ hβ₁ ⟨q w.val, hq_mem w.val⟩
    have hstep_u : |(beliefCost m w.val uN + β * ∑ y' : Y, Jopt ⟨bayesFilter m w.val uN y'⟩ *
          obsProb m w.val uN y') - (beliefCost m (q w.val) uN + β * ∑ y' : Y,
          Jopt ⟨bayesFilter m (q w.val) uN y'⟩ * obsProb m (q w.val) uN y')| ≤ L_J * εN := by
      have hact := beliefActionStep_sub_le m hβ₀ hM hLJ hcost_bl hαz (fun w' ↦ Jopt ⟨w'⟩)
        (fun w' ↦ by rw [← hopt_val w']; exact hopt_bound w')
        (fun z₁ z₂ ↦ by rw [← hopt_val z₁, ← hopt_val z₂]; exact hopt_lip z₁ z₂) w.val (q w.val) uN
      have hcoeff : Lc + αz * β * (C / (1 - β) + L_J) = L_J := by
        dsimp only [L_J]; field_simp [h1αzβ.ne']; ring
      rw [hcoeff] at hact; exact hact.trans (mul_le_mul_of_nonneg_left (hq_err w.val) hLJ)
    have hstep_next : |(beliefCost m (q w.val) uN + β * ∑ y' : Y,
          Jopt ⟨bayesFilter m (q w.val) uN y'⟩ * obsProb m (q w.val) uN y') -
        quantizedGridOptimalValue m Z_N q β ⟨q w.val, hq_mem w.val⟩| ≤
          (β * L_J / (1 - β)) * εN := by
      rw [hq_pol, add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_nonneg hβ₀,
        show (β * L_J / (1 - β)) * εN = β * ((L_J / (1 - β)) * εN) by ring]
      refine mul_le_mul_of_nonneg_left (abs_sum_mul_obsProb_sub_le m (q w.val) uN _ _ fun y' ↦ ?_)
        hβ₀
      rw [← hopt_val _, abs_sub_comm, ← quantizedOptimalValue_eq m Z_N q hq_mem β]
      exact hval_diff _
    have hstep_opt : |quantizedGridOptimalValue m Z_N q β ⟨q w.val, hq_mem w.val⟩ -
        optimalBeliefValue m β C w.val| ≤ (L_J / (1 - β)) * εN := by
      rw [← quantizedOptimalValue_eq m Z_N q hq_mem β w.val]; exact hval_diff w.val
    refine ((abs_sub_le _ (quantizedGridOptimalValue m Z_N q β ⟨q w.val, hq_mem w.val⟩) _).trans
      (add_le_add ((abs_sub_le _ _ _).trans (add_le_add hstep_u hstep_next)) hstep_opt)).trans_eq
      (by field_simp [h1β.ne']; ring)
  have hdist_le : dist Jpol Jopt ≤ β * dist Jpol Jopt + (2 * L_J / (1 - β)) * εN :=
    calc dist Jpol Jopt = dist (Tγ Jpol) Jopt := by rw [ContractingWith.fixedPoint_isFixedPt hc_pol]
      _ ≤ dist (Tγ Jpol) (Tγ Jopt) + dist (Tγ Jopt) Jopt := dist_triangle _ _ _
      _ ≤ β * dist Jpol Jopt + (2 * L_J / (1 - β)) * εN :=
            add_le_add (hc_pol.2.dist_le_mul Jpol Jopt) hgreedy_dist
  have h2 : dist Jpol Jopt ≤ ((2 * L_J / (1 - β)) * εN) / (1 - β) :=
    (le_div_iff₀ h1β).mpr (by linarith)
  have hglobal : dist Jpol Jopt ≤ (2 * L_J / (1 - β) ^ 2) * εN :=
    h2.trans_eq (by field_simp [h1β.ne'])
  rw [hpol_val z, hopt_val z, ← Real.dist_eq]
  exact (BoundedContinuousFunction.dist_coe_le_dist ⟨z⟩).trans hglobal

private lemma uniform_lj_bound {β C C_BL αz Lc : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (hαz₀ : 0 ≤ αz) (hαzβ : αz * β < 1) (hC_le : C ≤ C_BL) (hLc_le : Lc ≤ C_BL) :
    (Lc + αz * β * (C / (1 - β))) / (1 - αz * β) ≤
      (((αz - 1) * β + 1) / ((1 - β) * (1 - αz * β))) * C_BL := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ₁
  have h1αzβ : 0 < 1 - αz * β := sub_pos.mpr hαzβ
  refine (div_le_div_of_nonneg_right (add_le_add hLc_le (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right hC_le h1β.le) (mul_nonneg hαz₀ hβ₀))) h1αzβ.le).trans_eq ?_
  field_simp [h1β.ne', h1αzβ.ne']; ring

/-- Uniform bounded-Lipschitz corollary of `quantizedOptimalValue_diff_le` with `C_BL = max C Lc`,
matching Kara & Yüksel (2022) Theorem 17(i). -/
theorem quantizedOptimalValue_diff_le_uniform (m : POMDPModel X Y U)
    (Z_N : Finset (BeliefSpace X)) (q : BeliefSpace X → BeliefSpace X) (hq_mem : ∀ z, q z ∈ Z_N)
    {β C αz Lc εN : ℝ} (hq_err : ∀ z, boundedLipschitzDist z (q z) ≤ εN) (hβ₀ : 0 ≤ β)
    (hβ₁ : β < 1) (hαz₀ : 0 ≤ αz) (hαzβ : αz * β < 1) (hbound : ∀ x u, |m.cost x u| ≤ C)
    (hLc : 0 ≤ Lc) (hcost_bl : ∀ z z' u,
      |beliefCost m z u - beliefCost m z' u| ≤ Lc * boundedLipschitzDist z z')
    (hαz : ∀ z z' u,
      boundedLipschitzDist (beliefTransitionMeasure m z u) (beliefTransitionMeasure m z' u) ≤
        αz * boundedLipschitzDist z z')
    (z : BeliefSpace X) :
    |quantizedOptimalValue m Z_N q β z - optimalBeliefValue m β C z| ≤
      (((αz - 1) * β + 1) / ((1 - β) ^ 2 * (1 - αz * β))) * max C Lc * εN := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ₁
  have h1αzβ : 0 < 1 - αz * β := sub_pos.mpr hαzβ
  have hle : ((Lc + αz * β * (C / (1 - β))) / (1 - αz * β)) / (1 - β) ≤
      (((αz - 1) * β + 1) / ((1 - β) ^ 2 * (1 - αz * β))) * max C Lc :=
    (div_le_div_of_nonneg_right
      (uniform_lj_bound hβ₀ hβ₁ hαz₀ hαzβ (le_max_left C Lc) (le_max_right C Lc))
      h1β.le).trans_eq (by field_simp [h1β.ne', h1αzβ.ne'])
  exact (quantizedOptimalValue_diff_le m Z_N q hq_mem hq_err hβ₀ hβ₁ hαz₀ hαzβ
    hbound hLc hcost_bl hαz z).trans (mul_le_mul_of_nonneg_right hle
      ((boundedLipschitzDist_nonneg z (q z)).trans (hq_err z)))

/-- Uniform bounded-Lipschitz corollary of `quantizedPolicy_loss_le` with `C_BL = max C Lc`,
matching Kara & Yüksel (2022) Theorem 17(ii). -/
theorem quantizedPolicy_loss_le_uniform (m : POMDPModel X Y U)
    (Z_N : Finset (BeliefSpace X)) (q : BeliefSpace X → BeliefSpace X) (hq_mem : ∀ z, q z ∈ Z_N)
    {β C αz Lc εN : ℝ} (hq_err : ∀ z, boundedLipschitzDist z (q z) ≤ εN) (hβ₀ : 0 ≤ β)
    (hβ₁ : β < 1) (hαz₀ : 0 ≤ αz) (hαzβ : αz * β < 1) (hbound : ∀ x u, |m.cost x u| ≤ C)
    (hLc : 0 ≤ Lc) (hcost_bl : ∀ z z' u,
      |beliefCost m z u - beliefCost m z' u| ≤ Lc * boundedLipschitzDist z z')
    (hαz : ∀ z z' u,
      boundedLipschitzDist (beliefTransitionMeasure m z u) (beliefTransitionMeasure m z' u) ≤
        αz * boundedLipschitzDist z z')
    (z : BeliefSpace X) :
    |beliefPolicyValue m (quantizedOptimalPolicy m Z_N q β) β C z -
        optimalBeliefValue m β C z| ≤
      (2 * (1 + (αz - 1) * β) / ((1 - β) ^ 3 * (1 - αz * β))) * max C Lc * εN := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ₁
  have h1αzβ : 0 < 1 - αz * β := sub_pos.mpr hαzβ
  have hle : 2 * ((Lc + αz * β * (C / (1 - β))) / (1 - αz * β)) / (1 - β) ^ 2 ≤
      (2 * (1 + (αz - 1) * β) / ((1 - β) ^ 3 * (1 - αz * β))) * max C Lc :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (uniform_lj_bound hβ₀ hβ₁ hαz₀ hαzβ (le_max_left C Lc) (le_max_right C Lc)) zero_le_two)
      (pow_nonneg h1β.le 2)).trans_eq (by field_simp [h1β.ne', h1αzβ.ne']; ring)
  exact (quantizedPolicy_loss_le m Z_N q hq_mem hq_err hβ₀ hβ₁ hαz₀ hαzβ
    hbound hLc hcost_bl hαz z).trans (mul_le_mul_of_nonneg_right hle
      ((boundedLipschitzDist_nonneg z (q z)).trans (hq_err z)))

end UniformQuantizationBounds

end Papers.arxiv_2409_04351
