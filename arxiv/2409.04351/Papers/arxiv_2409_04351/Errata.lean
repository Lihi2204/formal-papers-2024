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

public import Papers.arxiv_2409_04351.HilbertContraction
public import Papers.arxiv_2409_04351.QuantizedBelief
public import Papers.arxiv_2409_04351.WassersteinContraction

import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein

/-!
# Compiled-Source Discrepancy Counterexamples

Constructs genuine-carrier counterexamples proving the mathematical falsity of every compiled-source
erratum identified in `Refined_Window_L.tex` (`arXiv:2409.04351v1`):

1. `erratum_corl_half_diam_counterexample` (`Corollary Corl`, `L938–943`): $D/2$ instead of $D$
   fails at $N = 0$ ($W_1(\delta_0, \delta_1) = 1 > 1/2$).
2. `erratum_j_diff_cor_counterexample` (`Corollary of Theorem J_diff`, `L944–950`): missing
   $(1 - \beta)^{-2}$ and $D/2$ instead of $D$ fails at $N = 0$, $\beta = 1/2$ ($2 > 1$).
3. `erratum_corollary_j_diff_counterexample` (`Corollary Corollary_j_diff`, `L951–958`): missing
   $(1 - \beta)^{-2}$ and $D/2$ instead of $D$ fails at $N = 0$, $\beta = 1/2$ ($2 > 5/4$).
4. `erratum_h_tv_unnormalized_counterexample` (`Lemma h-TV`, `L1003–1015`):
   $\|\mu - \nu\|_{TV} \le \frac{2}{\log 3} h(\mu, \nu)$ fails for unnormalized finite measures
   ($\mu = \delta_{\mathrm{true}}, \nu = 2\delta_{\mathrm{true}} \implies h(\mu, \nu) = 0$ while
   $\|\mu - \nu\|_{TV} = 1$).
5. `erratum_mixing_kernel_eps_zero_counterexample` (`Assumption mixing_kernel_con`, `L1034–1040`):
   omitting $0 < \varepsilon$ allows $\varepsilon = 0$, yielding $r_u = 1$ (no strict contraction).
6. `erratum_l_uniform_thm_sup_counterexample` (`Theorem L_uniform_thm`, `L1125–1141`): taking
   $\sup_{z \in \mathcal{P}(\mathbb{X})}$ against $\bar{L}_{TV}^N$ alone fails at $N = 1$ on
   `binaryResetPomdp` ($\|P^z(X_1 \in \cdot \mid I^1) - P^{z^*}(X_1 \in \cdot \mid I^1)\|_{TV} = 0$
   for all $z, z^*, I^1$, while $|J_\beta^1(\delta_1) - J_\beta^*(\delta_1)| = 1 > 0$).
7. `erratum_ex1_missing_discount_factor_counterexample` (`Example ex1`, `L1198–1202`): dropping
   $(1 - \beta)^{-2}$ underestimates the value error ($8 > 3/2$ at $N = 0$, $\beta = 1/2$).
8. `erratum_conte_formula_counterexample` (`Example ContE`, `L1231–1235`): dropping
   $2(1 - \beta)^{-2}$ and writing $1 + (p - 1)\beta$ instead of $(1 - \beta) + \alpha \beta p$
   underestimates the error ($8 > 3/2$ at $p = 2, \beta = 1/2, \alpha = 1/2, N = 0$).
9. `erratum_ex3_contraction_rate_counterexample` (`Example ex3`, `L1269–1274`):
   $\sup_{u \in \{0, 1\}} \frac{1 - \varepsilon_u^2 \varepsilon}{1 + \varepsilon_u^2 \varepsilon}$
   with $\varepsilon_0 = \sqrt{1/3}$ and $\varepsilon_1 = 1/2$ equals
   $(4 - \varepsilon)/(4 + \varepsilon)$, not $(3 - \varepsilon)/(3 + \varepsilon)$
   ($15/17 > 11/13$ at $\varepsilon = 1/4$).
10. `erratum_machine_repair_half_factor_counterexample` (`Section 8.2`, `L1441`, `L1452`, `L1462`):
    dropping factor $2$ in $L^N \le \frac{1}{2}(\alpha(1-\varepsilon))^N$ fails at $N = 0$ when
    $\kappa = 3/10, \theta = 7/10$ ($W_1(\delta_1, z^*) = 7/10 > 1/2$).
11. `erratum_j_diff_conditional_counterexample` (`Theorem J_diff`, `L624`, and
    `Theorem J_diff_policy`, `L737`): conditioning on $I_0^N$ in the left-hand side fails on
    positive-probability windows (`P^{z_0}(Y_0 = 1) = 1/10 > 0`) under `binaryResetObsPomdp` at
    $N = 0, \beta = 1/10$, where the value error $1019/1800 > 2/9$ and policy loss
    $91/90 > 4/9$ both exceed the unconditional series bounds.

## Source correspondence

Labels refer to `Refined_Window_L.tex` (`arXiv:2409.04351v1`):
- `L620–629`, `L732–738`, `L938–958`, `L1003–1015`, `L1034–1040`, `L1125–1141`, `L1198–1202`,
  `L1231–1235`, `L1269–1274`, `L1441`, `L1452`, `L1462`.

## Formalization notes

All 11 items above are formally disproved as stated in `arXiv:2409.04351v1`; their repaired or
unconditional versions are proved in `WassersteinSeries.lean`, `WassersteinContraction.lean`,
`HilbertContraction.lean`, `QuantizedBelief.lean`, `Examples.lean`, `MachineRepair.lean`, and
`Learning.lean`, and summarized in `Papers/arxiv_2409_04351/README.md`.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology BigOperators

namespace Papers.arxiv_2409_04351

section CounterexampleCarrier

/-- Two-point state space `{0, 1}` equipped with the discrete metric (`d(x, y) = 1` for `x ≠ y`,
`0` for `x = y`), so that `stateDiam BinaryState = 1`. -/
@[ext]
structure BinaryState where
  /-- Underlying element of `Fin 2`. -/
  val : Fin 2
  deriving DecidableEq

instance : Fintype BinaryState :=
  Fintype.ofEquiv (Fin 2) ⟨BinaryState.mk, BinaryState.val, fun _ ↦ rfl, fun _ ↦ rfl⟩

instance : Nonempty BinaryState := ⟨⟨0⟩⟩

instance : MeasurableSpace BinaryState := ⊤

instance : MeasurableSingletonClass BinaryState := ⟨fun _ ↦ trivial⟩

noncomputable instance : MetricSpace BinaryState where
  dist x y := if x = y then 0 else 1
  dist_self x := by simp
  dist_comm x y := by
    by_cases h : x = y
    · subst h; simp
    · have h' : y ≠ x := Ne.symm h
      simp [h, h']
  dist_triangle x y z := by
    by_cases hxy : x = y <;> by_cases hyz : y = z <;> by_cases hxz : x = z <;>
      simp_all
  edist x y := if x = y then 0 else 1
  edist_dist x y := by
    by_cases h : x = y <;> simp [h]
  eq_of_dist_eq_zero {x y} h := by
    by_contra hne
    simp [hne] at h

instance : CompactSpace BinaryState := Finite.compactSpace

/-- Dirac belief measure $\delta_x \in \mathcal{P}(\text{BinaryState})$. -/
noncomputable def diracBelief (x : BinaryState) : BeliefSpace BinaryState :=
  ⟨Measure.dirac x, inferInstance⟩

/-- Uninformative observation channel $Q(\cdot \mid x) = \delta_0$. -/
noncomputable def uninformativeObsKernel : Kernel BinaryState (Fin 2) :=
  Kernel.const BinaryState (Measure.dirac 0)

instance : IsMarkovKernel uninformativeObsKernel := by
  unfold uninformativeObsKernel
  infer_instance

/-- Uniform binary observation channel $Q(\cdot \mid x) = \frac{1}{2}\delta_0 +
\frac{1}{2}\delta_1$. -/
noncomputable def uniformBinaryObsKernel : Kernel BinaryState (Fin 2) :=
  Kernel.const BinaryState
    ((1 / 2 : ℝ≥0) • Measure.dirac 0 + (1 / 2 : ℝ≥0) • Measure.dirac 1)

instance : IsMarkovKernel uniformBinaryObsKernel := by
  refine ⟨fun _ ↦ ⟨?_⟩⟩
  simp only [uniformBinaryObsKernel, Kernel.const_apply, add_apply, smul_apply,
    Measure.dirac_apply_of_mem (mem_univ _), ENNReal.smul_def, smul_eq_mul, mul_one]
  norm_cast
  norm_num

/-- Identity-transition POMDP on `BinaryState` with uninformative observation channel and
state-indicator stage cost `c(x, u) = x.val` (`0` at state `0`, `1` at state `1`). -/
noncomputable def binaryStateCostPomdp : POMDPModel BinaryState (Fin 2) (Fin 2) where
  transKernel :=
    { toFun := fun p ↦ Measure.dirac p.1
      measurable' := Measure.measurable_dirac.comp measurable_fst }
  isMarkovKernel_trans := ⟨fun _ ↦ Measure.dirac.isProbabilityMeasure⟩
  obsKernel := uninformativeObsKernel
  isMarkovKernel_obs := inferInstance
  cost x _ := (x.val.val : ℝ)
  measurable_cost := measurable_of_finite _

/-- Identity-transition POMDP on `BinaryState` with uninformative observation channel and
action-mismatch stage cost `c(x, u) = 1_{x ≠ u}`. -/
noncomputable def binaryMismatchCostPomdp : POMDPModel BinaryState (Fin 2) (Fin 2) where
  transKernel :=
    { toFun := fun p ↦ Measure.dirac p.1
      measurable' := Measure.measurable_dirac.comp measurable_fst }
  isMarkovKernel_trans := ⟨fun _ ↦ Measure.dirac.isProbabilityMeasure⟩
  obsKernel := uninformativeObsKernel
  isMarkovKernel_obs := inferInstance
  cost x u := if x.val = u then 0 else 1
  measurable_cost := measurable_of_finite _

/-- `MainAssumption` witness for `binaryStateCostPomdp`. -/
noncomputable def mainAssumption_binaryStateCost : MainAssumption binaryStateCostPomdp where
  alpha := 2
  trans_tv_lipschitz x x' u := by
    by_cases hxx : x = x'
    · subst hxx; simp
    · have hd : dist x x' = 1 := by
        change (if x = x' then (0 : ℝ) else 1) = 1
        simp [hxx]
      rw [hd]
      calc
        tvDist (actionKernel binaryStateCostPomdp u x) (actionKernel binaryStateCostPomdp u x')
            ≤ (actionKernel binaryStateCostPomdp u x).real Set.univ +
                (actionKernel binaryStateCostPomdp u x').real Set.univ :=
              MeasureTheory.tvDist_le_add
        _ = 1 + 1 := by simp
        _ = (2 : ℝ) * 1 := by norm_num
  costLip := 1
  cost_lipschitz x x' _ := by
    fin_cases x <;> fin_cases x' <;>
      simp [binaryStateCostPomdp, dist]
  costBound := 1
  costBound_nonneg := zero_le_one
  cost_bounded x _ := by
    fin_cases x <;> simp [binaryStateCostPomdp]

/-- `MainAssumption` witness for `binaryMismatchCostPomdp`. -/
noncomputable def mainAssumption_binaryMismatchCost : MainAssumption binaryMismatchCostPomdp where
  alpha := 2
  trans_tv_lipschitz x x' u := by
    by_cases hxx : x = x'
    · subst hxx; simp
    · have hd : dist x x' = 1 := by
        change (if x = x' then (0 : ℝ) else 1) = 1
        simp [hxx]
      rw [hd]
      calc
        tvDist (actionKernel binaryMismatchCostPomdp u x)
            (actionKernel binaryMismatchCostPomdp u x')
            ≤ (actionKernel binaryMismatchCostPomdp u x).real Set.univ +
                (actionKernel binaryMismatchCostPomdp u x').real Set.univ :=
              MeasureTheory.tvDist_le_add
        _ = 1 + 1 := by simp
        _ = (2 : ℝ) * 1 := by norm_num
  costLip := 1
  cost_lipschitz x x' u := by
    fin_cases x <;> fin_cases x' <;> fin_cases u <;>
      simp [binaryMismatchCostPomdp, dist]
  costBound := 1
  costBound_nonneg := zero_le_one
  cost_bounded x u := by
    fin_cases x <;> fin_cases u <;> simp [binaryMismatchCostPomdp]

/-- Rank-1 reset POMDP on `BinaryState` whose transition kernel always jumps to state `0` and
whose observation channel is uniform on `{0, 1}`. -/
noncomputable def binaryResetPomdp : POMDPModel BinaryState (Fin 2) (Fin 2) where
  transKernel := Kernel.const (BinaryState × Fin 2) (Measure.dirac ⟨0⟩)
  isMarkovKernel_trans := inferInstance
  obsKernel := uniformBinaryObsKernel
  isMarkovKernel_obs := inferInstance
  cost x _ := (x.val.val : ℝ)
  measurable_cost := measurable_of_finite _

private lemma obsLikelihood_binaryReset (x : BinaryState) (y : Fin 2) :
    obsLikelihood binaryResetPomdp y x = 1 / 2 := by
  rw [obsLikelihood_def]
  fin_cases y <;>
    simp [binaryResetPomdp, uniformBinaryObsKernel, Measure.real, add_apply, smul_apply]

/-- `MixingKernelAssumption` witness for `binaryResetPomdp` with $\varepsilon = 1/2$,
$\varepsilon_u = 1$, and $\lambda_u = \delta_0$. -/
noncomputable def mixingKernelAssumption_binaryReset :
    MixingKernelAssumption binaryResetPomdp where
  obsEps := 1 / 2
  obsEps_pos := by norm_num
  obsEps_le_one := by norm_num
  obs_lower x y := by rw [obsLikelihood_binaryReset]
  transMixingEps _ := 1
  transMixingMeas _ := Measure.dirac ⟨0⟩
  trans_mixing u :=
    (isProjectiveMixingKernel_iff (actionKernel binaryResetPomdp u) 1
      (Measure.dirac ⟨0⟩)).mpr
      ⟨zero_lt_one, le_rfl, inferInstance, Measure.dirac_ne_zero, fun _ ⦃_⦄ _ ↦ by
        simp [actionKernel_apply, binaryResetPomdp]⟩

private lemma stateDiam_binaryState : stateDiam BinaryState = 1 := by
  rw [stateDiam_def]
  apply le_antisymm
  · refine Metric.diam_le_of_forall_dist_le zero_le_one fun x _ y _ ↦ ?_
    change (if x = y then (0 : ℝ) else 1) ≤ 1
    split_ifs <;> norm_num
  · have hle := Metric.dist_le_diam_of_mem (s := (Set.univ : Set BinaryState))
      Metric.isBounded_of_compactSpace (mem_univ (⟨0⟩ : BinaryState)) (mem_univ ⟨1⟩)
    have hd : dist (⟨0⟩ : BinaryState) ⟨1⟩ = 1 := by
      change (if (⟨0⟩ : BinaryState) = ⟨1⟩ then (0 : ℝ) else 1) = 1
      simp
    linarith

private lemma diracBelief_coe (x : BinaryState) :
    ((diracBelief x : BeliefSpace BinaryState) : Measure BinaryState) = Measure.dirac x := rfl

private lemma wassersteinOneDist_dirac_zero_one :
    wassersteinOneDist (diracBelief ⟨0⟩) (diracBelief ⟨1⟩) = 1 := by
  rw [wassersteinOneDist_def, diracBelief_coe, diracBelief_coe,
    TauCeti.wassersteinEDist_dirac_dirac one_ne_zero]
  change (if (⟨0⟩ : BinaryState) = ⟨1⟩ then (0 : ℝ≥0∞) else 1).toReal = 1
  simp

private def winZero (y : Fin 2) : InfoWindow (Fin 2) (Fin 2) 0 := (fun _ ↦ y, Fin.elim0)

private lemma infoWindow_zero_cases (I : InfoWindow (Fin 2) (Fin 2) 0) :
    I = winZero 0 ∨ I = winZero 1 := by
  have heq : I = winZero (I.1 0) := by
    refine Prod.ext (funext fun i ↦ ?_) (funext fun j ↦ Fin.elim0 j)
    fin_cases i
    rfl
  rcases Fin.exists_fin_two.mp ⟨I.1 0, rfl⟩ with h0 | h1
  · left; rw [heq, h0]
  · right; rw [heq, h1]

private lemma shiftInfoWindow_winZero (y u y' : Fin 2) :
    shiftInfoWindow (winZero y) u y' = winZero y' := by
  refine Prod.ext (funext fun i ↦ ?_) (funext fun j ↦ Fin.elim0 j)
  fin_cases i
  rfl

private lemma obsLikelihood_stateCost_zero (x : BinaryState) :
    obsLikelihood binaryStateCostPomdp 0 x = 1 := by
  rw [obsLikelihood_def]
  simp [binaryStateCostPomdp, uninformativeObsKernel, Measure.real]

private lemma obsLikelihood_stateCost_one (x : BinaryState) :
    obsLikelihood binaryStateCostPomdp 1 x = 0 := by
  rw [obsLikelihood_def]
  simp [binaryStateCostPomdp, uninformativeObsKernel, Measure.real]

private lemma initObsProb_stateCost_zero (z : BeliefSpace BinaryState) :
    initObsProb binaryStateCostPomdp z 0 = 1 := by
  rw [initObsProb_def, measureEval_apply]
  simp only [obsLikelihood_stateCost_zero, integral_const, probReal_univ, smul_eq_mul, mul_one]

private lemma initObsProb_stateCost_one (z : BeliefSpace BinaryState) :
    initObsProb binaryStateCostPomdp z 1 = 0 := by
  rw [initObsProb_def, measureEval_apply]
  simp only [obsLikelihood_stateCost_one, integral_zero]

private lemma bayesFilter0_stateCost (z : BeliefSpace BinaryState) (y : Fin 2) :
    bayesFilter0 binaryStateCostPomdp z y = z := by
  rcases Fin.exists_fin_two.mp ⟨y, rfl⟩ with hy0 | hy1
  · rw [hy0]
    ext s hs
    rw [bayesFilter0_coe_of_pos (by rw [initObsProb_stateCost_zero]; exact zero_lt_one)]
    have hfn : obsLikelihood binaryStateCostPomdp 0 = fun _ ↦ (1 : ℝ) :=
      funext obsLikelihood_stateCost_zero
    rw [hfn, boltzmannGibbs_const zero_lt_one]
  · rw [hy1, bayesFilter0_def]
    by_cases h : 0 < initObsProb binaryStateCostPomdp z 1
    · exfalso; rw [initObsProb_stateCost_one] at h; exact lt_irrefl 0 h
    · simp [h]

private lemma beliefStep_stateCost (z : BeliefSpace BinaryState) (u : Fin 2) :
    beliefStep binaryStateCostPomdp z u = z := by
  ext s hs
  rw [beliefStep_coe,
    Measure.bind_apply hs (actionKernel binaryStateCostPomdp u).measurable.aemeasurable]
  simp [actionKernel_apply, binaryStateCostPomdp, Measure.dirac_apply' _ hs]

private lemma obsProb_stateCost_zero (z : BeliefSpace BinaryState) (u : Fin 2) :
    obsProb binaryStateCostPomdp z u 0 = 1 := by
  rw [obsProb_def, beliefStep_stateCost, initObsProb_stateCost_zero]

private lemma obsProb_stateCost_one (z : BeliefSpace BinaryState) (u : Fin 2) :
    obsProb binaryStateCostPomdp z u 1 = 0 := by
  rw [obsProb_def, beliefStep_stateCost, initObsProb_stateCost_one]

private lemma bayesFilter_stateCost (z : BeliefSpace BinaryState) (u y : Fin 2) :
    bayesFilter binaryStateCostPomdp z u y = z := by
  rw [bayesFilter_def, beliefStep_stateCost, bayesFilter0_stateCost]

private lemma obsLikelihood_mismatch_zero (x : BinaryState) :
    obsLikelihood binaryMismatchCostPomdp 0 x = 1 := by
  rw [obsLikelihood_def]
  simp [binaryMismatchCostPomdp, uninformativeObsKernel, Measure.real]

private lemma obsLikelihood_mismatch_one (x : BinaryState) :
    obsLikelihood binaryMismatchCostPomdp 1 x = 0 := by
  rw [obsLikelihood_def]
  simp [binaryMismatchCostPomdp, uninformativeObsKernel, Measure.real]

private lemma initObsProb_mismatch_zero (z : BeliefSpace BinaryState) :
    initObsProb binaryMismatchCostPomdp z 0 = 1 := by
  rw [initObsProb_def, measureEval_apply]
  simp only [obsLikelihood_mismatch_zero, integral_const, probReal_univ, smul_eq_mul, mul_one]

private lemma initObsProb_mismatch_one (z : BeliefSpace BinaryState) :
    initObsProb binaryMismatchCostPomdp z 1 = 0 := by
  rw [initObsProb_def, measureEval_apply]
  simp only [obsLikelihood_mismatch_one, integral_zero]

private lemma bayesFilter0_mismatch (z : BeliefSpace BinaryState) (y : Fin 2) :
    bayesFilter0 binaryMismatchCostPomdp z y = z := by
  rcases Fin.exists_fin_two.mp ⟨y, rfl⟩ with hy0 | hy1
  · rw [hy0]
    ext s hs
    rw [bayesFilter0_coe_of_pos (by rw [initObsProb_mismatch_zero]; exact zero_lt_one)]
    have hfn : obsLikelihood binaryMismatchCostPomdp 0 = fun _ ↦ (1 : ℝ) :=
      funext obsLikelihood_mismatch_zero
    rw [hfn, boltzmannGibbs_const zero_lt_one]
  · rw [hy1, bayesFilter0_def]
    by_cases h : 0 < initObsProb binaryMismatchCostPomdp z 1
    · exfalso; rw [initObsProb_mismatch_one] at h; exact lt_irrefl 0 h
    · simp [h]

private lemma beliefStep_mismatch (z : BeliefSpace BinaryState) (u : Fin 2) :
    beliefStep binaryMismatchCostPomdp z u = z := by
  ext s hs
  rw [beliefStep_coe,
    Measure.bind_apply hs (actionKernel binaryMismatchCostPomdp u).measurable.aemeasurable]
  simp [actionKernel_apply, binaryMismatchCostPomdp, Measure.dirac_apply' _ hs]

private lemma obsProb_mismatch_zero (z : BeliefSpace BinaryState) (u : Fin 2) :
    obsProb binaryMismatchCostPomdp z u 0 = 1 := by
  rw [obsProb_def, beliefStep_mismatch, initObsProb_mismatch_zero]

private lemma obsProb_mismatch_one (z : BeliefSpace BinaryState) (u : Fin 2) :
    obsProb binaryMismatchCostPomdp z u 1 = 0 := by
  rw [obsProb_def, beliefStep_mismatch, initObsProb_mismatch_one]

private lemma bayesFilter_mismatch (z : BeliefSpace BinaryState) (u y : Fin 2) :
    bayesFilter binaryMismatchCostPomdp z u y = z := by
  rw [bayesFilter_def, beliefStep_mismatch, bayesFilter0_mismatch]

private lemma optimalBeliefValue_stateCost_zero :
    optimalBeliefValue binaryStateCostPomdp (1 / 2) 1 (diracBelief ⟨0⟩) = 0 := by
  have hbound : ∀ x u, |binaryStateCostPomdp.cost x u| ≤ 1 :=
    mainAssumption_binaryStateCost.cost_bounded
  set V := optimalBeliefValue binaryStateCostPomdp (1 / 2) 1 (diracBelief ⟨0⟩)
  have hfp := optimalBeliefValue_eq_inf binaryStateCostPomdp
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) hbound (diracBelief ⟨0⟩)
  have hterm : ∀ u : Fin 2,
      beliefCost binaryStateCostPomdp (diracBelief ⟨0⟩) u +
        (1 / 2 : ℝ) * ∑ y' : Fin 2,
          optimalBeliefValue binaryStateCostPomdp (1 / 2) 1
            (bayesFilter binaryStateCostPomdp (diracBelief ⟨0⟩) u y') *
            obsProb binaryStateCostPomdp (diracBelief ⟨0⟩) u y' =
      (1 / 2 : ℝ) * V := fun u ↦ by
    rw [Fin.sum_univ_two, obsProb_stateCost_zero, obsProb_stateCost_one, bayesFilter_stateCost,
      bayesFilter_stateCost]
    have hc : beliefCost binaryStateCostPomdp (diracBelief ⟨0⟩) u = 0 := by
      simp [beliefCost_def, diracBelief_coe, binaryStateCostPomdp]
    rw [hc]
    change 0 + (1 / 2 : ℝ) * (V * 1 + V * 0) = (1 / 2 : ℝ) * V
    ring
  have heq : V = (1 / 2 : ℝ) * V := by
    calc
      V = Finset.univ.inf' Finset.univ_nonempty (fun u : Fin 2 ↦
            beliefCost binaryStateCostPomdp (diracBelief ⟨0⟩) u +
              (1 / 2 : ℝ) * ∑ y' : Fin 2,
                optimalBeliefValue binaryStateCostPomdp (1 / 2) 1
                  (bayesFilter binaryStateCostPomdp (diracBelief ⟨0⟩) u y') *
                  obsProb binaryStateCostPomdp (diracBelief ⟨0⟩) u y') := hfp
      _ = Finset.univ.inf' Finset.univ_nonempty (fun _ : Fin 2 ↦ (1 / 2 : ℝ) * V) :=
            Finset.inf'_congr Finset.univ_nonempty rfl fun u _ ↦ hterm u
      _ = (1 / 2 : ℝ) * V := Finset.inf'_const Finset.univ_nonempty _
  linarith

private lemma approxOptimalValue_stateCost_one (I : InfoWindow (Fin 2) (Fin 2) 0) :
    approxOptimalValue binaryStateCostPomdp (diracBelief ⟨1⟩) (1 / 2) 0 I = 2 := by
  set V := approxOptimalValue binaryStateCostPomdp (diracBelief ⟨1⟩) (1 / 2) 0
  have hany : ∀ y : Fin 2, 1 + (1 / 2 : ℝ) * V (winZero 0) = V (winZero y) := by
    intro y
    have hwb : windowBelief binaryStateCostPomdp (diracBelief ⟨1⟩) (winZero y) =
        diracBelief ⟨1⟩ := by
      rw [windowBelief_zero]
      exact bayesFilter0_stateCost _ _
    have hobs0 : ∀ u : Fin 2,
        approxWindowObsProb binaryStateCostPomdp (diracBelief ⟨1⟩) (winZero y) u 0 = 1 :=
      fun u ↦ by
        change obsProb binaryStateCostPomdp
          (windowBelief binaryStateCostPomdp (diracBelief ⟨1⟩) (winZero y)) u 0 = 1
        rw [hwb, obsProb_stateCost_zero]
    have hobs1 : ∀ u : Fin 2,
        approxWindowObsProb binaryStateCostPomdp (diracBelief ⟨1⟩) (winZero y) u 1 = 0 :=
      fun u ↦ by
        change obsProb binaryStateCostPomdp
          (windowBelief binaryStateCostPomdp (diracBelief ⟨1⟩) (winZero y)) u 1 = 0
        rw [hwb, obsProb_stateCost_one]
    have hcost : ∀ u : Fin 2,
        approxWindowCost binaryStateCostPomdp (diracBelief ⟨1⟩) (winZero y) u = 1 := fun u ↦ by
      change beliefCost binaryStateCostPomdp
        (windowBelief binaryStateCostPomdp (diracBelief ⟨1⟩) (winZero y)) u = 1
      rw [hwb]
      simp [beliefCost_def, diracBelief_coe, binaryStateCostPomdp]
    have hfp := congrFun (approxOptimalValue_fixedPt binaryStateCostPomdp (diracBelief ⟨1⟩)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) 0) (winZero y)
    change approxBellmanOp binaryStateCostPomdp (diracBelief ⟨1⟩) (1 / 2) V (winZero y) =
      V (winZero y) at hfp
    have hterm : ∀ u : Fin 2,
        approxWindowCost binaryStateCostPomdp (diracBelief ⟨1⟩) (winZero y) u +
          (1 / 2 : ℝ) * ∑ y' : Fin 2,
            V (shiftInfoWindow (winZero y) u y') *
              approxWindowObsProb binaryStateCostPomdp (diracBelief ⟨1⟩) (winZero y) u y' =
        1 + (1 / 2 : ℝ) * V (winZero 0) := fun u ↦ by
      rw [Fin.sum_univ_two, hobs0, hobs1, shiftInfoWindow_winZero, shiftInfoWindow_winZero, hcost]
      ring
    calc
      1 + (1 / 2 : ℝ) * V (winZero 0)
          = Finset.univ.inf' Finset.univ_nonempty
              (fun _ : Fin 2 ↦ 1 + (1 / 2 : ℝ) * V (winZero 0)) :=
            (Finset.inf'_const Finset.univ_nonempty _).symm
      _ = approxBellmanOp binaryStateCostPomdp (diracBelief ⟨1⟩) (1 / 2) V (winZero y) := by
            change Finset.univ.inf' Finset.univ_nonempty
                (fun _ : Fin 2 ↦ 1 + (1 / 2 : ℝ) * V (winZero 0)) =
              Finset.univ.inf' Finset.univ_nonempty fun u : Fin 2 ↦
                approxWindowCost binaryStateCostPomdp (diracBelief ⟨1⟩) (winZero y) u +
                  (1 / 2 : ℝ) * ∑ y' : Fin 2,
                    V (shiftInfoWindow (winZero y) u y') *
                      approxWindowObsProb binaryStateCostPomdp (diracBelief ⟨1⟩) (winZero y) u y'
            refine Finset.inf'_congr Finset.univ_nonempty rfl fun u _ ↦ (hterm u).symm
      _ = V (winZero y) := hfp
  have hfp0 := hany 0
  have hval : ∀ y : Fin 2, V (winZero y) = 2 := fun y ↦ by
    have hfp := hany y
    linarith
  rcases infoWindow_zero_cases I with rfl | rfl
  · exact hval 0
  · exact hval 1

private lemma optimalBeliefValue_mismatch_zero :
    optimalBeliefValue binaryMismatchCostPomdp (1 / 2) 1 (diracBelief ⟨0⟩) = 0 := by
  have hbound : ∀ x u, |binaryMismatchCostPomdp.cost x u| ≤ 1 :=
    mainAssumption_binaryMismatchCost.cost_bounded
  set V := optimalBeliefValue binaryMismatchCostPomdp (1 / 2) 1 (diracBelief ⟨0⟩)
  have hfp := optimalBeliefValue_eq_inf binaryMismatchCostPomdp
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) hbound (diracBelief ⟨0⟩)
  have hle : V ≤ (1 / 2 : ℝ) * V := by
    calc
      V = Finset.univ.inf' Finset.univ_nonempty (fun u : Fin 2 ↦
            beliefCost binaryMismatchCostPomdp (diracBelief ⟨0⟩) u +
              (1 / 2 : ℝ) * ∑ y' : Fin 2,
                optimalBeliefValue binaryMismatchCostPomdp (1 / 2) 1
                  (bayesFilter binaryMismatchCostPomdp (diracBelief ⟨0⟩) u y') *
                  obsProb binaryMismatchCostPomdp (diracBelief ⟨0⟩) u y') := hfp
      _ ≤ beliefCost binaryMismatchCostPomdp (diracBelief ⟨0⟩) 0 +
            (1 / 2 : ℝ) * ∑ y' : Fin 2,
              optimalBeliefValue binaryMismatchCostPomdp (1 / 2) 1
                (bayesFilter binaryMismatchCostPomdp (diracBelief ⟨0⟩) 0 y') *
                obsProb binaryMismatchCostPomdp (diracBelief ⟨0⟩) 0 y' :=
          Finset.inf'_le _ (Finset.mem_univ (0 : Fin 2))
      _ = (1 / 2 : ℝ) * V := by
          rw [Fin.sum_univ_two, obsProb_mismatch_zero, obsProb_mismatch_one, bayesFilter_mismatch,
            bayesFilter_mismatch]
          have hc : beliefCost binaryMismatchCostPomdp (diracBelief ⟨0⟩) 0 = 0 := by
            simp [beliefCost_def, diracBelief_coe, binaryMismatchCostPomdp]
          rw [hc]
          change 0 + (1 / 2 : ℝ) * (V * 1 + V * 0) = (1 / 2 : ℝ) * V
          ring
  have hge : (1 / 2 : ℝ) * V ≤ V := by
    change (1 / 2 : ℝ) * V ≤ optimalBeliefValue binaryMismatchCostPomdp (1 / 2) 1 (diracBelief ⟨0⟩)
    rw [hfp]
    refine Finset.le_inf' Finset.univ_nonempty _ fun u _ ↦ ?_
    rw [Fin.sum_univ_two, obsProb_mismatch_zero, obsProb_mismatch_one, bayesFilter_mismatch,
      bayesFilter_mismatch]
    have hc : 0 ≤ beliefCost binaryMismatchCostPomdp (diracBelief ⟨0⟩) u := by
      simp only [beliefCost_def, diracBelief_coe, integral_dirac, binaryMismatchCostPomdp]
      split_ifs <;> norm_num
    change (1 / 2 : ℝ) * V ≤ beliefCost binaryMismatchCostPomdp (diracBelief ⟨0⟩) u +
      (1 / 2 : ℝ) * (V * 1 + V * 0)
    linarith
  linarith

private lemma approxOptimalPolicy_mismatch_one (y : Fin 2) :
    approxOptimalPolicy binaryMismatchCostPomdp (diracBelief ⟨1⟩) (1 / 2) 0 (winZero y) = 1 := by
  have hwb : windowBelief binaryMismatchCostPomdp (diracBelief ⟨1⟩) (winZero y) =
      diracBelief ⟨1⟩ := by
    rw [windowBelief_zero]
    exact bayesFilter0_mismatch _ _
  have hobs0 : ∀ u : Fin 2,
      approxWindowObsProb binaryMismatchCostPomdp (diracBelief ⟨1⟩) (winZero y) u 0 = 1 :=
    fun u ↦ by
      change obsProb binaryMismatchCostPomdp
        (windowBelief binaryMismatchCostPomdp (diracBelief ⟨1⟩) (winZero y)) u 0 = 1
      rw [hwb, obsProb_mismatch_zero]
  have hobs1 : ∀ u : Fin 2,
      approxWindowObsProb binaryMismatchCostPomdp (diracBelief ⟨1⟩) (winZero y) u 1 = 0 :=
    fun u ↦ by
      change obsProb binaryMismatchCostPomdp
        (windowBelief binaryMismatchCostPomdp (diracBelief ⟨1⟩) (winZero y)) u 1 = 0
      rw [hwb, obsProb_mismatch_one]
  have hcost0 : approxWindowCost binaryMismatchCostPomdp (diracBelief ⟨1⟩) (winZero y) 0 = 1 := by
    change beliefCost binaryMismatchCostPomdp
      (windowBelief binaryMismatchCostPomdp (diracBelief ⟨1⟩) (winZero y)) 0 = 1
    rw [hwb]
    simp [beliefCost_def, diracBelief_coe, binaryMismatchCostPomdp]
  have hcost1 : approxWindowCost binaryMismatchCostPomdp (diracBelief ⟨1⟩) (winZero y) 1 = 0 := by
    change beliefCost binaryMismatchCostPomdp
      (windowBelief binaryMismatchCostPomdp (diracBelief ⟨1⟩) (winZero y)) 1 = 0
    rw [hwb]
    simp [beliefCost_def, diracBelief_coe, binaryMismatchCostPomdp]
  have hmin := (Classical.choose_spec (Finset.exists_min_image Finset.univ (fun u : Fin 2 ↦
    approxWindowCost binaryMismatchCostPomdp (diracBelief ⟨1⟩) (winZero y) u +
      (1 / 2 : ℝ) * ∑ y' : Fin 2,
        approxOptimalValue binaryMismatchCostPomdp (diracBelief ⟨1⟩) (1 / 2) 0
          (shiftInfoWindow (winZero y) u y') *
          approxWindowObsProb binaryMismatchCostPomdp (diracBelief ⟨1⟩) (winZero y) u y')
    Finset.univ_nonempty)).2 (1 : Fin 2) (Finset.mem_univ 1)
  change
    approxWindowCost binaryMismatchCostPomdp (diracBelief ⟨1⟩) (winZero y)
        (approxOptimalPolicy binaryMismatchCostPomdp (diracBelief ⟨1⟩) (1 / 2) 0 (winZero y)) +
      (1 / 2 : ℝ) * ∑ y' : Fin 2,
        approxOptimalValue binaryMismatchCostPomdp (diracBelief ⟨1⟩) (1 / 2) 0
          (shiftInfoWindow (winZero y)
            (approxOptimalPolicy binaryMismatchCostPomdp (diracBelief ⟨1⟩) (1 / 2) 0 (winZero y))
            y') *
          approxWindowObsProb binaryMismatchCostPomdp (diracBelief ⟨1⟩) (winZero y)
            (approxOptimalPolicy binaryMismatchCostPomdp (diracBelief ⟨1⟩) (1 / 2) 0 (winZero y))
            y' ≤
    approxWindowCost binaryMismatchCostPomdp (diracBelief ⟨1⟩) (winZero y) 1 +
      (1 / 2 : ℝ) * ∑ y' : Fin 2,
        approxOptimalValue binaryMismatchCostPomdp (diracBelief ⟨1⟩) (1 / 2) 0
          (shiftInfoWindow (winZero y) 1 y') *
          approxWindowObsProb binaryMismatchCostPomdp (diracBelief ⟨1⟩) (winZero y) 1 y' at hmin
  simp only [Fin.sum_univ_two, hobs0, hobs1, shiftInfoWindow_winZero, hcost1,
    mul_one, mul_zero, add_zero] at hmin
  have hle : approxWindowCost binaryMismatchCostPomdp (diracBelief ⟨1⟩) (winZero y)
      (approxOptimalPolicy binaryMismatchCostPomdp (diracBelief ⟨1⟩) (1 / 2) 0 (winZero y)) ≤
      0 := by
    linarith
  rcases Fin.exists_fin_two.mp
      ⟨approxOptimalPolicy binaryMismatchCostPomdp (diracBelief ⟨1⟩) (1 / 2) 0 (winZero y), rfl⟩
    with h0 | h1
  · exfalso
    rw [h0, hcost0] at hle
    norm_num at hle
  · exact h1

private lemma extWindowPolicyValue_mismatch_zero_one :
    extWindowPolicyValue binaryMismatchCostPomdp (diracBelief ⟨1⟩) (1 / 2) 1
      (diracBelief ⟨0⟩, winZero 0) = 2 := by
  have hbound : ∀ x u, |binaryMismatchCostPomdp.cost x u| ≤ 1 :=
    mainAssumption_binaryMismatchCost.cost_bounded
  have heq := extWindowPolicyValue_eq binaryMismatchCostPomdp (diracBelief ⟨1⟩)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) hbound
    (diracBelief ⟨0⟩, winZero 0)
  have hpol : extApproxPolicy binaryMismatchCostPomdp (diracBelief ⟨1⟩) (1 / 2)
      (diracBelief ⟨0⟩, winZero 0) = 1 :=
    approxOptimalPolicy_mismatch_one 0
  have hwb : windowBelief binaryMismatchCostPomdp (diracBelief ⟨0⟩) (winZero 0) =
      diracBelief ⟨0⟩ := by
    rw [windowBelief_zero]
    exact bayesFilter0_mismatch _ _
  have hpred : predictorUpdate binaryMismatchCostPomdp (diracBelief ⟨0⟩) ((winZero 0).1 0)
      (oldestAction (winZero 0) 1) = diracBelief ⟨0⟩ := by
    rw [predictorUpdate_def, bayesFilter0_mismatch, beliefStep_mismatch]
  have hcost : beliefCost binaryMismatchCostPomdp (diracBelief ⟨0⟩) 1 = 1 := by
    simp [beliefCost_def, diracBelief_coe, binaryMismatchCostPomdp]
  simp only [hpol, hwb, hpred, shiftInfoWindow_winZero, Fin.sum_univ_two, obsProb_mismatch_zero,
    obsProb_mismatch_one, hcost, mul_one, mul_zero, add_zero] at heq
  linarith

private lemma winZero_obs (y : Fin 2) : (winZero y).1 0 = y := rfl

private noncomputable def binaryBelief (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    BeliefSpace BinaryState :=
  ⟨ENNReal.ofReal (1 - p) • Measure.dirac ⟨0⟩ + ENNReal.ofReal p • Measure.dirac ⟨1⟩,
    ⟨by
      simp only [add_apply, smul_apply, Measure.dirac_apply_of_mem (mem_univ _),
        smul_eq_mul, mul_one]
      rw [← ENNReal.ofReal_add (sub_nonneg.mpr hp1) hp0, sub_add_cancel, ENNReal.ofReal_one]⟩⟩

private lemma binaryBelief_real_zero {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ((binaryBelief p hp0 hp1 : BeliefSpace BinaryState) : Measure BinaryState).real {⟨0⟩} =
      1 - p := by
  rw [measureReal_def, binaryBelief]
  simp [Measure.dirac_apply', ENNReal.toReal_ofReal (sub_nonneg.mpr hp1)]

private lemma binaryBelief_real_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ((binaryBelief p hp0 hp1 : BeliefSpace BinaryState) : Measure BinaryState).real {⟨1⟩} = p := by
  rw [measureReal_def, binaryBelief]
  simp [Measure.dirac_apply', ENNReal.toReal_ofReal hp0]

private lemma integral_binaryBelief {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (f : BinaryState → ℝ) :
    ∫ x, f x ∂((binaryBelief p hp0 hp1 : BeliefSpace BinaryState) : Measure BinaryState) =
      (1 - p) * f ⟨0⟩ + p * f ⟨1⟩ := by
  rw [integral_fintype .of_finite]
  have huniv : (Finset.univ : Finset BinaryState) = {⟨0⟩, ⟨1⟩} := by decide
  rw [huniv, Finset.sum_pair (by decide), binaryBelief_real_zero hp0 hp1,
    binaryBelief_real_one hp0 hp1]
  simp [smul_eq_mul]

private lemma wassersteinOneDist_dirac_zero_binaryBelief {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    wassersteinOneDist (diracBelief ⟨0⟩) (binaryBelief p hp0 hp1) = p := by
  refine le_antisymm ?_ ?_
  · rw [wassersteinOneDist_def, TauCeti.wassersteinEDist_one_eq_iSup_of_compactSpace]
    have hle :
        (⨆ (f : BinaryState → ℝ) (_ : LipschitzWith 1 f),
          ENNReal.ofReal
            (∫ x, f x ∂((diracBelief ⟨0⟩ : BeliefSpace BinaryState) : Measure BinaryState) -
              ∫ x, f x ∂((binaryBelief p hp0 hp1 : BeliefSpace BinaryState) :
                Measure BinaryState))) ≤ ENNReal.ofReal p := by
      refine iSup_le fun f ↦ iSup_le fun hf ↦ ENNReal.ofReal_le_ofReal ?_
      rw [diracBelief_coe, integral_dirac, integral_binaryBelief hp0 hp1]
      have hd : |f ⟨0⟩ - f ⟨1⟩| ≤ 1 := by
        simpa [Real.dist_eq, dist] using hf.dist_le_mul ⟨0⟩ ⟨1⟩
      have hdiff : f ⟨0⟩ - ((1 - p) * f ⟨0⟩ + p * f ⟨1⟩) = p * (f ⟨0⟩ - f ⟨1⟩) := by ring
      rw [hdiff]
      nlinarith [le_abs_self (f ⟨0⟩ - f ⟨1⟩)]
    exact (ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne hle).trans_eq (ENNReal.toReal_ofReal hp0)
  · let f : BinaryState → ℝ := fun x ↦ (x.val.val : ℝ)
    have hlip : LipschitzWith 1 f := by
      rw [lipschitzWith_iff_dist_le_mul]
      intro x y
      fin_cases x <;> fin_cases y <;> simp [f, dist]
    have hsub := abs_integral_sub_integral_le_mul_wassersteinOneDist (diracBelief ⟨0⟩)
      (binaryBelief p hp0 hp1) hlip
    rw [diracBelief_coe, integral_dirac, integral_binaryBelief hp0 hp1, NNReal.coe_one,
      one_mul] at hsub
    have hf0 : f ⟨0⟩ = 0 := by simp [f]
    have hf1 : f ⟨1⟩ = 1 := by simp [f]
    rw [hf0, hf1, mul_zero, zero_add, mul_one, zero_sub, abs_neg, abs_of_nonneg hp0] at hsub
    exact hsub

/-- Uniform binary belief $\frac{1}{2}\delta_0 + \frac{1}{2}\delta_1$ on `BinaryState`. -/
noncomputable def halfBinaryBelief : BeliefSpace BinaryState :=
  binaryBelief (1 / 2) (by norm_num) (by norm_num)

private noncomputable def crossoverObsKernel : Kernel BinaryState (Fin 2) where
  toFun x :=
    if x = ⟨0⟩ then ENNReal.ofReal (9 / 10) • Measure.dirac 0 +
      ENNReal.ofReal (1 / 10) • Measure.dirac 1
    else ENNReal.ofReal (1 / 10) • Measure.dirac 0 +
      ENNReal.ofReal (9 / 10) • Measure.dirac 1
  measurable' := measurable_of_finite _

private instance : IsMarkovKernel crossoverObsKernel :=
  ⟨fun x ↦ ⟨by
    have hsum : ENNReal.ofReal (9 / 10) + ENNReal.ofReal (1 / 10) = 1 := by
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
    change (crossoverObsKernel.toFun x) Set.univ = 1
    dsimp only [crossoverObsKernel]
    split_ifs
    · simpa only [add_apply, smul_apply, Measure.dirac_apply_of_mem (mem_univ _),
        smul_eq_mul, mul_one] using hsum
    · simpa only [add_apply, smul_apply, Measure.dirac_apply_of_mem (mem_univ _),
        smul_eq_mul, mul_one, add_comm] using hsum⟩⟩

/-- Binary POMDP with state reset to `0`, symmetric `1/10`-crossover observations, and action costs
`c(0, 0) = 0`, `c(0, 1) = 1`, `c(1, 0) = 1`, `c(1, 1) = 1/2`. -/
noncomputable def binaryResetObsPomdp : POMDPModel BinaryState (Fin 2) (Fin 2) where
  transKernel := Kernel.const (BinaryState × Fin 2) (Measure.dirac ⟨0⟩)
  isMarkovKernel_trans := inferInstance
  obsKernel := crossoverObsKernel
  isMarkovKernel_obs := inferInstance
  cost x u :=
    if x = ⟨0⟩ then (if u = 0 then 0 else 1) else (if u = 0 then 1 else 1 / 2)
  measurable_cost := measurable_of_finite _

/-- `MainAssumption` witness for `binaryResetObsPomdp` with strictly positive constants
$\alpha = 1$, $K_1 = 1$, $\|c\|_\infty = 1$. -/
noncomputable def mainAssumption_binaryResetObs : MainAssumption binaryResetObsPomdp where
  alpha := 1
  trans_tv_lipschitz x x' u := by
    have hact : actionKernel binaryResetObsPomdp u x = actionKernel binaryResetObsPomdp u x' := rfl
    rw [hact, tvDist_self]
    positivity
  costLip := 1
  cost_lipschitz x x' u := by
    fin_cases x <;> fin_cases x' <;> fin_cases u <;>
      simp [binaryResetObsPomdp, dist] <;> norm_num
  costBound := 1
  costBound_nonneg := zero_le_one
  cost_bounded x u := by
    fin_cases x <;> fin_cases u <;> simp [binaryResetObsPomdp]; norm_num

private lemma obsLikelihood_resetObs (x : BinaryState) (y : Fin 2) :
    obsLikelihood binaryResetObsPomdp y x =
      if x = ⟨0⟩ then (if y = 0 then 9 / 10 else 1 / 10)
      else (if y = 0 then 1 / 10 else 9 / 10) := by
  rw [obsLikelihood_def]
  rcases x with ⟨v⟩; fin_cases v <;> fin_cases y <;>
    simp [binaryResetObsPomdp, crossoverObsKernel, Measure.real] <;> norm_num

private lemma initObsProb_resetObs_dirac0 (y : Fin 2) :
    initObsProb binaryResetObsPomdp (diracBelief ⟨0⟩) y = if y = 0 then 9 / 10 else 1 / 10 := by
  rw [initObsProb_def, measureEval_apply, diracBelief_coe, integral_dirac, obsLikelihood_resetObs]
  simp

private lemma initObsProb_resetObs_half (y : Fin 2) :
    initObsProb binaryResetObsPomdp halfBinaryBelief y = 1 / 2 := by
  rw [initObsProb_def, measureEval_apply, halfBinaryBelief, integral_binaryBelief,
    obsLikelihood_resetObs, obsLikelihood_resetObs]
  fin_cases y <;> norm_num

private lemma binaryBelief_ext {z₁ z₂ : BeliefSpace BinaryState}
    (h : ∀ x : BinaryState, (z₁ : Measure BinaryState).real {x} =
      (z₂ : Measure BinaryState).real {x}) : z₁ = z₂ := by
  refine Subtype.ext (Measure.ext_of_singleton fun x ↦ ?_)
  have hx := h x
  rw [measureReal_def, measureReal_def] at hx
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top (z₁ : Measure BinaryState) {x})
    (measure_ne_top (z₂ : Measure BinaryState) {x})).mp hx

private lemma bayesFilter0_resetObs_dirac0 (y : Fin 2) :
    bayesFilter0 binaryResetObsPomdp (diracBelief ⟨0⟩) y = diracBelief ⟨0⟩ := by
  refine binaryBelief_ext fun x ↦ ?_
  have hmul := bayesFilter0_measureReal_mul_initObsProb binaryResetObsPomdp
    (diracBelief ⟨0⟩) y (measurableSet_singleton x)
  rw [Measure.restrict_singleton, integral_smul_measure, integral_dirac, smul_eq_mul,
    ← measureReal_def, diracBelief_coe, initObsProb_resetObs_dirac0, obsLikelihood_resetObs] at hmul
  rcases x with ⟨v⟩; fin_cases v <;> fin_cases y <;>
    simp [diracBelief_coe, Measure.real] at hmul ⊢ <;> linarith

private lemma bayesFilter0_resetObs_half_eq {y : Fin 2} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (h0 : obsLikelihood binaryResetObsPomdp y ⟨0⟩ = 1 - p)
    (h1 : obsLikelihood binaryResetObsPomdp y ⟨1⟩ = p) :
    bayesFilter0 binaryResetObsPomdp halfBinaryBelief y = binaryBelief p hp0 hp1 := by
  refine binaryBelief_ext fun x ↦ ?_
  have hmul := bayesFilter0_measureReal_mul_initObsProb binaryResetObsPomdp halfBinaryBelief y
    (measurableSet_singleton x)
  rw [Measure.restrict_singleton, integral_smul_measure, integral_dirac, smul_eq_mul,
    ← measureReal_def, initObsProb_resetObs_half] at hmul
  have hx : x = ⟨0⟩ ∨ x = ⟨1⟩ := by rcases x with ⟨v⟩; fin_cases v <;> simp
  rcases hx with rfl | rfl
  · have hz : (halfBinaryBelief : Measure BinaryState).real {⟨0⟩} = 1 - 1 / 2 := by
      rw [halfBinaryBelief, binaryBelief_real_zero]
    rw [hz, h0] at hmul; rw [binaryBelief_real_zero]; linarith
  · have hz : (halfBinaryBelief : Measure BinaryState).real {⟨1⟩} = 1 / 2 := by
      rw [halfBinaryBelief, binaryBelief_real_one]
    rw [hz, h1] at hmul; rw [binaryBelief_real_one]; linarith

private lemma bayesFilter0_resetObs_half_zero :
    bayesFilter0 binaryResetObsPomdp halfBinaryBelief 0 =
      binaryBelief (1 / 10) (by norm_num) (by norm_num) :=
  bayesFilter0_resetObs_half_eq _ _
    (by rw [obsLikelihood_resetObs]; norm_num) (by rw [obsLikelihood_resetObs]; norm_num)

private lemma bayesFilter0_resetObs_half_one :
    bayesFilter0 binaryResetObsPomdp halfBinaryBelief 1 =
      binaryBelief (9 / 10) (by norm_num) (by norm_num) :=
  bayesFilter0_resetObs_half_eq _ _
    (by rw [obsLikelihood_resetObs]; norm_num) (by rw [obsLikelihood_resetObs]; norm_num)

private lemma beliefStep_resetObs (z : BeliefSpace BinaryState) (u : Fin 2) :
    beliefStep binaryResetObsPomdp z u = diracBelief ⟨0⟩ := by
  ext s hs
  rw [beliefStep_coe,
    Measure.bind_apply hs (actionKernel binaryResetObsPomdp u).measurable.aemeasurable]
  simp [actionKernel_apply, binaryResetObsPomdp, diracBelief_coe]

private lemma obsProb_resetObs (z : BeliefSpace BinaryState) (u y' : Fin 2) :
    obsProb binaryResetObsPomdp z u y' = if y' = 0 then 9 / 10 else 1 / 10 := by
  rw [obsProb_def, beliefStep_resetObs, initObsProb_resetObs_dirac0]

private lemma bayesFilter_resetObs (z : BeliefSpace BinaryState) (u y' : Fin 2) :
    bayesFilter binaryResetObsPomdp z u y' = diracBelief ⟨0⟩ := by
  rw [bayesFilter_def, beliefStep_resetObs, bayesFilter0_resetObs_dirac0]

private lemma expectedWassersteinStability_resetObs (t : ℕ) :
    expectedWassersteinStability binaryResetObsPomdp (diracBelief ⟨0⟩) halfBinaryBelief 0 t =
      9 / 50 := by
  let wDist : ExtWindowState BinaryState (Fin 2) (Fin 2) 0 → ℝ := fun w ↦
    wassersteinOneDist (windowBelief binaryResetObsPomdp w.1 w.2)
      (windowBelief binaryResetObsPomdp halfBinaryBelief w.2)
  have hw0 : wDist (diracBelief ⟨0⟩, winZero 0) = 1 / 10 := by
    dsimp only [wDist]
    rw [windowBelief_zero, windowBelief_zero, winZero_obs, bayesFilter0_resetObs_dirac0,
      bayesFilter0_resetObs_half_zero]
    exact wassersteinOneDist_dirac_zero_binaryBelief _ _
  have hw1 : wDist (diracBelief ⟨0⟩, winZero 1) = 9 / 10 := by
    dsimp only [wDist]
    rw [windowBelief_zero, windowBelief_zero, winZero_obs, bayesFilter0_resetObs_dirac0,
      bayesFilter0_resetObs_half_one]
    exact wassersteinOneDist_dirac_zero_binaryBelief _ _
  have hstep1 : ∀ (f : ExtWindowState BinaryState (Fin 2) (Fin 2) 0 → ℝ)
      (zHat : ExtWindowState BinaryState (Fin 2) (Fin 2) 0),
      maxWindowStepExpectation binaryResetObsPomdp 1 f zHat =
        (9 / 10 : ℝ) * f (diracBelief ⟨0⟩, winZero 0) +
          (1 / 10 : ℝ) * f (diracBelief ⟨0⟩, winZero 1) := by
    intro f zHat
    rw [maxWindowStepExpectation_succ]
    have hterm : ∀ u : Fin 2,
        ∑ y' : Fin 2,
          obsProb binaryResetObsPomdp (windowBelief binaryResetObsPomdp zHat.1 zHat.2) u y' *
            maxWindowStepExpectation binaryResetObsPomdp 0 f
              (stepExtWindow binaryResetObsPomdp zHat u y') =
          (9 / 10 : ℝ) * f (diracBelief ⟨0⟩, winZero 0) +
            (1 / 10 : ℝ) * f (diracBelief ⟨0⟩, winZero 1) := by
      intro u
      have hpred : ∀ y u', predictorUpdate binaryResetObsPomdp zHat.1 y u' = diracBelief ⟨0⟩ :=
        fun _ _ ↦ by rw [predictorUpdate_def, beliefStep_resetObs]
      have hzero : ∀ w, maxWindowStepExpectation binaryResetObsPomdp 0 f w = f w := fun _ ↦ rfl
      rcases infoWindow_zero_cases zHat.2 with hI | hI <;>
        simp [Fin.sum_univ_two, obsProb_resetObs, stepExtWindow_def, hpred, hI,
          shiftInfoWindow_winZero, hzero]
    simp only [hterm, Finset.sup'_const]
  have hmax_pos : ∀ (s : ℕ) (zHat : ExtWindowState BinaryState (Fin 2) (Fin 2) 0),
      maxWindowStepExpectation binaryResetObsPomdp (s + 1) wDist zHat = 9 / 50 := by
    intro s
    induction s with
    | zero => intro zHat; rw [hstep1 wDist zHat, hw0, hw1]; norm_num
    | succ s ih =>
        intro zHat; rw [maxWindowStepExpectation_succ_left, hstep1 _ zHat, ih, ih]; norm_num
  rw [expectedWassersteinStability_def]
  cases t with
  | zero =>
      change ∑ y₀ : Fin 2, initObsProb binaryResetObsPomdp (diracBelief ⟨0⟩) y₀ *
          wDist (diracBelief ⟨0⟩, winZero y₀) = 9 / 50
      rw [Fin.sum_univ_two, initObsProb_resetObs_dirac0, initObsProb_resetObs_dirac0, hw0, hw1]
      norm_num
  | succ s =>
      change ∑ y₀ : Fin 2, initObsProb binaryResetObsPomdp (diracBelief ⟨0⟩) y₀ *
          maxWindowStepExpectation binaryResetObsPomdp (s + 1) wDist
            (diracBelief ⟨0⟩, winZero y₀) = 9 / 50
      simp only [Fin.sum_univ_two, hmax_pos s, initObsProb_resetObs_dirac0]; norm_num

private lemma optimalBeliefValue_resetObs_dirac0 :
    optimalBeliefValue binaryResetObsPomdp (1 / 10) 1 (diracBelief ⟨0⟩) = 0 := by
  have hbound : ∀ x u, |binaryResetObsPomdp.cost x u| ≤ 1 :=
    mainAssumption_binaryResetObs.cost_bounded
  set V := optimalBeliefValue binaryResetObsPomdp (1 / 10) 1 (diracBelief ⟨0⟩)
  have hfp := optimalBeliefValue_eq_inf binaryResetObsPomdp
    (by norm_num : (0 : ℝ) ≤ 1 / 10) (by norm_num : (1 / 10 : ℝ) < 1) hbound (diracBelief ⟨0⟩)
  have hle : V ≤ (1 / 10 : ℝ) * V := by
    refine hfp.trans_le ((Finset.inf'_le _ (Finset.mem_univ (0 : Fin 2))).trans_eq ?_)
    rw [Fin.sum_univ_two, obsProb_resetObs, obsProb_resetObs, bayesFilter_resetObs,
      bayesFilter_resetObs]
    have hc : beliefCost binaryResetObsPomdp (diracBelief ⟨0⟩) 0 = 0 := by
      simp [beliefCost_def, diracBelief_coe, binaryResetObsPomdp]
    rw [hc]; simp only [Fin.isValue, ↓reduceIte, one_ne_zero]; ring
  have hge : (1 / 10 : ℝ) * V ≤ V := by
    change (1 / 10 : ℝ) * V ≤ optimalBeliefValue binaryResetObsPomdp (1 / 10) 1 (diracBelief ⟨0⟩)
    rw [hfp]; refine Finset.le_inf' Finset.univ_nonempty _ fun u _ ↦ ?_
    have hc : 0 ≤ beliefCost binaryResetObsPomdp (diracBelief ⟨0⟩) u := by
      simp only [beliefCost_def, diracBelief_coe, integral_dirac, binaryResetObsPomdp]
      fin_cases u <;> norm_num
    rw [Fin.sum_univ_two, obsProb_resetObs, obsProb_resetObs, bayesFilter_resetObs,
      bayesFilter_resetObs]
    simp only [Fin.isValue, ↓reduceIte, one_ne_zero]; linarith
  linarith

private lemma approxWindowCost_resetObs_half (y u : Fin 2) :
    approxWindowCost binaryResetObsPomdp halfBinaryBelief (winZero y) u =
      if y = 0 then (if u = 0 then 1 / 10 else 19 / 20)
      else (if u = 0 then 9 / 10 else 11 / 20) := by
  change beliefCost binaryResetObsPomdp
    (windowBelief binaryResetObsPomdp halfBinaryBelief (winZero y)) u = _
  rw [windowBelief_zero, winZero_obs, beliefCost_def]
  rcases Fin.exists_fin_two.mp ⟨y, rfl⟩ with rfl | rfl
  · rw [bayesFilter0_resetObs_half_zero, integral_binaryBelief]
    fin_cases u <;> simp [binaryResetObsPomdp]; norm_num
  · rw [bayesFilter0_resetObs_half_one, integral_binaryBelief]
    fin_cases u <;> simp [binaryResetObsPomdp]; norm_num

private lemma approxOptimalValue_resetObs_half :
    approxOptimalValue binaryResetObsPomdp halfBinaryBelief (1 / 10) 0 (winZero 0) = 209 / 1800 ∧
    approxOptimalValue binaryResetObsPomdp halfBinaryBelief (1 / 10) 0 (winZero 1) =
      1019 / 1800 := by
  let V := approxOptimalValue binaryResetObsPomdp halfBinaryBelief (1 / 10) 0
  let C := (1 / 10 : ℝ) * (V (winZero 0) * (9 / 10) + V (winZero 1) * (1 / 10))
  have hobs : ∀ (y u y' : Fin 2),
      approxWindowObsProb binaryResetObsPomdp halfBinaryBelief (winZero y) u y' =
        if y' = 0 then 9 / 10 else 1 / 10 := fun y u y' ↦ by
    change obsProb binaryResetObsPomdp
      (windowBelief binaryResetObsPomdp halfBinaryBelief (winZero y)) u y' = _
    rw [obsProb_resetObs]
  have hsum : ∀ (y u : Fin 2),
      approxWindowCost binaryResetObsPomdp halfBinaryBelief (winZero y) u +
        (1 / 10 : ℝ) * ∑ y' : Fin 2, V (shiftInfoWindow (winZero y) u y') *
          approxWindowObsProb binaryResetObsPomdp halfBinaryBelief (winZero y) u y' =
      approxWindowCost binaryResetObsPomdp halfBinaryBelief (winZero y) u + C := fun y u ↦ by
    rw [Fin.sum_univ_two, hobs, hobs, shiftInfoWindow_winZero, shiftInfoWindow_winZero]; simp [C]
  have heq : ∀ (y uBest : Fin 2) (cBest : ℝ),
      approxWindowCost binaryResetObsPomdp halfBinaryBelief (winZero y) uBest = cBest →
      (∀ u : Fin 2, cBest ≤ approxWindowCost binaryResetObsPomdp halfBinaryBelief (winZero y) u) →
      V (winZero y) = cBest + C := by
    intro y uBest cBest hcBest hmin
    have hfp := congrFun (approxOptimalValue_fixedPt binaryResetObsPomdp halfBinaryBelief
      (by norm_num : (0 : ℝ) ≤ 1 / 10) (by norm_num : (1 / 10 : ℝ) < 1) 0) (winZero y)
    change Finset.univ.inf' Finset.univ_nonempty (fun u : Fin 2 ↦
      approxWindowCost binaryResetObsPomdp halfBinaryBelief (winZero y) u +
        (1 / 10 : ℝ) * ∑ y' : Fin 2, V (shiftInfoWindow (winZero y) u y') *
          approxWindowObsProb binaryResetObsPomdp halfBinaryBelief (winZero y) u y') =
      V (winZero y) at hfp
    rw [← hfp]
    exact le_antisymm
      ((Finset.inf'_le _ (Finset.mem_univ uBest)).trans_eq (by rw [hsum, hcBest]))
      (Finset.le_inf' Finset.univ_nonempty _ fun u _ ↦ by
        rw [hsum]; exact add_le_add (hmin u) le_rfl)
  have heq0 : V (winZero 0) = 1 / 10 + C :=
    heq 0 0 (1 / 10) (by simp [approxWindowCost_resetObs_half]) fun u ↦ by
      fin_cases u <;> simp [approxWindowCost_resetObs_half]; norm_num
  have heq1 : V (winZero 1) = 11 / 20 + C :=
    heq 1 1 (11 / 20) (by simp [approxWindowCost_resetObs_half]) fun u ↦ by
      fin_cases u <;> simp [approxWindowCost_resetObs_half]; norm_num
  dsimp only [C] at heq0 heq1
  exact ⟨by linarith, by linarith⟩

private lemma approxOptimalPolicy_resetObs_half (y : Fin 2) :
    approxOptimalPolicy binaryResetObsPomdp halfBinaryBelief (1 / 10) 0 (winZero y) = y := by
  set uPol := approxOptimalPolicy binaryResetObsPomdp halfBinaryBelief (1 / 10) 0 (winZero y)
  have hobs : ∀ (u y' : Fin 2),
      approxWindowObsProb binaryResetObsPomdp halfBinaryBelief (winZero y) u y' =
        if y' = 0 then 9 / 10 else 1 / 10 := fun u y' ↦ by
    change obsProb binaryResetObsPomdp
      (windowBelief binaryResetObsPomdp halfBinaryBelief (winZero y)) u y' = _
    rw [obsProb_resetObs]
  have hmin := (Classical.choose_spec (Finset.exists_min_image Finset.univ (fun u : Fin 2 ↦
    approxWindowCost binaryResetObsPomdp halfBinaryBelief (winZero y) u +
      (1 / 10 : ℝ) * ∑ y' : Fin 2,
        approxOptimalValue binaryResetObsPomdp halfBinaryBelief (1 / 10) 0
          (shiftInfoWindow (winZero y) u y') *
          approxWindowObsProb binaryResetObsPomdp halfBinaryBelief (winZero y) u y')
    Finset.univ_nonempty)).2 y (Finset.mem_univ y)
  change approxWindowCost binaryResetObsPomdp halfBinaryBelief (winZero y) uPol +
      (1 / 10 : ℝ) * ∑ y' : Fin 2, approxOptimalValue binaryResetObsPomdp halfBinaryBelief
        (1 / 10) 0 (shiftInfoWindow (winZero y) uPol y') *
        approxWindowObsProb binaryResetObsPomdp halfBinaryBelief (winZero y) uPol y' ≤
    approxWindowCost binaryResetObsPomdp halfBinaryBelief (winZero y) y +
      (1 / 10 : ℝ) * ∑ y' : Fin 2, approxOptimalValue binaryResetObsPomdp halfBinaryBelief
        (1 / 10) 0 (shiftInfoWindow (winZero y) y y') *
        approxWindowObsProb binaryResetObsPomdp halfBinaryBelief (winZero y) y y' at hmin
  simp only [Fin.sum_univ_two, hobs, shiftInfoWindow_winZero] at hmin
  have hcost_le :
      approxWindowCost binaryResetObsPomdp halfBinaryBelief (winZero y) uPol ≤
        approxWindowCost binaryResetObsPomdp halfBinaryBelief (winZero y) y := by linarith
  dsimp only [uPol] at hcost_le ⊢
  rcases Fin.exists_fin_two.mp ⟨uPol, rfl⟩ with h0 | h1 <;> fin_cases y
  · exact h0
  · rw [h0, approxWindowCost_resetObs_half, approxWindowCost_resetObs_half] at hcost_le
    norm_num at hcost_le
  · rw [h1, approxWindowCost_resetObs_half, approxWindowCost_resetObs_half] at hcost_le
    norm_num at hcost_le
  · exact h1

private lemma extWindowPolicyValue_resetObs_half_one :
    extWindowPolicyValue binaryResetObsPomdp halfBinaryBelief (1 / 10) 1
      (diracBelief ⟨0⟩, winZero 1) = 91 / 90 := by
  have hbound : ∀ x u, |binaryResetObsPomdp.cost x u| ≤ 1 :=
    mainAssumption_binaryResetObs.cost_bounded
  have heq0 := extWindowPolicyValue_eq binaryResetObsPomdp halfBinaryBelief
    (by norm_num : (0 : ℝ) ≤ 1 / 10) (by norm_num : (1 / 10 : ℝ) < 1) hbound
    (diracBelief ⟨0⟩, winZero 0)
  have heq1 := extWindowPolicyValue_eq binaryResetObsPomdp halfBinaryBelief
    (by norm_num : (0 : ℝ) ≤ 1 / 10) (by norm_num : (1 / 10 : ℝ) < 1) hbound
    (diracBelief ⟨0⟩, winZero 1)
  have hpol0 : extApproxPolicy binaryResetObsPomdp halfBinaryBelief (1 / 10)
      (diracBelief ⟨0⟩, winZero 0) = 0 := approxOptimalPolicy_resetObs_half 0
  have hpol1 : extApproxPolicy binaryResetObsPomdp halfBinaryBelief (1 / 10)
      (diracBelief ⟨0⟩, winZero 1) = 1 := approxOptimalPolicy_resetObs_half 1
  have hwb : ∀ y : Fin 2,
      windowBelief binaryResetObsPomdp (diracBelief ⟨0⟩) (winZero y) = diracBelief ⟨0⟩ := fun y ↦ by
    rw [windowBelief_zero, winZero_obs]; exact bayesFilter0_resetObs_dirac0 y
  have hpred : ∀ (y u : Fin 2),
      predictorUpdate binaryResetObsPomdp (diracBelief ⟨0⟩) y u = diracBelief ⟨0⟩ := fun y u ↦ by
    rw [predictorUpdate_def, beliefStep_resetObs]
  have hc0 : beliefCost binaryResetObsPomdp (diracBelief ⟨0⟩) 0 = 0 := by
    simp [beliefCost_def, diracBelief_coe, binaryResetObsPomdp]
  have hc1 : beliefCost binaryResetObsPomdp (diracBelief ⟨0⟩) 1 = 1 := by
    simp [beliefCost_def, diracBelief_coe, binaryResetObsPomdp]
  simp only [hpol0, hwb, hpred, shiftInfoWindow_winZero, Fin.sum_univ_two, obsProb_resetObs,
    hc0, ↓reduceIte, Fin.isValue, one_ne_zero] at heq0
  simp only [hpol1, hwb, hpred, shiftInfoWindow_winZero, Fin.sum_univ_two, obsProb_resetObs,
    hc1, ↓reduceIte, Fin.isValue, one_ne_zero] at heq1
  linarith

end CounterexampleCarrier

section ErrataTheorems

/-- **Erratum 1 (`Corollary Corl`, `L938–943`)**: the paper writes
$\bar{L}_t^N \le \frac{D}{2} \left(\frac{\alpha D(2 - \delta(Q))}{2}\right)^N$,
using $D/2$ instead of $D$. At $N = 0, t = 0$ on `BinaryState` ($D = 1$) with $z_0 = \delta_0$ and
$z^* = \delta_1$, we have $\bar{L}_0^0 = W_1(\delta_0, \delta_1) = 1 > \frac{1}{2} = \frac{D}{2}
\rho^0$. -/
theorem erratum_corl_half_diam_counterexample :
    let m := binaryStateCostPomdp
    let h := mainAssumption_binaryStateCost
    let ρ := (h.alpha : ℝ) * (stateDiam BinaryState / 2) * (2 - dobrushinErgodicCoeff m.obsKernel)
    (stateDiam BinaryState / 2) * ρ ^ 0 <
      expectedWassersteinStability m (diracBelief ⟨0⟩) (diracBelief ⟨1⟩) 0 0 := by
  intro m h ρ
  have hdiam := stateDiam_binaryState
  have hstab : expectedWassersteinStability m (diracBelief ⟨0⟩) (diracBelief ⟨1⟩) 0 0 = 1 := by
    rw [expectedWassersteinStability_def]
    change ∑ y₀ : Fin 2, initObsProb m (diracBelief ⟨0⟩) y₀ *
        wassersteinOneDist (windowBelief m (diracBelief ⟨0⟩) (fun _ ↦ y₀, fun j ↦ Fin.elim0 j))
          (windowBelief m (diracBelief ⟨1⟩) (fun _ ↦ y₀, fun j ↦ Fin.elim0 j)) = 1
    simp only [Fin.sum_univ_two, windowBelief_zero]
    rw [initObsProb_stateCost_zero, initObsProb_stateCost_one,
      bayesFilter0_stateCost, bayesFilter0_stateCost]
    simp only [one_mul, zero_mul, add_zero]
    exact wassersteinOneDist_dirac_zero_one
  rw [hdiam, pow_zero, mul_one, hstab]
  norm_num

/-- **Erratum 2 (`Corollary of Theorem J_diff`, `L944–950`)**: the paper omits $(1 - \beta)^{-2}$
and uses $D/2$ instead of $D$. On `binaryStateCostPomdp` with $K_1 = 1, \alpha = 2$,
$\|c\|_\infty = 1, D = 1, \beta = 1/2, N = 0, z_0 = \delta_0, z^* = \delta_1$, the worst-case
expected value error is $2 > 1 = (K_1 + \alpha \beta \|c\|_\infty) \frac{D}{2} \rho^0$. -/
theorem erratum_j_diff_cor_counterexample :
    let m := binaryStateCostPomdp
    let h := mainAssumption_binaryStateCost
    let β : ℝ := 1 / 2
    let ρ := (h.alpha : ℝ) * (stateDiam BinaryState / 2) * (2 - dobrushinErgodicCoeff m.obsKernel)
    ((h.costLip : ℝ) + (h.alpha : ℝ) * β * h.costBound) * (stateDiam BinaryState / 2) * ρ ^ 0 <
      maxInitWindowExpectation m (diracBelief ⟨0⟩) 0 (fun I₀ ↦
        |extApproxValue m (diracBelief ⟨1⟩) β (diracBelief ⟨0⟩, I₀) -
          extOptimalValue m β h.costBound (diracBelief ⟨0⟩, I₀)|) := by
  intro m h β ρ
  have hdiam := stateDiam_binaryState
  have hlhs : ((h.costLip : ℝ) + (h.alpha : ℝ) * β * h.costBound) *
      (stateDiam BinaryState / 2) * ρ ^ 0 = 1 := by
    dsimp only [h, mainAssumption_binaryStateCost, β]
    rw [hdiam, pow_zero, mul_one]
    norm_num
  have hpt : ∀ I₀ : InfoWindow (Fin 2) (Fin 2) 0,
      |extApproxValue m (diracBelief ⟨1⟩) β (diracBelief ⟨0⟩, I₀) -
        extOptimalValue m β h.costBound (diracBelief ⟨0⟩, I₀)| = 2 := by
    intro I₀
    have happ : extApproxValue m (diracBelief ⟨1⟩) β (diracBelief ⟨0⟩, I₀) = 2 :=
      approxOptimalValue_stateCost_one I₀
    have hopt : extOptimalValue m β h.costBound (diracBelief ⟨0⟩, I₀) = 0 := by
      change optimalBeliefValue m β h.costBound (windowBelief m (diracBelief ⟨0⟩) I₀) = 0
      rw [windowBelief_zero, bayesFilter0_stateCost]
      exact optimalBeliefValue_stateCost_zero
    rw [happ, hopt]
    norm_num
  have hrhs : maxInitWindowExpectation m (diracBelief ⟨0⟩) 0 (fun I₀ ↦
      |extApproxValue m (diracBelief ⟨1⟩) β (diracBelief ⟨0⟩, I₀) -
        extOptimalValue m β h.costBound (diracBelief ⟨0⟩, I₀)|) = 2 := by
    change ∑ y₀ : Fin 2, initObsProb m (diracBelief ⟨0⟩) y₀ *
        |extApproxValue m (diracBelief ⟨1⟩) β
            (diracBelief ⟨0⟩, (fun _ ↦ y₀, fun j ↦ Fin.elim0 j)) -
          extOptimalValue m β h.costBound
            (diracBelief ⟨0⟩, (fun _ ↦ y₀, fun j ↦ Fin.elim0 j))| = 2
    simp only [Fin.sum_univ_two, hpt]
    rw [initObsProb_stateCost_zero, initObsProb_stateCost_one]
    norm_num
  rw [hlhs, hrhs]
  norm_num

/-- **Erratum 3 (`Corollary Corollary_j_diff`, `L951–958`)**: the paper omits $(1 - \beta)^{-2}$ and
uses $D/2$ instead of $D$. On `binaryMismatchCostPomdp` with $K_1 = 1, \alpha = 1/2$,
$\|c\|_\infty = 1, D = 1, \beta = 1/2, N = 0, z_0 = \delta_0, z^* = \delta_1$, the worst-case
expected policy loss is $2 > 5/4 = 2 (K_1 + \alpha \beta \|c\|_\infty) \frac{D}{2} \rho^0$. -/
theorem erratum_corollary_j_diff_counterexample :
    let m := binaryMismatchCostPomdp
    let β : ℝ := 1 / 2
    let α : ℝ := 1 / 2
    let K₁ : ℝ := 1
    let cMax : ℝ := 1
    let ρ := α * (stateDiam BinaryState / 2) * (2 - dobrushinErgodicCoeff m.obsKernel)
    2 * (K₁ + α * β * cMax) * (stateDiam BinaryState / 2) * ρ ^ 0 <
      maxInitWindowExpectation m (diracBelief ⟨0⟩) 0 (fun I₀ ↦
        |extWindowPolicyValue m (diracBelief ⟨1⟩) β 1 (diracBelief ⟨0⟩, I₀) -
          extOptimalValue m β 1 (diracBelief ⟨0⟩, I₀)|) := by
  intro m β α K₁ cMax ρ
  have hdiam := stateDiam_binaryState
  have hlhs : 2 * (K₁ + α * β * cMax) * (stateDiam BinaryState / 2) * ρ ^ 0 = 5 / 4 := by
    dsimp only [β, α, K₁, cMax]
    rw [hdiam, pow_zero, mul_one]
    norm_num
  have h0 : |extWindowPolicyValue m (diracBelief ⟨1⟩) β 1
      (diracBelief ⟨0⟩, (fun _ ↦ 0, Fin.elim0)) -
      extOptimalValue m β 1 (diracBelief ⟨0⟩, (fun _ ↦ 0, Fin.elim0))| = 2 := by
    have hpol : extWindowPolicyValue m (diracBelief ⟨1⟩) β 1
        (diracBelief ⟨0⟩, (fun _ ↦ 0, Fin.elim0)) = 2 :=
      extWindowPolicyValue_mismatch_zero_one
    have hopt : extOptimalValue m β 1
        (diracBelief ⟨0⟩, (fun _ ↦ 0, Fin.elim0)) = 0 := by
      change optimalBeliefValue m β 1
        (windowBelief m (diracBelief ⟨0⟩) (fun _ ↦ 0, Fin.elim0)) = 0
      rw [windowBelief_zero, bayesFilter0_mismatch]
      exact optimalBeliefValue_mismatch_zero
    rw [hpol, hopt]
    norm_num
  have hrhs : maxInitWindowExpectation m (diracBelief ⟨0⟩) 0 (fun I₀ ↦
      |extWindowPolicyValue m (diracBelief ⟨1⟩) β 1 (diracBelief ⟨0⟩, I₀) -
        extOptimalValue m β 1 (diracBelief ⟨0⟩, I₀)|) = 2 := by
    change ∑ y₀ : Fin 2, initObsProb m (diracBelief ⟨0⟩) y₀ *
        |extWindowPolicyValue m (diracBelief ⟨1⟩) β 1
            (diracBelief ⟨0⟩, (fun _ ↦ y₀, fun j ↦ Fin.elim0 j)) -
          extOptimalValue m β 1
            (diracBelief ⟨0⟩, (fun _ ↦ y₀, fun j ↦ Fin.elim0 j))| = 2
    simp only [Fin.sum_univ_two, h0]
    rw [initObsProb_mismatch_zero, initObsProb_mismatch_one]
    norm_num
  rw [hlhs, hrhs]
  norm_num

/-- **Erratum 4 (`Lemma h-TV`, `L1003–1015`)**: the inequality
$\|\mu - \nu\|_{TV} \le \frac{2}{\log 3} h(\mu, \nu)$ requires $\mu, \nu$ to be probability
measures; for general nonnegative finite measures ($\mu = \delta_{\mathrm{true}},
\nu = 2\delta_{\mathrm{true}}$), $h(\mu, \nu) = 0$ while $\|\mu - \nu\|_{TV} = 1 > 0$. -/
theorem erratum_h_tv_unnormalized_counterexample :
    ∃ (μ ν : Measure Bool), IsFiniteMeasure μ ∧ IsFiniteMeasure ν ∧
      ComparableMeasures μ ν ∧
      (2 / Real.log 3) * hilbertProjDist μ ν < tvDist μ ν := by
  refine ⟨Measure.dirac true, (2 : ℝ≥0) • Measure.dirac true, inferInstance, inferInstance, ?_,
    lt_of_not_ge not_tvDist_le_hilbertProjDist_two_smul⟩
  refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, fun A _ ↦ ?_⟩
  simp only [smul_apply, ENNReal.smul_def, smul_eq_mul]
  rw [← mul_assoc]
  have htwo : (↑(2 : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
  have hhalf : ENNReal.ofReal (1 / 2) * ↑(2 : ℝ≥0) = 1 := by
    rw [htwo, ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  rw [hhalf, one_mul]
  exact ⟨le_rfl, le_rfl⟩

/-- **Erratum 5 (`Assumption mixing_kernel_con`, `L1034–1040`)**: omitting $0 < \varepsilon$ allows
$\varepsilon = 0$, for which the contraction factor $r_u = \frac{1 - \varepsilon_u^2 \varepsilon}
{1 + \varepsilon_u^2 \varepsilon}$ equals $1$ rather than being strictly less than $1$. -/
theorem erratum_mixing_kernel_eps_zero_counterexample (εu : ℝ) :
    (1 - εu ^ 2 * 0) / (1 + εu ^ 2 * 0) = 1 := by
  simp

/-- **Erratum 6 (`Theorem L_uniform_thm`, `L1125–1141`)**: taking
$\sup_{z \in \mathcal{P}(\mathbb{X})}$ against $\bar{L}_{TV}^N$ alone fails at $N = 1$ on
`binaryResetPomdp`: every pointwise total variation distance
$\|P^z(X_1 \in \cdot \mid I^1) - P^{z^*}(X_1 \in \cdot \mid I^1)\|_{TV}$ vanishes identically,
yet for the quantized grid $Z_1$ around $z^* = \delta_0$,
$|J_\beta^1(\delta_1) - J_\beta^*(\delta_1)| = 1 > 0$. -/
theorem erratum_l_uniform_thm_sup_counterexample :
    let m := binaryResetPomdp
    let hZ₁ := finiteWindowBeliefGrid_nonempty m (diracBelief ⟨0⟩) 1
    let Z₁ := finiteWindowBeliefGrid m (diracBelief ⟨0⟩) 1
    let q := nearestBeliefQuantizer Z₁ hZ₁
    (∀ (z zStar : BeliefSpace BinaryState) (I : InfoWindow (Fin 2) (Fin 2) 1),
      tvDist ((windowBelief m z I : BeliefSpace BinaryState) : Measure BinaryState)
        ((windowBelief m zStar I : BeliefSpace BinaryState) : Measure BinaryState) =
        0) ∧
      (0 < |quantizedOptimalValue m Z₁ q (1 / 2) (diracBelief ⟨1⟩) -
        optimalBeliefValue m (1 / 2) 1 (diracBelief ⟨1⟩)|) := by
  intro m hZ₁ Z₁ q
  have hobs0 : ∀ z : BeliefSpace BinaryState, initObsProb m z 0 = 1 / 2 := fun z ↦ by
    rw [initObsProb_def, measureEval_apply]
    have hfn : obsLikelihood m 0 = fun _ ↦ (1 / 2 : ℝ) := funext fun x ↦
      obsLikelihood_binaryReset x 0
    rw [hfn]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hobs1 : ∀ z : BeliefSpace BinaryState, initObsProb m z 1 = 1 / 2 := fun z ↦ by
    rw [initObsProb_def, measureEval_apply]
    have hfn : obsLikelihood m 1 = fun _ ↦ (1 / 2 : ℝ) := funext fun x ↦
      obsLikelihood_binaryReset x 1
    rw [hfn]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hbf0 : ∀ (z : BeliefSpace BinaryState) (y : Fin 2), bayesFilter0 m z y = z := fun z y ↦ by
    ext s hs
    have hy : 0 < initObsProb m z y := by
      rcases Fin.exists_fin_two.mp ⟨y, rfl⟩ with hy0 | hy1
      · rw [hy0, hobs0]; norm_num
      · rw [hy1, hobs1]; norm_num
    rw [bayesFilter0_coe_of_pos hy]
    have hfn : obsLikelihood m y = fun _ ↦ (1 / 2 : ℝ) := funext fun x ↦
      obsLikelihood_binaryReset x y
    rw [hfn, boltzmannGibbs_const (by norm_num)]
  have hstep : ∀ (z : BeliefSpace BinaryState) (u : Fin 2),
      beliefStep m z u = diracBelief ⟨0⟩ := fun z u ↦ by
    ext s hs
    rw [beliefStep_coe, Measure.bind_apply hs (actionKernel m u).measurable.aemeasurable]
    simp [actionKernel_apply, m, binaryResetPomdp, diracBelief_coe]
  have hwb_all : ∀ (z : BeliefSpace BinaryState) (I : InfoWindow (Fin 2) (Fin 2) 1),
      windowBelief m z I = diracBelief ⟨0⟩ := fun z I ↦ by
    rw [windowBelief_succ, bayesFilter_def, hstep, hbf0]
  constructor
  · intro z zStar I
    rw [hwb_all z I, hwb_all zStar I, tvDist_self]
  · have hbound : ∀ x u, |m.cost x u| ≤ 1 := fun x _ ↦ by
      fin_cases x <;> simp [m, binaryResetPomdp]
    have hopt_zero : optimalBeliefValue m (1 / 2) 1 (diracBelief ⟨0⟩) = 0 := by
      set V := optimalBeliefValue m (1 / 2) 1 (diracBelief ⟨0⟩)
      have hfp := optimalBeliefValue_eq_inf m
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) hbound (diracBelief ⟨0⟩)
      have hterm : ∀ u : Fin 2,
          beliefCost m (diracBelief ⟨0⟩) u +
            (1 / 2 : ℝ) * ∑ y' : Fin 2,
              optimalBeliefValue m (1 / 2) 1 (bayesFilter m (diracBelief ⟨0⟩) u y') *
                obsProb m (diracBelief ⟨0⟩) u y' =
          (1 / 2 : ℝ) * V := fun u ↦ by
        rw [Fin.sum_univ_two, obsProb_def, obsProb_def, hstep, hobs0, hobs1, bayesFilter_def,
          bayesFilter_def, hstep, hbf0, hbf0]
        have hc : beliefCost m (diracBelief ⟨0⟩) u = 0 := by
          simp [beliefCost_def, diracBelief_coe, m, binaryResetPomdp]
        rw [hc]
        change 0 + (1 / 2 : ℝ) * (V * (1 / 2) + V * (1 / 2)) = (1 / 2 : ℝ) * V
        ring
      have heq : V = (1 / 2 : ℝ) * V := by
        calc
          V = Finset.univ.inf' Finset.univ_nonempty (fun u : Fin 2 ↦
                beliefCost m (diracBelief ⟨0⟩) u +
                  (1 / 2 : ℝ) * ∑ y' : Fin 2,
                    optimalBeliefValue m (1 / 2) 1 (bayesFilter m (diracBelief ⟨0⟩) u y') *
                      obsProb m (diracBelief ⟨0⟩) u y') := hfp
          _ = Finset.univ.inf' Finset.univ_nonempty (fun _ : Fin 2 ↦ (1 / 2 : ℝ) * V) :=
                Finset.inf'_congr Finset.univ_nonempty rfl fun u _ ↦ hterm u
          _ = (1 / 2 : ℝ) * V := Finset.inf'_const Finset.univ_nonempty _
      linarith
    have hopt_one : optimalBeliefValue m (1 / 2) 1 (diracBelief ⟨1⟩) = 1 := by
      rw [optimalBeliefValue_eq_inf m (by norm_num) (by norm_num) hbound]
      have hterm : ∀ u : Fin 2,
          beliefCost m (diracBelief ⟨1⟩) u +
            (1 / 2 : ℝ) * ∑ y' : Fin 2,
              optimalBeliefValue m (1 / 2) 1 (bayesFilter m (diracBelief ⟨1⟩) u y') *
                obsProb m (diracBelief ⟨1⟩) u y' = 1 := fun u ↦ by
        rw [Fin.sum_univ_two, obsProb_def, obsProb_def, hstep, hobs0, hobs1, bayesFilter_def,
          bayesFilter_def, hstep, hbf0, hbf0, hopt_zero]
        have hc : beliefCost m (diracBelief ⟨1⟩) u = 1 := by
          simp [beliefCost_def, diracBelief_coe, m, binaryResetPomdp]
        rw [hc]
        norm_num
      simp only [hterm, Finset.inf'_const]
    have hmem_eq : ∀ w ∈ Z₁, w = diracBelief ⟨0⟩ := by
      intro w hw
      obtain ⟨I, rfl⟩ := (mem_finiteWindowBeliefGrid m (diracBelief ⟨0⟩) 1).mp hw
      exact hwb_all (diracBelief ⟨0⟩) I
    have h0_mem : diracBelief ⟨0⟩ ∈ Z₁ :=
      (mem_finiteWindowBeliefGrid m (diracBelief ⟨0⟩) 1).mpr
        ⟨(fun _ ↦ 0, fun _ ↦ 0), hwb_all _ _⟩
    have hq_mem : ∀ z, q z ∈ Z₁ := nearestBeliefQuantizer_mem Z₁ hZ₁
    have hq_val : ∀ z, (⟨q z, hq_mem z⟩ : {w // w ∈ Z₁}) = ⟨diracBelief ⟨0⟩, h0_mem⟩ :=
      fun z ↦ Subtype.ext (hmem_eq (q z) (hq_mem z))
    have hquant_zero : quantizedOptimalValue m Z₁ q (1 / 2) (diracBelief ⟨1⟩) = 0 := by
      rw [quantizedOptimalValue_eq m Z₁ q hq_mem (1 / 2) (diracBelief ⟨1⟩),
        hq_val (diracBelief ⟨1⟩)]
      set w₀ : {w : BeliefSpace BinaryState // w ∈ Z₁} := ⟨diracBelief ⟨0⟩, h0_mem⟩
      set Vq := quantizedGridOptimalValue m Z₁ q (1 / 2) w₀
      have hfp := quantizedGridOptimalValue_eq_inf m Z₁ q hq_mem
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) w₀
      have hterm : ∀ u : Fin 2,
          beliefCost m w₀.val u + (1 / 2 : ℝ) * ∑ y' : Fin 2,
              quantizedGridOptimalValue m Z₁ q (1 / 2) ⟨q (bayesFilter m w₀.val u y'), hq_mem _⟩ *
                obsProb m w₀.val u y' = (1 / 2 : ℝ) * Vq := fun u ↦ by
        have hc : beliefCost m w₀.val u = 0 := by
          simp [w₀, beliefCost_def, diracBelief_coe, m, binaryResetPomdp]
        have hnext : ∀ y' : Fin 2,
            quantizedGridOptimalValue m Z₁ q (1 / 2) ⟨q (bayesFilter m w₀.val u y'), hq_mem _⟩ =
              Vq := fun y' ↦ congrArg (quantizedGridOptimalValue m Z₁ q (1 / 2)) (hq_val _)
        rw [Fin.sum_univ_two, hnext 0, hnext 1, obsProb_def, obsProb_def, hstep, hobs0, hobs1, hc]
        ring
      have heq : Vq = (1 / 2 : ℝ) * Vq := by
        calc
          Vq = Finset.univ.inf' Finset.univ_nonempty (fun u : Fin 2 ↦
                beliefCost m w₀.val u + (1 / 2 : ℝ) * ∑ y' : Fin 2,
                  quantizedGridOptimalValue m Z₁ q (1 / 2)
                    ⟨q (bayesFilter m w₀.val u y'), hq_mem _⟩ * obsProb m w₀.val u y') := hfp
          _ = Finset.univ.inf' Finset.univ_nonempty (fun _ : Fin 2 ↦ (1 / 2 : ℝ) * Vq) :=
                Finset.inf'_congr Finset.univ_nonempty rfl fun u _ ↦ hterm u
          _ = (1 / 2 : ℝ) * Vq := Finset.inf'_const Finset.univ_nonempty _
      linarith
    rw [hquant_zero, hopt_one]
    norm_num

/-- **Erratum 7 (`Example ex1`, `L1198–1202`)**: the paper's bound
$\|c\|_\infty (2 - \beta) (1 - \varepsilon)^N$ drops $(1 - \beta)^{-2}$; at $\beta = 1/2, N = 0,
\|c\|_\infty = 1$, $\|c\|_\infty (2 - \beta) (1 - \varepsilon)^0 = 3/2 < 8 = \frac{2\|c\|_\infty}
{(1 - \beta)^2} (1 - \varepsilon)^0$. -/
theorem erratum_ex1_missing_discount_factor_counterexample :
    let cMax : ℝ := 1
    let β : ℝ := 1 / 2
    let ε : ℝ := 1 / 4
    cMax * (2 - β) * (1 - ε) ^ 0 < (2 * cMax / (1 - β) ^ 2) * (1 - ε) ^ 0 := by
  norm_num

/-- **Erratum 8 (`Example ContE`, `L1231–1235`)**: the paper drops $2(1 - \beta)^{-2}$ and writes
$1 + (p - 1)\beta$ instead of $(1 - \beta) + \alpha \beta p$; at $p = 2, \beta = 1/2, \alpha = 1/2,
N = 0, \delta(Q) = 0$, the paper's formula gives $3/2 < 8$. -/
theorem erratum_conte_formula_counterexample :
    let p : ℝ := 2
    let β : ℝ := 1 / 2
    let α : ℝ := 1 / 2
    let δQ : ℝ := 0
    (1 + (p - 1) * β) * (α * (2 - δQ) / 2) ^ 0 <
      (2 * ((1 - β) + α * β * p) / (1 - β) ^ 2) * (α * (2 - δQ) / 2) ^ 0 := by
  norm_num

/-- **Erratum 9 (`Example ex3`, `L1269–1274`)**: for $\varepsilon_0 = \sqrt{1/3}$,
$\varepsilon_1 = 1/2$ and $\varepsilon \in (0, 1/2)$,
$\sup_{u \in \{0, 1\}} \frac{1 - \varepsilon_u^2 \varepsilon}{1 + \varepsilon_u^2 \varepsilon} =
\frac{4 - \varepsilon}{4 + \varepsilon} > \frac{3 - \varepsilon}{3 + \varepsilon}$
(since $\varepsilon_1^2 = 1/4 < 1/3 = \varepsilon_0^2$). -/
theorem erratum_ex3_contraction_rate_counterexample {ε : ℝ} (hε₀ : 0 < ε) :
    (3 - ε) / (3 + ε) <
      max ((1 - (Real.sqrt (1 / 3)) ^ 2 * ε) / (1 + (Real.sqrt (1 / 3)) ^ 2 * ε))
        ((1 - (1 / 2 : ℝ) ^ 2 * ε) / (1 + (1 / 2 : ℝ) ^ 2 * ε)) ∧
    max ((1 - (Real.sqrt (1 / 3)) ^ 2 * ε) / (1 + (Real.sqrt (1 / 3)) ^ 2 * ε))
        ((1 - (1 / 2 : ℝ) ^ 2 * ε) / (1 + (1 / 2 : ℝ) ^ 2 * ε)) =
      (4 - ε) / (4 + ε) := by
  have hsq : (Real.sqrt (1 / 3)) ^ 2 = 1 / 3 := Real.sq_sqrt (by norm_num)
  rw [hsq]
  have h1 : (1 - (1 / 3 : ℝ) * ε) / (1 + (1 / 3 : ℝ) * ε) = (3 - ε) / (3 + ε) := by
    have hd1 : 1 + (1 / 3 : ℝ) * ε ≠ 0 := by linarith
    have hd2 : 3 + ε ≠ 0 := by linarith
    field_simp [hd1, hd2]
  have h2 : (1 - (1 / 2 : ℝ) ^ 2 * ε) / (1 + (1 / 2 : ℝ) ^ 2 * ε) = (4 - ε) / (4 + ε) := by
    have hd1 : 1 + (1 / 2 : ℝ) ^ 2 * ε ≠ 0 := by linarith
    have hd2 : 4 + ε ≠ 0 := by linarith
    field_simp [hd1, hd2]
    ring
  rw [h1, h2]
  have hlt : (3 - ε) / (3 + ε) < (4 - ε) / (4 + ε) := by
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  rw [max_eq_right hlt.le]
  exact ⟨hlt, rfl⟩

/-- **Erratum 10 (`Section 8.2`, `L1441`, `L1452`, `L1462`)**: dropping the factor $2$ in
$L^N \le \frac{1}{2}(\alpha(1 - \varepsilon))^N$ fails at $N = 0$ when $\kappa = 3/10$,
$\theta = 7/10$: for $z = \delta_1$ and
$z^* = \frac{\theta}{\theta + \kappa}\delta_0 + \frac{\kappa}{\theta + \kappa}\delta_1$,
we have $W_1(\delta_1, z^*) = \frac{\theta}{\theta + \kappa} = \frac{7}{10} > \frac{1}{2}$. -/
theorem erratum_machine_repair_half_factor_counterexample :
    let κ : ℝ := 3 / 10
    let θ : ℝ := 7 / 10
    let zStar : BeliefSpace BinaryState :=
      ⟨ENNReal.ofReal (θ / (θ + κ)) • Measure.dirac ⟨0⟩ +
        ENNReal.ofReal (κ / (θ + κ)) • Measure.dirac ⟨1⟩, by
        constructor
        simp only [add_apply, smul_apply, Measure.dirac_apply_of_mem (mem_univ _),
          smul_eq_mul, mul_one]
        rw [← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ θ / (θ + κ))
          (by norm_num : (0 : ℝ) ≤ κ / (θ + κ))]
        have hsum : θ / (θ + κ) + κ / (θ + κ) = 1 := by norm_num [κ, θ]
        rw [hsum, ENNReal.ofReal_one]⟩
    (1 / 2 : ℝ) < wassersteinOneDist (diracBelief ⟨1⟩) zStar := by
  intro κ θ zStar
  have hge : (7 / 10 : ℝ) ≤ wassersteinOneDist (diracBelief ⟨1⟩) zStar := by
    let f : BinaryState → ℝ := fun x ↦ (x.val.val : ℝ)
    have hlip : LipschitzWith 1 f := by
      rw [lipschitzWith_iff_dist_le_mul]
      intro x y
      fin_cases x <;> fin_cases y <;> simp [f, dist]
    have hint1 :
        ∫ x, f x ∂((diracBelief ⟨1⟩ : BeliefSpace BinaryState) : Measure BinaryState) = 1 := by
      simp [diracBelief_coe, f]
    have hcoe : (zStar : Measure BinaryState) =
        ENNReal.ofReal (θ / (θ + κ)) • Measure.dirac ⟨0⟩ +
          ENNReal.ofReal (κ / (θ + κ)) • Measure.dirac ⟨1⟩ := rfl
    have hint2 : ∫ x, f x ∂(zStar : Measure BinaryState) = 3 / 10 := by
      rw [hcoe, integral_add_measure
        (Integrable.smul_measure (integrable_dirac (by simp)) (by simp))
        (Integrable.smul_measure (integrable_dirac (by simp)) (by simp)),
        integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
      simp only [f, κ, θ, smul_eq_mul]
      rw [ENNReal.toReal_ofReal (by norm_num)]
      norm_num
    have hsub := abs_integral_sub_integral_le_mul_wassersteinOneDist (diracBelief ⟨1⟩) zStar hlip
    rw [hint1, hint2, NNReal.coe_one, one_mul] at hsub
    have habs : |(1 : ℝ) - 3 / 10| = 7 / 10 := by norm_num
    linarith
  linarith

/-- **Erratum 11 (`Theorem J_diff`, `L624`, and `Theorem J_diff_policy`, `L737`)**: conditioning
on $I_0^N$ in the left-hand side fails pointwise on positive-probability windows. On
`binaryResetObsPomdp` (which satisfies all parts of `MainAssumption` with $\alpha = 1 > 0$,
$K_1 = 1 > 0$, $\|c\|_\infty = 1$, $D = 1$) with $N = 0$, $\beta = 1/10$, $z_0^- = \delta_0$,
$z^* = \frac{1}{2}\delta_0 + \frac{1}{2}\delta_1$, and $I_0^0 = y_0 = 1$ (having positive
probability $\mathbb{P}^{z_0^-}(Y_0 = 1) = 1/10 > 0$), we have $\bar{L}_t^0 = 9/50$ for all
$t \ge 0$ and $\sum_{t=0}^\infty \beta^t \bar{L}_t^0 = 1/5$, giving series bounds $2/9$ and
$4/9$, whereas $|\tilde{J}_\beta^0(z_0^-, 1) - J_\beta^*(z_0^-, 1)| = 1019/1800 > 2/9$ and
$|J_\beta(z_0^-, 1, \tilde{\phi}^0) - J_\beta^*(z_0^-, 1)| = 91/90 > 4/9$. -/
theorem erratum_j_diff_conditional_counterexample :
    let m := binaryResetObsPomdp
    let h := mainAssumption_binaryResetObs
    let z₀ : BeliefSpace BinaryState := diracBelief ⟨0⟩
    let zStar : BeliefSpace BinaryState := halfBinaryBelief
    let I₁ : InfoWindow (Fin 2) (Fin 2) 0 := (fun _ ↦ 1, Fin.elim0)
    let β : ℝ := 1 / 10
    let bound :=
      ((h.costLip : ℝ) + (h.alpha : ℝ) * β * (h.costBound / (1 - β))) *
        ∑' t : ℕ, β ^ t * expectedWassersteinStability m z₀ zStar 0 t
    0 < initObsProb m z₀ 1 ∧
      bound < |extApproxValue m zStar β (z₀, I₁) - extOptimalValue m β h.costBound (z₀, I₁)| ∧
      2 * bound <
        |extWindowPolicyValue m zStar β h.costBound (z₀, I₁) -
          extOptimalValue m β h.costBound (z₀, I₁)| := by
  intro m h z₀ zStar I₁ β bound
  have hobs : 0 < initObsProb m z₀ 1 := by
    dsimp only [m, z₀]
    rw [initObsProb_resetObs_dirac0]
    norm_num
  have htsum : ∑' t : ℕ, β ^ t * expectedWassersteinStability m z₀ zStar 0 t = 1 / 5 := by
    simp only [m, z₀, zStar, expectedWassersteinStability_resetObs, tsum_mul_right]
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num [β]
  have hbound : bound = 2 / 9 := by
    dsimp only [bound, h, mainAssumption_binaryResetObs]
    rw [htsum]
    norm_num [β]
  have happrox : extApproxValue m zStar β (z₀, I₁) = 1019 / 1800 := by
    change approxOptimalValue binaryResetObsPomdp halfBinaryBelief (1 / 10) 0 (winZero 1) =
      1019 / 1800
    exact approxOptimalValue_resetObs_half.2
  have hopt : extOptimalValue m β h.costBound (z₀, I₁) = 0 := by
    change optimalBeliefValue binaryResetObsPomdp (1 / 10) 1
      (windowBelief binaryResetObsPomdp (diracBelief ⟨0⟩) (winZero 1)) = 0
    rw [windowBelief_zero, bayesFilter0_resetObs_dirac0]
    exact optimalBeliefValue_resetObs_dirac0
  have hpol : extWindowPolicyValue m zStar β h.costBound (z₀, I₁) = 91 / 90 := by
    change extWindowPolicyValue binaryResetObsPomdp halfBinaryBelief (1 / 10) 1
      (diracBelief ⟨0⟩, winZero 1) = 91 / 90
    exact extWindowPolicyValue_resetObs_half_one
  refine ⟨hobs, ?_, ?_⟩
  · rw [hbound, happrox, hopt]
    norm_num
  · rw [hbound, hpol, hopt]
    norm_num

end ErrataTheorems

end Papers.arxiv_2409_04351
