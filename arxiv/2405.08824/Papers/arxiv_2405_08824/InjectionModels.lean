module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Schuett, "Application of
   Stochastic Control Algorithms for the Improvement of the Electron Injection Efficiency of
   BESSY II", arXiv:2405.08824 (v1), https://arxiv.org/abs/2405.08824v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import TauCeti.MeasureTheory.MeasurableSpace.Option
public import Papers.arxiv_2405_08824.FastSimulation
public import Papers.arxiv_2405_08824.KickerPhysics
public import Papers.arxiv_2405_08824.NeuralNetworks
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Tactic.FinCases
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# The Four BESSY II Injection Control Models and Post-Kick Passive Invariance

This module formalizes all four stochastic control models of the BESSY II electron injection
process from Chapter 4 (`Problem Modelling`, Section 4.2) of `arXiv:2405.08824v1`, verifies upper
reward integrability `(A_N)` for every model, instantiates the ReLU convolutional histogram
encoder from Section 5.2.2, and proves that the post-kick regimes of the multi-round models satisfy
`FiniteHorizonMDP.IsPostKickPassiveSet` and the early-stopping value-function equivalence from
Section 5.1.2.2.

All results are proved under standard Lean axioms.

## Main declarations

* **Model 1 (Distribution-history MDP, `N = 1000`)**:
  `Papers.arxiv_2405_08824.DistRoundEntry`, `Papers.arxiv_2405_08824.DistHistoryState`,
  `Papers.arxiv_2405_08824.distActiveRound`, `Papers.arxiv_2405_08824.distTruncatedDensity`,
  `Papers.arxiv_2405_08824.distTerminalReward`,
  `Papers.arxiv_2405_08824.distributionInjectionMDP`,
  `Papers.arxiv_2405_08824.isUpperRewardIntegrable_distributionInjectionMDP`.
* **Model 2 (Single-electron MDP, `N = 1000`)**:
  `Papers.arxiv_2405_08824.SingleElectronState`, `Papers.arxiv_2405_08824.singleElectronStep`,
  `Papers.arxiv_2405_08824.singleElectronTerminalReward`,
  `Papers.arxiv_2405_08824.singleElectronMDP`,
  `Papers.arxiv_2405_08824.isUpperRewardIntegrable_singleElectronMDP`,
  `Papers.arxiv_2405_08824.singleElectronMDP_p_eq_of_kickerUsed`,
  `Papers.arxiv_2405_08824.isPostKickPassiveSet_singleElectronMDP`,
  `Papers.arxiv_2405_08824.singleElectronActivates`,
  `Papers.arxiv_2405_08824.singleElectronMDP_policyValueReal_earlyStopped`.
* **Model 3 (1000-electron POMDP, `N = 1000`)**:
  `Papers.arxiv_2405_08824.ElectronCloud`, `Papers.arxiv_2405_08824.ThousandObsState`,
  `Papers.arxiv_2405_08824.ThousandHidState`, `Papers.arxiv_2405_08824.survivingCount`,
  `Papers.arxiv_2405_08824.survivingCountReal`,
  `Papers.arxiv_2405_08824.survivingEmpiricalMean`,
  `Papers.arxiv_2405_08824.inHistogramBin`, `Papers.arxiv_2405_08824.electronHistogram51`,
  `Papers.arxiv_2405_08824.bessyInitialCov`,
  `Papers.arxiv_2405_08824.bessyInitialCovFromStd`,
  `Papers.arxiv_2405_08824.thousandHidStep`,
  `Papers.arxiv_2405_08824.thousandInitialMeasure`,
  `Papers.arxiv_2405_08824.thousandTerminalReward`,
  `Papers.arxiv_2405_08824.thousandElectronPOMDP`,
  `Papers.arxiv_2405_08824.thousandElectronReLUCNNPOMDP`,
  `Papers.arxiv_2405_08824.isUpperRewardIntegrable_thousandElectronPOMDP`,
  `Papers.arxiv_2405_08824.isPostKickPassiveSet_thousandElectronPOMDP`.
* **Model 4 (One-step 1000-electron POMDP, `N = 1`)**:
  `Papers.arxiv_2405_08824.OneStepObsState`, `Papers.arxiv_2405_08824.OneStepHidState`,
  `Papers.arxiv_2405_08824.scaledRoundParam`,
  `Papers.arxiv_2405_08824.bernoulliRoundWeight`, `Papers.arxiv_2405_08824.bernoulliRoundPMF`,
  `Papers.arxiv_2405_08824.bernoulliRoundPMF_expectation`,
  `Papers.arxiv_2405_08824.oneStepActionSchedule`,
  `Papers.arxiv_2405_08824.oneStepRollout`,
  `Papers.arxiv_2405_08824.oneStepThousandElectronPOMDP`,
  `Papers.arxiv_2405_08824.oneStepThousandElectronReLUCNNPOMDP`,
  `Papers.arxiv_2405_08824.isUpperRewardIntegrable_oneStepThousandElectronPOMDP`.

## Source correspondence

* Section 4.2 (`main.tex` lines 1694–1790): Model 1
  (`distributionInjectionMDP`).
* Section 4.2.1 (`main.tex` lines 1795–1836): Model 2
  (`singleElectronMDP`).
* Section 4.2.2 (`main.tex` lines 1838–1900) and Section 5.2.2
  (`main.tex` lines 2212–2237): Model 3 (`thousandElectronPOMDP`
  and `thousandElectronReLUCNNPOMDP`).
* Section 4.2.3 (`main.tex` lines 1902–1968) and Section 5.2.3 (`main.tex` line 2312): Model 4
  (`oneStepThousandElectronPOMDP` and `oneStepThousandElectronReLUCNNPOMDP`).
* Section 5.1.2.2 (`main.tex` lines 2098–2116): post-kick passive-set invariance and early
  stopping instantiated on the BESSY II models.

## Formalization Notes

* **Model 1** (`main.tex` lines 1700–1788):
  (i) entrywise Gaussian noise `ε_t^Σ ∈ ℝ^{2,2}` (`L1708, L1711`) can break symmetry and positive
  definiteness required by the 2D Gaussian density `L1671`
  (`distCovNoise_not_symm_posDef_counterexample`, guarded by `{S | S.PosDef}.indicator`);
  (ii) `L1700` indexes `m ∈ {0, …, 999}` (`1000` entries) and `L1713` shifts to `(μ_1, …, μ_{t+1})`
  dropping round `0`, inconsistent with `t = 1000` and `L1731`'s `1001`-times truncation
  (`distStateSlotCount_counterexample`);
  (iii) `L1782` writes `f^t` (`t` truncations) whereas `L1731, L1749, L1758` accumulate `t + 1`
  truncations starting with `f^1` at round `0` (`distTruncatedCount_zero_counterexample`).
* **Model 2** (`main.tex` lines 1800, 1809, 1822): initializing
  `r_0 = 1` (`L1822`) with `r_{t+1} = r_t + 1` (`L1809`) overflows `{0, …, 1000}` (`L1800`) to
  `r_{1000} = 1001` (`singleElectron_round_overflow_counterexample`; clamped via `min (r + 1) H`).
* **Model 3 / Model 4 vs Section 5.1.1** (`main.tex` lines 1880–1887, 1948–1952, 2044):
  Sections 4.2.2–4.2.3 put `σ_x = 0.00112`, `σ_px = 6.29e-5` on the diagonal of covariance `Σ`
  rather than `σ_x^2, σ_px^2` (`bessyInitialCov_ne_sq_std_counterexample`,
  `bessyInitialCovFromStd`).
* **Model 4** (`main.tex` lines 1907, 1922, 1934, 1944):
  `L1944` writes `s_0 = (((x_l, p_{x,l}), 0)_{l=1}^{1000}, 0)` with an extra trailing latch outside
  `E_Y = (ℝ² × {0,1})^{1000}` (`oneStep_initial_state_dimension_mismatch`), `L1922` ranges over
  `{0, …, 1000} \ {r}` instead of the `1000` transition rounds `{0, …, 999}`, and `L1934`
  writes `μ_{t+1}` inside the time-`t` observable specification.
-/

public section

namespace Papers.arxiv_2405_08824

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal Matrix RealInnerProductSpace

private lemma measurable_matrix {α m n : Type*} [MeasurableSpace α] {f : α → Matrix m n ℝ}
    (hf : ∀ i j, Measurable fun a ↦ f a i j) : Measurable f :=
  Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ hf i j

private lemma measurable_fin_dispatch {α : Type*} (β : Type*) [MeasurableSpace α]
    [MeasurableSpace β] {K : ℕ} (idx : α → Fin K) (hidx : Measurable idx) (F : Fin K → α → β)
    (hF : ∀ k, Measurable (F k)) : Measurable (fun a ↦ F (idx a) a) := fun B hB ↦ by
  have heq : (fun a ↦ F (idx a) a) ⁻¹' B = ⋃ k : Fin K, ({a | idx a = k} ∩ F k ⁻¹' B) := by
    ext a; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨idx a, rfl, h⟩, fun ⟨k, hk, h⟩ ↦ hk ▸ h⟩
  rw [heq]; exact MeasurableSet.iUnion fun k ↦
    ((measurableSet_singleton k).preimage hidx).inter (hF k hB)

@[fun_prop] private lemma measurable_phaseVec₂ {α : Type*} [MeasurableSpace α] {f g : α → ℝ}
    (hf : Measurable f) (hg : Measurable g) : Measurable (fun a ↦ phaseVec (f a) (g a)) :=
  measurable_phaseVec.comp (hf.prodMk hg)

@[fun_prop] private lemma measurable_phaseCoord {α : Type*} [MeasurableSpace α] {f : α → PhasePoint}
    (hf : Measurable f) (i : Fin 2) : Measurable (fun a ↦ f a i) :=
  (((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)).measurable).comp hf

@[fun_prop] private lemma measurable_effectiveKick₃ {α : Type*} [MeasurableSpace α]
    {fa fε : α → ℝ} {fk : α → Bool} (ha : Measurable fa) (hε : Measurable fε) (hk : Measurable fk) :
    Measurable (fun x ↦ effectiveKick (fa x) (fε x) (fk x)) := by
  simp_rw [effectiveKick_def, noisyKickAction_def]
  exact Measurable.ite ((measurableSet_singleton true).preimage hk) measurable_const
    (Measurable.ite ((measurableSet_singleton (0 : ℝ)).compl.preimage ha)
      (ha.add hε) measurable_const)

@[fun_prop] private lemma measurable_nextKickerUsed₂ {α : Type*} [MeasurableSpace α]
    {fk : α → Bool} {fa : α → ℝ} (hk : Measurable fk) (ha : Measurable fa) :
    Measurable (fun x ↦ nextKickerUsed (fk x) (fa x)) := by
  simp_rw [nextKickerUsed_def]
  have hne : Measurable (fun a : ℝ ↦ decide (a ≠ 0)) := measurable_to_countable' fun b ↦ by
    cases b
    · convert measurableSet_singleton (0 : ℝ); ext a; simp
    · convert (measurableSet_singleton (0 : ℝ)).compl; ext a; simp
  exact (measurable_of_countable (fun p : Bool × Bool ↦ p.1 || p.2)).comp (hk.prodMk (hne.comp ha))

@[fun_prop] private lemma measurable_septumHitNext₂ {α : Type*} [MeasurableSpace α]
    {fi : α → Bool} {fx : α → ℝ} (hi : Measurable fi) (hx : Measurable fx) :
    Measurable (fun a ↦ septumHitNext (fi a) (fx a)) := by
  simp_rw [septumHitNext_def]
  have hge : Measurable (fun x : ℝ ↦ decide (septumPositionMm ≤ x)) :=
    measurable_to_countable' fun b ↦ by
      cases b
      · convert measurableSet_Iio (a := septumPositionMm); ext x; simp
      · convert measurableSet_Ici (a := septumPositionMm); ext x; simp
  exact (measurable_of_countable (fun p : Bool × Bool ↦ p.1 || p.2)).comp (hi.prodMk (hge.comp hx))

private noncomputable def pushNoiseKernel {S W E : Type*} [MeasurableSpace S] [MeasurableSpace W]
    [MeasurableSpace E] (μW : Measure W) (step : S × W → E) : Kernel S E :=
  (Kernel.id ×ₖ Kernel.const S μW).map step

private lemma isMarkovKernel_pushNoise {S W E : Type*} [MeasurableSpace S] [MeasurableSpace W]
    [MeasurableSpace E] (μW : Measure W) [IsProbabilityMeasure μW] {step : S × W → E}
    (hstep : Measurable step) : IsMarkovKernel (pushNoiseKernel μW step) :=
  Kernel.IsMarkovKernel.map _ hstep

private lemma pushNoiseKernel_apply {S W E : Type*} [MeasurableSpace S] [MeasurableSpace W]
    [MeasurableSpace E] (μW : Measure W) [IsProbabilityMeasure μW] {step : S × W → E}
    (hstep : Measurable step) (s : S) :
    pushNoiseKernel μW step s = μW.map (fun w ↦ step (s, w)) := by
  rw [pushNoiseKernel, Kernel.map_apply _ hstep, Kernel.prod_apply, Kernel.id_apply,
    Kernel.const_apply, Measure.dirac_prod, Measure.map_map hstep measurable_prodMk_left]; rfl

/-! ### 1. Model 1: Distribution-History Injection MDP (`N = 1000`) -/

/-- Per-round distribution entry `(μ_t, S_t, k_t)` recording beam mean, covariance, and latch. -/
abbrev DistRoundEntry : Type := PhasePoint × Matrix (Fin 2) (Fin 2) ℝ × Bool

/-- Distribution-history state space `Fin 1001 → Option DistRoundEntry` for horizon `N = 1000`. -/
abbrev DistHistoryState : Type := Fin 1001 → Option DistRoundEntry

private abbrev DistState (H : ℕ) : Type := Fin (H + 1) → Option DistRoundEntry
private abbrev DistStepIn (H : ℕ) : Type :=
  (DistState H × ActionInterval) × (ℝ × PhasePoint × Matrix (Fin 2) (Fin 2) ℝ)
private abbrev DistTransitionMap := ℝ → PhasePoint → Matrix (Fin 2) (Fin 2) ℝ → PhasePoint
private abbrev DistCovTransitionMap :=
  ℝ → PhasePoint → Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ
private abbrev DistTruncMap :=
  PhasePoint → Matrix (Fin 2) (Fin 2) ℝ → PhasePoint → Matrix (Fin 2) (Fin 2) ℝ →
    PhasePoint → PhasePoint
private abbrev DistTruncIn : Type :=
  PhasePoint × Matrix (Fin 2) (Fin 2) ℝ × PhasePoint × Matrix (Fin 2) (Fin 2) ℝ × PhasePoint

private noncomputable def activeRoundAux {H : ℕ} : ℕ → DistState H → Fin (H + 1)
  | 0, _ => 0
  | m + 1, s => if hm : m + 1 < H + 1 then
      if (s ⟨m + 1, hm⟩).isSome then ⟨m + 1, hm⟩ else activeRoundAux m s else activeRoundAux m s

/-- Active round index `t ∈ {0, …, H}` of a distribution history state `s`. -/
noncomputable def distActiveRound {H : ℕ} (s : Fin (H + 1) → Option DistRoundEntry) :
    Fin (H + 1) := activeRoundAux H s

private lemma measurable_distActiveRound {H : ℕ} : Measurable (distActiveRound (H := H)) := by
  suffices ∀ m : ℕ, Measurable (activeRoundAux (H := H) m) from this H
  intro m; induction m with
  | zero => exact measurable_const
  | succ m ih =>
    dsimp only [activeRoundAux]; split_ifs with hm
    · have his : Measurable (fun o : Option DistRoundEntry ↦ o.isSome) :=
        Option.measurable_iff.mpr measurable_const
      exact Measurable.ite
        ((his.comp (measurable_pi_apply (⟨m + 1, hm⟩ : Fin (H + 1))))
          (measurableSet_singleton true)) measurable_const ih
    · exact ih

private noncomputable def distEntryAt {H : ℕ} (s : DistState H) (j : Fin (H + 1)) :
    DistRoundEntry := (s j).getD (0, 1, false)

@[fun_prop] private lemma measurable_distEntryAt {H : ℕ} (j : Fin (H + 1)) :
    Measurable (fun s : DistState H ↦ distEntryAt s j) := by
  have heq : (fun opt : Option DistRoundEntry ↦ opt.getD (0, 1, false)) =
      fun opt ↦ opt.elim (0, 1, false) id := funext fun opt ↦ by cases opt <;> rfl
  exact ((show Measurable (fun opt : Option DistRoundEntry ↦ opt.getD (0, 1, false)) by
    rw [heq]; exact Option.measurable_elim _ measurable_id)).comp (measurable_pi_apply j)

private noncomputable def truncSeqAt {H : ℕ} (T_y T_z : DistTruncMap) (s : DistState H) :
    (m : ℕ) → m ≤ H → (Fin (m + 1) → PhasePoint) × (Fin (m + 1) → PhasePoint)
  | 0, _ => (fun _ ↦ phaseVec septumPositionMm 0, fun _ ↦ phaseVec 1 0)
  | m + 1, hm =>
      let prev := truncSeqAt T_y T_z s m (by omega)
      let e0 := distEntryAt s ⟨m, by omega⟩; let e1 := distEntryAt s ⟨m + 1, by omega⟩
      (Fin.snoc (fun k ↦ T_y e0.1 e0.2.1 e1.1 e1.2.1 (prev.1 k)) (phaseVec septumPositionMm 0),
       Fin.snoc (fun k ↦ T_z e0.1 e0.2.1 e1.1 e1.2.1 (prev.2 k)) (phaseVec (-1) 0))

private lemma measurable_truncSeqAt {H : ℕ} {T_y T_z : DistTruncMap}
    (hTy : Measurable (fun q : DistTruncIn ↦ T_y q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2))
    (hTz : Measurable (fun q : DistTruncIn ↦ T_z q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2))
    (m : ℕ) (hm : m ≤ H) : Measurable (fun s : DistState H ↦ truncSeqAt T_y T_z s m hm) := by
  induction m with
  | zero => exact measurable_const
  | succ m ih =>
    have hprev := ih (by omega)
    refine (Measurable.of_eval fun i : Fin (m + 2) ↦ ?_).prodMk
      (Measurable.of_eval fun i : Fin (m + 2) ↦ ?_)
    · refine Fin.lastCases (by simp only [Fin.snoc_last]; exact measurable_const) (fun k ↦ ?_) i
      simp only [Fin.snoc_castSucc]; refine hTy.comp (f := fun s : DistState H ↦
        ((distEntryAt s ⟨m, by omega⟩).1, (distEntryAt s ⟨m, by omega⟩).2.1,
          (distEntryAt s ⟨m + 1, by omega⟩).1, (distEntryAt s ⟨m + 1, by omega⟩).2.1,
          (truncSeqAt T_y T_z s m (by omega)).1 k)) (by fun_prop)
    · refine Fin.lastCases (by simp only [Fin.snoc_last]; exact measurable_const) (fun k ↦ ?_) i
      simp only [Fin.snoc_castSucc]; refine hTz.comp (f := fun s : DistState H ↦
        ((distEntryAt s ⟨m, by omega⟩).1, (distEntryAt s ⟨m, by omega⟩).2.1,
          (distEntryAt s ⟨m + 1, by omega⟩).1, (distEntryAt s ⟨m + 1, by omega⟩).2.1,
          (truncSeqAt T_y T_z s m (by omega)).2 k)) (by fun_prop)

private lemma measurable_joint_posDef_pdfReal
    [DecidablePred fun S : Matrix (Fin 2) (Fin 2) ℝ ↦ S.PosDef] :
    Measurable (fun q : PhasePoint × Matrix (Fin 2) (Fin 2) ℝ × PhasePoint ↦
      if q.2.1.PosDef then multivariateGaussianPDFReal q.1 q.2.1 q.2.2 else 0) := by
  let Q := PhasePoint × Matrix (Fin 2) (Fin 2) ℝ × PhasePoint
  have hposSet : MeasurableSet {q : Q | q.2.1.PosDef} :=
    TauCeti.measurableSet_setOfPred_posDef.preimage (measurable_fst.comp measurable_snd)
  have hdet : Measurable (fun S : Matrix (Fin 2) (Fin 2) ℝ ↦ S.det) :=
    (Continuous.matrix_det continuous_id).measurable
  have hinv : Measurable (fun S : Matrix (Fin 2) (Fin 2) ℝ ↦ S⁻¹) := by
    rw [show (fun S : Matrix (Fin 2) (Fin 2) ℝ ↦ S⁻¹) = fun S ↦ S.det⁻¹ • S.adjugate from
      funext fun S ↦ by ext i j; rw [Matrix.inv_def, Ring.inverse_eq_inv']]
    exact (measurable_inv.comp hdet).smul (Continuous.matrix_adjugate continuous_id).measurable
  have hlin : Measurable (fun p : Matrix (Fin 2) (Fin 2) ℝ × PhasePoint ↦
      p.1.toEuclideanLin p.2) := by
    refine ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)).measurable
    exact continuous_finsetSum Finset.univ fun j _ ↦
      ((continuous_apply_apply i j).comp continuous_fst).mul
        ((continuous_apply j).comp ((PiLp.continuous_ofLp 2 _).comp continuous_snd))
  have hquad : Measurable (fun q : Q ↦ ⟪q.2.2 - q.1, q.2.1⁻¹.toEuclideanLin (q.2.2 - q.1)⟫) :=
    continuous_inner.measurable.comp ((by fun_prop : Measurable fun q : Q ↦ q.2.2 - q.1).prodMk
      (hlin.comp ((hinv.comp (measurable_fst.comp measurable_snd)).prodMk (by fun_prop))))
  let alt : Q → ℝ := fun q ↦
    (2 * Real.pi) ^ (-(Fintype.card (Fin 2) : ℝ) / 2) * (Real.sqrt q.2.1.det)⁻¹ *
      Real.exp (-⟪q.2.2 - q.1, q.2.1⁻¹.toEuclideanLin (q.2.2 - q.1)⟫ / 2)
  have halt : Measurable alt :=
    (measurable_const.mul (measurable_inv.comp
      (Real.continuous_sqrt.measurable.comp (hdet.comp (measurable_fst.comp measurable_snd))))).mul
      (Real.measurable_exp.comp (hquad.neg.div_const 2))
  have heq : (fun q : Q ↦
      if q.2.1.PosDef then multivariateGaussianPDFReal q.1 q.2.1 q.2.2 else 0) =
      fun q ↦ if q ∈ {q : Q | q.2.1.PosDef} then alt q else 0 := by
    ext q; simp only [Set.mem_ofPred_eq]; split_ifs with hpd
    · rw [congr_fun (multivariateGaussianPDFReal_def q.1 q.2.1) q.2.2]
      have hrpow : q.2.1.det ^ (-(1 : ℝ) / 2) = (Real.sqrt q.2.1.det)⁻¹ := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hpd.det_pos.le]; congr 1; ring
      dsimp only [alt]; rw [hrpow]
    · rfl
  rw [heq]; exact Measurable.ite hposSet halt measurable_const

/-- Iterated truncated density `T^g(s)` of a distribution-history state `s` at active round `t`. -/
noncomputable def distTruncatedDensity {H : ℕ}
    (T_y T_z : PhasePoint → Matrix (Fin 2) (Fin 2) ℝ →
      PhasePoint → Matrix (Fin 2) (Fin 2) ℝ → PhasePoint → PhasePoint)
    (s : Fin (H + 1) → Option DistRoundEntry) (x : PhasePoint) : ℝ :=
  let t := distActiveRound s; let e := distEntryAt s t
  let yz := truncSeqAt T_y T_z s t.val (Nat.le_of_lt_succ t.isLt)
  {S : Matrix (Fin 2) (Fin 2) ℝ | S.PosDef}.indicator
    (fun S ↦ truncNormalIter (t.val + 1) e.1 S yz.1 yz.2 x) e.2.1

/-- For every history state `s`, `distTruncatedDensity T_y T_z s` is integrable over `ℝ²`. -/
theorem integrable_distTruncatedDensity {H : ℕ}
    (T_y T_z : PhasePoint → Matrix (Fin 2) (Fin 2) ℝ →
      PhasePoint → Matrix (Fin 2) (Fin 2) ℝ → PhasePoint → PhasePoint)
    (s : Fin (H + 1) → Option DistRoundEntry) :
    Integrable (distTruncatedDensity T_y T_z s) volume := by
  unfold distTruncatedDensity; by_cases hpos : (distEntryAt s (distActiveRound s)).2.1.PosDef
  · simp only [Set.mem_ofPred_eq, hpos, Set.indicator_of_mem]
    exact integrable_truncNormalIter _ _ hpos _ _
  · simp only [Set.mem_ofPred_eq, hpos, not_false_eq_true, Set.indicator_of_notMem]
    exact integrable_zero _ _ _

/-- Terminal reward `g(s) = ∫_{ℝ²} (T^g(s))(x) dx` of the distribution-history injection model. -/
noncomputable def distTerminalReward {H : ℕ}
    (T_y T_z : PhasePoint → Matrix (Fin 2) (Fin 2) ℝ →
      PhasePoint → Matrix (Fin 2) (Fin 2) ℝ → PhasePoint → PhasePoint)
    (s : Fin (H + 1) → Option DistRoundEntry) : ℝ := ∫ x, distTruncatedDensity T_y T_z s x

theorem distTerminalReward_def {H : ℕ}
    (T_y T_z : PhasePoint → Matrix (Fin 2) (Fin 2) ℝ →
      PhasePoint → Matrix (Fin 2) (Fin 2) ℝ → PhasePoint → PhasePoint)
    (s : Fin (H + 1) → Option DistRoundEntry) :
    distTerminalReward T_y T_z s = ∫ x, distTruncatedDensity T_y T_z s x := by rfl

/-- The survival mass `distTerminalReward T_y T_z s` lies in `[0, 1]`. -/
theorem distTerminalReward_mem_Icc {H : ℕ}
    (T_y T_z : PhasePoint → Matrix (Fin 2) (Fin 2) ℝ →
      PhasePoint → Matrix (Fin 2) (Fin 2) ℝ → PhasePoint → PhasePoint)
    (s : Fin (H + 1) → Option DistRoundEntry) :
    distTerminalReward T_y T_z s ∈ Set.Icc (0 : ℝ) 1 := by
  rw [distTerminalReward_def]; unfold distTruncatedDensity
  by_cases hpos : (distEntryAt s (distActiveRound s)).2.1.PosDef
  · simp only [Set.mem_ofPred_eq, hpos, Set.indicator_of_mem]
    exact integral_truncNormalIter_mem_Icc _ _ hpos _ _
  · simp only [Set.mem_ofPred_eq, hpos, not_false_eq_true, Set.indicator_of_notMem, integral_zero]
    norm_num

private lemma measurable_distTerminalReward {H : ℕ} {T_y T_z : DistTruncMap}
    (hTy : Measurable (fun q : DistTruncIn ↦ T_y q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2))
    (hTz : Measurable (fun q : DistTruncIn ↦ T_z q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)) :
    Measurable (distTerminalReward (H := H) T_y T_z) := by
  classical
  have heq_r : distTerminalReward (H := H) T_y T_z = fun s ↦ ∫ x,
      if (distEntryAt s (distActiveRound s)).2.1.PosDef then
        truncNormalIter ((distActiveRound s).val + 1) (distEntryAt s (distActiveRound s)).1
          (distEntryAt s (distActiveRound s)).2.1
          (truncSeqAt T_y T_z s (distActiveRound s).val
            (Nat.le_of_lt_succ (distActiveRound s).isLt)).1
          (truncSeqAt T_y T_z s (distActiveRound s).val
            (Nat.le_of_lt_succ (distActiveRound s).isLt)).2 x else 0 := by
    ext s; rw [distTerminalReward_def]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    unfold distTruncatedDensity; dsimp only
    by_cases hpos : (distEntryAt s (distActiveRound s)).2.1.PosDef <;> simp [hpos]
  rw [heq_r]
  refine measurable_fin_dispatch ℝ distActiveRound measurable_distActiveRound
    (fun t s ↦ ∫ x, if (distEntryAt s t).2.1.PosDef then
      truncNormalIter (t.val + 1) (distEntryAt s t).1 (distEntryAt s t).2.1
        (truncSeqAt T_y T_z s t.val (Nat.le_of_lt_succ t.isLt)).1
        (truncSeqAt T_y T_z s t.val (Nat.le_of_lt_succ t.isLt)).2 x else 0) fun t ↦ ?_
  have hyz := measurable_truncSeqAt (H := H) hTy hTz t.val (Nat.le_of_lt_succ t.isLt)
  have hallSet : MeasurableSet {sx : DistState H × PhasePoint | ∀ k : Fin (t.val + 1),
      0 < ⟪sx.2 - (truncSeqAt T_y T_z sx.1 t.val (Nat.le_of_lt_succ t.isLt)).1 k,
        (truncSeqAt T_y T_z sx.1 t.val (Nat.le_of_lt_succ t.isLt)).2 k⟫} := by
    rw [show {sx : DistState H × PhasePoint | ∀ k : Fin (t.val + 1),
        0 < ⟪sx.2 - (truncSeqAt T_y T_z sx.1 t.val (Nat.le_of_lt_succ t.isLt)).1 k,
          (truncSeqAt T_y T_z sx.1 t.val (Nat.le_of_lt_succ t.isLt)).2 k⟫} =
      ⋂ k : Fin (t.val + 1), {sx |
        0 < ⟪sx.2 - (truncSeqAt T_y T_z sx.1 t.val (Nat.le_of_lt_succ t.isLt)).1 k,
          (truncSeqAt T_y T_z sx.1 t.val (Nat.le_of_lt_succ t.isLt)).2 k⟫} by ext sx; simp]
    refine MeasurableSet.iInter fun k ↦ measurableSet_lt measurable_const ?_
    exact continuous_inner.measurable.comp (show Measurable fun sx : DistState H × PhasePoint ↦
      (sx.2 - (truncSeqAt T_y T_z sx.1 t.val (Nat.le_of_lt_succ t.isLt)).1 k,
        (truncSeqAt T_y T_z sx.1 t.val (Nat.le_of_lt_succ t.isLt)).2 k) by fun_prop)
  have hpdf := measurable_joint_posDef_pdfReal.comp
    (show Measurable fun sx : DistState H × PhasePoint ↦
      ((distEntryAt sx.1 t).1, (distEntryAt sx.1 t).2.1, sx.2) by fun_prop)
  have hjoint : Measurable (fun sx : DistState H × PhasePoint ↦ if (distEntryAt sx.1 t).2.1.PosDef
      then truncNormalIter (t.val + 1) (distEntryAt sx.1 t).1 (distEntryAt sx.1 t).2.1
        (truncSeqAt T_y T_z sx.1 t.val (Nat.le_of_lt_succ t.isLt)).1
        (truncSeqAt T_y T_z sx.1 t.val (Nat.le_of_lt_succ t.isLt)).2 sx.2 else 0) := by
    rw [show (fun sx : DistState H × PhasePoint ↦ if (distEntryAt sx.1 t).2.1.PosDef then
        truncNormalIter (t.val + 1) (distEntryAt sx.1 t).1 (distEntryAt sx.1 t).2.1
          (truncSeqAt T_y T_z sx.1 t.val (Nat.le_of_lt_succ t.isLt)).1
          (truncSeqAt T_y T_z sx.1 t.val (Nat.le_of_lt_succ t.isLt)).2 sx.2 else 0) =
        fun sx ↦ if sx ∈ {sx : DistState H × PhasePoint | ∀ k : Fin (t.val + 1),
            0 < ⟪sx.2 - (truncSeqAt T_y T_z sx.1 t.val (Nat.le_of_lt_succ t.isLt)).1 k,
              (truncSeqAt T_y T_z sx.1 t.val (Nat.le_of_lt_succ t.isLt)).2 k⟫}
          then (if (distEntryAt sx.1 t).2.1.PosDef then
            multivariateGaussianPDFReal (distEntryAt sx.1 t).1 (distEntryAt sx.1 t).2.1 sx.2 else 0)
          else 0 by
        ext sx; rw [truncNormalIter_eq_ite_forall]
        by_cases hp : (distEntryAt sx.1 t).2.1.PosDef <;> simp [hp]]
    exact Measurable.ite hallSet hpdf measurable_const
  exact hjoint.stronglyMeasurable.integral_prod_right'.measurable

private noncomputable def distStep {H : ℕ}
    (T_mu : DistTransitionMap) (T_Sigma : DistCovTransitionMap)
    (sa : DistState H × ActionInterval)
    (ε : ℝ × PhasePoint × Matrix (Fin 2) (Fin 2) ℝ) : DistState H :=
  let t := distActiveRound sa.1; let e := distEntryAt sa.1 t
  let aEff := effectiveKick (sa.2 : ℝ) ε.1 e.2.2
  Function.update sa.1 ⟨min (t.val + 1) H, by omega⟩
    (some (T_mu aEff e.1 e.2.1 + ε.2.1, T_Sigma aEff e.1 e.2.1 + ε.2.2,
      nextKickerUsed e.2.2 (sa.2 : ℝ)))

private lemma measurable_distStep {H : ℕ}
    {T_mu : DistTransitionMap} {T_Sigma : DistCovTransitionMap}
    (hTmu : Measurable (fun q : ℝ × PhasePoint × Matrix (Fin 2) (Fin 2) ℝ ↦ T_mu q.1 q.2.1 q.2.2))
    (hTSigma : Measurable (fun q : ℝ × PhasePoint × Matrix (Fin 2) (Fin 2) ℝ ↦
      T_Sigma q.1 q.2.1 q.2.2)) :
    Measurable (Function.uncurry (distStep (H := H) T_mu T_Sigma)) := by
  refine measurable_fin_dispatch (DistState H) (fun p : DistStepIn H ↦ distActiveRound p.1.1)
    (measurable_distActiveRound.comp (measurable_fst.comp measurable_fst))
    (fun t p ↦ let e := distEntryAt p.1.1 t; let aEff := effectiveKick (p.1.2 : ℝ) p.2.1 e.2.2
      Function.update p.1.1 ⟨min (t.val + 1) H, by omega⟩
        (some (T_mu aEff e.1 e.2.1 + p.2.2.1, T_Sigma aEff e.1 e.2.1 + p.2.2.2,
          nextKickerUsed e.2.2 (p.1.2 : ℝ)))) fun t ↦ ?_
  have hargs : Measurable (fun p : DistStepIn H ↦
      (effectiveKick (p.1.2 : ℝ) p.2.1 (distEntryAt p.1.1 t).2.2,
        (distEntryAt p.1.1 t).1, (distEntryAt p.1.1 t).2.1)) := by fun_prop
  have hmatAdd : Measurable (fun p : DistStepIn H ↦
      T_Sigma (effectiveKick (p.1.2 : ℝ) p.2.1 (distEntryAt p.1.1 t).2.2)
        (distEntryAt p.1.1 t).1 (distEntryAt p.1.1 t).2.1 + p.2.2.2) :=
    measurable_matrix fun i j ↦
      ((((measurable_pi_apply j).comp (measurable_pi_apply i)).comp (hTSigma.comp hargs)).add
        (by fun_prop))
  have hmuAdd : Measurable (fun p : DistStepIn H ↦
      T_mu (effectiveKick (p.1.2 : ℝ) p.2.1 (distEntryAt p.1.1 t).2.2)
        (distEntryAt p.1.1 t).1 (distEntryAt p.1.1 t).2.1 + p.2.2.1) :=
    (hTmu.comp hargs).add (by fun_prop)
  have hnew := Option.measurable_some.comp (hmuAdd.prodMk (hmatAdd.prodMk
    (show Measurable fun p : DistStepIn H ↦
      nextKickerUsed (distEntryAt p.1.1 t).2.2 (p.1.2 : ℝ) by fun_prop)))
  refine Measurable.of_eval fun j : Fin (H + 1) ↦ ?_
  by_cases hj : j = (⟨min (t.val + 1) H, by omega⟩ : Fin (H + 1))
  · convert hnew using 1; funext c; rw [hj, Function.update_self]; rfl
  · convert (show Measurable fun c : DistStepIn H ↦ c.1.1 j by fun_prop) using 1
    funext c; exact Function.update_of_ne hj _ _

private noncomputable def distNoiseLaw (va : ℝ≥0) (S_mu_noise : Matrix (Fin 2) (Fin 2) ℝ)
    (v_Sigma_noise : Fin 2 → Fin 2 → ℝ≥0) :
    Measure (ℝ × PhasePoint × Matrix (Fin 2) (Fin 2) ℝ) :=
  (gaussianReal 0 va).prod ((multivariateGaussian 0 S_mu_noise).prod
    ((Measure.pi fun i : Fin 2 ↦ Measure.pi fun j : Fin 2 ↦ gaussianReal 0 (v_Sigma_noise i j)).map
      Matrix.of))

private instance instIsProbDistNoiseLaw (va : ℝ≥0) (S_mu_noise : Matrix (Fin 2) (Fin 2) ℝ)
    (v_Sigma_noise : Fin 2 → Fin 2 → ℝ≥0) :
    IsProbabilityMeasure (distNoiseLaw va S_mu_noise v_Sigma_noise) := by
  have : IsProbabilityMeasure ((Measure.pi fun i : Fin 2 ↦ Measure.pi fun j : Fin 2 ↦
      gaussianReal 0 (v_Sigma_noise i j)).map Matrix.of) :=
    (Measure.isProbabilityMeasure_map_iff (continuous_matrix fun i j ↦
      (continuous_apply j).comp (continuous_apply i)).measurable.aemeasurable).mpr inferInstance
  rw [distNoiseLaw]; infer_instance

section Model1

variable (T_mu : ℝ → PhasePoint → Matrix (Fin 2) (Fin 2) ℝ → PhasePoint)
  (T_Sigma : ℝ → PhasePoint → Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ)
  (T_y T_z : PhasePoint → Matrix (Fin 2) (Fin 2) ℝ →
    PhasePoint → Matrix (Fin 2) (Fin 2) ℝ → PhasePoint → PhasePoint)
  (hTmu : Measurable (fun q : ℝ × PhasePoint × Matrix (Fin 2) (Fin 2) ℝ ↦ T_mu q.1 q.2.1 q.2.2))
  (hTSigma : Measurable (fun q : ℝ × PhasePoint × Matrix (Fin 2) (Fin 2) ℝ ↦
    T_Sigma q.1 q.2.1 q.2.2))
  (hTy : Measurable (fun q :
      PhasePoint × Matrix (Fin 2) (Fin 2) ℝ × PhasePoint × Matrix (Fin 2) (Fin 2) ℝ × PhasePoint ↦
    T_y q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2))
  (hTz : Measurable (fun q :
      PhasePoint × Matrix (Fin 2) (Fin 2) ℝ × PhasePoint × Matrix (Fin 2) (Fin 2) ℝ × PhasePoint ↦
    T_z q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2))
  (va : ℝ≥0) (S_mu_noise : Matrix (Fin 2) (Fin 2) ℝ) (v_Sigma_noise : Fin 2 → Fin 2 → ℝ≥0)
  (μ₀_init : Measure (PhasePoint × Matrix (Fin 2) (Fin 2) ℝ)) [IsProbabilityMeasure μ₀_init]

private noncomputable def distributionInjectionMDPN (H : ℕ) :
    FiniteHorizonMDP (DistState H) ActionInterval where
  N := H
  p := pushNoiseKernel (distNoiseLaw va S_mu_noise v_Sigma_noise)
    (Function.uncurry (distStep (H := H) T_mu T_Sigma))
  isMarkov_p := isMarkovKernel_pushNoise _ (measurable_distStep (H := H) hTmu hTSigma)
  p₀ := μ₀_init.map (fun p (j : Fin (H + 1)) ↦ if j = 0 then some (p.1, p.2, false) else none)
  isProb_p₀ := by
    have hm : Measurable (fun (p : PhasePoint × Matrix (Fin 2) (Fin 2) ℝ) (j : Fin (H + 1)) ↦
        if j = 0 then some (p.1, p.2, false) else none) := Measurable.of_eval fun j ↦ by
      by_cases hj : j = 0 <;> simp only [hj, ↓reduceIte]
      exacts [Option.measurable_some.comp (by fun_prop), measurable_const]
    exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  r := fun _ ↦ 0; measurable_r := measurable_const; β := 1; β_pos := zero_lt_one; β_le_one := le_rfl
  g := distTerminalReward (H := H) T_y T_z
  measurable_g := measurable_distTerminalReward (H := H) hTy hTz

/-- **Model 1 (`distributionInjectionMDP`)**: the 1000-round BESSY II distribution-history MDP. -/
noncomputable def distributionInjectionMDP : FiniteHorizonMDP DistHistoryState ActionInterval :=
  distributionInjectionMDPN T_mu T_Sigma T_y T_z hTmu hTSigma hTy hTz
    va S_mu_noise v_Sigma_noise μ₀_init 1000

/-- Model 1 (`distributionInjectionMDP`) satisfies upper-reward integrability `(A_N)`. -/
theorem isUpperRewardIntegrable_distributionInjectionMDP :
    (distributionInjectionMDP T_mu T_Sigma T_y T_z hTmu hTSigma hTy hTz
      va S_mu_noise v_Sigma_noise μ₀_init).IsUpperRewardIntegrable :=
  isUpperRewardIntegrable_of_boundedAbove _
    ⟨0, 1, fun _ ↦ le_rfl, fun s ↦ (distTerminalReward_mem_Icc T_y T_z s).2⟩

end Model1

/-! ### 2. Model 2: Single-Electron Injection MDP (`N = 1000`) -/

/-- Canonical 1000-round single-electron state `((x, p^x), k, r, i)`. -/
abbrev SingleElectronState : Type := PhasePoint × Bool × Fin 1001 × Bool

/-- Deterministic one-round single-electron transition under action `a` and noise. -/
noncomputable def singleElectronStep {H : ℕ} (T_elec : ℝ → PhasePoint → PhasePoint)
    (sa : (PhasePoint × Bool × Fin (H + 1) × Bool) × ActionInterval)
    (ε : ℝ × ℝ × ℝ) : PhasePoint × Bool × Fin (H + 1) × Bool :=
  let xpNext := T_elec (effectiveKick (sa.2 : ℝ) ε.1 sa.1.2.1) sa.1.1 + phaseVec ε.2.1 ε.2.2
  (xpNext, nextKickerUsed sa.1.2.1 (sa.2 : ℝ),
    ⟨min (sa.1.2.2.1.val + 1) H, by omega⟩, septumHitNext sa.1.2.2.2 (xpNext 0))

theorem singleElectronStep_def {H : ℕ} (T_elec : ℝ → PhasePoint → PhasePoint)
    (sa : (PhasePoint × Bool × Fin (H + 1) × Bool) × ActionInterval) (ε : ℝ × ℝ × ℝ) :
    singleElectronStep T_elec sa ε =
      (T_elec (effectiveKick (sa.2 : ℝ) ε.1 sa.1.2.1) sa.1.1 + phaseVec ε.2.1 ε.2.2,
        nextKickerUsed sa.1.2.1 (sa.2 : ℝ), ⟨min (sa.1.2.2.1.val + 1) H, by omega⟩,
        septumHitNext sa.1.2.2.2
          ((T_elec (effectiveKick (sa.2 : ℝ) ε.1 sa.1.2.1) sa.1.1 + phaseVec ε.2.1 ε.2.2) 0)) := by
  rfl

private lemma measurable_singleElectronStep {H : ℕ} {T_elec : ℝ → PhasePoint → PhasePoint}
    (hT : Measurable (Function.uncurry T_elec)) :
    Measurable (Function.uncurry (singleElectronStep (H := H) T_elec)) := by
  let S := ((PhasePoint × Bool × Fin (H + 1) × Bool) × ActionInterval) × (ℝ × ℝ × ℝ)
  have hxpNext : Measurable (fun p : S ↦
      T_elec (effectiveKick (p.1.2 : ℝ) p.2.1 p.1.1.2.1) p.1.1.1 + phaseVec p.2.2.1 p.2.2.2) :=
    (hT.comp (show Measurable fun p : S ↦ (effectiveKick (p.1.2 : ℝ) p.2.1 p.1.1.2.1, p.1.1.1)
      by fun_prop)).add (show Measurable fun p : S ↦ phaseVec p.2.2.1 p.2.2.2 by fun_prop)
  have hrNext : Measurable (fun p : S ↦ (⟨min (p.1.1.2.2.1.val + 1) H, by omega⟩ : Fin (H + 1))) :=
    (measurable_of_countable (fun r : Fin (H + 1) ↦
      (⟨min (r.val + 1) H, by omega⟩ : Fin (H + 1)))).comp (by fun_prop)
  exact hxpNext.prodMk ((show Measurable fun p : S ↦ nextKickerUsed p.1.1.2.1 (p.1.2 : ℝ)
    by fun_prop).prodMk (hrNext.prodMk (by fun_prop)))

/-- Single-electron terminal survival indicator `1_{i = 0}`. -/
def singleElectronTerminalReward {H : ℕ} (s : PhasePoint × Bool × Fin (H + 1) × Bool) : ℝ :=
  if s.2.2.2 = false then 1 else 0

theorem singleElectronTerminalReward_def {H : ℕ} (s : PhasePoint × Bool × Fin (H + 1) × Bool) :
    singleElectronTerminalReward s = if s.2.2.2 = false then 1 else 0 := by rfl

@[simp] theorem singleElectronTerminalReward_apply {H : ℕ} (xp : PhasePoint) (k : Bool)
    (r : Fin (H + 1)) (i : Bool) :
    singleElectronTerminalReward (xp, k, r, i) = if i = false then 1 else 0 := by rfl

/-- The single-electron terminal reward lies in `[0, 1]`. -/
theorem singleElectronTerminalReward_mem_Icc {H : ℕ} (s : PhasePoint × Bool × Fin (H + 1) × Bool) :
    singleElectronTerminalReward s ∈ Set.Icc (0 : ℝ) 1 := by
  rw [singleElectronTerminalReward_def]; split_ifs <;> norm_num

/-- Activation indicator for `singleElectronMDP`: `true` iff `k = false` and `a ≠ 0`. -/
noncomputable def singleElectronActivates (sa : SingleElectronState × ActionInterval) : Bool :=
  !sa.1.2.1 && decide ((sa.2 : ℝ) ≠ 0)

theorem singleElectronActivates_def : singleElectronActivates = fun sa ↦
    !sa.1.2.1 && decide ((sa.2 : ℝ) ≠ 0) := by rfl

@[simp] theorem singleElectronActivates_apply (sa : SingleElectronState × ActionInterval) :
    singleElectronActivates sa = (!sa.1.2.1 && decide ((sa.2 : ℝ) ≠ 0)) := by rfl

/-- Measurability of the single-electron kicker activation predicate `singleElectronActivates`. -/
theorem measurable_singleElectronActivates : Measurable singleElectronActivates := by
  have hneR : Measurable (fun a : ℝ ↦ decide (a ≠ 0)) := measurable_to_countable' fun b ↦ by
    cases b
    · convert measurableSet_singleton (0 : ℝ); ext x; simp
    · convert (measurableSet_singleton (0 : ℝ)).compl; ext x; simp
  have hne : Measurable (fun a : ActionInterval ↦ decide ((a : ℝ) ≠ 0)) :=
    hneR.comp measurable_subtype_coe
  have hk : Measurable (fun s : SingleElectronState ↦ !s.2.1) :=
    (measurable_of_countable Bool.not).comp (measurable_fst.comp measurable_snd)
  exact (measurable_of_countable (fun p : Bool × Bool ↦ p.1 && p.2)).comp
    ((hk.comp measurable_fst).prodMk (hne.comp measurable_snd))

section Model2

variable (T_elec : ℝ → PhasePoint → PhasePoint) (hT : Measurable (Function.uncurry T_elec))
  (va vx vpx : ℝ≥0) (μ_init : Measure PhasePoint) [IsProbabilityMeasure μ_init]

private noncomputable def singleElectronMDPN (H : ℕ) (r₀ : Fin (H + 1)) :
    FiniteHorizonMDP (PhasePoint × Bool × Fin (H + 1) × Bool) ActionInterval where
  N := H
  p := pushNoiseKernel ((gaussianReal 0 va).prod ((gaussianReal 0 vx).prod (gaussianReal 0 vpx)))
    (Function.uncurry (singleElectronStep (H := H) T_elec))
  isMarkov_p := isMarkovKernel_pushNoise _ (measurable_singleElectronStep (H := H) hT)
  p₀ := μ_init.map (fun xp ↦ (xp, false, r₀, decide (xp 0 ≤ septumPositionMm)))
  isProb_p₀ := by
    have hle : Measurable (fun x : ℝ ↦ decide (x ≤ septumPositionMm)) :=
      measurable_to_countable' fun b ↦ by
        cases b
        · convert measurableSet_Ioi (a := septumPositionMm); ext x; simp
        · convert measurableSet_Iic (a := septumPositionMm); ext x; simp
    exact (Measure.isProbabilityMeasure_map_iff (measurable_id.prodMk (measurable_const.prodMk
      (measurable_const.prodMk (hle.comp (by fun_prop))))).aemeasurable).mpr inferInstance
  r := fun _ ↦ 0; measurable_r := measurable_const; β := 1; β_pos := zero_lt_one; β_le_one := le_rfl
  g := singleElectronTerminalReward (H := H)
  measurable_g := by
    rw [funext singleElectronTerminalReward_def]
    exact Measurable.ite ((measurableSet_singleton false).preimage
      (show Measurable fun s : PhasePoint × Bool × Fin (H + 1) × Bool ↦ s.2.2.2 by fun_prop))
      measurable_const measurable_const

/-- **Model 2 (`singleElectronMDP`)**: the 1000-round single-electron BESSY II MDP. -/
noncomputable def singleElectronMDP : FiniteHorizonMDP SingleElectronState ActionInterval :=
  singleElectronMDPN T_elec hT va vx vpx μ_init 1000 ⟨1, by decide⟩

/-- Horizon `N = 1000` of `singleElectronMDP`. -/
@[simp] theorem singleElectronMDP_N :
    (singleElectronMDP T_elec hT va vx vpx μ_init).N = 1000 := by rfl

/-- Model 2 (`singleElectronMDP`) satisfies upper-reward integrability `(A_N)`. -/
theorem isUpperRewardIntegrable_singleElectronMDP :
    (singleElectronMDP T_elec hT va vx vpx μ_init).IsUpperRewardIntegrable :=
  isUpperRewardIntegrable_of_boundedAbove _
    ⟨0, 1, fun _ ↦ le_rfl, fun s ↦ (singleElectronTerminalReward_mem_Icc s).2⟩

/-- Post-kick action-independence of `singleElectronMDP` once `s.2.1 = true`. -/
theorem singleElectronMDP_p_eq_of_kickerUsed {s : SingleElectronState} (hk : s.2.1 = true)
    (a₁ a₂ : ActionInterval) :
    (singleElectronMDP T_elec hT va vx vpx μ_init).p (s, a₁) =
      (singleElectronMDP T_elec hT va vx vpx μ_init).p (s, a₂) := by
  change pushNoiseKernel _ _ (_, a₁) = pushNoiseKernel _ _ (_, a₂)
  rw [pushNoiseKernel_apply _ (measurable_singleElectronStep (H := 1000) hT),
    pushNoiseKernel_apply _ (measurable_singleElectronStep (H := 1000) hT)]
  refine congr_arg (fun f ↦ Measure.map f _) (funext fun ε ↦ ?_)
  simp only [Function.uncurry_apply_pair, singleElectronStep_def, hk]; simp

private lemma singleElectronMDP_p_passiveSet_compl_eq_zero (s : SingleElectronState)
    (a : ActionInterval) (hact : s.2.1 = true ∨ (a : ℝ) ≠ 0) :
    (singleElectronMDP T_elec hT va vx vpx μ_init).p (s, a)
      {s' : SingleElectronState | s'.2.1 = true}ᶜ = 0 := by
  let S : Set SingleElectronState := {s' | s'.2.1 = true}
  have hSm : MeasurableSet S :=
    (MeasurableSet.singleton true).preimage (measurable_fst.comp measurable_snd)
  change pushNoiseKernel _ _ (s, a) Sᶜ = 0
  have hmap : Measurable (fun w ↦ Function.uncurry (singleElectronStep (H := 1000) T_elec)
      ((s, a), w)) := (measurable_singleElectronStep (H := 1000) hT).comp measurable_prodMk_left
  rw [pushNoiseKernel_apply _ (measurable_singleElectronStep (H := 1000) hT),
    Measure.map_apply hmap hSm.compl]
  have hempty : (fun w ↦ Function.uncurry (singleElectronStep (H := 1000) T_elec)
      ((s, a), w)) ⁻¹' Sᶜ = ∅ := by
    ext ε; simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_ofPred_eq,
      Function.uncurry_apply_pair, singleElectronStep_def, Set.mem_empty_iff_false, iff_false,
      not_not, S]
    rcases hact with hk | ha
    · rw [hk, nextKickerUsed_true_left]
    · exact nextKickerUsed_of_ne_zero s.2.1 ha
  rw [hempty, measure_empty]

/-- The post-kick region `{s : SingleElectronState | s.2.1 = true}` is a passive post-kick set of
`singleElectronMDP`. -/
theorem isPostKickPassiveSet_singleElectronMDP :
    (singleElectronMDP T_elec hT va vx vpx μ_init).IsPostKickPassiveSet
      {s : SingleElectronState | s.2.1 = true} := by
  rw [isPostKickPassiveSet_iff]
  refine ⟨(MeasurableSet.singleton true).preimage (measurable_fst.comp measurable_snd), rfl,
    fun _ _ _ ↦ rfl, fun s hs a₁ a₂ ↦ singleElectronMDP_p_eq_of_kickerUsed T_elec hT va vx vpx
      μ_init hs a₁ a₂,
    fun s hs a ↦ singleElectronMDP_p_passiveSet_compl_eq_zero T_elec hT va vx vpx μ_init s a
      (Or.inl hs)⟩

/-- Early-stopping value-function equivalence instantiated on `singleElectronMDP`. -/
theorem singleElectronMDP_policyValueReal_earlyStopped
    (π : Policy (singleElectronMDP T_elec hT va vx vpx μ_init).N SingleElectronState ActionInterval)
    (m : Fin ((singleElectronMDP T_elec hT va vx vpx μ_init).N + 1)) (s : SingleElectronState) :
    ((singleElectronMDP T_elec hT va vx vpx μ_init).earlyStopped singleElectronActivates
        measurable_singleElectronActivates zeroAction).policyValueReal
        (π.liftEarlyStopped zeroAction) m (some (m, s)) =
      (singleElectronMDP T_elec hT va vx vpx μ_init).policyValueReal π m s := by
  refine policyValueReal_earlyStopped
    (isPostKickPassiveSet_singleElectronMDP T_elec hT va vx vpx μ_init)
    singleElectronActivates measurable_singleElectronActivates ?_ ?_ π zeroAction m s
  · intro x a ha
    rw [singleElectronActivates_apply, Bool.and_eq_true] at ha
    refine ⟨rfl, singleElectronMDP_p_passiveSet_compl_eq_zero T_elec hT va vx vpx μ_init x a
      (Or.inr (of_decide_eq_true ha.2))⟩
  · refine ⟨1, fun _ ↦ by change |(0 : ℝ)| ≤ 1; norm_num, fun y ↦ ?_⟩
    have hy := singleElectronTerminalReward_mem_Icc y
    change |singleElectronTerminalReward y| ≤ 1
    exact abs_le.mpr ⟨by linarith [hy.1], hy.2⟩

end Model2

/-! ### 3. Model 3: 1000-Electron Injection POMDP (`N = 1000`) -/

/-- Canonical 1000-electron cloud `((x_l, p^x_l), i_l)_{l=1}^{1000}`. -/
abbrev ElectronCloud : Type := Fin 1000 → PhasePoint × Bool

/-- Observable state `(μ, I, k, r) ∈ ℝ² × ℝ⁴ × Bool × Fin 1001` of the 1000-electron POMDP. -/
abbrev ThousandObsState : Type := PhasePoint × EuclideanSpace ℝ (Fin 4) × Bool × Fin 1001

/-- Unobservable hidden state `(cloud, k)` of the 1000-electron POMDP. -/
abbrev ThousandHidState : Type := ElectronCloud × Bool

/-- Number of surviving electrons `∑_{l=1}^B 1_{i_l = 0}` as a natural number. -/
def survivingCount {B : ℕ} (cloud : Fin B → PhasePoint × Bool) : ℕ :=
  (Finset.univ.filter fun l : Fin B ↦ (cloud l).2 = false).card

theorem survivingCount_def {B : ℕ} (cloud : Fin B → PhasePoint × Bool) :
    survivingCount cloud = (Finset.univ.filter fun l : Fin B ↦ (cloud l).2 = false).card := by rfl

/-- Real-valued surviving electron count `∑_{l=1}^B 1_{i_l = 0}`. -/
def survivingCountReal {B : ℕ} (cloud : Fin B → PhasePoint × Bool) : ℝ :=
  ∑ l : Fin B, if (cloud l).2 = false then (1 : ℝ) else 0

theorem survivingCountReal_def {B : ℕ} (cloud : Fin B → PhasePoint × Bool) :
    survivingCountReal cloud = ∑ l : Fin B, if (cloud l).2 = false then (1 : ℝ) else 0 := by rfl

/-- `survivingCountReal` agrees with `(survivingCount cloud : ℝ)` and lies in `[0, B]`. -/
theorem survivingCountReal_mem_Icc {B : ℕ} (cloud : Fin B → PhasePoint × Bool) :
    survivingCountReal cloud = (survivingCount cloud : ℝ) ∧
    survivingCountReal cloud ∈ Set.Icc (0 : ℝ) (B : ℝ) := by
  have heq : survivingCountReal cloud = (survivingCount cloud : ℝ) := by
    rw [survivingCountReal_def, survivingCount_def, Finset.card_filter]; push_cast; rfl
  refine ⟨heq, by rw [heq]; positivity, ?_⟩
  rw [heq]; exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin B)

/-- Empirical phase-space mean `(1 / n) ∑_{l : i_l = 0} (x_l, p^x_l)` of surviving electrons. -/
noncomputable def survivingEmpiricalMean {B : ℕ} (cloud : Fin B → PhasePoint × Bool) : PhasePoint :=
  (survivingCountReal cloud)⁻¹ • ∑ l : Fin B, if (cloud l).2 = false then (cloud l).1 else 0

theorem survivingEmpiricalMean_def {B : ℕ} (cloud : Fin B → PhasePoint × Bool) :
    survivingEmpiricalMean cloud = (survivingCountReal cloud)⁻¹ •
      ∑ l : Fin B, if (cloud l).2 = false then (cloud l).1 else 0 := by rfl

@[fun_prop] private lemma measurable_survivingCountReal {B : ℕ} :
    Measurable (survivingCountReal (B := B)) := by
  rw [funext survivingCountReal_def]; exact Finset.measurable_sum Finset.univ fun l _ ↦
    Measurable.ite ((measurableSet_singleton false).preimage
      (show Measurable fun c : Fin B → PhasePoint × Bool ↦ (c l).2 by fun_prop))
      measurable_const measurable_const

@[fun_prop] private lemma measurable_survivingEmpiricalMean {B : ℕ} :
    Measurable (survivingEmpiricalMean (B := B)) := by
  rw [funext survivingEmpiricalMean_def]
  exact (measurable_inv.comp measurable_survivingCountReal).smul
    (Finset.measurable_sum Finset.univ fun l _ ↦
      Measurable.ite ((measurableSet_singleton false).preimage
        (show Measurable fun c : Fin B → PhasePoint × Bool ↦ (c l).2 by fun_prop))
        (show Measurable fun c : Fin B → PhasePoint × Bool ↦ (c l).1 by fun_prop) measurable_const)

/-- Membership of a surviving electron `e` in cell `(i, j)` of the `51 × 51` phase histogram. -/
def inHistogramBin (z μ : PhasePoint) (i j : Fin 51) (e : PhasePoint × Bool) : Prop :=
  e.2 = false ∧ μ 0 + ((i.val : ℝ) - 25.5) * z 0 ≤ e.1 0 ∧
    e.1 0 < μ 0 + ((i.val : ℝ) - 24.5) * z 0 ∧
    μ 1 + ((j.val : ℝ) - 25.5) * z 1 ≤ e.1 1 ∧ e.1 1 < μ 1 + ((j.val : ℝ) - 24.5) * z 1

theorem inHistogramBin_def (z μ : PhasePoint) (i j : Fin 51) (e : PhasePoint × Bool) :
    inHistogramBin z μ i j e = (e.2 = false ∧ μ 0 + ((i.val : ℝ) - 25.5) * z 0 ≤ e.1 0 ∧
      e.1 0 < μ 0 + ((i.val : ℝ) - 24.5) * z 0 ∧
      μ 1 + ((j.val : ℝ) - 25.5) * z 1 ≤ e.1 1 ∧ e.1 1 < μ 1 + ((j.val : ℝ) - 24.5) * z 1) := by
  rfl

@[simp] theorem inHistogramBin_iff (z μ : PhasePoint) (i j : Fin 51) (e : PhasePoint × Bool) :
    inHistogramBin z μ i j e ↔ e.2 = false ∧ μ 0 + ((i.val : ℝ) - 25.5) * z 0 ≤ e.1 0 ∧
      e.1 0 < μ 0 + ((i.val : ℝ) - 24.5) * z 0 ∧
      μ 1 + ((j.val : ℝ) - 25.5) * z 1 ≤ e.1 1 ∧ e.1 1 < μ 1 + ((j.val : ℝ) - 24.5) * z 1 :=
  Iff.rfl

/-- `51 × 51` 2D histogram matrix `(H^z_{i,j})_{i,j=0..50}` around empirical mean `μ`. -/
noncomputable def electronHistogram51 {B : ℕ} (z μ : PhasePoint)
    (cloud : Fin B → PhasePoint × Bool) : Matrix (Fin 51) (Fin 51) ℝ := by
  classical exact Matrix.of fun i j ↦ ∑ l : Fin B,
    if inHistogramBin z μ i j (cloud l) then (1 : ℝ) else 0

theorem electronHistogram51_def {B : ℕ} (z μ : PhasePoint) (cloud : Fin B → PhasePoint × Bool) :
    electronHistogram51 z μ cloud = Matrix.of fun i j ↦ ∑ l : Fin B,
      {e | inHistogramBin z μ i j e}.indicator (fun _ ↦ (1 : ℝ)) (cloud l) := by
  classical ext i j; dsimp only [electronHistogram51, Matrix.of_apply]
  refine Finset.sum_congr rfl fun l _ ↦ ?_; simp [Set.indicator_apply]

@[simp] theorem electronHistogram51_apply {B : ℕ} (z μ : PhasePoint)
    (cloud : Fin B → PhasePoint × Bool) (i j : Fin 51) :
    electronHistogram51 z μ cloud i j = ∑ l : Fin B,
      {e | inHistogramBin z μ i j e}.indicator (fun _ ↦ (1 : ℝ)) (cloud l) := by
  rw [electronHistogram51_def]; rfl

/-- Every entry `H^z_{i,j}` of `electronHistogram51` lies in `[0, B]`. -/
theorem electronHistogram51_entry_mem_Icc {B : ℕ} (z μ : PhasePoint)
    (cloud : Fin B → PhasePoint × Bool) (i j : Fin 51) :
    electronHistogram51 z μ cloud i j ∈ Set.Icc (0 : ℝ) (B : ℝ) := by
  classical
  rw [electronHistogram51_apply, Set.mem_Icc]
  refine ⟨Finset.sum_nonneg fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _, ?_⟩
  exact (Finset.sum_le_sum (f := fun l ↦
      {e | inHistogramBin z μ i j e}.indicator (fun _ ↦ (1 : ℝ)) (cloud l))
    (g := fun _ : Fin B ↦ (1 : ℝ)) fun l _ ↦
      Set.indicator_le_self' (fun _ _ ↦ zero_le_one) _).trans_eq (by simp)

private lemma measurable_electronHistogram51 {B : ℕ} (z : PhasePoint) :
    Measurable (fun mc : PhasePoint × (Fin B → PhasePoint × Bool) ↦
      electronHistogram51 z mc.1 mc.2) := by
  classical
  refine measurable_matrix fun i j ↦ ?_; simp_rw [electronHistogram51_apply]
  refine Finset.measurable_sum Finset.univ fun l _ ↦ ?_
  have hind : Measurable (Set.indicator
      ({mc : PhasePoint × (Fin B → PhasePoint × Bool) | (mc.2 l).2 = false} ∩
        ({mc | mc.1 0 + ((i.val : ℝ) - 25.5) * z 0 ≤ (mc.2 l).1 0} ∩
        ({mc | (mc.2 l).1 0 < mc.1 0 + ((i.val : ℝ) - 24.5) * z 0} ∩
        ({mc | mc.1 1 + ((j.val : ℝ) - 25.5) * z 1 ≤ (mc.2 l).1 1} ∩
        {mc | (mc.2 l).1 1 < mc.1 1 + ((j.val : ℝ) - 24.5) * z 1}))))
      (fun _ ↦ (1 : ℝ))) :=
    measurable_const.indicator (((measurableSet_singleton false).preimage (by fun_prop)).inter
      ((measurableSet_le (by fun_prop) (by fun_prop)).inter
      ((measurableSet_lt (by fun_prop) (by fun_prop)).inter
      ((measurableSet_le (by fun_prop) (by fun_prop)).inter
      (measurableSet_lt (by fun_prop) (by fun_prop))))))
  convert hind using 1; ext mc
  simp only [Set.indicator_apply, Set.mem_inter_iff, Set.mem_ofPred_eq, ← inHistogramBin_iff]

/-- Initial diagonal beam covariance matrix `S = diag(0.00112, 6.29 × 10⁻⁵)` (in `m` and `rad`). -/
def bessyInitialCov : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![0.00112, 6.29e-5]

theorem bessyInitialCov_def : bessyInitialCov = Matrix.diagonal ![0.00112, 6.29e-5] := by rfl

/-- Positive definiteness of `bessyInitialCov`. -/
theorem posDef_bessyInitialCov : bessyInitialCov.PosDef := by
  rw [bessyInitialCov_def]; refine Matrix.PosDef.diagonal fun i ↦ ?_; fin_cases i <;> norm_num

/-- Variance-consistent diagonal initial covariance `diag(σ_x^2, σ_px^2)` constructed from the
Section 5.1.1 standard deviations (`initialBeamStdX = 0.00112`, `initialBeamStdPx = 6.29e-5`). -/
def bessyInitialCovFromStd : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![initialBeamStdX ^ 2, initialBeamStdPx ^ 2]

theorem bessyInitialCovFromStd_def :
    bessyInitialCovFromStd = Matrix.diagonal ![initialBeamStdX ^ 2, initialBeamStdPx ^ 2] := by rfl

/-- Positive definiteness of `bessyInitialCovFromStd`. -/
theorem posDef_bessyInitialCovFromStd : bessyInitialCovFromStd.PosDef := by
  rw [bessyInitialCovFromStd_def]; refine Matrix.PosDef.diagonal fun i ↦ ?_
  fin_cases i <;> norm_num [initialBeamStdX_def, initialBeamStdPx_def]

/-- Hidden-state one-round transition for `B` electrons under shared Gaussian noise. -/
noncomputable def thousandHidStep {B : ℕ} (T_elec : ℝ → PhasePoint → PhasePoint)
    (s : (Fin B → PhasePoint × Bool) × Bool) (a : ℝ)
    (ε : ℝ × ℝ × ℝ) : (Fin B → PhasePoint × Bool) × Bool :=
  let aEff := effectiveKick a ε.1 s.2; let δ := phaseVec ε.2.1 ε.2.2
  (fun l ↦ let xpNext := T_elec aEff (s.1 l).1 + δ; (xpNext, septumHitNext (s.1 l).2 (xpNext 0)),
   nextKickerUsed s.2 a)

theorem thousandHidStep_def {B : ℕ} (T_elec : ℝ → PhasePoint → PhasePoint)
    (s : (Fin B → PhasePoint × Bool) × Bool) (a : ℝ) (ε : ℝ × ℝ × ℝ) :
    thousandHidStep T_elec s a ε =
      (fun l ↦
        let xpNext := T_elec (effectiveKick a ε.1 s.2) (s.1 l).1 + phaseVec ε.2.1 ε.2.2
        (xpNext, septumHitNext (s.1 l).2 (xpNext 0)), nextKickerUsed s.2 a) := by rfl

private lemma measurable_thousandHidStep {B : ℕ} {T_elec : ℝ → PhasePoint → PhasePoint}
    (hT : Measurable (Function.uncurry T_elec)) :
    Measurable (fun q : ((Fin B → PhasePoint × Bool) × Bool) × ℝ × (ℝ × ℝ × ℝ) ↦
      thousandHidStep T_elec q.1 q.2.1 q.2.2) := by
  let Q := ((Fin B → PhasePoint × Bool) × Bool) × ℝ × (ℝ × ℝ × ℝ)
  refine (Measurable.of_eval fun l : Fin B ↦ ?_).prodMk (by fun_prop)
  have hxpNext : Measurable (fun q : Q ↦
      T_elec (effectiveKick q.2.1 q.2.2.1 q.1.2) (q.1.1 l).1 + phaseVec q.2.2.2.1 q.2.2.2.2) :=
    (hT.comp (show Measurable fun q : Q ↦ (effectiveKick q.2.1 q.2.2.1 q.1.2, (q.1.1 l).1)
      by fun_prop)).add (show Measurable fun q : Q ↦ phaseVec q.2.2.2.1 q.2.2.2.2 by fun_prop)
  exact hxpNext.prodMk (by fun_prop)

/-- Initial hidden distribution `p₀` on `(Fin B → PhasePoint × Bool) × Bool` with covariance
`bessyInitialCov`. -/
noncomputable def thousandInitialMeasure {B : ℕ} (μ_mean : Measure PhasePoint) :
    Measure ((Fin B → PhasePoint × Bool) × Bool) :=
  (μ_mean.prod (Measure.pi fun _ : Fin B ↦ multivariateGaussian 0 bessyInitialCov)).map
    (fun mz : PhasePoint × (Fin B → PhasePoint) ↦ (fun l ↦ (mz.1 + mz.2 l, false), false))

theorem thousandInitialMeasure_def {B : ℕ} (μ_mean : Measure PhasePoint) :
    thousandInitialMeasure (B := B) μ_mean =
      (μ_mean.prod (Measure.pi fun _ : Fin B ↦ multivariateGaussian 0 bessyInitialCov)).map
        (fun mz : PhasePoint × (Fin B → PhasePoint) ↦
          (fun l ↦ (mz.1 + mz.2 l, false), false)) := by rfl

/-- `thousandInitialMeasure μ_mean` is a probability measure. -/
instance instIsProbabilityMeasureThousandInitial {B : ℕ} (μ_mean : Measure PhasePoint)
    [IsProbabilityMeasure μ_mean] :
    IsProbabilityMeasure (thousandInitialMeasure (B := B) μ_mean) := by
  rw [thousandInitialMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop : Measurable
    (fun mz : PhasePoint × (Fin B → PhasePoint) ↦
      (fun l : Fin B ↦ (mz.1 + mz.2 l, false), false))).aemeasurable).mpr inferInstance

/-- Terminal reward `g(o, s) = ∑_{l=1}^B 1_{i_l = 0}` counting surviving electrons. -/
def thousandTerminalReward {H B : ℕ}
    (os : (PhasePoint × EuclideanSpace ℝ (Fin 4) × Bool × Fin (H + 1)) ×
      ((Fin B → PhasePoint × Bool) × Bool)) : ℝ := survivingCountReal os.2.1

theorem thousandTerminalReward_def {H B : ℕ}
    (os : (PhasePoint × EuclideanSpace ℝ (Fin 4) × Bool × Fin (H + 1)) ×
      ((Fin B → PhasePoint × Bool) × Bool)) :
    thousandTerminalReward os = survivingCountReal os.2.1 := by rfl

@[simp] theorem thousandTerminalReward_apply {H B : ℕ}
    (o : PhasePoint × EuclideanSpace ℝ (Fin 4) × Bool × Fin (H + 1))
    (s : (Fin B → PhasePoint × Bool) × Bool) :
    thousandTerminalReward (o, s) = survivingCountReal s.1 := by rfl

section Model3And4
variable (T_elec : ℝ → PhasePoint → PhasePoint) (hT : Measurable (Function.uncurry T_elec))
  (z : PhasePoint) (H_theta : Matrix (Fin 51) (Fin 51) ℝ → EuclideanSpace ℝ (Fin 4))
  (hH : Continuous H_theta) (va vx vpx : ℝ≥0)
  (μ_mean : Measure PhasePoint) [IsProbabilityMeasure μ_mean]

private noncomputable def thousandObsHidStep (H B : ℕ)
    (T_elec : ℝ → PhasePoint → PhasePoint) (z : PhasePoint)
    (H_theta : Matrix (Fin 51) (Fin 51) ℝ → EuclideanSpace ℝ (Fin 4))
    (p : (((PhasePoint × EuclideanSpace ℝ (Fin 4) × Bool × Fin (H + 1)) ×
      ((Fin B → PhasePoint × Bool) × Bool)) × ActionInterval) × (ℝ × ℝ × ℝ)) :
    (PhasePoint × EuclideanSpace ℝ (Fin 4) × Bool × Fin (H + 1)) ×
      ((Fin B → PhasePoint × Bool) × Bool) :=
  let sNext := thousandHidStep T_elec p.1.1.2 (p.1.2 : ℝ) p.2
  let μNext := survivingEmpiricalMean sNext.1
  ((μNext, H_theta (electronHistogram51 z μNext sNext.1), sNext.2,
    ⟨min (p.1.1.1.2.2.2.val + 1) H, by omega⟩), sNext)

private lemma measurable_thousandObsHidStep (H B : ℕ)
    {T_elec : ℝ → PhasePoint → PhasePoint} (hT : Measurable (Function.uncurry T_elec))
    (z : PhasePoint) {H_theta : Matrix (Fin 51) (Fin 51) ℝ → EuclideanSpace ℝ (Fin 4)}
    (hH : Continuous H_theta) :
    Measurable (thousandObsHidStep H B T_elec z H_theta) := by
  let S := (((PhasePoint × EuclideanSpace ℝ (Fin 4) × Bool × Fin (H + 1)) ×
    ((Fin B → PhasePoint × Bool) × Bool)) × ActionInterval) × (ℝ × ℝ × ℝ)
  have hsNext : Measurable (fun p : S ↦ thousandHidStep T_elec p.1.1.2 (p.1.2 : ℝ) p.2) :=
    (measurable_thousandHidStep hT).comp
      (show Measurable fun p : S ↦ (p.1.1.2, (p.1.2 : ℝ), p.2) by fun_prop)
  have hμNext : Measurable (fun p : S ↦
      survivingEmpiricalMean (thousandHidStep T_elec p.1.1.2 (p.1.2 : ℝ) p.2).1) := by fun_prop
  have hINext := hH.measurable.comp ((measurable_electronHistogram51 z).comp
    (hμNext.prodMk (measurable_fst.comp hsNext)))
  have hrNext : Measurable (fun p : S ↦
      (⟨min (p.1.1.1.2.2.2.val + 1) H, by omega⟩ : Fin (H + 1))) :=
    (measurable_of_countable (fun r : Fin (H + 1) ↦
      (⟨min (r.val + 1) H, by omega⟩ : Fin (H + 1)))).comp (by fun_prop)
  exact (hμNext.prodMk (hINext.prodMk ((measurable_snd.comp hsNext).prodMk hrNext))).prodMk hsNext

private noncomputable def thousandElectronPOMDPN (H B : ℕ) :
    PartiallyObservableMDP (PhasePoint × EuclideanSpace ℝ (Fin 4) × Bool × Fin (H + 1))
      ((Fin B → PhasePoint × Bool) × Bool) ActionInterval where
  N := H
  p := pushNoiseKernel ((gaussianReal 0 va).prod ((gaussianReal 0 vx).prod (gaussianReal 0 vpx)))
    (thousandObsHidStep H B T_elec z H_theta)
  isMarkov_p := isMarkovKernel_pushNoise _ (measurable_thousandObsHidStep H B hT z hH)
  p₀ := thousandInitialMeasure (B := B) μ_mean; isProb_p₀ := inferInstance
  r := fun _ ↦ 0; measurable_r := measurable_const; β := 1; β_pos := zero_lt_one; β_le_one := le_rfl
  g := thousandTerminalReward; measurable_g := by rw [funext thousandTerminalReward_def]; fun_prop

/-- **Model 3 (`thousandElectronPOMDP`)**: the 1000-round 1000-electron POMDP. -/
noncomputable def thousandElectronPOMDP :
    PartiallyObservableMDP ThousandObsState ThousandHidState ActionInterval :=
  thousandElectronPOMDPN T_elec hT z H_theta hH va vx vpx μ_mean 1000 1000

/-- For every initial observation `x₀`, the underlying MDP of Model 3 satisfies `(A_N)`. -/
theorem isUpperRewardIntegrable_thousandElectronPOMDP (x₀ : ThousandObsState) :
    ((thousandElectronPOMDP T_elec hT z H_theta hH va vx vpx μ_mean).toMDP
      x₀).IsUpperRewardIntegrable := by
  have hgen : ∀ (H B : ℕ) (x : PhasePoint × EuclideanSpace ℝ (Fin 4) × Bool × Fin (H + 1)),
      ((thousandElectronPOMDPN T_elec hT z H_theta hH va vx vpx μ_mean H B).toMDP
        x).IsUpperRewardIntegrable := fun H B x ↦
    isUpperRewardIntegrable_of_boundedAbove _
      ⟨0, (B : ℝ), fun _ ↦ le_rfl, fun os ↦ (survivingCountReal_mem_Icc os.2.1).2.2⟩
  exact hgen 1000 1000 x₀

/-- For every initial observation `x₀`, the post-kick region
`{os : ThousandObsState × ThousandHidState | os.2.2 = true}` is a passive post-kick set of the
underlying MDP of `thousandElectronPOMDP`. -/
theorem isPostKickPassiveSet_thousandElectronPOMDP (x₀ : ThousandObsState) :
    ((thousandElectronPOMDP T_elec hT z H_theta hH va vx vpx μ_mean).toMDP
      x₀).IsPostKickPassiveSet {os : ThousandObsState × ThousandHidState | os.2.2 = true} := by
  let S : Set (ThousandObsState × ThousandHidState) := {os | os.2.2 = true}
  have hSm : MeasurableSet S :=
    (MeasurableSet.singleton true).preimage (measurable_snd.comp measurable_snd)
  have hstep := measurable_thousandObsHidStep 1000 1000 hT z hH
  rw [isPostKickPassiveSet_iff]
  refine ⟨hSm, rfl, fun _ _ _ ↦ rfl, fun os hos a₁ a₂ ↦ ?_, fun os hos a ↦ ?_⟩
  · change pushNoiseKernel _ _ (os, a₁) = pushNoiseKernel _ _ (os, a₂)
    rw [pushNoiseKernel_apply _ hstep, pushNoiseKernel_apply _ hstep]
    refine congr_arg (fun f ↦ Measure.map f _) (funext fun ε ↦ ?_)
    have hk : os.2.2 = true := hos
    simp only [thousandObsHidStep, thousandHidStep_def, hk, effectiveKick_true,
      nextKickerUsed_true_left]
  · change pushNoiseKernel _ _ (os, a) Sᶜ = 0
    have hmap : Measurable (fun w ↦ thousandObsHidStep 1000 1000 T_elec z H_theta ((os, a), w)) :=
      hstep.comp measurable_prodMk_left
    rw [pushNoiseKernel_apply _ hstep, Measure.map_apply hmap hSm.compl]
    have hk : os.2.2 = true := hos
    have hempty : (fun ε ↦ thousandObsHidStep 1000 1000 T_elec z H_theta ((os, a), ε)) ⁻¹' Sᶜ =
        ∅ := by
      ext ε; simp [S, thousandObsHidStep, thousandHidStep_def, hk]
    rw [hempty, measure_empty]

end Model3And4

/-- Specialization of Model 3 with the `code:cnn_structure` (`cnn_used`) ReLU convolutional
histogram encoder `evalHistogramReLUCNN`. -/
noncomputable def thousandElectronReLUCNNPOMDP (T_elec : ℝ → PhasePoint → PhasePoint)
    (hT : Measurable (Function.uncurry T_elec)) (z : PhasePoint)
    (W₁ : Fin 8 → Fin 1 → Matrix (Fin 6) (Fin 6) ℝ) (b₁ : Fin 8 → ℝ)
    (W₂ : Fin 4 → Fin 8 → Matrix (Fin 3) (Fin 3) ℝ) (b₂ : Fin 4 → ℝ)
    (W₃ : Fin 4 → Fin 4 → Matrix (Fin 2) (Fin 2) ℝ) (b₃ : Fin 4 → ℝ)
    (W₄ : Fin 2 → Fin 4 → Matrix (Fin 2) (Fin 2) ℝ) (b₄ : Fin 2 → ℝ)
    (θ_out : (feedforwardMLPSpec 1 ![2 * (2 * 2), 4] Real.relu).Parameters)
    (va vx vpx : ℝ≥0) (μ_mean : Measure PhasePoint) [IsProbabilityMeasure μ_mean] :
    PartiallyObservableMDP ThousandObsState ThousandHidState ActionInterval :=
  thousandElectronPOMDP T_elec hT z (evalHistogramReLUCNN W₁ b₁ W₂ b₂ W₃ b₃ W₄ b₄ θ_out)
    (continuous_evalHistogramReLUCNN W₁ b₁ W₂ b₂ W₃ b₃ W₄ b₄ θ_out) va vx vpx μ_mean

/-! ### 4. Model 4: One-Step 1000-Electron Injection POMDP (`N = 1`) -/

/-- Observable state `(μ, I) ∈ ℝ² × ℝ⁴` of the 1-step 1000-electron POMDP. -/
abbrev OneStepObsState : Type := PhasePoint × EuclideanSpace ℝ (Fin 4)

/-- Unobservable hidden state `((x_l, p^x_l), i_l)_{l=1}^{1000}` of the 1-step POMDP. -/
abbrev OneStepHidState : Type := ElectronCloud

/-- Scaled continuous round parameter `\tilde{a}^1 = (a^1 + 1) · 5 ∈ [0, 10]`. -/
def scaledRoundParam (a₁ : ActionInterval) : ℝ := ((a₁ : ℝ) + 1) * 5

theorem scaledRoundParam_def (a₁ : ActionInterval) :
    scaledRoundParam a₁ = ((a₁ : ℝ) + 1) * 5 := by rfl

@[simp] theorem scaledRoundParam_apply (a₁ : ActionInterval) :
    scaledRoundParam a₁ = ((a₁ : ℝ) + 1) * 5 := by rfl

/-- For every `a₁ ∈ [-1, 1]`, `scaledRoundParam a₁ ∈ [0, 10]`. -/
theorem scaledRoundParam_mem_Icc (a₁ : ActionInterval) :
    scaledRoundParam a₁ ∈ Set.Icc (0 : ℝ) 10 := by
  rcases a₁.2 with ⟨hlo, hhi⟩; rw [scaledRoundParam_apply, Set.mem_Icc]; constructor <;> linarith

private lemma natFloor_scaledRoundParam_le_ten (a₁ : ActionInterval) :
    ⌊scaledRoundParam a₁⌋₊ ≤ 10 :=
  Nat.floor_le_of_le (by exact_mod_cast (scaledRoundParam_mem_Icc a₁).2)

private lemma fract_scaledRoundParam_mem_Icc (a₁ : ActionInterval) :
    scaledRoundParam a₁ - (⌊scaledRoundParam a₁⌋₊ : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨by linarith [Nat.floor_le (scaledRoundParam_mem_Icc a₁).1],
    by linarith [(Nat.lt_floor_add_one (scaledRoundParam a₁)).le]⟩

/-- Point-mass weight of `bernoulliRoundPMF a₁` on `r ∈ Fin 11`. -/
noncomputable def bernoulliRoundWeight (a₁ : ActionInterval) (r : Fin 11) : ℝ≥0∞ :=
  let t := scaledRoundParam a₁; let m := ⌊t⌋₊; let p := t - (m : ℝ)
  (if m = r.val then ENNReal.ofReal (1 - p) else 0) +
    (if min (m + 1) 10 = r.val then ENNReal.ofReal p else 0)

theorem bernoulliRoundWeight_def (a₁ : ActionInterval) (r : Fin 11) : bernoulliRoundWeight a₁ r =
    (if ⌊scaledRoundParam a₁⌋₊ = r.val then
      ENNReal.ofReal (1 - (scaledRoundParam a₁ - (⌊scaledRoundParam a₁⌋₊ : ℝ))) else 0) +
    (if min (⌊scaledRoundParam a₁⌋₊ + 1) 10 = r.val then
      ENNReal.ofReal (scaledRoundParam a₁ - (⌊scaledRoundParam a₁⌋₊ : ℝ)) else 0) := by rfl

private lemma sum_fin11_ite_val {α : Type*} [AddCommMonoid α] (r₀ : Fin 11) (f : Fin 11 → α) :
    (∑ r : Fin 11, if r₀.val = r.val then f r else 0) = f r₀ := by
  rw [Finset.sum_eq_single r₀]
  exacts [by simp, fun b _ hb ↦ by simp [Fin.val_ne_of_ne hb.symm],
    fun h ↦ absurd (Finset.mem_univ _) h]

private lemma sum_bernoulliRoundWeight (a₁ : ActionInterval) :
    ∑ r : Fin 11, bernoulliRoundWeight a₁ r = 1 := by
  simp_rw [bernoulliRoundWeight_def, Finset.sum_add_distrib]
  let r₀ : Fin 11 := ⟨⌊scaledRoundParam a₁⌋₊, by have := natFloor_scaledRoundParam_le_ten a₁; omega⟩
  let r₁ : Fin 11 := ⟨min (⌊scaledRoundParam a₁⌋₊ + 1) 10, by omega⟩
  have h0 := sum_fin11_ite_val r₀ (fun _ ↦
    ENNReal.ofReal (1 - (scaledRoundParam a₁ - (⌊scaledRoundParam a₁⌋₊ : ℝ))))
  have h1 := sum_fin11_ite_val r₁ (fun _ ↦
    ENNReal.ofReal (scaledRoundParam a₁ - (⌊scaledRoundParam a₁⌋₊ : ℝ)))
  change (∑ r : Fin 11, if r₀.val = r.val then _ else 0) +
    (∑ r : Fin 11, if r₁.val = r.val then _ else 0) = 1
  rw [h0, h1]; have hp := fract_scaledRoundParam_mem_Icc a₁
  rw [← ENNReal.ofReal_add (by linarith [hp.2]) hp.1, sub_add_cancel, ENNReal.ofReal_one]

/-- PMF on `Fin 11` for `r = ⌊\tilde{a}^1⌋ + ε` with `ε ~ Ber(\tilde{a}^1 - ⌊\tilde{a}^1⌋)`. -/
noncomputable def bernoulliRoundPMF (a₁ : ActionInterval) : PMF (Fin 11) :=
  PMF.ofFintype (bernoulliRoundWeight a₁) (sum_bernoulliRoundWeight a₁)

@[simp] theorem bernoulliRoundPMF_apply (a₁ : ActionInterval) (r : Fin 11) :
    bernoulliRoundPMF a₁ r = bernoulliRoundWeight a₁ r := PMF.ofFintype_apply _ r

/-- Unbiasedness of Bernoulli fractional-round randomization: `𝔼[r] = scaledRoundParam a₁`. -/
theorem bernoulliRoundPMF_expectation (a₁ : ActionInterval) :
    (∑ r : Fin 11, (r.val : ℝ) * (bernoulliRoundPMF a₁ r).toReal) = scaledRoundParam a₁ := by
  have hp := fract_scaledRoundParam_mem_Icc a₁
  let p := scaledRoundParam a₁ - (⌊scaledRoundParam a₁⌋₊ : ℝ)
  have htoReal : ∀ r : Fin 11, (bernoulliRoundPMF a₁ r).toReal =
      (if ⌊scaledRoundParam a₁⌋₊ = r.val then 1 - p else 0) +
      (if min (⌊scaledRoundParam a₁⌋₊ + 1) 10 = r.val then p else 0) := fun r ↦ by
    rw [bernoulliRoundPMF_apply, bernoulliRoundWeight_def,
      ENNReal.toReal_add (by split_ifs <;> simp) (by split_ifs <;> simp)]
    congr 1
    · split_ifs; exacts [ENNReal.toReal_ofReal (by linarith [hp.2]), ENNReal.toReal_zero]
    · split_ifs; exacts [ENNReal.toReal_ofReal hp.1, ENNReal.toReal_zero]
  simp_rw [htoReal, mul_add, Finset.sum_add_distrib]
  let r₀ : Fin 11 := ⟨⌊scaledRoundParam a₁⌋₊, by have := natFloor_scaledRoundParam_le_ten a₁; omega⟩
  let r₁ : Fin 11 := ⟨min (⌊scaledRoundParam a₁⌋₊ + 1) 10, by omega⟩
  change (∑ r : Fin 11, (r.val : ℝ) * (if r₀.val = r.val then 1 - p else 0)) +
    (∑ r : Fin 11, (r.val : ℝ) * (if r₁.val = r.val then p else 0)) = scaledRoundParam a₁
  simp_rw [mul_ite, mul_zero, sum_fin11_ite_val r₀ (fun r ↦ (r.val : ℝ) * (1 - p)),
    sum_fin11_ite_val r₁ (fun r ↦ (r.val : ℝ) * p)]
  rcases lt_or_eq_of_le (natFloor_scaledRoundParam_le_ten a₁) with hlt | heq10
  · dsimp only [r₀, r₁, p]; rw [Nat.min_eq_left (by omega)]; push_cast; ring
  · have h10_le : (10 : ℝ) ≤ scaledRoundParam a₁ := by
      have := Nat.floor_le (scaledRoundParam_mem_Icc a₁).1; rwa [heq10, Nat.cast_ofNat] at this
    dsimp only [r₀, r₁, p]
    rw [heq10, le_antisymm (scaledRoundParam_mem_Icc a₁).2 h10_le]; norm_num

private noncomputable def bernoulliRoundKernel : Kernel ActionInterval (Fin 11) where
  toFun a₁ := (bernoulliRoundPMF a₁).toMeasure
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s _ ↦ ?_; classical
    rw [show (fun a₁ : ActionInterval ↦ (bernoulliRoundPMF a₁).toMeasure s) =
        fun a₁ ↦ ∑ r : Fin 11, if r ∈ s then bernoulliRoundWeight a₁ r else 0 by
      ext a₁; rw [PMF.toMeasure_apply_fintype]
      exact Finset.sum_congr rfl fun r _ ↦ by by_cases hr : r ∈ s <;> simp [hr]]
    have hsc : Measurable scaledRoundParam := by rw [funext scaledRoundParam_def]; fun_prop
    have hfl : Measurable (fun a₁ : ActionInterval ↦ ⌊scaledRoundParam a₁⌋₊) := hsc.nat_floor
    have hfr : Measurable (fun a₁ : ActionInterval ↦
        scaledRoundParam a₁ - (⌊scaledRoundParam a₁⌋₊ : ℝ)) :=
      hsc.sub ((measurable_from_nat (α := ℝ)).comp hfl)
    refine Finset.measurable_sum Finset.univ fun r _ ↦ ?_
    by_cases hrs : r ∈ s
    · simp only [hrs, ↓reduceIte, bernoulliRoundWeight_def]
      exact (Measurable.ite ((measurableSet_singleton r.val).preimage hfl)
          (measurable_const.sub hfr).ennreal_ofReal measurable_const).add
        (Measurable.ite ((measurableSet_singleton r.val).preimage
            ((measurable_of_countable (fun n : ℕ ↦ min (n + 1) 10)).comp hfl))
          hfr.ennreal_ofReal measurable_const)
    · simp only [hrs, ↓reduceIte]; exact measurable_const

private instance instIsMarkovKernelBernoulliRound : IsMarkovKernel bernoulliRoundKernel :=
  ⟨fun a₁ ↦ by change IsProbabilityMeasure (bernoulliRoundPMF a₁).toMeasure; infer_instance⟩

/-- Open-loop `H`-round action schedule `a_t = a₂` for `t = r` and `0` otherwise. -/
def oneStepActionSchedule {H : ℕ} (r : Fin 11) (a₂ : ActionInterval) (t : Fin H) : ℝ :=
  if t.val = r.val then (a₂ : ℝ) else 0

theorem oneStepActionSchedule_def {H : ℕ} (r : Fin 11) (a₂ : ActionInterval) (t : Fin H) :
    oneStepActionSchedule r a₂ t = if t.val = r.val then (a₂ : ℝ) else 0 := by rfl

@[simp] theorem oneStepActionSchedule_apply {H : ℕ} (r : Fin 11) (a₂ : ActionInterval) (t : Fin H) :
    oneStepActionSchedule r a₂ t = if t.val = r.val then (a₂ : ℝ) else 0 := by rfl

private noncomputable def rolloutAux {H B : ℕ} (T_elec : ℝ → PhasePoint → PhasePoint)
    (s₀ : Fin B → PhasePoint × Bool) (r : Fin 11) (a₂ : ActionInterval)
    (ε : Fin H → ℝ × ℝ × ℝ) : ℕ → (Fin B → PhasePoint × Bool) × Bool
  | 0 => (s₀, false)
  | m + 1 => if hm : m < H then thousandHidStep T_elec (rolloutAux T_elec s₀ r a₂ ε m)
      (oneStepActionSchedule r a₂ ⟨m, hm⟩) (ε ⟨m, hm⟩) else rolloutAux T_elec s₀ r a₂ ε m

/-- `H`-round internal rollout `\tilde{s}_H` under kick `a₂` at round `r`. -/
noncomputable def oneStepRollout {H B : ℕ} (T_elec : ℝ → PhasePoint → PhasePoint)
    (s₀ : Fin B → PhasePoint × Bool) (r : Fin 11) (a₂ : ActionInterval)
    (ε : Fin H → ℝ × ℝ × ℝ) : Fin B → PhasePoint × Bool := (rolloutAux T_elec s₀ r a₂ ε H).1

private lemma measurable_oneStepRollout {H B : ℕ} {T_elec : ℝ → PhasePoint → PhasePoint}
    (hT : Measurable (Function.uncurry T_elec)) :
    Measurable (fun q : (Fin B → PhasePoint × Bool) × Fin 11 × ActionInterval ×
        (Fin H → ℝ × ℝ × ℝ) ↦ oneStepRollout T_elec q.1 q.2.1 q.2.2.1 q.2.2.2) := by
  let Q := (Fin B → PhasePoint × Bool) × Fin 11 × ActionInterval × (Fin H → ℝ × ℝ × ℝ)
  suffices ∀ m : ℕ, Measurable (fun q : Q ↦ rolloutAux T_elec q.1 q.2.1 q.2.2.1 q.2.2.2 m) from
    measurable_fst.comp (this H)
  intro m; induction m with
  | zero => exact measurable_fst.prodMk measurable_const
  | succ m ih =>
    dsimp only [rolloutAux]; split_ifs with hm
    · let t : Fin H := ⟨m, hm⟩
      have hrSet : MeasurableSet {q : Q | t.val = q.2.1.val} := by
        have hm' : Measurable (fun q : Q ↦ decide (t.val = q.2.1.val)) :=
          (measurable_of_countable (fun r : Fin 11 ↦ decide (t.val = r.val))).comp (by fun_prop)
        convert (measurableSet_singleton true).preimage hm' with q; simp
      have hsched : Measurable (fun q : Q ↦ oneStepActionSchedule q.2.1 q.2.2.1 t) := by
        rw [show (fun q : Q ↦ oneStepActionSchedule q.2.1 q.2.2.1 t) =
            fun q ↦ if t.val = q.2.1.val then (q.2.2.1 : ℝ) else 0 by ext q; simp]
        exact Measurable.ite hrSet (by fun_prop) measurable_const
      exact (measurable_thousandHidStep hT).comp (ih.prodMk (hsched.prodMk (by fun_prop)))
    · exact ih

section Model4
variable (T_elec : ℝ → PhasePoint → PhasePoint) (hT : Measurable (Function.uncurry T_elec))
  (z : PhasePoint) (H_theta : Matrix (Fin 51) (Fin 51) ℝ → EuclideanSpace ℝ (Fin 4))
  (hH : Continuous H_theta) (va vx vpx : ℝ≥0)
  (μ_mean : Measure PhasePoint) [IsProbabilityMeasure μ_mean]

private noncomputable def oneStepThousandElectronPOMDPN (H B : ℕ) :
    PartiallyObservableMDP OneStepObsState (Fin B → PhasePoint × Bool)
      (ActionInterval × ActionInterval) where
  N := 1
  p :=
    let S := (OneStepObsState × (Fin B → PhasePoint × Bool)) × (ActionInterval × ActionInterval)
    let stepNoise := Measure.pi fun _ : Fin H ↦
      (gaussianReal 0 va).prod ((gaussianReal 0 vx).prod (gaussianReal 0 vpx))
    let rKern := bernoulliRoundKernel.comap (fun p : S ↦ p.2.1) (measurable_fst.comp measurable_snd)
    (Kernel.id ×ₖ (rKern ×ₖ Kernel.const S stepNoise)).map fun p ↦
      let s₁ := oneStepRollout T_elec p.1.1.2 p.2.1 p.1.2.2 p.2.2
      let μ₁ := survivingEmpiricalMean s₁
      ((μ₁, H_theta (electronHistogram51 z μ₁ s₁)), s₁)
  isMarkov_p := by
    let P := ((OneStepObsState × (Fin B → PhasePoint × Bool)) × (ActionInterval × ActionInterval)) ×
      (Fin 11 × (Fin H → ℝ × ℝ × ℝ))
    have hs₁ : Measurable (fun p : P ↦ oneStepRollout T_elec p.1.1.2 p.2.1 p.1.2.2 p.2.2) :=
      (measurable_oneStepRollout hT).comp
        (show Measurable fun p : P ↦ (p.1.1.2, p.2.1, p.1.2.2, p.2.2) by fun_prop)
    have hμ₁ : Measurable (fun p : P ↦
        survivingEmpiricalMean (oneStepRollout T_elec p.1.1.2 p.2.1 p.1.2.2 p.2.2)) := by fun_prop
    have hI₁ := hH.measurable.comp ((measurable_electronHistogram51 z).comp (hμ₁.prodMk hs₁))
    exact Kernel.IsMarkovKernel.map _ ((hμ₁.prodMk hI₁).prodMk hs₁)
  p₀ := (thousandInitialMeasure (B := B) μ_mean).map Prod.fst
  isProb_p₀ := (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr inferInstance
  r := fun _ ↦ 0; measurable_r := measurable_const; β := 1; β_pos := zero_lt_one; β_le_one := le_rfl
  g := fun os ↦ survivingCountReal os.2
  measurable_g := measurable_survivingCountReal.comp measurable_snd

/-- **Model 4 (`oneStepThousandElectronPOMDP`)**: the realistic 1-step (`N = 1`) 1000-electron
POMDP with action space `[-1, 1] × [-1, 1]` and Bernoulli fractional-round selection. -/
noncomputable def oneStepThousandElectronPOMDP :
    PartiallyObservableMDP OneStepObsState OneStepHidState (ActionInterval × ActionInterval) :=
  oneStepThousandElectronPOMDPN T_elec hT z H_theta hH va vx vpx μ_mean 1000 1000

/-- For every initial observation `x₀`, the underlying MDP of Model 4 satisfies `(A_N)`. -/
theorem isUpperRewardIntegrable_oneStepThousandElectronPOMDP (x₀ : OneStepObsState) :
    ((oneStepThousandElectronPOMDP T_elec hT z H_theta hH va vx vpx μ_mean).toMDP
      x₀).IsUpperRewardIntegrable := by
  have hgen : ∀ (B : ℕ) (x : OneStepObsState),
      ((oneStepThousandElectronPOMDPN T_elec hT z H_theta hH va vx vpx μ_mean 1000 B).toMDP
        x).IsUpperRewardIntegrable := fun B x ↦
    isUpperRewardIntegrable_of_boundedAbove _
      ⟨0, (B : ℝ), fun _ ↦ le_rfl, fun os ↦ (survivingCountReal_mem_Icc os.2).2.2⟩
  exact hgen 1000 x₀

end Model4

/-- Specialization of Model 4 (`main.tex` line 2312) with the `code:cnn_structure` (`cnn_used`)
ReLU convolutional histogram encoder `evalHistogramReLUCNN`. -/
noncomputable def oneStepThousandElectronReLUCNNPOMDP (T_elec : ℝ → PhasePoint → PhasePoint)
    (hT : Measurable (Function.uncurry T_elec)) (z : PhasePoint)
    (W₁ : Fin 8 → Fin 1 → Matrix (Fin 6) (Fin 6) ℝ) (b₁ : Fin 8 → ℝ)
    (W₂ : Fin 4 → Fin 8 → Matrix (Fin 3) (Fin 3) ℝ) (b₂ : Fin 4 → ℝ)
    (W₃ : Fin 4 → Fin 4 → Matrix (Fin 2) (Fin 2) ℝ) (b₃ : Fin 4 → ℝ)
    (W₄ : Fin 2 → Fin 4 → Matrix (Fin 2) (Fin 2) ℝ) (b₄ : Fin 2 → ℝ)
    (θ_out : (feedforwardMLPSpec 1 ![2 * (2 * 2), 4] Real.relu).Parameters)
    (va vx vpx : ℝ≥0) (μ_mean : Measure PhasePoint) [IsProbabilityMeasure μ_mean] :
    PartiallyObservableMDP OneStepObsState OneStepHidState (ActionInterval × ActionInterval) :=
  oneStepThousandElectronPOMDP T_elec hT z (evalHistogramReLUCNN W₁ b₁ W₂ b₂ W₃ b₃ W₄ b₄ θ_out)
    (continuous_evalHistogramReLUCNN W₁ b₁ W₂ b₂ W₃ b₃ W₄ b₄ θ_out) va vx vpx μ_mean

section ModelErrataCounterexamples

/-- Counterexample to covariance symmetry and positive definiteness under unconstrained
entrywise `ℝ^{2,2}` Gaussian perturbations (`main.tex` lines 1708, 1711). -/
theorem distCovNoise_not_symm_posDef_counterexample :
    ∃ E : Matrix (Fin 2) (Fin 2) ℝ,
      ¬ (1 + E).IsSymm ∧ ¬ (1 + E).PosDef := by
  refine ⟨Matrix.of ![![-2, 1], ![0, -2]], ?_, ?_⟩
  · intro hsym
    have h01 := congr_fun (congr_fun hsym 0) 1
    norm_num at h01
  · intro hpd
    have h01 := congr_fun (congr_fun hpd.1.eq 0) 1
    norm_num at h01

/-- Slot-count mismatch in Model 1 (`main.tex` lines 1700, 1713, 1731): `m ≤ 999` yields `1000`
slots, whereas horizon `N = 1000` (`t = 0..1000`) and `1001`-times truncation require `1001` slots,
and dropping round `0` leaves `t + (999 - t - 1)` slots for `t < 999`. -/
theorem distStateSlotCount_counterexample :
    (1000 + 1 : ℕ) ≠ 1000 ∧ ∀ t : ℕ, t < 999 → (t + 1) + (999 - t - 1) ≠ 1000 := by
  refine ⟨by omega, fun t ht ↦ by omega⟩

/-- Counterexample to writing `f^t` instead of `f^{t+1}` at `main.tex` line 1782 (`t = 0`):
untruncated `truncNormalIter 0` integrates to `1`, whereas round-0 septum truncation
(`L1758`, `truncNormalIter 1`) strictly has mass `< 1`. -/
theorem distTruncatedCount_zero_counterexample :
    (∫ x, truncNormalIter 0 (0 : PhasePoint) 1 Fin.elim0 Fin.elim0 x) ≠
      ∫ x, truncNormalIter 1 (0 : PhasePoint) 1
        (fun _ ↦ phaseVec septumPositionMm 0) (fun _ ↦ phaseVec 1 0) x := by
  have hint0 : (∫ x, truncNormalIter 0 (0 : PhasePoint) 1 Fin.elim0 Fin.elim0 x) = 1 := by
    have hwd := multivariateGaussian_eq_withDensity (Matrix.PosDef.one (n := Fin 2) (R := ℝ)) 0
    have hfn : truncNormalIter 0 (0 : PhasePoint) 1 Fin.elim0 Fin.elim0 =
        multivariateGaussianPDFReal 0 1 :=
      funext fun x ↦ truncNormalIter_zero (0 : PhasePoint) 1 Fin.elim0 Fin.elim0 x
    rw [hfn, integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun x ↦ multivariateGaussianPDFReal_nonneg 0 1 x)
      (measurable_multivariateGaussianPDFReal 0 1).aestronglyMeasurable]
    have heq : (fun x ↦ ENNReal.ofReal
        (multivariateGaussianPDFReal (0 : PhasePoint) (1 : Matrix (Fin 2) (Fin 2) ℝ) x)) =
        multivariateGaussianPDF (0 : PhasePoint) (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      ext x; rw [multivariateGaussianPDF_def]
    rw [heq, ← Measure.restrict_univ (μ := volume), ← withDensity_apply _ MeasurableSet.univ,
      ← hwd, measure_univ, ENNReal.toReal_one]
  have hz : phaseVec (1 : ℝ) 0 ≠ 0 := by
    intro h
    have h0 := congr_fun (congr_arg WithLp.ofLp h) 0
    simp at h0
  have hlt : (∫ x, truncNormalIter 1 (0 : PhasePoint) 1
      (fun _ ↦ phaseVec septumPositionMm 0) (fun _ ↦ phaseVec 1 0) x) < 1 := by
    simp only [truncNormalIter_one]
    exact (integral_truncNormal1_lt_one (0 : PhasePoint) Matrix.PosDef.one
      (phaseVec septumPositionMm 0) hz).2
  rw [hint0]; exact ne_of_gt hlt

/-- Counterexample to un-clamped `r_{t+1} = r_t + 1` (`main.tex` line 1809) from `r_0 = 1`
(`line 1822`) within `{0, …, 1000}` (`line 1800`): after `1000` transitions `r_{1000} = 1001`. -/
theorem singleElectron_round_overflow_counterexample :
    Nat.succ^[1000] 1 ∉ Set.Icc (0 : ℕ) 1000 := by
  have hiter : ∀ k : ℕ, Nat.succ^[k] 1 = k + 1 := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih]
  rw [hiter 1000, Set.mem_Icc]
  omega

/-- Counterexample showing `bessyInitialCov` from Ch. 4 (`main.tex` lines 1880–1883, 1948–1952)
differs from `bessyInitialCovFromStd = diag(σ_x^2, σ_px^2)` induced by §5.1.1 (`line 2044`). -/
theorem bessyInitialCov_ne_sq_std_counterexample :
    bessyInitialCov ≠ bessyInitialCovFromStd := by
  intro h
  have h00 := congr_fun (congr_fun h 0) 0
  norm_num [bessyInitialCov_def, bessyInitialCovFromStd_def, initialBeamStdX_def] at h00

/-- Witness showing that Model 4's literal `s_0 = (cloud, 0) : ElectronCloud × Bool` (`main.tex`
line 1944) carries an extra trailing latch component omitted from `E_Y = ElectronCloud` (`L1907`),
so `Prod.fst` forgets the trailing bit. -/
theorem oneStep_initial_state_dimension_mismatch (c : ElectronCloud) :
    (c, false) ≠ (c, true) ∧ (c, false).1 = (c, true).1 :=
  ⟨by simp, rfl⟩

end ModelErrataCounterexamples

end Papers.arxiv_2405_08824
