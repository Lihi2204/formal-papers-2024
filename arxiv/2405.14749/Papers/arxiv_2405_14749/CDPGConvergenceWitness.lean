module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xian Yu, Minheng Xiao, Lei Ying, "On the
   Approximation and Convergence of Distributional Policy Gradient Algorithms for Risk-Sensitive
   Reinforcement Learning", arXiv:2405.14749 (v3), https://arxiv.org/abs/2405.14749. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_14749.CDPGConvergence
public import Papers.arxiv_2405_14749.CliffwalkAndErrata

/-!
# Non-Degenerate Joint Convergence Witness and Cliffwalk Absorption (`arXiv:2405.14749v3`)

Concrete witnesses for `CDPGConvergence` (`root.tex:495-500, 575-599, 1053, 1168-1287`):

1. **Joint `cdpgConvergence` witness (`convWitnessMDP`, `convWitnessPolicy`)**: 3-state, 2-action
   stochastic absorbing MDP and 1-parameter linear softmax policy satisfying all hypotheses of
   `cdpgConvergence` jointly, with exact CVaR objective `20 + (40 / 3) * logisticSig (θ 0)`,
   uniform `(1 - α)`-quantile margin `1 / 8` at `α = 3 / 8`, and trajectory-dependent oracle
   budget `k : ℕ → ℕ`.
2. **Cliffwalk a.s.-absorption & divergence-closure witness (`cliffwalkMDP`,
   `cliffwalkShortestPolicy`, `section:Numerical`, `sec:setup`, `fig:cliffwalk`,
   `root.tex:591-599`)**:
   proves that `cliffwalkMDP` has zero-cost absorbing state `8`, violates deterministic
   bounded-horizon reachability for every `H : ℕ` along the Cliff slip cycle `6 → 3 → 7 → 6`,
   yet reaches state `8` almost surely in finite time from start state `6`, instantiating
   `probMeasureGradError_absorbing_le`.

## Main declarations

- `Papers.«arxiv-2405.14749».convWitnessMDP`,
  `Papers.«arxiv-2405.14749».convWitnessPolicy`,
  `Papers.«arxiv-2405.14749».convWitnessDpi`,
  `Papers.«arxiv-2405.14749».convWitness_cdpgConvergence_joint_witness`.
- `Papers.«arxiv-2405.14749».cliffwalkMDP_isZeroCostAbsorbingState_eight`,
  `Papers.«arxiv-2405.14749».cliffwalk_shortest_not_bounded_absorbing`,
  `Papers.«arxiv-2405.14749».cliffwalk_shortest_ae_absorbing`,
  `Papers.«arxiv-2405.14749».cliffwalk_shortest_probMeasureGradError_absorbing_le`.

## Source correspondence

Complements `Papers.«arxiv-2405.14749».CDPGConvergence` (`theorem:CDPG_Convergence`,
`lemma:ProbMeasureGradError`) and `Papers.«arxiv-2405.14749».CliffwalkAndErrata` (`root.tex:495-500,
575-599, 1053, 1168-1287`).

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_14749

open Filter MeasureTheory ProbabilityTheory PaperLib.ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology InnerProductSpace Papers.arxiv_2405_14749

universe u

section JointConvergenceWitness

/-- Non-degenerate 3-state, 2-action stochastic absorbing MDP (`Fin 3`, actions `Bool`) with
`γ = 1 / 2`, `cMin = 0`, `cMax = 20` (`zMin = 0`, `zMax = 40`):
- state `2` is zero-cost absorbing (`cost 2 _ = 0`, `trans 2 _ = PMF.pure 2`);
- state `1` transitions deterministically to `2` with cost `20`;
- state `0` transitions to `1` (`cost = 0`) under `false`, and uniformly to `{1, 2}` (`cost = 20`)
  under `true`. -/
def convWitnessMDP : FiniteMDP (Fin 3) Bool where
  trans s a :=
    if s = 0 then
      if a then
        PMF.ofFintype (fun s' : Fin 3 ↦
          if s' = 1 then (1 / 2 : ℝ≥0∞) else if s' = 2 then (1 / 2 : ℝ≥0∞) else 0)
          (by
            rw [Fin.sum_univ_three]
            simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, zero_add]
            rw [← ENNReal.add_div, show (1 : ℝ≥0∞) + 1 = 2 by norm_num,
              ENNReal.div_self (by norm_num) (by norm_num)])
      else PMF.pure 1
    else PMF.pure 2
  cost s a := if s = 0 then (if a then 20 else 0) else if s = 1 then 20 else 0
  gamma := 1 / 2
  cMin := 0
  cMax := 20
  gamma_nonneg := by norm_num
  gamma_lt_one := by norm_num
  cost_mem_Icc s a := by fin_cases s <;> cases a <;> constructor <;> norm_num

private lemma convWitnessMDP_zMin : convWitnessMDP.zMin = 0 := by
  rw [FiniteMDP.zMin_def]; simp [convWitnessMDP]

private lemma convWitnessMDP_zMax : convWitnessMDP.zMax = 40 := by
  rw [FiniteMDP.zMax_def]; simp [convWitnessMDP]; norm_num

private lemma convWitnessMDP_absorbing_two :
    IsZeroCostAbsorbingState convWitnessMDP (2 : Fin 3) := by
  rw [isZeroCostAbsorbingState_iff]
  exact ⟨fun a ↦ by simp [convWitnessMDP], fun a ↦ by simp [convWitnessMDP]⟩

private lemma gridProjPointWeight_040_val (y : ℝ) (j : Fin 3) :
    gridProjPointWeight 0 40 3 y j =
      if j = 0 then min 1 (max (1 - y / 20) 0)
      else if j = 1 then max (1 - |y - 20| / 20) 0
      else min 1 (max (1 - (40 - y) / 20) 0) := by
  have hsp : gridSpacing 0 40 3 = 20 := by rw [gridSpacing_def]; norm_num
  fin_cases j <;> simp [gridProjPointWeight_apply, hsp]; norm_num

/-- 1-parameter `linearSoftmaxPolicy` on `convWitnessMDP` favoring `true` at state `0`. -/
def convWitnessPolicy : ParamPolicy (EuclideanSpace ℝ (Fin 1)) (Fin 3) Bool :=
  linearSoftmaxPolicy 1 fun (s : Fin 3) (a : Bool) ↦
    WithLp.toLp 2 ![if s = 0 ∧ a = true then (1 : ℝ) else 0]

private lemma convWitnessPolicy_def : convWitnessPolicy =
    linearSoftmaxPolicy 1 fun (s : Fin 3) (a : Bool) ↦
      WithLp.toLp 2 ![if s = 0 ∧ a = true then (1 : ℝ) else 0] := rfl

private lemma convWitnessPolicy_prob_zero (θ : EuclideanSpace ℝ (Fin 1)) (a : Bool) :
    convWitnessPolicy.prob θ 0 a =
      if a = true then logisticSig (θ 0) else 1 - logisticSig (θ 0) := by
  rw [convWitnessPolicy_def, linearSoftmaxPolicy_prob, gibbsWeight_def, Fintype.sum_bool]
  simp_rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, Fin.sum_univ_one, star_trivial, Matrix.cons_val_zero, Fin.isValue,
    true_and, Bool.false_eq_true, ↓reduceIte, one_mul, zero_mul, div_one,
    Real.exp_zero, logisticSig_apply]
  have hexp : Real.exp (θ 0) ≠ 0 := (Real.exp_pos _).ne'
  have hden : 1 + Real.exp (-(θ 0)) ≠ 0 := by positivity
  cases a
  · simp only [Bool.false_eq_true, ↓reduceIte, zero_mul, Real.exp_zero]
    rw [Real.exp_neg]; field_simp [hexp, hden]; ring
  · simp only [↓reduceIte, one_mul]; rw [Real.exp_neg]; field_simp [hexp, hden]

/-- Explicit derivative `∇_θ π_θ(a ∣ s)` of `convWitnessPolicy` at any parameter `θ`. -/
def convWitnessDpi (θ : EuclideanSpace ℝ (Fin 1)) (s : Fin 3) (a : Bool) :
    EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
  if s = 0 then ((if a = true then (1 : ℝ) else -1) *
    (logisticSig (θ 0) * (1 - logisticSig (θ 0)))) • EuclideanSpace.proj (0 : Fin 1) else 0

private lemma hasFDerivAt_convWitnessPolicy (θ : EuclideanSpace ℝ (Fin 1)) (s : Fin 3) (a : Bool) :
    HasFDerivAt (fun θ' ↦ convWitnessPolicy.prob θ' s a) (convWitnessDpi θ s a) θ := by
  have hd := hasFDerivAt_linearSoftmaxPolicy_prob (one_ne_zero : (1 : ℝ) ≠ 0)
    (fun (s' : Fin 3) (a' : Bool) ↦ WithLp.toLp 2 ![if s' = 0 ∧ a' = true then (1 : ℝ) else 0])
    θ s a
  refine hd.congr_fderiv ?_
  ext v; rw [innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, Fin.sum_univ_one, PiLp.smul_apply, PiLp.sub_apply,
    Fintype.sum_bool, smul_eq_mul, Matrix.cons_val_zero, convWitnessDpi,
    apply_ite (fun f : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ ↦ f v), smul_apply, zero_apply,
    PiLp.proj_apply]
  rw [← convWitnessPolicy_def]
  fin_cases s
  · dsimp only
    have hpt := convWitnessPolicy_prob_zero θ true
    have hpf := convWitnessPolicy_prob_zero θ false
    simp only [↓reduceIte] at hpt; simp only [Bool.false_eq_true, ↓reduceIte] at hpf
    rw [show ∀ h : 0 < 3, (⟨0, h⟩ : Fin 3) = 0 from fun _ ↦ rfl]
    cases a <;>
      simp only [↓reduceIte, Bool.false_eq_true, div_one, hpt, hpf,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, true_and] <;>
      ring
  · simp
  · simp

private lemma convWitness_catStateProbs (θ : EuclideanSpace ℝ (Fin 1)) (s : Fin 3) :
    catStateProbs convWitnessMDP 3 (convWitnessPolicy.policy θ) s =
      if s = 0 then ![1 / 2 * (1 - logisticSig (θ 0)),
        1 / 2 + 1 / 4 * logisticSig (θ 0), 1 / 4 * logisticSig (θ 0)]
      else if s = 1 then ![0, 1, 0] else ![1, 0, 0] := by
  have hN : 2 ≤ 3 := by decide
  have hz : convWitnessMDP.zMin < convWitnessMDP.zMax := by
    rw [convWitnessMDP_zMin, convWitnessMDP_zMax]; norm_num
  have hsp : gridSpacing 0 40 3 = 20 := by rw [gridSpacing_def]; norm_num
  let w : Fin 3 → Fin 3 → ℝ := fun b ↦
    if b = 0 then ![1 / 2 * (1 - logisticSig (θ 0)),
      1 / 2 + 1 / 4 * logisticSig (θ 0), 1 / 4 * logisticSig (θ 0)]
    else if b = 1 then ![0, 1, 0] else ![1, 0, 0]
  have hfix : ∀ b, w b = catBellmanVecOp convWitnessMDP 3 (convWitnessPolicy.policy θ) w b :=
    fun b ↦ by
      ext j; rw [catBellmanVecOp_apply]
      simp_rw [catProjPushforwardVec_apply, convWitnessMDP_zMin, convWitnessMDP_zMax,
        gridProjPointWeight_040_val, gridNode_apply, hsp]
      fin_cases b <;> dsimp only
      · have hp0t := convWitnessPolicy_prob_zero θ true
        have hp0f := convWitnessPolicy_prob_zero θ false
        simp only [↓reduceIte] at hp0t; simp only [Bool.false_eq_true, ↓reduceIte] at hp0f
        rw [show ∀ h : 0 < 3, (⟨0, h⟩ : Fin 3) = 0 from fun _ ↦ rfl]
        rw [Fintype.sum_bool, ← ParamPolicy.prob_apply convWitnessPolicy θ 0 true,
          ← ParamPolicy.prob_apply convWitnessPolicy θ 0 false, hp0t, hp0f]
        fin_cases j <;>
          simp only [w, Fin.sum_univ_three, Fin.isValue, Fin.reduceEq, ↓reduceIte,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, convWitnessMDP,
            PMF.ofFintype_apply, one_ne_zero, ENNReal.toReal_one, ENNReal.toReal_zero,
            ENNReal.toReal_div, ENNReal.toReal_ofNat] <;>
          norm_num <;> ring
      · have hsum1 : (convWitnessPolicy.policy θ 1 true).toReal +
            (convWitnessPolicy.policy θ 1 false).toReal = 1 := by
          simpa [Fintype.sum_bool, ParamPolicy.prob_apply] using
            convWitnessPolicy.sum_prob_eq_one θ 1
        rw [show ∀ h : 1 < 3, (⟨1, h⟩ : Fin 3) = 1 from fun _ ↦ rfl, Fintype.sum_bool]
        fin_cases j <;>
          simp only [w, Fin.sum_univ_three, Fin.isValue, Fin.reduceEq, ↓reduceIte,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, convWitnessMDP,
            PMF.pure_apply, one_ne_zero, ENNReal.toReal_one, ENNReal.toReal_zero] <;>
          norm_num
        linarith [hsum1]
      · have hsum1 : (convWitnessPolicy.policy θ 2 true).toReal +
            (convWitnessPolicy.policy θ 2 false).toReal = 1 := by
          simpa [Fintype.sum_bool, ParamPolicy.prob_apply] using
            convWitnessPolicy.sum_prob_eq_one θ 2
        rw [show ∀ h : 2 < 3, (⟨2, h⟩ : Fin 3) = 2 from fun _ ↦ rfl, Fintype.sum_bool]
        fin_cases j <;>
          simp only [w, Fin.sum_univ_three, Fin.isValue, Fin.reduceEq, ↓reduceIte,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, convWitnessMDP,
            PMF.pure_apply, one_ne_zero, ENNReal.toReal_one, ENNReal.toReal_zero] <;>
          norm_num
        linarith [hsum1]
  let u : Fin 3 → Fin 3 → ℝ := fun b ↦
    catStateProbs convWitnessMDP 3 (convWitnessPolicy.policy θ) b - w b
  have hu_sum : ∀ b, ∑ j : Fin 3, u b j = 0 := fun b ↦ by
    simp only [u, Pi.sub_apply, Finset.sum_sub_distrib,
      (isWeightVec_catStateProbs convWitnessMDP hN hz _ b).sum_eq_one]
    fin_cases b <;> simp [w, Fin.sum_univ_three]
    ring
  have hcram := cramerSupNorm_fixed_sub_le convWitnessMDP hN hz (convWitnessPolicy.policy θ)
    (diff := fun _ ↦ (0 : Fin 3 → ℝ)) hu_sum (fun b ↦ by
      ext j
      have hsub := congrFun (catBellmanVecOp_sub convWitnessMDP 3 (convWitnessPolicy.policy θ)
        (catStateProbs convWitnessMDP 3 (convWitnessPolicy.policy θ)) w b) j
      have h1 := congrFun (catStateProbs_eq_catBellmanVecOp convWitnessMDP hN hz
        (convWitnessPolicy.policy θ) b) j
      have h2 := congrFun (hfix b) j
      dsimp only [u, Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at hsub ⊢; linarith)
  have hzero : cramerSupNorm 3 (fun _ : Fin 3 ↦ (0 : Fin 3 → ℝ)) = 0 :=
    le_antisymm (cramerSupNorm_le fun _ ↦ by simp) (cramerSupNorm_nonneg _ _)
  rw [hzero, mul_zero] at hcram
  have h0 : cramerSupNorm 3 u = 0 := le_antisymm hcram (cramerSupNorm_nonneg _ _)
  have hu0 : u s = 0 := by
    ext i; exact abs_nonpos_iff.mp ((abs_le_two_mul_norm_catPartialSumVec (hu_sum s) i).trans_eq
      (by rw [le_antisymm ((norm_catPartialSumVec_le_cramerSupNorm 3 u s).trans_eq h0)
        (norm_nonneg _), mul_zero]))
  exact sub_eq_zero.mp hu0

private lemma convWitness_catStateProbsGrad_zero (θ : EuclideanSpace ℝ (Fin 1)) (j : Fin 3) :
    catStateProbsGrad convWitnessMDP 3 convWitnessPolicy (convWitnessDpi θ) θ 0 j =
      (![-(1 / 2 : ℝ), 1 / 4, 1 / 4] j *
        (logisticSig (θ 0) * (1 - logisticSig (θ 0)))) • EuclideanSpace.proj (0 : Fin 1) := by
  have hN : 2 ≤ 3 := by decide
  have hz : convWitnessMDP.zMin < convWitnessMDP.zMax := by
    rw [convWitnessMDP_zMin, convWitnessMDP_zMax]; norm_num
  have hsp : gridSpacing 0 40 3 = 20 := by rw [gridSpacing_def]; norm_num
  have hzero12 : ∀ b ≠ 0, ∀ j' v,
      catStateProbsGrad convWitnessMDP 3 convWitnessPolicy (convWitnessDpi θ) θ b j' v = 0 := by
    intro b hb j' v
    have hb_eq : b = 1 ∨ b = 2 := by
      fin_cases b <;> [exact absurd rfl hb; exact Or.inl rfl; exact Or.inr rfl]
    rcases hb_eq with rfl | rfl
    · have hc : ∀ θ', catStateProbs convWitnessMDP 3 (convWitnessPolicy.policy θ') 1 j' =
          (![0, 1, 0] : Fin 3 → ℝ) j' := fun θ' ↦ by rw [convWitness_catStateProbs]; rfl
      have hd := hasFDerivAt_catStateProbs convWitnessMDP hN hz
        (hasFDerivAt_convWitnessPolicy θ) 1 j'
      rw [show (fun θ' ↦ catStateProbs convWitnessMDP 3 (convWitnessPolicy.policy θ') 1 j') =
        fun _ ↦ (![0, 1, 0] : Fin 3 → ℝ) j' from funext hc] at hd
      rw [hd.unique (hasFDerivAt_const _ θ)]; simp
    · rw [catStateProbsGrad_of_absorbing convWitnessMDP hN hz (hasFDerivAt_convWitnessPolicy θ)
        convWitnessMDP_absorbing_two j']; simp
  ext v
  rw [catStateProbsGrad_bellman_eq convWitnessMDP hN hz (hasFDerivAt_convWitnessPolicy θ) 0 j v,
    catBellmanVecOp_apply]
  have hbel0 : ∑ a : Bool, (convWitnessPolicy.policy θ 0 a).toReal *
      ∑ s' : Fin 3, (convWitnessMDP.trans 0 a s').toReal *
        catProjPushforwardVec convWitnessMDP.zMin convWitnessMDP.zMax 3
          (convWitnessMDP.cost 0 a) convWitnessMDP.gamma
          (fun j' ↦ catStateProbsGrad convWitnessMDP 3 convWitnessPolicy
            (convWitnessDpi θ) θ s' j' v) j = 0 := by
    refine Finset.sum_eq_zero fun a _ ↦ mul_eq_zero.mpr (Or.inr ?_)
    rw [Fin.sum_univ_three]
    have ht0 : convWitnessMDP.trans 0 a 0 = 0 := by cases a <;> simp [convWitnessMDP]
    have ht1 : catProjPushforwardVec convWitnessMDP.zMin convWitnessMDP.zMax 3
        (convWitnessMDP.cost 0 a) convWitnessMDP.gamma (fun j' ↦
          catStateProbsGrad convWitnessMDP 3 convWitnessPolicy (convWitnessDpi θ) θ 1 j' v) j =
        0 := by
      simp [catProjPushforwardVec_apply, hzero12 1 (by decide)]
    have ht2 : catProjPushforwardVec convWitnessMDP.zMin convWitnessMDP.zMax 3
        (convWitnessMDP.cost 0 a) convWitnessMDP.gamma (fun j' ↦
          catStateProbsGrad convWitnessMDP 3 convWitnessPolicy (convWitnessDpi θ) θ 2 j' v) j =
        0 := by
      simp [catProjPushforwardVec_apply, hzero12 2 (by decide)]
    simp only [ht0, ht1, ht2, ENNReal.toReal_zero, zero_mul, mul_zero, add_zero]
  rw [hbel0, add_zero, catStateGradVec_apply, Fintype.sum_bool]
  have hact_t : catActionProbs convWitnessMDP 3 (convWitnessPolicy.policy θ) 0 true =
      ![0, 3 / 4, 1 / 4] := by
    ext k; rw [catActionProbs_eq_sum_catProjPushforwardVec convWitnessMDP hN hz]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three,
      convWitness_catStateProbs, catProjPushforwardVec_apply, convWitnessMDP_zMin,
      convWitnessMDP_zMax, gridProjPointWeight_040_val, gridNode_apply, hsp]
    fin_cases k <;>
      simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, one_ne_zero, zero_ne_one,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        convWitnessMDP, PMF.ofFintype_apply, ENNReal.toReal_zero, ENNReal.toReal_div,
        ENNReal.toReal_one, ENNReal.toReal_ofNat] <;>
      norm_num
  have hact_f : catActionProbs convWitnessMDP 3 (convWitnessPolicy.policy θ) 0 false =
      ![1 / 2, 1 / 2, 0] := by
    ext k; rw [catActionProbs_eq_sum_catProjPushforwardVec convWitnessMDP hN hz]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three,
      convWitness_catStateProbs, catProjPushforwardVec_apply, convWitnessMDP_zMin,
      convWitnessMDP_zMax, gridProjPointWeight_040_val, gridNode_apply, hsp]
    fin_cases k <;>
      simp [convWitnessMDP, PMF.pure_apply] <;>
      norm_num
  rw [hact_t, hact_f]
  fin_cases j <;> simp [convWitnessDpi] <;> ring

private lemma logisticSig_deriv_thm (t : ℝ) :
    HasDerivAt logisticSig (logisticSig t * (1 - logisticSig t)) t := by
  have h1 : HasDerivAt (fun x : ℝ ↦ 1 + Real.exp (-x)) (-Real.exp (-t)) t := by
    simpa using ((hasDerivAt_id t).neg.exp).const_add 1
  have hne : 1 + Real.exp (-t) ≠ 0 := by positivity
  rw [logisticSig_def]; convert h1.inv hne using 1; dsimp only; field_simp [hne]; ring

private lemma convWitness_upperTailCVaR_eq (θ : EuclideanSpace ℝ (Fin 1)) :
    upperTailCVaR (catStateReturnMeasure convWitnessMDP 3 (convWitnessPolicy.policy θ) 0)
      (3 / 8) = 20 + (40 / 3 : ℝ) * logisticSig (θ 0) := by
  have hN : 2 ≤ 3 := by decide
  have hz : convWitnessMDP.zMin < convWitnessMDP.zMax := by
    rw [convWitnessMDP_zMin, convWitnessMDP_zMax]; norm_num
  have hα : (3 / 8 : ℝ) ∈ Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hsp : gridSpacing 0 40 3 = 20 := by rw [gridSpacing_def]; norm_num
  have hz0 : gridNode 0 40 3 0 = 0 := by rw [gridNode_def]; simp
  have hz1 : gridNode 0 40 3 1 = 20 := by rw [gridNode_def, hsp]; norm_num
  have hz2 : gridNode 0 40 3 2 = 40 := by rw [gridNode_def, hsp]; norm_num
  have hp : IsProbDist (catStateProbs convWitnessMDP 3 (convWitnessPolicy.policy θ) 0) :=
    isProbDist_catStateProbs convWitnessMDP hN hz (convWitnessPolicy.policy θ) 0
  rw [← finUpperTailCVaR_catStateProbs_eq_upperTailCVaR convWitnessMDP hN hz _ 0 hα,
    finUpperTailCVaR_eq_sInf_rockafellarUryasev hp hα]
  have hs0 : 0 ≤ logisticSig (θ 0) := by rw [logisticSig_apply]; positivity
  have hs1 : logisticSig (θ 0) ≤ 1 := by
    rw [logisticSig_apply]; exact inv_le_one_of_one_le₀ (by linarith [Real.exp_pos (-(θ 0))])
  have hru : ∀ t : ℝ, t + (3 / 8 : ℝ)⁻¹ * ∑ i : Fin 3,
      catStateProbs convWitnessMDP 3 (convWitnessPolicy.policy θ) 0 i *
        max (gridNode convWitnessMDP.zMin convWitnessMDP.zMax 3 i - t) 0 =
      t + (8 / 3 : ℝ) * (1 / 2 * (1 - logisticSig (θ 0)) * max (-t) 0 +
        (1 / 2 + 1 / 4 * logisticSig (θ 0)) * max (20 - t) 0 +
        1 / 4 * logisticSig (θ 0) * max (40 - t) 0) := fun t ↦ by
    rw [Fin.sum_univ_three, convWitness_catStateProbs, convWitnessMDP_zMin, convWitnessMDP_zMax]
    simp only [↓reduceIte, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      hz0, hz1, hz2, zero_sub]
    ring
  simp_rw [hru]
  refine le_antisymm ?_ ?_
  · refine csInf_le ⟨20 + (40 / 3 : ℝ) * logisticSig (θ 0), ?_⟩ ⟨20, by norm_num; ring⟩
    rintro _ ⟨t, rfl⟩
    rcases le_total t 20 with ht | ht
    · have hm0 : 0 ≤ max (-t) 0 := le_max_right _ _
      have hm1 : 20 - t ≤ max (20 - t) 0 := le_max_left _ _
      have hm2 : 40 - t ≤ max (40 - t) 0 := le_max_left _ _
      have hterm0 : 0 ≤ (1 / 2 * (1 - logisticSig (θ 0))) * max (-t) 0 := by nlinarith
      have hterm1 : (1 / 2 + 1 / 4 * logisticSig (θ 0)) * (20 - t) ≤
          (1 / 2 + 1 / 4 * logisticSig (θ 0)) * max (20 - t) 0 := by nlinarith
      have hterm2 : 1 / 4 * logisticSig (θ 0) * (40 - t) ≤
          1 / 4 * logisticSig (θ 0) * max (40 - t) 0 := by nlinarith
      nlinarith
    · have hm0 : 0 ≤ max (-t) 0 := le_max_right _ _
      have hm1 : 0 ≤ max (20 - t) 0 := le_max_right _ _
      have hm2 : 40 - t ≤ max (40 - t) 0 := le_max_left _ _
      have hterm0 : 0 ≤ (1 / 2 * (1 - logisticSig (θ 0))) * max (-t) 0 := by nlinarith
      have hterm1 : 0 ≤ (1 / 2 + 1 / 4 * logisticSig (θ 0)) * max (20 - t) 0 := by nlinarith
      have hterm2 : 1 / 4 * logisticSig (θ 0) * (40 - t) ≤
          1 / 4 * logisticSig (θ 0) * max (40 - t) 0 := by nlinarith
      nlinarith
  · refine le_csInf ⟨_, ⟨20, rfl⟩⟩ ?_
    rintro _ ⟨t, rfl⟩
    rcases le_total t 20 with ht | ht
    · have hm0 : 0 ≤ max (-t) 0 := le_max_right _ _
      have hm1 : 20 - t ≤ max (20 - t) 0 := le_max_left _ _
      have hm2 : 40 - t ≤ max (40 - t) 0 := le_max_left _ _
      have hterm0 : 0 ≤ (1 / 2 * (1 - logisticSig (θ 0))) * max (-t) 0 := by nlinarith
      have hterm1 : (1 / 2 + 1 / 4 * logisticSig (θ 0)) * (20 - t) ≤
          (1 / 2 + 1 / 4 * logisticSig (θ 0)) * max (20 - t) 0 := by nlinarith
      have hterm2 : 1 / 4 * logisticSig (θ 0) * (40 - t) ≤
          1 / 4 * logisticSig (θ 0) * max (40 - t) 0 := by nlinarith
      nlinarith
    · have hm0 : 0 ≤ max (-t) 0 := le_max_right _ _
      have hm1 : 0 ≤ max (20 - t) 0 := le_max_right _ _
      have hm2 : 40 - t ≤ max (40 - t) 0 := le_max_left _ _
      have hterm0 : 0 ≤ (1 / 2 * (1 - logisticSig (θ 0))) * max (-t) 0 := by nlinarith
      have hterm1 : 0 ≤ (1 / 2 + 1 / 4 * logisticSig (θ 0)) * max (20 - t) 0 := by nlinarith
      have hterm2 : 1 / 4 * logisticSig (θ 0) * (40 - t) ≤
          1 / 4 * logisticSig (θ 0) * max (40 - t) 0 := by nlinarith
      nlinarith

private lemma ae_prefixPMF_ne_zero_traj {S A : Type u} [Fintype S] [Fintype A]
    [MeasurableSpace S] [MeasurableSpace A] [MeasurableSingletonClass S]
    [MeasurableSingletonClass A] (M : FiniteMDP S A) (π₀ : S → PMF A) (s₀ : S) (H : ℕ) :
    ∀ᵐ ω ∂(MDP.trajMeasure M.trans (MDP.StationaryPolicy.toHistoryPolicy π₀) s₀),
      MDP.prefixPMF M.trans (MDP.StationaryPolicy.toHistoryPolicy π₀) s₀ H
        (MDP.trajToHistory H ω) ≠ 0 := by
  let pH := MDP.prefixPMF M.trans (MDP.StationaryPolicy.toHistoryPolicy π₀) s₀ H
  rw [ae_iff]
  have hS : MeasurableSet {h : MDP.History S A H | pH h = 0} :=
    Set.Finite.measurableSet (Set.toFinite _)
  have heq : {ω : ℕ → S × A | ¬ pH (MDP.trajToHistory H ω) ≠ 0} =
      MDP.trajToHistory H ⁻¹' {h : MDP.History S A H | pH h = 0} := by ext ω; simp
  rw [heq, ← Measure.map_apply (MDP.measurable_trajToHistory H) hS,
    MDP.map_trajMeasure_eq_prefixPMF, PMF.toMeasure_apply_fintype]
  exact Finset.sum_eq_zero fun h _ ↦ by
    rw [Set.indicator_apply]; split_ifs with hmem <;> [exact hmem; rfl]

/-- **Joint non-degenerate witness of `lemma:ProbMeasureGradError`, `lemma:CVaR_Grad_Error`, and
`theorem:CDPG_Convergence`** on `convWitnessMDP` (`N = 3`, `α = 3 / 8`, `ε = 1 / 10`): all
hypotheses of `cdpgConvergence` hold jointly on a stochastic absorbing MDP with non-constant CVaR
gradient, yielding `T`, `k : ℕ → ℕ`, and `κ` such that `(T : ℝ)⁻¹ ∑_{t < T} ‖g (θ_seq t)‖² ≤ 1 / 10`
and `∃ t < T, ‖g (θ_seq t)‖² ≤ 1 / 10`. -/
theorem convWitness_cdpgConvergence_joint_witness :
    let N : ℕ := 3
    let α : ℝ := 3 / 8; let ε : ℝ := 1 / 10; let ε_α : ℝ := 1 / 8
    let CP2 : ℝ := 1 / 2
    let η₀ : Fin 3 × Bool → Measure ℝ := fun _ ↦ Measure.dirac 0
    let θ₁ : EuclideanSpace ℝ (Fin 1) := 0
    let δ : ℝ := ((N : ℝ) * α⁻¹ * (convWitnessMDP.zMax - convWitnessMDP.zMin) * CP2)⁻¹
    let g := cvarFinGrad (fun θ ↦ catStateProbsGrad convWitnessMDP N convWitnessPolicy
        (convWitnessDpi θ) θ 0)
      (fun θ ↦ catStateProbs convWitnessMDP N (convWitnessPolicy.policy θ) 0)
      (gridNode convWitnessMDP.zMin convWitnessMDP.zMax N) α
    ∃ (T : ℕ) (k : ℕ → ℕ) (κ : ℝ),
      0 < T ∧ (∀ h : ℕ, 1 ≤ k h) ∧ (∀ h : ℕ, κ * (N : ℝ) * ((h : ℝ) + 1) ≤ (k h : ℝ)) ∧
      (∀ θ, IsStrictUpperQuantileSep
        (catStateProbs convWitnessMDP N (convWitnessPolicy.policy θ) 0) α 1 ∧
        ε_α ≤ quantileMargin
          (catStateProbs convWitnessMDP N (convWitnessPolicy.policy θ) 0) (1 - α) 1) ∧
      (∀ θ, upperTailCVaR (catStateReturnMeasure convWitnessMDP N
          (convWitnessPolicy.policy θ) 0) α = 20 + (40 / 3 : ℝ) * logisticSig (θ 0)) ∧
      (let gradEst := fun θ ↦
          cdpgExpectedCVaRGradVec convWitnessMDP N convWitnessPolicy (convWitnessDpi θ) k η₀ θ 0 α
        let θ_seq := cdpgIter δ gradEst θ₁
        (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ‖g (θ_seq t)‖ ^ 2 ≤ ε ∧
          ∃ t ∈ Finset.range T, ‖g (θ_seq t)‖ ^ 2 ≤ ε) := by
  intro N α ε ε_α CP2 η₀ θ₁ δ g
  let d : ℕ := 1
  let DpiBound : ℝ := 1 / 4
  let δ₀ : ℝ := 40
  have hN : 2 ≤ N := by decide
  have hz : convWitnessMDP.zMin < convWitnessMDP.zMax := by
    rw [convWitnessMDP_zMin, convWitnessMDP_zMax]; norm_num
  have hγ : convWitnessMDP.gamma ∈ Ioo (0 : ℝ) 1 := by simp [convWitnessMDP]; norm_num
  have hα : α ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hsig_bounds : ∀ t : ℝ, 0 < logisticSig t ∧ logisticSig t < 1 := fun t ↦ by
    rw [logisticSig_apply]
    exact ⟨inv_pos.2 (by positivity), inv_lt_one_of_one_lt₀ (by linarith [Real.exp_pos (-t)])⟩
  have hsep_all : ∀ θ, IsStrictUpperQuantileSep
      (catStateProbs convWitnessMDP N (convWitnessPolicy.policy θ) 0) α 1 ∧
      ε_α ≤ quantileMargin (catStateProbs convWitnessMDP N (convWitnessPolicy.policy θ) 0)
        (1 - α) 1 := fun θ ↦ by
    have h0 := (hsig_bounds (θ 0)).1; have h1 := (hsig_bounds (θ 0)).2
    dsimp only [N, α, ε_α]
    rw [convWitness_catStateProbs]
    simp only [↓reduceIte, isStrictUpperQuantileSep_iff, isStrictAlphaQuantile_iff,
      quantileMargin_apply, Fin.sum_univ_three, Fin.isValue,
      show (0 : Fin 3) < 1 by decide, show ¬(1 : Fin 3) < 1 by decide,
      show ¬(2 : Fin 3) < 1 by decide, show (0 : Fin 3) ≤ 1 by decide, le_refl,
      show ¬(2 : Fin 3) ≤ 1 by decide, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨⟨by linarith, by linarith⟩, le_min_iff.mpr ⟨by linarith, by linarith⟩⟩
  let ddp : EuclideanSpace ℝ (Fin 1) → Fin 3 → Fin 1 → EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
    fun θ j _ ↦ (![-(1 / 2 : ℝ), 1 / 4, 1 / 4] j * (logisticSig (θ 0) * (1 - logisticSig (θ 0)) *
      (1 - 2 * logisticSig (θ 0)))) • EuclideanSpace.proj (0 : Fin 1)
  have hddp_deriv : ∀ θ j r, HasFDerivAt (fun θ' ↦
      catStateProbsGrad convWitnessMDP N convWitnessPolicy (convWitnessDpi θ') θ' 0 j
        (EuclideanSpace.single r 1)) (ddp θ j r) θ := fun θ j r ↦ by
    have hr : r = 0 := Subsingleton.elim r 0; subst hr
    dsimp only [N]
    simp_rw [convWitness_catStateProbsGrad_zero]
    have hproj : (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)
        (EuclideanSpace.single 0 1) = 1 := by simp [PiLp.proj_apply]
    simp_rw [smul_apply, smul_eq_mul, hproj, mul_one]
    have h1 := logisticSig_deriv_thm (θ 0)
    have hd := (h1.mul (h1.const_sub 1)).comp_hasFDerivAt θ
      (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).hasFDerivAt
    exact (hd.const_mul _).congr_fderiv (by
      ext v; simp only [ddp, smul_apply, smul_eq_mul]; ring)
  have hddp_bd : ∀ θ j r, ∑ s : Fin 1, |ddp θ j r (EuclideanSpace.single s 1)| ≤ CP2 :=
    fun θ j r ↦ by
      rw [Fin.sum_univ_one]
      have hproj : (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)
          (EuclideanSpace.single 0 1) = 1 := by simp [PiLp.proj_apply]
      dsimp only [ddp, CP2]
      rw [smul_apply, smul_eq_mul, hproj, mul_one, abs_mul]
      have h0 := (hsig_bounds (θ 0)).1; have h1 := (hsig_bounds (θ 0)).2
      have hsig1 : |logisticSig (θ 0) * (1 - logisticSig (θ 0))| ≤ 1 / 4 := by
        rw [abs_of_nonneg (mul_nonneg h0.le (sub_nonneg.2 h1.le))]
        nlinarith [sq_nonneg (logisticSig (θ 0) - 1 / 2)]
      have hsig2 : |1 - 2 * logisticSig (θ 0)| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
      have hcoef : |![-(1 / 2 : ℝ), 1 / 4, 1 / 4] j| ≤ 1 / 2 := by fin_cases j <;> norm_num
      have hprod : |logisticSig (θ 0) * (1 - logisticSig (θ 0)) *
          (1 - 2 * logisticSig (θ 0))| ≤ 1 / 4 := by
        rw [abs_mul]; exact (mul_le_mul hsig1 hsig2 (abs_nonneg _) (by norm_num)).trans_eq (by ring)
      exact (mul_le_mul hcoef hprod (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hdπ_bd : ∀ θ s a, ‖convWitnessDpi θ s a‖ ≤ DpiBound := fun θ s a ↦ by
    dsimp only [convWitnessDpi, DpiBound]
    by_cases hs : s = 0
    · simp only [hs, ↓reduceIte]
      refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v ↦ ?_
      rw [smul_apply, smul_eq_mul, PiLp.proj_apply, Real.norm_eq_abs, abs_mul, abs_mul]
      have h0 := (hsig_bounds (θ 0)).1; have h1 := (hsig_bounds (θ 0)).2
      have hsgn : |(if a = true then (1 : ℝ) else -1)| = 1 := by cases a <;> norm_num
      have hsig1 : |logisticSig (θ 0) * (1 - logisticSig (θ 0))| ≤ 1 / 4 := by
        rw [abs_of_nonneg (mul_nonneg h0.le (sub_nonneg.2 h1.le))]
        nlinarith [sq_nonneg (logisticSig (θ 0) - 1 / 2)]
      have hv : |v 0| ≤ ‖v‖ := by
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v 0
      rw [hsgn, one_mul]; exact mul_le_mul hsig1 hv (abs_nonneg _) (by norm_num)
    · simp only [hs, ↓reduceIte, norm_zero]; norm_num
  have hη₀_int : ∀ θ sa, Integrable (fun x : ℝ ↦ (cdf (η₀ sa) x -
      cdf (catActionReturnMeasure convWitnessMDP N (convWitnessPolicy.policy θ) sa.1 sa.2) x) ^
      2) := fun θ sa ↦ integrable_cdf_sub_sq_of_compl_Icc_eq_zero (a := 0) (b := 40)
    (by simp [η₀]) (by
      simpa [convWitnessMDP_zMin, convWitnessMDP_zMax] using
        catActionReturnMeasure_compl_Icc_eq_zero convWitnessMDP hN hz
          (convWitnessPolicy.policy θ) sa.1 sa.2)
  have hη₀_cram : ∀ θ sa, cramerDistSq (η₀ sa)
      (catActionReturnMeasure convWitnessMDP N (convWitnessPolicy.policy θ) sa.1 sa.2) ≤ δ₀ :=
    fun θ sa ↦ by
      have hae1 : η₀ sa (Icc (0 : ℝ) 40)ᶜ = 0 := by simp [η₀]
      have hae2 : catActionReturnMeasure convWitnessMDP N (convWitnessPolicy.policy θ) sa.1 sa.2
          (Icc (0 : ℝ) 40)ᶜ = 0 := by
        simpa [convWitnessMDP_zMin, convWitnessMDP_zMax] using
          catActionReturnMeasure_compl_Icc_eq_zero convWitnessMDP hN hz
            (convWitnessPolicy.policy θ) sa.1 sa.2
      rw [cramerDistSq_eq_intervalIntegral hae1 hae2]
      have _ := isProbabilityMeasure_catActionReturnMeasure convWitnessMDP N
        (convWitnessPolicy.policy θ) sa.1 sa.2
      have hle1 : ∀ x : ℝ, (cdf (η₀ sa) x - cdf
          (catActionReturnMeasure convWitnessMDP N (convWitnessPolicy.policy θ) sa.1 sa.2) x) ^
          2 ≤ 1 := fun x ↦ by
        rw [sq_le_one_iff_abs_le_one, abs_sub_le_iff]
        have h1 := cdf_le_one (η₀ sa) x
        have h2 := cdf_nonneg
          (catActionReturnMeasure convWitnessMDP N (convWitnessPolicy.policy θ) sa.1 sa.2) x
        have h3 := cdf_le_one
          (catActionReturnMeasure convWitnessMDP N (convWitnessPolicy.policy θ) sa.1 sa.2) x
        have h4 := cdf_nonneg (η₀ sa) x
        exact ⟨by linarith, by linarith⟩
      have hint_ab : IntervalIntegrable (fun x : ℝ ↦ (cdf (η₀ sa) x - cdf
          (catActionReturnMeasure convWitnessMDP N (convWitnessPolicy.policy θ) sa.1 sa.2) x) ^
          2) ℙ 0 40 :=
        IntervalIntegrable.mono_fun (intervalIntegrable_const (c := (1 : ℝ)))
          (((monotone_cdf (η₀ sa)).measurable.sub (monotone_cdf _).measurable).pow_const
            2).aestronglyMeasurable
          (ae_of_all _ fun t ↦ by
            dsimp only
            rw [Real.norm_of_nonneg (sq_nonneg _), norm_one]
            exact hle1 t)
      calc ∫ x in (0 : ℝ)..40, (cdf (η₀ sa) x - cdf
            (catActionReturnMeasure convWitnessMDP N (convWitnessPolicy.policy θ) sa.1 sa.2) x) ^ 2
          ≤ ∫ _x in (0 : ℝ)..40, (1 : ℝ) :=
            intervalIntegral.integral_mono_on (by norm_num) hint_ab intervalIntegrable_const
              fun x _ ↦ hle1 x
        _ = δ₀ := by norm_num [δ₀]
  have hreach : ∀ θ (h : MDP.History (Fin 3) Bool 2),
      MDP.prefixPMF convWitnessMDP.trans
        (MDP.StationaryPolicy.toHistoryPolicy (convWitnessPolicy.policy θ)) 0 2 h ≠ 0 →
      IsZeroCostAbsorbingState convWitnessMDP h.lastState := fun θ ↦ by
    let πH := MDP.StationaryPolicy.toHistoryPolicy (convWitnessPolicy.policy θ)
    have hstep1 : ∀ h₁ : MDP.History (Fin 3) Bool 1,
        MDP.prefixPMF convWitnessMDP.trans πH 0 1 h₁ ≠ 0 →
        h₁.lastState = 1 ∨ h₁.lastState = 2 := by
      intro h₁ hne1
      by_contra hs1'
      have hs1_ne : h₁.2.2 ≠ 1 ∧ h₁.2.2 ≠ 2 := not_or.mp hs1'
      apply hne1
      rw [MDP.prefixPMF_succ]
      change ((MDP.prefixPMF convWitnessMDP.trans πH 0 0).bind fun h ↦
        (πH 0 h).bind fun a ↦
          PMF.map (fun x' ↦ (h, a, x')) (convWitnessMDP.trans h.lastState a))
          (h₁.1, h₁.2.1, h₁.2.2) = 0
      rw [PMF.bind_apply, tsum_fintype]
      refine Finset.sum_eq_zero fun s₀'' _ ↦ mul_eq_zero.mpr (Or.inr ?_)
      rw [PMF.bind_apply, tsum_fintype]
      refine Finset.sum_eq_zero fun a₀'' _ ↦ mul_eq_zero.mpr (Or.inr ?_)
      rw [PMF.map_apply, tsum_fintype]
      refine Finset.sum_eq_zero fun s₁'' _ ↦ ?_
      by_cases heq : (s₀'', a₀'', s₁'') = (h₁.1, h₁.2.1, h₁.2.2)
      · have hs : s₁'' = h₁.2.2 := by cases heq; rfl
        have htr0 : convWitnessMDP.trans s₀''.lastState a₀'' s₁'' = 0 := by
          have hs0 : s₀''.lastState = 0 ∨ s₀''.lastState = 1 ∨ s₀''.lastState = 2 := by
            rcases (by omega : s₀''.lastState.val = 0 ∨ s₀''.lastState.val = 1 ∨
                s₀''.lastState.val = 2) with h0 | h1 | h2
            · exact Or.inl (Fin.ext h0)
            · exact Or.inr (Or.inl (Fin.ext h1))
            · exact Or.inr (Or.inr (Fin.ext h2))
          rcases hs0 with h0 | h1 | h2
          · rw [h0]; cases a₀'' <;>
              simp [convWitnessMDP, PMF.pure_apply, PMF.ofFintype_apply, hs, hs1_ne.1, hs1_ne.2]
          · rw [h1]; simp [convWitnessMDP, PMF.pure_apply, hs, hs1_ne.2]
          · rw [h2]; simp [convWitnessMDP, PMF.pure_apply, hs, hs1_ne.2]
        simp [htr0]
      · split_ifs with hcon
        · exact absurd hcon.symm heq
        · rfl
    intro h hne
    by_cases hs2 : h.lastState = 2
    · rw [hs2]; exact convWitnessMDP_absorbing_two
    · exfalso; apply hne
      have hs2' : h.2.2 ≠ 2 := hs2
      rw [MDP.prefixPMF_succ]
      change ((MDP.prefixPMF convWitnessMDP.trans πH 0 1).bind fun h' ↦
        (πH 1 h').bind fun a ↦
          PMF.map (fun x' ↦ (h', a, x')) (convWitnessMDP.trans h'.lastState a))
          (h.1, h.2.1, h.2.2) = 0
      rw [PMF.bind_apply, tsum_fintype]
      refine Finset.sum_eq_zero fun h₁' _ ↦ ?_
      by_cases hp1 : MDP.prefixPMF convWitnessMDP.trans πH 0 1 h₁' = 0
      · exact mul_eq_zero.mpr (Or.inl hp1)
      · refine mul_eq_zero.mpr (Or.inr ?_)
        rw [PMF.bind_apply, tsum_fintype]
        refine Finset.sum_eq_zero fun a₁' _ ↦ mul_eq_zero.mpr (Or.inr ?_)
        rw [PMF.map_apply, tsum_fintype]
        refine Finset.sum_eq_zero fun s₂' _ ↦ ?_
        by_cases heq : (h₁', a₁', s₂') = (h.1, h.2.1, h.2.2)
        · have hs : s₂' = h.2.2 := by cases heq; rfl
          have htr : convWitnessMDP.trans h₁'.lastState a₁' = PMF.pure 2 := by
            rcases hstep1 h₁' hp1 with hs1 | hs1 <;> rw [hs1] <;> simp [convWitnessMDP]
          simp [htr, PMF.pure_apply, hs, hs2']
        · split_ifs with hcon
          · exact absurd hcon.symm heq
          · rfl
  have habs : ∀ θ, ∀ᵐ ω ∂(MDP.trajMeasure convWitnessMDP.trans
      (MDP.StationaryPolicy.toHistoryPolicy (convWitnessPolicy.policy θ)) 0),
      ∃ H : ℕ, IsZeroCostAbsorbingState convWitnessMDP (ω H).1 := fun θ ↦
    (ae_prefixPMF_ne_zero_traj convWitnessMDP (convWitnessPolicy.policy θ) 0 2).mono
      fun ω hne ↦ ⟨2, hreach θ (MDP.trajToHistory 2 ω) hne⟩
  let κ1 : ℝ := 2 * Real.log (max 1 (2 * projErrorAmp convWitnessMDP.zMin convWitnessMDP.zMax
    convWitnessMDP.cMin convWitnessMDP.cMax convWitnessMDP.gamma N)) /
    ((N : ℝ) * Real.log (1 / convWitnessMDP.gamma))
  let κ2 : ℝ := 2 * Real.log (max 1 ((Real.sqrt d * α⁻¹ *
    (convWitnessMDP.zMax - convWitnessMDP.zMin) *
    (8 * (Fintype.card Bool : ℝ) * DpiBound *
      Real.sqrt (δ₀ / (convWitnessMDP.zMax - convWitnessMDP.zMin)))) *
    (N : ℝ) ^ (3 / 2 : ℝ) / Real.sqrt (ε / 2))) /
    ((N : ℝ) * Real.log (1 / convWitnessMDP.gamma))
  let κ3 : ℝ := Real.log ((N : ℝ) * δ₀ / (ε_α ^ 2 * (convWitnessMDP.zMax - convWitnessMDP.zMin))) /
    ((N : ℝ) * Real.log (1 / convWitnessMDP.gamma))
  let κ : ℝ := max κ1 (max κ2 κ3) + 1
  let k : ℕ → ℕ := fun h ↦ Nat.ceil (max 1 (κ * (N : ℝ) * ((h : ℝ) + 1)))
  let T : ℕ := Nat.ceil (max 1 (4 * ((N : ℝ) * α⁻¹ *
    (convWitnessMDP.zMax - convWitnessMDP.zMin) * CP2) *
    (upperTailCVaR (catStateReturnMeasure convWitnessMDP N (convWitnessPolicy.policy θ₁) 0) α -
      sInf (Set.range fun θ ↦
        upperTailCVaR (catStateReturnMeasure convWitnessMDP N (convWitnessPolicy.policy θ) 0) α)) /
    ε))
  have hκ1 : κ1 ≤ κ := (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)
  have hκ2 : κ2 < κ := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _))
    (lt_add_one _)
  have hκ3 : κ3 < κ := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _))
    (lt_add_one _)
  have hk_pos : ∀ h : ℕ, 1 ≤ k h := fun h ↦ by
    have h1 : (1 : ℝ) ≤ (k h : ℝ) := (le_max_left _ _).trans (Nat.le_ceil _)
    exact_mod_cast h1
  have hk_bound : ∀ h : ℕ, κ * (N : ℝ) * ((h : ℝ) + 1) ≤ (k h : ℝ) := fun h ↦
    (le_max_right _ _).trans (Nat.le_ceil _)
  have hT_pos : 0 < T := by
    have h1 : (1 : ℝ) ≤ (T : ℝ) := (le_max_left _ _).trans (Nat.le_ceil _)
    exact_mod_cast lt_of_lt_of_le zero_lt_one h1
  have hT_bound : 4 * ((N : ℝ) * α⁻¹ * (convWitnessMDP.zMax - convWitnessMDP.zMin) * CP2) *
      (upperTailCVaR (catStateReturnMeasure convWitnessMDP N (convWitnessPolicy.policy θ₁) 0) α -
        sInf (Set.range fun θ ↦
          upperTailCVaR (catStateReturnMeasure convWitnessMDP N
            (convWitnessPolicy.policy θ) 0) α)) / ε ≤ (T : ℝ) :=
    (le_max_right _ _).trans (Nat.le_ceil _)
  refine ⟨T, k, κ, hT_pos, hk_pos, hk_bound, hsep_all, convWitness_upperTailCVaR_eq, ?_⟩
  exact cdpgConvergence convWitnessMDP hN hz hγ convWitnessPolicy convWitnessDpi ddp 0 η₀
    α δ₀ DpiBound CP2 κ δ ε ε_α hα (by norm_num [CP2]) (by norm_num [ε])
    (by norm_num [ε_α]) hasFDerivAt_convWitnessPolicy hdπ_bd hddp_deriv hddp_bd
    (fun θ ↦ ⟨1, (hsep_all θ).1⟩) (fun θ j hj ↦ by
      have hconst := (hsep_all θ).1
      have hj_eq : j = 1 := by
        by_contra hne
        have hsum_mono : ∀ a b : Fin 3, a < b →
            (∑ i : Fin 3, if i ≤ a then
              catStateProbs convWitnessMDP N (convWitnessPolicy.policy θ) 0 i else 0) ≤
            ∑ i : Fin 3, if i < b then
              catStateProbs convWitnessMDP N (convWitnessPolicy.policy θ) 0 i else 0 :=
          fun a b hab ↦ Finset.sum_le_sum fun i _ ↦ by
            split_ifs <;> [exact le_rfl; omega;
              exact (isWeightVec_catStateProbs convWitnessMDP hN hz _ 0).nonneg i; exact le_rfl]
        have hj' := isStrictAlphaQuantile_iff.mp (isStrictUpperQuantileSep_iff.mp hj)
        have hc' := isStrictAlphaQuantile_iff.mp (isStrictUpperQuantileSep_iff.mp hconst)
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · linarith [hsum_mono _ _ hlt, hj'.1, hj'.2, hc'.1, hc'.2]
        · linarith [hsum_mono _ _ hgt, hj'.1, hj'.2, hc'.1, hc'.2]
      subst hj_eq; exact (hsep_all θ).2)
    (fun _ ↦ inferInstance) hη₀_int hη₀_cram habs θ₁ rfl hT_pos hT_bound hκ1 hκ2.le hκ3.le
    hk_pos hk_bound

end JointConvergenceWitness

/-! ### Cliffwalk Almost-Sure Absorption and Divergence-Closure Witness -/

section CliffwalkAbsorptionWitness

/-- Goal state `8` of `cliffwalkMDP` is zero-cost absorbing (`root.tex:591-599`). -/
theorem cliffwalkMDP_isZeroCostAbsorbingState_eight :
    IsZeroCostAbsorbingState cliffwalkMDP (8 : Fin 9) := by
  rw [isZeroCostAbsorbingState_iff]
  exact ⟨fun a ↦ (cliffwalkMDP_absorbing_eight a).1,
    fun a ↦ (cliffwalkMDP_absorbing_eight a).2⟩

private def cliffwalkSlipCycle : ∀ H : ℕ, MDP.History (Fin 9) (Fin 4) H
  | 0 => show MDP.History (Fin 9) (Fin 4) 0 from (6 : Fin 9)
  | t + 1 => show MDP.History (Fin 9) (Fin 4) (t + 1) from
    let h := cliffwalkSlipCycle t
    if t % 3 = 0 then (h, 0, 3) else if t % 3 = 1 then (h, 1, 7) else (h, 0, 6)

private lemma cliffwalkSlipCycle_lastState (H : ℕ) :
    (cliffwalkSlipCycle H).lastState =
      if H % 3 = 0 then 6 else if H % 3 = 1 then 3 else 7 := by
  induction H with
  | zero => exact MDP.History.lastState_zero (6 : Fin 9)
  | succ t _ =>
    dsimp only [cliffwalkSlipCycle]
    rcases (by omega : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2) with h0 | h1 | h2
    · simp only [h0, ↓reduceIte, show (t + 1) % 3 = 1 by omega]
      exact MDP.History.lastState_succ _ 0 3
    · simp only [h1, (by decide : (1 : ℕ) ≠ 0), ↓reduceIte, show (t + 1) % 3 = 2 by omega]
      exact MDP.History.lastState_succ _ 1 7
    · have hn0 : t % 3 ≠ 0 := by omega
      have hn1 : t % 3 ≠ 1 := by omega
      simp only [hn0, hn1, ↓reduceIte, show (t + 1) % 3 = 0 by omega]
      exact MDP.History.lastState_succ _ 0 6

private lemma cliffwalkSlipCycle_mem_support (H : ℕ) :
    cliffwalkSlipCycle H ∈
      (MDP.prefixPMF cliffwalkMDP.trans
        (MDP.StationaryPolicy.toHistoryPolicy cliffwalkShortestPolicy) 6 H).support := by
  induction H with
  | zero =>
    exact (PMF.mem_support_iff _ _).mpr (by
      rw [MDP.prefixPMF_zero]; change PMF.pure (6 : Fin 9) 6 ≠ 0; simp)
  | succ t ih =>
    rw [MDP.prefixPMF_succ]
    have hlast := cliffwalkSlipCycle_lastState t
    rcases (by omega : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2) with h0 | h1 | h2
    · have hcyc : cliffwalkSlipCycle (t + 1) = show MDP.History (Fin 9) (Fin 4) (t + 1) from
          (cliffwalkSlipCycle t, 0, 3) := by simp [cliffwalkSlipCycle, h0]; rfl
      rw [hcyc]
      change (cliffwalkSlipCycle t, (0 : Fin 4), (3 : Fin 9)) ∈ ((MDP.prefixPMF cliffwalkMDP.trans
        (MDP.StationaryPolicy.toHistoryPolicy cliffwalkShortestPolicy) 6 t).bind fun h' ↦
          (MDP.StationaryPolicy.toHistoryPolicy cliffwalkShortestPolicy t h').bind fun a' ↦
            PMF.map (fun x' ↦ (h', a', x')) (cliffwalkMDP.trans h'.lastState a')).support
      rw [PMF.mem_support_bind_iff]
      refine ⟨cliffwalkSlipCycle t, ih, ?_⟩
      rw [PMF.mem_support_bind_iff]
      simp only [h0, ↓reduceIte] at hlast
      refine ⟨0, ?_, ?_⟩
      · rw [MDP.StationaryPolicy.toHistoryPolicy_apply, hlast,
          cliffwalkShortestPolicy_ne_three (by decide), cliffwalkSafePolicy_values.2.2.2.2.2.2.1]
        simp
      · rw [PMF.support_map]
        refine ⟨3, ?_, rfl⟩
        rw [hlast, show cliffwalkMDP.trans 6 0 = PMF.pure 3 from rfl]; simp
    · have hcyc : cliffwalkSlipCycle (t + 1) = show MDP.History (Fin 9) (Fin 4) (t + 1) from
          (cliffwalkSlipCycle t, 1, 7) := by
        simp [cliffwalkSlipCycle, h1, (by decide : (1 : ℕ) ≠ 0)]; rfl
      rw [hcyc]
      change (cliffwalkSlipCycle t, (1 : Fin 4), (7 : Fin 9)) ∈ ((MDP.prefixPMF cliffwalkMDP.trans
        (MDP.StationaryPolicy.toHistoryPolicy cliffwalkShortestPolicy) 6 t).bind fun h' ↦
          (MDP.StationaryPolicy.toHistoryPolicy cliffwalkShortestPolicy t h').bind fun a' ↦
            PMF.map (fun x' ↦ (h', a', x')) (cliffwalkMDP.trans h'.lastState a')).support
      rw [PMF.mem_support_bind_iff]
      refine ⟨cliffwalkSlipCycle t, ih, ?_⟩
      rw [PMF.mem_support_bind_iff]
      simp only [h1, (by decide : (1 : ℕ) ≠ 0), ↓reduceIte] at hlast
      refine ⟨1, ?_, ?_⟩
      · rw [MDP.StationaryPolicy.toHistoryPolicy_apply, hlast, cliffwalkShortestPolicy_three]
        simp
      · rw [PMF.support_map]
        refine ⟨7, ?_, rfl⟩
        rw [hlast, PMF.mem_support_iff, cliffwalkMDP_trans]
        have htr : cliffwalkTrans 3 1 = cliffwalkSlipPMF := rfl
        rw [htr, cliffwalkSlipPMF_apply]
        norm_num
    · have hn0 : t % 3 ≠ 0 := by omega
      have hn1 : t % 3 ≠ 1 := by omega
      have hcyc : cliffwalkSlipCycle (t + 1) = show MDP.History (Fin 9) (Fin 4) (t + 1) from
          (cliffwalkSlipCycle t, 0, 6) := by
        simp [cliffwalkSlipCycle, hn0, hn1]; rfl
      rw [hcyc]
      change (cliffwalkSlipCycle t, (0 : Fin 4), (6 : Fin 9)) ∈ ((MDP.prefixPMF cliffwalkMDP.trans
        (MDP.StationaryPolicy.toHistoryPolicy cliffwalkShortestPolicy) 6 t).bind fun h' ↦
          (MDP.StationaryPolicy.toHistoryPolicy cliffwalkShortestPolicy t h').bind fun a' ↦
            PMF.map (fun x' ↦ (h', a', x')) (cliffwalkMDP.trans h'.lastState a')).support
      rw [PMF.mem_support_bind_iff]
      refine ⟨cliffwalkSlipCycle t, ih, ?_⟩
      rw [PMF.mem_support_bind_iff]
      simp only [hn0, hn1, ↓reduceIte] at hlast
      refine ⟨0, ?_, ?_⟩
      · rw [MDP.StationaryPolicy.toHistoryPolicy_apply, hlast,
          cliffwalkShortestPolicy_ne_three (by decide),
          cliffwalkSafePolicy_values.2.2.2.2.2.2.2.1]
        simp
      · rw [PMF.support_map]
        refine ⟨6, ?_, rfl⟩
        rw [hlast, cliffwalkMDP_trans_seven]; simp

/-- **Deterministic horizon impossibility on Cliffwalk**: for EVERY `H : ℕ`, there is a positive-
probability `H`-step history from Start state `6` under `cliffwalkShortestPolicy` that does not end
at a zero-cost absorbing state (via the slip loop `6 → 3 → 7 → 6`). -/
theorem cliffwalk_shortest_not_bounded_absorbing (H : ℕ) :
    ∃ h : MDP.History (Fin 9) (Fin 4) H,
      MDP.prefixPMF cliffwalkMDP.trans
          (MDP.StationaryPolicy.toHistoryPolicy cliffwalkShortestPolicy) 6 H h ≠ 0 ∧
        ¬ IsZeroCostAbsorbingState cliffwalkMDP h.lastState := by
  refine ⟨cliffwalkSlipCycle H, (PMF.mem_support_iff _ _).mp (cliffwalkSlipCycle_mem_support H),
    fun habs ↦ ?_⟩
  have hc0 : cliffwalkMDP.cost (cliffwalkSlipCycle H).lastState 0 = 0 :=
    ((isZeroCostAbsorbingState_iff _ _).mp habs).1 0
  rw [cliffwalkSlipCycle_lastState, cliffwalkMDP_cost] at hc0
  split_ifs at hc0 <;> first | exact absurd ‹_ = (8 : Fin 9)› (by decide) | norm_num at hc0

private def cliffwalkShortestStep (s : Fin 9) : PMF (Fin 9) :=
  (cliffwalkShortestPolicy s).bind (cliffwalkMDP.trans s)

private def cliffwalkShortestStep3 (s : Fin 9) : PMF (Fin 9) :=
  (cliffwalkShortestStep s).bind fun s₁ ↦ (cliffwalkShortestStep s₁).bind cliffwalkShortestStep

private def cliffwalkShortestStatePMF (t : ℕ) : PMF (Fin 9) :=
  (MDP.prefixPMF cliffwalkMDP.trans
    (MDP.StationaryPolicy.toHistoryPolicy cliffwalkShortestPolicy) 6 t).map
    MDP.History.lastState

private lemma cliffwalkShortestStatePMF_zero : cliffwalkShortestStatePMF 0 = PMF.pure 6 := by
  rw [cliffwalkShortestStatePMF, MDP.prefixPMF_zero]
  change PMF.map (fun s : Fin 9 ↦ MDP.History.lastState (S := Fin 9) (A := Fin 4) (t := 0) s)
    (PMF.pure 6) = PMF.pure 6
  rw [PMF.pure_map, MDP.History.lastState_zero]

private lemma cliffwalkShortestStatePMF_succ (t : ℕ) :
    cliffwalkShortestStatePMF (t + 1) =
      (cliffwalkShortestStatePMF t).bind cliffwalkShortestStep := by
  rw [cliffwalkShortestStatePMF, cliffwalkShortestStatePMF, MDP.prefixPMF_succ]
  change PMF.map (fun x : MDP.History (Fin 9) (Fin 4) t × Fin 4 × Fin 9 ↦ x.2.2)
    ((MDP.prefixPMF cliffwalkMDP.trans
      (MDP.StationaryPolicy.toHistoryPolicy cliffwalkShortestPolicy) 6 t).bind fun h ↦
        (MDP.StationaryPolicy.toHistoryPolicy cliffwalkShortestPolicy t h).bind fun a ↦
          PMF.map (fun x' ↦ (h, a, x')) (cliffwalkMDP.trans h.lastState a)) = _
  rw [PMF.map_bind, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun h ↦ ?_)
  simp only [MDP.StationaryPolicy.toHistoryPolicy_apply, PMF.map_bind, PMF.map_comp,
    Function.comp_def, cliffwalkShortestStep]
  refine congrArg (PMF.bind _) (funext fun a ↦ ?_)
  exact PMF.map_id _

private lemma cliffwalkShortestStep_values :
    cliffwalkShortestStep 6 = PMF.pure 3 ∧ cliffwalkShortestStep 3 = cliffwalkSlipPMF ∧
      cliffwalkShortestStep 4 = PMF.pure 5 ∧ cliffwalkShortestStep 5 = PMF.pure 8 ∧
      cliffwalkShortestStep 7 = PMF.pure 6 ∧ cliffwalkShortestStep 8 = PMF.pure 8 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [cliffwalkShortestStep, cliffwalkShortestPolicy_ne_three (by decide),
      cliffwalkSafePolicy_values.2.2.2.2.2.2.1, PMF.pure_bind]; rfl
  · rw [cliffwalkShortestStep, cliffwalkShortestPolicy_three, PMF.pure_bind]; rfl
  · rw [cliffwalkShortestStep, cliffwalkShortestPolicy_ne_three (by decide),
      cliffwalkSafePolicy_values.2.2.2.2.1, PMF.pure_bind]; rfl
  · rw [cliffwalkShortestStep, cliffwalkShortestPolicy_ne_three (by decide),
      cliffwalkSafePolicy_values.2.2.2.2.2.1, PMF.pure_bind]; rfl
  · rw [cliffwalkShortestStep, cliffwalkShortestPolicy_ne_three (by decide),
      cliffwalkSafePolicy_values.2.2.2.2.2.2.2.1, PMF.pure_bind, cliffwalkMDP_trans_seven]
  · rw [cliffwalkShortestStep, cliffwalkShortestPolicy_ne_three (by decide),
      cliffwalkSafePolicy_values.2.2.2.2.2.2.2.2, PMF.pure_bind,
      (cliffwalkMDP_absorbing_eight 0).2]

private lemma cliffwalkShortestStep3_eight : cliffwalkShortestStep3 8 = PMF.pure 8 := by
  simp [cliffwalkShortestStep3, cliffwalkShortestStep_values.2.2.2.2.2]

private lemma sum_cliffwalkSlipPMF_mul (f : Fin 9 → ℝ≥0∞) :
    ∑ s : Fin 9, cliffwalkSlipPMF s * f s =
      ENNReal.ofReal (1 / 5) * f 7 + ENNReal.ofReal (4 / 5) * f 4 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (7 : Fin 9)),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨by decide, Finset.mem_univ (4 : Fin 9)⟩)]
  have hz : ∑ x ∈ (Finset.univ.erase (7 : Fin 9)).erase 4, cliffwalkSlipPMF x * f x = 0 :=
    Finset.sum_eq_zero fun x hx ↦ by
      simp [cliffwalkSlipPMF_apply, (Finset.mem_erase.1 hx).1,
        (Finset.mem_erase.1 (Finset.mem_erase.1 hx).2).1]
  rw [hz, add_zero]
  simp [cliffwalkSlipPMF_apply]

private lemma cliffwalkShortestStep3_three (s' : Fin 9) :
    cliffwalkShortestStep3 3 s' =
      (1 / 5 : ℝ≥0∞) * PMF.pure (3 : Fin 9) s' + (4 / 5 : ℝ≥0∞) * PMF.pure (8 : Fin 9) s' := by
  rw [cliffwalkShortestStep3, cliffwalkShortestStep_values.2.1, PMF.bind_apply, tsum_fintype,
    sum_cliffwalkSlipPMF_mul]
  have h7 : ((cliffwalkShortestStep 7).bind cliffwalkShortestStep) = PMF.pure 3 := by
    rw [cliffwalkShortestStep_values.2.2.2.2.1, PMF.pure_bind, cliffwalkShortestStep_values.1]
  have h4 : ((cliffwalkShortestStep 4).bind cliffwalkShortestStep) = PMF.pure 8 := by
    rw [cliffwalkShortestStep_values.2.2.1, PMF.pure_bind, cliffwalkShortestStep_values.2.2.2.1]
  rw [h7, h4, show ENNReal.ofReal (1 / 5) = (1 / 5 : ℝ≥0∞) by
    rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat],
    show ENNReal.ofReal (4 / 5) = (4 / 5 : ℝ≥0∞) by
    rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]]

private lemma cliffwalkShortestStatePMF_mod_three (m : ℕ) :
    cliffwalkShortestStatePMF (3 * m + 1) 3 = (1 / 5 : ℝ≥0∞) ^ m ∧
      ∀ s' : Fin 9, s' ≠ 3 → s' ≠ 8 → cliffwalkShortestStatePMF (3 * m + 1) s' = 0 := by
  induction m with
  | zero =>
    have h1 : cliffwalkShortestStatePMF 1 = PMF.pure 3 := by
      rw [cliffwalkShortestStatePMF_succ, cliffwalkShortestStatePMF_zero, PMF.pure_bind,
        cliffwalkShortestStep_values.1]
    simp only [Nat.mul_zero, Nat.zero_add, pow_zero, h1, PMF.pure_apply]
    exact ⟨rfl, fun s' hs3 _ ↦ by split_ifs with h <;> [exact absurd h hs3; rfl]⟩
  | succ m ih =>
    have hstep3 : cliffwalkShortestStatePMF (3 * (m + 1) + 1) =
        (cliffwalkShortestStatePMF (3 * m + 1)).bind cliffwalkShortestStep3 := by
      rw [show 3 * (m + 1) + 1 = ((3 * m + 1) + 1) + 1 + 1 by omega,
        cliffwalkShortestStatePMF_succ, cliffwalkShortestStatePMF_succ,
        cliffwalkShortestStatePMF_succ, PMF.bind_bind, PMF.bind_bind]
      rfl
    have hsum : ∀ s' : Fin 9, cliffwalkShortestStatePMF (3 * (m + 1) + 1) s' =
        cliffwalkShortestStatePMF (3 * m + 1) 3 * cliffwalkShortestStep3 3 s' +
          cliffwalkShortestStatePMF (3 * m + 1) 8 * cliffwalkShortestStep3 8 s' := fun s' ↦ by
      rw [hstep3, PMF.bind_apply, tsum_fintype,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ (3 : Fin 9)),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨by decide, Finset.mem_univ (8 : Fin 9)⟩)]
      have hz : ∑ s ∈ (Finset.univ.erase (3 : Fin 9)).erase 8,
          cliffwalkShortestStatePMF (3 * m + 1) s * cliffwalkShortestStep3 s s' = 0 :=
        Finset.sum_eq_zero fun s hs ↦ by
          rw [ih.2 s (Finset.mem_erase.1 (Finset.mem_erase.1 hs).2).1 (Finset.mem_erase.1 hs).1,
            zero_mul]
      rw [hz, add_zero]
    refine ⟨?_, ?_⟩
    · rw [hsum 3, ih.1, cliffwalkShortestStep3_three, cliffwalkShortestStep3_eight,
        PMF.pure_apply, PMF.pure_apply]
      simp [pow_succ]
    · intro s' hs3 hs8
      rw [hsum s', cliffwalkShortestStep3_three, cliffwalkShortestStep3_eight,
        PMF.pure_apply, PMF.pure_apply]
      simp [hs3, hs8]

/-- **Almost-sure finite-time absorption on Cliffwalk (`section:Numerical`, `root.tex:495-500,
591-599`)**: starting from state `6` under `cliffwalkShortestPolicy`, trajectories reach zero-cost
absorbing state `8` almost surely in finite time (even though no uniform deterministic horizon `H`
suffices). -/
theorem cliffwalk_shortest_ae_absorbing :
    ∀ᵐ ω ∂(MDP.trajMeasure cliffwalkMDP.trans
      (MDP.StationaryPolicy.toHistoryPolicy cliffwalkShortestPolicy) 6),
      ∃ H : ℕ, IsZeroCostAbsorbingState cliffwalkMDP (ω H).1 := by
  let μT := MDP.trajMeasure cliffwalkMDP.trans
    (MDP.StationaryPolicy.toHistoryPolicy cliffwalkShortestPolicy) 6
  let B : ℕ → Set (ℕ → Fin 9 × Fin 4) := fun m ↦ {ω | (ω (3 * m + 1)).1 ≠ 8}
  have hBm : ∀ m : ℕ, μT (B m) = (1 / 5 : ℝ≥0∞) ^ m := fun m ↦ by
    have hS : MeasurableSet {h : MDP.History (Fin 9) (Fin 4) (3 * m + 1) | h.lastState ≠ 8} :=
      Set.Finite.measurableSet (Set.toFinite _)
    have hB_eq : B m = MDP.trajToHistory (3 * m + 1) ⁻¹'
        {h : MDP.History (Fin 9) (Fin 4) (3 * m + 1) | h.lastState ≠ 8} := rfl
    rw [hB_eq, ← Measure.map_apply (MDP.measurable_trajToHistory (3 * m + 1)) hS,
      MDP.map_trajMeasure_eq_prefixPMF, PMF.toMeasure_apply_fintype]
    have hfilter : ∑ h : MDP.History (Fin 9) (Fin 4) (3 * m + 1),
        {h : MDP.History (Fin 9) (Fin 4) (3 * m + 1) | h.lastState ≠ 8}.indicator
          (MDP.prefixPMF cliffwalkMDP.trans
            (MDP.StationaryPolicy.toHistoryPolicy cliffwalkShortestPolicy) 6 (3 * m + 1)) h =
        ∑ s ∈ Finset.univ.filter (fun s : Fin 9 ↦ s ≠ 8),
          cliffwalkShortestStatePMF (3 * m + 1) s := by
      simp_rw [cliffwalkShortestStatePMF, PMF.map_apply, tsum_fintype]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      by_cases h8 : h.lastState = 8
      · rw [Set.indicator_of_notMem (by simp [h8])]
        exact (Finset.sum_eq_zero fun x hx ↦ by
          split_ifs with hxe
          · exact absurd (hxe ▸ h8) (Finset.mem_filter.1 hx).2
          · rfl).symm
      · rw [Set.indicator_of_mem (by simp [h8]), Finset.sum_eq_single h.lastState]
        · split_ifs <;> simp_all
        · intro b _ hb
          split_ifs with hbe
          · exact absurd hbe hb
          · rfl
        · intro hnot
          exact absurd (by rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, h8⟩) hnot
    rw [hfilter, Finset.sum_eq_single (3 : Fin 9)]
    · exact (cliffwalkShortestStatePMF_mod_three m).1
    · intro s hs hs3
      exact (cliffwalkShortestStatePMF_mod_three m).2 s hs3 (Finset.mem_filter.1 hs).2
    · intro hnot
      exact absurd (by rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, by decide⟩) hnot
  rw [ae_iff]
  have hsub : {ω : ℕ → Fin 9 × Fin 4 | ¬ ∃ H : ℕ, IsZeroCostAbsorbingState cliffwalkMDP (ω H).1} ⊆
      ⋂ m : ℕ, B m := by
    intro ω hω
    rw [Set.mem_iInter]
    intro m h8
    exact hω ⟨3 * m + 1, h8 ▸ cliffwalkMDP_isZeroCostAbsorbingState_eight⟩
  have hle_pow : ∀ m : ℕ, μT {ω : ℕ → Fin 9 × Fin 4 |
      ¬ ∃ H : ℕ, IsZeroCostAbsorbingState cliffwalkMDP (ω H).1} ≤ (1 / 5 : ℝ≥0∞) ^ m := fun m ↦
    (measure_mono (hsub.trans (Set.iInter_subset B m))).trans_eq (hBm m)
  have htend : Tendsto (fun m : ℕ ↦ (1 / 5 : ℝ≥0∞) ^ m) atTop (𝓝 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
  exact le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds htend hle_pow) zero_le

/-- Instantiation of `probMeasureGradError_absorbing_le` on `cliffwalkMDP` starting at state `6`
under the smooth constant `ParamPolicy` evaluating to `cliffwalkShortestPolicy` at `θ₀ = 0`,
closing `lemma:ProbMeasureGradError` despite `cliffwalk_shortest_not_bounded_absorbing`. -/
theorem cliffwalk_shortest_probMeasureGradError_absorbing_le :
    let N : ℕ := 3
    let π : ParamPolicy (EuclideanSpace ℝ (Fin 1)) (Fin 9) (Fin 4) :=
      ⟨fun _ ↦ cliffwalkShortestPolicy⟩
    let dπ : Fin 9 → Fin 4 → EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := fun _ _ ↦ 0
    let η₀ : Fin 9 × Fin 4 → Measure ℝ := fun _ ↦ Measure.dirac 0
    let δ₀ : ℝ := 600
    let κ : ℝ := 2 * Real.log (max 1 (2 * projErrorAmp cliffwalkMDP.zMin cliffwalkMDP.zMax
      cliffwalkMDP.cMin cliffwalkMDP.cMax cliffwalkMDP.gamma N)) /
      ((N : ℝ) * Real.log (1 / cliffwalkMDP.gamma))
    let k : ℕ → ℕ := fun h ↦ Nat.ceil (max 1 (κ * (N : ℝ) * ((h : ℝ) + 1)))
    let μT := MDP.trajMeasure cliffwalkMDP.trans
      (MDP.StationaryPolicy.toHistoryPolicy (π.policy 0)) 6
    (∀ h : ℕ, 1 ≤ k h) ∧ (∀ h : ℕ, κ * (N : ℝ) * ((h : ℝ) + 1) ≤ (k h : ℝ)) ∧
      ∀ (v : EuclideanSpace ℝ (Fin 1)) (i : Fin N),
        |catStateProbsGrad cliffwalkMDP N π dπ 0 6 i v -
            ∫ ω, cdpgGradTrunc cliffwalkMDP N π dπ (k (absorbingTime cliffwalkMDP ω)) η₀ 0 v ω
              (absorbingTime cliffwalkMDP ω) i ∂μT| ≤
          (8 * (Fintype.card (Fin 4) : ℝ) * 0 *
            Real.sqrt (δ₀ / (cliffwalkMDP.zMax - cliffwalkMDP.zMin)) * ‖v‖) *
            Real.sqrt N * cliffwalkMDP.gamma ^ (κ * (N : ℝ) / 2) := by
  intro N π dπ η₀ δ₀ κ k μT
  have hN : 2 ≤ N := by decide
  have hz : cliffwalkMDP.zMin < cliffwalkMDP.zMax := by
    rw [cliffwalkMDP_zMin, cliffwalkMDP_zMax]; norm_num
  have hγ : cliffwalkMDP.gamma ∈ Ioo (0 : ℝ) 1 := by
    rw [cliffwalkMDP_gamma]; exact ⟨by norm_num, by norm_num⟩
  have hk_pos : ∀ h : ℕ, 1 ≤ k h := fun h ↦ by
    have h1 : (1 : ℝ) ≤ (k h : ℝ) := (le_max_left _ _).trans (Nat.le_ceil _)
    exact_mod_cast h1
  have hk : ∀ h : ℕ, κ * (N : ℝ) * ((h : ℝ) + 1) ≤ (k h : ℝ) := fun h ↦
    (le_max_right _ _).trans (Nat.le_ceil _)
  have hint : ∀ sa : Fin 9 × Fin 4, Integrable (fun x : ℝ ↦ (cdf (η₀ sa) x -
      cdf (catActionReturnMeasure cliffwalkMDP N (π.policy 0) sa.1 sa.2) x) ^ 2) := fun sa ↦
    integrable_cdf_sub_sq_of_compl_Icc_eq_zero (a := 0) (b := 600) (by simp [η₀]) (by
      simpa [cliffwalkMDP_zMin, cliffwalkMDP_zMax] using
        catActionReturnMeasure_compl_Icc_eq_zero cliffwalkMDP hN hz (π.policy 0) sa.1 sa.2)
  have hcram : ∀ sa : Fin 9 × Fin 4, cramerDistSq (η₀ sa)
      (catActionReturnMeasure cliffwalkMDP N (π.policy 0) sa.1 sa.2) ≤ δ₀ := fun sa ↦ by
    have hae1 : η₀ sa (Icc (0 : ℝ) 600)ᶜ = 0 := by simp [η₀]
    have hae2 : catActionReturnMeasure cliffwalkMDP N (π.policy 0) sa.1 sa.2 (Icc (0 : ℝ) 600)ᶜ =
        0 := by
      simpa [cliffwalkMDP_zMin, cliffwalkMDP_zMax] using
        catActionReturnMeasure_compl_Icc_eq_zero cliffwalkMDP hN hz (π.policy 0) sa.1 sa.2
    rw [cramerDistSq_eq_intervalIntegral hae1 hae2]
    have _ := isProbabilityMeasure_catActionReturnMeasure cliffwalkMDP N (π.policy 0) sa.1 sa.2
    have hle1 : ∀ x : ℝ, (cdf (η₀ sa) x -
        cdf (catActionReturnMeasure cliffwalkMDP N (π.policy 0) sa.1 sa.2) x) ^ 2 ≤ 1 := fun x ↦ by
      rw [sq_le_one_iff_abs_le_one, abs_sub_le_iff]
      have h1 := cdf_le_one (η₀ sa) x
      have h2 := cdf_nonneg (catActionReturnMeasure cliffwalkMDP N (π.policy 0) sa.1 sa.2) x
      have h3 := cdf_le_one (catActionReturnMeasure cliffwalkMDP N (π.policy 0) sa.1 sa.2) x
      have h4 := cdf_nonneg (η₀ sa) x
      exact ⟨by linarith, by linarith⟩
    have hint_ab : IntervalIntegrable (fun x : ℝ ↦ (cdf (η₀ sa) x -
        cdf (catActionReturnMeasure cliffwalkMDP N (π.policy 0) sa.1 sa.2) x) ^ 2) ℙ 0 600 :=
      IntervalIntegrable.mono_fun (intervalIntegrable_const (c := (1 : ℝ)))
        (((monotone_cdf (η₀ sa)).measurable.sub (monotone_cdf _).measurable).pow_const
          2).aestronglyMeasurable
        (ae_of_all _ fun t ↦ by
          dsimp only; rw [Real.norm_of_nonneg (sq_nonneg _), norm_one]; exact hle1 t)
    calc ∫ x in (0 : ℝ)..600, (cdf (η₀ sa) x -
          cdf (catActionReturnMeasure cliffwalkMDP N (π.policy 0) sa.1 sa.2) x) ^ 2
        ≤ ∫ _x in (0 : ℝ)..600, (1 : ℝ) :=
          intervalIntegral.integral_mono_on (by norm_num) hint_ab intervalIntegrable_const
            fun x _ ↦ hle1 x
      _ = δ₀ := by norm_num [δ₀]
  have hhalf : projErrorAmp cliffwalkMDP.zMin cliffwalkMDP.zMax cliffwalkMDP.cMin
      cliffwalkMDP.cMax cliffwalkMDP.gamma N * cliffwalkMDP.gamma ^ (κ * (N : ℝ) / 2) ≤ 1 / 2 := by
    let dPi := projErrorAmp cliffwalkMDP.zMin cliffwalkMDP.zMax cliffwalkMDP.cMin
      cliffwalkMDP.cMax cliffwalkMDP.gamma N
    have hc : cliffwalkMDP.cMin ≤ cliffwalkMDP.cMax := by
      rw [cliffwalkMDP_cMin, cliffwalkMDP_cMax]; norm_num
    have hdPi2 : 2 ≤ dPi := (nat_le_projErrorAmp hN hz hγ.1 hγ.2.le hc).2
    have hdPi_pos : 0 < dPi := by linarith
    have hmax : max 1 (2 * dPi) = 2 * dPi := max_eq_right (by linarith)
    have hlog_pos : 0 < Real.log (1 / cliffwalkMDP.gamma) :=
      Real.log_pos (one_lt_one_div hγ.1 hγ.2)
    have hκ_eq : κ * (N : ℝ) / 2 = Real.log (2 * dPi) / Real.log (1 / cliffwalkMDP.gamma) := by
      dsimp only [κ]
      rw [show projErrorAmp cliffwalkMDP.zMin cliffwalkMDP.zMax cliffwalkMDP.cMin
        cliffwalkMDP.cMax cliffwalkMDP.gamma N = dPi from rfl, hmax]
      field_simp [hlog_pos.ne']
    have hpow_eq : cliffwalkMDP.gamma ^ (κ * (N : ℝ) / 2) = (2 * dPi)⁻¹ := by
      rw [hκ_eq, Real.rpow_def_of_pos hγ.1, one_div, Real.log_inv]
      have hlog_neg : Real.log cliffwalkMDP.gamma ≠ 0 :=
        ne_of_lt (Real.log_neg hγ.1 hγ.2)
      rw [show Real.log cliffwalkMDP.gamma * (Real.log (2 * dPi) / -Real.log cliffwalkMDP.gamma) =
          -Real.log (2 * dPi) by field_simp [hlog_neg],
        Real.exp_neg, Real.exp_log (by linarith)]
    change dPi * cliffwalkMDP.gamma ^ (κ * (N : ℝ) / 2) ≤ 1 / 2
    rw [hpow_eq, show dPi * (2 * dPi)⁻¹ = (1 / 2 : ℝ) by field_simp [hdPi_pos.ne']]
  exact ⟨hk_pos, hk, fun v i ↦ probMeasureGradError_absorbing_le cliffwalkMDP hN hz hγ hk_pos
    (fun s a ↦ by
      simp_rw [ParamPolicy.prob_apply]
      exact hasFDerivAt_const ((cliffwalkShortestPolicy s a).toReal)
        (0 : EuclideanSpace ℝ (Fin 1)))
    (fun _ _ ↦ by simp [dπ]) (fun _ ↦ inferInstance) hint hcram 6
    cliffwalk_shortest_ae_absorbing hk hhalf v i⟩

end CliffwalkAbsorptionWitness

end Papers.arxiv_2405_14749

end
