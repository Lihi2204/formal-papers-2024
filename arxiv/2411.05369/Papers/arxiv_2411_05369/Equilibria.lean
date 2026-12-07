module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andras Balogh, Tamer Oraby, "Stochastic
   games of parental vaccination decision making and bounded rationality", arXiv:2411.05369,
   https://arxiv.org/abs/2411.05369v3. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.BrownianMotion.BesselProcess
public import PaperLib.Probability.StochasticCalculus.ItoFormula.ItoProcess
public import Papers.arxiv_2411_05369.Defs

import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Probability.BrownianMotion.Martingale
import TauCeti.Probability.Finance.SimpleStrategy.Approximation

/-!
# Replicator SDE Derivation and Equilibrium Classification (`arXiv:2411.05369`)

Formalization under standard Lean axioms of the stochastic replicator SDE derivation, payoff
identities, and equilibrium algebraic characterizations and existence regions from Balogh and
Oraby (`arXiv:2411.05369`, `main_2.tex`, Sections 2 and 3.1):

1. **Section `\ref{Sec:Model}` (`main_2.tex:155-189`)**: `ae_replicator_quotient_ito`
   (`\eqref{stocrep2}`), `vaccination_payoff_diff_eq`, and `sirDriftX_eq_of_norm_cancellation`.
2. **Section 3.1 (`main_2.tex:198-240`)**: `IsDriftZero` (`isDriftZero_iff`),
   `isDriftZero_equilibriumE₁`..`isDriftZero_equilibriumE₅`, `x₃_mem_Ioo_iff_mem_region3`,
   `equilibriumE₃_mem_invariantSimplex`, `equilibriumE₄_mem_invariantSimplex`,
   `x₅_mem_Ioo_iff_mem_region5`, `equilibriumE₅_mem_interiorSimplex`,
   `region3_boundary_intersection`, and `region5_boundary_intersection`.

## Main declarations

* `Papers.arxiv_2411_05369.ae_replicator_quotient_ito`,
  `Papers.arxiv_2411_05369.vaccination_payoff_diff_eq`,
  `Papers.arxiv_2411_05369.sirDriftX_eq_of_norm_cancellation`
* `Papers.arxiv_2411_05369.IsDriftZero`, `Papers.arxiv_2411_05369.isDriftZero_iff`,
  `Papers.arxiv_2411_05369.isDriftZero_equilibriumE₁`,
  `Papers.arxiv_2411_05369.isDriftZero_equilibriumE₂`,
  `Papers.arxiv_2411_05369.isDriftZero_equilibriumE₃`,
  `Papers.arxiv_2411_05369.isDriftZero_equilibriumE₄`,
  `Papers.arxiv_2411_05369.isDriftZero_equilibriumE₅`,
  `Papers.arxiv_2411_05369.x₃_mem_Ioo_iff_mem_region3`,
  `Papers.arxiv_2411_05369.equilibriumE₃_mem_invariantSimplex`,
  `Papers.arxiv_2411_05369.equilibriumE₄_mem_invariantSimplex`,
  `Papers.arxiv_2411_05369.x₅_mem_Ioo_iff_mem_region5`,
  `Papers.arxiv_2411_05369.equilibriumE₅_mem_interiorSimplex`,
  `Papers.arxiv_2411_05369.region3_boundary_intersection`,
  `Papers.arxiv_2411_05369.region5_boundary_intersection`

## Source correspondence

* `main_2.tex` (`arXiv:2411.05369`):
  Section `\ref{Sec:Model}` (`\eqref{stocrep11}`, `\eqref{stocrep2}`, `main_2.tex:155-189`)
  and Section 3.1 (`main_2.tex:198-240`).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology
open TauCeti TauCeti.Probability
open scoped NNReal ENNReal

namespace Papers.arxiv_2411_05369

/-! ### 1. Section 2: Replicator SDE Derivation and Payoff Identities (`main_2.tex:155-189`) -/

section ReplicatorDerivation

private lemma contDiffOn_real_log_Ioi : ContDiffOn ℝ 2 Real.log (Set.Ioi 0) :=
  Real.contDiffOn_log.mono fun _ hx ↦ ne_of_gt hx

private lemma deriv2_real_log_of_pos {y : ℝ} (hy : 0 < y) :
    deriv (deriv Real.log) y = -(y ^ 2)⁻¹ := by
  rw [Real.deriv_log']; exact (hasDerivAt_inv hy.ne').deriv

private def logisticSigmoid (y : ℝ) : ℝ := (1 + Real.exp (-y))⁻¹

private lemma contDiff_logisticSigmoid : ContDiff ℝ 2 logisticSigmoid :=
  (contDiff_const.add (Real.contDiff_exp.comp contDiff_neg)).inv fun y ↦
    (add_pos zero_lt_one (Real.exp_pos (-y))).ne'

private lemma hasDerivAt_logisticSigmoid (y : ℝ) :
    HasDerivAt logisticSigmoid (logisticSigmoid y * (1 - logisticSigmoid y)) y := by
  have hden : 1 + Real.exp (-y) ≠ 0 := (add_pos zero_lt_one (Real.exp_pos (-y))).ne'
  have hd : HasDerivAt (fun z : ℝ ↦ 1 + Real.exp (-z)) (-Real.exp (-y)) y := by
    convert ((hasDerivAt_neg y).exp).const_add (1 : ℝ) using 1; ring
  refine (hd.inv hden).congr_deriv ?_
  dsimp only [logisticSigmoid]; field_simp [hden]; ring

private lemma deriv_logisticSigmoid (y : ℝ) :
    deriv logisticSigmoid y = logisticSigmoid y * (1 - logisticSigmoid y) :=
  (hasDerivAt_logisticSigmoid y).deriv

private lemma deriv2_logisticSigmoid (y : ℝ) :
    deriv (deriv logisticSigmoid) y =
      logisticSigmoid y * (1 - logisticSigmoid y) * (1 - 2 * logisticSigmoid y) := by
  rw [show deriv logisticSigmoid = fun z ↦ logisticSigmoid z * (1 - logisticSigmoid z) from
    funext deriv_logisticSigmoid]
  exact ((hasDerivAt_logisticSigmoid y).mul
    ((hasDerivAt_logisticSigmoid y).const_sub 1)).deriv.trans (by ring)

private lemma logisticSigmoid_log_sub {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    logisticSigmoid (Real.log a - Real.log b) = a / (a + b) ∧
      1 - logisticSigmoid (Real.log a - Real.log b) = b / (a + b) := by
  have hexp : Real.exp (-(Real.log a - Real.log b)) = b / a := by
    rw [neg_sub, Real.exp_sub, Real.exp_log hb, Real.exp_log ha]
  have hab : a + b ≠ 0 := (add_pos ha hb).ne'
  have hs : logisticSigmoid (Real.log a - Real.log b) = a / (a + b) := by
    dsimp [logisticSigmoid]; rw [hexp]; field_simp [ha.ne', hab]
  refine ⟨hs, ?_⟩; rw [hs]; field_simp [hab]; ring

private lemma IsItoProcess.congr_coeffs {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {X μ₁ σ₁ μ₂ σ₂ : ℝ≥0 → Ω → ℝ}
    (hX : IsItoProcess ℱ W P X μ₁ σ₁) (hμ₂_pred : IsStronglyPredictable ℱ μ₂)
    (hμ_ae : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, μ₁ t ω = μ₂ t ω) (hσ₂_pred : IsStronglyPredictable ℱ σ₂)
    (hσ_ae : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, σ₁ t ω = σ₂ t ω) :
    IsItoProcess ℱ W P X μ₂ σ₂ := by
  have hW := hX.isFilteredPreBrownian
  have hσ₂_loc : LocallyBrownianIntegrable ℱ P σ₂ := ⟨hσ₂_pred, by
    filter_upwards [hX.locallyBrownianIntegrable_diff.ae_memLp, hσ_ae] with ω hm hσ T
    have hcongr : (fun s : ℝ≥0 ↦ σ₁ s ω) = (fun s : ℝ≥0 ↦ σ₂ s ω) := funext fun s ↦ hσ s
    exact hcongr ▸ hm T⟩
  have hloc_eq := hW.localItoIntegral_congr_indist hX.ae_continuous_W
    hX.locallyBrownianIntegrable_diff hσ₂_pred fun _ ↦ hσ_ae.mono fun _ hσ ↦ .of_forall hσ
  refine ⟨hW, hX.ae_continuous_W, hX.isStronglyPredictable_X, hX.ae_continuous_X, hμ₂_pred, ?_,
    hσ₂_loc, ?_⟩
  · filter_upwards [hX.ae_integrableOn_drift, hμ_ae] with ω hi hμ T
    exact (hi T).congr_fun (fun s _ ↦ hμ s) measurableSet_Ioc
  · filter_upwards [hX.eq_indist, hμ_ae, hloc_eq] with ω hx hμ hσ t
    rw [hx t, hσ t]
    exact congrArg (· + _) (congrArg (X 0 ω + ·)
      (setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ hμ s))

private lemma isItoProcess_log_replicator {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B X u : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {κ ν : ℝ}
    (hX_pos : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < X t ω)
    (hX : IsItoProcess ℱ B P X (fun t ω ↦ κ * X t ω * u t ω) (fun t ω ↦ κ * ν * X t ω)) :
    IsItoProcess ℱ B P (fun t ω ↦ Real.log (X t ω))
      (fun t ω ↦ deriv Real.log (X t ω) * (κ * X t ω * u t ω) +
        (1 / 2) * deriv (deriv Real.log) (X t ω) * (κ * ν * X t ω) ^ 2)
      (fun _ _ ↦ κ * ν) ∧
    ∀ᵐ ω ∂P, ∀ s : ℝ≥0,
      deriv Real.log (X s ω) * (κ * X s ω * u s ω) +
        (1 / 2) * deriv (deriv Real.log) (X s ω) * (κ * ν * X s ω) ^ 2 =
      κ * u s ω - (1 / 2) * κ ^ 2 * ν ^ 2 := by
  have hcomp := hX.comp_contDiffOn isOpen_Ioi contDiffOn_real_log_Ioi Real.measurable_log hX_pos
  have hσ_ae : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, deriv Real.log (X t ω) * (κ * ν * X t ω) = κ * ν := by
    refine hX_pos.mono fun ω hpos t ↦ ?_
    have hxt : X t ω ≠ 0 := (hpos t).ne'; rw [Real.deriv_log']; field_simp [hxt]
  refine ⟨IsItoProcess.congr_coeffs hcomp hcomp.stronglyPredictable_drift
    (.of_forall fun _ _ ↦ rfl) stronglyMeasurable_const hσ_ae, ?_⟩
  refine hX_pos.mono fun ω hpos s ↦ ?_
  have hxt : X s ω ≠ 0 := (hpos s).ne'
  rw [deriv2_real_log_of_pos (hpos s), Real.deriv_log']; field_simp [hxt]; ring

private lemma isFilteredPreBrownianReal_linearComb_fin2 {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {B : Fin 2 → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P) {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) :
    IsFilteredPreBrownianReal ℱ (fun t ω ↦ a * B 0 t ω + b * B 1 t ω) P := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  let W : ℝ≥0 → Ω → ℝ := fun t ω ↦ a * B 0 t ω + b * B 1 t ω
  have hadp : Adapted ℱ W := fun t ↦
    ((hB.coord_isFilteredPreBrownianReal 0).adapted t).const_mul a |>.add
      (((hB.coord_isFilteredPreBrownianReal 1).adapted t).const_mul b)
  have h0 : ∀ᵐ ω ∂P, W 0 ω = 0 := by
    filter_upwards [(hB.coord_isFilteredPreBrownianReal 0).eval_zero_ae_eq_zero,
      (hB.coord_isFilteredPreBrownianReal 1).eval_zero_ae_eq_zero] with ω h0 h1; simp [W, h0, h1]
  refine hadp.isFilteredPreBrownianReal h0 (fun s t hst ↦ ?_) (fun s t hst ↦ ?_)
  · have hinc0 :=
      gaussianReal_const_mul ((hB.coord_isFilteredPreBrownianReal 0).hasLaw_sub_of_le hst) a
    have hinc1 :=
      gaussianReal_const_mul ((hB.coord_isFilteredPreBrownianReal 1).hasLaw_sub_of_le hst) b
    have hind : IndepFun (fun ω ↦ a * (B 0 t ω - B 0 s ω)) (fun ω ↦ b * (B 1 t ω - B 1 s ω)) P :=
      ((hB.2.2.2 hst).1.indepFun (by decide : (0 : Fin 2) ≠ 1)).comp
        (measurable_const.mul measurable_id) (measurable_const.mul measurable_id)
    have hmap := gaussianReal_add_gaussianReal_of_indepFun hind hinc0 hinc1
    have hvar : NNReal.mk (a ^ 2) (sq_nonneg a) * (t - s) +
        NNReal.mk (b ^ 2) (sq_nonneg b) * (t - s) = t - s := by
      ext
      rw [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_mk,
        NNReal.coe_sub hst]
      linear_combination ((t : ℝ) - (s : ℝ)) * hab
    have hfun : (fun ω ↦ a * (B 0 t ω - B 0 s ω)) + (fun ω ↦ b * (B 1 t ω - B 1 s ω)) =
        W t - W s := by ext ω; dsimp [W]; ring
    rw [hfun, mul_zero, mul_zero, zero_add, hvar] at hmap
    have hm : Measurable[ℱ t] (W t - W s) := (hadp t).sub ((hadp s).mono (ℱ.mono hst) le_rfl)
    exact ⟨(hm.mono (ℱ.le t) le_rfl).aemeasurable, hmap⟩
  · refine indep_of_indep_of_le_left (hB.2.2.2 hst).2 ?_
    let f : (Fin 2 → ℝ) → ℝ := fun v ↦ a * v 0 + b * v 1
    have hf : Measurable f := (measurable_const.mul (measurable_pi_apply 0)).add
      (measurable_const.mul (measurable_pi_apply 1))
    have hsub : W t - W s = f ∘ (fun ω k ↦ B k t ω - B k s ω) := by ext ω; dsimp [W, f]; ring
    rw [hsub, ← MeasurableSpace.comap_comp]; exact MeasurableSpace.comap_mono hf.comap_le

private lemma itoIntegral_linearComb_fin2_indist {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {B₁ B₂ W : ℝ≥0 → Ω → ℝ} {a b : ℝ}
    (hW_eq : W = fun t ω ↦ a * B₁ t ω + b * B₂ t ω) (hW : IsFilteredPreBrownianReal ℱ W P)
    (hB₁ : IsFilteredPreBrownianReal ℱ B₁ P) (hB₂ : IsFilteredPreBrownianReal ℱ B₂ P)
    (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hc₁ : ∀ᵐ ω ∂P, Continuous (fun t ↦ B₁ t ω))
    (hc₂ : ∀ᵐ ω ∂P, Continuous (fun t ↦ B₂ t ω)) {H : ℝ≥0 → Ω → ℝ} (hH : BrownianIntegrable ℱ P H) :
    hW.itoIntegral H ≡ᵐ[P] fun t ω ↦ a * hB₁.itoIntegral H t ω + b * hB₂.itoIntegral H t ω := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hcR :
      ∀ᵐ ω ∂P, Continuous (fun t ↦ a * hB₁.itoIntegral H t ω + b * hB₂.itoIntegral H t ω) := by
    filter_upwards [hB₁.ae_continuous_itoIntegral hc₁ hH, hB₂.ae_continuous_itoIntegral hc₂ hH]
      with ω c1 c2; exact (continuous_const.mul c1).add (continuous_const.mul c2)
  rw [indist_iff_forall_ae_eq (hW.ae_continuous_itoIntegral hcW hH) hcR]
  intro t
  obtain ⟨n, τ, α, C, -, hτ, hα, hbdd, herr⟩ :=
    BrownianIntegrable.exists_seq_simpleHolding_tendsto_eLpNorm hH
  have hα₂ (m j : ℕ) (hj : j < n m) : MemLp (α m j) 2 P :=
    (memLp_const (C m)).mono ((hα m j hj).mono (ℱ.le _)).aestronglyMeasurable
      (.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact (hbdd m j hj ω).trans (le_abs_self _))
  have ht1 := (hB₁.isBrownianItoIntegral_itoIntegral hc₁ hH).tendsto_simpleGains t n τ α
    (fun m ↦ (hτ m).monotoneOn) hα hα₂ (herr t)
  have ht2 := (hB₂.isBrownianItoIntegral_itoIntegral hc₂ hH).tendsto_simpleGains t n τ α
    (fun m ↦ (hτ m).monotoneOn) hα hα₂ (herr t)
  have hsum0 : Tendsto (fun m ↦ ‖a‖ₑ * eLpNorm (Finance.simpleGains (τ m) (n m) (α m) B₁ t -
      hB₁.itoIntegral H t) 2 P + ‖b‖ₑ * eLpNorm (Finance.simpleGains (τ m) (n m) (α m) B₂ t -
      hB₂.itoIntegral H t) 2 P) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using
      (ENNReal.Tendsto.const_mul ht1 (Or.inr (eNorm_ne_top (x := a)))).add
        (ENNReal.Tendsto.const_mul ht2 (Or.inr (eNorm_ne_top (x := b))))
  have hsplit (m : ℕ) : Finance.simpleGains (τ m) (n m) (α m) W t -
        (fun ω ↦ a * hB₁.itoIntegral H t ω + b * hB₂.itoIntegral H t ω) =
      a • (Finance.simpleGains (τ m) (n m) (α m) B₁ t - hB₁.itoIntegral H t) +
      b • (Finance.simpleGains (τ m) (n m) (α m) B₂ t - hB₂.itoIntegral H t) := by
    ext ω
    simp only [Finance.simpleGains_def, hW_eq, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    rw [mul_sub, mul_sub, Finset.mul_sum, Finset.mul_sum, sub_add_sub_comm,
      ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have htR : Tendsto (fun m ↦ eLpNorm (Finance.simpleGains (τ m) (n m) (α m) W t -
      (fun ω ↦ a * hB₁.itoIntegral H t ω + b * hB₂.itoIntegral H t ω)) 2 P) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum0 (fun _ ↦ zero_le) fun m ↦ by
      rw [hsplit m]
      exact (eLpNorm_add_le one_le_two).trans (by rw [eLpNorm_const_smul, eLpNorm_const_smul])
  have h_memLp_sg (B₀ : ℝ≥0 → Ω → ℝ) (hB₀ : IsFilteredPreBrownianReal ℱ B₀ P) (m : ℕ) :
      MemLp (Finance.simpleGains (τ m) (n m) (α m) B₀ t) 2 P := by
    have hsum_mem : MemLp
        (fun ω ↦ ∑ j ∈ Finset.range (n m),
          α m j ω * (B₀ (min (τ m (j + 1)) t) ω - B₀ (min (τ m j) t) ω)) 2 P := by
      have hterm (j : ℕ) (hj : j < n m) : MemLp
          (fun ω ↦ α m j ω * (B₀ (min (τ m (j + 1)) t) ω - B₀ (min (τ m j) t) ω)) 2 P := by
        have hd : MemLp (B₀ (min (τ m (j + 1)) t) - B₀ (min (τ m j) t)) 2 P :=
          (hB₀.toIsPreBrownianReal.memLp_eval _ ENNReal.ofNat_ne_top).sub
            (hB₀.toIsPreBrownianReal.memLp_eval _ ENNReal.ofNat_ne_top)
        have hasm : AEStronglyMeasurable
            (fun ω ↦ α m j ω * (B₀ (min (τ m (j + 1)) t) ω - B₀ (min (τ m j) t) ω)) P :=
          ((hα m j hj).mono (ℱ.le _)).aestronglyMeasurable.mul hd.aestronglyMeasurable
        refine (hd.norm.const_mul |C m|).mono' hasm (.of_forall fun ω ↦ ?_)
        simp only [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right ((hbdd m j hj ω).trans (le_abs_self _)) (abs_nonneg _)
      have h_ind (k : ℕ) (hk : k ≤ n m) : MemLp
          (fun ω ↦ ∑ j ∈ Finset.range k,
            α m j ω * (B₀ (min (τ m (j + 1)) t) ω - B₀ (min (τ m j) t) ω)) 2 P := by
        induction k with
        | zero => simp
        | succ k ih =>
          simp only [Finset.sum_range_succ]
          exact (ih (Nat.le_of_succ_le hk)).add (hterm k hk)
      exact h_ind (n m) le_rfl
    rwa [show Finance.simpleGains (τ m) (n m) (α m) B₀ t =
      fun ω ↦ ∑ j ∈ Finset.range (n m),
        α m j ω * (B₀ (min (τ m (j + 1)) t) ω - B₀ (min (τ m j) t) ω) from
      funext fun ω ↦ Finance.simpleGains_def ..]
  exact ae_eq_of_tendsto_eLpNorm_two
    (fun m ↦ h_memLp_sg W hW m)
    (hW.memLp_itoIntegral hcW hH t)
    (((hB₁.memLp_itoIntegral hc₁ hH t).const_mul a).add
      ((hB₂.memLp_itoIntegral hc₂ hH t).const_mul b))
    ((hW.isBrownianItoIntegral_itoIntegral hcW hH).tendsto_simpleGains t n τ α
      (fun m ↦ (hτ m).monotoneOn) hα hα₂ (herr t))
    htR

/-- **Stochastic replicator quotient SDE (`\eqref{stocrep2}`, `main_2.tex:164`)**:
given positive continuous Itô processes `X₁, X₂` representing strategy counts driven by
independent continuous filtered Brownian motions `B 0, B 1` with
`dXᵢ = κ Xᵢ uᵢ dt + κ νᵢ Xᵢ dBᵢ`, the strategy share `x₁(t) = X₁(t) / (X₁(t) + X₂(t))` (with
`x₂(t) = X₂(t) / (X₁(t) + X₂(t))`) satisfies
$$dx_1 = \kappa x_1 x_2 (u_1 - u_2 + \kappa \nu_2^2 x_2 - \kappa \nu_1^2 x_1)\,dt
  + \kappa x_1 x_2 \nu_1\,dB_1 - \kappa x_1 x_2 \nu_2\,dB_2$$
up to `P`-indistinguishability. -/
theorem ae_replicator_quotient_ito {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {B : Fin 2 → ℝ≥0 → Ω → ℝ}
    {X₁ X₂ u₁ u₂ : ℝ≥0 → Ω → ℝ} {κ ν₁ ν₂ : ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hX₁_pos : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < X₁ t ω)
    (hX₂_pos : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < X₂ t ω)
    (hX₁ : IsItoProcess ℱ (B 0) P X₁ (fun t ω ↦ κ * X₁ t ω * u₁ t ω) (fun t ω ↦ κ * ν₁ * X₁ t ω))
    (hX₂ : IsItoProcess ℱ (B 1) P X₂ (fun t ω ↦ κ * X₂ t ω * u₂ t ω) (fun t ω ↦ κ * ν₂ * X₂ t ω)) :
    let x₁ : ℝ≥0 → Ω → ℝ := fun t ω ↦ X₁ t ω / (X₁ t ω + X₂ t ω)
    let x₂ : ℝ≥0 → Ω → ℝ := fun t ω ↦ X₂ t ω / (X₁ t ω + X₂ t ω)
    x₁ ≡ᵐ[P] fun t ω ↦
      x₁ 0 ω +
        (∫ s in Ioc 0 t,
          κ * x₁ s ω * x₂ s ω *
            (u₁ s ω - u₂ s ω + κ * ν₂ ^ 2 * x₂ s ω - κ * ν₁ ^ 2 * x₁ s ω) ∂nnvolume) +
        (hB.coord_isFilteredPreBrownianReal 0).localItoIntegral
          (fun s ω ↦ κ * x₁ s ω * x₂ s ω * ν₁) t ω -
        (hB.coord_isFilteredPreBrownianReal 1).localItoIntegral
          (fun s ω ↦ κ * x₁ s ω * x₂ s ω * ν₂) t ω := by
  intro x₁ x₂
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  have hB₁ := hB.coord_isFilteredPreBrownianReal 0; have hB₂ := hB.coord_isFilteredPreBrownianReal 1
  obtain ⟨hL₁, hb₁_eq⟩ := isItoProcess_log_replicator hX₁_pos hX₁
  obtain ⟨hL₂, hb₂_eq⟩ := isItoProcess_log_replicator hX₂_pos hX₂
  let b₁ : ℝ≥0 → Ω → ℝ := fun t ω ↦
    deriv Real.log (X₁ t ω) * (κ * X₁ t ω * u₁ t ω) +
      (1 / 2) * deriv (deriv Real.log) (X₁ t ω) * (κ * ν₁ * X₁ t ω) ^ 2
  let b₂ : ℝ≥0 → Ω → ℝ := fun t ω ↦
    deriv Real.log (X₂ t ω) * (κ * X₂ t ω * u₂ t ω) +
      (1 / 2) * deriv (deriv Real.log) (X₂ t ω) * (κ * ν₂ * X₂ t ω) ^ 2
  let Y : ℝ≥0 → Ω → ℝ := fun t ω ↦ Real.log (X₁ t ω) - Real.log (X₂ t ω)
  have hY_pred : IsStronglyPredictable ℱ Y :=
    hL₁.isStronglyPredictable_X.sub hL₂.isStronglyPredictable_X
  have hY_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ Y t ω) := by
    filter_upwards [hL₁.ae_continuous_X, hL₂.ae_continuous_X] with ω c1 c2; exact c1.sub c2
  have hb_pred : IsStronglyPredictable ℱ (fun t ω ↦ b₁ t ω - b₂ t ω) :=
    hL₁.stronglyPredictable_drift.sub hL₂.stronglyPredictable_drift
  have hb_int : ∀ᵐ ω ∂P, ∀ T : ℝ≥0, IntegrableOn (fun s ↦ b₁ s ω - b₂ s ω) (Ioc 0 T) nnvolume := by
    filter_upwards [hL₁.ae_integrableOn_drift, hL₂.ae_integrableOn_drift] with ω i1 i2 T
    exact (i1 T).sub (i2 T)
  let r : ℝ := Real.sqrt (ν₁ ^ 2 + ν₂ ^ 2)
  have hr_sq : r ^ 2 = ν₁ ^ 2 + ν₂ ^ 2 := Real.sq_sqrt (by positivity)
  have hY_driver : ∃ (W : ℝ≥0 → Ω → ℝ) (hW : IsFilteredPreBrownianReal ℱ W P),
      (∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) ∧
      IsItoProcess ℱ W P Y (fun t ω ↦ b₁ t ω - b₂ t ω) (fun _ _ ↦ κ * r) ∧
      ∀ (H : ℝ≥0 → Ω → ℝ), IsStronglyPredictable ℱ H →
        (∀ᵐ ω ∂P, ∀ s : ℝ≥0, |H s ω| ≤ |κ * r|) →
        hW.localItoIntegral H ≡ᵐ[P] fun t ω ↦
          hB₁.localItoIntegral (fun s ω' ↦ (ν₁ / r) * H s ω') t ω -
            hB₂.localItoIntegral (fun s ω' ↦ (ν₂ / r) * H s ω') t ω := by
    by_cases hr0 : r = 0
    · have hsum0 : ν₁ ^ 2 + ν₂ ^ 2 = 0 := by rw [← hr_sq, hr0]; ring
      have hν₁ : ν₁ = 0 := by nlinarith [sq_nonneg ν₁, sq_nonneg ν₂]
      have hν₂ : ν₂ = 0 := by nlinarith [sq_nonneg ν₁, sq_nonneg ν₂]
      have h0_pred : IsStronglyPredictable ℱ (fun _ _ ↦ (0 : ℝ)) := stronglyMeasurable_const
      refine ⟨B 0, hB₁, hX₁.ae_continuous_W, ?_, fun H hH_pred hH_bdd ↦ ?_⟩
      · refine ⟨hB₁, hX₁.ae_continuous_W, hY_pred, hY_cont, hb_pred, hb_int,
          (locallyBrownianIntegrable_const_iff (P := P) (ξ := fun _ : Ω ↦ κ * r)).mpr
            stronglyMeasurable_const, ?_⟩
        have hloc10 := hB₁.localItoIntegral_congr_indist hX₁.ae_continuous_W
          hL₁.locallyBrownianIntegrable_diff h0_pred
          fun _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ by simp [hν₁]
        have hloc20 := hB₂.localItoIntegral_congr_indist hX₂.ae_continuous_W
          hL₂.locallyBrownianIntegrable_diff h0_pred
          fun _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ by simp [hν₂]
        have hlocr0 := hB₁.localItoIntegral_congr_indist hX₁.ae_continuous_W
          ((locallyBrownianIntegrable_const_iff (P := P) (ξ := fun _ : Ω ↦ κ * r)).mpr
            stronglyMeasurable_const)
          h0_pred fun _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ by rw [hr0, mul_zero]
        filter_upwards [hL₁.eq_indist, hL₂.eq_indist, hL₁.ae_integrableOn_drift,
          hL₂.ae_integrableOn_drift, hloc10, hloc20, hlocr0,
          hB₁.localItoIntegral_zero_indist hX₁.ae_continuous_W,
          hB₂.localItoIntegral_zero_indist hX₂.ae_continuous_W]
          with ω e1 e2 i1 i2 l1 l2 lr hz1 hz2 t
        have he1t := e1 t; have he2t := e2 t
        have hz10 : hB₁.localItoIntegral (fun _ _ ↦ (0 : ℝ)) t ω = 0 := hz1 t
        have hz20 : hB₂.localItoIntegral (fun _ _ ↦ (0 : ℝ)) t ω = 0 := hz2 t
        rw [l1 t, hz10, add_zero] at he1t
        rw [l2 t, hz20, add_zero] at he2t
        dsimp only [Y, b₁, b₂]
        rw [he1t, he2t, integral_sub (i1 t) (i2 t), lr t, hz10, add_zero]
        ring
      · have hH0 : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, H s ω = 0 :=
          hH_bdd.mono fun ω hω s ↦ abs_nonpos_iff.mp (by simpa [hr0] using hω s)
        have hH_loc : LocallyBrownianIntegrable ℱ P H := ⟨hH_pred, by
          filter_upwards [hH0] with ω hω T; rw [show (fun s : ℝ≥0 ↦ H s ω) = 0 from funext hω]
          exact MemLp.zero⟩
        have hloc0 := hB₁.localItoIntegral_congr_indist hX₁.ae_continuous_W hH_loc h0_pred
          fun _ ↦ hH0.mono fun _ hω ↦ .of_forall fun s ↦ hω s
        filter_upwards [hloc0, hB₁.localItoIntegral_zero_indist hX₁.ae_continuous_W,
          hB₂.localItoIntegral_zero_indist hX₂.ae_continuous_W] with ω h1 hz1 hz2 t
        have hz10 : hB₁.localItoIntegral (fun _ _ ↦ (0 : ℝ)) t ω = 0 := hz1 t
        have hz20 : hB₂.localItoIntegral (fun _ _ ↦ (0 : ℝ)) t ω = 0 := hz2 t
        rw [h1 t, show (fun s ω' ↦ (ν₁ / r) * H s ω') = fun _ _ ↦ (0 : ℝ) by ext _ _; simp [hν₁],
          show (fun s ω' ↦ (ν₂ / r) * H s ω') = fun _ _ ↦ (0 : ℝ) by ext _ _; simp [hν₂],
          hz10, hz20, sub_self]
    · have hab : (ν₁ / r) ^ 2 + (-ν₂ / r) ^ 2 = 1 := by
        rw [div_pow, div_pow, neg_sq, ← add_div, ← hr_sq]; exact div_self (pow_ne_zero 2 hr0)
      let W : ℝ≥0 → Ω → ℝ := fun t ω ↦ (ν₁ / r) * B 0 t ω + (-ν₂ / r) * B 1 t ω
      have hW : IsFilteredPreBrownianReal ℱ W P := isFilteredPreBrownianReal_linearComb_fin2 hB hab
      have hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω) := by
        filter_upwards [hX₁.ae_continuous_W, hX₂.ae_continuous_W] with ω c1 c2
        exact (continuous_const.mul c1).add (continuous_const.mul c2)
      have hlin (H : ℝ≥0 → Ω → ℝ) (hH_pred : IsStronglyPredictable ℱ H)
          (hH_bdd : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, |H s ω| ≤ |κ * r|) :
          hW.localItoIntegral H ≡ᵐ[P] fun t ω ↦
            hB₁.localItoIntegral (fun s ω' ↦ (ν₁ / r) * H s ω') t ω -
              hB₂.localItoIntegral (fun s ω' ↦ (ν₂ / r) * H s ω') t ω := by
        have hH_bi : BrownianIntegrable ℱ P H :=
          ⟨hH_pred, fun _ ↦ (memLp_const |κ * r|).mono
            (hH_pred.mono ℱ.predictable_le_prod).aestronglyMeasurable (by
              filter_upwards [Measure.quasiMeasurePreserving_snd.ae hH_bdd] with ⟨s, ω⟩ hω
              rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_abs]; exact hω s)⟩
        filter_upwards [hW.localItoIntegral_eq_itoIntegral_indist hcW hH_bi,
          itoIntegral_linearComb_fin2_indist rfl hW hB₁ hB₂ hcW hX₁.ae_continuous_W
            hX₂.ae_continuous_W hH_bi,
          hB₁.localItoIntegral_eq_itoIntegral_indist hX₁.ae_continuous_W hH_bi,
          hB₂.localItoIntegral_eq_itoIntegral_indist hX₂.ae_continuous_W hH_bi,
          hB₁.localItoIntegral_const_mul_indist hX₁.ae_continuous_W (ν₁ / r)
            hH_bi.locallyBrownianIntegrable,
          hB₂.localItoIntegral_const_mul_indist hX₂.ae_continuous_W (ν₂ / r)
            hH_bi.locallyBrownianIntegrable] with ω eW elin e1 e2 em1 em2 t
        rw [eW t, elin t, ← e1 t, ← e2 t, ← em1 t,
          show (-ν₂ / r) * hB₂.localItoIntegral H t ω = -(ν₂ / r * hB₂.localItoIntegral H t ω) by
            ring, ← em2 t]; ring
      refine ⟨W, hW, hcW, ?_, hlin⟩
      refine ⟨hW, hcW, hY_pred, hY_cont, hb_pred, hb_int,
        (locallyBrownianIntegrable_const_iff (P := P) (ξ := fun _ : Ω ↦ κ * r)).mpr
          stronglyMeasurable_const, ?_⟩
      have hkr_lin := hlin (fun _ _ ↦ κ * r) stronglyMeasurable_const (.of_forall fun _ _ ↦ le_rfl)
      rw [show (fun _ : ℝ≥0 ↦ fun _ : Ω ↦ (ν₁ / r) * (κ * r)) = fun _ _ ↦ κ * ν₁ by
            ext _ _; field_simp [hr0],
          show (fun _ : ℝ≥0 ↦ fun _ : Ω ↦ (ν₂ / r) * (κ * r)) = fun _ _ ↦ κ * ν₂ by
            ext _ _; field_simp [hr0]] at hkr_lin
      filter_upwards [hL₁.eq_indist, hL₂.eq_indist, hL₁.ae_integrableOn_drift,
        hL₂.ae_integrableOn_drift, hkr_lin] with ω e1 e2 i1 i2 hkr t
      dsimp only [Y, b₁, b₂]; rw [e1 t, e2 t, integral_sub (i1 t) (i2 t), hkr t]; ring
  obtain ⟨W, hW, hcW, hY_ito, hW_lin⟩ := hY_driver
  have hsig_ind := hY_ito.comp_contDiffOn_indist isOpen_univ contDiff_logisticSigmoid.contDiffOn
    (.of_forall fun _ _ ↦ trivial)
  let H_sig : ℝ≥0 → Ω → ℝ := fun s ω ↦ deriv logisticSigmoid (Y s ω) * (κ * r)
  have hH_sig_pred : IsStronglyPredictable ℱ H_sig :=
    (((contDiff_logisticSigmoid.continuous_deriv (by norm_num)).comp_stronglyMeasurable
      hY_pred).mul stronglyMeasurable_const)
  have hH_sig_bdd : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, |H_sig s ω| ≤ |κ * r| := by
    filter_upwards [hX₁_pos, hX₂_pos] with ω hp1 hp2 s
    obtain ⟨hs1, hs2⟩ := logisticSigmoid_log_sub (hp1 s) (hp2 s)
    have hden_pos := add_pos (hp1 s) (hp2 s)
    have hx1_nn : 0 ≤ x₁ s ω := (div_pos (hp1 s) hden_pos).le
    have hx2_nn : 0 ≤ x₂ s ω := (div_pos (hp2 s) hden_pos).le
    have hx1_le : x₁ s ω ≤ 1 := div_le_one_of_le₀ (by linarith [hp2 s]) hden_pos.le
    have hx2_le : x₂ s ω ≤ 1 := div_le_one_of_le₀ (by linarith [hp1 s]) hden_pos.le
    dsimp [H_sig, Y]; rw [deriv_logisticSigmoid, hs2, hs1, abs_mul,
      abs_of_nonneg (mul_nonneg hx1_nn hx2_nn)]
    exact mul_le_of_le_one_left (abs_nonneg _) (by nlinarith)
  have hsig_lin := hW_lin H_sig hH_sig_pred hH_sig_bdd
  have hx_pred : IsStronglyPredictable ℱ (fun s ω ↦ κ * x₁ s ω * x₂ s ω) :=
    (stronglyMeasurable_const.mul (hX₁.isStronglyPredictable_X.div
      (hX₁.isStronglyPredictable_X.add hX₂.isStronglyPredictable_X))).mul
      (hX₂.isStronglyPredictable_X.div
        (hX₁.isStronglyPredictable_X.add hX₂.isStronglyPredictable_X))
  have hloc_sig {B₀ : ℝ≥0 → Ω → ℝ} (hB₀ : IsFilteredPreBrownianReal ℱ B₀ P)
      (hc₀ : ∀ᵐ ω ∂P, Continuous (fun t ↦ B₀ t ω)) (ν : ℝ) (hν0 : r = 0 → ν = 0) :
      hB₀.localItoIntegral (fun s ω' ↦ (ν / r) * H_sig s ω') ≡ᵐ[P]
        hB₀.localItoIntegral (fun s ω ↦ κ * x₁ s ω * x₂ s ω * ν) := by
    have hνH : IsStronglyPredictable ℱ (fun s ω' ↦ (ν / r) * H_sig s ω') :=
      (stronglyMeasurable_const : IsStronglyPredictable ℱ (fun _ _ ↦ ν / r)).mul hH_sig_pred
    have hνH_bi : BrownianIntegrable ℱ P (fun s ω' ↦ (ν / r) * H_sig s ω') :=
      ⟨hνH, fun _ ↦ (memLp_const (|ν / r| * |κ * r|)).mono
        (hνH.mono ℱ.predictable_le_prod).aestronglyMeasurable (by
          filter_upwards [Measure.quasiMeasurePreserving_snd.ae hH_sig_bdd] with ⟨s, ω⟩ hω
          dsimp only [Function.uncurry]
          rw [Real.norm_eq_abs, Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)),
            abs_mul]
          exact mul_le_mul_of_nonneg_left (hω s) (abs_nonneg _))⟩
    refine hB₀.localItoIntegral_congr_indist hc₀ hνH_bi.locallyBrownianIntegrable
      (hx_pred.mul stronglyMeasurable_const) fun _ ↦ ?_
    filter_upwards [hX₁_pos, hX₂_pos] with ω hp1 hp2
    refine .of_forall fun s ↦ ?_
    obtain ⟨hs1, hs2⟩ := logisticSigmoid_log_sub (hp1 s) (hp2 s)
    dsimp only [H_sig, Y, x₁, x₂]; rw [deriv_logisticSigmoid, hs2, hs1]
    by_cases hr0 : r = 0
    · simp [hr0, hν0 hr0]
    · field_simp [hr0]
  have hloc1_eq := hloc_sig hB₁ hX₁.ae_continuous_W ν₁ fun hr0 ↦ by
    nlinarith [hr_sq, sq_nonneg ν₁, sq_nonneg ν₂]
  have hloc2_eq := hloc_sig hB₂ hX₂.ae_continuous_W ν₂ fun hr0 ↦ by
    nlinarith [hr_sq, sq_nonneg ν₁, sq_nonneg ν₂]
  filter_upwards [hsig_ind, hsig_lin, hloc1_eq, hloc2_eq, hX₁_pos, hX₂_pos, hb₁_eq, hb₂_eq]
    with ω hsi hsl hl1 hl2 hp1 hp2 hb1 hb2 t
  have hdrift_eq :
      ∫ s in Ioc 0 t,
        (deriv logisticSigmoid (Y s ω) * (b₁ s ω - b₂ s ω) +
          (1 / 2) * deriv (deriv logisticSigmoid) (Y s ω) * (κ * r) ^ 2) ∂nnvolume =
      ∫ s in Ioc 0 t,
        κ * x₁ s ω * x₂ s ω *
          (u₁ s ω - u₂ s ω + κ * ν₂ ^ 2 * x₂ s ω - κ * ν₁ ^ 2 * x₁ s ω) ∂nnvolume := by
    refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
    obtain ⟨hs1, hs2⟩ := logisticSigmoid_log_sub (hp1 s) (hp2 s)
    have hx_sum : x₁ s ω + x₂ s ω = 1 := by
      dsimp [x₁, x₂]; rw [← add_div, div_self (add_pos (hp1 s) (hp2 s)).ne']
    have h12 : 1 - 2 * x₁ s ω = x₂ s ω - x₁ s ω := by linarith
    dsimp only [Y, b₁, b₂]
    rw [deriv_logisticSigmoid, deriv2_logisticSigmoid, hs2, hs1, h12, hb1 s, hb2 s, mul_pow, hr_sq]
    dsimp only [x₁, x₂]; field_simp [(add_pos (hp1 s) (hp2 s)).ne']; ring
  have hsi_t := hsi t
  rw [(logisticSigmoid_log_sub (hp1 t) (hp2 t)).1, (logisticSigmoid_log_sub (hp1 0) (hp2 0)).1,
    hdrift_eq, hsl t, hl1 t, hl2 t] at hsi_t
  linarith

/-- **Vaccination payoff difference identity (`main_2.tex:172, 182`)**:
with `v(s₁, s₂) = -ω + δ x` and `v(s₂, s₁) = -I + δ (1 - x)`, the replicator drift bracket equals
`-ω + I + δ (2x - 1) + κ (σ₃² - (σ₂² + σ₃²) x)`, matching `ModelParams.sirDriftX`. -/
theorem vaccination_payoff_diff_eq (p : ModelParams) (s i x : ℝ) :
    (-p.ω + p.δ * x) - (-i + p.δ * (1 - x)) +
        p.κ * (p.σ₃ ^ 2 * (1 - x) - p.σ₂ ^ 2 * x) =
      -p.ω + i + p.δ * (2 * x - 1) + p.κ * (p.σ₃ ^ 2 - (p.σ₂ ^ 2 + p.σ₃ ^ 2) * x) ∧
    p.sirDriftX s i x =
      p.κ * x * (1 - x) *
        ((-p.ω + p.δ * x) - (-i + p.δ * (1 - x)) +
          p.κ * (p.σ₃ ^ 2 * (1 - x) - p.σ₂ ^ 2 * x)) := by
  rw [ModelParams.sirDriftX_def]
  constructor <;> ring

/-- **Cancellation of social norms under balanced perception noise (`main_2.tex:188`)**:
when `σ₂² = σ₃² = δ / κ`, the social-norm and mutation terms cancel identically. -/
theorem sirDriftX_eq_of_norm_cancellation {p : ModelParams}
    (hσ₂ : p.σ₂ ^ 2 = p.δ / p.κ) (hσ₃ : p.σ₃ ^ 2 = p.δ / p.κ) (s i x : ℝ) :
    p.δ * (2 * x - 1) + p.κ * (p.σ₃ ^ 2 - (p.σ₂ ^ 2 + p.σ₃ ^ 2) * x) = 0 ∧
    p.sirDriftX s i x = p.κ * x * (1 - x) * (-p.ω + i) := by
  have hcan : p.δ * (2 * x - 1) + p.κ * (p.σ₃ ^ 2 - (p.σ₂ ^ 2 + p.σ₃ ^ 2) * x) = 0 := by
    rw [hσ₂, hσ₃]
    field_simp [p.hκ.ne']
    ring
  refine ⟨hcan, ?_⟩
  rw [ModelParams.sirDriftX_def]
  linear_combination p.κ * x * (1 - x) * hcan

/-- **Single-Brownian stochastic replicator quotient SDE (`\eqref{stocrep22}`, `main_2.tex:168`)**:
combining `ν₁ dB₁ - ν₂ dB₂` into `√(ν₁² + ν₂²) dW` for a single continuous filtered Brownian
motion `W`, the strategy share `x₁ = X₁ / (X₁ + X₂)` satisfies
$$dx_1 = \kappa x_1 x_2 (u_1 - u_2 + \kappa \nu_2^2 x_2 - \kappa \nu_1^2 x_1)\,dt
  + \kappa x_1 x_2 \sqrt{\nu_1^2 + \nu_2^2}\,dW$$
up to `P`-indistinguishability. -/
theorem ae_replicator_quotient_single_brownian {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {B : Fin 2 → ℝ≥0 → Ω → ℝ}
    {X₁ X₂ u₁ u₂ : ℝ≥0 → Ω → ℝ} {κ ν₁ ν₂ : ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hX₁_pos : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < X₁ t ω)
    (hX₂_pos : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < X₂ t ω)
    (hX₁ : IsItoProcess ℱ (B 0) P X₁ (fun t ω ↦ κ * X₁ t ω * u₁ t ω) (fun t ω ↦ κ * ν₁ * X₁ t ω))
    (hX₂ : IsItoProcess ℱ (B 1) P X₂ (fun t ω ↦ κ * X₂ t ω * u₂ t ω) (fun t ω ↦ κ * ν₂ * X₂ t ω)) :
    let x₁ : ℝ≥0 → Ω → ℝ := fun t ω ↦ X₁ t ω / (X₁ t ω + X₂ t ω)
    let x₂ : ℝ≥0 → Ω → ℝ := fun t ω ↦ X₂ t ω / (X₁ t ω + X₂ t ω)
    ∃ (W : ℝ≥0 → Ω → ℝ) (hW : IsFilteredPreBrownianReal ℱ W P),
      (∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) ∧
      x₁ ≡ᵐ[P] fun t ω ↦
        x₁ 0 ω +
          (∫ s in Ioc 0 t,
            κ * x₁ s ω * x₂ s ω *
              (u₁ s ω - u₂ s ω + κ * ν₂ ^ 2 * x₂ s ω - κ * ν₁ ^ 2 * x₁ s ω) ∂nnvolume) +
          hW.localItoIntegral
            (fun s ω ↦ κ * x₁ s ω * x₂ s ω * Real.sqrt (ν₁ ^ 2 + ν₂ ^ 2)) t ω := by
  intro x₁ x₂
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  have hB₁ := hB.coord_isFilteredPreBrownianReal 0
  have hB₂ := hB.coord_isFilteredPreBrownianReal 1
  have hrep := ae_replicator_quotient_ito hB hX₁_pos hX₂_pos hX₁ hX₂
  let r : ℝ := Real.sqrt (ν₁ ^ 2 + ν₂ ^ 2)
  have hr_sq : r ^ 2 = ν₁ ^ 2 + ν₂ ^ 2 := Real.sq_sqrt (by positivity)
  have hx_pred : IsStronglyPredictable ℱ (fun s ω ↦ κ * x₁ s ω * x₂ s ω) :=
    (stronglyMeasurable_const.mul (hX₁.isStronglyPredictable_X.div
      (hX₁.isStronglyPredictable_X.add hX₂.isStronglyPredictable_X))).mul
      (hX₂.isStronglyPredictable_X.div
        (hX₁.isStronglyPredictable_X.add hX₂.isStronglyPredictable_X))
  have hx_bdd : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, |κ * x₁ s ω * x₂ s ω| ≤ |κ| := by
    filter_upwards [hX₁_pos, hX₂_pos] with ω hp1 hp2 s
    have hden := add_pos (hp1 s) (hp2 s)
    have h1_nn : 0 ≤ x₁ s ω := (div_pos (hp1 s) hden).le
    have h2_nn : 0 ≤ x₂ s ω := (div_pos (hp2 s) hden).le
    have h1_le : x₁ s ω ≤ 1 := div_le_one_of_le₀ (by linarith [hp2 s]) hden.le
    have h2_le : x₂ s ω ≤ 1 := div_le_one_of_le₀ (by linarith [hp1 s]) hden.le
    rw [abs_mul, abs_mul, abs_of_nonneg h1_nn, abs_of_nonneg h2_nn]
    exact (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) h1_nn) h2_le).trans
      (mul_le_of_le_one_right (abs_nonneg _) h1_le)
  by_cases hr0 : r = 0
  · have hν₁ : ν₁ = 0 := by nlinarith [hr_sq, sq_nonneg ν₁, sq_nonneg ν₂]
    have hν₂ : ν₂ = 0 := by nlinarith [hr_sq, sq_nonneg ν₁, sq_nonneg ν₂]
    have h0_pred : IsStronglyPredictable ℱ (fun _ _ ↦ (0 : ℝ)) := stronglyMeasurable_const
    have h0_loc : LocallyBrownianIntegrable ℱ P (fun _ _ ↦ (0 : ℝ)) :=
      (locallyBrownianIntegrable_const_iff (P := P) (ξ := fun _ : Ω ↦ (0 : ℝ))).mpr
        stronglyMeasurable_const
    have hx_mul (c : ℝ) : IsStronglyPredictable ℱ (fun s ω ↦ (κ * x₁ s ω * x₂ s ω) * c) :=
      hx_pred.mul_const c
    have hloc1 := hB₁.localItoIntegral_congr_indist hX₁.ae_continuous_W h0_loc (hx_mul ν₁)
      fun _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ by simp [hν₁]
    have hloc2 := hB₂.localItoIntegral_congr_indist hX₂.ae_continuous_W h0_loc (hx_mul ν₂)
      fun _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ by simp [hν₂]
    have hlocr := hB₁.localItoIntegral_congr_indist hX₁.ae_continuous_W h0_loc (hx_mul r)
      fun _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ by simp [hr0]
    refine ⟨B 0, hB₁, hX₁.ae_continuous_W, ?_⟩
    filter_upwards [hrep, hloc1, hloc2, hlocr,
      hB₂.localItoIntegral_zero_indist hX₂.ae_continuous_W] with ω hω l1 l2 lr hz2 t
    have h1 : x₁ t ω =
        x₁ 0 ω +
          (∫ s in Ioc 0 t,
            κ * x₁ s ω * x₂ s ω *
              (u₁ s ω - u₂ s ω + κ * ν₂ ^ 2 * x₂ s ω - κ * ν₁ ^ 2 * x₁ s ω) ∂nnvolume) +
          hB₁.localItoIntegral (fun s ω ↦ κ * x₁ s ω * x₂ s ω * ν₁) t ω -
        hB₂.localItoIntegral (fun s ω ↦ κ * x₁ s ω * x₂ s ω * ν₂) t ω := hω t
    have hlr : hB₁.localItoIntegral (fun _ _ ↦ (0 : ℝ)) t ω =
        hB₁.localItoIntegral (fun s ω ↦ κ * x₁ s ω * x₂ s ω * √(ν₁ ^ 2 + ν₂ ^ 2)) t ω := lr t
    have hz2t : hB₂.localItoIntegral (fun _ _ ↦ (0 : ℝ)) t ω = 0 := hz2 t
    rw [← l1 t, ← l2 t, hz2t, sub_zero, hlr] at h1
    exact h1
  · have hab : (ν₁ / r) ^ 2 + (-ν₂ / r) ^ 2 = 1 := by
      rw [div_pow, div_pow, neg_sq, ← add_div, ← hr_sq]; exact div_self (pow_ne_zero 2 hr0)
    let W : ℝ≥0 → Ω → ℝ := fun t ω ↦ (ν₁ / r) * B 0 t ω + (-ν₂ / r) * B 1 t ω
    have hW : IsFilteredPreBrownianReal ℱ W P := isFilteredPreBrownianReal_linearComb_fin2 hB hab
    have hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω) := by
      filter_upwards [hX₁.ae_continuous_W, hX₂.ae_continuous_W] with ω c1 c2
      exact (continuous_const.mul c1).add (continuous_const.mul c2)
    let H : ℝ≥0 → Ω → ℝ := fun s ω ↦ κ * x₁ s ω * x₂ s ω * r
    have hH_pred : IsStronglyPredictable ℱ H := hx_pred.mul_const r
    have hH_bi : BrownianIntegrable ℱ P H :=
      ⟨hH_pred, fun _ ↦ (memLp_const (|κ| * |r|)).mono
        (hH_pred.mono ℱ.predictable_le_prod).aestronglyMeasurable (by
          filter_upwards [Measure.quasiMeasurePreserving_snd.ae hx_bdd] with ⟨s, ω⟩ hω
          dsimp only [Function.uncurry, H]
          rw [Real.norm_eq_abs, Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)),
            abs_mul]
          exact mul_le_mul_of_nonneg_right (hω s) (abs_nonneg _))⟩
    have hlin : hW.localItoIntegral H ≡ᵐ[P] fun t ω ↦
        hB₁.localItoIntegral (fun s ω' ↦ (ν₁ / r) * H s ω') t ω -
          hB₂.localItoIntegral (fun s ω' ↦ (ν₂ / r) * H s ω') t ω := by
      filter_upwards [hW.localItoIntegral_eq_itoIntegral_indist hcW hH_bi,
        itoIntegral_linearComb_fin2_indist rfl hW hB₁ hB₂ hcW hX₁.ae_continuous_W
          hX₂.ae_continuous_W hH_bi,
        hB₁.localItoIntegral_eq_itoIntegral_indist hX₁.ae_continuous_W hH_bi,
        hB₂.localItoIntegral_eq_itoIntegral_indist hX₂.ae_continuous_W hH_bi,
        hB₁.localItoIntegral_const_mul_indist hX₁.ae_continuous_W (ν₁ / r)
          hH_bi.locallyBrownianIntegrable,
        hB₂.localItoIntegral_const_mul_indist hX₂.ae_continuous_W (ν₂ / r)
          hH_bi.locallyBrownianIntegrable] with ω eW elin e1 e2 em1 em2 t
      rw [eW t, elin t, ← e1 t, ← e2 t, ← em1 t,
        show (-ν₂ / r) * hB₂.localItoIntegral H t ω = -(ν₂ / r * hB₂.localItoIntegral H t ω) by
          ring, ← em2 t]; ring
    have h1_eq : (fun s ω' ↦ (ν₁ / r) * H s ω') = fun s ω ↦ κ * x₁ s ω * x₂ s ω * ν₁ := by
      ext s ω; dsimp only [H]; field_simp [hr0]
    have h2_eq : (fun s ω' ↦ (ν₂ / r) * H s ω') = fun s ω ↦ κ * x₁ s ω * x₂ s ω * ν₂ := by
      ext s ω; dsimp only [H]; field_simp [hr0]
    rw [h1_eq, h2_eq] at hlin
    refine ⟨W, hW, hcW, ?_⟩
    filter_upwards [hrep, hlin] with ω hω hl t
    have ht : x₁ t ω =
        x₁ 0 ω +
          (∫ s in Ioc 0 t,
            κ * x₁ s ω * x₂ s ω *
              (u₁ s ω - u₂ s ω + κ * ν₂ ^ 2 * x₂ s ω - κ * ν₁ ^ 2 * x₁ s ω) ∂nnvolume) +
          (hB₁.localItoIntegral (fun s ω ↦ κ * x₁ s ω * x₂ s ω * ν₁) t ω -
            hB₂.localItoIntegral (fun s ω ↦ κ * x₁ s ω * x₂ s ω * ν₂) t ω) := by
      rw [← add_sub_assoc]; exact hω t
    have hlt : hW.localItoIntegral (fun s ω ↦ κ * x₁ s ω * x₂ s ω * √(ν₁ ^ 2 + ν₂ ^ 2)) t ω =
        hB₁.localItoIntegral (fun s ω ↦ κ * x₁ s ω * x₂ s ω * ν₁) t ω -
          hB₂.localItoIntegral (fun s ω ↦ κ * x₁ s ω * x₂ s ω * ν₂) t ω := hl t
    rw [← hlt] at ht
    exact ht

end ReplicatorDerivation

/-! ### 2. Section 3.1: Equilibria and Existence Regions (`main_2.tex:198-240`) -/

section Equilibria

/-- Predicate asserting that `(s, i, x)` is an equilibrium of the deterministic drift vector field
of `\eqref{SIR}` (`main_2.tex:199`). -/
def IsDriftZero (p : ModelParams) (s i x : ℝ) : Prop :=
  p.sirDriftS s i x = 0 ∧ p.sirDriftI s i x = 0 ∧ p.sirDriftX s i x = 0

/-- Definitional `↔` characterization of `IsDriftZero`. -/
@[simp, grind =]
theorem isDriftZero_iff (p : ModelParams) (s i x : ℝ) :
    IsDriftZero p s i x ↔
      p.sirDriftS s i x = 0 ∧ p.sirDriftI s i x = 0 ∧ p.sirDriftX s i x = 0 :=
  Iff.rfl

/-- `E₁ = (0, 0, 1)` is a disease-free equilibrium of the drift field (`main_2.tex:203`). -/
theorem isDriftZero_equilibriumE₁ (p : ModelParams) :
    IsDriftZero p equilibriumE₁.1 equilibriumE₁.2.1 equilibriumE₁.2.2 := by
  simp [IsDriftZero, equilibriumE₁_def, ModelParams.sirDriftS_def, ModelParams.sirDriftI_def,
    ModelParams.sirDriftX_def]

/-- `E₂ = (1, 0, 0)` is a disease-free equilibrium of the drift field (`main_2.tex:208`). -/
theorem isDriftZero_equilibriumE₂ (p : ModelParams) :
    IsDriftZero p equilibriumE₂.1 equilibriumE₂.2.1 equilibriumE₂.2.2 := by
  simp [IsDriftZero, equilibriumE₂_def, ModelParams.sirDriftS_def, ModelParams.sirDriftI_def,
    ModelParams.sirDriftX_def]

/-- `E₃ = (1 - x₃, 0, x₃)` is a disease-free equilibrium of the drift field whenever the
denominator `κ σ₂² + κ σ₃² - 2 δ` is nonzero (`main_2.tex:212-216`). -/
theorem isDriftZero_equilibriumE₃ (p : ModelParams)
    (hden : p.κ * p.σ₂ ^ 2 + p.κ * p.σ₃ ^ 2 - 2 * p.δ ≠ 0) :
    IsDriftZero p (equilibriumE₃ p).1 (equilibriumE₃ p).2.1 (equilibriumE₃ p).2.2 := by
  simp only [IsDriftZero, equilibriumE₃_def, ModelParams.sirDriftS_def, ModelParams.sirDriftI_def,
    ModelParams.sirDriftX_def, mul_zero, sub_zero, sub_self, add_zero, true_and]
  have hx : (p.κ * p.σ₂ ^ 2 + p.κ * p.σ₃ ^ 2 - 2 * p.δ) * x₃ p = p.κ * p.σ₃ ^ 2 - p.δ - p.ω := by
    rw [x₃_def, mul_div_cancel₀ _ hden]
  have hbr : -p.ω + p.δ * (2 * x₃ p - 1) + p.κ * (p.σ₃ ^ 2 - (p.σ₂ ^ 2 + p.σ₃ ^ 2) * x₃ p) = 0 := by
    linear_combination -hx
  rw [hbr, mul_zero]

/-- `E₄ = (1 / R₀, (μ / (μ + γ)) (1 - 1 / R₀), 0)` is an endemic no-vaccine equilibrium of the
drift field (`main_2.tex:225`). -/
theorem isDriftZero_equilibriumE₄ (p : ModelParams) :
    IsDriftZero p (equilibriumE₄ p).1 (equilibriumE₄ p).2.1 (equilibriumE₄ p).2.2 := by
  have hβ : p.β ≠ 0 := p.hβ.ne'
  have hμγ : p.μ + p.γ ≠ 0 := (add_pos_of_pos_of_nonneg p.hμ p.hγ).ne'
  simp only [IsDriftZero, equilibriumE₄_def, ModelParams.sirDriftS_def, ModelParams.sirDriftI_def,
    ModelParams.sirDriftX_def, sub_zero, mul_zero, zero_mul, and_true, ModelParams.R₀_def]
  constructor <;> (field_simp [hβ, hμγ]; ring)

/-- `E₅ = (1 / R₀, (μ / (μ + γ)) (1 - 1 / R₀ - x₅), x₅)` is an endemic partial-vaccination
equilibrium of the drift field whenever `μ + (κ σ₂² + κ σ₃² - 2 δ)(μ + γ) ≠ 0`
(`main_2.tex:230-233`). -/
theorem isDriftZero_equilibriumE₅ (p : ModelParams)
    (hden : p.μ + (p.κ * p.σ₂ ^ 2 + p.κ * p.σ₃ ^ 2 - 2 * p.δ) * (p.μ + p.γ) ≠ 0) :
    IsDriftZero p (equilibriumE₅ p).1 (equilibriumE₅ p).2.1 (equilibriumE₅ p).2.2 := by
  have hβ : p.β ≠ 0 := p.hβ.ne'
  have hμγ : p.μ + p.γ ≠ 0 := (add_pos_of_pos_of_nonneg p.hμ p.hγ).ne'
  simp only [IsDriftZero, equilibriumE₅_def, ModelParams.sirDriftS_def, ModelParams.sirDriftI_def,
    ModelParams.sirDriftX_def]
  refine ⟨by rw [ModelParams.R₀_def]; field_simp [hβ, hμγ]; ring,
    by rw [ModelParams.R₀_def]; field_simp [hβ, hμγ]; ring, ?_⟩
  have hx : (p.μ + (p.κ * p.σ₂ ^ 2 + p.κ * p.σ₃ ^ 2 - 2 * p.δ) * (p.μ + p.γ)) * x₅ p =
      p.μ * (1 - 1 / p.R₀) + (p.κ * p.σ₃ ^ 2 - p.δ - p.ω) * (p.μ + p.γ) := by
    rw [x₅_def, mul_div_cancel₀ _ hden]
  have hmul : (p.μ + p.γ) *
      (-p.ω + (p.μ / (p.μ + p.γ)) * (1 - 1 / p.R₀ - x₅ p) +
        p.δ * (2 * x₅ p - 1) + p.κ * (p.σ₃ ^ 2 - (p.σ₂ ^ 2 + p.σ₃ ^ 2) * x₅ p)) = 0 := by
    have hdiv : (p.μ + p.γ) * ((p.μ / (p.μ + p.γ)) * (1 - 1 / p.R₀ - x₅ p)) =
        p.μ * (1 - 1 / p.R₀ - x₅ p) := by field_simp [hμγ]
    linear_combination hdiv - hx
  rw [(mul_eq_zero.mp hmul).resolve_left hμγ, mul_zero]

/-- Characterization of the `E₃` existence regions `R₃,₁ ∪ R₃,₂` (`main_2.tex:218`): for
`δ, ω ≥ 0`, `(δ, ω) ∈ region3₁ p ∪ region3₂ p` holds if and only if the denominator
`κ σ₂² + κ σ₃² - 2 δ` is nonzero and `x₃ ∈ (0, 1)`. -/
theorem x₃_mem_Ioo_iff_mem_region3 (p : ModelParams) (hδ : 0 ≤ p.δ) (hω : 0 ≤ p.ω) :
    (p.δ, p.ω) ∈ region3₁ p ∪ region3₂ p ↔
      p.κ * p.σ₂ ^ 2 + p.κ * p.σ₃ ^ 2 - 2 * p.δ ≠ 0 ∧ x₃ p ∈ Set.Ioo (0 : ℝ) 1 := by
  let N : ℝ := p.κ * p.σ₃ ^ 2 - p.δ - p.ω
  let D : ℝ := p.κ * p.σ₂ ^ 2 + p.κ * p.σ₃ ^ 2 - 2 * p.δ
  have hDN : D - N = p.ω - (p.δ - p.κ * p.σ₂ ^ 2) := by dsimp [D, N]; ring
  simp only [Set.mem_union, mem_region3₁_iff, mem_region3₂_iff, Set.mem_Ioo, x₃_def]
  change (0 ≤ p.δ ∧ 0 ≤ p.ω ∧ p.δ - p.κ * p.σ₂ ^ 2 < p.ω ∧ p.ω < p.κ * p.σ₃ ^ 2 - p.δ) ∨
      (0 ≤ p.δ ∧ 0 ≤ p.ω ∧ p.κ * p.σ₃ ^ 2 - p.δ < p.ω ∧ p.ω < p.δ - p.κ * p.σ₂ ^ 2) ↔
    D ≠ 0 ∧ 0 < N / D ∧ N / D < 1
  refine ⟨?_, ?_⟩
  · rintro (⟨_, _, h1, h2⟩ | ⟨_, _, h1, h2⟩)
    · have hD : 0 < D := by linarith
      exact ⟨hD.ne', div_pos (by linarith) hD, (div_lt_one hD).mpr (by linarith)⟩
    · have hD : D < 0 := by linarith
      exact ⟨hD.ne, div_pos_of_neg_of_neg (by linarith) hD,
        (div_lt_iff_of_neg hD).mpr (by linarith)⟩
  · rintro ⟨hD, hpos, hlt⟩
    rcases lt_or_gt_of_ne hD with hD_neg | hD_pos
    · right
      have hN : N < 0 := ((div_pos_iff.mp hpos).resolve_left fun h ↦ not_lt.mpr h.2.le hD_neg).1
      have hDN_neg : D - N < 0 := by have := (div_lt_iff_of_neg hD_neg).mp hlt; linarith
      exact ⟨hδ, hω, by linarith, by linarith⟩
    · left
      have hN : 0 < N := (div_pos_iff_of_pos_right hD_pos).mp hpos
      have hDN_pos : 0 < D - N := by have := (div_lt_one hD_pos).mp hlt; linarith
      exact ⟨hδ, hω, by linarith, by linarith⟩

/-- Whenever `(δ, ω) ∈ region3₁ p ∪ region3₂ p`, `E₃ = (1 - x₃, 0, x₃)` lies in
`invariantSimplex` (`main_2.tex:212-218`). -/
theorem equilibriumE₃_mem_invariantSimplex (p : ModelParams)
    (hreg : (p.δ, p.ω) ∈ region3₁ p ∪ region3₂ p) :
    equilibriumE₃ p ∈ invariantSimplex := by
  have hδω : 0 ≤ p.δ ∧ 0 ≤ p.ω := by rcases hreg with h | h <;> exact ⟨h.1, h.2.1⟩
  obtain ⟨_, hx0, hx1⟩ := (x₃_mem_Ioo_iff_mem_region3 p hδω.1 hδω.2).mp hreg
  simp only [equilibriumE₃_def, mem_invariantSimplex_iff]
  exact ⟨by linarith, le_rfl, by linarith, hx0.le, hx1.le⟩

/-- Whenever `1 ≤ R₀`, the endemic no-vaccine equilibrium `E₄` lies in `invariantSimplex`
(`main_2.tex:221-226`). -/
theorem equilibriumE₄_mem_invariantSimplex (p : ModelParams) (hR₀ : 1 ≤ p.R₀) :
    equilibriumE₄ p ∈ invariantSimplex := by
  have hμγ : 0 < p.μ + p.γ := add_pos_of_pos_of_nonneg p.hμ p.hγ
  have hinv_le : 1 / p.R₀ ≤ 1 := div_le_one_of_le₀ hR₀ p.R₀_pos.le
  have hfrac_le : p.μ / (p.μ + p.γ) ≤ 1 := div_le_one_of_le₀ (by linarith [p.hγ]) hμγ.le
  have hfrac_nn : 0 ≤ p.μ / (p.μ + p.γ) := div_nonneg p.hμ.le hμγ.le
  simp only [equilibriumE₄_def, mem_invariantSimplex_iff]
  refine ⟨by positivity, mul_nonneg hfrac_nn (by linarith), ?_, le_rfl, zero_le_one⟩; nlinarith

/-- Characterization of the `E₅` existence regions `R₅,₁ ∪ R₅,₂` (`main_2.tex:234-235`): for
`1 < R₀` and `δ, ω ≥ 0`, `(δ, ω) ∈ region5₁ p ∪ region5₂ p` holds if and only if the denominator
`μ + (κ σ₂² + κ σ₃² - 2 δ)(μ + γ)` is nonzero and `0 < x₅ < 1 - 1 / R₀`. -/
theorem x₅_mem_Ioo_iff_mem_region5 (p : ModelParams) (hR₀ : 1 < p.R₀)
    (hδ : 0 ≤ p.δ) (hω : 0 ≤ p.ω) :
    (p.δ, p.ω) ∈ region5₁ p ∪ region5₂ p ↔
      p.μ + (p.κ * p.σ₂ ^ 2 + p.κ * p.σ₃ ^ 2 - 2 * p.δ) * (p.μ + p.γ) ≠ 0 ∧
        0 < x₅ p ∧ x₅ p < 1 - 1 / p.R₀ := by
  have hμγ : 0 < p.μ + p.γ := add_pos_of_pos_of_nonneg p.hμ p.hγ
  have h1R : 0 < 1 - 1 / p.R₀ := by rw [sub_pos, one_div]; exact inv_lt_one_of_one_lt₀ hR₀
  let N : ℝ := p.μ * (1 - 1 / p.R₀) + (p.κ * p.σ₃ ^ 2 - p.δ - p.ω) * (p.μ + p.γ)
  let D : ℝ := p.μ + (p.κ * p.σ₂ ^ 2 + p.κ * p.σ₃ ^ 2 - 2 * p.δ) * (p.μ + p.γ)
  let L : ℝ := -p.κ * p.σ₂ ^ 2 + (1 / p.R₀) * p.κ * (p.σ₂ ^ 2 + p.σ₃ ^ 2) + p.δ * (1 - 2 / p.R₀)
  let U : ℝ := -p.δ + (p.μ / (p.μ + p.γ)) * (1 - 1 / p.R₀) + p.κ * p.σ₃ ^ 2
  have hN_eq : N = (p.μ + p.γ) * (U - p.ω) := by dsimp [N, U]; field_simp [hμγ.ne']; ring
  have hDN_eq : (1 - 1 / p.R₀) * D - N = (p.μ + p.γ) * (p.ω - L) := by dsimp [D, N, L]; ring
  simp only [Set.mem_union, mem_region5₁_iff, mem_region5₂_iff, x₅_def]
  change (0 ≤ p.δ ∧ 0 ≤ p.ω ∧ L < p.ω ∧ p.ω < U) ∨
      (0 ≤ p.δ ∧ 0 ≤ p.ω ∧ U < p.ω ∧ p.ω < L) ↔
    D ≠ 0 ∧ 0 < N / D ∧ N / D < 1 - 1 / p.R₀
  refine ⟨?_, ?_⟩
  · rintro (⟨_, _, h1, h2⟩ | ⟨_, _, h1, h2⟩)
    · have hN_pos : 0 < N := by rw [hN_eq]; exact mul_pos hμγ (sub_pos.mpr h2)
      have hDN_pos : 0 < (1 - 1 / p.R₀) * D - N := by
        rw [hDN_eq]; exact mul_pos hμγ (sub_pos.mpr h1)
      have hD_pos : 0 < D := by nlinarith
      exact ⟨hD_pos.ne', div_pos hN_pos hD_pos, (div_lt_iff₀ hD_pos).mpr (by linarith)⟩
    · have hN_neg : N < 0 := by rw [hN_eq]; exact mul_neg_of_pos_of_neg hμγ (sub_neg.mpr h1)
      have hDN_neg : (1 - 1 / p.R₀) * D - N < 0 := by
        rw [hDN_eq]; exact mul_neg_of_pos_of_neg hμγ (sub_neg.mpr h2)
      have hD_neg : D < 0 := by nlinarith
      exact ⟨hD_neg.ne, div_pos_of_neg_of_neg hN_neg hD_neg,
        (div_lt_iff_of_neg hD_neg).mpr (by linarith)⟩
  · rintro ⟨hD, hpos, hlt⟩
    rcases lt_or_gt_of_ne hD with hD_neg | hD_pos
    · right
      have hN_neg : N < 0 := ((div_pos_iff.mp hpos).resolve_left fun h ↦ not_lt.mpr h.2.le hD_neg).1
      have hDN_neg : (1 - 1 / p.R₀) * D - N < 0 := by
        have := (div_lt_iff_of_neg hD_neg).mp hlt; linarith
      rw [hN_eq] at hN_neg; rw [hDN_eq] at hDN_neg
      exact ⟨hδ, hω,
        sub_neg.mp (((mul_neg_iff.mp hN_neg).resolve_right fun h ↦ not_lt.mpr h.1.le hμγ).2),
        sub_neg.mp (((mul_neg_iff.mp hDN_neg).resolve_right fun h ↦ not_lt.mpr h.1.le hμγ).2)⟩
    · left
      have hN_pos : 0 < N := (div_pos_iff_of_pos_right hD_pos).mp hpos
      have hDN_pos : 0 < (1 - 1 / p.R₀) * D - N := by have := (div_lt_iff₀ hD_pos).mp hlt; linarith
      rw [hN_eq] at hN_pos; rw [hDN_eq] at hDN_pos
      exact ⟨hδ, hω, sub_pos.mp ((pos_iff_pos_of_mul_pos hDN_pos).mp hμγ),
        sub_pos.mp ((pos_iff_pos_of_mul_pos hN_pos).mp hμγ)⟩

/-- Whenever `1 < R₀` and `(δ, ω) ∈ region5₁ p ∪ region5₂ p`, the endemic partial-vaccination
equilibrium `E₅` lies in `interiorSimplex` (`main_2.tex:228-235`). -/
theorem equilibriumE₅_mem_interiorSimplex (p : ModelParams) (hR₀ : 1 < p.R₀)
    (hreg : (p.δ, p.ω) ∈ region5₁ p ∪ region5₂ p) :
    equilibriumE₅ p ∈ interiorSimplex := by
  have hδω : 0 ≤ p.δ ∧ 0 ≤ p.ω := by rcases hreg with h | h <;> exact ⟨h.1, h.2.1⟩
  obtain ⟨_, hx0, hx1⟩ := (x₅_mem_Ioo_iff_mem_region5 p hR₀ hδω.1 hδω.2).mp hreg
  have hμγ : 0 < p.μ + p.γ := add_pos_of_pos_of_nonneg p.hμ p.hγ
  have hfrac_le : p.μ / (p.μ + p.γ) ≤ 1 := div_le_one_of_le₀ (by linarith [p.hγ]) hμγ.le
  have hi_pos : 0 < (p.μ / (p.μ + p.γ)) * (1 - 1 / p.R₀ - x₅ p) :=
    mul_pos (div_pos p.hμ hμγ) (sub_pos.mpr hx1)
  have hx_lt_one : x₅ p < 1 := by have : 0 < 1 / p.R₀ := one_div_pos.mpr p.R₀_pos; linarith
  simp only [equilibriumE₅_def, mem_interiorSimplex_iff, mem_invariantSimplex_iff]
  refine ⟨⟨by positivity, hi_pos.le, ?_, hx0.le, hx_lt_one.le⟩, hi_pos, hx0, hx_lt_one⟩; nlinarith

/-- Intersection point of the two boundary lines of `R₃,₁` and `R₃,₂` (`main_2.tex:219`). -/
theorem region3_boundary_intersection (p : ModelParams) :
    let δ₀ : ℝ := (p.κ / 2) * (p.σ₂ ^ 2 + p.σ₃ ^ 2);
    let ω₀ : ℝ := (p.κ / 2) * (p.σ₃ ^ 2 - p.σ₂ ^ 2);
    δ₀ - p.κ * p.σ₂ ^ 2 = ω₀ ∧ p.κ * p.σ₃ ^ 2 - δ₀ = ω₀ := by
  dsimp only; constructor <;> ring

/-- Intersection point of the two boundary lines of `R₅,₁` and `R₅,₂` (`main_2.tex:236`). -/
theorem region5_boundary_intersection (p : ModelParams) :
    let δ₀ : ℝ := (1 / 2) * (p.μ / (p.μ + p.γ)) + (p.κ / 2) * (p.σ₂ ^ 2 + p.σ₃ ^ 2);
    let ω₀ : ℝ := (1 / 2) * (p.μ / (p.μ + p.γ)) * (1 - 2 / p.R₀) +
      (p.κ / 2) * (p.σ₃ ^ 2 - p.σ₂ ^ 2);
    -p.κ * p.σ₂ ^ 2 + (1 / p.R₀) * p.κ * (p.σ₂ ^ 2 + p.σ₃ ^ 2) + δ₀ * (1 - 2 / p.R₀) = ω₀ ∧
      -δ₀ + (p.μ / (p.μ + p.γ)) * (1 - 1 / p.R₀) + p.κ * p.σ₃ ^ 2 = ω₀ := by
  dsimp only; constructor <;> ring

/-- Deterministic specialization of `x₅` (`main_2.tex:570`) when `σ₂ = σ₃ = 0`. -/
theorem x₅_deterministic_eq (p : ModelParams) (hσ₂ : p.σ₂ = 0) (hσ₃ : p.σ₃ = 0) :
    x₅ p = (p.μ * (1 - 1 / p.R₀) - (p.δ + p.ω) * (p.μ + p.γ)) /
      (p.μ - 2 * p.δ * (p.μ + p.γ)) := by
  rw [x₅_def, hσ₂, hσ₃]
  ring_nf

/-- Deterministic specialization of the stability/existence region `R₅,₁` (`\eqref{new_ineq}`,
`main_2.tex:573`) when `σ₂ = σ₃ = 0`. -/
theorem mem_region5₁_deterministic_iff (p : ModelParams) (hσ₂ : p.σ₂ = 0) (hσ₃ : p.σ₃ = 0) :
    (p.δ, p.ω) ∈ region5₁ p ↔ 0 ≤ p.δ ∧ 0 ≤ p.ω ∧
      p.δ * (1 - 2 / p.R₀) < p.ω ∧
      p.ω < -p.δ + (p.μ / (p.μ + p.γ)) * (1 - 1 / p.R₀) := by
  rw [mem_region5₁_iff, hσ₂, hσ₃]
  ring_nf

end Equilibria

end Papers.arxiv_2411_05369

end
end
