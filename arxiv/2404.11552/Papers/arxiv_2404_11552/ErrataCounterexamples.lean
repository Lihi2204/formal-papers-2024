module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anuj Abhishek, Thilo Strauss, Taufiquar
   Khan, "Simultaneous Estimation of Piecewise Constant Coefficients in Elliptic PDEs via
   Bayesian Level-Set Methods", arXiv:2404.11552 (v2), https://arxiv.org/abs/2404.11552.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Papers.arxiv_2404_11552.ForwardPotential
public import Papers.arxiv_2404_11552.GaussianLevelSet

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import TauCeti.Analysis.Calculus.FDeriv.Norm
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Sobolev.W1p.Basic
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Analysis.Sobolev.LipschitzDomain.Trace.Frontier

/-!
# Formalization Notes Counterexamples for `arXiv:2404.11552v2`

Formal counterexamples on `unitDiscElectrodeDomain` and `affineFieldGaussianPrior` proving two
statement discrepancies in the compiled preprint (`interacttfssample.tex`):

1. **Eq. (5.4) (`interacttfssample.tex:330`)**: writes $Z(y) = \int \exp(+\Phi(u_1, u_2; y))\,
   \mu^0(du_1, du_2)$ instead of $\exp(-\Phi)$, contradicting Eq. (5.8), line 408, and
   $Z(y) \le 1$ at line 409 (`erratum_eq_5_4_sign_counterexample` gives
   `1 < unrepairedPartitionZ ... y`).
2. **Definition 3.3 & Theorem 3.4 (`interacttfssample.tex:244-251, 258-260`)**: Definition 3.3
   imposes only function-dependent bounds $0 < c_m < f(x) < c_M$, while Theorem 3.4 asserts
   convergence in measure in $\mathcal{A}(\Omega)$ implies $\|\mathcal{M}(a_n, b_n) -
   \mathcal{M}(a, b)\|_* \to 0$ and $\|\Pi(\mathcal{M}(a_n, b_n)) - \Pi(\mathcal{M}(a, b))\|
   \to 0$ without a uniform lower bound $m > 0$ (`erratum_thm_3_6_counterexample` constructs
   `(counterDiffSeq n, bSeq n) → (aLim, bLim)` in measure with voltage blow-up).

All proofs use strictly standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.«arxiv-2404.11552».unrepairedPartitionZ`,
  `Papers.«arxiv-2404.11552».erratum_eq_5_4_sign_counterexample`: Eq. (5.4) sign counterexample.
* `Papers.«arxiv-2404.11552».counterDelta`, `Papers.«arxiv-2404.11552».counterQ`,
  `Papers.«arxiv-2404.11552».counterDiffSeq`,
  `Papers.«arxiv-2404.11552».erratum_thm_3_6_counterexample`: Theorem 3.4 blow-up counterexample.

## Source correspondence

* `interacttfssample.tex`: Eq. `(5.4)` (line 330) vs. Eq. `(5.8)`
  and lines 408–409; Definition 3.3 (lines 244–251) and Theorem 3.4
  (lines 258–260).
-/

public section

namespace Papers.arxiv_2404_11552

open Filter MeasureTheory ProbabilityTheory Set TauCeti TopologicalSpace
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal Topology

noncomputable section

section ErratumOneSignError

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E]

/-- Unrepaired Eq. (5.4) normalizing constant
$Z_{\mathrm{unrep}}(y) = \int \exp(+\Phi(u_1, u_2; y))\,\mu^0(du_1, du_2)$ with the literal
plus sign from `interacttfssample.tex:330`. -/
def unrepairedPartitionZ {L J M₁ M₂ : ℕ} (D : ElectrodeDomain E L)
    (S₁ : LevelSetSpec M₁) (S₂ : LevelSetSpec M₂)
    (bgVal₁ bgVal₂ : ℝ) (hbg₁ : 0 < bgVal₁) (hbg₂ : 0 < bgVal₂)
    (F : Fin J → EuclideanSpace ℝ (Fin L))
    (Γ₀ : Matrix (Fin L) (Fin L) ℝ) (hΓ₀ : Γ₀.PosDef)
    [MeasurableSpace (C(closure D.omega.carrier, ℝ))]
    (μ₀ : Measure (C(closure D.omega.carrier, ℝ) × C(closure D.omega.carrier, ℝ)))
    (y : EuclideanSpace ℝ (Fin L × Fin J)) : ℝ :=
  ∫ p, Real.exp (potentialPhi D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F Γ₀ hΓ₀ y p) ∂μ₀

/-- Unfolding equation for `unrepairedPartitionZ`. -/
theorem unrepairedPartitionZ_def {L J M₁ M₂ : ℕ} (D : ElectrodeDomain E L)
    (S₁ : LevelSetSpec M₁) (S₂ : LevelSetSpec M₂)
    (bgVal₁ bgVal₂ : ℝ) (hbg₁ : 0 < bgVal₁) (hbg₂ : 0 < bgVal₂)
    (F : Fin J → EuclideanSpace ℝ (Fin L))
    (Γ₀ : Matrix (Fin L) (Fin L) ℝ) (hΓ₀ : Γ₀.PosDef)
    [MeasurableSpace (C(closure D.omega.carrier, ℝ))]
    (μ₀ : Measure (C(closure D.omega.carrier, ℝ) × C(closure D.omega.carrier, ℝ)))
    (y : EuclideanSpace ℝ (Fin L × Fin J)) :
    unrepairedPartitionZ D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F Γ₀ hΓ₀ μ₀ y =
      ∫ p, Real.exp (potentialPhi D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F Γ₀ hΓ₀ y p) ∂μ₀ := by
  rfl

/-- **Discrepancy 1 counterexample (Eq. (5.4), `interacttfssample.tex:330`)**: on
`unitDiscElectrodeDomain` with `affineFieldGaussianPrior` and non-trivial `LevelSetSpec 1`
parameters, constructing `y` with `gammaNorm Γ₀ hΓ₀ y = levelSetForwardBound ... + 1` gives
`1 / 2 ≤ potentialPhi ... y p` everywhere, `Integrable (exp ∘ Φ)` under the joint prior, and
`exp (1 / 2) ≤ unrepairedPartitionZ ... y` (`1 < unrepairedPartitionZ ... y`), refuting the
bound `Z(y) ≤ 1` at line 409. -/
theorem erratum_eq_5_4_sign_counterexample :
    let _ : MeasurableSpace (C(closure unitDiscElectrodeDomain.omega.carrier, ℝ)) := borel _
    let D := unitDiscElectrodeDomain
    let μ := affineFieldGaussianPrior D
    let μ₀ := jointPrior μ μ
    let Γ₀ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let hΓ₀ : Γ₀.PosDef := Matrix.PosDef.one
    let F : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![1, -1]
    let hbg₁ : (0 : ℝ) < 1 := zero_lt_one
    let hbg₂ : (0 : ℝ) < 0.1 := by norm_num
    ∃ (S₁ S₂ : LevelSetSpec 1) (y : EuclideanSpace ℝ (Fin 2 × Fin 1)),
      S₁.values 0 ≠ 1 ∧ S₂.values 0 ≠ 0.1 ∧
      gammaNorm Γ₀ hΓ₀ y =
        levelSetForwardBound D S₁ S₂ 1 0.1 hbg₁ hbg₂ F Γ₀ hΓ₀ + 1 ∧
      (∀ p, (1 / 2 : ℝ) ≤ potentialPhi D S₁ S₂ 1 0.1 hbg₁ hbg₂ F Γ₀ hΓ₀ y p) ∧
      Integrable (fun p ↦ Real.exp (potentialPhi D S₁ S₂ 1 0.1 hbg₁ hbg₂ F Γ₀ hΓ₀ y p)) μ₀ ∧
      Real.exp (1 / 2) ≤ unrepairedPartitionZ D S₁ S₂ 1 0.1 hbg₁ hbg₂ F Γ₀ hΓ₀ μ₀ y ∧
      1 < unrepairedPartitionZ D S₁ S₂ 1 0.1 hbg₁ hbg₂ F Γ₀ hΓ₀ μ₀ y := by
  intro _ D μ μ₀ Γ₀ hΓ₀ F hbg₁ hbg₂
  let _ : BorelSpace (C(closure unitDiscElectrodeDomain.omega.carrier, ℝ)) := ⟨rfl⟩
  have hthr : StrictMono (![0, 1] : Fin 2 → ℝ) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all
  let S₁ : LevelSetSpec 1 := ⟨![0, 1], hthr, ![5], fun i ↦ by fin_cases i; norm_num⟩
  let S₂ : LevelSetSpec 1 := ⟨![0, 1], hthr, ![0.5], fun i ↦ by fin_cases i; norm_num⟩
  let C_tilde := levelSetForwardBound D S₁ S₂ 1 0.1 hbg₁ hbg₂ F Γ₀ hΓ₀
  have hC_nn : 0 ≤ C_tilde := levelSetForwardBound_nonneg D S₁ S₂ 1 0.1 hbg₁ hbg₂ F Γ₀ hΓ₀
  let e₀ : EuclideanSpace ℝ (Fin 2 × Fin 1) :=
    WithLp.toLp 2 fun i ↦ if i = (0, 0) then (1 : ℝ) else 0
  have he₀_pos : 0 < gammaNorm Γ₀ hΓ₀ e₀ := by
    obtain ⟨c_lo, _, hc_lo, _, hgam⟩ := gammaNorm_equiv (L := 2) (J := 1) Γ₀ hΓ₀
    have hne : e₀ ≠ 0 := fun h0 ↦ by simpa [e₀] using congrArg (fun v ↦ v (0, 0)) h0
    exact lt_of_lt_of_le (mul_pos hc_lo (norm_pos_iff.mpr hne)) (hgam e₀).1
  let y : EuclideanSpace ℝ (Fin 2 × Fin 1) := ((C_tilde + 1) / gammaNorm Γ₀ hΓ₀ e₀) • e₀
  have hy_norm : gammaNorm Γ₀ hΓ₀ y = C_tilde + 1 := by
    dsimp [y]
    rw [gammaNorm_def, map_smul, norm_smul, Real.norm_eq_abs,
      abs_of_pos (div_pos (by linarith) he₀_pos), ← gammaNorm_def Γ₀ hΓ₀,
      div_mul_cancel₀ _ he₀_pos.ne']
  let Φ := potentialPhi D S₁ S₂ 1 0.1 hbg₁ hbg₂ F Γ₀ hΓ₀ y
  have hphi_ge : ∀ p, (1 / 2 : ℝ) ≤ Φ p := fun p ↦ by
    let Gp := levelSetForwardMapG D S₁ S₂ 1 0.1 hbg₁ hbg₂ F p
    have hGp : gammaNorm Γ₀ hΓ₀ Gp ≤ C_tilde :=
      gammaNorm_levelSetForwardMapG_le_bound D S₁ S₂ 1 0.1 hbg₁ hbg₂ F Γ₀ hΓ₀ p
    have htri : gammaNorm Γ₀ hΓ₀ y ≤ gammaNorm Γ₀ hΓ₀ (y - Gp) + gammaNorm Γ₀ hΓ₀ Gp := by
      simpa [sub_add_cancel] using gammaNorm_add_le Γ₀ hΓ₀ (y - Gp) Gp
    have hsq : 1 ≤ gammaNorm Γ₀ hΓ₀ (y - Gp) ^ 2 := by
      have := gammaNorm_nonneg Γ₀ hΓ₀ (y - Gp); nlinarith
    dsimp only [Φ, Gp] at hsq ⊢; rw [potentialPhi_def]; linarith
  have h_ae_cont : ∀ᵐ p ∂μ₀, ContinuousAt Φ p := by
    have : CompactSpace (closure D.omega.carrier) :=
      isCompact_iff_compactSpace.mp D.isBounded.isCompact_closure
    have hnondeg : ∀ᵐ x ∂volume.restrict D.omega.carrier, ∀ hx : x ∈ D.omega.carrier,
        Var[ContinuousMap.evalCLM ℝ (M := ℝ)
          (⟨x, subset_closure hx⟩ : closure D.omega.carrier); μ] ≠ 0 :=
      ae_of_all _ fun x hx ↦
        variance_evalCLM_affineFieldGaussianPrior_ne_zero D ⟨x, subset_closure hx⟩
    filter_upwards [lemma_5_1_part2 D S₁ S₂ 1 0.1 hbg₁ hbg₂ F Γ₀ hΓ₀ μ μ
      (ae_levelSetThresholdSet_null_of_isGaussian D S₁ μ hnondeg)
      (ae_levelSetThresholdSet_null_of_isGaussian D S₂ μ hnondeg)] with p hp using hp.2 y
  have h_int : Integrable (fun p ↦ Real.exp (Φ p)) μ₀ := by
    have : CompactSpace (closure D.omega.carrier) :=
      isCompact_iff_compactSpace.mp D.isBounded.isCompact_closure
    have hΦ_meas : AEStronglyMeasurable Φ μ₀ := by
      have hm : AEStronglyMeasurable Φ (μ₀.restrict {p | ContinuousAt Φ p}) :=
        ContinuousOn.aestronglyMeasurable (fun _ hp ↦ hp.continuousWithinAt)
          (measurableSet_of_continuousAt Φ)
      rwa [Measure.restrict_eq_self_of_ae_mem h_ae_cont] at hm
    refine Integrable.of_bound (Real.continuous_exp.comp_aestronglyMeasurable hΦ_meas)
      (Real.exp (C_tilde ^ 2 + (C_tilde + 1) ^ 2 + 1)) (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_exp.mpr
      (potentialPhi_le_bound D S₁ S₂ 1 0.1 hbg₁ hbg₂ F Γ₀ hΓ₀ (ρ := C_tilde + 1) hy_norm.le p)
  have hZ_ge : Real.exp (1 / 2) ≤ unrepairedPartitionZ D S₁ S₂ 1 0.1 hbg₁ hbg₂ F Γ₀ hΓ₀ μ₀ y := by
    rw [unrepairedPartitionZ_def]
    simpa using integral_mono (integrable_const (Real.exp (1 / 2))) h_int
      fun p ↦ Real.exp_le_exp.mpr (hphi_ge p)
  exact ⟨S₁, S₂, y, by norm_num [S₁], by norm_num [S₂], hy_norm, hphi_ge, h_int, hZ_ge,
    lt_of_lt_of_le (Real.one_lt_exp_iff.mpr (by norm_num)) hZ_ge⟩

end ErratumOneSignError

section ErratumTwoTheorem36

/-- Flux pattern $F = (-1, -1)$ on `unitDiscElectrodeDomain` (`L = 2`), so
`fluxFunctional unitDiscElectrodeDomain counterFlux z = z.ofLp.2 0 + z.ofLp.2 1`. -/
def counterFlux : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, -1]

/-- Unfolding equation for `counterFlux`. -/
theorem counterFlux_def : counterFlux = WithLp.toLp 2 ![-1, -1] := by rfl

/-- Boundary layer width $\delta_n = (n + 4)^{-1}$. -/
def counterDelta (n : ℕ) : ℝ := (1 : ℝ) / ((n : ℝ) + 4)

/-- Unfolding equation for `counterDelta`. -/
theorem counterDelta_def (n : ℕ) : counterDelta n = (1 : ℝ) / ((n : ℝ) + 4) := by rfl

/-- Cutoff squared radius $q_n = 1 - \delta_n$. -/
def counterQ (n : ℕ) : ℝ := 1 - counterDelta n

/-- Unfolding equation for `counterQ`. -/
theorem counterQ_def (n : ℕ) : counterQ n = 1 - counterDelta n := by rfl

/-- Piecewise-constant diffusivity $a_n(x) = 1$ on $\{‖x‖^2 < q_n\}$ and $\delta_n^3$ on the
outer annulus $\{‖x‖^2 \ge q_n\}$. -/
def counterDiffSeq (n : ℕ) (x : Amb ℝ) : ℝ :=
  if ‖x‖ ^ 2 < counterQ n then (1 : ℝ) else counterDelta n ^ 3

/-- Unfolding equation for `counterDiffSeq`. -/
theorem counterDiffSeq_def (n : ℕ) (x : Amb ℝ) :
    counterDiffSeq n x = if ‖x‖ ^ 2 < counterQ n then (1 : ℝ) else counterDelta n ^ 3 := by rfl

/-- Limit diffusivity $a(x) = 1$. -/
def aLim : Amb ℝ → ℝ := fun _ ↦ (1 : ℝ)

/-- Unfolding equation for `aLim`. -/
theorem aLim_def : aLim = fun _ : Amb ℝ ↦ (1 : ℝ) := by rfl

/-- Limit absorption coefficient $b(x) = 1$. -/
def bLim : Amb ℝ → ℝ := fun _ ↦ (1 : ℝ)

/-- Unfolding equation for `bLim`. -/
theorem bLim_def : bLim = fun _ : Amb ℝ ↦ (1 : ℝ) := by rfl

/-- Constant absorption sequence $b_n(x) = 1$. -/
def bSeq : ℕ → Amb ℝ → ℝ := fun _ _ ↦ (1 : ℝ)

/-- Unfolding equation for `bSeq`. -/
theorem bSeq_def : bSeq = fun (_ : ℕ) (_ : Amb ℝ) ↦ (1 : ℝ) := by rfl

private lemma unitDiscElectrodeDomain_omega_carrier :
    unitDiscElectrodeDomain.omega.carrier = Metric.ball (0 : Amb ℝ) 1 := by
  rw [unitDiscElectrodeDomain_omega, Opens.carrier_eq_coe, coe_unitDisc]

private lemma isFiniteMeasure_unitDisc :
    IsFiniteMeasure (volume.restrict unitDiscElectrodeDomain.omega.carrier) :=
  ⟨by rw [Measure.restrict_apply_univ, Opens.carrier_eq_coe]
      exact unitDiscElectrodeDomain.isBounded.measure_lt_top⟩

private lemma counterDelta_pos (n : ℕ) : 0 < counterDelta n := by
  rw [counterDelta_def]; positivity

private lemma counterDelta_le_quarter (n : ℕ) : counterDelta n ≤ 1 / 4 := by
  rw [counterDelta_def, div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]

private lemma counterQ_bounds (n : ℕ) : 3 / 4 ≤ counterQ n ∧ counterQ n < 1 := by
  rw [counterQ_def]
  exact ⟨by linarith [counterDelta_le_quarter n], by linarith [counterDelta_pos n]⟩

private lemma tendsto_counterDelta : Tendsto counterDelta atTop (𝓝 0) := by
  rw [show counterDelta = fun n : ℕ ↦ ((n : ℝ) + 4)⁻¹ from
    funext fun n ↦ by rw [counterDelta_def, one_div]]
  exact ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add
    (tendsto_const_nhds (x := (4 : ℝ)))).inv_tendsto_atTop

private lemma tendsto_counterQ : Tendsto counterQ atTop (𝓝 1) := by
  rw [show counterQ = fun n ↦ 1 - counterDelta n from funext counterQ_def]
  simpa using tendsto_const_nhds.sub tendsto_counterDelta

/-- Measurability of `counterDiffSeq n` on `unitDisc`. -/
theorem aestronglyMeasurable_counterDiffSeq (n : ℕ) :
    AEStronglyMeasurable (counterDiffSeq n) (volume.restrict unitDiscElectrodeDomain.omega) := by
  rw [show counterDiffSeq n = fun x ↦
      if ‖x‖ ^ 2 < counterQ n then (1 : ℝ) else counterDelta n ^ 3 from
    funext (counterDiffSeq_def n)]
  exact (Measurable.ite (isOpen_Iio.preimage (continuous_norm.pow 2)).measurableSet
    measurable_const measurable_const).aestronglyMeasurable

/-- Strict positivity of the lower bound `counterDelta n ^ 3`. -/
theorem counterDelta_pow_three_pos (n : ℕ) : 0 < counterDelta n ^ 3 :=
  pow_pos (counterDelta_pos n) 3

/-- Almost-everywhere lower bound `counterDelta n ^ 3 ≤ counterDiffSeq n x`. -/
theorem ae_le_counterDiffSeq (n : ℕ) :
    ∀ᵐ x ∂volume.restrict unitDiscElectrodeDomain.omega,
      counterDelta n ^ 3 ≤ counterDiffSeq n x :=
  ae_of_all _ fun x ↦ by
    rw [counterDiffSeq_def]; split_ifs
    exacts [pow_le_one₀ (counterDelta_pos n).le (by linarith [counterDelta_le_quarter n]), le_rfl]

/-- Almost-everywhere upper bound `|counterDiffSeq n x| ≤ 1`. -/
theorem ae_abs_counterDiffSeq_le_one (n : ℕ) :
    ∀ᵐ x ∂volume.restrict unitDiscElectrodeDomain.omega, |counterDiffSeq n x| ≤ 1 :=
  ae_of_all _ fun x ↦ by
    rw [counterDiffSeq_def]; split_ifs
    · norm_num
    · rw [abs_of_pos (counterDelta_pow_three_pos n)]
      exact pow_le_one₀ (counterDelta_pos n).le (by linarith [counterDelta_le_quarter n])

/-- Measurability of `aLim` on `unitDisc`. -/
theorem aestronglyMeasurable_aLim :
    AEStronglyMeasurable aLim (volume.restrict unitDiscElectrodeDomain.omega) := by
  rw [aLim_def]; exact aestronglyMeasurable_const

/-- Measurability of `bLim` on `unitDisc`. -/
theorem aestronglyMeasurable_bLim :
    AEStronglyMeasurable bLim (volume.restrict unitDiscElectrodeDomain.omega) := by
  rw [bLim_def]; exact aestronglyMeasurable_const

/-- Measurability of `bSeq n` on `unitDisc`. -/
theorem aestronglyMeasurable_bSeq (n : ℕ) :
    AEStronglyMeasurable (bSeq n) (volume.restrict unitDiscElectrodeDomain.omega) := by
  rw [bSeq_def]; exact aestronglyMeasurable_const

/-- Lower bound `1 ≤ aLim x` on `unitDisc`. -/
theorem ae_one_le_aLim :
    ∀ᵐ x ∂volume.restrict unitDiscElectrodeDomain.omega, (1 : ℝ) ≤ aLim x :=
  ae_of_all _ fun _ ↦ by rw [aLim_def]

/-- Lower bound `1 ≤ bLim x` on `unitDisc`. -/
theorem ae_one_le_bLim :
    ∀ᵐ x ∂volume.restrict unitDiscElectrodeDomain.omega, (1 : ℝ) ≤ bLim x :=
  ae_of_all _ fun _ ↦ by rw [bLim_def]

/-- Lower bound `counterDelta n ^ 3 ≤ bSeq n x` on `unitDisc`. -/
theorem ae_delta_le_bSeq (n : ℕ) :
    ∀ᵐ x ∂volume.restrict unitDiscElectrodeDomain.omega, counterDelta n ^ 3 ≤ bSeq n x :=
  ae_of_all _ fun _ ↦ by
    rw [bSeq_def]
    exact pow_le_one₀ (counterDelta_pos n).le (by linarith [counterDelta_le_quarter n])

/-- Upper bound `|aLim x| ≤ 1` on `unitDisc`. -/
theorem ae_abs_aLim_le_one :
    ∀ᵐ x ∂volume.restrict unitDiscElectrodeDomain.omega, |aLim x| ≤ (1 : ℝ) :=
  ae_of_all _ fun _ ↦ by rw [aLim_def]; norm_num

/-- Upper bound `|bLim x| ≤ 1` on `unitDisc`. -/
theorem ae_abs_bLim_le_one :
    ∀ᵐ x ∂volume.restrict unitDiscElectrodeDomain.omega, |bLim x| ≤ (1 : ℝ) :=
  ae_of_all _ fun _ ↦ by rw [bLim_def]; norm_num

/-- Upper bound `|bSeq n x| ≤ 1` on `unitDisc`. -/
theorem ae_abs_bSeq_le_one (n : ℕ) :
    ∀ᵐ x ∂volume.restrict unitDiscElectrodeDomain.omega, |bSeq n x| ≤ (1 : ℝ) :=
  ae_of_all _ fun _ ↦ by rw [bSeq_def]; norm_num

/-- Every `counterDiffSeq n` belongs to the admissible parameter space $\mathcal{A}(\Omega)$
of Definition 3.3. -/
theorem isAdmissibleParameter_counterDiffSeq (n : ℕ) :
    IsAdmissibleParameter unitDiscElectrodeDomain (counterDiffSeq n) where
  measurable := aestronglyMeasurable_counterDiffSeq n
  piecewise_const_partition := by
    let p0 : Opens (Amb ℝ) := unitDiscElectrodeDomain.omega ⊓
      ⟨_, (isOpen_Iio (a := counterQ n)).preimage (continuous_norm.pow 2)⟩
    let p1 : Opens (Amb ℝ) := unitDiscElectrodeDomain.omega ⊓
      ⟨_, (isOpen_Ioi (a := counterQ n)).preimage (continuous_norm.pow 2)⟩
    refine ⟨2, ![p0, p1], fun i ↦ by fin_cases i <;> exact fun _ hx ↦ hx.1, ?_, ?_, ?_⟩
    · intro i j hij; rw [Set.disjoint_left]; intro x hxi hxj
      fin_cases i <;> fin_cases j <;> simp_all [p0, p1] <;> linarith
    · apply Subset.antisymm
      · change closure (unitDiscElectrodeDomain.omega : Set (Amb ℝ)) ⊆ _
        rw [unitDiscElectrodeDomain_omega, closure_unitDisc]; intro x hx
        rw [Metric.mem_closedBall, dist_zero_right] at hx
        let t : ℕ → ℝ := fun k ↦ 1 - 1 / ((k : ℝ) + 2)
        have ht1 : Tendsto t atTop (𝓝 1) := by
          simpa [t, one_div] using (tendsto_const_nhds (x := (1 : ℝ))).sub
            ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add
              (tendsto_const_nhds (x := (2 : ℝ)))).inv_tendsto_atTop
        have ht_tend : Tendsto (fun k ↦ t k • x) atTop (𝓝 x) := by
          simpa using ht1.smul (tendsto_const_nhds (x := x))
        have hrad : ∀ k, 0 < t k ∧ t k < 1 ∧ t k • x ∈ unitDiscElectrodeDomain.omega.carrier :=
          fun k ↦ by
            have h12 : (1 : ℝ) / ((k : ℝ) + 2) ≤ 1 / 2 :=
              div_le_div_of_nonneg_left zero_le_one (by positivity)
                (by linarith [show (0 : ℝ) ≤ k from Nat.cast_nonneg k])
            have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
            refine ⟨by dsimp [t]; linarith, by dsimp [t]; linarith, ?_⟩
            rw [unitDiscElectrodeDomain_omega_carrier, Metric.mem_ball, dist_zero_right,
              norm_smul, Real.norm_of_nonneg (by dsimp [t]; linarith)]
            nlinarith [norm_nonneg x]
        rcases le_or_gt (‖x‖ ^ 2) (counterQ n) with hle | hgt
        · refine mem_iUnion.mpr ⟨0, mem_closure_of_tendsto ht_tend (Eventually.of_forall fun k ↦
            ⟨(hrad k).2.2, ?_⟩)⟩
          obtain ⟨hk_pos, hk_lt, _⟩ := hrad k
          change ‖t k • x‖ ^ 2 < counterQ n
          rw [norm_smul, Real.norm_of_nonneg hk_pos.le, mul_pow]
          have hsq : t k ^ 2 < 1 := by nlinarith
          have hq_pos : 0 < counterQ n := by linarith [(counterQ_bounds n).1]
          nlinarith [sq_nonneg ‖x‖]
        · refine mem_iUnion.mpr ⟨1, mem_closure_of_tendsto ht_tend ?_⟩
          filter_upwards [(ht_tend.norm.pow 2).eventually (lt_mem_nhds hgt)] with k hkq
          exact ⟨(hrad k).2.2, hkq⟩
      · exact iUnion_subset fun i ↦ by fin_cases i <;> exact closure_mono fun _ hx ↦ hx.1
    · intro i; fin_cases i
      · exact ⟨1, fun x hx ↦ by
          rw [counterDiffSeq_def,
            ite_eq_left_iff.mpr fun h ↦ absurd (show ‖x‖ ^ 2 < counterQ n from hx.2) h]⟩
      · exact ⟨counterDelta n ^ 3, fun x hx ↦ by
          rw [counterDiffSeq_def, ite_eq_right_iff.mpr fun h ↦
            absurd h (not_lt.mpr (show counterQ n < ‖x‖ ^ 2 from hx.2).le)]⟩
  exists_bounds := by
    refine ⟨counterDelta n ^ 3 / 2, 2, half_pos (counterDelta_pow_three_pos n), fun x _ ↦ ?_⟩
    have hpos := counterDelta_pow_three_pos n
    have hle1 : counterDelta n ^ 3 ≤ 1 :=
      pow_le_one₀ (counterDelta_pos n).le (by linarith [counterDelta_le_quarter n])
    rw [counterDiffSeq_def]; split_ifs <;> constructor <;> linarith

/-- The counterexample diffusivity sequence `counterDiffSeq` converges in measure to `aLim = 1`
on `unitDisc`. -/
theorem tendstoInMeasure_counterDiffSeq :
    TendstoInMeasure (volume.restrict unitDiscElectrodeDomain.omega.carrier)
      counterDiffSeq atTop aLim := by
  have := isFiniteMeasure_unitDisc
  refine tendstoInMeasure_of_tendsto_ae aestronglyMeasurable_counterDiffSeq ?_
  filter_upwards [ae_restrict_mem unitDiscElectrodeDomain.omega.isOpen.measurableSet] with x hx
  have hx_ball : ‖x‖ < 1 := by
    rwa [← dist_zero_right, ← Metric.mem_ball, ← unitDiscElectrodeDomain_omega_carrier]
  have hev := tendsto_counterQ.eventually
    (lt_mem_nhds (by nlinarith [norm_nonneg x] : ‖x‖ ^ 2 < 1))
  refine tendsto_const_nhds.congr' (hev.mono fun n hn ↦ ?_)
  change aLim x = counterDiffSeq n x
  rw [aLim_def, counterDiffSeq_def, ite_eq_left_iff.mpr fun h ↦ absurd hn h]

private def counterCutoff (n : ℕ) (x : Amb ℝ) : ℝ :=
  Real.smoothTransition ((‖x‖ ^ 2 - (counterQ n + counterDelta n / 4)) / (counterDelta n / 2))

private lemma counterCutoff_contDiff (n : ℕ) : ContDiff ℝ ∞ (counterCutoff n) := by
  have hsq : ContDiff ℝ ∞ (fun x : Amb ℝ ↦ ‖x‖ ^ 2) := by
    rw [show (fun x : Amb ℝ ↦ ‖x‖ ^ 2) = fun x ↦ ⟪x, x⟫_ℝ from
      funext fun x ↦ (real_inner_self_eq_norm_sq x).symm]
    exact contDiff_id.inner ℝ contDiff_id
  exact Real.smoothTransition.contDiff.comp ((hsq.sub contDiff_const).div_const _)

private lemma counterCutoff_eq_zero_of_lt {n : ℕ} {x : Amb ℝ} (hx : ‖x‖ ^ 2 < counterQ n) :
    counterCutoff n x = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith [counterDelta_pos n])
      (half_pos (counterDelta_pos n)).le)

private lemma counterCutoff_eq_one_of_norm_eq_one (n : ℕ) {x : Amb ℝ} (hx : ‖x‖ = 1) :
    counterCutoff n x = 1 := by
  apply Real.smoothTransition.one_of_one_le
  rw [one_le_div (half_pos (counterDelta_pos n)), counterQ_def, hx]
  norm_num; linarith [counterDelta_pos n]

private lemma gradient_counterCutoff_eq (n : ℕ) (x : Amb ℝ) :
    ∇ (counterCutoff n) x =
      (deriv Real.smoothTransition
        ((‖x‖ ^ 2 - (counterQ n + counterDelta n / 4)) / (counterDelta n / 2)) *
        (4 / counterDelta n)) • x := by
  let c := -(counterQ n + counterDelta n / 4) / (counterDelta n / 2)
  let g : Amb ℝ → ℝ := fun y ↦ (4 / counterDelta n) / 2 * ‖y‖ ^ 2 + c
  have hδ : counterDelta n ≠ 0 := (counterDelta_pos n).ne'
  have hg_eq : ∀ y : Amb ℝ,
      g y = (‖y‖ ^ 2 - (counterQ n + counterDelta n / 4)) / (counterDelta n / 2) := fun y ↦ by
    dsimp [g, c]; field_simp [hδ]; ring
  have hs := ((Real.smoothTransition.contDiff (n := 1)).differentiable
    (by simp) (g x)).hasDerivAt.comp_hasGradientAt
    (hasGradientAt_mul_norm_sq_add (4 / counterDelta n) c x)
  rw [show Real.smoothTransition ∘ g = counterCutoff n from
    funext fun y ↦ congrArg Real.smoothTransition (hg_eq y)] at hs
  rw [hs.gradient, hg_eq x, smul_smul]

private lemma exists_testState_energy_tendsto_zero :
    ∃ zSeq : ℕ → StateSpace unitDiscElectrodeDomain,
      (∀ n, fluxFunctional unitDiscElectrodeDomain counterFlux (zSeq n) = 2) ∧
      Tendsto (fun n ↦
        dotBilinForm unitDiscElectrodeDomain (counterDiffSeq n) (bSeq n)
          (aestronglyMeasurable_counterDiffSeq n) (aestronglyMeasurable_bSeq n)
          (ae_abs_counterDiffSeq_le_one n) (ae_abs_bSeq_le_one n)
          (zSeq n) (zSeq n)) atTop (𝓝 0) := by
  have hv : ∀ n : ℕ, ∃ v : W1p volume unitDiscElectrodeDomain.omega 2,
      W1p.value v =ᵐ[volume.restrict unitDiscElectrodeDomain.omega.carrier] counterCutoff n ∧
      W1p.gradient v =ᵐ[volume.restrict unitDiscElectrodeDomain.omega.carrier]
        ∇ (counterCutoff n) :=
    fun n ↦ W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact isOpen_univ
      ((counterCutoff_contDiff n).of_le (by simp)).contDiffOn (isCompact_closedBall 0 1)
      (by rw [unitDiscElectrodeDomain_omega, coe_unitDisc]; exact Metric.ball_subset_closedBall)
      (subset_univ _)
  choose vSeq hv_val hv_grad using hv
  let zSeq : ℕ → StateSpace unitDiscElectrodeDomain :=
    fun n ↦ WithLp.toLp 2 (vSeq n, WithLp.toLp 2 ![1, 1])
  refine ⟨zSeq, fun n ↦ ?_, ?_⟩
  · rw [fluxFunctional_apply, counterFlux_def, Fin.sum_univ_two]
    change -((-1 : ℝ) * 1 + (-1 : ℝ) * 1) = 2; norm_num
  · have h_bnd_zero : ∀ n : ℕ, ∑ l : Fin 2, (1 / 2 : ℝ) *
        ∫ x in unitDiscElectrodeDomain.electrodes l,
          (traceOp unitDiscElectrodeDomain (zSeq n).ofLp.1 x - (zSeq n).ofLp.2 l) ^ 2
          ∂surfaceMeasure unitDiscElectrodeDomain = 0 := fun n ↦
      Finset.sum_eq_zero fun l _ ↦ by
        have htr : traceOp unitDiscElectrodeDomain (vSeq n) =ᵐ[
            surfaceMeasure unitDiscElectrodeDomain] counterCutoff n := by
          rw [traceOp_def]
          exact W1p.frontierTrace_ae_eq_of_continuousOn (by norm_num)
            unitDiscElectrodeDomain.isLipschitzDomainWith unitDiscElectrodeDomain.isBounded
            (counterCutoff_contDiff n).continuous.continuousOn (hv_val n)
        have htr_el : ∀ᵐ x ∂(surfaceMeasure unitDiscElectrodeDomain).restrict
            (unitDiscElectrodeDomain.electrodes l),
            (traceOp unitDiscElectrodeDomain (zSeq n).ofLp.1 x - (zSeq n).ofLp.2 l) ^ 2 = 0 := by
          filter_upwards [ae_restrict_of_ae htr,
            ae_restrict_mem (unitDiscElectrodeDomain.measurableSet_electrodes l)] with x hx hxel
          have hxF := unitDiscElectrodeDomain.electrodes_subset_frontier l hxel
          rw [unitDiscElectrodeDomain_omega, frontier_unitDisc, Metric.mem_sphere,
            dist_zero_right] at hxF
          have hZ : (zSeq n).ofLp.2 l = 1 := by fin_cases l <;> rfl
          change (traceOp unitDiscElectrodeDomain (vSeq n) x - (zSeq n).ofLp.2 l) ^ 2 = 0
          rw [hx, counterCutoff_eq_one_of_norm_eq_one n hxF, hZ, sub_self, sq, zero_mul]
        rw [integral_congr_ae htr_el, integral_zero, mul_zero]
    have h_abs_tend : Tendsto (fun n ↦
        ∫ x in unitDiscElectrodeDomain.omega,
          bSeq n x * (W1p.value (zSeq n).ofLp.1 x) ^ 2) atTop (𝓝 0) := by
      simp_rw [show ∀ n, (∫ x in unitDiscElectrodeDomain.omega,
          bSeq n x * (W1p.value (zSeq n).ofLp.1 x) ^ 2) =
          ∫ x in unitDiscElectrodeDomain.omega, (counterCutoff n x) ^ 2 from fun n ↦
        integral_congr_ae ((hv_val n).mono fun x hx ↦ by
          change bSeq n x * (W1p.value (vSeq n) x) ^ 2 = (counterCutoff n x) ^ 2
          rw [bSeq_def, hx, one_mul])]
      rw [show (0 : ℝ) = ∫ _ in unitDiscElectrodeDomain.omega.carrier, (0 : ℝ) by simp]
      have := isFiniteMeasure_unitDisc
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
        (fun n ↦ ((counterCutoff_contDiff n).continuous.pow 2).aestronglyMeasurable)
        (integrable_const 1) (fun n ↦ ae_of_all _ fun x ↦ ?_) ?_
      · rw [Real.norm_of_nonneg (sq_nonneg _)]
        have hle : |counterCutoff n x| ≤ 1 := Real.smoothTransition.abs_le_one _
        nlinarith [abs_nonneg (counterCutoff n x), sq_abs (counterCutoff n x)]
      · filter_upwards [ae_restrict_mem unitDiscElectrodeDomain.omega.isOpen.measurableSet]
          with x hx
        have hx_ball : ‖x‖ < 1 := by
          rwa [← dist_zero_right, ← Metric.mem_ball, ← unitDiscElectrodeDomain_omega_carrier]
        have hev := tendsto_counterQ.eventually
          (lt_mem_nhds (by nlinarith [norm_nonneg x] : ‖x‖ ^ 2 < 1))
        exact tendsto_const_nhds.congr' (hev.mono fun n hn ↦ by
          dsimp only; rw [counterCutoff_eq_zero_of_lt hn]; ring)
    obtain ⟨L₀, hL₀⟩ := Real.smoothTransition.exists_forall_norm_deriv_le
    have hL₀_nn : 0 ≤ L₀ := (norm_nonneg _).trans (hL₀ 0)
    have h_diff_tend : Tendsto (fun n ↦
        ∫ x in unitDiscElectrodeDomain.omega,
          counterDiffSeq n x * ‖W1p.gradient (zSeq n).ofLp.1 x‖ ^ 2) atTop (𝓝 0) := by
      have h_upper : ∀ n : ℕ, ∫ x in unitDiscElectrodeDomain.omega,
            counterDiffSeq n x * ‖W1p.gradient (zSeq n).ofLp.1 x‖ ^ 2 ≤
          (volume.real unitDiscElectrodeDomain.omega.carrier) *
            ((16 * L₀ ^ 2) * counterDelta n) := fun n ↦ by
        have hg := (Lp.memLp (W1p.gradient (zSeq n).ofLp.1)).integrable_norm_pow (by norm_num)
        have hint : Integrable (fun x ↦ counterDiffSeq n x * ‖W1p.gradient (zSeq n).ofLp.1 x‖ ^ 2)
            (volume.restrict unitDiscElectrodeDomain.omega) :=
          (hg.norm.const_mul (1 : ℝ)).mono'
            ((aestronglyMeasurable_counterDiffSeq n).mul hg.aestronglyMeasurable)
            ((ae_abs_counterDiffSeq_le_one n).mono fun x hx ↦ by
              rw [Real.norm_eq_abs, abs_mul, Real.norm_of_nonneg (sq_nonneg _),
                abs_of_nonneg (sq_nonneg ‖W1p.gradient (zSeq n).ofLp.1 x‖)]
              exact mul_le_mul hx le_rfl (sq_nonneg _) zero_le_one)
        have := isFiniteMeasure_unitDisc
        refine (integral_mono_ae hint (integrable_const _) ?_).trans_eq
          (by rw [setIntegral_const, smul_eq_mul]; rfl)
        filter_upwards [hv_grad n,
          ae_restrict_mem unitDiscElectrodeDomain.omega.isOpen.measurableSet] with x hxg hx
        change counterDiffSeq n x * ‖W1p.gradient (vSeq n) x‖ ^ 2 ≤ _
        rw [hxg, gradient_counterCutoff_eq]
        by_cases hlt : ‖x‖ ^ 2 < counterQ n
        · rw [Real.smoothTransition.deriv_of_neg (div_neg_of_neg_of_pos
            (by linarith [counterDelta_pos n]) (half_pos (counterDelta_pos n)))]
          simp only [zero_mul, zero_smul, norm_zero, sq, mul_zero]
          exact mul_nonneg (by positivity) (counterDelta_pos n).le
        · rw [counterDiffSeq_def, ite_eq_right_iff.mpr fun h ↦ absurd h hlt]
          have hx_ball : ‖x‖ < 1 := by
            rwa [← dist_zero_right, ← Metric.mem_ball, ← unitDiscElectrodeDomain_omega_carrier]
          have h_d : |deriv Real.smoothTransition ((‖x‖ ^ 2 -
              (counterQ n + counterDelta n / 4)) / (counterDelta n / 2))| ≤ L₀ := by
            simpa [Real.norm_eq_abs] using hL₀ _
          have hδ_nn : 0 ≤ 4 / counterDelta n := (div_pos (by norm_num) (counterDelta_pos n)).le
          have hgrad_le : ‖(deriv Real.smoothTransition ((‖x‖ ^ 2 -
              (counterQ n + counterDelta n / 4)) / (counterDelta n / 2)) *
              (4 / counterDelta n)) • x‖ ≤ 4 * L₀ / counterDelta n := by
            rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hδ_nn]
            exact (mul_le_mul (mul_le_mul_of_nonneg_right h_d hδ_nn)
              hx_ball.le (norm_nonneg _) (mul_nonneg hL₀_nn hδ_nn)).trans_eq (by ring)
          have hδ := (counterDelta_pos n).ne'
          exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hgrad_le 2)
            (counterDelta_pow_three_pos n).le).trans_eq (by field_simp [hδ]; ring)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using (tendsto_counterDelta.const_mul (16 * L₀ ^ 2)).const_mul _)
        (fun n ↦ integral_nonneg fun x ↦ mul_nonneg (by
          rw [counterDiffSeq_def]; split_ifs
          exacts [zero_le_one, (counterDelta_pow_three_pos n).le]) (sq_nonneg _)) h_upper
    simp_rw [dotBilinForm_self, h_bnd_zero, add_zero]
    simpa using h_diff_tend.add h_abs_tend

private lemma sq_bilin_le_self_mul_self {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (B : V →L[ℝ] V →L[ℝ] ℝ) (hsymm : ∀ u v, B u v = B v u) (hnn : ∀ u, 0 ≤ B u u)
    (w z : V) : B w z ^ 2 ≤ B w w * B z z := by
  have hpoly : ∀ t : ℝ, 0 ≤ t ^ 2 * B w w - 2 * t * B w z + B z z := fun t ↦ by
    have h0 := hnn (t • w - z)
    simp only [map_sub, sub_apply, map_smul, smul_apply, smul_eq_mul, hsymm z w] at h0; linarith
  rcases eq_or_lt_of_le (hnn w) with ha0 | ha_pos
  · by_contra hlt; push Not at hlt
    have hbwz : B w z ≠ 0 := fun hb0 ↦ by simp [hb0, ← ha0] at hlt
    have hneg := hpoly ((B z z + 1) / (2 * B w z))
    rw [← ha0, mul_zero, zero_sub] at hneg
    have : 2 * ((B z z + 1) / (2 * B w z)) * B w z = B z z + 1 := by field_simp [hbwz]
    linarith
  · have := mul_nonneg ha_pos.le (hpoly (B w z / B w w))
    have : B w w * ((B w z / B w w) ^ 2 * B w w - 2 * (B w z / B w w) * B w z + B z z) =
        B w w * B z z - B w z ^ 2 := by field_simp [ha_pos.ne']; ring
    linarith

/-- **Discrepancy 2 counterexample (Definition 3.3 & Theorem 3.4,
`interacttfssample.tex:244-251, 258-260`)**: `(counterDiffSeq n, bSeq n)` and `(aLim, bLim)`
satisfy Definition 3.3 (`IsAdmissibleParameter`), `counterDiffSeq → aLim` and `bSeq → bLim` in
measure on `unitDisc`, yet without a uniform lower bound $m > 0$ independent of $n$:
1. `‖boundaryForwardOp ... (counterDiffSeq n) (bSeq n) ... counterFlux‖ → ∞`,
2. `boundaryForwardOp ... (counterDiffSeq n) (bSeq n) ... - boundaryForwardOp ... aLim bLim ...`
   does not converge to `0`, and
3. `starNorm unitDiscElectrodeDomain (wSeq n - wLim)` does not converge to `0`. -/
theorem erratum_thm_3_6_counterexample :
    let D := unitDiscElectrodeDomain
    let wLim := measurementOp D aLim bLim zero_lt_one
      aestronglyMeasurable_aLim aestronglyMeasurable_bLim
      ae_one_le_aLim ae_one_le_bLim ae_abs_aLim_le_one ae_abs_bLim_le_one counterFlux
    let wSeq := fun n ↦ measurementOp D (counterDiffSeq n) (bSeq n)
      (counterDelta_pow_three_pos n)
      (aestronglyMeasurable_counterDiffSeq n) (aestronglyMeasurable_bSeq n)
      (ae_le_counterDiffSeq n) (ae_delta_le_bSeq n)
      (ae_abs_counterDiffSeq_le_one n) (ae_abs_bSeq_le_one n) counterFlux
    let gLim := boundaryForwardOp D aLim bLim zero_lt_one
      aestronglyMeasurable_aLim aestronglyMeasurable_bLim
      ae_one_le_aLim ae_one_le_bLim ae_abs_aLim_le_one ae_abs_bLim_le_one counterFlux
    let gSeq := fun n ↦ boundaryForwardOp D (counterDiffSeq n) (bSeq n)
      (counterDelta_pow_three_pos n)
      (aestronglyMeasurable_counterDiffSeq n) (aestronglyMeasurable_bSeq n)
      (ae_le_counterDiffSeq n) (ae_delta_le_bSeq n)
      (ae_abs_counterDiffSeq_le_one n) (ae_abs_bSeq_le_one n) counterFlux
    (∀ n, IsAdmissibleParameter D (counterDiffSeq n)) ∧
    (∀ n, IsAdmissibleParameter D (bSeq n)) ∧
    IsAdmissibleParameter D aLim ∧
    IsAdmissibleParameter D bLim ∧
    TendstoInMeasure (volume.restrict D.omega.carrier) counterDiffSeq atTop aLim ∧
    TendstoInMeasure (volume.restrict D.omega.carrier) bSeq atTop bLim ∧
    Tendsto (fun n ↦ ‖gSeq n‖) atTop atTop ∧
    ¬ Tendsto (fun n ↦ gSeq n - gLim) atTop (𝓝 0) ∧
    ¬ Tendsto (fun n ↦ starNorm D (wSeq n - wLim)) atTop (𝓝 0) := by
  intro D wLim wSeq gLim gSeq
  obtain ⟨zSeq, hz_flux, hBzz_tend⟩ := exists_testState_energy_tendsto_zero
  have hF_norm_pos : 0 < ‖counterFlux‖ := norm_pos_iff.mpr fun h0 ↦ by
    simpa [counterFlux_def] using congrArg (fun v ↦ v 0) h0
  let Bn : ℕ → StateSpace D →L[ℝ] StateSpace D →L[ℝ] ℝ := fun n ↦
    dotBilinForm D (counterDiffSeq n) (bSeq n) (aestronglyMeasurable_counterDiffSeq n)
      (aestronglyMeasurable_bSeq n) (ae_abs_counterDiffSeq_le_one n) (ae_abs_bSeq_le_one n)
  let hspec : ∀ n z, Bn n (wSeq n) z = fluxFunctional D counterFlux z := fun n z ↦
    measurementOp_spec D (counterDiffSeq n) (bSeq n) (counterDelta_pow_three_pos n)
      (aestronglyMeasurable_counterDiffSeq n) (aestronglyMeasurable_bSeq n)
      (ae_le_counterDiffSeq n) (ae_delta_le_bSeq n)
      (ae_abs_counterDiffSeq_le_one n) (ae_abs_bSeq_le_one n) counterFlux z
  have hBn_nn : ∀ n u, 0 ≤ Bn n u u := fun n u ↦
    (mul_nonneg (le_min (counterDelta_pow_three_pos n).le (by norm_num))
      (starNormSq_nonneg D u)).trans
      (min_mul_starNormSq_le_dotBilinForm D (counterDiffSeq n) (bSeq n)
        (aestronglyMeasurable_counterDiffSeq n) (aestronglyMeasurable_bSeq n)
        (ae_le_counterDiffSeq n) (ae_delta_le_bSeq n)
        (ae_abs_counterDiffSeq_le_one n) (ae_abs_bSeq_le_one n) u)
  have h_prod_lower : ∀ n : ℕ,
      4 ≤ (‖counterFlux‖ * ‖gSeq n‖) * Bn n (zSeq n) (zSeq n) := fun n ↦ by
    have hcs := sq_bilin_le_self_mul_self (Bn n)
      (fun u v ↦ dotBilinForm_symm _ _ _ _ _ _ _ u v) (hBn_nn n) (wSeq n) (zSeq n)
    have hBwz : Bn n (wSeq n) (zSeq n) = 2 := by rw [hspec n (zSeq n), hz_flux]
    have hBww : Bn n (wSeq n) (wSeq n) ≤ ‖counterFlux‖ * ‖gSeq n‖ := by
      rw [hspec n (wSeq n), fluxFunctional_apply]
      have h_in :
          ∑ l : Fin 2, counterFlux l * (wSeq n).ofLp.2 l = ⟪counterFlux, (wSeq n).ofLp.2⟫_ℝ := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]; simp [mul_comm]
      have hg_eq : gSeq n = (wSeq n).ofLp.2 := by
        dsimp [gSeq, wSeq]; rw [boundaryForwardOp_def, electrodeProj_apply, WithLp.ofLp_snd]
      calc -∑ l : Fin 2, counterFlux l * (wSeq n).ofLp.2 l
          ≤ |-∑ l : Fin 2, counterFlux l * (wSeq n).ofLp.2 l| := le_abs_self _
        _ = |⟪counterFlux, (wSeq n).ofLp.2⟫_ℝ| := by rw [abs_neg, h_in]
        _ ≤ ‖counterFlux‖ * ‖(wSeq n).ofLp.2‖ := abs_real_inner_le_norm _ _
        _ = ‖counterFlux‖ * ‖gSeq n‖ := by rw [hg_eq]
    calc (4 : ℝ) = Bn n (wSeq n) (zSeq n) ^ 2 := by rw [hBwz]; norm_num
      _ ≤ Bn n (wSeq n) (wSeq n) * Bn n (zSeq n) (zSeq n) := hcs
      _ ≤ (‖counterFlux‖ * ‖gSeq n‖) * Bn n (zSeq n) (zSeq n) :=
          mul_le_mul_of_nonneg_right hBww (hBn_nn n (zSeq n))
  have hnorm_top : Tendsto (fun n ↦ ‖gSeq n‖) atTop atTop := by
    rw [tendsto_atTop]; intro R
    let R' := max R 0 + 1
    have hR'_pos : 0 < R' := by positivity
    filter_upwards [hBzz_tend.eventually (gt_mem_nhds (by positivity :
      0 < 4 / (‖counterFlux‖ * R')))] with n hn
    by_contra hlt; push Not at hlt
    have hle_R' : ‖gSeq n‖ ≤ R' := le_trans hlt.le (by dsimp [R']; linarith [le_max_left R 0])
    have := hBn_nn n (zSeq n)
    have hmul : (‖counterFlux‖ * ‖gSeq n‖) * Bn n (zSeq n) (zSeq n) ≤
        (‖counterFlux‖ * R') * Bn n (zSeq n) (zSeq n) := by gcongr
    have hlt' : (‖counterFlux‖ * R') * Bn n (zSeq n) (zSeq n) <
        (‖counterFlux‖ * R') * (4 / (‖counterFlux‖ * R')) :=
      mul_lt_mul_of_pos_left hn (mul_pos hF_norm_pos hR'_pos)
    rw [mul_div_cancel₀ _ (mul_pos hF_norm_pos hR'_pos).ne'] at hlt'; linarith [h_prod_lower n]
  have hnot_g : ¬ Tendsto (fun n ↦ gSeq n - gLim) atTop (𝓝 0) := fun htend ↦ by
    have hbound : ∀ᶠ n in atTop, ‖gSeq n‖ ≤ 1 + ‖gLim‖ := by
      filter_upwards [(tendsto_zero_iff_norm_tendsto_zero.mp htend).eventually
        (gt_mem_nhds zero_lt_one)] with n hn
      have := norm_add_le (gSeq n - gLim) gLim; rw [sub_add_cancel] at this; linarith
    obtain ⟨n, hn1, hn2⟩ :=
      (hbound.and (hnorm_top.eventually (eventually_gt_atTop (1 + ‖gLim‖)))).exists
    linarith
  have hnot_star : ¬ Tendsto (fun n ↦ starNorm D (wSeq n - wLim)) atTop (𝓝 0) := fun hstar ↦ by
    obtain ⟨_, C, _, _, hnorm⟩ := lemma_3_2_norm_equiv D
    refine hnot_g (tendsto_zero_iff_norm_tendsto_zero.mpr
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using hstar.const_mul C) (fun _ ↦ norm_nonneg _) fun n ↦ ?_))
    have hdiff_eq : gSeq n - gLim = (wSeq n - wLim).ofLp.2 := by
      dsimp only [gSeq, gLim, wSeq, wLim]
      rw [boundaryForwardOp_def, boundaryForwardOp_def, ← map_sub, electrodeProj_apply]
    calc ‖gSeq n - gLim‖ = ‖(wSeq n - wLim).ofLp.2‖ := by rw [hdiff_eq]
      _ ≤ hNorm D (wSeq n - wLim) := by
          rw [hNorm_def]; linarith [norm_nonneg (wSeq n - wLim).ofLp.1]
      _ ≤ C * starNorm D (wSeq n - wLim) := (hnorm _).2
  have hb_const : ∀ n, IsAdmissibleParameter D (bSeq n) := fun n ↦ by
    rw [show bSeq n = fun _ ↦ (1 : ℝ) from funext fun _ ↦ by rw [bSeq_def]]
    exact isAdmissibleParameter_const D zero_lt_one
  have hb_in_meas : TendstoInMeasure (volume.restrict D.omega.carrier) bSeq atTop bLim :=
    have := isFiniteMeasure_unitDisc
    tendstoInMeasure_of_tendsto_ae aestronglyMeasurable_bSeq (ae_of_all _ fun x ↦ by
      rw [show (fun n ↦ bSeq n x) = fun _ ↦ bLim x from funext fun _ ↦ by rw [bSeq_def, bLim_def]]
      exact tendsto_const_nhds)
  exact ⟨isAdmissibleParameter_counterDiffSeq, hb_const,
    by rw [aLim_def]; exact isAdmissibleParameter_const D zero_lt_one,
    by rw [bLim_def]; exact isAdmissibleParameter_const D zero_lt_one,
    tendstoInMeasure_counterDiffSeq, hb_in_meas, hnorm_top, hnot_g, hnot_star⟩

end ErratumTwoTheorem36

end

end Papers.arxiv_2404_11552

end
