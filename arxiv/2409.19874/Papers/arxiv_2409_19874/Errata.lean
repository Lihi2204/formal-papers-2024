module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takashi Kamihigashi, John Stachurski,
   "Quantitative convergence rates for stochastically monotone Markov chains", arXiv:2409.19874,
   https://arxiv.org/abs/2409.19874, DOI: https://doi.org/10.1017/jpr.2025.10055. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_19874.TcpExample
public import Papers.arxiv_2409_19874.MinorizationFailure
public import Papers.arxiv_2409_19874.WealthDynamics

import Mathlib.Analysis.Complex.Exponential

/-!
# Compiled-Source Discrepancy Counterexamples (`arXiv:2409.19874`)

Constructs genuine-carrier counterexamples on `ℝ` and `Set.Ici (0 : ℝ)` verifying all 6
compiled-source discrepancies in Takashi Kamihigashi and John Stachurski, *Quantitative
convergence rates for stochastically monotone Markov chains* (`arXiv:2409.19874`, `ocb2.tex`),
under standard Lean axioms:

1. **Section 3 `\eqref{eq:fb}` (`ocb2.tex:619`)**: `P{τ > t, N_t ≥ j} ≤ (1 - ε)^j` fails at
   `t = j = 1` when the first visit to `C × C` occurs at time `t = 1` (`0 < 1`).
2. **Appendix A (`ocb2.tex:961`)**: setting `N_{-1} := 1` in `M_t = γ^{-t} d^{-N_{t-1}} W(Z_t)`
   breaks both `𝔼[M_0] = H(μ, μ')` (`2 < 4`) and the supermartingale property (`2 < 4`).
3. **Section 3 (`ocb2.tex:518`)**: taking `d ∈ (0, 1)` (`0 < d` without `1 ≤ d`) falsifies both
   Lemma 2.2 (`1 / 2 < 1`) and Theorem 3.1 (`1 / 2 < 1`).
4. **Section 4.3 (`ocb2.tex:837–842`)**: in the TCP window size process with `a = 1 / 2, c = 2`,
   `P{E' - E > c^2 / 2} < P{c^2 + 2 E' > 2 E}` and `(1 / 2) exp (-c^2 / 2) < 1 - ε`.
5. **Section 4.4 (`ocb2.tex:867–871`)**: on `ℝ`, `V(x) = x + 1` is not bounded below by `1`,
   `d = 1` gives `{V ≤ 1}` rather than `{V ≤ 2} = (-∞, 1] ≠ [0, 1]`, and `e = 0 ≠ 1 / 4` on
   `(-∞, 1]`.
6. **Section 4.5 (`ocb2.tex:904, 920–928`)**: on `[0, ∞)` with `V(x) = x + 1`,
   `{V ≤ d} = [0, d - 1] ≠ [0, d]`, and at `t = j = 1` all three flawed variants of the displayed
   Kolmogorov bound (with leading `1 / 2`, omitted `+ 1` in `H(μ, μ')`, or both) fall strictly
   below `1 = κ(μ Q, μ' Q)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2409_19874

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory

section CommonHelpers

private lemma leftMarkovOp_dirac {X : Type*} [MeasurableSpace X]
    (x : X) (Q : Kernel X X) :
    leftMarkovOp (Measure.dirac x) Q = Q x := by
  rw [leftMarkovOp_def, Measure.comp_eq_comp_const_apply, Kernel.comp_apply, Kernel.const_apply]
  exact Measure.dirac_bind Q.measurable x

private lemma ae_eq_of_hasLaw_dirac {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    [MeasurableSingletonClass E] {P : Measure Ω} {f : Ω → E} {a : E}
    (hf : Measurable f) (h : HasLaw f (Measure.dirac a) P) :
    ∀ᵐ ω ∂P, f ω = a := by
  rw [ae_iff]
  have hmeas : MeasurableSet ({a}ᶜ : Set E) := (measurableSet_singleton a).compl
  change P (f ⁻¹' {a}ᶜ) = 0
  rw [← Measure.map_apply hf hmeas, h.map_eq, Measure.dirac_apply' a hmeas]
  simp

private lemma isStochasticallyMonotoneKernel_kernelId {X : Type*}
    [MeasurableSpace X] [Preorder X] :
    IsStochasticallyMonotoneKernel (Kernel.id : Kernel X X) := by
  refine isStochasticallyMonotoneKernel_iff.mpr fun x y hxy ↦ ?_
  rw [Kernel.id_apply, Kernel.id_apply]
  refine isStochasticallyDominated_iff.mpr ⟨by simp, fun U hU_meas hU_upper ↦ ?_⟩
  rw [Measure.dirac_apply' x hU_meas, Measure.dirac_apply' y hU_meas]
  by_cases hx : x ∈ U
  · simp [hx, hU_upper hxy hx]
  · simp [hx]

private lemma isMaximalOrderMarkovCoupling_kernelId {X : Type*}
    [MeasurableSpace X] [Preorder X] (h_meas : MeasurableSet {p : X × X | p.1 ≤ p.2}) :
    IsMaximalOrderMarkovCoupling (Kernel.id : Kernel X X)
      (Kernel.id : Kernel (X × X) (X × X)) := by
  classical
  refine isMaximalOrderMarkovCoupling_iff.mpr
    ⟨isMarkovCoupling_iff.mpr ⟨inferInstance, fun p ↦ ?_⟩, fun p ↦ ?_⟩
  · rw [Kernel.id_apply, Kernel.id_apply, Kernel.id_apply]
    exact TauCeti.isCoupling_dirac_dirac p.1 p.2
  · rw [Kernel.id_apply, Kernel.id_apply, Kernel.id_apply, partialStochDom_eq_orderCouplingSup]
    by_cases hp : p.1 ≤ p.2
    · have hmem : p ∈ orderGraph X := hp
      rw [orderCouplingSup_dirac_of_le hp, measureReal_def, Measure.dirac_apply_of_mem hmem]
      simp
    · have hnot : p ∉ orderGraph X := hp
      rw [orderCouplingSup_dirac_of_not_le h_meas hp, measureReal_def,
        Measure.dirac_apply' p (by simpa [orderGraph_def] using h_meas),
        Set.indicator_of_notMem hnot]
      simp

end CommonHelpers

/-! ### Erratum 1: Section 3 `\eqref{eq:fb}` (`ocb2.tex:619`) -/

section Erratum1

/-- Deterministic transition map `x ↦ 1` (`x < 1`) and `x ↦ 2` (`1 ≤ x`) for Erratum 1. -/
def errata1Step (x : ℝ) : ℝ := @ite ℝ (x < 1) (Classical.propDecidable _) 1 2

/-- Definitional unfolding of `errata1Step`. -/
theorem errata1Step_def :
    errata1Step = fun x : ℝ ↦ @ite ℝ (x < 1) (Classical.propDecidable _) 1 2 := by rfl

/-- Pointwise evaluation of `errata1Step`. -/
@[simp]
theorem errata1Step_apply (x : ℝ) :
    errata1Step x = @ite ℝ (x < 1) (Classical.propDecidable _) 1 2 := by rfl

/-- Measurability of `errata1Step`. -/
theorem measurable_errata1Step : Measurable errata1Step := by
  rw [errata1Step_def]
  exact Measurable.ite measurableSet_Iio measurable_const measurable_const

/-- Monotonicity of `errata1Step`. -/
theorem monotone_errata1Step : Monotone errata1Step := by
  classical
  intro x y hxy
  simp only [errata1Step_apply]
  split_ifs with hx hy hy <;> linarith

/-- Deterministic Markov kernel `Q(x, ·) = δ_1` (`x < 1`) and `δ_2` (`1 ≤ x`) for Erratum 1. -/
def errata1Q : Kernel ℝ ℝ := Kernel.deterministic errata1Step measurable_errata1Step

/-- Definitional unfolding of `errata1Q`. -/
theorem errata1Q_def :
    errata1Q = Kernel.deterministic errata1Step measurable_errata1Step := by rfl

/-- Fiberwise evaluation of `errata1Q`. -/
@[simp]
theorem errata1Q_apply (x : ℝ) : errata1Q x = Measure.dirac (errata1Step x) := by
  rw [errata1Q_def, Kernel.deterministic_apply]

/-- `errata1Q` is a Markov kernel. -/
instance isMarkovKernel_errata1Q : IsMarkovKernel errata1Q := by
  rw [errata1Q_def]
  infer_instance

/-- `errata1Q` is stochastically monotone. -/
theorem isStochasticallyMonotoneKernel_errata1Q :
    IsStochasticallyMonotoneKernel errata1Q := by
  refine isStochasticallyMonotoneKernel_iff.mpr fun x y hxy ↦ ?_
  rw [errata1Q_apply, errata1Q_apply]
  refine isStochasticallyDominated_iff.mpr ⟨by simp, fun U hU_meas hU_upper ↦ ?_⟩
  rw [Measure.dirac_apply' _ hU_meas, Measure.dirac_apply' _ hU_meas]
  by_cases hx : errata1Step x ∈ U
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hU_upper (monotone_errata1Step hxy) hx)]
    rfl
  · rw [Set.indicator_of_notMem hx]
    exact bot_le

/-- Lyapunov function `V(x) = 1 + |x - 3 / 2|` for Erratum 1. -/
def errata1V (x : ℝ) : ℝ := 1 + |x - 3 / 2|

/-- Definitional unfolding of `errata1V`. -/
theorem errata1V_def : errata1V = fun x : ℝ ↦ 1 + |x - 3 / 2| := by rfl

/-- Pointwise evaluation of `errata1V`. -/
@[simp]
theorem errata1V_apply (x : ℝ) : errata1V x = 1 + |x - 3 / 2| := by rfl

/-- Measurability of `errata1V`. -/
theorem measurable_errata1V : Measurable errata1V := by
  rw [errata1V_def]
  exact measurable_const.add (continuous_abs.measurable.comp (measurable_id.sub measurable_const))

/-- `errata1Q` satisfies geometric drift with `errata1V`, `λ = 0`, and `β = 3 / 2`. -/
theorem isGeometricDrift_errata1Q : IsGeometricDrift errata1Q errata1V 0 (3 / 2) := by
  classical
  refine isGeometricDrift_iff.mpr ⟨le_rfl, by norm_num, measurable_errata1V,
    fun x ↦ by simp [errata1V_apply, abs_nonneg], fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [errata1Q_apply]
    exact integrable_dirac (by simp)
  · rw [rightMarkovOp_def, errata1Q_apply, integral_dirac, errata1V_apply, errata1Step_apply]
    split_ifs <;> norm_num [errata1V_apply]

/-- Identification `driftSmallSet errata1V (3 / 2) = Set.Icc 1 2`. -/
theorem driftSmallSet_errata1V_eq : driftSmallSet errata1V (3 / 2) = Set.Icc 1 2 := by
  ext x
  simp only [mem_driftSmallSet_iff, errata1V_apply, mem_Icc]
  rw [show (1 + |x - 3 / 2| ≤ 3 / 2 ↔ |x - 3 / 2| ≤ 1 / 2) from by constructor <;> intro h <;>
    linarith, abs_le]
  constructor <;> intro h <;> constructor <;> linarith

/-- Product Markov coupling kernel `hatQ((x, x')) = errata1Q x × errata1Q x'` for Erratum 1. -/
def errata1HatQ : Kernel (ℝ × ℝ) (ℝ × ℝ) :=
  Kernel.deterministic (fun p : ℝ × ℝ ↦ (errata1Step p.1, errata1Step p.2))
    ((measurable_errata1Step.comp measurable_fst).prodMk
      (measurable_errata1Step.comp measurable_snd))

/-- Definitional unfolding of `errata1HatQ`. -/
theorem errata1HatQ_def :
    errata1HatQ =
      Kernel.deterministic (fun p : ℝ × ℝ ↦ (errata1Step p.1, errata1Step p.2))
        ((measurable_errata1Step.comp measurable_fst).prodMk
          (measurable_errata1Step.comp measurable_snd)) := by rfl

/-- Fiberwise product evaluation of `errata1HatQ`. -/
@[simp]
theorem errata1HatQ_apply (p : ℝ × ℝ) : errata1HatQ p = (errata1Q p.1).prod (errata1Q p.2) := by
  rw [errata1HatQ_def, Kernel.deterministic_apply, errata1Q_apply, errata1Q_apply,
    Measure.dirac_prod_dirac]

/-- `errata1HatQ` is a Markov kernel. -/
instance isMarkovKernel_errata1HatQ : IsMarkovKernel errata1HatQ := by
  rw [errata1HatQ_def]
  infer_instance

/-- `errata1HatQ` is a `≤`-maximal Markov coupling of `errata1Q`. -/
theorem isMaximalOrderMarkovCoupling_errata1Q :
    IsMaximalOrderMarkovCoupling errata1Q errata1HatQ := by
  classical
  refine isMaximalOrderMarkovCoupling_iff.mpr
    ⟨isMarkovCoupling_iff.mpr ⟨isMarkovKernel_errata1HatQ, fun p ↦ ?_⟩, fun p ↦ ?_⟩
  · rw [errata1HatQ_apply, errata1Q_apply, errata1Q_apply, Measure.dirac_prod_dirac]
    exact TauCeti.isCoupling_dirac_dirac (errata1Step p.1) (errata1Step p.2)
  · rw [errata1HatQ_apply, errata1Q_apply, errata1Q_apply, Measure.dirac_prod_dirac,
      partialStochDom_eq_orderCouplingSup]
    by_cases hp : errata1Step p.1 ≤ errata1Step p.2
    · have hmem : (errata1Step p.1, errata1Step p.2) ∈ orderGraph ℝ := hp
      rw [orderCouplingSup_dirac_of_le hp, measureReal_def, Measure.dirac_apply_of_mem hmem]
      simp
    · have hnot : (errata1Step p.1, errata1Step p.2) ∉ orderGraph ℝ := hp
      rw [orderCouplingSup_dirac_of_not_le isClosed_le_prod.measurableSet hp, measureReal_def,
        Measure.dirac_apply' _ measurableSet_orderGraph, Set.indicator_of_notMem hnot]
      simp

/-- Exact small-set order-mixing constant `ε = 1` for `errata1Q` on `[1, 2]`. -/
theorem smallSetOrderMixEps_errata1Q :
    smallSetOrderMixEps errata1Q (driftSmallSet errata1V (3 / 2)) = 1 := by
  classical
  refine le_antisymm (smallSetOrderMixEps_le_one _ _)
    (le_smallSetOrderMixEps _ _ le_rfl fun p hp ↦ ?_)
  rw [driftSmallSet_errata1V_eq, mem_prod, mem_Icc, mem_Icc] at hp
  have h1 : errata1Step p.1 = 2 := by
    simp [errata1Step_apply, not_lt.mpr hp.1.1]
  have h2 : errata1Step p.2 = 2 := by
    simp [errata1Step_apply, not_lt.mpr hp.2.1]
  rw [errata1Q_apply, errata1Q_apply, h1, h2, partialStochDom_eq_orderCouplingSup,
    orderCouplingSup_dirac_of_le le_rfl]

/-- **Erratum 1 counterexample (`ocb2.tex:619`, `\eqref{eq:fb}`)**: for `μ' = δ_3`, `μ = δ_0`,
`C = [1, 2]`, and `t = j = 1`, `P{τ > 1, N_1 ≥ 1} = 1 > 0 = (1 - ε)^1`. -/
theorem erratum1_counterexample :
    let C : Set ℝ := driftSmallSet errata1V (3 / 2)
    let μ' : Measure ℝ := Measure.dirac 3
    let μ : Measure ℝ := Measure.dirac 0
    let Z : ℕ → (ℕ → ℝ × ℝ) → ℝ × ℝ := fun t ω ↦ ω t
    IsStochasticallyMonotoneKernel errata1Q ∧
    IsGeometricDrift errata1Q errata1V 0 (3 / 2) ∧
    IsMaximalOrderMarkovCoupling errata1Q errata1HatQ ∧
    smallSetOrderMixEps errata1Q C = 1 ∧
    ∃ P : Measure (ℕ → ℝ × ℝ),
      IsMarkovProcess P Filtration.piLE Z errata1HatQ (μ'.prod μ) ∧
      P.real {ω | (1 : ℕ∞) < orderCouplingTime Z ω ∧ 1 ≤ visitCount C Z 1 ω} = 1 ∧
      (1 - smallSetOrderMixEps errata1Q C) ^ 1 <
        P.real {ω | (1 : ℕ∞) < orderCouplingTime Z ω ∧ 1 ≤ visitCount C Z 1 ω} := by
  classical
  dsimp only
  let C : Set ℝ := driftSmallSet errata1V (3 / 2)
  let μ' : Measure ℝ := Measure.dirac (3 : ℝ)
  let μ : Measure ℝ := Measure.dirac (0 : ℝ)
  let Z : ℕ → (ℕ → ℝ × ℝ) → ℝ × ℝ := fun t ω ↦ ω t
  obtain ⟨P, hproc⟩ := exists_markovProcess_trajMeasure errata1HatQ (μ'.prod μ)
  have := hproc.isProbabilityMeasure
  have hlaw0 : HasLaw (Z 0) (Measure.dirac ((3 : ℝ), (0 : ℝ))) P := by
    simpa [Z, μ', μ, iterLeftMarkovOp_zero, Measure.dirac_prod_dirac] using hproc.hasLaw 0
  have h1_eq : iterLeftMarkovOp (μ'.prod μ) errata1HatQ 1 =
      Measure.dirac ((2 : ℝ), (1 : ℝ)) := by
    have hstep1 : errata1Step 3 = 2 := by simp [errata1Step_apply]
    have hstep0 : errata1Step 0 = 1 := by simp [errata1Step_apply]
    rw [iterLeftMarkovOp_one, show μ'.prod μ = Measure.dirac ((3 : ℝ), (0 : ℝ)) from
        Measure.dirac_prod_dirac,
      leftMarkovOp_dirac, errata1HatQ_apply, errata1Q_apply, errata1Q_apply,
      Measure.dirac_prod_dirac, hstep1, hstep0]
  have hlaw1 : HasLaw (Z 1) (Measure.dirac ((2 : ℝ), (1 : ℝ))) P := by
    simpa [Z, h1_eq] using hproc.hasLaw 1
  have hae0 := ae_eq_of_hasLaw_dirac (measurable_pi_apply 0) hlaw0
  have hae1 := ae_eq_of_hasLaw_dirac (measurable_pi_apply 1) hlaw1
  let S : Set (ℕ → ℝ × ℝ) :=
    {ω | (1 : ℕ∞) < orderCouplingTime Z ω ∧ 1 ≤ visitCount C Z 1 ω}
  have haeS : ∀ᵐ ω ∂P, ω ∈ S := by
    filter_upwards [hae0, hae1] with ω hω0 hω1
    refine ⟨(orderCouplingTime_gt_iff Z 1 ω).mpr fun m hm ↦ ?_, ?_⟩
    · rcases show m = 0 ∨ m = 1 by omega with rfl | rfl
      · simp [Z, hω0]
      · simp [Z, hω1]
    · have hmem : Z 1 ω ∈ C ×ˢ C := by
        rw [show C = Set.Icc 1 2 from driftSmallSet_errata1V_eq, mem_prod, mem_Icc, mem_Icc]
        simp only [Z, hω1]
        norm_num
      rw [visitCount_eq_prevVisitCount_add_one_of_mem hmem]
      exact Nat.le_add_left 1 _
  have hPS_one : P S = 1 := le_antisymm ((measure_mono (subset_univ S)).trans_eq measure_univ)
    ((measure_univ (μ := P)).symm.trans_le (measure_mono_ae (haeS.mono fun ω hω _ ↦ hω)))
  have hPS_real : P.real S = 1 := by rw [measureReal_def, hPS_one, ENNReal.toReal_one]
  refine ⟨isStochasticallyMonotoneKernel_errata1Q, isGeometricDrift_errata1Q,
    isMaximalOrderMarkovCoupling_errata1Q, smallSetOrderMixEps_errata1Q, P, hproc, hPS_real, ?_⟩
  rw [smallSetOrderMixEps_errata1Q, hPS_real]
  norm_num

end Erratum1

/-! ### Erratum 2: Appendix A `N_{-1} := 1` (`ocb2.tex:961`) -/

section Erratum2

/-- Process `M_t = γ^{-t} d^{-N_{t-1}} W(Z_t)` with Appendix A's flawed convention `N_{-1} := 1`
at `t = 0` and `N_{t-1} = visitCount C Z (t - 1)` for `t ≥ 1` (`ocb2.tex:959–961`). -/
def errata2Martingale {Ω X : Type*} (V : X → ℝ) (lam beta d : ℝ) (C : Set X)
    (Z : ℕ → Ω → X × X) (t : ℕ) (ω : Ω) : ℝ :=
  driftGamma lam beta d ^ (-(t : ℤ)) *
    d ^ (-((if t = 0 then 1 else visitCount C Z (t - 1) ω : ℕ) : ℤ)) *
    pairPotential V (Z t ω)

/-- Definitional unfolding of `errata2Martingale`. -/
theorem errata2Martingale_def {Ω X : Type*} (V : X → ℝ) (lam beta d : ℝ) (C : Set X)
    (Z : ℕ → Ω → X × X) :
    errata2Martingale V lam beta d C Z = fun (t : ℕ) (ω : Ω) ↦
      driftGamma lam beta d ^ (-(t : ℤ)) *
        d ^ (-((if t = 0 then 1 else visitCount C Z (t - 1) ω : ℕ) : ℤ)) *
        pairPotential V (Z t ω) := by rfl

/-- Pointwise evaluation of `errata2Martingale`. -/
@[simp]
theorem errata2Martingale_apply {Ω X : Type*} (V : X → ℝ) (lam beta d : ℝ) (C : Set X)
    (Z : ℕ → Ω → X × X) (t : ℕ) (ω : Ω) :
    errata2Martingale V lam beta d C Z t ω =
      driftGamma lam beta d ^ (-(t : ℤ)) *
        d ^ (-((if t = 0 then 1 else visitCount C Z (t - 1) ω : ℕ) : ℤ)) *
        pairPotential V (Z t ω) := by rfl

/-- Geometric drift for `(Kernel.id : Kernel ℝ ℝ)` with `wmfAbsV x = 1 + |x|`, `λ = 1`,
`β = 0`. -/
theorem isGeometricDrift_kernelId_wmfAbsV :
    IsGeometricDrift (Kernel.id : Kernel ℝ ℝ) wmfAbsV 1 0 := by
  refine isGeometricDrift_iff.mpr ⟨zero_le_one, le_rfl, measurable_wmfAbsV,
    fun x ↦ by simp [wmfAbsV_apply, abs_nonneg], fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [Kernel.id_apply]
    exact integrable_dirac (by simp)
  · rw [rightMarkovOp_def, Kernel.id_apply, integral_dirac]
    linarith

/-- `(Kernel.id : Kernel (ℝ × ℝ) (ℝ × ℝ))` is a Markov coupling of `(Kernel.id : Kernel ℝ ℝ)`. -/
theorem isMarkovCoupling_kernelId :
    IsMarkovCoupling (Kernel.id : Kernel ℝ ℝ) (Kernel.id : Kernel (ℝ × ℝ) (ℝ × ℝ)) :=
  isMarkovCoupling_iff.mpr ⟨inferInstance, fun p ↦ by
    rw [Kernel.id_apply, Kernel.id_apply, Kernel.id_apply]
    exact TauCeti.isCoupling_dirac_dirac p.1 p.2⟩

/-- **Erratum 2 counterexample (`ocb2.tex:961`)**: setting `N_{-1} := 1` yields
`∫ M_0 ∂P = 2 < 4 = H(μ, μ')` and `∫ M_0 ∂P = 2 < 4 = ∫ M_1 ∂P`, falsifying `Supermartingale`. -/
theorem erratum2_counterexample :
    let Q : Kernel ℝ ℝ := Kernel.id
    let hatQ : Kernel (ℝ × ℝ) (ℝ × ℝ) := Kernel.id
    let C : Set ℝ := driftSmallSet wmfAbsV 2
    let μ : Measure ℝ := Measure.dirac 3
    let μ' : Measure ℝ := Measure.dirac 3
    let Z : ℕ → (ℕ → ℝ × ℝ) → ℝ × ℝ := fun t ω ↦ ω t
    IsGeometricDrift Q wmfAbsV 1 0 ∧
    IsMarkovCoupling Q hatQ ∧
    ∃ P : Measure (ℕ → ℝ × ℝ),
      IsMarkovProcess P Filtration.piLE Z hatQ (μ.prod μ') ∧
      ∫ ω, errata2Martingale wmfAbsV 1 0 2 C Z 0 ω ∂P = 2 ∧
      driftH wmfAbsV μ μ' = 4 ∧
      ∫ ω, errata2Martingale wmfAbsV 1 0 2 C Z 0 ω ∂P < driftH wmfAbsV μ μ' ∧
      ∫ ω, errata2Martingale wmfAbsV 1 0 2 C Z 1 ω ∂P = 4 ∧
      ∫ ω, errata2Martingale wmfAbsV 1 0 2 C Z 0 ω ∂P <
        ∫ ω, errata2Martingale wmfAbsV 1 0 2 C Z 1 ω ∂P ∧
      ¬ Supermartingale (errata2Martingale wmfAbsV 1 0 2 C Z) Filtration.piLE P := by
  dsimp only
  let Q : Kernel ℝ ℝ := Kernel.id
  let hatQ : Kernel (ℝ × ℝ) (ℝ × ℝ) := Kernel.id
  let C : Set ℝ := driftSmallSet wmfAbsV 2
  let μ : Measure ℝ := Measure.dirac (3 : ℝ)
  let μ' : Measure ℝ := Measure.dirac (3 : ℝ)
  let Z : ℕ → (ℕ → ℝ × ℝ) → ℝ × ℝ := fun t ω ↦ ω t
  obtain ⟨P, hproc⟩ := exists_markovProcess_trajMeasure hatQ (μ.prod μ')
  have := hproc.isProbabilityMeasure
  have hlaw0 : HasLaw (Z 0) (Measure.dirac ((3 : ℝ), (3 : ℝ))) P := by
    simpa [Z, μ, μ', iterLeftMarkovOp_zero, Measure.dirac_prod_dirac] using hproc.hasLaw 0
  have h1_eq : iterLeftMarkovOp (μ.prod μ') hatQ 1 = Measure.dirac ((3 : ℝ), (3 : ℝ)) := by
    rw [iterLeftMarkovOp_one, show μ.prod μ' = Measure.dirac ((3 : ℝ), (3 : ℝ)) from
      Measure.dirac_prod_dirac, leftMarkovOp_dirac, Kernel.id_apply]
  have hlaw1 : HasLaw (Z 1) (Measure.dirac ((3 : ℝ), (3 : ℝ))) P := by
    simpa [Z, h1_eq] using hproc.hasLaw 1
  have hae0 := ae_eq_of_hasLaw_dirac (measurable_pi_apply 0) hlaw0
  have hae1 := ae_eq_of_hasLaw_dirac (measurable_pi_apply 1) hlaw1
  have hgamma : driftGamma 1 0 2 = 1 := by rw [driftGamma_def]; norm_num
  have hM0_ae : (fun ω ↦ errata2Martingale wmfAbsV 1 0 2 C Z 0 ω) =ᵐ[P] fun _ ↦ (2 : ℝ) := by
    filter_upwards [hae0] with ω hω0
    simp only [errata2Martingale_apply, hgamma, one_zpow, one_mul, ↓reduceIte, Z, hω0,
      pairPotential_apply, wmfAbsV_apply]
    norm_num
  have hM1_ae : (fun ω ↦ errata2Martingale wmfAbsV 1 0 2 C Z 1 ω) =ᵐ[P] fun _ ↦ (4 : ℝ) := by
    filter_upwards [hae0, hae1] with ω hω0 hω1
    have hnot : Z 0 ω ∉ C ×ˢ C := by
      rw [show C = Set.Icc (-1) 1 from driftSmallSet_wmfAbsV_two, mem_prod, mem_Icc, mem_Icc]
      simp only [Z, hω0]
      norm_num
    have hvc : visitCount C Z 0 ω = 0 := by
      rw [visitCount_eq_prevVisitCount_of_notMem hnot, prevVisitCount_zero]
    simp only [errata2Martingale_apply, hgamma, one_zpow, one_mul, one_ne_zero, ↓reduceIte,
      hvc, Z, hω1, pairPotential_apply, wmfAbsV_apply]
    norm_num
  have hint0 : ∫ ω, errata2Martingale wmfAbsV 1 0 2 C Z 0 ω ∂P = 2 := by
    rw [integral_congr_ae hM0_ae, integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hint1 : ∫ ω, errata2Martingale wmfAbsV 1 0 2 C Z 1 ω ∂P = 4 := by
    rw [integral_congr_ae hM1_ae, integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hH : driftH wmfAbsV μ μ' = 4 := by
    rw [driftH_def, integral_dirac, wmfAbsV_apply]
    norm_num
  have hnot_sm : ¬ Supermartingale (errata2Martingale wmfAbsV 1 0 2 C Z) Filtration.piLE P := by
    intro hsm
    have hle := hsm.setIntegral_le (Nat.zero_le 1) MeasurableSet.univ
    simp only [Measure.restrict_univ] at hle
    linarith
  refine ⟨isGeometricDrift_kernelId_wmfAbsV, isMarkovCoupling_kernelId, P, hproc, hint0, hH,
    by linarith, hint1, by linarith, hnot_sm⟩

end Erratum2

/-! ### Erratum 3: Section 3 `d ∈ ℝ₊` vs `1 ≤ d` (`ocb2.tex:518`) -/

section Erratum3

/-- **Erratum 3 counterexample (`ocb2.tex:518`)**: taking `Q = Kernel.id`, `V = 1`, `λ = 1`,
`β = 0`, `d = 1 / 2` (`0 < d`, violating `1 ≤ d`), `μ = δ_0`, `μ' = δ_1`, and `t = j = 2`
violates both Lemma 2.2 (`1 / 2 < 1`) and Theorem 3.1 (`1 / 2 < 1`). -/
theorem erratum3_counterexample :
    let Q : Kernel ℝ ℝ := Kernel.id
    let hatQ : Kernel (ℝ × ℝ) (ℝ × ℝ) := Kernel.id
    let V : ℝ → ℝ := fun _ ↦ 1
    let d : ℝ := 1 / 2
    let C : Set ℝ := driftSmallSet V d
    let μ : Measure ℝ := Measure.dirac 0
    let μ' : Measure ℝ := Measure.dirac 1
    let Z : ℕ → (ℕ → ℝ × ℝ) → ℝ × ℝ := fun t ω ↦ ω t
    0 < d ∧
    IsStochasticallyMonotoneKernel Q ∧
    IsGeometricDrift Q V 1 0 ∧
    IsMaximalOrderMarkovCoupling Q hatQ ∧
    ∃ P : Measure (ℕ → ℝ × ℝ),
      IsMarkovProcess P Filtration.piLE Z hatQ (μ.prod μ') ∧
      driftGamma 1 0 d ^ 2 * d ^ ((2 : ℤ) - 1) * driftH V μ μ' <
        P.real {ω | visitCount C Z 2 ω < 2} ∧
      (1 - smallSetOrderMixEps Q C) ^ 2 +
          driftGamma 1 0 d ^ 2 * d ^ ((2 : ℤ) - 1) * driftH V μ μ' <
        kolmogorovMetric (iterLeftMarkovOp μ Q 2) (iterLeftMarkovOp μ' Q 2) := by
  dsimp only
  let Q : Kernel ℝ ℝ := Kernel.id
  let hatQ : Kernel (ℝ × ℝ) (ℝ × ℝ) := Kernel.id
  let V : ℝ → ℝ := fun _ ↦ 1
  let d : ℝ := 1 / 2
  let C : Set ℝ := driftSmallSet V d
  let μ : Measure ℝ := Measure.dirac (0 : ℝ)
  let μ' : Measure ℝ := Measure.dirac (1 : ℝ)
  let Z : ℕ → (ℕ → ℝ × ℝ) → ℝ × ℝ := fun t ω ↦ ω t
  have hQ_drift : IsGeometricDrift Q V 1 0 :=
    isGeometricDrift_iff.mpr ⟨zero_le_one, le_rfl, measurable_const, fun _ ↦ le_rfl,
      fun x ↦ by rw [Kernel.id_apply]; exact integrable_dirac (by simp),
      fun x ↦ by rw [rightMarkovOp_def, Kernel.id_apply, integral_dirac]; norm_num [V]⟩
  have hC_empty : C = ∅ := by
    ext x
    simp only [C, mem_driftSmallSet_iff, V, d, mem_empty_iff_false, iff_false, not_le]
    norm_num
  have hgamma : driftGamma 1 0 d = 1 := by rw [driftGamma_def]; norm_num [d]
  have hH : driftH V μ μ' = 1 := by
    rw [driftH_def, integral_dirac, integral_dirac]
    norm_num [V]
  have hrhs_val : driftGamma 1 0 d ^ 2 * d ^ ((2 : ℤ) - 1) * driftH V μ μ' = 1 / 2 := by
    rw [hgamma, hH]
    norm_num [d]
  obtain ⟨P, hproc⟩ := exists_markovProcess_trajMeasure hatQ (μ.prod μ')
  have := hproc.isProbabilityMeasure
  have hprob_lt : P.real {ω | visitCount C Z 2 ω < 2} = 1 := by
    have huniv : {ω | visitCount C Z 2 ω < 2} = Set.univ := by
      ext ω
      simp only [mem_ofPred_eq, mem_univ, iff_true]
      rw [hC_empty, visitCount_apply]
      simp
    rw [huniv, probReal_univ]
  have hmix : smallSetOrderMixEps Q C = 1 := by rw [hC_empty, smallSetOrderMixEps_empty]
  have hiter0 : iterLeftMarkovOp μ Q 2 = μ := by
    rw [iterLeftMarkovOp_succ, iterLeftMarkovOp_one, leftMarkovOp_dirac, Kernel.id_apply,
      leftMarkovOp_dirac, Kernel.id_apply]
  have hiter1 : iterLeftMarkovOp μ' Q 2 = μ' := by
    rw [iterLeftMarkovOp_succ, iterLeftMarkovOp_one, leftMarkovOp_dirac, Kernel.id_apply,
      leftMarkovOp_dirac, Kernel.id_apply]
  have hkm : kolmogorovMetric (iterLeftMarkovOp μ Q 2) (iterLeftMarkovOp μ' Q 2) = 1 := by
    rw [hiter0, hiter1, kolmogorovMetric_eq_kolmogorovDist]
    exact kolmogorovDist_dirac_zero_one_real
  refine ⟨by norm_num [d], isStochasticallyMonotoneKernel_kernelId, hQ_drift,
    isMaximalOrderMarkovCoupling_kernelId isClosed_le_prod.measurableSet, P, hproc, ?_, ?_⟩
  · rw [hrhs_val, hprob_lt]; norm_num
  · rw [hmix, hrhs_val, hkm]; norm_num

end Erratum3

/-! ### Erratum 4: Section 4.3 TCP Tail Sign Error (`ocb2.tex:837–842`) -/

section Erratum4

private lemma exp_neg_two_le_one_third : Real.exp (-2) ≤ 1 / 3 := by
  have h3 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  rw [Real.exp_neg, one_div]
  exact (inv_le_inv₀ (by positivity) (by norm_num)).mpr h3

/-- **Erratum 4 (`ocb2.tex:837–842`)**: at `c = 2`, `P{E' - E > c^2 / 2} < P{c^2 + 2 E' > 2 E}`
(`≤ 1 / 6 < 5 / 6 ≤`). -/
theorem erratum4_expDiff_inequality :
    ((expMeasure 1).prod (expMeasure 1)).real {q : ℝ × ℝ | q.2 - q.1 > 2 ^ 2 / 2} <
      ((expMeasure 1).prod (expMeasure 1)).real {q : ℝ × ℝ | 2 ^ 2 + 2 * q.2 > 2 * q.1} := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let Φ : Measure (ℝ × ℝ) := (expMeasure 1).prod (expMeasure 1)
  have hswap : Φ.map Prod.swap = Φ := Measure.prod_swap
  have hS_meas : MeasurableSet {q : ℝ × ℝ | (2 : ℝ) ^ 2 + 2 * q.2 ≤ 2 * q.1} :=
    measurableSet_le (measurable_const.add (measurable_const.mul measurable_snd))
      (measurable_const.mul measurable_fst)
  have hsub : {q : ℝ × ℝ | q.2 - q.1 > (2 : ℝ) ^ 2 / 2} ⊆
      Prod.swap ⁻¹' {q : ℝ × ℝ | (2 : ℝ) ^ 2 + 2 * q.2 ≤ 2 * q.1} := by
    intro q hq
    simp only [mem_ofPred_eq, mem_preimage, Prod.fst_swap, Prod.snd_swap] at hq ⊢
    linarith
  have hlhs : Φ.real {q : ℝ × ℝ | q.2 - q.1 > (2 : ℝ) ^ 2 / 2} ≤
      (1 / 2 : ℝ) * Real.exp (-2) := by
    calc Φ.real {q : ℝ × ℝ | q.2 - q.1 > (2 : ℝ) ^ 2 / 2}
        ≤ Φ.real (Prod.swap ⁻¹' {q : ℝ × ℝ | (2 : ℝ) ^ 2 + 2 * q.2 ≤ 2 * q.1}) :=
          measureReal_mono hsub
      _ = (Φ.map Prod.swap).real {q : ℝ × ℝ | (2 : ℝ) ^ 2 + 2 * q.2 ≤ 2 * q.1} := by
          rw [measureReal_def, measureReal_def, Measure.map_apply measurable_swap hS_meas]
      _ = Φ.real {q : ℝ × ℝ | (2 : ℝ) ^ 2 + 2 * q.2 ≤ 2 * q.1} := by rw [hswap]
      _ = (1 / 2 : ℝ) * Real.exp (-((2 : ℝ) ^ 2 / 2)) :=
          expDiffTailProb_eq (by norm_num : (0 : ℝ) ≤ 2)
      _ = (1 / 2 : ℝ) * Real.exp (-2) := by norm_num
  have hrhs : Φ.real {q : ℝ × ℝ | (2 : ℝ) ^ 2 + 2 * q.2 > 2 * q.1} =
      1 - (1 / 2 : ℝ) * Real.exp (-2) := by
    have heq : {q : ℝ × ℝ | (2 : ℝ) ^ 2 + 2 * q.2 > 2 * q.1} =
        {q : ℝ × ℝ | 2 * q.1 < (2 : ℝ) ^ 2 + 2 * q.2} := rfl
    rw [heq, expDiffStrictGtProb_eq (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hexp := exp_neg_two_le_one_third
  linarith

/-- **Erratum 4 (`ocb2.tex:837–842`)**: at `a = 1 / 2, c = 2`, the claimed bound
`(1 / 2) * exp (-(c ^ 2 / 2))` is strictly smaller than `1 - ε`. -/
theorem erratum4_one_sub_eps_gt :
    (1 / 2 : ℝ) * Real.exp (-((2 : ℝ) ^ 2 / 2)) <
      1 - smallSetOrderMixEps (tcpKernel (1 / 2)) (driftSmallSet tcpV ((2 : ℝ) ^ 2 + 1)) := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let x : Set.Ici (0 : ℝ) := ⟨2, by norm_num⟩
  let x' : Set.Ici (0 : ℝ) := ⟨0, Set.mem_Ici.mpr le_rfl⟩
  let u₀ : Set.Ici (0 : ℝ) := ⟨1, by norm_num⟩
  let U : Set (Set.Ici (0 : ℝ)) := Set.Ioi u₀
  have hx : x ∈ driftSmallSet tcpV ((2 : ℝ) ^ 2 + 1) := by
    rw [driftSmallSet_tcpV_eq (by norm_num : (0 : ℝ) ≤ 2)]
    change (2 : ℝ) ≤ 2
    exact le_rfl
  have hx' : x' ∈ driftSmallSet tcpV ((2 : ℝ) ^ 2 + 1) := by
    rw [driftSmallSet_tcpV_eq (by norm_num : (0 : ℝ) ≤ 2)]
    change (0 : ℝ) ≤ 2
    norm_num
  have heps_le : smallSetOrderMixEps (tcpKernel (1 / 2)) (driftSmallSet tcpV ((2 : ℝ) ^ 2 + 1)) ≤
      partialStochDom (tcpKernel (1 / 2) x) (tcpKernel (1 / 2) x') :=
    smallSetOrderMixEps_le_partialStochDom _ _ (mk_mem_prod hx hx')
  have hstrassen := measureReal_upperSet_sub_le_one_sub_orderCouplingSup
    (tcpKernel (1 / 2) x) (tcpKernel (1 / 2) x') (U := U)
    measurableSet_Ioi (IsUpperSet.Ioi u₀)
  rw [← partialStochDom_eq_orderCouplingSup] at hstrassen
  have hx_prob : (tcpKernel (1 / 2) x).real U = 1 := by
    have hstep_sub : Set.Ioi (0 : ℝ) ⊆ tcpStep (1 / 2) x ⁻¹' U := by
      intro e he
      simp only [mem_Ioi] at he
      simp only [U, u₀, mem_preimage, mem_Ioi, ← Subtype.coe_lt_coe, coe_tcpStep, x]
      rw [max_eq_right (by norm_num : (0 : ℝ) ≤ 1 / 2), max_eq_left he.le]
      change (1 : ℝ) < (1 / 2 : ℝ) * Real.sqrt ((2 : ℝ) ^ 2 + 2 * e)
      have hsq : (2 : ℝ) < Real.sqrt ((2 : ℝ) ^ 2 + 2 * e) :=
        (Real.lt_sqrt (by norm_num)).mpr (by linarith)
      calc (1 : ℝ) = (1 / 2 : ℝ) * 2 := by norm_num
        _ < (1 / 2 : ℝ) * Real.sqrt ((2 : ℝ) ^ 2 + 2 * e) :=
          mul_lt_mul_of_pos_left hsq (by norm_num)
    have hm_x : Measurable (tcpStep (1 / 2) x) :=
      measurable_tcpStep.comp measurable_prodMk_left
    have hm_ge : (1 : ℝ≥0∞) ≤ (tcpKernel (1 / 2) x) U := by
      calc (1 : ℝ≥0∞) = expMeasure 1 (Set.Ioi 0) := by
            rw [TauCeti.Probability.measure_Ioi_expMeasure one_pos]
            simp
        _ ≤ expMeasure 1 (tcpStep (1 / 2) x ⁻¹' U) := measure_mono hstep_sub
        _ = (tcpKernel (1 / 2) x) U := by
            rw [tcpKernel_apply, Measure.map_apply hm_x measurableSet_Ioi]
    have hm_eq : (tcpKernel (1 / 2) x) U = 1 := le_antisymm prob_le_one hm_ge
    rw [measureReal_def, hm_eq, ENNReal.toReal_one]
  have hx'_prob : (tcpKernel (1 / 2) x').real U = Real.exp (-2) := by
    have hpre : tcpStep (1 / 2) x' ⁻¹' U = Set.Ioi (2 : ℝ) := by
      ext e
      simp only [U, u₀, mem_preimage, mem_Ioi, ← Subtype.coe_lt_coe, coe_tcpStep, x', sq,
        mul_zero, zero_add, max_eq_right (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      constructor <;> intro h
      · have hsq : (2 : ℝ) < Real.sqrt (2 * max e 0) := by linarith
        have h4 : (2 : ℝ) ^ 2 < 2 * max e 0 := (Real.lt_sqrt (by norm_num)).mp hsq
        have h2 : (2 : ℝ) < max e 0 := by linarith
        exact (lt_max_iff.mp h2).resolve_right (by norm_num)
      · have hmax : max e 0 = e := max_eq_left (by linarith)
        have hsq : (2 : ℝ) < Real.sqrt (2 * max e 0) := by
          rw [Real.lt_sqrt (by norm_num), hmax]
          linarith
        linarith
    have hm_x' : Measurable (tcpStep (1 / 2) x') :=
      measurable_tcpStep.comp measurable_prodMk_left
    rw [tcpKernel_apply, measureReal_def, Measure.map_apply hm_x' measurableSet_Ioi,
      hpre, TauCeti.Probability.measure_Ioi_expMeasure one_pos, ite_eq_left_iff.mpr (by norm_num),
      one_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le]
  rw [hx_prob, hx'_prob] at hstrassen
  have hexp := exp_neg_two_le_one_third
  have hpow : -((2 : ℝ) ^ 2 / 2) = -2 := by norm_num
  rw [hpow]
  linarith

end Erratum4

/-! ### Erratum 5: Section 4.4 `V(x) = x + 1` and `d = 1` on `ℝ` (`ocb2.tex:867–871`) -/

section Erratum5

/-- **Erratum 5 (`ocb2.tex:867–871`)**: on `ℝ`, `V(x) = x + 1` fails `1 ≤ V`, `d = 1` gives
`{V ≤ 1} ≠ {V ≤ 2}`, `{V ≤ 2} = (-∞, 1] ≠ [0, 1]`, and `srsOrderMixLower` vanishes on `{V ≤ 2}`.
-/
theorem erratum5_counterexample :
    ¬ (∀ x : ℝ, 1 ≤ (fun x : ℝ ↦ x + 1) x) ∧
    driftSmallSet (fun x : ℝ ↦ x + 1) 1 ≠ driftSmallSet (fun x : ℝ ↦ x + 1) 2 ∧
    driftSmallSet (fun x : ℝ ↦ x + 1) 2 ≠ Set.Icc 0 1 ∧
    srsOrderMixLower wmfStep (driftSmallSet (fun x : ℝ ↦ x + 1) 2) wmfNoise ≠ 1 / 4 := by
  have h1 : ¬ (∀ x : ℝ, 1 ≤ (fun x : ℝ ↦ x + 1) x) := fun h ↦ by
    have := h (-1)
    norm_num at this
  have h2 : driftSmallSet (fun x : ℝ ↦ x + 1) 1 ≠ driftSmallSet (fun x : ℝ ↦ x + 1) 2 := by
    intro heq
    have hin : (1 : ℝ) ∈ driftSmallSet (fun x : ℝ ↦ x + 1) 2 := by
      simp [mem_driftSmallSet_iff]; norm_num
    rw [← heq, mem_driftSmallSet_iff] at hin
    norm_num at hin
  have hIic : driftSmallSet (fun x : ℝ ↦ x + 1) 2 = Set.Iic 1 := by
    ext x
    simp only [mem_driftSmallSet_iff, mem_Iic]
    constructor <;> intro h <;> linarith
  have h3 : driftSmallSet (fun x : ℝ ↦ x + 1) 2 ≠ Set.Icc 0 1 := by
    intro heq
    have hin : (-1 : ℝ) ∈ driftSmallSet (fun x : ℝ ↦ x + 1) 2 := by
      simp [mem_driftSmallSet_iff]
    rw [heq, mem_Icc] at hin
    norm_num at hin
  have h4 : srsOrderMixLower wmfStep (driftSmallSet (fun x : ℝ ↦ x + 1) 2) wmfNoise ≠ 1 / 4 := by
    rw [hIic, wmf_srsOrderMixLower_Iic_eq_zero]
    norm_num
  exact ⟨h1, h2, h3, h4⟩

end Erratum5

/-! ### Erratum 6: Section 4.5 Small Set & Displayed Bound (`ocb2.tex:904, 920–928`) -/

section Erratum6

/-- Piecewise-linear increasing map `G(x) = max 0 (x - 99)` on `Set.Ici (0 : ℝ)` for Erratum 6. -/
def errata6G (x : Set.Ici (0 : ℝ)) : Set.Ici (0 : ℝ) :=
  ⟨max 0 ((x : ℝ) - 99), Set.mem_Ici.mpr (le_max_left _ _)⟩

/-- Definitional unfolding of `errata6G`. -/
theorem errata6G_def :
    errata6G = fun x : Set.Ici (0 : ℝ) ↦
      (⟨max 0 ((x : ℝ) - 99), Set.mem_Ici.mpr (le_max_left _ _)⟩ : Set.Ici (0 : ℝ)) := by rfl

/-- Pointwise evaluation of `errata6G`. -/
@[simp]
theorem errata6G_apply (x : Set.Ici (0 : ℝ)) :
    errata6G x = ⟨max 0 ((x : ℝ) - 99), Set.mem_Ici.mpr (le_max_left _ _)⟩ := by rfl

/-- Measurability of `errata6G`. -/
theorem measurable_errata6G : Measurable errata6G := by
  rw [errata6G_def]
  exact (measurable_const.max (measurable_subtype_coe.sub measurable_const)).subtype_mk

/-- Monotonicity of `errata6G`. -/
theorem monotone_errata6G : Monotone errata6G := fun x y hxy ↦ by
  rw [errata6G_apply, errata6G_apply, Subtype.mk_le_mk]
  exact max_le_max le_rfl (sub_le_sub_right (Subtype.coe_le_coe.mpr hxy) 99)

/-- **Erratum 6 (`ocb2.tex:904`)**: `driftSmallSet wealthV 100 = [0, 99] ≠ [0, 100]`. -/
theorem erratum6_smallSet_ne :
    driftSmallSet wealthV 100 ≠ {x : Set.Ici (0 : ℝ) | (x : ℝ) ≤ 100} := by
  intro heq
  have hin : (⟨100, by norm_num⟩ : Set.Ici (0 : ℝ)) ∈
      {x : Set.Ici (0 : ℝ) | (x : ℝ) ≤ 100} := by
    simp
  rw [← heq, mem_driftSmallSet_iff, wealthV_apply] at hin
  norm_num at hin

/-- **Erratum 6 counterexample (`ocb2.tex:904, 920–928`)**: all Section 4.5 hypotheses hold,
`wealthMixLower = 1`, `κ(μ Q, μ' Q) = 1`, and all three flawed variants of the displayed bound
(literal `39999 / 80000`, keeping `1 / 2` with `+ 1` restored `40803 / 80000`, and omitting `+ 1`
without `1 / 2` `39999 / 40000`) are strictly less than `1`. -/
theorem erratum6_counterexample :
    let phi : Measure (Set.Ici (0 : ℝ)) := Measure.dirac ⟨1 / 10000, by norm_num⟩
    let psi : Measure (Set.Ici (0 : ℝ)) := Measure.dirac ⟨0, Set.mem_Ici.mpr le_rfl⟩
    let lam : ℝ := 1 / 10000
    let d : ℝ := 100
    let Q := wealthKernel errata6G measurable_errata6G phi psi
    let μ : Measure (Set.Ici (0 : ℝ)) := Measure.dirac ⟨0, Set.mem_Ici.mpr le_rfl⟩
    let μ' : Measure (Set.Ici (0 : ℝ)) := Measure.dirac ⟨199 / 2, by norm_num⟩
    let e : ℝ := wealthMixLower errata6G phi psi d (by norm_num)
    let barXi : ℝ := ∫ ξ, (ξ : ℝ) ∂psi
    let H_lit : ℝ := (∫ x, (x : ℝ) ∂μ + ∫ x, (x : ℝ) ∂μ') / 2
    let H_true : ℝ := H_lit + 1
    Measurable errata6G ∧
    Monotone errata6G ∧
    lam < 1 ∧
    (∀ x, Integrable (fun η : Set.Ici (0 : ℝ) ↦ (η : ℝ) * (errata6G x : ℝ)) phi) ∧
    (∀ x, ∫ η : Set.Ici (0 : ℝ), (η : ℝ) * (errata6G x : ℝ) ∂phi ≤ lam * (x : ℝ)) ∧
    Integrable (fun ξ : Set.Ici (0 : ℝ) ↦ (ξ : ℝ)) psi ∧
    IsGeometricDrift Q wealthV lam (barXi + 1) ∧
    Integrable (fun x : Set.Ici (0 : ℝ) ↦ (x : ℝ)) μ ∧
    Integrable (fun x : Set.Ici (0 : ℝ) ↦ (x : ℝ)) μ' ∧
    e = 1 ∧
    kolmogorovMetric (iterLeftMarkovOp μ Q 1) (iterLeftMarkovOp μ' Q 1) = 1 ∧
    (1 - e) ^ 1 + (1 / 2) * (lam + 2 * (barXi + 1) / d) ^ 1 * d ^ ((1 : ℤ) - 1) * H_lit =
      39999 / 80000 ∧
    (1 - e) ^ 1 + (1 / 2) * (lam + 2 * (barXi + 1) / d) ^ 1 * d ^ ((1 : ℤ) - 1) * H_lit <
      kolmogorovMetric (iterLeftMarkovOp μ Q 1) (iterLeftMarkovOp μ' Q 1) ∧
    (1 - e) ^ 1 + (1 / 2) * (lam + 2 * (barXi + 1) / d) ^ 1 * d ^ ((1 : ℤ) - 1) * H_true =
      40803 / 80000 ∧
    (1 - e) ^ 1 + (1 / 2) * (lam + 2 * (barXi + 1) / d) ^ 1 * d ^ ((1 : ℤ) - 1) * H_true <
      kolmogorovMetric (iterLeftMarkovOp μ Q 1) (iterLeftMarkovOp μ' Q 1) ∧
    (1 - e) ^ 1 + (lam + 2 * (barXi + 1) / d) ^ 1 * d ^ ((1 : ℤ) - 1) * H_lit =
      39999 / 40000 ∧
    (1 - e) ^ 1 + (lam + 2 * (barXi + 1) / d) ^ 1 * d ^ ((1 : ℤ) - 1) * H_lit <
      kolmogorovMetric (iterLeftMarkovOp μ Q 1) (iterLeftMarkovOp μ' Q 1) := by
  dsimp only
  let η₀ : Set.Ici (0 : ℝ) := ⟨1 / 10000, by norm_num⟩
  let ξ₀ : Set.Ici (0 : ℝ) := ⟨0, Set.mem_Ici.mpr le_rfl⟩
  let x₀ : Set.Ici (0 : ℝ) := ⟨0, Set.mem_Ici.mpr le_rfl⟩
  let x₁ : Set.Ici (0 : ℝ) := ⟨199 / 2, by norm_num⟩
  let phi : Measure (Set.Ici (0 : ℝ)) := Measure.dirac η₀
  let psi : Measure (Set.Ici (0 : ℝ)) := Measure.dirac ξ₀
  let lam : ℝ := 1 / 10000
  let d : ℝ := 100
  let Q := wealthKernel errata6G measurable_errata6G phi psi
  let μ : Measure (Set.Ici (0 : ℝ)) := Measure.dirac x₀
  let μ' : Measure (Set.Ici (0 : ℝ)) := Measure.dirac x₁
  have hη_int : ∀ x : Set.Ici (0 : ℝ),
      Integrable (fun η : Set.Ici (0 : ℝ) ↦ (η : ℝ) * (errata6G x : ℝ)) phi := fun _ ↦
    integrable_dirac eNorm_lt_top
  have hη_le : ∀ x : Set.Ici (0 : ℝ),
      ∫ η : Set.Ici (0 : ℝ), (η : ℝ) * (errata6G x : ℝ) ∂phi ≤ lam * (x : ℝ) := fun x ↦ by
    rw [integral_dirac]
    simp only [errata6G_apply, η₀, lam]
    have hx : (0 : ℝ) ≤ x := x.2
    have hmax : max 0 ((x : ℝ) - 99) ≤ (x : ℝ) := max_le hx (by linarith)
    exact mul_le_mul_of_nonneg_left hmax (by norm_num)
  have hξ_int : Integrable (fun ξ : Set.Ici (0 : ℝ) ↦ (ξ : ℝ)) psi := integrable_dirac (by simp)
  have hdrift : IsGeometricDrift Q wealthV lam ((∫ ξ, (ξ : ℝ) ∂psi) + 1) :=
    wealth_isGeometricDrift measurable_errata6G hη_int hη_le hξ_int
  have hμ_int : Integrable (fun x : Set.Ici (0 : ℝ) ↦ (x : ℝ)) μ := integrable_dirac (by simp)
  have hμ'_int : Integrable (fun x : Set.Ici (0 : ℝ) ↦ (x : ℝ)) μ' := integrable_dirac (by simp)
  have he : wealthMixLower errata6G phi psi d (by norm_num) = 1 := by
    rw [wealthMixLower_def, Measure.dirac_prod_dirac, Measure.dirac_prod_dirac]
    have hS_meas : MeasurableSet
        {q : (Set.Ici (0 : ℝ) × Set.Ici (0 : ℝ)) × (Set.Ici (0 : ℝ) × Set.Ici (0 : ℝ)) |
          (q.2.1 : ℝ) * (errata6G ⟨d - 1, sub_nonneg.mpr (by norm_num)⟩ : ℝ) + (q.2.2 : ℝ) ≤
            (q.1.1 : ℝ) * (errata6G ⟨0, Set.mem_Ici.mpr le_rfl⟩ : ℝ) + (q.1.2 : ℝ)} := by
      have hm1 : Measurable fun q :
          (Set.Ici (0 : ℝ) × Set.Ici (0 : ℝ)) × (Set.Ici (0 : ℝ) × Set.Ici (0 : ℝ)) ↦
          (q.2.1 : ℝ) * (errata6G ⟨d - 1, sub_nonneg.mpr (by norm_num)⟩ : ℝ) + (q.2.2 : ℝ) :=
        ((measurable_subtype_coe.comp (measurable_fst.comp measurable_snd)).mul_const _).add
          (measurable_subtype_coe.comp (measurable_snd.comp measurable_snd))
      have hm2 : Measurable fun q :
          (Set.Ici (0 : ℝ) × Set.Ici (0 : ℝ)) × (Set.Ici (0 : ℝ) × Set.Ici (0 : ℝ)) ↦
          (q.1.1 : ℝ) * (errata6G ⟨0, Set.mem_Ici.mpr le_rfl⟩ : ℝ) + (q.1.2 : ℝ) :=
        ((measurable_subtype_coe.comp (measurable_fst.comp measurable_fst)).mul_const _).add
          (measurable_subtype_coe.comp (measurable_snd.comp measurable_fst))
      exact measurableSet_le hm1 hm2
    have hmem : ((η₀, ξ₀), (η₀, ξ₀)) ∈
        {q : (Set.Ici (0 : ℝ) × Set.Ici (0 : ℝ)) × (Set.Ici (0 : ℝ) × Set.Ici (0 : ℝ)) |
          (q.2.1 : ℝ) * (errata6G ⟨d - 1, sub_nonneg.mpr (by norm_num)⟩ : ℝ) + (q.2.2 : ℝ) ≤
            (q.1.1 : ℝ) * (errata6G ⟨0, Set.mem_Ici.mpr le_rfl⟩ : ℝ) + (q.1.2 : ℝ)} := by
      simp only [mem_ofPred_eq, errata6G_apply, d, η₀, ξ₀]
      norm_num
    rw [measureReal_def, Measure.dirac_apply' _ hS_meas, Set.indicator_of_mem hmem]
    simp
  have hQ0 : iterLeftMarkovOp μ Q 1 = Measure.dirac ⟨0, Set.mem_Ici.mpr le_rfl⟩ := by
    have hm : Measurable (wealthStep errata6G x₀) :=
      (measurable_wealthStep measurable_errata6G).comp measurable_prodMk_left
    rw [iterLeftMarkovOp_one, leftMarkovOp_dirac, wealthKernel_apply, Measure.dirac_prod_dirac,
      Measure.map_dirac' hm]
    congr 1
    ext
    simp [wealthStep_apply, errata6G_apply, x₀, η₀, ξ₀]
  have hQ1 : iterLeftMarkovOp μ' Q 1 = Measure.dirac ⟨1 / 20000, by norm_num⟩ := by
    have hm : Measurable (wealthStep errata6G x₁) :=
      (measurable_wealthStep measurable_errata6G).comp measurable_prodMk_left
    rw [iterLeftMarkovOp_one, leftMarkovOp_dirac, wealthKernel_apply, Measure.dirac_prod_dirac,
      Measure.map_dirac' hm]
    congr 1
    ext
    simp only [wealthStep_apply, errata6G_apply, x₁, η₀, ξ₀]
    norm_num
  have hkm : kolmogorovMetric (iterLeftMarkovOp μ Q 1) (iterLeftMarkovOp μ' Q 1) = 1 := by
    rw [hQ0, hQ1, kolmogorovMetric_eq_kolmogorovDist]
    exact kolmogorovDist_dirac_of_lt (Subtype.mk_lt_mk.mpr (by norm_num)) measurableSet_Ici
  dsimp only [η₀, ξ₀, x₀, x₁, phi, psi, lam, d, Q, μ, μ'] at he hkm
  have hbarXi :
      ∫ ξ : Set.Ici (0 : ℝ), (ξ : ℝ) ∂(Measure.dirac ⟨0, Set.mem_Ici.mpr le_rfl⟩) = 0 := by
    rw [integral_dirac]
  have hmu' :
      ∫ x : Set.Ici (0 : ℝ), (x : ℝ) ∂(Measure.dirac ⟨199 / 2, by norm_num⟩) = 199 / 2 := by
    rw [integral_dirac]
  refine ⟨measurable_errata6G, monotone_errata6G, by norm_num [lam], hη_int, hη_le, hξ_int,
    hdrift, hμ_int, hμ'_int, he, hkm, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [he, hbarXi, hmu']; norm_num
  · rw [he, hbarXi, hmu', hkm]; norm_num
  · rw [he, hbarXi, hmu']; norm_num
  · rw [he, hbarXi, hmu', hkm]; norm_num
  · rw [he, hbarXi, hmu']; norm_num
  · rw [he, hbarXi, hmu', hkm]; norm_num

end Erratum6

end Papers.arxiv_2409_19874
