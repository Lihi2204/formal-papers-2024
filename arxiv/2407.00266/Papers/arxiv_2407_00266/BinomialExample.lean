module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Cialenco, Gabriela Kováčová,
   "Vector-valued robust stochastic control", arXiv:2407.00266 (v1),
   https://arxiv.org/abs/2407.00266, DOI: https://doi.org/10.1137/24m1673930. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_00266.ComponentwiseDP
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace

import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-!
# Two-Period Binomial Tree Counterexample and Multi-Portfolio Loss for `arXiv:2407.00266`

Formalization of Section 5 (`GK_IC-2024-06-28_arxiv_v1.tex`,
lines 1211--1406) of Cialenco and Kováčová, *Vector-valued robust stochastic control*
(`arXiv:2407.00266v1`), under standard Lean axioms:

- `\label{ex:binomial1}`, `\label{fig:binomial1}`: two-period sample space `BinomialOmega`,
  stochastic factor `binomialZ`, generated filtration `binomialFiltration`, branching measure
  `binomialMeasure`, reference measure `binomialRefProb`, and exact `condExp` / `condExpQ`
  identities (`condExp_binomialMeasure_zero`, `condExp_binomialMeasure_one_ae`,
  `condExpQ_binomial_zero`, `condExpQ_binomial_one`, `condExpQ_binomial_zero_step1`).
- `\label{tab:1}`: rectangular 8-model family `binomialQ` and non-rectangular 4-model independent
  subfamily `binomialQ0` (`binomialQ_boundedDensityRatio`, `binomialQ0_boundedDensityRatio`,
  `binomialQ0_independent`, `binomialQ_isPreorderRectangular`, `binomialQ_isMRectangular`,
  `not_binomialQ0_isPreorderRectangular`, `not_binomialQ0_isMRectangular`).
- `\label{tab:2}`, `\label{tab:4}`: controlled dynamics (`binomialF`,
  `binomialAdmStep`, `binomialS0`, `binomialLoss = id`), strategies `binomialStratPhi` and
  `binomialStratPsi`, conditional expectation tables (`condExpQ_binomialStratPhi_table3`,
  `condExpQ_binomialStratPsi_table4`), `lpOrthantVsup` evaluations (`binomial_vsup_evaluations`),
  exact value sets (`binomial_backwardValueSet_full`, `binomial_backwardValueSet_indep`,
  `binomial_valueSet_full`, `binomial_valueSet_indep`), strict weak-Bellman inclusions
  (`binomial_indep_strict_bellman_inclusions`), Pareto frontier / joint non-vacuity
  (`binomial_pareto_minimizers_and_nonvacuity`), and decoupled multi-portfolio loss
  (`decoupledPortfolioLoss`, `condExpQ_decoupledPortfolioLoss_coord_ae`,
  `condExpQ_decoupledPortfolioLoss_zero_ae`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Pointwise

namespace Papers.arxiv_2407_00266

/-! ### Two-Period Binomial Sample Space, Filtration, and Parameterized Measures -/

/-- Two-period binomial sample space `Bool × Bool` (`true` = up, `false` = down). -/
abbrev BinomialOmega : Type := Bool × Bool

/-- Driving binary stochastic factor `Z` on `BinomialOmega`: `Z 1 ω = ω.1` and `Z 2 ω = ω.2`. -/
def binomialZ : ℕ → BinomialOmega → Bool
  | 1 => Prod.fst
  | 2 => Prod.snd
  | _ => fun _ ↦ false

/-- Evaluation of `binomialZ` at `t = 0, 1, 2`. -/
@[simp, grind =]
lemma binomialZ_zero (ω : BinomialOmega) : binomialZ 0 ω = false := by rfl

/-- Evaluation of `binomialZ` at `t = 1`. -/
@[simp, grind =]
lemma binomialZ_one (ω : BinomialOmega) : binomialZ 1 ω = ω.1 := by rfl

/-- Evaluation of `binomialZ` at `t = 2`. -/
@[simp, grind =]
lemma binomialZ_two (ω : BinomialOmega) : binomialZ 2 ω = ω.2 := by rfl

@[instance_reducible]
private def binomialSigma : ℕ → MeasurableSpace BinomialOmega
  | 0 => ⊥
  | 1 => MeasurableSpace.comap Prod.fst inferInstance
  | _ + 2 => inferInstance

/-- Two-period binomial filtration: `⊥` at `t = 0`, `comap Prod.fst` at `t = 1`, and discrete
ambient `σ`-algebra for `t ≥ 2`. -/
def binomialFiltration : Filtration ℕ (inferInstance : MeasurableSpace BinomialOmega) where
  seq := binomialSigma
  mono' := fun i j hij ↦ by
    match i, j with
    | 0, _ => exact bot_le
    | 1, 1 | _ + 2, _ + 2 => exact le_rfl
    | 1, _ + 2 => exact measurable_fst.comap_le
    | 1, 0 | _ + 2, 0 | _ + 2, 1 => omega
  le' := fun i ↦ by
    match i with
    | 0 => exact bot_le
    | 1 => exact measurable_fst.comap_le
    | _ + 2 => exact le_rfl

/-- `binomialFiltration` at `t = 0` is `⊥`. -/
@[simp] lemma binomialFiltration_zero : binomialFiltration 0 = ⊥ := by rfl

/-- `binomialFiltration` at `t = 1` is `MeasurableSpace.comap Prod.fst inferInstance`. -/
@[simp] lemma binomialFiltration_one :
    binomialFiltration 1 = MeasurableSpace.comap Prod.fst inferInstance := by rfl

/-- `binomialFiltration` at `t = n + 2` is the ambient discrete `σ`-algebra. -/
@[simp] lemma binomialFiltration_add_two (n : ℕ) :
    binomialFiltration (n + 2) = (inferInstance : MeasurableSpace BinomialOmega) := by rfl

/-- `binomialZ` is adapted to `binomialFiltration` and generates `binomialFiltration 1` and
`binomialFiltration 2`. -/
theorem binomialFiltration_generated_by_Z :
    (∀ t, Measurable[binomialFiltration t] (binomialZ t)) ∧
      binomialFiltration 1 = MeasurableSpace.comap (binomialZ 1) inferInstance ∧
      binomialFiltration 2 =
        binomialFiltration 1 ⊔ MeasurableSpace.comap (binomialZ 2) inferInstance := by
  refine ⟨fun t ↦ ?_, by rfl, le_antisymm (fun s _ ↦ ?_)
    (sup_le measurable_fst.comap_le measurable_snd.comap_le)⟩
  · match t with
    | 0 | _ + 3 => exact measurable_const
    | 1 => exact Measurable.of_comap_le le_rfl
    | 2 => exact measurable_snd
  · rw [show s = ⋃ ω ∈ s, (Prod.fst ⁻¹' {ω.1}) ∩ (Prod.snd ⁻¹' {ω.2}) by ext ⟨a, b⟩; simp]
    refine MeasurableSet.biUnion (Set.toFinite s).countable fun ω _ ↦ ?_
    have hle1 : binomialFiltration 1 ≤
        binomialFiltration 1 ⊔ MeasurableSpace.comap (binomialZ 2) inferInstance := le_sup_left
    have hle2 : MeasurableSpace.comap (binomialZ 2) inferInstance ≤
        binomialFiltration 1 ⊔ MeasurableSpace.comap (binomialZ 2) inferInstance := le_sup_right
    exact (hle1 _ ⟨{ω.1}, trivial, rfl⟩).inter (hle2 _ ⟨{ω.2}, trivial, rfl⟩)

/-- Parameterized measure on `BinomialOmega` with initial up-probability `pu` and conditional
up-probabilities `puu` (given `ω.1 = true`) and `pud` (given `ω.1 = false`). -/
def binomialMeasure (pu puu pud : ℝ) : Measure BinomialOmega :=
  ENNReal.ofReal (pu * puu) • Measure.dirac (true, true) +
    ENNReal.ofReal (pu * (1 - puu)) • Measure.dirac (true, false) +
    ENNReal.ofReal ((1 - pu) * pud) • Measure.dirac (false, true) +
    ENNReal.ofReal ((1 - pu) * (1 - pud)) • Measure.dirac (false, false)

/-- Definitional formula for `binomialMeasure`. -/
lemma binomialMeasure_def (pu puu pud : ℝ) :
    binomialMeasure pu puu pud =
      ENNReal.ofReal (pu * puu) • Measure.dirac (true, true) +
        ENNReal.ofReal (pu * (1 - puu)) • Measure.dirac (true, false) +
        ENNReal.ofReal ((1 - pu) * pud) • Measure.dirac (false, true) +
        ENNReal.ofReal ((1 - pu) * (1 - pud)) • Measure.dirac (false, false) := by rfl

/-- Atom real weights of `binomialMeasure pu puu pud` when `pu, puu, pud ∈ Set.Icc 0 1`. -/
theorem binomialMeasure_real_atoms {pu puu pud : ℝ} (hpu : pu ∈ Set.Icc 0 1)
    (hpuu : puu ∈ Set.Icc 0 1) (hpud : pud ∈ Set.Icc 0 1) :
    (binomialMeasure pu puu pud).real {(true, true)} = pu * puu ∧
      (binomialMeasure pu puu pud).real {(true, false)} = pu * (1 - puu) ∧
      (binomialMeasure pu puu pud).real {(false, true)} = (1 - pu) * pud ∧
      (binomialMeasure pu puu pud).real {(false, false)} = (1 - pu) * (1 - pud) := by
  rcases hpu, hpuu, hpud with ⟨⟨hpu0, hpu1⟩, ⟨hpuu0, hpuu1⟩, ⟨hpud0, hpud1⟩⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [measureReal_def, binomialMeasure] using mul_nonneg hpu0 hpuu0
  · simpa [measureReal_def, binomialMeasure] using mul_nonneg hpu0 (sub_nonneg.mpr hpuu1)
  · simpa [measureReal_def, binomialMeasure] using mul_nonneg (sub_nonneg.mpr hpu1) hpud0
  · simpa [measureReal_def, binomialMeasure] using
      mul_nonneg (sub_nonneg.mpr hpu1) (sub_nonneg.mpr hpud1)

/-- `binomialMeasure pu puu pud` is a probability measure when `pu, puu, pud ∈ Set.Icc 0 1`. -/
theorem isProbabilityMeasure_binomialMeasure {pu puu pud : ℝ} (hpu : pu ∈ Set.Icc 0 1)
    (hpuu : puu ∈ Set.Icc 0 1) (hpud : pud ∈ Set.Icc 0 1) :
    IsProbabilityMeasure (binomialMeasure pu puu pud) := by
  rcases hpu, hpuu, hpud with ⟨⟨hpu0, hpu1⟩, ⟨hpuu0, hpuu1⟩, ⟨hpud0, hpud1⟩⟩
  refine ⟨?_⟩
  simp only [binomialMeasure, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
  have h1 := mul_nonneg hpu0 hpuu0; have h2 := mul_nonneg hpu0 (sub_nonneg.mpr hpuu1)
  have h3 := mul_nonneg (sub_nonneg.mpr hpu1) hpud0
  have h4 := mul_nonneg (sub_nonneg.mpr hpu1) (sub_nonneg.mpr hpud1)
  rw [← ENNReal.ofReal_add h1 h2, ← ENNReal.ofReal_add (add_nonneg h1 h2) h3,
    ← ENNReal.ofReal_add (add_nonneg (add_nonneg h1 h2) h3) h4,
    show pu * puu + pu * (1 - puu) + (1 - pu) * pud + (1 - pu) * (1 - pud) = 1 by ring,
    ENNReal.ofReal_one]

/-- Marginal and conditional transition probabilities of `binomialMeasure pu puu pud`. -/
theorem binomialMeasure_marginal_and_cond {pu puu pud : ℝ} (hpu : pu ∈ Set.Icc 0 1)
    (hpuu : puu ∈ Set.Icc 0 1) (hpud : pud ∈ Set.Icc 0 1) :
    (binomialMeasure pu puu pud).real {ω : BinomialOmega | ω.1 = true} = pu ∧
      (0 < pu → (binomialMeasure pu puu pud).real
          ({ω : BinomialOmega | ω.1 = true} ∩ {ω : BinomialOmega | ω.2 = true}) /
        (binomialMeasure pu puu pud).real {ω : BinomialOmega | ω.1 = true} = puu) ∧
      (pu < 1 → (binomialMeasure pu puu pud).real
          ({ω : BinomialOmega | ω.1 = false} ∩ {ω : BinomialOmega | ω.2 = true}) /
        (binomialMeasure pu puu pud).real {ω : BinomialOmega | ω.1 = false} = pud) := by
  have hat := binomialMeasure_real_atoms hpu hpuu hpud
  let μ := binomialMeasure pu puu pud
  have _ := isProbabilityMeasure_binomialMeasure hpu hpuu hpud
  have h_up : ({ω : BinomialOmega | ω.1 = true} : Set _) = {(true, true)} ∪ {(true, false)} := by
    ext ⟨a, b⟩; cases a <;> cases b <;> simp
  have h_dn : ({ω : BinomialOmega | ω.1 = false} : Set _) = {(false, true)} ∪ {(false, false)} := by
    ext ⟨a, b⟩; cases a <;> cases b <;> simp
  have h_uu : ({ω : BinomialOmega | ω.1 = true} ∩ {ω | ω.2 = true} : Set _) = {(true, true)} := by
    ext ⟨a, b⟩; cases a <;> cases b <;> simp
  have h_du : ({ω : BinomialOmega | ω.1 = false} ∩ {ω | ω.2 = true} : Set _) = {(false, true)} := by
    ext ⟨a, b⟩; cases a <;> cases b <;> simp
  have hmu_up : μ.real {ω : BinomialOmega | ω.1 = true} = pu := by
    rw [h_up, measureReal_union (by simp) MeasurableSet.of_discrete, hat.1, hat.2.1]; ring
  have hmu_dn : μ.real {ω : BinomialOmega | ω.1 = false} = 1 - pu := by
    rw [h_dn, measureReal_union (by simp) MeasurableSet.of_discrete, hat.2.2.1, hat.2.2.2]; ring
  exact ⟨hmu_up, fun hpos ↦ by rw [h_uu, hmu_up, hat.1, mul_div_cancel_left₀ _ hpos.ne'],
    fun hlt ↦ by rw [h_du, hmu_dn, hat.2.2.1, mul_div_cancel_left₀ _ (sub_ne_zero.mpr hlt.ne')]⟩

/-- Uniform reference probability measure on `BinomialOmega` with atom mass `1 / 4`. -/
def binomialRefProb : Measure BinomialOmega := binomialMeasure (1 / 2) (1 / 2) (1 / 2)

/-- Definitional formula for `binomialRefProb`. -/
lemma binomialRefProb_def : binomialRefProb = binomialMeasure (1 / 2) (1 / 2) (1 / 2) := by rfl

/-- `binomialRefProb` is a probability measure. -/
instance instIsProbabilityMeasureBinomialRefProb : IsProbabilityMeasure binomialRefProb :=
  isProbabilityMeasure_binomialMeasure (by constructor <;> norm_num)
    (by constructor <;> norm_num) (by constructor <;> norm_num)

/-- Every singleton outcome has measure `1 / 4` under `binomialRefProb`. -/
@[simp] theorem binomialRefProb_singleton (ω : BinomialOmega) :
    binomialRefProb {ω} = (1 / 4 : ℝ≥0∞) := by
  have hat := binomialMeasure_real_atoms (pu := 1 / 2) (puu := 1 / 2) (pud := 1 / 2)
    (by constructor <;> norm_num) (by constructor <;> norm_num) (by constructor <;> norm_num)
  have hreal : binomialRefProb.real {ω} = 1 / 4 := by
    rw [binomialRefProb_def]
    rcases ω with ⟨_ | _, _ | _⟩
    · exact hat.2.2.2.trans (by norm_num)
    · exact hat.2.2.1.trans (by norm_num)
    · exact hat.2.1.trans (by norm_num)
    · exact hat.1.trans (by norm_num)
  rw [measureReal_def] at hreal
  rw [← ENNReal.ofReal_toReal (measure_ne_top binomialRefProb {ω}), hreal,
    ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]

private lemma ae_binomialRefProb_iff {p : BinomialOmega → Prop} :
    (∀ᵐ ω ∂binomialRefProb, p ω) ↔ ∀ ω, p ω := by
  refine ⟨fun hp ω ↦ ?_, Filter.Eventually.of_forall⟩
  by_contra hω
  have h0 : binomialRefProb {ω} = 0 :=
    le_antisymm ((measure_mono (Set.singleton_subset_iff.mpr hω)).trans (ae_iff.mp hp).le) bot_le
  rw [binomialRefProb_singleton] at h0; norm_num at h0

private lemma stronglyMeasurable_step1 {E : Type*} [TopologicalSpace E] (uVal dVal : E) :
    StronglyMeasurable[binomialFiltration 1]
      (fun ω : BinomialOmega ↦ if ω.1 = true then uVal else dVal) :=
  StronglyMeasurable.ite (⟨{true}, trivial, rfl⟩ : MeasurableSet[binomialFiltration 1] _)
    stronglyMeasurable_const stronglyMeasurable_const

/-- `binomialFiltration 1`-measurable random vector taking `uVal` on `ω.1 = true` and `dVal` on
`ω.1 = false`. -/
def binomialStep1 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (uVal dVal : E) :
    lpMeas E ℝ (binomialFiltration 1) 1 binomialRefProb :=
  toLpMeas (binomialFiltration 1) binomialRefProb (stronglyMeasurable_step1 uVal dVal)
    Integrable.of_finite

/-- Almost-everywhere evaluation of `binomialStep1`. -/
theorem coeFn_binomialStep1_ae {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (uVal dVal : E) :
    (((binomialStep1 uVal dVal : lpMeas E ℝ (binomialFiltration 1) 1 binomialRefProb) :
        Lp E 1 binomialRefProb) : BinomialOmega → E) =ᵐ[binomialRefProb]
      fun ω ↦ if ω.1 = true then uVal else dVal :=
  coeFn_toLpMeas_ae _ _ _ _

/-- Injectivity of `binomialStep1` in both branch values. -/
@[simp] theorem binomialStep1_eq_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u₁ d₁ u₂ d₂ : E} : binomialStep1 u₁ d₁ = binomialStep1 u₂ d₂ ↔ u₁ = u₂ ∧ d₁ = d₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨hu, hd⟩ ↦ by rw [hu, hd]⟩
  have hpt := ae_binomialRefProb_iff.mp ((coeFn_binomialStep1_ae u₁ d₁).symm.trans
    ((Filter.EventuallyEq.of_eq (congrArg (fun Z : lpMeas E ℝ (binomialFiltration 1) 1
      binomialRefProb ↦ ((Z : Lp E 1 binomialRefProb) : BinomialOmega → E)) h)).trans
      (coeFn_binomialStep1_ae u₂ d₂)))
  exact ⟨by simpa using hpt (true, true), by simpa using hpt (false, false)⟩

/-- Injectivity of `lpMeasConst` over `binomialRefProb`. -/
@[simp] theorem lpMeasConst_binomial_eq_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : MeasurableSpace BinomialOmega} {x y : E} :
    lpMeasConst (p := 1) m binomialRefProb x =
      lpMeasConst (p := 1) m binomialRefProb y ↔ x = y := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  have hLp : Lp.const 1 binomialRefProb x = Lp.const 1 binomialRefProb y :=
    congrArg Subtype.val h
  exact ae_binomialRefProb_iff.mp ((Lp.coeFn_const 1 binomialRefProb x).symm.trans
    ((Filter.EventuallyEq.of_eq (congrArg (fun f : Lp E 1 binomialRefProb ↦
      (f : BinomialOmega → E)) hLp)).trans
      (Lp.coeFn_const 1 binomialRefProb y))) (true, true)

/-- Exact conditional expectation under `binomialMeasure pu puu pud` at `t = 0`. -/
theorem condExp_binomialMeasure_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {pu puu pud : ℝ} (hpu : pu ∈ Set.Icc 0 1) (hpuu : puu ∈ Set.Icc 0 1)
    (hpud : pud ∈ Set.Icc 0 1) (f : BinomialOmega → E) :
    (binomialMeasure pu puu pud)[f | binomialFiltration 0] = fun _ ↦
      (pu * puu) • f (true, true) + (pu * (1 - puu)) • f (true, false) +
        ((1 - pu) * pud) • f (false, true) + ((1 - pu) * (1 - pud)) • f (false, false) := by
  have _ := isProbabilityMeasure_binomialMeasure hpu hpuu hpud
  have hat := binomialMeasure_real_atoms hpu hpuu hpud
  rw [binomialFiltration_zero, condExp_bot, integral_fintype Integrable.of_finite]
  ext _; rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, hat.1, hat.2.1, hat.2.2.1, hat.2.2.2]; abel

private lemma weighted_branch_smul {E : Type*} [AddCommGroup E] [Module ℝ E]
    (r p : ℝ) (a b : E) :
    (r * p) • (p • a + (1 - p) • b) + (r * (1 - p)) • (p • a + (1 - p) • b) =
      (r * p) • a + (r * (1 - p)) • b := by
  rw [← add_smul, show r * p + r * (1 - p) = r by ring, smul_add, smul_smul, smul_smul]

/-- Almost-everywhere conditional expectation under `binomialMeasure pu puu pud` at `t = 1`. -/
theorem condExp_binomialMeasure_one_ae {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {pu puu pud : ℝ} (hpu : pu ∈ Set.Icc 0 1) (hpuu : puu ∈ Set.Icc 0 1)
    (hpud : pud ∈ Set.Icc 0 1) (f : BinomialOmega → E) :
    (fun ω : BinomialOmega ↦
        if ω.1 = true then puu • f (true, true) + (1 - puu) • f (true, false)
        else pud • f (false, true) + (1 - pud) • f (false, false)) =ᵐ[binomialMeasure pu puu pud]
      (binomialMeasure pu puu pud)[f | binomialFiltration 1] := by
  let μ := binomialMeasure pu puu pud
  have _ := isProbabilityMeasure_binomialMeasure hpu hpuu hpud
  have hm := binomialFiltration.le 1
  let _ : IsFiniteMeasure (μ.trim hm) := isFiniteMeasure_trim hm
  have hat := binomialMeasure_real_atoms hpu hpuu hpud
  let g : BinomialOmega → E := fun ω ↦
    if ω.1 = true then puu • f (true, true) + (1 - puu) • f (true, false)
    else pud • f (false, true) + (1 - pud) • f (false, false)
  refine ae_eq_condExp_of_forall_setIntegral_eq hm Integrable.of_finite
    (fun _ _ _ ↦ Integrable.of_finite.integrableOn) (fun s hs _ ↦ ?_)
    (stronglyMeasurable_step1 _ _).aestronglyMeasurable
  obtain ⟨A, -, rfl⟩ := hs
  rw [← integral_indicator MeasurableSet.of_discrete,
    ← integral_indicator MeasurableSet.of_discrete, integral_fintype Integrable.of_finite,
    integral_fintype Integrable.of_finite, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, hat.1, hat.2.1, hat.2.2.1, hat.2.2.2]
  have h_u : (pu * puu) • (Prod.fst ⁻¹' A).indicator g (true, true) +
      (pu * (1 - puu)) • (Prod.fst ⁻¹' A).indicator g (true, false) =
      (pu * puu) • (Prod.fst ⁻¹' A).indicator f (true, true) +
      (pu * (1 - puu)) • (Prod.fst ⁻¹' A).indicator f (true, false) := by
    by_cases ht : true ∈ A
    · simp only [Set.mem_preimage, ht, Set.indicator_of_mem, g, ite_true]
      exact weighted_branch_smul pu puu _ _
    · simp [Set.mem_preimage, ht]
  have h_d : ((1 - pu) * pud) • (Prod.fst ⁻¹' A).indicator g (false, true) +
      ((1 - pu) * (1 - pud)) • (Prod.fst ⁻¹' A).indicator g (false, false) =
      ((1 - pu) * pud) • (Prod.fst ⁻¹' A).indicator f (false, true) +
      ((1 - pu) * (1 - pud)) • (Prod.fst ⁻¹' A).indicator f (false, false) := by
    by_cases hf : false ∈ A
    · simp only [Set.mem_preimage, hf, Set.indicator_of_mem, g, Bool.false_eq_true, ite_false]
      exact weighted_branch_smul (1 - pu) pud _ _
    · simp [Set.mem_preimage, hf]
  rw [h_u, h_d]

/-- Exact evaluation of `condExpQ` at `t = 0` for any bounded-density binomial model family. -/
theorem condExpQ_binomial_zero {E Θ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {Q : Θ → Measure BinomialOmega} (hQ : BoundedDensityRatio binomialRefProb Q)
    (θ : Θ) {pu puu pud : ℝ} (hQθ : Q θ = binomialMeasure pu puu pud)
    (hpu : pu ∈ Set.Icc 0 1) (hpuu : puu ∈ Set.Icc 0 1) (hpud : pud ∈ Set.Icc 0 1)
    {X : Lp E 1 binomialRefProb} {f : BinomialOmega → E}
    (hf : (X : BinomialOmega → E) =ᵐ[binomialRefProb] f) :
    condExpQ binomialFiltration hQ θ 0 X = lpMeasConst (binomialFiltration 0) binomialRefProb
      ((pu * puu) • f (true, true) + (pu * (1 - puu)) • f (true, false) +
        ((1 - pu) * pud) • f (false, true) + ((1 - pu) * (1 - pud)) • f (false, false)) := by
  obtain ⟨c₁, c₂, hc₁, h₁, h₂⟩ := hQ θ
  have hQP := Measure.absolutelyContinuous_of_le_smul (c := (c₂ : ℝ≥0∞)) h₂
  have hPQ := Measure.absolutelyContinuous_of_pos_smul_le hc₁ h₁
  have hce : (Q θ)[(X : BinomialOmega → E) | binomialFiltration 0] =ᵐ[Q θ]
      (Q θ)[f | binomialFiltration 0] := condExp_congr_ae (hQP.ae_eq hf)
  rw [hQθ, condExp_binomialMeasure_zero hpu hpuu hpud f, ← hQθ] at hce
  exact Subtype.ext (Lp.ext ((condExpQ_ae_eq hQ θ 0 X).trans
    ((hPQ.ae_eq hce).trans (lpMeasConst_ae_eq _ _ _).symm)))

/-- Exact evaluation of `condExpQ` at `t = 1` for any bounded-density binomial model family. -/
theorem condExpQ_binomial_one {E Θ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {Q : Θ → Measure BinomialOmega} (hQ : BoundedDensityRatio binomialRefProb Q)
    (θ : Θ) {pu puu pud : ℝ} (hQθ : Q θ = binomialMeasure pu puu pud)
    (hpu : pu ∈ Set.Icc 0 1) (hpuu : puu ∈ Set.Icc 0 1) (hpud : pud ∈ Set.Icc 0 1)
    {X : Lp E 1 binomialRefProb} {f : BinomialOmega → E}
    (hf : (X : BinomialOmega → E) =ᵐ[binomialRefProb] f) :
    condExpQ binomialFiltration hQ θ 1 X =
      binomialStep1 (puu • f (true, true) + (1 - puu) • f (true, false))
        (pud • f (false, true) + (1 - pud) • f (false, false)) := by
  obtain ⟨c₁, c₂, hc₁, h₁, h₂⟩ := hQ θ
  have hQP := Measure.absolutelyContinuous_of_le_smul (c := (c₂ : ℝ≥0∞)) h₂
  have hPQ := Measure.absolutelyContinuous_of_pos_smul_le hc₁ h₁
  have hce : (Q θ)[(X : BinomialOmega → E) | binomialFiltration 1] =ᵐ[Q θ] _ :=
    (condExp_congr_ae (hQP.ae_eq hf)).trans
      (by simpa only [hQθ] using (condExp_binomialMeasure_one_ae hpu hpuu hpud f).symm)
  exact Subtype.ext (Lp.ext ((condExpQ_ae_eq hQ θ 1 X).trans
    ((hPQ.ae_eq hce).trans (coeFn_binomialStep1_ae _ _).symm)))

/-- Exact evaluation of `condExpQ` at `t = 0` on `binomialStep1 uVal dVal`. -/
theorem condExpQ_binomial_zero_step1 {E Θ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {Q : Θ → Measure BinomialOmega} (hQ : BoundedDensityRatio binomialRefProb Q)
    (θ : Θ) {pu puu pud : ℝ} (hQθ : Q θ = binomialMeasure pu puu pud)
    (hpu : pu ∈ Set.Icc 0 1) (hpuu : puu ∈ Set.Icc 0 1) (hpud : pud ∈ Set.Icc 0 1)
    (uVal dVal : E) :
    condExpQ binomialFiltration hQ θ 0
        ((binomialStep1 uVal dVal : lpMeas E ℝ (binomialFiltration 1) 1 binomialRefProb) :
          Lp E 1 binomialRefProb) =
      lpMeasConst (binomialFiltration 0) binomialRefProb (pu • uVal + (1 - pu) • dVal) := by
  rw [condExpQ_binomial_zero hQ θ hQθ hpu hpuu hpud (coeFn_binomialStep1_ae uVal dVal)]
  simp only [ite_true, Bool.false_eq_true, ite_false]; congr 1
  rw [add_assoc ((pu * puu) • uVal + (pu * (1 - puu)) • uVal), ← add_smul, ← add_smul,
    show pu * puu + pu * (1 - puu) = pu by ring,
    show (1 - pu) * pud + (1 - pu) * (1 - pud) = 1 - pu by ring]

/-! ### 8-Model Rectangular Family `Θ` and 4-Model Independent Subfamily `Θ⁰` -/

/-- Parameter triples `(pu, puu, pud)` of the 8-model rectangular family `Θ`. -/
def binomialParams : Fin 8 → ℝ × ℝ × ℝ
  | 0 => (1 / 4, 1 / 2, 1 / 2) | 1 => (1 / 2, 3 / 4, 3 / 4)
  | 2 => (1 / 2, 3 / 4, 1 / 2) | 3 => (1 / 2, 1 / 2, 3 / 4)
  | 4 => (1 / 2, 1 / 2, 1 / 2) | 5 => (1 / 4, 1 / 2, 3 / 4)
  | 6 => (1 / 4, 3 / 4, 1 / 2) | 7 => (1 / 4, 3 / 4, 3 / 4)

/-- Definitional formula for `binomialParams`. -/
lemma binomialParams_def :
    binomialParams = ![(1 / 4, 1 / 2, 1 / 2), (1 / 2, 3 / 4, 3 / 4),
      (1 / 2, 3 / 4, 1 / 2), (1 / 2, 1 / 2, 3 / 4), (1 / 2, 1 / 2, 1 / 2),
      (1 / 4, 1 / 2, 3 / 4), (1 / 4, 3 / 4, 1 / 2), (1 / 4, 3 / 4, 3 / 4)] := by
  ext θ <;> fin_cases θ <;> rfl

/-- Full 8-model probability family `binomialQ θ` on `BinomialOmega`. -/
def binomialQ (θ : Fin 8) : Measure BinomialOmega :=
  binomialMeasure (binomialParams θ).1 (binomialParams θ).2.1 (binomialParams θ).2.2

/-- Definitional formula for `binomialQ`. -/
lemma binomialQ_def (θ : Fin 8) : binomialQ θ =
    binomialMeasure (binomialParams θ).1 (binomialParams θ).2.1 (binomialParams θ).2.2 := by rfl

private lemma binomialParams_mem_Icc (θ : Fin 8) :
    (binomialParams θ).1 ∈ Set.Icc (1 / 4 : ℝ) (1 / 2) ∧
      (binomialParams θ).2.1 ∈ Set.Icc (1 / 2 : ℝ) (3 / 4) ∧
      (binomialParams θ).2.2 ∈ Set.Icc (1 / 2 : ℝ) (3 / 4) := by
  fin_cases θ <;> simp [binomialParams] <;> norm_num

private lemma binomialParams_mem_unit (θ : Fin 8) :
    (binomialParams θ).1 ∈ Set.Icc (0 : ℝ) 1 ∧ (binomialParams θ).2.1 ∈ Set.Icc (0 : ℝ) 1 ∧
      (binomialParams θ).2.2 ∈ Set.Icc (0 : ℝ) 1 := by
  fin_cases θ <;> simp [binomialParams] <;> norm_num

/-- Every model `binomialQ θ` (`θ : Fin 8`) is a probability measure. -/
instance instIsProbabilityMeasureBinomialQ (θ : Fin 8) : IsProbabilityMeasure (binomialQ θ) :=
  let ⟨h1, h2, h3⟩ := binomialParams_mem_unit θ
  isProbabilityMeasure_binomialMeasure h1 h2 h3

/-- Embedding `![0, 1, 4, 7]` of the 4-model independent subfamily `Θ⁰` into `Fin 8`. -/
def indepEmbed : Fin 4 → Fin 8 := ![0, 1, 4, 7]

/-- Definitional formula for `indepEmbed`. -/
lemma indepEmbed_def : indepEmbed = ![0, 1, 4, 7] := by rfl

/-- The 4-model independent subfamily `binomialQ0` on `BinomialOmega`. -/
def binomialQ0 (k : Fin 4) : Measure BinomialOmega := binomialQ (indepEmbed k)

/-- Definitional formula for `binomialQ0`. -/
lemma binomialQ0_def (k : Fin 4) : binomialQ0 k = binomialQ (indepEmbed k) := by rfl

/-- Every model `binomialQ0 k` (`k : Fin 4`) is a probability measure. -/
instance instIsProbabilityMeasureBinomialQ0 (k : Fin 4) : IsProbabilityMeasure (binomialQ0 k) := by
  rw [binomialQ0_def]; infer_instance

private lemma ennreal_ofReal_bounds {w : ℝ} (hw1 : 1 / 16 ≤ w) (hw2 : w ≤ 9 / 16) :
    (1 / 4 : ℝ≥0∞) * ENNReal.ofReal (1 / 4) ≤ ENNReal.ofReal w ∧
      ENNReal.ofReal w ≤ (9 / 4 : ℝ≥0∞) * ENNReal.ofReal (1 / 4) := by
  have h14 : (1 / 4 : ℝ≥0∞) = ENNReal.ofReal (1 / 4) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
  have h94 : (9 / 4 : ℝ≥0∞) = ENNReal.ofReal (9 / 4) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
  rw [h14, h94, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
  exact ⟨ENNReal.ofReal_le_ofReal (by linarith), ENNReal.ofReal_le_ofReal (by linarith)⟩

/-- Uniform two-sided bounded-density ratio `(1 / 4) • P ≤ binomialQ θ ≤ (9 / 4) • P` for all
`θ : Fin 8`. -/
theorem binomialQ_boundedDensityRatio : BoundedDensityRatio binomialRefProb binomialQ := by
  intro θ
  obtain ⟨⟨hpu1, hpu2⟩, ⟨huu1, huu2⟩, ⟨hud1, hud2⟩⟩ := binomialParams_mem_Icc θ
  have hb1 := ennreal_ofReal_bounds (w := (binomialParams θ).1 * (binomialParams θ).2.1)
    (by nlinarith) (by nlinarith)
  have hb2 := ennreal_ofReal_bounds (w := (binomialParams θ).1 * (1 - (binomialParams θ).2.1))
    (by nlinarith) (by nlinarith)
  have hb3 := ennreal_ofReal_bounds (w := (1 - (binomialParams θ).1) * (binomialParams θ).2.2)
    (by nlinarith) (by nlinarith)
  have hb4 := ennreal_ofReal_bounds (w := (1 - (binomialParams θ).1) * (1 - (binomialParams θ).2.2))
    (by nlinarith) (by nlinarith)
  refine ⟨1 / 4, 9 / 4, by norm_num, Measure.le_iff.mpr fun s _ ↦ ?_,
    Measure.le_iff.mpr fun s _ ↦ ?_⟩
  · rw [Measure.coe_nnreal_smul_apply, ENNReal.coe_div (by norm_num : (4 : ℝ≥0) ≠ 0),
      ENNReal.coe_one, ENNReal.coe_ofNat]
    simp only [binomialRefProb, binomialQ, binomialMeasure, add_apply, smul_apply,
      smul_eq_mul, mul_add, ← mul_assoc, show (1 / 2 : ℝ) * (1 / 2) = 1 / 4 by norm_num,
      show (1 / 2 : ℝ) * (1 - 1 / 2) = 1 / 4 by norm_num,
      show (1 - 1 / 2 : ℝ) * (1 / 2) = 1 / 4 by norm_num,
      show (1 - 1 / 2 : ℝ) * (1 - 1 / 2) = 1 / 4 by norm_num]
    gcongr; exacts [hb1.1, hb2.1, hb3.1, hb4.1]
  · rw [Measure.coe_nnreal_smul_apply, ENNReal.coe_div (by norm_num : (4 : ℝ≥0) ≠ 0),
      ENNReal.coe_ofNat]
    simp only [binomialRefProb, binomialQ, binomialMeasure, add_apply, smul_apply,
      smul_eq_mul, mul_add, ← mul_assoc, show (1 / 2 : ℝ) * (1 / 2) = 1 / 4 by norm_num,
      show (1 / 2 : ℝ) * (1 - 1 / 2) = 1 / 4 by norm_num,
      show (1 - 1 / 2 : ℝ) * (1 / 2) = 1 / 4 by norm_num,
      show (1 - 1 / 2 : ℝ) * (1 - 1 / 2) = 1 / 4 by norm_num]
    gcongr; exacts [hb1.2, hb2.2, hb3.2, hb4.2]

/-- Bounded-density ratio equivalence for the 4-model independent subfamily `binomialQ0`. -/
theorem binomialQ0_boundedDensityRatio : BoundedDensityRatio binomialRefProb binomialQ0 :=
  fun k ↦ binomialQ_boundedDensityRatio (indepEmbed k)

/-- Independence of `{ω.1 = true}` and `{ω.2 = true}` under every `binomialQ0 k`, characterizing
`Θ⁰` inside `Θ`. -/
theorem binomialQ0_independent :
    (∀ k : Fin 4,
      binomialQ0 k ({ω : BinomialOmega | ω.1 = true} ∩ {ω : BinomialOmega | ω.2 = true}) =
        binomialQ0 k {ω : BinomialOmega | ω.1 = true} *
          binomialQ0 k {ω : BinomialOmega | ω.2 = true}) ∧
      ∀ θ : Fin 8,
        (binomialQ θ ({ω : BinomialOmega | ω.1 = true} ∩ {ω : BinomialOmega | ω.2 = true}) =
          binomialQ θ {ω : BinomialOmega | ω.1 = true} *
            binomialQ θ {ω : BinomialOmega | ω.2 = true}) ↔ θ ∈ Set.range indepEmbed := by
  have h_iff : ∀ θ : Fin 8,
      (binomialQ θ ({ω : BinomialOmega | ω.1 = true} ∩ {ω : BinomialOmega | ω.2 = true}) =
        binomialQ θ {ω : BinomialOmega | ω.1 = true} *
          binomialQ θ {ω : BinomialOmega | ω.2 = true}) ↔
        (binomialParams θ).2.1 = (binomialParams θ).2.2 := fun θ ↦ by
    obtain ⟨hpu, hpuu, hpud⟩ := binomialParams_mem_unit θ
    have hat := binomialMeasure_real_atoms hpu hpuu hpud
    have h_up : ({ω : BinomialOmega | ω.1 = true} : Set _) = {(true, true)} ∪ {(true, false)} := by
      ext ⟨a, b⟩; cases a <;> cases b <;> simp
    have h_u2 : ({ω : BinomialOmega | ω.2 = true} : Set _) = {(true, true)} ∪ {(false, true)} := by
      ext ⟨a, b⟩; cases a <;> cases b <;> simp
    have h_uu : ({ω : BinomialOmega | ω.1 = true} ∩ {ω | ω.2 = true} : Set _) = {(true, true)} := by
      ext ⟨a, b⟩; cases a <;> cases b <;> simp
    rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
      (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)), ENNReal.toReal_mul]
    change (binomialQ θ).real _ = (binomialQ θ).real _ * (binomialQ θ).real _ ↔ _
    rw [h_uu, h_up, h_u2, measureReal_union (by simp) MeasurableSet.of_discrete,
      measureReal_union (by simp) MeasurableSet.of_discrete, binomialQ_def, hat.1, hat.2.1,
      hat.2.2.1]
    fin_cases θ <;> simp [binomialParams] <;> norm_num
  refine ⟨fun k ↦ (h_iff (indepEmbed k)).mpr
      (by fin_cases k <;> simp [indepEmbed_def, binomialParams]),
    fun θ ↦ (h_iff θ).trans ?_⟩
  fin_cases θ <;> simp [binomialParams, indepEmbed_def] <;> norm_num

private lemma lpOrthantVsup_lpMeasConst {Θ : Type*} [Finite Θ] [Nonempty Θ]
    (m : MeasurableSpace BinomialOmega) (v : Θ → EuclideanSpace ℝ (Fin 2)) :
    lpOrthantVsup binomialRefProb (fun θ ↦ lpMeasConst (p := 1) m binomialRefProb (v θ)) =
      lpMeasConst (p := 1) m binomialRefProb (PointedCone.orthantVsup v) := by
  let _ := Fintype.ofFinite Θ
  refine Subtype.ext (Lp.ext ?_)
  filter_upwards [lpOrthantVsup_coeFn_ae binomialRefProb
      (fun θ ↦ lpMeasConst (p := 1) m binomialRefProb (v θ)),
    ae_all_iff.mpr fun θ ↦ lpMeasConst_ae_eq (p := 1) m binomialRefProb (v θ),
    lpMeasConst_ae_eq (p := 1) m binomialRefProb (PointedCone.orthantVsup v)] with ω hsup hθ hc
  rw [hsup, hc]; exact congrArg PointedCone.orthantVsup (funext hθ)

private lemma lpOrthantVsup_binomialStep1 {Θ : Type*} [Finite Θ] [Nonempty Θ]
    (uVal dVal : Θ → EuclideanSpace ℝ (Fin 2)) :
    lpOrthantVsup binomialRefProb (fun θ ↦ binomialStep1 (uVal θ) (dVal θ)) =
      binomialStep1 (PointedCone.orthantVsup uVal) (PointedCone.orthantVsup dVal) := by
  let _ := Fintype.ofFinite Θ
  refine Subtype.ext (Lp.ext ?_)
  filter_upwards [lpOrthantVsup_coeFn_ae binomialRefProb
      (fun θ ↦ binomialStep1 (uVal θ) (dVal θ)),
    ae_all_iff.mpr fun θ ↦ coeFn_binomialStep1_ae (uVal θ) (dVal θ),
    coeFn_binomialStep1_ae (PointedCone.orthantVsup uVal) (PointedCone.orthantVsup dVal)]
    with ω hsup hθ hstep
  rw [hsup, hstep, congrArg PointedCone.orthantVsup (funext hθ)]; cases ω.1 <;> simp

private lemma binomialParams_surj {a b c : ℝ}
    (ha : a = 1 / 4 ∨ a = 1 / 2) (hb : b = 1 / 2 ∨ b = 3 / 4) (hc : c = 1 / 2 ∨ c = 3 / 4) :
    ∃ θ : Fin 8, binomialParams θ = (a, b, c) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl
  exacts [⟨0, rfl⟩, ⟨5, rfl⟩, ⟨6, rfl⟩, ⟨7, rfl⟩, ⟨4, rfl⟩, ⟨3, rfl⟩, ⟨2, rfl⟩, ⟨1, rfl⟩]

private lemma binomialParams_cases (θ : Fin 8) :
    ((binomialParams θ).1 = 1 / 4 ∨ (binomialParams θ).1 = 1 / 2) ∧
      ((binomialParams θ).2.1 = 1 / 2 ∨ (binomialParams θ).2.1 = 3 / 4) ∧
      ((binomialParams θ).2.2 = 1 / 2 ∨ (binomialParams θ).2.2 = 3 / 4) := by
  fin_cases θ <;> simp [binomialParams]

/-- The 8-model family `binomialQ` satisfies `IsPreorderRectangular` over `binomialFiltration`
with respect to `ProperCone.nonnegOrthant (Fin 2)`. -/
theorem binomialQ_isPreorderRectangular :
    IsPreorderRectangular 2 binomialFiltration binomialQ_boundedDensityRatio
      (ProperCone.nonnegOrthant (Fin 2)).toPointedCone := by
  let C := (ProperCone.nonnegOrthant (Fin 2)).toPointedCone
  have hCm : MeasurableSet (C : Set (EuclideanSpace ℝ (Fin 2))) :=
    (ProperCone.nonnegOrthant (Fin 2)).isClosed.measurableSet
  have hsel : ∀ s ≤ 2, ∀ Y : Fin 8 →
      lpMeas (EuclideanSpace ℝ (Fin 2)) ℝ (binomialFiltration s) 1 binomialRefProb,
      lpOrthantVsup binomialRefProb Y ∈ lpVsupSet (binomialFiltration s) binomialRefProb C Y :=
    fun _ _ _ ↦ mem_lpVsupSet_iff.mpr (lpIsVectorSup_nonnegOrthant_iff.mpr rfl)
  rw [isPreorderRectangular_iff_selector binomialQ_boundedDensityRatio hCm hsel]
  intro t ht X
  match t with
  | 0 =>
    let f : BinomialOmega → EuclideanSpace ℝ (Fin 2) :=
      ((X : Lp (EuclideanSpace ℝ (Fin 2)) 1 binomialRefProb) : BinomialOmega → _)
    let eU : ℝ → EuclideanSpace ℝ (Fin 2) := fun puu ↦
      puu • f (true, true) + (1 - puu) • f (true, false)
    let eD : ℝ → EuclideanSpace ℝ (Fin 2) := fun pud ↦
      pud • f (false, true) + (1 - pud) • f (false, false)
    have hce1 : (fun θ : Fin 8 ↦ condExpQ binomialFiltration binomialQ_boundedDensityRatio θ 1
        (X : Lp (EuclideanSpace ℝ (Fin 2)) 1 binomialRefProb)) =
        fun θ ↦ binomialStep1 (eU (binomialParams θ).2.1) (eD (binomialParams θ).2.2) := by
      funext θ; obtain ⟨hpu, hpuu, hpud⟩ := binomialParams_mem_unit θ
      exact condExpQ_binomial_one binomialQ_boundedDensityRatio θ rfl hpu hpuu hpud
        Filter.EventuallyEq.rfl
    have hce0_step : (fun θ : Fin 8 ↦ condExpQ binomialFiltration binomialQ_boundedDensityRatio θ 0
        ((binomialStep1 (PointedCone.orthantVsup fun θ' : Fin 8 ↦ eU (binomialParams θ').2.1)
          (PointedCone.orthantVsup fun θ' : Fin 8 ↦ eD (binomialParams θ').2.2) :
          lpMeas (EuclideanSpace ℝ (Fin 2)) ℝ (binomialFiltration 1) 1 binomialRefProb) :
          Lp (EuclideanSpace ℝ (Fin 2)) 1 binomialRefProb)) =
        fun θ ↦ lpMeasConst (binomialFiltration 0) binomialRefProb
          ((binomialParams θ).1 •
              PointedCone.orthantVsup (fun θ' : Fin 8 ↦ eU (binomialParams θ').2.1) +
            (1 - (binomialParams θ).1) •
              PointedCone.orthantVsup (fun θ' : Fin 8 ↦ eD (binomialParams θ').2.2)) := by
      funext θ; obtain ⟨hpu, hpuu, hpud⟩ := binomialParams_mem_unit θ
      exact condExpQ_binomial_zero_step1 binomialQ_boundedDensityRatio θ rfl hpu hpuu hpud _ _
    have hce0_dir : (fun θ : Fin 8 ↦ condExpQ binomialFiltration binomialQ_boundedDensityRatio θ 0
        (X : Lp (EuclideanSpace ℝ (Fin 2)) 1 binomialRefProb)) =
        fun θ ↦ lpMeasConst (binomialFiltration 0) binomialRefProb
          ((binomialParams θ).1 • eU (binomialParams θ).2.1 +
            (1 - (binomialParams θ).1) • eD (binomialParams θ).2.2) := by
      funext θ; obtain ⟨hpu, hpuu, hpud⟩ := binomialParams_mem_unit θ
      rw [condExpQ_binomial_zero binomialQ_boundedDensityRatio θ rfl hpu hpuu hpud
        Filter.EventuallyEq.rfl]
      congr 1; simp only [eU, eD, smul_add, smul_smul, add_assoc]; rfl
    rw [hce1, lpOrthantVsup_binomialStep1, hce0_step, hce0_dir, lpOrthantVsup_lpMeasConst,
      lpOrthantVsup_lpMeasConst, lpConeLe_lpMeasConst_iff, PointedCone.nonnegOrthant_coneLe_iff]
    intro i; rw [PointedCone.orthantVsup_apply_le_iff]; intro θ
    obtain ⟨θu, -, hθu⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun θ' : Fin 8 ↦ (eU (binomialParams θ').2.1).ofLp i)
    obtain ⟨θd, -, hθd⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun θ' : Fin 8 ↦ (eD (binomialParams θ').2.2).ofLp i)
    obtain ⟨θs, hθs⟩ := binomialParams_surj (binomialParams_cases θ).1
      (binomialParams_cases θu).2.1 (binomialParams_cases θd).2.2
    have h_eq : ((binomialParams θ).1 •
          PointedCone.orthantVsup (fun θ' : Fin 8 ↦ eU (binomialParams θ').2.1) +
        (1 - (binomialParams θ).1) •
          PointedCone.orthantVsup (fun θ' : Fin 8 ↦ eD (binomialParams θ').2.2)).ofLp i =
        ((binomialParams θs).1 • eU (binomialParams θs).2.1 +
          (1 - (binomialParams θs).1) • eD (binomialParams θs).2.2).ofLp i := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PointedCone.orthantVsup_apply,
        hθu, hθd, congrArg Prod.fst hθs, congrArg (fun p ↦ p.2.1) hθs,
        congrArg (fun p ↦ p.2.2) hθs]
    rw [h_eq]
    exact PointedCone.apply_le_orthantVsup_apply (fun θ' : Fin 8 ↦
      (binomialParams θ').1 • eU (binomialParams θ').2.1 +
        (1 - (binomialParams θ').1) • eD (binomialParams θ').2.2) θs i
  | 1 =>
    have hce2 : (fun θ' : Fin 8 ↦ condExpQ binomialFiltration binomialQ_boundedDensityRatio θ' 2
        (X : Lp _ 1 binomialRefProb)) = fun _ ↦ X :=
      funext fun θ' ↦ condExpQ_self binomialQ_boundedDensityRatio θ' 2 X
    have hconst_sup : lpOrthantVsup binomialRefProb (fun _ : Fin 8 ↦ X) = X :=
      (lpIsVectorSup_nonnegOrthant_iff.mp
        (lpIsVectorSup_iff.mpr ⟨fun _ ↦ lpConeLe_refl _ _ _ X, fun _ hA ↦ hA 0⟩)).symm
    rw [hce2, hconst_sup]; exact lpConeLe_refl _ _ _ _
  | _ + 2 => omega

/-! ### Controlled MDP Dynamics Generating the Two Strategies and Terminal Outcomes -/

/-- Initial constant state `S₀ = 0` in `EuclideanSpace ℝ (Fin 2)`. -/
def binomialS0 : BinomialOmega → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0

/-- Definitional formula for `binomialS0`. -/
lemma binomialS0_def : binomialS0 = fun _ ↦ 0 := by rfl

/-- Evaluation of `binomialS0`. -/
@[simp, grind =] lemma binomialS0_apply (ω : BinomialOmega) : binomialS0 ω = 0 := by rfl

/-- Identity multi-loss function `ℓ(s) = s` on `EuclideanSpace ℝ (Fin 2)`. -/
def binomialLoss : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := id

/-- Definitional formula for `binomialLoss`. -/
lemma binomialLoss_def : binomialLoss = id := by rfl

/-- Evaluation of `binomialLoss`. -/
@[simp, grind =]
lemma binomialLoss_apply (s : EuclideanSpace ℝ (Fin 2)) : binomialLoss s = s := by rfl

/-- One-step admissible control sets: `binomialFiltration 0`-measurable controls at `t = 0` and
`{fun _ ↦ true}` for `t ≥ 1`. -/
def binomialAdmStep :
    ℕ → (BinomialOmega → EuclideanSpace ℝ (Fin 2)) → Set (BinomialOmega → Bool)
  | 0, _ => {u | Measurable[binomialFiltration 0] u}
  | _ + 1, _ => {fun _ ↦ true}

/-- Because `binomialFiltration 0 = ⊥`, `binomialAdmStep 0 S` consists of the two constant
controls `fun _ ↦ true` and `fun _ ↦ false`. -/
theorem binomialAdmStep_zero_eq (S : BinomialOmega → EuclideanSpace ℝ (Fin 2)) :
    binomialAdmStep 0 S = {fun _ ↦ true, fun _ ↦ false} := by
  ext u
  change Measurable[binomialFiltration 0] u ↔ u = (fun _ ↦ true) ∨ u = (fun _ ↦ false)
  rw [binomialFiltration_zero]
  refine ⟨fun hu ↦ ?_, fun h ↦ by rcases h with rfl | rfl <;> exact measurable_const⟩
  rcases MeasurableSpace.measurableSet_bot_iff.mp (hu MeasurableSet.of_discrete :
    MeasurableSet[⊥] (u ⁻¹' {u (true, true)})) with hemp | huniv
  · exact absurd (rfl : u (true, true) = u (true, true))
      (Set.eq_empty_iff_forall_notMem.mp hemp (true, true))
  · cases hval : u (true, true)
    · exact Or.inr (funext fun ω ↦ show ω ∈ u ⁻¹' {false} by rw [← hval, huniv]; trivial)
    · exact Or.inl (funext fun ω ↦ show ω ∈ u ⁻¹' {true} by rw [← hval, huniv]; trivial)

/-- For `t ≥ 1`, `binomialAdmStep (n + 1) S = {fun _ ↦ true}`. -/
@[simp] lemma binomialAdmStep_succ (n : ℕ) (S : BinomialOmega → EuclideanSpace ℝ (Fin 2)) :
    binomialAdmStep (n + 1) S = {fun _ ↦ true} := by rfl

/-- Controlled transition `binomialF` on `EuclideanSpace ℝ (Fin 2)` with binary control & shock. -/
def binomialF : ℕ → EuclideanSpace ℝ (Fin 2) → Bool → Bool → EuclideanSpace ℝ (Fin 2)
  | 0, _, act, z₁ =>
      if act then (if z₁ then !₂[1, 0] else !₂[2, 0]) else (if z₁ then !₂[3, 0] else !₂[4, 0])
  | 1, s₁, _, z₂ =>
      if s₁ = !₂[1, 0] then (if z₂ then !₂[8, 0] else !₂[0, 8])
      else if s₁ = !₂[2, 0] then (if z₂ then !₂[0, 0] else !₂[8, 8])
      else if s₁ = !₂[3, 0] then (if z₂ then !₂[0, 8] else !₂[0, 0])
      else (if z₂ then !₂[6, 0] else !₂[6, 8])
  | _ + 2, s, _, _ => s

/-- Borel measurability of `binomialF` at every step. -/
theorem measurable_binomialF (s : ℕ) :
    Measurable (fun p : EuclideanSpace ℝ (Fin 2) × Bool × Bool ↦ binomialF s p.1 p.2.1 p.2.2) := by
  have hm_z2 (a b : EuclideanSpace ℝ (Fin 2)) :
      Measurable (fun p : EuclideanSpace ℝ (Fin 2) × Bool × Bool ↦ if p.2.2 then a else b) :=
    Measurable.ite ((measurable_snd.comp measurable_snd) (measurableSet_singleton true))
      measurable_const measurable_const
  match s with
  | 0 =>
    exact Measurable.ite ((measurable_fst.comp measurable_snd) (measurableSet_singleton true))
      (hm_z2 !₂[1, 0] !₂[2, 0]) (hm_z2 !₂[3, 0] !₂[4, 0])
  | 1 =>
    exact Measurable.ite (measurable_fst (measurableSet_singleton !₂[1, 0]))
      (hm_z2 !₂[8, 0] !₂[0, 8])
      (Measurable.ite (measurable_fst (measurableSet_singleton !₂[2, 0]))
        (hm_z2 !₂[0, 0] !₂[8, 8])
        (Measurable.ite (measurable_fst (measurableSet_singleton !₂[3, 0]))
          (hm_z2 !₂[0, 8] !₂[0, 0]) (hm_z2 !₂[6, 0] !₂[6, 8])))
  | n + 2 => exact measurable_fst

/-- Strategy `φ` choosing `true` at `t = 0`. -/
def binomialStratPhi : ℕ → BinomialOmega → Bool := fun _ _ ↦ true

/-- Strategy `ψ` choosing `false` at `t = 0` and `true` thereafter. -/
def binomialStratPsi : ℕ → BinomialOmega → Bool := consControl 0 (fun _ ↦ false) binomialStratPhi

/-- Exact characterization of two-period admissible strategies from `(0, binomialS0)`, witnessing
that `binomialStratPhi` and `binomialStratPsi` exhaust all admissible two-period rollouts. -/
theorem isAdmissibleFrom_binomial_iff (π : ℕ → BinomialOmega → Bool) :
    (IsAdmissibleFrom binomialAdmStep binomialF binomialZ 2 0 binomialS0 π ↔
      (π 0 = (fun _ ↦ true) ∨ π 0 = (fun _ ↦ false)) ∧ π 1 = fun _ ↦ true) ∧
      IsAdmissibleFrom binomialAdmStep binomialF binomialZ 2 0 binomialS0 binomialStratPhi ∧
      IsAdmissibleFrom binomialAdmStep binomialF binomialZ 2 0 binomialS0 binomialStratPsi := by
  have hiff : ∀ ρ, IsAdmissibleFrom binomialAdmStep binomialF binomialZ 2 0 binomialS0 ρ ↔
      (ρ 0 = (fun _ ↦ true) ∨ ρ 0 = (fun _ ↦ false)) ∧ ρ 1 = fun _ ↦ true := fun ρ ↦ by
    rw [isAdmissibleFrom_iff]
    refine ⟨fun h ↦ ⟨by simpa [rollout_zero, binomialAdmStep_zero_eq] using h 0 (by omega),
      by simpa [binomialAdmStep_succ] using h 1 (by omega)⟩, fun ⟨h0, h1⟩ n hn ↦ ?_⟩
    match n with
    | 0 => simpa [rollout_zero, binomialAdmStep_zero_eq] using h0
    | 1 => simpa [binomialAdmStep_succ] using h1
    | _ + 2 => omega
  exact ⟨hiff π, (hiff _).mpr ⟨Or.inl rfl, rfl⟩,
    (hiff _).mpr ⟨Or.inr (by simp [binomialStratPsi]),
      by rw [binomialStratPsi, consControl_of_ne (by decide)]; rfl⟩⟩

private lemma vec2_ne {a₁ b₁ a₂ b₂ : ℝ} (h : a₁ ≠ a₂ ∨ b₁ ≠ b₂) :
    (!₂[a₁, b₁] : EuclideanSpace ℝ (Fin 2)) ≠ !₂[a₂, b₂] := fun heq ↦
  h.elim (fun h0 ↦ h0 (congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) heq))
    (fun h1 ↦ h1 (congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) heq))

/-- Terminal rollout values of `binomialStratPhi` on `(ω¹, ω², ω³, ω⁴)`. -/
theorem rollout_binomialStratPhi_table2 :
    let S₂ := rollout binomialF binomialZ 0 binomialS0 binomialStratPhi 2
    S₂ (true, true) = !₂[8, 0] ∧ S₂ (true, false) = !₂[0, 8] ∧
      S₂ (false, true) = !₂[0, 0] ∧ S₂ (false, false) = !₂[8, 8] := by
  have h21 : (!₂[2, 0] : EuclideanSpace ℝ (Fin 2)) ≠ !₂[1, 0] := vec2_ne (Or.inl (by norm_num))
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [show (2 : ℕ) = 1 + 1 from rfl, binomialF, binomialStratPhi, h21]

/-- Terminal rollout values of `binomialStratPsi` on `(ω¹, ω², ω³, ω⁴)`. -/
theorem rollout_binomialStratPsi_table2 :
    let S₂ := rollout binomialF binomialZ 0 binomialS0 binomialStratPsi 2
    S₂ (true, true) = !₂[0, 8] ∧ S₂ (true, false) = !₂[0, 0] ∧
      S₂ (false, true) = !₂[6, 0] ∧ S₂ (false, false) = !₂[6, 8] := by
  have h31 : (!₂[3, 0] : EuclideanSpace ℝ (Fin 2)) ≠ !₂[1, 0] := vec2_ne (Or.inl (by norm_num))
  have h32 : (!₂[3, 0] : EuclideanSpace ℝ (Fin 2)) ≠ !₂[2, 0] := vec2_ne (Or.inl (by norm_num))
  have h41 : (!₂[4, 0] : EuclideanSpace ℝ (Fin 2)) ≠ !₂[1, 0] := vec2_ne (Or.inl (by norm_num))
  have h42 : (!₂[4, 0] : EuclideanSpace ℝ (Fin 2)) ≠ !₂[2, 0] := vec2_ne (Or.inl (by norm_num))
  have h43 : (!₂[4, 0] : EuclideanSpace ℝ (Fin 2)) ≠ !₂[3, 0] := vec2_ne (Or.inl (by norm_num))
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [show (2 : ℕ) = 1 + 1 from rfl, binomialF, binomialStratPsi,
    h31, h32, h41, h42, h43]

/-! ### Conditional Expectation Tables, Dynamic Suprema, Value Sets, and Pareto Frontier -/

private lemma stronglyMeasurable_binomial2 (g : BinomialOmega → EuclideanSpace ℝ (Fin 2)) :
    StronglyMeasurable[binomialFiltration 2] g := by
  rw [binomialFiltration_add_two 0]
  exact Measurable.of_discrete.stronglyMeasurable

/-- Packaged `L¹(𝔽 2)` terminal loss random vector `S_2^φ`. -/
def binomialTerminalPhi :
    lpMeas (EuclideanSpace ℝ (Fin 2)) ℝ (binomialFiltration 2) 1 binomialRefProb :=
  toLpMeas (binomialFiltration 2) binomialRefProb (stronglyMeasurable_binomial2 _)
    (Integrable.of_finite : Integrable (fun ω ↦ binomialLoss
      (rollout binomialF binomialZ 0 binomialS0 binomialStratPhi 2 ω)) binomialRefProb)

private lemma coeFn_binomialTerminalPhi_ae :
    (((binomialTerminalPhi : lpMeas (EuclideanSpace ℝ (Fin 2)) ℝ (binomialFiltration 2) 1
        binomialRefProb) : Lp (EuclideanSpace ℝ (Fin 2)) 1 binomialRefProb) :
      BinomialOmega → EuclideanSpace ℝ (Fin 2)) =ᵐ[binomialRefProb]
      fun ω ↦ binomialLoss (rollout binomialF binomialZ 0 binomialS0 binomialStratPhi 2 ω) :=
  coeFn_toLpMeas_ae _ _ _ _

/-- Packaged `L¹(𝔽 2)` terminal loss random vector `S_2^ψ`. -/
def binomialTerminalPsi :
    lpMeas (EuclideanSpace ℝ (Fin 2)) ℝ (binomialFiltration 2) 1 binomialRefProb :=
  toLpMeas (binomialFiltration 2) binomialRefProb (stronglyMeasurable_binomial2 _)
    (Integrable.of_finite : Integrable (fun ω ↦ binomialLoss
      (rollout binomialF binomialZ 0 binomialS0 binomialStratPsi 2 ω)) binomialRefProb)

private lemma coeFn_binomialTerminalPsi_ae :
    (((binomialTerminalPsi : lpMeas (EuclideanSpace ℝ (Fin 2)) ℝ (binomialFiltration 2) 1
        binomialRefProb) : Lp (EuclideanSpace ℝ (Fin 2)) 1 binomialRefProb) :
      BinomialOmega → EuclideanSpace ℝ (Fin 2)) =ᵐ[binomialRefProb]
      fun ω ↦ binomialLoss (rollout binomialF binomialZ 0 binomialS0 binomialStratPsi 2 ω) :=
  coeFn_toLpMeas_ae _ _ _ _

/-- Step-1 conditional expectation pairs `(E_1^θ[S_2^φ](u), E_1^θ[S_2^φ](d))` across `θ : Fin 8`. -/
def binomialTable3Step1 : Fin 8 → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)
  | 0 | 4 => (!₂[4, 4], !₂[4, 4]) | 1 | 7 => (!₂[6, 2], !₂[2, 2])
  | 2 | 6 => (!₂[6, 2], !₂[4, 4]) | 3 | 5 => (!₂[4, 4], !₂[2, 2])

/-- Step-0 expectations `E_0^θ[S_2^φ]` across `θ : Fin 8`. -/
def binomialTable3Step0 : Fin 8 → EuclideanSpace ℝ (Fin 2)
  | 0 | 4 => !₂[4, 4] | 1 => !₂[4, 2] | 2 => !₂[5, 3] | 3 => !₂[3, 3]
  | 5 => !₂[5 / 2, 5 / 2] | 6 => !₂[9 / 2, 7 / 2] | 7 => !₂[3, 2]

/-- Exact verification of step-1 and step-0 conditional expectations for strategy `φ`. -/
theorem condExpQ_binomialStratPhi_table3 (θ : Fin 8) :
    condExpQ binomialFiltration binomialQ_boundedDensityRatio θ 1
        (binomialTerminalPhi : Lp _ 1 binomialRefProb) =
      binomialStep1 (binomialTable3Step1 θ).1 (binomialTable3Step1 θ).2 ∧
      condExpQ binomialFiltration binomialQ_boundedDensityRatio θ 0
          (binomialTerminalPhi : Lp _ 1 binomialRefProb) =
        lpMeasConst (binomialFiltration 0) binomialRefProb (binomialTable3Step0 θ) := by
  obtain ⟨hpu, hpuu, hpud⟩ := binomialParams_mem_unit θ
  obtain ⟨htt, htf, hft, hff⟩ := rollout_binomialStratPhi_table2
  refine ⟨?_, ?_⟩
  · rw [condExpQ_binomial_one binomialQ_boundedDensityRatio θ rfl hpu hpuu hpud
      coeFn_binomialTerminalPhi_ae, binomialLoss_apply, binomialLoss_apply, binomialLoss_apply,
      binomialLoss_apply, htt, htf, hft, hff, binomialStep1_eq_iff]
    constructor <;> (ext i; fin_cases i <;> fin_cases θ <;>
      norm_num [binomialParams, binomialTable3Step1])
  · rw [condExpQ_binomial_zero binomialQ_boundedDensityRatio θ rfl hpu hpuu hpud
      coeFn_binomialTerminalPhi_ae, binomialLoss_apply, binomialLoss_apply, binomialLoss_apply,
      binomialLoss_apply, htt, htf, hft, hff, lpMeasConst_binomial_eq_iff]
    ext i; fin_cases i <;> fin_cases θ <;> norm_num [binomialParams, binomialTable3Step0]

/-- Step-1 conditional expectation pairs `(E_1^θ[S_2^ψ](u), E_1^θ[S_2^ψ](d))` across `θ : Fin 8`. -/
def binomialTable4Step1 : Fin 8 → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)
  | 0 | 4 => (!₂[0, 4], !₂[6, 4]) | 1 | 7 => (!₂[0, 6], !₂[6, 2])
  | 2 | 6 => (!₂[0, 6], !₂[6, 4]) | 3 | 5 => (!₂[0, 4], !₂[6, 2])

/-- Step-0 expectations `E_0^θ[S_2^ψ]` across `θ : Fin 8`. -/
def binomialTable4Step0 : Fin 8 → EuclideanSpace ℝ (Fin 2)
  | 0 => !₂[9 / 2, 4] | 1 | 4 => !₂[3, 4] | 2 => !₂[3, 5] | 3 => !₂[3, 3]
  | 5 => !₂[9 / 2, 5 / 2] | 6 => !₂[9 / 2, 9 / 2] | 7 => !₂[9 / 2, 3]

/-- Exact verification of step-1 and step-0 conditional expectations for strategy `ψ`. -/
theorem condExpQ_binomialStratPsi_table4 (θ : Fin 8) :
    condExpQ binomialFiltration binomialQ_boundedDensityRatio θ 1
        (binomialTerminalPsi : Lp _ 1 binomialRefProb) =
      binomialStep1 (binomialTable4Step1 θ).1 (binomialTable4Step1 θ).2 ∧
      condExpQ binomialFiltration binomialQ_boundedDensityRatio θ 0
          (binomialTerminalPsi : Lp _ 1 binomialRefProb) =
        lpMeasConst (binomialFiltration 0) binomialRefProb (binomialTable4Step0 θ) := by
  obtain ⟨hpu, hpuu, hpud⟩ := binomialParams_mem_unit θ
  obtain ⟨htt, htf, hft, hff⟩ := rollout_binomialStratPsi_table2
  refine ⟨?_, ?_⟩
  · rw [condExpQ_binomial_one binomialQ_boundedDensityRatio θ rfl hpu hpuu hpud
      coeFn_binomialTerminalPsi_ae, binomialLoss_apply, binomialLoss_apply, binomialLoss_apply,
      binomialLoss_apply, htt, htf, hft, hff, binomialStep1_eq_iff]
    constructor <;> (ext i; fin_cases i <;> fin_cases θ <;>
      norm_num [binomialParams, binomialTable4Step1])
  · rw [condExpQ_binomial_zero binomialQ_boundedDensityRatio θ rfl hpu hpuu hpud
      coeFn_binomialTerminalPsi_ae, binomialLoss_apply, binomialLoss_apply, binomialLoss_apply,
      binomialLoss_apply, htt, htf, hft, hff, lpMeasConst_binomial_eq_iff]
    ext i; fin_cases i <;> fin_cases θ <;> norm_num [binomialParams, binomialTable4Step0]

private lemma condExpQ_binomialQ0_eq (k : Fin 4) (t : ℕ)
    (X : Lp (EuclideanSpace ℝ (Fin 2)) 1 binomialRefProb) :
    condExpQ binomialFiltration binomialQ0_boundedDensityRatio k t X =
      condExpQ binomialFiltration binomialQ_boundedDensityRatio (indepEmbed k) t X := by
  obtain ⟨c₁, c₂, hc₁, h₁, h₂⟩ := binomialQ_boundedDensityRatio (indepEmbed k)
  rw [condExpQ_eq_condExpLpEquivCLM binomialQ0_boundedDensityRatio k t hc₁ h₁ h₂,
    condExpQ_eq_condExpLpEquivCLM binomialQ_boundedDensityRatio (indepEmbed k) t hc₁ h₁ h₂]
  rfl

private lemma orthantVsup_eq_of_bounds {Θ : Type*} [Finite Θ] [Nonempty Θ]
    {x : Θ → EuclideanSpace ℝ (Fin 2)} {c₀ c₁ : ℝ}
    (hle₀ : ∀ θ, (x θ).ofLp 0 ≤ c₀) (θ₀ : Θ) (hge₀ : c₀ ≤ (x θ₀).ofLp 0)
    (hle₁ : ∀ θ, (x θ).ofLp 1 ≤ c₁) (θ₁ : Θ) (hge₁ : c₁ ≤ (x θ₁).ofLp 1) :
    PointedCone.orthantVsup x = !₂[c₀, c₁] := by
  ext i; fin_cases i
  · exact le_antisymm (PointedCone.orthantVsup_apply_le_iff.mpr hle₀)
      (hge₀.trans (PointedCone.apply_le_orthantVsup_apply x θ₀ 0))
  · exact le_antisymm (PointedCone.orthantVsup_apply_le_iff.mpr hle₁)
      (hge₁.trans (PointedCone.apply_le_orthantVsup_apply x θ₁ 1))

/-- Step-1, nested step-0, and direct step-0 `lpOrthantVsup` evaluations for `φ` and `ψ` under
both `Θ` (`binomialQ`) and `Θ⁰` (`binomialQ0`). -/
theorem binomial_vsup_evaluations :
    let V1_phi_full := lpOrthantVsup binomialRefProb fun θ : Fin 8 ↦
      condExpQ binomialFiltration binomialQ_boundedDensityRatio θ 1
        (binomialTerminalPhi : Lp _ 1 binomialRefProb)
    let V1_phi_indep := lpOrthantVsup binomialRefProb fun k : Fin 4 ↦
      condExpQ binomialFiltration binomialQ0_boundedDensityRatio k 1
        (binomialTerminalPhi : Lp _ 1 binomialRefProb)
    let V1_psi_full := lpOrthantVsup binomialRefProb fun θ : Fin 8 ↦
      condExpQ binomialFiltration binomialQ_boundedDensityRatio θ 1
        (binomialTerminalPsi : Lp _ 1 binomialRefProb)
    let V1_psi_indep := lpOrthantVsup binomialRefProb fun k : Fin 4 ↦
      condExpQ binomialFiltration binomialQ0_boundedDensityRatio k 1
        (binomialTerminalPsi : Lp _ 1 binomialRefProb)
    V1_phi_full = binomialStep1 !₂[6, 4] !₂[4, 4] ∧
      V1_phi_indep = binomialStep1 !₂[6, 4] !₂[4, 4] ∧
      V1_psi_full = binomialStep1 !₂[0, 6] !₂[6, 4] ∧
      V1_psi_indep = binomialStep1 !₂[0, 6] !₂[6, 4] ∧
      lpOrthantVsup binomialRefProb (fun θ : Fin 8 ↦ condExpQ binomialFiltration
        binomialQ_boundedDensityRatio θ 0 (V1_phi_full : Lp _ 1 binomialRefProb)) =
        lpMeasConst (binomialFiltration 0) binomialRefProb !₂[5, 4] ∧
      lpOrthantVsup binomialRefProb (fun k : Fin 4 ↦ condExpQ binomialFiltration
        binomialQ0_boundedDensityRatio k 0 (V1_phi_indep : Lp _ 1 binomialRefProb)) =
        lpMeasConst (binomialFiltration 0) binomialRefProb !₂[5, 4] ∧
      lpOrthantVsup binomialRefProb (fun θ : Fin 8 ↦ condExpQ binomialFiltration
        binomialQ_boundedDensityRatio θ 0 (V1_psi_full : Lp _ 1 binomialRefProb)) =
        lpMeasConst (binomialFiltration 0) binomialRefProb !₂[9 / 2, 5] ∧
      lpOrthantVsup binomialRefProb (fun k : Fin 4 ↦ condExpQ binomialFiltration
        binomialQ0_boundedDensityRatio k 0 (V1_psi_indep : Lp _ 1 binomialRefProb)) =
        lpMeasConst (binomialFiltration 0) binomialRefProb !₂[9 / 2, 5] ∧
      lpOrthantVsup binomialRefProb (fun θ : Fin 8 ↦ condExpQ binomialFiltration
        binomialQ_boundedDensityRatio θ 0 (binomialTerminalPhi : Lp _ 1 binomialRefProb)) =
        lpMeasConst (binomialFiltration 0) binomialRefProb !₂[5, 4] ∧
      lpOrthantVsup binomialRefProb (fun θ : Fin 8 ↦ condExpQ binomialFiltration
        binomialQ_boundedDensityRatio θ 0 (binomialTerminalPsi : Lp _ 1 binomialRefProb)) =
        lpMeasConst (binomialFiltration 0) binomialRefProb !₂[9 / 2, 5] ∧
      lpOrthantVsup binomialRefProb (fun k : Fin 4 ↦ condExpQ binomialFiltration
        binomialQ0_boundedDensityRatio k 0 (binomialTerminalPhi : Lp _ 1 binomialRefProb)) =
        lpMeasConst (binomialFiltration 0) binomialRefProb !₂[4, 4] ∧
      lpOrthantVsup binomialRefProb (fun k : Fin 4 ↦ condExpQ binomialFiltration
        binomialQ0_boundedDensityRatio k 0 (binomialTerminalPsi : Lp _ 1 binomialRefProb)) =
        lpMeasConst (binomialFiltration 0) binomialRefProb !₂[9 / 2, 4] := by
  intro V1_phi_full V1_phi_indep V1_psi_full V1_psi_indep
  have h1_phi_full : V1_phi_full = binomialStep1 !₂[6, 4] !₂[4, 4] := by
    simp only [V1_phi_full, fun θ ↦ (condExpQ_binomialStratPhi_table3 θ).1,
      lpOrthantVsup_binomialStep1, binomialStep1_eq_iff]
    exact ⟨orthantVsup_eq_of_bounds (fun θ ↦ by fin_cases θ <;> norm_num [binomialTable3Step1])
        (1 : Fin 8) (by norm_num [binomialTable3Step1])
        (fun θ ↦ by fin_cases θ <;> norm_num [binomialTable3Step1]) (0 : Fin 8)
        (by norm_num [binomialTable3Step1]),
      orthantVsup_eq_of_bounds (fun θ ↦ by fin_cases θ <;> norm_num [binomialTable3Step1])
        (0 : Fin 8) (by norm_num [binomialTable3Step1])
        (fun θ ↦ by fin_cases θ <;> norm_num [binomialTable3Step1]) (0 : Fin 8)
        (by norm_num [binomialTable3Step1])⟩
  have h1_phi_indep : V1_phi_indep = binomialStep1 !₂[6, 4] !₂[4, 4] := by
    simp only [V1_phi_indep, condExpQ_binomialQ0_eq,
      fun k ↦ (condExpQ_binomialStratPhi_table3 (indepEmbed k)).1,
      lpOrthantVsup_binomialStep1, binomialStep1_eq_iff]
    exact ⟨orthantVsup_eq_of_bounds
        (fun k ↦ by fin_cases k <;> norm_num [indepEmbed_def, binomialTable3Step1])
        (1 : Fin 4) (by norm_num [indepEmbed_def, binomialTable3Step1])
        (fun k ↦ by fin_cases k <;> norm_num [indepEmbed_def, binomialTable3Step1]) (0 : Fin 4)
        (by norm_num [indepEmbed_def, binomialTable3Step1]),
      orthantVsup_eq_of_bounds
        (fun k ↦ by fin_cases k <;> norm_num [indepEmbed_def, binomialTable3Step1])
        (0 : Fin 4) (by norm_num [indepEmbed_def, binomialTable3Step1])
        (fun k ↦ by fin_cases k <;> norm_num [indepEmbed_def, binomialTable3Step1]) (0 : Fin 4)
        (by norm_num [indepEmbed_def, binomialTable3Step1])⟩
  have h1_psi_full : V1_psi_full = binomialStep1 !₂[0, 6] !₂[6, 4] := by
    simp only [V1_psi_full, fun θ ↦ (condExpQ_binomialStratPsi_table4 θ).1,
      lpOrthantVsup_binomialStep1, binomialStep1_eq_iff]
    exact ⟨orthantVsup_eq_of_bounds (fun θ ↦ by fin_cases θ <;> norm_num [binomialTable4Step1])
        (0 : Fin 8) (by norm_num [binomialTable4Step1])
        (fun θ ↦ by fin_cases θ <;> norm_num [binomialTable4Step1]) (1 : Fin 8)
        (by norm_num [binomialTable4Step1]),
      orthantVsup_eq_of_bounds (fun θ ↦ by fin_cases θ <;> norm_num [binomialTable4Step1])
        (0 : Fin 8) (by norm_num [binomialTable4Step1])
        (fun θ ↦ by fin_cases θ <;> norm_num [binomialTable4Step1]) (0 : Fin 8)
        (by norm_num [binomialTable4Step1])⟩
  have h1_psi_indep : V1_psi_indep = binomialStep1 !₂[0, 6] !₂[6, 4] := by
    simp only [V1_psi_indep, condExpQ_binomialQ0_eq,
      fun k ↦ (condExpQ_binomialStratPsi_table4 (indepEmbed k)).1,
      lpOrthantVsup_binomialStep1, binomialStep1_eq_iff]
    exact ⟨orthantVsup_eq_of_bounds
        (fun k ↦ by fin_cases k <;> norm_num [indepEmbed_def, binomialTable4Step1])
        (0 : Fin 4) (by norm_num [indepEmbed_def, binomialTable4Step1])
        (fun k ↦ by fin_cases k <;> norm_num [indepEmbed_def, binomialTable4Step1]) (1 : Fin 4)
        (by norm_num [indepEmbed_def, binomialTable4Step1]),
      orthantVsup_eq_of_bounds
        (fun k ↦ by fin_cases k <;> norm_num [indepEmbed_def, binomialTable4Step1])
        (0 : Fin 4) (by norm_num [indepEmbed_def, binomialTable4Step1])
        (fun k ↦ by fin_cases k <;> norm_num [indepEmbed_def, binomialTable4Step1]) (0 : Fin 4)
        (by norm_num [indepEmbed_def, binomialTable4Step1])⟩
  have hstep_ce (θ : Fin 8) (uVal dVal : EuclideanSpace ℝ (Fin 2)) :
      condExpQ binomialFiltration binomialQ_boundedDensityRatio θ 0
          ((binomialStep1 uVal dVal : lpMeas _ ℝ (binomialFiltration 1) 1 binomialRefProb) :
            Lp _ 1 binomialRefProb) =
        lpMeasConst (binomialFiltration 0) binomialRefProb
          ((binomialParams θ).1 • uVal + (1 - (binomialParams θ).1) • dVal) := by
    obtain ⟨hpu, hpuu, hpud⟩ := binomialParams_mem_unit θ
    exact condExpQ_binomial_zero_step1 binomialQ_boundedDensityRatio θ rfl hpu hpuu hpud uVal dVal
  refine ⟨h1_phi_full, h1_phi_indep, h1_psi_full, h1_psi_indep, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h1_phi_full]; simp only [hstep_ce, lpOrthantVsup_lpMeasConst, lpMeasConst_binomial_eq_iff]
    exact orthantVsup_eq_of_bounds (fun θ ↦ by fin_cases θ <;> norm_num [binomialParams])
      (1 : Fin 8) (by norm_num [binomialParams])
      (fun θ ↦ by fin_cases θ <;> norm_num [binomialParams]) (0 : Fin 8)
      (by norm_num [binomialParams])
  · rw [h1_phi_indep]
    simp only [condExpQ_binomialQ0_eq, hstep_ce, lpOrthantVsup_lpMeasConst,
      lpMeasConst_binomial_eq_iff]
    exact orthantVsup_eq_of_bounds
      (fun k ↦ by fin_cases k <;> norm_num [indepEmbed_def, binomialParams])
      (1 : Fin 4) (by norm_num [indepEmbed_def, binomialParams])
      (fun k ↦ by fin_cases k <;> norm_num [indepEmbed_def, binomialParams]) (0 : Fin 4)
      (by norm_num [indepEmbed_def, binomialParams])
  · rw [h1_psi_full]; simp only [hstep_ce, lpOrthantVsup_lpMeasConst, lpMeasConst_binomial_eq_iff]
    exact orthantVsup_eq_of_bounds (fun θ ↦ by fin_cases θ <;> norm_num [binomialParams])
      (0 : Fin 8) (by norm_num [binomialParams])
      (fun θ ↦ by fin_cases θ <;> norm_num [binomialParams]) (1 : Fin 8)
      (by norm_num [binomialParams])
  · rw [h1_psi_indep]
    simp only [condExpQ_binomialQ0_eq, hstep_ce, lpOrthantVsup_lpMeasConst,
      lpMeasConst_binomial_eq_iff]
    exact orthantVsup_eq_of_bounds
      (fun k ↦ by fin_cases k <;> norm_num [indepEmbed_def, binomialParams])
      (0 : Fin 4) (by norm_num [indepEmbed_def, binomialParams])
      (fun k ↦ by fin_cases k <;> norm_num [indepEmbed_def, binomialParams]) (1 : Fin 4)
      (by norm_num [indepEmbed_def, binomialParams])
  · simp only [fun θ ↦ (condExpQ_binomialStratPhi_table3 θ).2, lpOrthantVsup_lpMeasConst,
      lpMeasConst_binomial_eq_iff]
    exact orthantVsup_eq_of_bounds (fun θ ↦ by fin_cases θ <;> norm_num [binomialTable3Step0])
      (2 : Fin 8) (by norm_num [binomialTable3Step0])
      (fun θ ↦ by fin_cases θ <;> norm_num [binomialTable3Step0]) (0 : Fin 8)
      (by norm_num [binomialTable3Step0])
  · simp only [fun θ ↦ (condExpQ_binomialStratPsi_table4 θ).2, lpOrthantVsup_lpMeasConst,
      lpMeasConst_binomial_eq_iff]
    exact orthantVsup_eq_of_bounds (fun θ ↦ by fin_cases θ <;> norm_num [binomialTable4Step0])
      (0 : Fin 8) (by norm_num [binomialTable4Step0])
      (fun θ ↦ by fin_cases θ <;> norm_num [binomialTable4Step0]) (2 : Fin 8)
      (by norm_num [binomialTable4Step0])
  · simp only [condExpQ_binomialQ0_eq, fun k ↦ (condExpQ_binomialStratPhi_table3 (indepEmbed k)).2,
      lpOrthantVsup_lpMeasConst, lpMeasConst_binomial_eq_iff]
    exact orthantVsup_eq_of_bounds
      (fun k ↦ by fin_cases k <;> norm_num [indepEmbed_def, binomialTable3Step0])
      (0 : Fin 4) (by norm_num [indepEmbed_def, binomialTable3Step0])
      (fun k ↦ by fin_cases k <;> norm_num [indepEmbed_def, binomialTable3Step0]) (0 : Fin 4)
      (by norm_num [indepEmbed_def, binomialTable3Step0])
  · simp only [condExpQ_binomialQ0_eq, fun k ↦ (condExpQ_binomialStratPsi_table4 (indepEmbed k)).2,
      lpOrthantVsup_lpMeasConst, lpMeasConst_binomial_eq_iff]
    exact orthantVsup_eq_of_bounds
      (fun k ↦ by fin_cases k <;> norm_num [indepEmbed_def, binomialTable4Step0])
      (0 : Fin 4) (by norm_num [indepEmbed_def, binomialTable4Step0])
      (fun k ↦ by fin_cases k <;> norm_num [indepEmbed_def, binomialTable4Step0]) (0 : Fin 4)
      (by norm_num [indepEmbed_def, binomialTable4Step0])

/-- The 8-model family `binomialQ` is `$m$-rectangular` (`IsMRectangular`). -/
theorem binomialQ_isMRectangular :
    IsMRectangular 2 binomialFiltration binomialQ_boundedDensityRatio :=
  (isMRectangular_iff_isPreorderRectangular binomialQ_boundedDensityRatio 2).mpr
    binomialQ_isPreorderRectangular

/-- Failure of `IsPreorderRectangular` for the 4-model independent subfamily `binomialQ0`: for
`binomialTerminalPhi`, nested `vsup` gives `!₂[5, 4]` whereas direct `vsup` gives `!₂[4, 4]`. -/
theorem not_binomialQ0_isPreorderRectangular :
    ¬ IsPreorderRectangular 2 binomialFiltration binomialQ0_boundedDensityRatio
      (ProperCone.nonnegOrthant (Fin 2)).toPointedCone := by
  intro hrect
  rw [isPreorderRectangular_iff] at hrect
  have hv := binomial_vsup_evaluations
  have hnest := hv.2.2.2.2.2.1; rw [hv.2.1] at hnest
  have hle := hrect 0 (by norm_num) binomialTerminalPhi _
    (mem_lpVsupSet_iff.mpr (lpIsVectorSup_nonnegOrthant_iff.mpr hv.2.1.symm)) _
    (mem_lpVsupSet_iff.mpr (lpIsVectorSup_nonnegOrthant_iff.mpr hnest.symm)) _
    (mem_lpVsupSet_iff.mpr (lpIsVectorSup_nonnegOrthant_iff.mpr hv.2.2.2.2.2.2.2.2.2.2.1.symm))
  rw [lpConeLe_lpMeasConst_iff, PointedCone.nonnegOrthant_coneLe_iff] at hle
  have h0 := hle 0; norm_num at h0

/-- The 4-model independent subfamily `binomialQ0` is not `$m$-rectangular`. -/
theorem not_binomialQ0_isMRectangular :
    ¬ IsMRectangular 2 binomialFiltration binomialQ0_boundedDensityRatio :=
  fun hM ↦ not_binomialQ0_isPreorderRectangular (IsPreorderRectangular.of_isMRectangular hM 2)

/-- Orthant dynamic supremum selector `fun s X ↦ lpOrthantVsup binomialRefProb X`. -/
def binomialOrthantSel {Θ : Type*} [Finite Θ] [Nonempty Θ] (s : ℕ)
    (X : Θ → lpMeas (EuclideanSpace ℝ (Fin 2)) ℝ (binomialFiltration s) 1 binomialRefProb) :
    lpMeas (EuclideanSpace ℝ (Fin 2)) ℝ (binomialFiltration s) 1 binomialRefProb :=
  lpOrthantVsup binomialRefProb X

/-- Definitional formula for `binomialOrthantSel`. -/
lemma binomialOrthantSel_def {Θ : Type*} [Finite Θ] [Nonempty Θ] (s : ℕ)
    (X : Θ → lpMeas (EuclideanSpace ℝ (Fin 2)) ℝ (binomialFiltration s) 1 binomialRefProb) :
    binomialOrthantSel s X = lpOrthantVsup binomialRefProb X := by rfl

private lemma binomialOrthantSel_mem {Θ : Type*} [Finite Θ] [Nonempty Θ] (s : ℕ)
    (X : Θ → lpMeas (EuclideanSpace ℝ (Fin 2)) ℝ (binomialFiltration s) 1 binomialRefProb) :
    binomialOrthantSel s X ∈ lpVsupSet (binomialFiltration s) binomialRefProb
      (ProperCone.nonnegOrthant (Fin 2)).toPointedCone X :=
  mem_lpVsupSet_iff.mpr (lpIsVectorSup_nonnegOrthant_iff.mpr rfl)

private lemma valueSet_binomial_characterization {Θ : Type*} [Finite Θ] [Nonempty Θ]
    {Q : Θ → Measure BinomialOmega} (hQ : BoundedDensityRatio binomialRefProb Q) :
    valueSet binomialFiltration hQ binomialAdmStep binomialF binomialZ binomialLoss 2
        binomialOrthantSel 0 binomialS0 =
      {lpOrthantVsup binomialRefProb (fun θ ↦
          condExpQ binomialFiltration hQ θ 0
            (binomialTerminalPhi : Lp (EuclideanSpace ℝ (Fin 2)) 1 binomialRefProb)),
        lpOrthantVsup binomialRefProb (fun θ ↦
          condExpQ binomialFiltration hQ θ 0
            (binomialTerminalPsi : Lp (EuclideanSpace ℝ (Fin 2)) 1 binomialRefProb))} := by
  rw [valueSet_lt binomialFiltration hQ binomialAdmStep binomialF binomialZ binomialLoss
    (by norm_num : 0 < 2) binomialOrthantSel binomialS0]
  ext V
  simp only [Nat.sub_zero, Set.mem_insert_iff, Set.mem_singleton_iff, binomialOrthantSel_def]
  change (∃ π, _) ↔ _
  refine ⟨fun ⟨π, hπ, hsm, hint, hV⟩ ↦ ?_, ?_⟩
  · subst hV
    obtain ⟨h0 | h0, h1⟩ := (isAdmissibleFrom_binomial_iff π).1.mp hπ
    · left
      have hroll : rollout binomialF binomialZ 0 binomialS0 π 2 =
          rollout binomialF binomialZ 0 binomialS0 binomialStratPhi 2 := by
        rw [rollout_succ binomialF binomialZ 0 binomialS0 π 1,
          rollout_succ binomialF binomialZ 0 binomialS0 π 0, rollout_zero,
          rollout_succ binomialF binomialZ 0 binomialS0 binomialStratPhi 1,
          rollout_succ binomialF binomialZ 0 binomialS0 binomialStratPhi 0, rollout_zero]
        simp only [Nat.add_zero, h0, h1]; rfl
      rw [show (toLpMeas (binomialFiltration 2) binomialRefProb hsm hint :
          Lp (EuclideanSpace ℝ (Fin 2)) 1 binomialRefProb) =
          (binomialTerminalPhi : Lp (EuclideanSpace ℝ (Fin 2)) 1 binomialRefProb) from Lp.ext
        ((coeFn_toLpMeas_ae _ _ hsm hint).trans ((Filter.EventuallyEq.of_eq
          (congrArg (fun g ω ↦ binomialLoss (g ω)) hroll)).trans
          coeFn_binomialTerminalPhi_ae.symm))]
    · right
      have hroll : rollout binomialF binomialZ 0 binomialS0 π 2 =
          rollout binomialF binomialZ 0 binomialS0 binomialStratPsi 2 := by
        rw [rollout_succ binomialF binomialZ 0 binomialS0 π 1,
          rollout_succ binomialF binomialZ 0 binomialS0 π 0, rollout_zero,
          rollout_succ binomialF binomialZ 0 binomialS0 binomialStratPsi 1,
          rollout_succ binomialF binomialZ 0 binomialS0 binomialStratPsi 0, rollout_zero]
        simp only [Nat.add_zero, h0, h1, binomialStratPsi, consControl_self,
          consControl_of_ne (by decide : (1 : ℕ) ≠ 0)]; rfl
      rw [show (toLpMeas (binomialFiltration 2) binomialRefProb hsm hint :
          Lp (EuclideanSpace ℝ (Fin 2)) 1 binomialRefProb) =
          (binomialTerminalPsi : Lp (EuclideanSpace ℝ (Fin 2)) 1 binomialRefProb) from Lp.ext
        ((coeFn_toLpMeas_ae _ _ hsm hint).trans ((Filter.EventuallyEq.of_eq
          (congrArg (fun g ω ↦ binomialLoss (g ω)) hroll)).trans
          coeFn_binomialTerminalPsi_ae.symm))]
  · rintro (rfl | rfl)
    · exact ⟨binomialStratPhi, (isAdmissibleFrom_binomial_iff binomialStratPhi).2.1,
        stronglyMeasurable_binomial2 _, Integrable.of_finite, rfl⟩
    · exact ⟨binomialStratPsi, (isAdmissibleFrom_binomial_iff binomialStratPsi).2.2,
        stronglyMeasurable_binomial2 _, Integrable.of_finite, rfl⟩

private lemma backwardValueSet_binomial_characterization {Θ : Type*} [Finite Θ] [Nonempty Θ]
    {Q : Θ → Measure BinomialOmega} (hQ : BoundedDensityRatio binomialRefProb Q) :
    backwardValueSet binomialFiltration hQ binomialAdmStep binomialF binomialZ binomialLoss 2
        binomialOrthantSel 0 binomialS0 =
      {lpOrthantVsup binomialRefProb (fun θ ↦ condExpQ binomialFiltration hQ θ 0
          ((lpOrthantVsup binomialRefProb (fun θ' ↦ condExpQ binomialFiltration hQ θ' 1
            (binomialTerminalPhi : Lp (EuclideanSpace ℝ (Fin 2)) 1 binomialRefProb)) :
            lpMeas _ ℝ (binomialFiltration 1) 1 binomialRefProb) :
            Lp (EuclideanSpace ℝ (Fin 2)) 1 binomialRefProb)),
        lpOrthantVsup binomialRefProb (fun θ ↦ condExpQ binomialFiltration hQ θ 0
          ((lpOrthantVsup binomialRefProb (fun θ' ↦ condExpQ binomialFiltration hQ θ' 1
            (binomialTerminalPsi : Lp (EuclideanSpace ℝ (Fin 2)) 1 binomialRefProb)) :
            lpMeas _ ℝ (binomialFiltration 1) 1 binomialRefProb) :
            Lp (EuclideanSpace ℝ (Fin 2)) 1 binomialRefProb))} := by
  have hb2 (S₂ : BinomialOmega → EuclideanSpace ℝ (Fin 2)) :
      backwardValueSet binomialFiltration hQ binomialAdmStep binomialF binomialZ binomialLoss 2
          binomialOrthantSel 2 S₂ =
        {toLpMeas (binomialFiltration 2) binomialRefProb (stronglyMeasurable_binomial2 _)
          (Integrable.of_finite : Integrable (fun ω ↦ binomialLoss (S₂ ω)) binomialRefProb)} := by
    rw [backwardValueSet_ge binomialFiltration hQ binomialAdmStep binomialF binomialZ
      binomialLoss le_rfl binomialOrthantSel S₂]
    ext V
    change (∃ hsm hint, V = toLpMeas (binomialFiltration 2) binomialRefProb hsm hint) ↔ V = _
    refine ⟨fun ⟨hsm, hint, hV⟩ ↦ ?_,
      fun hV ↦ ⟨stronglyMeasurable_binomial2 _, Integrable.of_finite, hV⟩⟩
    subst hV
    exact Subtype.ext (Lp.ext
      ((coeFn_toLpMeas_ae _ _ hsm hint).trans (coeFn_toLpMeas_ae _ _ _ _).symm))
  have hb1 (S₁ : BinomialOmega → EuclideanSpace ℝ (Fin 2)) :
      backwardValueSet binomialFiltration hQ binomialAdmStep binomialF binomialZ binomialLoss 2
          binomialOrthantSel 1 S₁ =
        {lpOrthantVsup binomialRefProb (fun θ ↦ condExpQ binomialFiltration hQ θ 1
          ((toLpMeas (binomialFiltration 2) binomialRefProb (stronglyMeasurable_binomial2 _)
            (Integrable.of_finite : Integrable
              (fun ω ↦ binomialLoss (nextState binomialF binomialZ 1 S₁ (fun _ ↦ true) ω))
              binomialRefProb) : lpMeas _ ℝ (binomialFiltration 2) 1 binomialRefProb) :
            Lp (EuclideanSpace ℝ (Fin 2)) 1 binomialRefProb))} := by
    rw [backwardValueSet_lt binomialFiltration hQ binomialAdmStep binomialF binomialZ
      binomialLoss (by norm_num : 1 < 2) binomialOrthantSel S₁]
    ext R; simp [oneStepRecSet_def, binomialAdmStep_succ, hb2, binomialOrthantSel_def]
  rw [backwardValueSet_lt binomialFiltration hQ binomialAdmStep binomialF binomialZ
    binomialLoss (by norm_num : 0 < 2) binomialOrthantSel binomialS0]
  ext R; simp only [mem_oneStepRecSet_iff, binomialAdmStep_zero_eq, Set.mem_insert_iff,
    Set.mem_singleton_iff, hb1, binomialOrthantSel_def]
  refine ⟨?_, ?_⟩
  · rintro ⟨u, rfl | rfl, X, rfl, hR⟩
    · exact Or.inl hR
    · exact Or.inr hR
  · rintro (rfl | rfl)
    · exact ⟨fun _ ↦ true, Or.inl rfl, _, rfl, rfl⟩
    · exact ⟨fun _ ↦ false, Or.inr rfl, _, rfl, rfl⟩

/-- Under `Θ` (`binomialQ`), `backwardValueSet` at `t = 0` equals `{!₂[5, 4], !₂[9 / 2, 5]}`. -/
theorem binomial_backwardValueSet_full :
    backwardValueSet binomialFiltration binomialQ_boundedDensityRatio binomialAdmStep binomialF
        binomialZ binomialLoss 2 binomialOrthantSel 0 binomialS0 =
      {lpMeasConst (binomialFiltration 0) binomialRefProb !₂[5, 4],
        lpMeasConst (binomialFiltration 0) binomialRefProb !₂[9 / 2, 5]} := by
  have hv := binomial_vsup_evaluations
  rw [backwardValueSet_binomial_characterization binomialQ_boundedDensityRatio,
    hv.2.2.2.2.1, hv.2.2.2.2.2.2.1]

/-- Under `Θ⁰` (`binomialQ0`), `backwardValueSet` at `t = 0` also equals
`{!₂[5, 4], !₂[9 / 2, 5]}`. -/
theorem binomial_backwardValueSet_indep :
    backwardValueSet binomialFiltration binomialQ0_boundedDensityRatio binomialAdmStep binomialF
        binomialZ binomialLoss 2 binomialOrthantSel 0 binomialS0 =
      {lpMeasConst (binomialFiltration 0) binomialRefProb !₂[5, 4],
        lpMeasConst (binomialFiltration 0) binomialRefProb !₂[9 / 2, 5]} := by
  have hv := binomial_vsup_evaluations
  rw [backwardValueSet_binomial_characterization binomialQ0_boundedDensityRatio,
    hv.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.1]

/-- Strong Bellman principle on the rectangular family `Θ` (`binomialQ`): `valueSet` at `t = 0`
equals `{!₂[5, 4], !₂[9 / 2, 5]}` and coincides with `backwardValueSet`. -/
theorem binomial_valueSet_full :
    valueSet binomialFiltration binomialQ_boundedDensityRatio binomialAdmStep binomialF binomialZ
        binomialLoss 2 binomialOrthantSel 0 binomialS0 =
      {lpMeasConst (binomialFiltration 0) binomialRefProb !₂[5, 4],
        lpMeasConst (binomialFiltration 0) binomialRefProb !₂[9 / 2, 5]} ∧
    valueSet binomialFiltration binomialQ_boundedDensityRatio binomialAdmStep binomialF binomialZ
        binomialLoss 2 binomialOrthantSel 0 binomialS0 =
      backwardValueSet binomialFiltration binomialQ_boundedDensityRatio binomialAdmStep binomialF
        binomialZ binomialLoss 2 binomialOrthantSel 0 binomialS0 := by
  have hv := binomial_vsup_evaluations
  have hval : valueSet binomialFiltration binomialQ_boundedDensityRatio binomialAdmStep binomialF
      binomialZ binomialLoss 2 binomialOrthantSel 0 binomialS0 =
      {lpMeasConst (binomialFiltration 0) binomialRefProb !₂[5, 4],
        lpMeasConst (binomialFiltration 0) binomialRefProb !₂[9 / 2, 5]} := by
    rw [valueSet_binomial_characterization binomialQ_boundedDensityRatio,
      hv.2.2.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.2.2.1]
  exact ⟨hval, hval.trans binomial_backwardValueSet_full.symm⟩

/-- On the non-rectangular subfamily `Θ⁰` (`binomialQ0`), `valueSet` at `t = 0` equals
`{!₂[4, 4], !₂[9 / 2, 4]}`. -/
theorem binomial_valueSet_indep :
    valueSet binomialFiltration binomialQ0_boundedDensityRatio binomialAdmStep binomialF binomialZ
        binomialLoss 2 binomialOrthantSel 0 binomialS0 =
      {lpMeasConst (binomialFiltration 0) binomialRefProb !₂[4, 4],
        lpMeasConst (binomialFiltration 0) binomialRefProb !₂[9 / 2, 4]} := by
  have hv := binomial_vsup_evaluations
  rw [valueSet_binomial_characterization binomialQ0_boundedDensityRatio,
    hv.2.2.2.2.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.2.2.2.2]

/-- On `Θ⁰` (`binomialQ0`), only the weak Bellman inclusions hold and both inclusions
`backwardValueSet ⊂ valueSet + C` and `valueSet ⊂ backwardValueSet - C` are strict. -/
theorem binomial_indep_strict_bellman_inclusions :
    let C := (ProperCone.nonnegOrthant (Fin 2)).toPointedCone
    let V0 := valueSet binomialFiltration binomialQ0_boundedDensityRatio binomialAdmStep binomialF
      binomialZ binomialLoss 2 binomialOrthantSel 0 binomialS0
    let B0 := backwardValueSet binomialFiltration binomialQ0_boundedDensityRatio binomialAdmStep
      binomialF binomialZ binomialLoss 2 binomialOrthantSel 0 binomialS0
    let K0 := (lpMeasCone (binomialFiltration 0) binomialRefProb C : Set _)
    B0 ⊂ V0 + K0 ∧ V0 ⊂ B0 - K0 ∧ V0 ≠ B0 := by
  intro C V0 B0 K0
  have hCm : MeasurableSet (C : Set (EuclideanSpace ℝ (Fin 2))) :=
    (ProperCone.nonnegOrthant (Fin 2)).isClosed.measurableSet
  have hsel : ∀ s ≤ 2, ∀ X : Fin 4 →
      lpMeas (EuclideanSpace ℝ (Fin 2)) ℝ (binomialFiltration s) 1 binomialRefProb,
      binomialOrthantSel s X ∈ lpVsupSet (binomialFiltration s) binomialRefProb C X :=
    fun s _ X ↦ binomialOrthantSel_mem s X
  have hsub1 : B0 ⊆ V0 + K0 :=
    bellman0_1_preLe binomialFiltration binomialQ0_boundedDensityRatio binomialAdmStep binomialF
      binomialZ C hCm binomialLoss 2 binomialOrthantSel binomialOrthantSel hsel hsel 0 binomialS0
  have hsub2 : V0 ⊆ B0 - K0 :=
    bellman0_1_curlyLe binomialFiltration binomialQ0_boundedDensityRatio binomialAdmStep binomialF
      binomialZ C hCm binomialLoss 2 binomialOrthantSel binomialOrthantSel hsel hsel 0 binomialS0
  have h44_V0 : lpMeasConst (binomialFiltration 0) binomialRefProb !₂[4, 4] ∈ V0 := by
    rw [show V0 = _ from binomial_valueSet_indep]; simp
  have h44_nB0 : lpMeasConst (binomialFiltration 0) binomialRefProb !₂[4, 4] ∉ B0 := by
    rw [show B0 = _ from binomial_backwardValueSet_indep]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, lpMeasConst_binomial_eq_iff, not_or]
    exact ⟨vec2_ne (Or.inl (by norm_num)), vec2_ne (Or.inr (by norm_num))⟩
  have h54_B0 : lpMeasConst (binomialFiltration 0) binomialRefProb !₂[5, 4] ∈ B0 := by
    rw [show B0 = _ from binomial_backwardValueSet_indep]; simp
  have h54_nV0 : lpMeasConst (binomialFiltration 0) binomialRefProb !₂[5, 4] ∉ V0 := by
    rw [show V0 = _ from binomial_valueSet_indep]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, lpMeasConst_binomial_eq_iff, not_or]
    exact ⟨vec2_ne (Or.inl (by norm_num)), vec2_ne (Or.inl (by norm_num))⟩
  refine ⟨Set.ssubset_iff_subset_ne.mpr ⟨hsub1, fun heq ↦ h44_nB0 ?_⟩,
    Set.ssubset_iff_subset_ne.mpr ⟨hsub2, fun heq ↦ h54_nV0 ?_⟩,
    fun heq ↦ h44_nB0 (heq ▸ h44_V0)⟩
  · rw [heq]; exact ⟨_, h44_V0, 0, (lpMeasCone _ binomialRefProb C).zero_mem, add_zero _⟩
  · rw [heq]; exact ⟨_, h54_B0, 0, (lpMeasCone _ binomialRefProb C).zero_mem, sub_zero _⟩

/-- Joint non-vacuity and Pareto frontier verification for `bellman1`--`bellman4`: on `binomialQ`,
all dynamic programming hypotheses hold jointly and both `!₂[5, 4]` and `!₂[9 / 2, 5]` are
mutually incomparable `PointedCone.IsVopMinimizer` Pareto-minimal outcomes. -/
theorem binomial_pareto_minimizers_and_nonvacuity :
    let C := (ProperCone.nonnegOrthant (Fin 2)).toPointedCone
    let K0 := lpMeasCone (binomialFiltration 0) binomialRefProb C
    let V0 := valueSet binomialFiltration binomialQ_boundedDensityRatio binomialAdmStep binomialF
      binomialZ binomialLoss 2 binomialOrthantSel 0 binomialS0
    let R0 := oneStepRecSet binomialFiltration binomialQ_boundedDensityRatio binomialAdmStep
      binomialF binomialZ binomialOrthantSel 0 binomialS0
      (valueSet binomialFiltration binomialQ_boundedDensityRatio binomialAdmStep binomialF
        binomialZ binomialLoss 2 binomialOrthantSel 1)
    let B0 := backwardValueSet binomialFiltration binomialQ_boundedDensityRatio binomialAdmStep
      binomialF binomialZ binomialLoss 2 binomialOrthantSel 0 binomialS0
    let vPhi := lpMeasConst (binomialFiltration 0) binomialRefProb (!₂[5, 4] :
      EuclideanSpace ℝ (Fin 2))
    let vPsi := lpMeasConst (binomialFiltration 0) binomialRefProb (!₂[9 / 2, 5] :
      EuclideanSpace ℝ (Fin 2))
    AssumVSup 2 binomialFiltration binomialRefProb C (Fin 8) ∧
      MeasurableSet (C : Set (EuclideanSpace ℝ (Fin 2))) ∧
      (C : ConvexCone ℝ (EuclideanSpace ℝ (Fin 2))).Salient ∧
      IsPreorderRectangular 2 binomialFiltration binomialQ_boundedDensityRatio C ∧
      V0 = R0 ∧ R0 = B0 ∧ K0.IsVopMinimizer V0 id vPhi ∧ K0.IsVopMinimizer V0 id vPsi ∧
      ¬ lpConeLe (binomialFiltration 0) binomialRefProb C vPhi vPsi ∧
      ¬ lpConeLe (binomialFiltration 0) binomialRefProb C vPsi vPhi := by
  intro C K0 V0 R0 B0 vPhi vPsi
  have hCm : MeasurableSet (C : Set (EuclideanSpace ℝ (Fin 2))) :=
    (ProperCone.nonnegOrthant (Fin 2)).isClosed.measurableSet
  have hCsal : (C : ConvexCone ℝ (EuclideanSpace ℝ (Fin 2))).Salient :=
    ProperCone.isSalient_iff_salient_toConvexCone.mp
      (ProperCone.isRegular_nonnegOrthant (Fin 2)).isSalient
  have hsel : ∀ s ≤ 2, ∀ X : Fin 8 →
      lpMeas (EuclideanSpace ℝ (Fin 2)) ℝ (binomialFiltration s) 1 binomialRefProb,
      binomialOrthantSel s X ∈ lpVsupSet (binomialFiltration s) binomialRefProb C X :=
    fun s _ X ↦ binomialOrthantSel_mem s X
  have hb4 := bellman4 binomialFiltration binomialQ_boundedDensityRatio binomialAdmStep binomialF
    binomialZ hCm hCsal binomialLoss 2 binomialQ_isPreorderRectangular binomialOrthantSel
    binomialOrthantSel binomialOrthantSel hsel hsel hsel (by norm_num : 0 < 2) binomialS0
  have hn1 : ¬ lpConeLe (binomialFiltration 0) binomialRefProb C vPhi vPsi := by
    rw [lpConeLe_lpMeasConst_iff, PointedCone.nonnegOrthant_coneLe_iff]
    intro h; have h0 := h 0; norm_num at h0
  have hn2 : ¬ lpConeLe (binomialFiltration 0) binomialRefProb C vPsi vPhi := by
    rw [lpConeLe_lpMeasConst_iff, PointedCone.nonnegOrthant_coneLe_iff]
    intro h; have h1 := h 1; norm_num at h1
  have hV0_eq : V0 = {vPhi, vPsi} := binomial_valueSet_full.1
  refine ⟨fun t _ X ↦ ⟨binomialOrthantSel t X, binomialOrthantSel_mem t X⟩,
    hCm, hCsal, binomialQ_isPreorderRectangular, hb4.1, hb4.2, ?_, ?_, hn1, hn2⟩
  · rw [PointedCone.isVopMinimizer_iff, hV0_eq]
    refine ⟨by simp, fun x hx hle ↦ ?_⟩
    rcases hx with rfl | rfl
    · rfl
    · exact absurd hle hn2
  · rw [PointedCone.isVopMinimizer_iff, hV0_eq]
    refine ⟨by simp, fun x hx hle ↦ ?_⟩
    rcases hx with rfl | rfl
    · exact absurd hle hn1
    · rfl

/-! ### Decoupled Multi-Portfolio Loss and Coordinatewise Conditional Expectation -/

/-- Decoupled multi-portfolio loss `decoupledPortfolioLoss ℓ s = (ℓ₁(s₁), ..., ℓ_d(s_d))` on
`EuclideanSpace ℝ (Fin d)`. -/
def decoupledPortfolioLoss {d : ℕ} (ℓ : Fin d → ℝ → ℝ) (s : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun j ↦ ℓ j (s.ofLp j)

/-- Definitional formula for `decoupledPortfolioLoss`. -/
lemma decoupledPortfolioLoss_def {d : ℕ} (ℓ : Fin d → ℝ → ℝ) (s : EuclideanSpace ℝ (Fin d)) :
    decoupledPortfolioLoss ℓ s = WithLp.toLp 2 fun j ↦ ℓ j (s.ofLp j) := by rfl

/-- Coordinatewise evaluation of `decoupledPortfolioLoss`. -/
@[simp, grind =]
lemma decoupledPortfolioLoss_apply {d : ℕ} (ℓ : Fin d → ℝ → ℝ) (s : EuclideanSpace ℝ (Fin d))
    (j : Fin d) : (decoupledPortfolioLoss ℓ s).ofLp j = ℓ j (s.ofLp j) := by rfl

/-- Coordinatewise `P`-a.e. representation of `condExpQ` applied to
`decoupledPortfolioLoss ℓ ∘ S_T`: the `j`-th coordinate equals `(Q θ)[ℓ_j(S_T^j) | 𝔽 t]`. -/
theorem condExpQ_decoupledPortfolioLoss_coord_ae {Ω Θ : Type*} {m_amb : MeasurableSpace Ω}
    {𝔽 : Filtration ℕ m_amb} {P : Measure[m_amb] Ω} [IsFiniteMeasure P]
    {Q : Θ → Measure[m_amb] Ω} (hQ : BoundedDensityRatio P Q)
    {d : ℕ} (ℓ : Fin d → ℝ → ℝ) {T : ℕ} {S_T : Ω → EuclideanSpace ℝ (Fin d)}
    (hsm : StronglyMeasurable[𝔽 T] (fun ω ↦ decoupledPortfolioLoss ℓ (S_T ω)))
    (hint : Integrable (fun ω ↦ decoupledPortfolioLoss ℓ (S_T ω)) P)
    (θ : Θ) (t : ℕ) (j : Fin d) :
    (fun ω ↦ (((condExpQ 𝔽 hQ θ t
        ((toLpMeas (𝔽 T) P hsm hint : lpMeas (EuclideanSpace ℝ (Fin d)) ℝ (𝔽 T) 1 P) :
          Lp (EuclideanSpace ℝ (Fin d)) 1 P) :
        lpMeas (EuclideanSpace ℝ (Fin d)) ℝ (𝔽 t) 1 P) :
        Lp (EuclideanSpace ℝ (Fin d)) 1 P) ω).ofLp j) =ᵐ[P]
      (Q θ)[fun ω ↦ ℓ j ((S_T ω).ofLp j) | 𝔽 t] := by
  obtain ⟨c₁, c₂, hc₁, h₁, h₂⟩ := hQ θ
  have hQP := Measure.absolutelyContinuous_of_le_smul (c := (c₂ : ℝ≥0∞)) h₂
  have hPQ := Measure.absolutelyContinuous_of_pos_smul_le hc₁ h₁
  let g : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ decoupledPortfolioLoss ℓ (S_T ω)
  let X : Lp (EuclideanSpace ℝ (Fin d)) 1 P :=
    (toLpMeas (𝔽 T) P hsm hint : lpMeas (EuclideanSpace ℝ (Fin d)) ℝ (𝔽 T) 1 P)
  have hg_Q : Integrable g (Q θ) := (hint.smul_measure ENNReal.coe_ne_top).mono_measure h₂
  have hX_ae : (X : Ω → EuclideanSpace ℝ (Fin d)) =ᵐ[Q θ] g :=
    hQP.ae_eq (coeFn_toLpMeas_ae (𝔽 T) P hsm hint)
  have hfun : (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) ∘ g =
      fun x ↦ ℓ j ((S_T x).ofLp j) := by ext x; simp [g, EuclideanSpace.proj]
  have hproj : ∀ᵐ ω ∂Q θ, ((Q θ)[g | 𝔽 t] ω).ofLp j =
      (Q θ)[fun x ↦ ℓ j ((S_T x).ofLp j) | 𝔽 t] ω := by
    filter_upwards [ContinuousLinearMap.comp_condExp_comm (m := 𝔽 t) hg_Q
      (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)] with ω hω
    simpa only [Function.comp_apply, EuclideanSpace.proj, PiLp.proj_apply, hfun] using hω
  have hce_Q : ∀ᵐ ω ∂Q θ, ((Q θ)[(X : Ω → EuclideanSpace ℝ (Fin d)) | 𝔽 t] ω).ofLp j =
      (Q θ)[fun x ↦ ℓ j ((S_T x).ofLp j) | 𝔽 t] ω := by
    filter_upwards [condExp_congr_ae (m := 𝔽 t) hX_ae, hproj] with ω h1 h2
    rw [h1, h2]
  filter_upwards [condExpQ_ae_eq hQ θ t X, hPQ.ae_eq hce_Q] with ω h1 h2
  rw [h1, h2]

/-- At `t = 0` when `𝔽 0 = ⊥` and `Q θ` is a probability measure, the `j`-th coordinate of
`condExpQ 𝔽 hQ θ 0` on `decoupledPortfolioLoss ℓ ∘ S_T` equals `∫ ω, ℓ j ((S_T ω).ofLp j) ∂(Q θ)`
`P`-almost everywhere. -/
theorem condExpQ_decoupledPortfolioLoss_zero_ae {Ω Θ : Type*} {m_amb : MeasurableSpace Ω}
    {𝔽 : Filtration ℕ m_amb} (h𝔽0 : 𝔽 0 = ⊥) {P : Measure[m_amb] Ω} [IsFiniteMeasure P]
    {Q : Θ → Measure[m_amb] Ω} (hQ : BoundedDensityRatio P Q)
    {d : ℕ} (ℓ : Fin d → ℝ → ℝ) {T : ℕ} {S_T : Ω → EuclideanSpace ℝ (Fin d)}
    (hsm : StronglyMeasurable[𝔽 T] (fun ω ↦ decoupledPortfolioLoss ℓ (S_T ω)))
    (hint : Integrable (fun ω ↦ decoupledPortfolioLoss ℓ (S_T ω)) P)
    (θ : Θ) [IsProbabilityMeasure (Q θ)] (j : Fin d) :
    (fun ω ↦ (((condExpQ 𝔽 hQ θ 0
        ((toLpMeas (𝔽 T) P hsm hint : lpMeas (EuclideanSpace ℝ (Fin d)) ℝ (𝔽 T) 1 P) :
          Lp (EuclideanSpace ℝ (Fin d)) 1 P) :
        lpMeas (EuclideanSpace ℝ (Fin d)) ℝ (𝔽 0) 1 P) :
        Lp (EuclideanSpace ℝ (Fin d)) 1 P) ω).ofLp j) =ᵐ[P]
      fun _ ↦ ∫ ω, ℓ j ((S_T ω).ofLp j) ∂(Q θ) := by
  filter_upwards [condExpQ_decoupledPortfolioLoss_coord_ae hQ ℓ hsm hint θ 0 j] with ω hω
  rw [hω, h𝔽0, condExp_bot]

end Papers.arxiv_2407_00266
