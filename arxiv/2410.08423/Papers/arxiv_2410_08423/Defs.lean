module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youngwoo Kwon, Qian Qin, Guanyang Wang,
   Yuchen Wei, "A phase transition in sampling from Restricted Boltzmann Machines",
   arXiv:2410.08423, https://arxiv.org/abs/2410.08423, DOI: https://doi.org/10.1214/25-aap2265.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StatisticalMechanics.LocalSpecification
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Probability.Distributions.Binomial
public import TauCeti.Probability.Kernel.Invariance

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Order.IntermediateValue

/-!
# Restricted Boltzmann Machine Gibbs Sampler and One-Parameter Setup

This module formalizes the core mathematical objects of `arXiv:2410.08423` under standard Lean
axioms:

1. **General Restricted Boltzmann Machines and Alternating Gibbs Sampler** (`Section 1.1`):
   binary bipartite configurations `RBMConfig n n'`, energy `rbmEnergy`, partition function
   `rbmPartition`, Boltzmann distribution `rbmPMF` and `rbmMeasure`, conditional visible and hidden
   Bernoulli layer updates `rbmVisibleUpdatePMF` and `rbmHiddenUpdatePMF`, and the one-step
   alternating Gibbs transition kernel `rbmGibbsKernel`.
2. **One-Parameter Homogeneous Setup and Auxiliary Binomial Chain** (`Section 1.2`):
   homogeneous interaction matrix `homogWeight c n` (`W_{i,j} = c / n`), visible and hidden
   empirical averages `visibleAvg` and `hiddenAvg`, the grid state space `OmegaState n`
   representing `Ω_n = {j / n : j = 0, ..., n}`, the auxiliary binomial Markov transition kernel
   `gibbsKernel c n` (`K_{c,n}`), the stationary distribution `gibbsStationary c n` (`π_{c,n}`),
   detailed balance (`gibbsKernel_isReversible`), and stationarity (`gibbsKernel_invariant`).
3. **Critical Constants, Deterministic Dynamical System, and Mixing Times** (`Sections 1.3 & 2.1`):
   the unique critical root `xStar` solving `x e^x / (1 + e^x) = 1` (`1.25 < xStar < 1.3`), the
   critical threshold `cStar = -1 - xStar - e^{xStar}`, the deterministic map
   `dynMap c x = σ(c x)` (`m_c`), its fixed point `fixedPoint c` (`x_c^* ∈ (0, 1)`), the dynamical
   mixing time `dynMixingTime ε x c` (`\hat{τ}(ε, x, c)`), and the Markov chain total-variation
   mixing times `emixingTime`, `mixingTime` (`τ(ε, K)`), and `tau` (`τ(K) = τ(1/4, K)`).

## Main declarations

- `Papers.arxiv_2410_08423.RBMConfig`, `rbmEnergy`, `rbmPartition`, `rbmPMF`, `rbmMeasure`,
  `rbmGibbsKernel`
- `Papers.arxiv_2410_08423.homogWeight`, `visibleAvg`, `hiddenAvg`, `omegaFinset`, `OmegaState`,
  `gibbsKernel`, `gibbsStationary`, `gibbsKernel_isReversible`, `gibbsKernel_invariant`
- `Papers.arxiv_2410_08423.xStar`, `xStar_spec`, `cStar`, `cStar_relation`, `dynMap`,
  `fixedPoint`, `dynMixingTime`, `emixingTime`, `mixingTime`, `tau`

## Source correspondence

- `RBMv0.tex` (`arXiv:2410.08423`):
  - `\label{eq:rbm}` (lines 102–112): `RBMConfig`, `rbmEnergy`, `rbmPartition`, `rbmPMF`,
    `rbmMeasure`.
  - `\label{alg:gibbs-RBM}`, `\label{eq:hidden update}` (lines
    130–149): `rbmVisibleUpdatePMF`, `rbmHiddenUpdatePMF`, `rbmVisibleUpdatePMF_coord_eq_one`,
    `rbmHiddenUpdatePMF_coord_eq_one`, `rbmGibbsPMF`, `rbmGibbsKernel`.
  - `\label{subsec:setup}`, `\label{eq:picn}` (lines 159–209):
    `matrixL1Norm`, `homogWeight`, `visibleAvg`, `hiddenAvg`, `omegaFinset`, `OmegaState`,
    `gibbsKernel`, `gibbsStationaryWeight`, `gibbsStationaryPMF`, `gibbsStationary`,
    `gibbsStationaryWeight_eq_double_sum`, `gibbsKernel_isReversible`, `gibbsKernel_invariant`.
  - `\label{subsec: main results}`, `\label{eq:c0}` (lines 222–242):
    `emixingTime`, `mixingTime`, `tau`, `existsUnique_xStar`, `xStar`, `xStar_spec`, `cStar`.
  - `\label{sec:general}`, `\label{eq:c00}` (lines 283–296, 982–985): `dynMap`, `fixedPoint`,
    `dynMixingTime`, `cStar_relation`.

## Formalization notes

All definitions and statements hold verbatim as printed in `RBMv0.tex`.
-/

public section

namespace Papers.arxiv_2410_08423

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology unitInterval

/-! ### 1. Logistic sigmoid identities -/

/-- The logistic sigmoid satisfies `σ(x) = e^x / (1 + e^x)`. -/
theorem sigmoid_eq_exp_div (x : ℝ) :
    Real.sigmoid x = Real.exp x / (1 + Real.exp x) := by
  rw [Real.sigmoid_def]
  have h1 : 0 < 1 + Real.exp x := by positivity
  have h2 : 0 < 1 + Real.exp (-x) := by positivity
  rw [inv_eq_iff_eq_inv, ← inv_div]
  field_simp [h1.ne', h2.ne']
  rw [Real.exp_neg]
  field_simp [(Real.exp_pos x).ne']
  ring

/-- Complement identity `1 - σ(x) = 1 / (1 + e^x)` for the logistic sigmoid. -/
theorem one_sub_sigmoid_eq (x : ℝ) :
    1 - Real.sigmoid x = 1 / (1 + Real.exp x) := by
  rw [sigmoid_eq_exp_div]
  have h1 : 0 < 1 + Real.exp x := by positivity
  field_simp [h1.ne']
  ring

/-- Log-odds ratio identity `σ(x) / (1 - σ(x)) = e^x`. -/
theorem sigmoid_div_one_sub (x : ℝ) :
    Real.sigmoid x / (1 - Real.sigmoid x) = Real.exp x := by
  rw [one_sub_sigmoid_eq, sigmoid_eq_exp_div]
  have h1 : 0 < 1 + Real.exp x := by positivity
  field_simp [h1.ne']

/-! ### 2. General RBM distribution and alternating Gibbs sampler -/

/-- Binary configurations `(y_v, y_h)` on `n` visible and `n'` hidden nodes taking values in
`{0, 1}` represented via `Fin 2`. -/
abbrev RBMConfig (n n' : ℕ) : Type := (Fin n → Fin 2) × (Fin n' → Fin 2)

/-- Real `{0, 1}` spin value of a binary state `b : Fin 2`. -/
def bitReal (b : Fin 2) : ℝ := ((b : ℕ) : ℝ)

lemma bitReal_def (b : Fin 2) : bitReal b = ((b : ℕ) : ℝ) := (rfl)

@[simp, grind =] lemma bitReal_zero : bitReal 0 = 0 := by simp [bitReal_def]

@[simp, grind =] lemma bitReal_one : bitReal 1 = 1 := by simp [bitReal_def]

lemma bitReal_nonneg (b : Fin 2) : 0 ≤ bitReal b := by
  fin_cases b <;> simp

lemma bitReal_le_one (b : Fin 2) : bitReal b ≤ 1 := by
  fin_cases b <;> simp

/-- Energy `E_{W,a,b}(y) = -∑_i a_i y(v_i) - ∑_j b_j y(h_j) - ∑_{i,j} y(v_i) W_{ij} y(h_j)` of an
RBM configuration `y`. -/
def rbmEnergy {n n' : ℕ} (W : Matrix (Fin n) (Fin n') ℝ) (a : Fin n → ℝ) (b : Fin n' → ℝ)
    (y : RBMConfig n n') : ℝ :=
  -(∑ i : Fin n, a i * bitReal (y.1 i)) - (∑ j : Fin n', b j * bitReal (y.2 j)) -
    ∑ i : Fin n, ∑ j : Fin n', bitReal (y.1 i) * W i j * bitReal (y.2 j)

lemma rbmEnergy_def {n n' : ℕ} (W : Matrix (Fin n) (Fin n') ℝ) (a : Fin n → ℝ) (b : Fin n' → ℝ)
    (y : RBMConfig n n') :
    rbmEnergy W a b y =
      -(∑ i : Fin n, a i * bitReal (y.1 i)) - (∑ j : Fin n', b j * bitReal (y.2 j)) -
        ∑ i : Fin n, ∑ j : Fin n', bitReal (y.1 i) * W i j * bitReal (y.2 j) := (rfl)

/-- Normalizing constant `Z_{W,a,b} = ∑_y exp(-E_{W,a,b}(y))` of the RBM Boltzmann distribution. -/
noncomputable def rbmPartition {n n' : ℕ} (W : Matrix (Fin n) (Fin n') ℝ) (a : Fin n → ℝ)
    (b : Fin n' → ℝ) : ℝ :=
  ∑ y : RBMConfig n n', Real.exp (-rbmEnergy W a b y)

lemma rbmPartition_def {n n' : ℕ} (W : Matrix (Fin n) (Fin n') ℝ) (a : Fin n → ℝ)
    (b : Fin n' → ℝ) :
    rbmPartition W a b = ∑ y : RBMConfig n n', Real.exp (-rbmEnergy W a b y) := (rfl)

/-- Strict positivity of the RBM partition function `Z_{W,a,b}`. -/
theorem rbmPartition_pos {n n' : ℕ} (W : Matrix (Fin n) (Fin n') ℝ) (a : Fin n → ℝ)
    (b : Fin n' → ℝ) : 0 < rbmPartition W a b :=
  Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty

private lemma hasSum_of_fin_weights {α : Type*} [Fintype α] (w : α → ℝ) (hw : ∀ x, 0 ≤ w x)
    {Z : ℝ} (hZ : ∑ x : α, w x = Z) (hZ_pos : 0 < Z) :
    HasSum (fun x : α ↦ ENNReal.ofReal (Z⁻¹ * w x)) 1 := by
  have hsum : (∑ x : α, ENNReal.ofReal (Z⁻¹ * w x)) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg fun x _ ↦
      mul_nonneg (inv_nonneg.mpr hZ_pos.le) (hw x),
      ← Finset.mul_sum, hZ, inv_mul_cancel₀ hZ_pos.ne', ENNReal.ofReal_one]
  exact hsum ▸ hasSum_fintype _

/-- Probability mass function `P_{W,a,b}` of the RBM with interaction matrix `W` and biases
`a, b`. -/
noncomputable def rbmPMF {n n' : ℕ} (W : Matrix (Fin n) (Fin n') ℝ) (a : Fin n → ℝ)
    (b : Fin n' → ℝ) : PMF (RBMConfig n n') :=
  ⟨fun y ↦ ENNReal.ofReal ((rbmPartition W a b)⁻¹ * Real.exp (-rbmEnergy W a b y)),
    hasSum_of_fin_weights _ (fun _ ↦ (Real.exp_pos _).le) rfl (rbmPartition_pos W a b)⟩

@[simp, grind =] lemma rbmPMF_apply {n n' : ℕ} (W : Matrix (Fin n) (Fin n') ℝ) (a : Fin n → ℝ)
    (b : Fin n' → ℝ) (y : RBMConfig n n') :
    rbmPMF W a b y =
      ENNReal.ofReal ((rbmPartition W a b)⁻¹ * Real.exp (-rbmEnergy W a b y)) := (rfl)

/-- Probability measure `P_{W,a,b}` on `RBMConfig n n'`. -/
noncomputable def rbmMeasure {n n' : ℕ} (W : Matrix (Fin n) (Fin n') ℝ) (a : Fin n → ℝ)
    (b : Fin n' → ℝ) : Measure (RBMConfig n n') :=
  (rbmPMF W a b).toMeasure

lemma rbmMeasure_def {n n' : ℕ} (W : Matrix (Fin n) (Fin n') ℝ) (a : Fin n → ℝ)
    (b : Fin n' → ℝ) : rbmMeasure W a b = (rbmPMF W a b).toMeasure := (rfl)

/-- `rbmMeasure W a b` is a probability measure. -/
instance instIsProbabilityMeasureRbmMeasure {n n' : ℕ} (W : Matrix (Fin n) (Fin n') ℝ)
    (a : Fin n → ℝ) (b : Fin n' → ℝ) : IsProbabilityMeasure (rbmMeasure W a b) := by
  rw [rbmMeasure]; infer_instance

@[simp] lemma rbmMeasure_real_singleton {n n' : ℕ} (W : Matrix (Fin n) (Fin n') ℝ) (a : Fin n → ℝ)
    (b : Fin n' → ℝ) (y : RBMConfig n n') :
    (rbmMeasure W a b).real {y} = (rbmPartition W a b)⁻¹ * Real.exp (-rbmEnergy W a b y) := by
  have hnn : 0 ≤ (rbmPartition W a b)⁻¹ * Real.exp (-rbmEnergy W a b y) :=
    mul_nonneg (inv_nonneg.mpr (rbmPartition_pos W a b).le) (Real.exp_pos _).le
  rw [rbmMeasure, Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y),
    rbmPMF_apply, ENNReal.toReal_ofReal hnn]

/-- Real conditional probability weight of drawing binary vector `yv : Fin n → Fin 2` via
independent Bernoulli draws `Ber(σ(a_i + ∑_j W_{ij} yh_j))`. -/
noncomputable def rbmVisibleWeight {n n' : ℕ} (W : Matrix (Fin n) (Fin n') ℝ) (a : Fin n → ℝ)
    (yh : Fin n' → Fin 2) (yv : Fin n → Fin 2) : ℝ :=
  ∏ i : Fin n,
    let u := a i + ∑ j : Fin n', W i j * bitReal (yh j)
    if yv i = 1 then Real.sigmoid u else 1 - Real.sigmoid u

lemma rbmVisibleWeight_def {n n' : ℕ} (W : Matrix (Fin n) (Fin n') ℝ) (a : Fin n → ℝ)
    (yh : Fin n' → Fin 2) (yv : Fin n → Fin 2) :
    rbmVisibleWeight W a yh yv =
      ∏ i : Fin n,
        let u := a i + ∑ j : Fin n', W i j * bitReal (yh j)
        if yv i = 1 then Real.sigmoid u else 1 - Real.sigmoid u := (rfl)

/-- Real conditional probability weight of drawing binary vector `yh : Fin n' → Fin 2` via
independent Bernoulli draws `Ber(σ(b_j + ∑_i W_{ij} yv_i))`. -/
noncomputable def rbmHiddenWeight {n n' : ℕ} (W : Matrix (Fin n) (Fin n') ℝ) (b : Fin n' → ℝ)
    (yv : Fin n → Fin 2) (yh : Fin n' → Fin 2) : ℝ :=
  ∏ j : Fin n',
    let v := b j + ∑ i : Fin n, W i j * bitReal (yv i)
    if yh j = 1 then Real.sigmoid v else 1 - Real.sigmoid v

lemma rbmHiddenWeight_def {n n' : ℕ} (W : Matrix (Fin n) (Fin n') ℝ) (b : Fin n' → ℝ)
    (yv : Fin n → Fin 2) (yh : Fin n' → Fin 2) :
    rbmHiddenWeight W b yv yh =
      ∏ j : Fin n',
        let v := b j + ∑ i : Fin n, W i j * bitReal (yv i)
        if yh j = 1 then Real.sigmoid v else 1 - Real.sigmoid v := (rfl)

lemma prod_bernoulli_sum_eq_one {m : ℕ} (p : Fin m → ℝ) :
    (∑ z : Fin m → Fin 2, ∏ i : Fin m, if z i = 1 then p i else 1 - p i) = 1 := by
  let g : Fin m → Fin 2 → ℝ := fun i b ↦ if b = 1 then p i else 1 - p i
  have hpi := (Finset.prod_univ_sum (t := fun _ : Fin m ↦ (Finset.univ : Finset (Fin 2)))
    (f := g)).symm
  rw [Fintype.piFinset_univ] at hpi
  refine hpi.trans (Finset.prod_eq_one fun i _ ↦ ?_)
  simp [g, Fin.sum_univ_two]

lemma rbmVisibleWeight_nonneg {n n' : ℕ} (W : Matrix (Fin n) (Fin n') ℝ) (a : Fin n → ℝ)
    (yh : Fin n' → Fin 2) (yv : Fin n → Fin 2) : 0 ≤ rbmVisibleWeight W a yh yv := by
  refine Finset.prod_nonneg fun i _ ↦ ?_
  split_ifs
  · exact Real.sigmoid_nonneg _
  · linarith [Real.sigmoid_le_one (a i + ∑ j : Fin n', W i j * bitReal (yh j))]

lemma rbmHiddenWeight_nonneg {n n' : ℕ} (W : Matrix (Fin n) (Fin n') ℝ) (b : Fin n' → ℝ)
    (yv : Fin n → Fin 2) (yh : Fin n' → Fin 2) : 0 ≤ rbmHiddenWeight W b yv yh := by
  refine Finset.prod_nonneg fun j _ ↦ ?_
  split_ifs
  · exact Real.sigmoid_nonneg _
  · linarith [Real.sigmoid_le_one (b j + ∑ i : Fin n, W i j * bitReal (yv i))]

/-- Conditional visible-layer update PMF given hidden state `yh`. -/
noncomputable def rbmVisibleUpdatePMF {n n' : ℕ} (W : Matrix (Fin n) (Fin n') ℝ) (a : Fin n → ℝ)
    (yh : Fin n' → Fin 2) : PMF (Fin n → Fin 2) :=
  ⟨fun yv ↦ ENNReal.ofReal (rbmVisibleWeight W a yh yv), by
    simpa using hasSum_of_fin_weights (rbmVisibleWeight W a yh) (rbmVisibleWeight_nonneg W a yh)
      (prod_bernoulli_sum_eq_one _) zero_lt_one⟩

/-- Conditional hidden-layer update PMF given visible state `yv`. -/
noncomputable def rbmHiddenUpdatePMF {n n' : ℕ} (W : Matrix (Fin n) (Fin n') ℝ) (b : Fin n' → ℝ)
    (yv : Fin n → Fin 2) : PMF (Fin n' → Fin 2) :=
  ⟨fun yh ↦ ENNReal.ofReal (rbmHiddenWeight W b yv yh), by
    simpa using hasSum_of_fin_weights (rbmHiddenWeight W b yv) (rbmHiddenWeight_nonneg W b yv)
      (prod_bernoulli_sum_eq_one _) zero_lt_one⟩

/-- Visible coordinate marginal law `P(Y_{t+1}(v_i) = 1 | Y_t = y) = σ(a_i + ∑_j W_{ij} y(h_j))`
in Algorithm 1. -/
theorem rbmVisibleUpdatePMF_coord_eq_one {n n' : ℕ} (W : Matrix (Fin n) (Fin n') ℝ)
    (a : Fin n → ℝ) (yh : Fin n' → Fin 2) (i : Fin n) :
    (rbmVisibleUpdatePMF W a yh).toMeasure.real {yv : Fin n → Fin 2 | yv i = 1} =
      Real.sigmoid (a i + ∑ j : Fin n', W i j * bitReal (yh j)) := by
  classical
  let p : Fin n → ℝ := fun k ↦ Real.sigmoid (a k + ∑ j : Fin n', W k j * bitReal (yh j))
  let h : Fin n → Fin 2 → ℝ := fun k q ↦
    (if k = i then bitReal q else 1) * (if q = 1 then p k else 1 - p k)
  have hmeas :
      (rbmVisibleUpdatePMF W a yh).toMeasure.real {yv : Fin n → Fin 2 | yv i = 1} =
        ∑ yv : Fin n → Fin 2, bitReal (yv i) * rbmVisibleWeight W a yh yv := by
    rw [ ← Set.coe_toFinset {yv : Fin n → Fin 2 | yv i = 1}, ← sum_measureReal_singleton]
    have hsing (yv : Fin n → Fin 2) :
        (rbmVisibleUpdatePMF W a yh).toMeasure.real {yv} = rbmVisibleWeight W a yh yv := by
      rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
      exact ENNReal.toReal_ofReal (rbmVisibleWeight_nonneg W a yh yv)
    simp_rw [hsing]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun yv : Fin n → Fin 2 ↦ yv i = 1)]
    have h0 : (∑ yv ∈ Finset.univ.filter (fun yv : Fin n → Fin 2 ↦ ¬ yv i = 1),
        bitReal (yv i) * rbmVisibleWeight W a yh yv) = 0 :=
      Finset.sum_eq_zero fun yv hyv ↦ by
        rcases Fin.exists_fin_two.mp ⟨yv i, rfl⟩ with h0 | h1
        · simp [h0]
        · exact False.elim ((Finset.mem_filter.mp hyv).2 h1)
    rw [h0, add_zero]
    refine (Finset.sum_congr ?_ fun yv hyv ↦ ?_).symm
    · ext yv; simp
    · have h1 : yv i = 1 := Set.mem_toFinset.mp hyv
      rw [h1, bitReal_one, one_mul]
  rw [hmeas]
  have hterm (yv : Fin n → Fin 2) :
      bitReal (yv i) * rbmVisibleWeight W a yh yv = ∏ k : Fin n, h k (yv k) := by
    dsimp [h]
    rw [Finset.prod_mul_distrib,
      Finset.prod_eq_single i (fun k _ hki ↦ by simp [hki])
        (fun hi ↦ False.elim (hi (Finset.mem_univ i)))]
    simp [rbmVisibleWeight_def, p]
  simp_rw [hterm]
  have hpi := (Finset.prod_univ_sum (t := fun _ : Fin n ↦ (Finset.univ : Finset (Fin 2)))
    (f := h)).symm
  rw [Fintype.piFinset_univ] at hpi
  refine hpi.trans ?_
  rw [Finset.prod_eq_single i
    (fun k _ hki ↦ by simp [h, hki, Fin.sum_univ_two])
    (fun hi ↦ False.elim (hi (Finset.mem_univ i)))]
  simp [h, p, Fin.sum_univ_two]

/-- Hidden coordinate marginal law
`P(Y_{t+1}(h_j) = 1 | Y_{t+1}(v) = yv) = σ(b_j + ∑_i W_{ij} yv_i)` in Algorithm 1. -/
theorem rbmHiddenUpdatePMF_coord_eq_one {n n' : ℕ} (W : Matrix (Fin n) (Fin n') ℝ)
    (b : Fin n' → ℝ) (yv : Fin n → Fin 2) (j : Fin n') :
    (rbmHiddenUpdatePMF W b yv).toMeasure.real {yh : Fin n' → Fin 2 | yh j = 1} =
      Real.sigmoid (b j + ∑ i : Fin n, W i j * bitReal (yv i)) := by
  have heq : rbmHiddenUpdatePMF W b yv = rbmVisibleUpdatePMF W.transpose b yv := by
    ext yh; simp [rbmHiddenUpdatePMF, rbmVisibleUpdatePMF, rbmHiddenWeight_def,
      rbmVisibleWeight_def, Matrix.transpose_apply]
  rw [heq]
  simpa [Matrix.transpose_apply] using rbmVisibleUpdatePMF_coord_eq_one W.transpose b yv j

/-- One full alternating Gibbs step PMF: given `y = (y_v, y_h)`, draw `y'_v` from
`rbmVisibleUpdatePMF W a y_h` and then `y'_h` from `rbmHiddenUpdatePMF W b y'_v`. -/
noncomputable def rbmGibbsPMF {n n' : ℕ} (W : Matrix (Fin n) (Fin n') ℝ) (a : Fin n → ℝ)
    (b : Fin n' → ℝ) (y : RBMConfig n n') : PMF (RBMConfig n n') :=
  (rbmVisibleUpdatePMF W a y.2).bind fun yv' ↦
    (rbmHiddenUpdatePMF W b yv').map fun yh' ↦ (yv', yh')

@[simp] lemma rbmGibbsPMF_apply {n n' : ℕ} (W : Matrix (Fin n) (Fin n') ℝ) (a : Fin n → ℝ)
    (b : Fin n' → ℝ) (y y' : RBMConfig n n') :
    rbmGibbsPMF W a b y y' =
      ENNReal.ofReal (rbmVisibleWeight W a y.2 y'.1 * rbmHiddenWeight W b y'.1 y'.2) := by
  classical
  rw [rbmGibbsPMF, PMF.bind_apply, tsum_fintype,
    Finset.sum_eq_single y'.1
      (fun yv _ hyv ↦ by
        rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_zero]
        · simp
        · intro yh _; simp [Prod.ext_iff, hyv.symm])
      (fun h ↦ False.elim (h (Finset.mem_univ _)))]
  rw [PMF.map_apply, tsum_fintype,
    Finset.sum_eq_single y'.2
      (fun yh _ hyh ↦ by simp [Prod.ext_iff, hyh.symm])
      (fun h ↦ False.elim (h (Finset.mem_univ _)))]
  simp only [rbmVisibleUpdatePMF, rbmHiddenUpdatePMF, DFunLike.coe, ↓reduceIte]
  rw [← ENNReal.ofReal_mul (rbmVisibleWeight_nonneg W a y.2 y'.1)]

/-- Markov transition kernel of one alternating Gibbs step on `RBMConfig n n'`. -/
noncomputable def rbmGibbsKernel {n n' : ℕ} (W : Matrix (Fin n) (Fin n') ℝ) (a : Fin n → ℝ)
    (b : Fin n' → ℝ) : Kernel (RBMConfig n n') (RBMConfig n n') :=
  Kernel.ofPMF (rbmGibbsPMF W a b)

lemma rbmGibbsKernel_def {n n' : ℕ} (W : Matrix (Fin n) (Fin n') ℝ) (a : Fin n → ℝ)
    (b : Fin n' → ℝ) : rbmGibbsKernel W a b = Kernel.ofPMF (rbmGibbsPMF W a b) := (rfl)

/-- `rbmGibbsKernel W a b` is a Markov kernel. -/
instance instIsMarkovKernelRbmGibbsKernel {n n' : ℕ} (W : Matrix (Fin n) (Fin n') ℝ)
    (a : Fin n → ℝ) (b : Fin n' → ℝ) : IsMarkovKernel (rbmGibbsKernel W a b) := by
  rw [rbmGibbsKernel]; infer_instance

/-! ### 3. One-parameter homogeneous RBM setup and grid state space `Ω_n` -/

/-- Matrix `ℓ_1` column-sum norm `‖A‖_1 = max_j ∑_i |A_{ij}|`. -/
def matrixL1Norm {n n' : ℕ} [NeZero n'] (A : Matrix (Fin n) (Fin n') ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun j : Fin n' ↦ ∑ i : Fin n, |A i j|

lemma matrixL1Norm_def {n n' : ℕ} [NeZero n'] (A : Matrix (Fin n) (Fin n') ℝ) :
    matrixL1Norm A =
      Finset.univ.sup' Finset.univ_nonempty fun j : Fin n' ↦ ∑ i : Fin n, |A i j| := (rfl)

/-- Homogeneous RBM interaction matrix `W_{i,j} = c / n` on `n × n` bipartite layers. -/
noncomputable def homogWeight (c : ℝ) (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun _ _ ↦ c / (n : ℝ)

@[simp, grind =] lemma homogWeight_apply (c : ℝ) (n : ℕ) (i j : Fin n) :
    homogWeight c n i j = c / (n : ℝ) := (rfl)

/-- Visible-layer empirical average `s_v(y) = n⁻¹ ∑_{i=1}^n y(v_i)`. -/
noncomputable def visibleAvg {n : ℕ} (y : RBMConfig n n) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, bitReal (y.1 i)

lemma visibleAvg_def {n : ℕ} (y : RBMConfig n n) :
    visibleAvg y = (n : ℝ)⁻¹ * ∑ i : Fin n, bitReal (y.1 i) := (rfl)

/-- Hidden-layer empirical average `s_h(y) = n⁻¹ ∑_{j=1}^n y(h_j)`. -/
noncomputable def hiddenAvg {n : ℕ} (y : RBMConfig n n) : ℝ :=
  (n : ℝ)⁻¹ * ∑ j : Fin n, bitReal (y.2 j)

lemma hiddenAvg_def {n : ℕ} (y : RBMConfig n n) :
    hiddenAvg y = (n : ℝ)⁻¹ * ∑ j : Fin n, bitReal (y.2 j) := (rfl)

/-- Visible-layer integer count `∑_{i=1}^n y(v_i) ∈ {0, ..., n}`. -/
def visibleCount {n : ℕ} (y : RBMConfig n n) : ℕ :=
  ∑ i : Fin n, (y.1 i : ℕ)

/-- Hidden-layer integer count `∑_{j=1}^n y(h_j) ∈ {0, ..., n}`. -/
def hiddenCount {n : ℕ} (y : RBMConfig n n) : ℕ :=
  ∑ j : Fin n, (y.2 j : ℕ)

lemma visibleCount_le (n : ℕ) (y : RBMConfig n n) : visibleCount y ≤ n := by
  calc
    visibleCount y ≤ ∑ _i : Fin n, 1 := Finset.sum_le_sum fun i _ ↦ Nat.le_of_lt_succ (y.1 i).2
    _ = n := by simp

lemma hiddenCount_le (n : ℕ) (y : RBMConfig n n) : hiddenCount y ≤ n := by
  calc
    hiddenCount y ≤ ∑ _j : Fin n, 1 := Finset.sum_le_sum fun j _ ↦ Nat.le_of_lt_succ (y.2 j).2
    _ = n := by simp

lemma visibleAvg_eq_count_div {n : ℕ} (y : RBMConfig n n) :
    visibleAvg y = (visibleCount y : ℝ) / (n : ℝ) := by
  simp [visibleAvg_def, visibleCount, bitReal_def, div_eq_inv_mul]

lemma hiddenAvg_eq_count_div {n : ℕ} (y : RBMConfig n n) :
    hiddenAvg y = (hiddenCount y : ℝ) / (n : ℝ) := by
  simp [hiddenAvg_def, hiddenCount, bitReal_def, div_eq_inv_mul]

/-- In the homogeneous zero-bias RBM, `-E_{W,0,0}(y) = c * n * s_v(y) * s_h(y)`. -/
theorem neg_rbmEnergy_homog {n : ℕ} (hn : 0 < n) (c : ℝ) (y : RBMConfig n n) :
    -rbmEnergy (homogWeight c n) 0 0 y = c * (n : ℝ) * visibleAvg y * hiddenAvg y := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [rbmEnergy_def, visibleAvg_def, hiddenAvg_def]
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, neg_zero, sub_zero,
    homogWeight_apply]
  have hsum : (∑ i : Fin n, ∑ j : Fin n, bitReal (y.1 i) * (c / (n : ℝ)) * bitReal (y.2 j)) =
      (c / (n : ℝ)) * (∑ i : Fin n, bitReal (y.1 i)) * (∑ j : Fin n, bitReal (y.2 j)) := by
    rw [Finset.mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj : (∑ i : Fin n, bitReal (y.1 i) * (c / (n : ℝ)) * bitReal (y.2 j)) =
        ∑ i : Fin n, (c / (n : ℝ)) * bitReal (y.2 j) * bitReal (y.1 i) :=
      Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hj, ← Finset.mul_sum]; ring
  rw [hsum]
  field_simp [hn0]
  ring

/-- Finite grid `Ω_n = {j / n : j = 0, ..., n} ⊆ [0, 1]` of empirical layer averages. -/
noncomputable def omegaFinset (n : ℕ) : Finset ℝ := by
  classical
  exact (Finset.range (n + 1)).image fun j : ℕ ↦ (j : ℝ) / (n : ℝ)

@[simp, grind =] lemma mem_omegaFinset {n : ℕ} {x : ℝ} :
    x ∈ omegaFinset n ↔ ∃ j ≤ n, (j : ℝ) / (n : ℝ) = x := by
  classical
  simp only [omegaFinset, Finset.mem_image, Finset.mem_range, Nat.lt_succ_iff]

/-- State space `Ω_n` of the auxiliary Markov chain `(X_t)_{t=0}^∞`. -/
abbrev OmegaState (n : ℕ) : Type := ↥(omegaFinset n)

/-- Canonical grid constructor sending `j : Fin (n + 1)` to `j / n ∈ Ω_n`. -/
noncomputable def ofFinGrid (n : ℕ) (j : Fin (n + 1)) : OmegaState n :=
  ⟨(j : ℝ) / (n : ℝ), mem_omegaFinset.mpr ⟨j, Nat.le_of_lt_succ j.2, rfl⟩⟩

@[simp, grind =] lemma coe_ofFinGrid (n : ℕ) (j : Fin (n + 1)) :
    ((ofFinGrid n j : OmegaState n) : ℝ) = (j : ℝ) / (n : ℝ) := (rfl)

/-- `OmegaState n` is always nonempty (`0 ∈ Ω_n`). -/
instance instNonemptyOmegaState (n : ℕ) : Nonempty (OmegaState n) :=
  ⟨ofFinGrid n 0⟩

lemma ofFinGrid_injective {n : ℕ} (hn : 0 < n) : Function.Injective (ofFinGrid n) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  intro i j hij
  have hval : ((i : ℕ) : ℝ) / (n : ℝ) = ((j : ℕ) : ℝ) / (n : ℝ) := congrArg Subtype.val hij
  exact Fin.ext (Nat.cast_injective ((div_left_inj₀ hn0).mp hval))

lemma ofFinGrid_surjective (n : ℕ) : Function.Surjective (ofFinGrid n) := by
  rintro ⟨x, hx⟩
  obtain ⟨j, hj, rfl⟩ := mem_omegaFinset.mp hx
  exact ⟨⟨j, Nat.lt_succ_of_le hj⟩, rfl⟩

/-- Order-preserving bijection `Fin (n + 1) ≃ OmegaState n` when `n > 0`. -/
noncomputable def finEquivOmega {n : ℕ} (hn : 0 < n) : Fin (n + 1) ≃ OmegaState n :=
  Equiv.ofBijective (ofFinGrid n) ⟨ofFinGrid_injective hn, ofFinGrid_surjective n⟩

@[simp] lemma finEquivOmega_apply {n : ℕ} (hn : 0 < n) (j : Fin (n + 1)) :
    finEquivOmega hn j = ofFinGrid n j := (rfl)

lemma card_omegaState {n : ℕ} (hn : 0 < n) : Fintype.card (OmegaState n) = n + 1 := by
  simpa using (Fintype.card_congr (finEquivOmega hn)).symm

/-- Every grid point `x ∈ Ω_n` lies in `[0, 1]`. -/
theorem coe_mem_Icc {n : ℕ} (x : OmegaState n) : (x : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨j, hj, hxj⟩ := mem_omegaFinset.mp x.2
  rw [← hxj]
  refine ⟨by positivity, ?_⟩
  rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn
  · simp
  · exact (div_le_one (by positivity)).mpr (by exact_mod_cast hj)

lemma coe_nonneg {n : ℕ} (x : OmegaState n) : 0 ≤ (x : ℝ) :=
  (coe_mem_Icc x).1

lemma coe_le_one {n : ℕ} (x : OmegaState n) : (x : ℝ) ≤ 1 :=
  (coe_mem_Icc x).2

/-- Distinct grid points in `Ω_n` (`n > 0`) are separated by at least `1 / n`. -/
theorem one_div_le_abs_sub_of_ne {n : ℕ} (hn : 0 < n) {x x' : OmegaState n} (hne : x ≠ x') :
    1 / (n : ℝ) ≤ |(x : ℝ) - (x' : ℝ)| := by
  obtain ⟨i, rfl⟩ := ofFinGrid_surjective n x
  obtain ⟨j, rfl⟩ := ofFinGrid_surjective n x'
  have hij : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hne (congrArg (ofFinGrid n) (Fin.ext h))
  have h1 : (1 : ℝ) ≤ |(i : ℝ) - (j : ℝ)| := by
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have : ((i : ℕ) : ℝ) + 1 ≤ ((j : ℕ) : ℝ) := by exact_mod_cast hlt
      rw [abs_of_neg (by linarith)]; linarith
    · have : ((j : ℕ) : ℝ) + 1 ≤ ((i : ℕ) : ℝ) := by exact_mod_cast hgt
      rw [abs_of_pos (by linarith)]; linarith
  simp only [coe_ofFinGrid, ← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < n)]
  exact div_le_div_of_nonneg_right h1 (by positivity)

/-- Visible average of an RBM configuration as an element of `OmegaState n`. -/
noncomputable def visibleAvgState {n : ℕ} (y : RBMConfig n n) : OmegaState n :=
  ⟨visibleAvg y, mem_omegaFinset.mpr
    ⟨visibleCount y, visibleCount_le n y, (visibleAvg_eq_count_div y).symm⟩⟩

/-- Hidden average of an RBM configuration as an element of `OmegaState n`. -/
noncomputable def hiddenAvgState {n : ℕ} (y : RBMConfig n n) : OmegaState n :=
  ⟨hiddenAvg y, mem_omegaFinset.mpr
    ⟨hiddenCount y, hiddenCount_le n y, (hiddenAvg_eq_count_div y).symm⟩⟩

@[simp] lemma coe_visibleAvgState {n : ℕ} (y : RBMConfig n n) :
    ((visibleAvgState y : OmegaState n) : ℝ) = visibleAvg y := (rfl)

@[simp] lemma coe_hiddenAvgState {n : ℕ} (y : RBMConfig n n) :
    ((hiddenAvgState y : OmegaState n) : ℝ) = hiddenAvg y := (rfl)

/-! ### 4. Auxiliary binomial kernel `K_{c,n}` and stationary distribution `π_{c,n}` -/

/-- Deterministic map `m_c(x) = σ(c x)` associated with the RBM Gibbs sampler. -/
noncomputable def dynMap (c x : ℝ) : ℝ := Real.sigmoid (c * x)

lemma dynMap_def (c x : ℝ) : dynMap c x = Real.sigmoid (c * x) := (rfl)

lemma dynMap_apply (c x : ℝ) : dynMap c x = Real.sigmoid (c * x) := (rfl)

/-- Total natural-number map into `OmegaState n`, sending `k ≤ n` to `k / n` and `k > n` to `0`. -/
noncomputable def ofNatGrid (n k : ℕ) : OmegaState n :=
  if hk : k ≤ n then ofFinGrid n ⟨k, Nat.lt_succ_of_le hk⟩ else ofFinGrid n 0

@[simp] lemma ofNatGrid_of_le {n k : ℕ} (hk : k ≤ n) :
    ofNatGrid n k = ofFinGrid n ⟨k, Nat.lt_succ_of_le hk⟩ := by
  simp [ofNatGrid, hk]

/-- Transition kernel `K_{c,n}` of the auxiliary binomial Markov chain `(X_t)_{t=0}^∞` on `Ω_n`,
defined as the pushforward of `ProbabilityTheory.binomial n (unitInterval.sigmoid (c * x))` along
`k ↦ k / n`. -/
noncomputable def gibbsKernel (c : ℝ) (n : ℕ) : Kernel (OmegaState n) (OmegaState n) :=
  Kernel.ofFunOfCountable fun x ↦
    (ProbabilityTheory.binomial n (unitInterval.sigmoid (c * (x : ℝ)))).map (ofNatGrid n)

lemma gibbsKernel_apply (c : ℝ) (n : ℕ) (x : OmegaState n) :
    gibbsKernel c n x =
      (ProbabilityTheory.binomial n (unitInterval.sigmoid (c * (x : ℝ)))).map (ofNatGrid n) :=
  (rfl)

/-- `gibbsKernel c n` is a Markov kernel for every `c : ℝ` and `n : ℕ`. -/
instance instIsMarkovKernelGibbsKernel (c : ℝ) (n : ℕ) : IsMarkovKernel (gibbsKernel c n) := by
  refine ⟨fun x ↦ ⟨?_⟩⟩
  rw [gibbsKernel_apply, Measure.map_apply (measurable_of_countable _) MeasurableSet.univ,
    Set.preimage_univ, measure_univ]

/-- Binomial transition probabilities `K_{c,n}(x, {j/n}) = C(n, j) σ(cx)^j (1 - σ(cx))^{n-j}` for
`n > 0`. -/
theorem gibbsKernel_real_singleton {n : ℕ} (hn : 0 < n) (c : ℝ) (x : OmegaState n)
    (j : Fin (n + 1)) :
    (gibbsKernel c n x).real {ofFinGrid n j} =
      (n.choose j : ℝ) * dynMap c x ^ (j : ℕ) * (1 - dynMap c x) ^ (n - (j : ℕ)) := by
  classical
  let ind : OmegaState n → ℝ := ({ofFinGrid n j} : Set (OmegaState n)).indicator 1
  have hind_eq : (gibbsKernel c n x).real {ofFinGrid n j} = ∫ y, ind y ∂(gibbsKernel c n x) := by
    dsimp [ind]
    rw [integral_indicator_one (measurableSet_singleton _)]
  rw [hind_eq, gibbsKernel_apply,
    integral_map (measurable_of_countable _).aemeasurable
      (measurable_of_finite ind).aestronglyMeasurable,
    ProbabilityTheory.integral_binomial]
  rw [Finset.sum_eq_single (j : ℕ)
    (fun k hk hkj ↦ by
      have hkn : k ≤ n := Finset.mem_Iic.mp hk
      have hne : ofNatGrid n k ≠ ofFinGrid n j := by
        rw [ofNatGrid_of_le hkn]
        exact fun heq ↦ hkj (Fin.ext_iff.mp (ofFinGrid_injective hn heq))
      simp [ind, hne])
    (fun hj_not ↦ False.elim (hj_not (Finset.mem_Iic.mpr (Nat.le_of_lt_succ j.2))))]
  have hmem : ofNatGrid n (j : ℕ) = ofFinGrid n j := ofNatGrid_of_le (Nat.le_of_lt_succ j.2)
  simp [ind, hmem]
  rfl

/-- Unnormalized stationary weight `C(n, j) (1 + e^{c j / n})^n` at index `j ∈ {0, ..., n}`. -/
noncomputable def gibbsStationaryWeight (c : ℝ) (n : ℕ) (j : Fin (n + 1)) : ℝ :=
  (n.choose j : ℝ) * (1 + Real.exp (c * ((j : ℝ) / (n : ℝ)))) ^ n

lemma gibbsStationaryWeight_def (c : ℝ) (n : ℕ) (j : Fin (n + 1)) :
    gibbsStationaryWeight c n j =
      (n.choose j : ℝ) * (1 + Real.exp (c * ((j : ℝ) / (n : ℝ)))) ^ n := (rfl)

lemma gibbsStationaryWeight_pos (c : ℝ) (n : ℕ) (j : Fin (n + 1)) :
    0 < gibbsStationaryWeight c n j := by
  rw [gibbsStationaryWeight_def]
  have hchoose : 0 < (n.choose j : ℝ) := by
    exact_mod_cast Nat.choose_pos (Nat.le_of_lt_succ j.2)
  have hexp : 0 < 1 + Real.exp (c * ((j : ℝ) / (n : ℝ))) := by positivity
  positivity

/-- Double-sum identity `∑_{k=0}^n C(n, j) C(n, k) e^{c j k / n} = C(n, j) (1 + e^{c j / n})^n`. -/
theorem gibbsStationaryWeight_eq_double_sum {n : ℕ} (hn : 0 < n) (c : ℝ) (j : Fin (n + 1)) :
    (∑ k : Fin (n + 1),
        (n.choose j : ℝ) * (n.choose k : ℝ) *
          Real.exp (c * (n : ℝ) * ((j : ℝ) / (n : ℝ)) * ((k : ℝ) / (n : ℝ)))) =
      gibbsStationaryWeight c n j := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp_rw [mul_assoc ((n.choose j : ℝ)), ← Finset.mul_sum, gibbsStationaryWeight_def]
  congr 1
  rw [add_comm (1 : ℝ), add_pow]
  rw [← Fin.sum_univ_eq_sum_range (fun m ↦
    Real.exp (c * ((j : ℝ) / (n : ℝ))) ^ m * 1 ^ (n - m) * (n.choose m : ℝ)) (n + 1)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [one_pow, mul_one, ← Real.exp_nat_mul]
  have hexp : ((k : ℕ) : ℝ) * (c * ((j : ℝ) / (n : ℝ))) =
      c * (n : ℝ) * ((j : ℝ) / (n : ℝ)) * ((k : ℝ) / (n : ℝ)) := by
    field_simp [hn0]
  rw [hexp]
  ring

/-- Normalizing constant `∑_{j=0}^n C(n, j) (1 + e^{c j / n})^n` of `π_{c,n}`. -/
noncomputable def gibbsStationaryNorm (c : ℝ) (n : ℕ) : ℝ :=
  ∑ j : Fin (n + 1), gibbsStationaryWeight c n j

lemma gibbsStationaryNorm_def (c : ℝ) (n : ℕ) :
    gibbsStationaryNorm c n = ∑ j : Fin (n + 1), gibbsStationaryWeight c n j := (rfl)

lemma gibbsStationaryNorm_pos (c : ℝ) (n : ℕ) : 0 < gibbsStationaryNorm c n :=
  Finset.sum_pos (fun j _ ↦ gibbsStationaryWeight_pos c n j) Finset.univ_nonempty

/-- Stationary PMF on `Fin (n + 1)` prior to mapping onto `Ω_n`. -/
noncomputable def gibbsStationaryFinPMF (c : ℝ) (n : ℕ) : PMF (Fin (n + 1)) :=
  ⟨fun j ↦ ENNReal.ofReal ((gibbsStationaryNorm c n)⁻¹ * gibbsStationaryWeight c n j),
    hasSum_of_fin_weights _ (fun j ↦ (gibbsStationaryWeight_pos c n j).le) rfl
      (gibbsStationaryNorm_pos c n)⟩

/-- Stationary PMF `π_{c,n}` on `Ω_n`. -/
noncomputable def gibbsStationaryPMF (c : ℝ) (n : ℕ) : PMF (OmegaState n) :=
  (gibbsStationaryFinPMF c n).map (ofFinGrid n)

/-- Stationary probability measure `π_{c,n}` of the auxiliary chain on `Ω_n`. -/
noncomputable def gibbsStationary (c : ℝ) (n : ℕ) : Measure (OmegaState n) :=
  (gibbsStationaryPMF c n).toMeasure

lemma gibbsStationary_def (c : ℝ) (n : ℕ) :
    gibbsStationary c n = (gibbsStationaryPMF c n).toMeasure := (rfl)

/-- `gibbsStationary c n` is a probability measure. -/
instance instIsProbabilityMeasureGibbsStationary (c : ℝ) (n : ℕ) :
    IsProbabilityMeasure (gibbsStationary c n) := by
  rw [gibbsStationary_def]; infer_instance

/-- Formula for `π_{c,n}({j/n})` when `n > 0`. -/
theorem gibbsStationary_real_singleton {n : ℕ} (hn : 0 < n) (c : ℝ) (j : Fin (n + 1)) :
    (gibbsStationary c n).real {ofFinGrid n j} =
      (gibbsStationaryNorm c n)⁻¹ * gibbsStationaryWeight c n j := by
  classical
  rw [gibbsStationary_def, Measure.real,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    gibbsStationaryPMF, PMF.map_apply, tsum_fintype,
    Finset.sum_eq_single j
      (fun k _ hkj ↦ by simp [(ofFinGrid_injective hn).ne hkj.symm])
      (fun h ↦ False.elim (h (Finset.mem_univ _)))]
  simp only [↓reduceIte, gibbsStationaryFinPMF, DFunLike.coe]
  exact ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.mpr (gibbsStationaryNorm_pos c n).le)
    (gibbsStationaryWeight_pos c n j).le)

lemma gibbsStationary_real_singleton_pos {n : ℕ} (hn : 0 < n) (c : ℝ) (x : OmegaState n) :
    0 < (gibbsStationary c n).real {x} := by
  obtain ⟨j, rfl⟩ := ofFinGrid_surjective n x
  rw [gibbsStationary_real_singleton hn]
  exact mul_pos (inv_pos.mpr (gibbsStationaryNorm_pos c n)) (gibbsStationaryWeight_pos c n j)

/-- Detailed balance (`IsReversible`) of `gibbsKernel c n` with respect to `gibbsStationary c n`. -/
theorem gibbsKernel_isReversible (c : ℝ) (n : ℕ) :
    (gibbsKernel c n).IsReversible (gibbsStationary c n) := by
  rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn
  · rw [Kernel.isReversible_iff_singleton]
    intro x y
    have hsub : x = y := by
      apply Subtype.ext
      obtain ⟨jx, _, hx⟩ := mem_omegaFinset.mp x.2
      obtain ⟨jy, _, hy⟩ := mem_omegaFinset.mp y.2
      rw [← hx, ← hy]; simp
    rw [hsub]
  · rw [Kernel.isReversible_iff_singleton]
    intro x y
    obtain ⟨j, rfl⟩ := ofFinGrid_surjective n x
    obtain ⟨k, rfl⟩ := ofFinGrid_surjective n y
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hterm (a b : Fin (n + 1)) :
        (1 + Real.exp (c * ((a : ℝ) / (n : ℝ)))) ^ n *
            (Real.sigmoid (c * ((a : ℝ) / (n : ℝ))) ^ (b : ℕ) *
              (1 - Real.sigmoid (c * ((a : ℝ) / (n : ℝ)))) ^ (n - (b : ℕ))) =
          Real.exp (c * ((a : ℝ) * (b : ℝ) / (n : ℝ))) := by
      rw [one_sub_sigmoid_eq, sigmoid_eq_exp_div, div_pow, div_pow, ← mul_div_mul_comm,
        ← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ b.2), one_pow, mul_one]
      have hpos : (1 + Real.exp (c * ((a : ℝ) / (n : ℝ)))) ^ n ≠ 0 := by positivity
      field_simp [hpos]
      rw [← Real.exp_nat_mul]
      congr 1; ring
    have hreal :
        (gibbsStationary c n).real {ofFinGrid n j} *
            (gibbsKernel c n (ofFinGrid n j)).real {ofFinGrid n k} =
          (gibbsStationary c n).real {ofFinGrid n k} *
            (gibbsKernel c n (ofFinGrid n k)).real {ofFinGrid n j} := by
      rw [gibbsStationary_real_singleton hn, gibbsStationary_real_singleton hn,
        gibbsKernel_real_singleton hn, gibbsKernel_real_singleton hn,
        gibbsStationaryWeight_def, gibbsStationaryWeight_def]
      simp only [dynMap_apply, coe_ofFinGrid]
      calc
        (gibbsStationaryNorm c n)⁻¹ *
            ((n.choose j : ℝ) * (1 + Real.exp (c * ((j : ℝ) / (n : ℝ)))) ^ n) *
            ((n.choose k : ℝ) * Real.sigmoid (c * ((j : ℝ) / (n : ℝ))) ^ (k : ℕ) *
              (1 - Real.sigmoid (c * ((j : ℝ) / (n : ℝ)))) ^ (n - (k : ℕ)))
          = (gibbsStationaryNorm c n)⁻¹ * (n.choose j : ℝ) * (n.choose k : ℝ) *
              ((1 + Real.exp (c * ((j : ℝ) / (n : ℝ)))) ^ n *
                (Real.sigmoid (c * ((j : ℝ) / (n : ℝ))) ^ (k : ℕ) *
                  (1 - Real.sigmoid (c * ((j : ℝ) / (n : ℝ)))) ^ (n - (k : ℕ)))) := by ring
        _ = (gibbsStationaryNorm c n)⁻¹ * (n.choose j : ℝ) * (n.choose k : ℝ) *
              Real.exp (c * ((j : ℝ) * (k : ℝ) / (n : ℝ))) := by rw [hterm j k]
        _ = (gibbsStationaryNorm c n)⁻¹ * (n.choose k : ℝ) * (n.choose j : ℝ) *
              Real.exp (c * ((k : ℝ) * (j : ℝ) / (n : ℝ))) := by
              have hc : c * ((j : ℝ) * (k : ℝ) / (n : ℝ)) =
                c * ((k : ℝ) * (j : ℝ) / (n : ℝ)) := by ring
              rw [hc]; ring
        _ = (gibbsStationaryNorm c n)⁻¹ * (n.choose k : ℝ) * (n.choose j : ℝ) *
              ((1 + Real.exp (c * ((k : ℝ) / (n : ℝ)))) ^ n *
                (Real.sigmoid (c * ((k : ℝ) / (n : ℝ))) ^ (j : ℕ) *
                  (1 - Real.sigmoid (c * ((k : ℝ) / (n : ℝ)))) ^ (n - (j : ℕ)))) := by
              rw [hterm k j]
        _ = (gibbsStationaryNorm c n)⁻¹ *
              ((n.choose k : ℝ) * (1 + Real.exp (c * ((k : ℝ) / (n : ℝ)))) ^ n) *
              ((n.choose j : ℝ) * Real.sigmoid (c * ((k : ℝ) / (n : ℝ))) ^ (j : ℕ) *
                (1 - Real.sigmoid (c * ((k : ℝ) / (n : ℝ)))) ^ (n - (j : ℕ))) := by ring
    have hlt1 : gibbsStationary c n {ofFinGrid n j} *
        gibbsKernel c n (ofFinGrid n j) {ofFinGrid n k} ≠ ⊤ :=
      ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)
    have hlt2 : gibbsStationary c n {ofFinGrid n k} *
        gibbsKernel c n (ofFinGrid n k) {ofFinGrid n j} ≠ ⊤ :=
      ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)
    rw [← ENNReal.toReal_eq_toReal_iff' hlt1 hlt2]
    simpa [Measure.real, ENNReal.toReal_mul] using hreal

/-- Stationarity (`Invariant`) of `gibbsStationary c n` for `gibbsKernel c n`. -/
theorem gibbsKernel_invariant (c : ℝ) (n : ℕ) :
    (gibbsKernel c n).Invariant (gibbsStationary c n) :=
  (gibbsKernel_isReversible c n).invariant

/-! ### 5. Critical constants `x_⋆` and `c_⋆`, fixed point `x_c^*`, and mixing times -/

/-- There exists a unique `x : ℝ` solving `x e^x / (1 + e^x) = 1`. -/
theorem existsUnique_xStar : ∃! x : ℝ, x * Real.exp x / (1 + Real.exp x) = 1 := by
  have hequiv (x : ℝ) :
      x * Real.exp x / (1 + Real.exp x) = 1 ↔ (x - 1) * Real.exp x = 1 := by
    have hpos : 0 < 1 + Real.exp x := by positivity
    rw [div_eq_one_iff_eq hpos.ne']
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  simp_rw [hequiv]
  let f : ℝ → ℝ := fun x ↦ (x - 1) * Real.exp x
  have hf_cont : Continuous f := by fun_prop
  have hf1 : f 1 = 0 := by simp [f]
  have hf2 : 1 < f 2 := by
    dsimp [f]
    have hexp : 1 < Real.exp 2 := Real.one_lt_exp_iff.mpr (by norm_num)
    linarith
  obtain ⟨x₀, hx₀_mem, hx₀_eq⟩ := intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 2)
    hf_cont.continuousOn ⟨by linarith, hf2.le⟩
  refine ⟨x₀, hx₀_eq, fun y hy ↦ ?_⟩
  have hx₀_gt1 : 1 < x₀ := by
    rcases eq_or_lt_of_le hx₀_mem.1 with rfl | hlt
    · linarith
    · exact hlt
  have hy_gt1 : 1 < y := by
    by_contra! hle
    have hnp : (y - 1) * Real.exp y ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_pos y).le
    linarith
  have hstrict : StrictMonoOn f (Set.Ioi 1) := by
    intro a ha b hb hab
    dsimp [f]
    exact mul_lt_mul'' (by linarith) (Real.exp_lt_exp.mpr hab)
      (by linarith [Set.mem_Ioi.mp ha]) (Real.exp_pos a).le
  exact hstrict.injOn hy_gt1 hx₀_gt1 (hy.trans hx₀_eq.symm)

/-- Critical root `x_⋆ ≈ 1.278`, defined as the
unique solution to `x e^x / (1 + e^x) = 1`. -/
noncomputable def xStar : ℝ := existsUnique_xStar.choose

/-- Defining equation `x_⋆ e^{x_⋆} / (1 + e^{x_⋆}) = 1`. -/
theorem xStar_spec : xStar * Real.exp xStar / (1 + Real.exp xStar) = 1 :=
  existsUnique_xStar.choose_spec.1

/-- Equivalent product form `(x_⋆ - 1) e^{x_⋆} = 1`. -/
theorem xStar_sub_one_mul_exp : (xStar - 1) * Real.exp xStar = 1 := by
  have h := xStar_spec
  have hpos : 0 < 1 + Real.exp xStar := by positivity
  rw [div_eq_one_iff_eq hpos.ne'] at h
  linarith

/-- Uniqueness of `x_⋆`: any real solution to `x e^x / (1 + e^x) = 1` equals `xStar`. -/
theorem eq_xStar_of_spec {x : ℝ} (hx : x * Real.exp x / (1 + Real.exp x) = 1) : x = xStar :=
  existsUnique_xStar.choose_spec.2 x hx

/-- Enclosure `1.25 < x_⋆ < 1.3`. -/
theorem xStar_bounds : (5 / 4 : ℝ) < xStar ∧ xStar < 13 / 10 := by
  have hmono : StrictMonoOn (fun x : ℝ ↦ (x - 1) * Real.exp x) (Set.Ioi 1) := by
    intro a ha b hb hab
    exact mul_lt_mul'' (by linarith) (Real.exp_lt_exp.mpr hab)
      (by linarith [Set.mem_Ioi.mp ha]) (Real.exp_pos a).le
  have hx_gt1 : 1 < xStar := by
    by_contra! hle
    have hnp : (xStar - 1) * Real.exp xStar ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_pos _).le
    linarith [xStar_sub_one_mul_exp]
  constructor
  · by_contra! hle
    have hval : (xStar - 1) * Real.exp xStar ≤ (5 / 4 - 1) * Real.exp (5 / 4) := by
      rcases eq_or_lt_of_le hle with heq | hlt
      · rw [heq]
      · exact (hmono hx_gt1 (by norm_num : (1 : ℝ) < 5 / 4) hlt).le
    have hexp54 : Real.exp (5 / 4) < 4 := by
      have h1 : (27 / 32 : ℝ) ≤ Real.exp (-5 / 32) := by
        linarith [Real.add_one_le_exp (-5 / 32)]
      have hpow : (27 / 32 : ℝ) ^ 8 ≤ Real.exp (-5 / 32) ^ 8 :=
        pow_le_pow_left₀ (by norm_num) h1 8
      have hexp_neg : Real.exp (-5 / 32) ^ 8 = (Real.exp (5 / 4))⁻¹ := by
        rw [← Real.exp_nat_mul, ← Real.exp_neg]; norm_num
      have hnum : (1 / 4 : ℝ) < (27 / 32 : ℝ) ^ 8 := by norm_num
      have hinv : (1 / 4 : ℝ) < (Real.exp (5 / 4))⁻¹ := hnum.trans_le (hpow.trans_eq hexp_neg)
      rw [one_div, inv_lt_inv₀ (by norm_num) (Real.exp_pos _)] at hinv
      exact hinv
    linarith [xStar_sub_one_mul_exp]
  · by_contra! hge
    have hval : (13 / 10 - 1 : ℝ) * Real.exp (13 / 10) ≤ (xStar - 1) * Real.exp xStar := by
      rcases eq_or_lt_of_le hge with heq | hlt
      · rw [heq]
      · exact (hmono (by norm_num : (1 : ℝ) < 13 / 10) hx_gt1 hlt).le
    have hexp13 : (10 / 3 : ℝ) < Real.exp (13 / 10) := by
      have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 13 / 10) 4
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
      linarith
    linarith [xStar_sub_one_mul_exp]

lemma xStar_pos : 0 < xStar := by linarith [xStar_bounds.1]

/-- Critical parameter `c_⋆ = -1 - x_⋆ - e^{x_⋆} ≈ -5.87`. -/
noncomputable def cStar : ℝ := -1 - xStar - Real.exp xStar

lemma cStar_def : cStar = -1 - xStar - Real.exp xStar := (rfl)

/-- Enclosure `-6.3 < c_⋆ < -5.5` (in particular `c_⋆ < -2 < 0`). -/
theorem cStar_bounds : -63 / 10 < cStar ∧ cStar < -11 / 2 := by
  obtain ⟨hx1, hx2⟩ := xStar_bounds
  have hexp_eq : Real.exp xStar = 1 / (xStar - 1) :=
    eq_one_div_of_mul_eq_one_right (by linarith [xStar_sub_one_mul_exp])
  have hexp_ub : Real.exp xStar < 4 := by
    rw [hexp_eq, div_lt_iff₀ (by linarith)]
    linarith
  have hexp_lb : 10 / 3 < Real.exp xStar := by
    rw [hexp_eq, lt_div_iff₀ (by linarith)]
    linarith
  rw [cStar_def]
  exact ⟨by linarith, by linarith⟩

lemma cStar_neg : cStar < 0 := by linarith [cStar_bounds.2]

/-- Identity `1 / (1 + e^{x_⋆}) + x_⋆ / c_⋆ = 0`. -/
theorem cStar_relation : 1 / (1 + Real.exp xStar) + xStar / cStar = 0 := by
  have hc : cStar ≠ 0 := cStar_neg.ne
  have he : 0 < 1 + Real.exp xStar := by positivity
  have hx0 : xStar * Real.exp xStar = 1 + Real.exp xStar := by
    have h := xStar_spec
    rwa [div_eq_one_iff_eq he.ne'] at h
  rw [div_add_div _ _ he.ne' hc]
  have hnum : 1 * cStar + (1 + Real.exp xStar) * xStar = 0 := by
    rw [cStar_def]; linear_combination hx0
  rw [hnum, zero_div]

/-- Existence of a fixed point `x_c^* ∈ (0, 1)` of `m_c(x) = σ(c x)`. -/
theorem exists_fixedPoint (c : ℝ) : ∃ x ∈ Set.Ioo (0 : ℝ) 1, dynMap c x = x := by
  let g : ℝ → ℝ := fun x ↦ dynMap c x - x
  have hg_cont : Continuous g := by unfold g dynMap; fun_prop
  have hg0 : 0 ≤ g 0 := by simp [g, dynMap]
  have hg1 : g 1 ≤ 0 := by
    simp only [g, dynMap, mul_one]
    linarith [Real.sigmoid_lt_one c]
  obtain ⟨x, _, hx_eq⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1)
    hg_cont.continuousOn ⟨hg1, hg0⟩
  have hfix : dynMap c x = x := sub_eq_zero.mp hx_eq
  refine ⟨x, ⟨?_, ?_⟩, hfix⟩
  · rw [← hfix]; exact Real.sigmoid_pos _
  · rw [← hfix]; exact Real.sigmoid_lt_one _

/-- Fixed point `x_c^* ∈ (0, 1)` of `m_c` (shown unique in `DynamicSystem.lean`). -/
noncomputable def fixedPoint (c : ℝ) : ℝ := (exists_fixedPoint c).choose

/-- `fixedPoint c` lies strictly in `(0, 1)` and satisfies `m_c(x_c^*) = x_c^*`. -/
theorem fixedPoint_mem_Ioo (c : ℝ) : fixedPoint c ∈ Set.Ioo (0 : ℝ) 1 :=
  (exists_fixedPoint c).choose_spec.1

@[simp, grind =] theorem dynMap_fixedPoint (c : ℝ) : dynMap c (fixedPoint c) = fixedPoint c :=
  (exists_fixedPoint c).choose_spec.2

lemma fixedPoint_mem_Icc (c : ℝ) : fixedPoint c ∈ Set.Icc (0 : ℝ) 1 :=
  Set.Ioo_subset_Icc_self (fixedPoint_mem_Ioo c)

/-- Iterate identity `(m_c)^[t] (x_c^*) = x_c^*` for all `t : ℕ`. -/
@[simp] theorem iterate_dynMap_fixedPoint (c : ℝ) (t : ℕ) :
    (dynMap c)^[t] (fixedPoint c) = fixedPoint c :=
  Function.IsFixedPt.iterate (dynMap_fixedPoint c) t

/-- Dynamical `ε`-mixing time `\hat{τ}(ε, x, c) = inf {t ≥ 0 : ∀ t' ≥ t, |m_c^{t'}(x) - x_c^*| < ε}`
valued in `ℕ∞` (`⊤` when the set is empty). -/
noncomputable def dynMixingTime (ε x c : ℝ) : ℕ∞ :=
  sInf {t : ℕ∞ | ∃ n : ℕ, t = (n : ℕ∞) ∧ ∀ t' ≥ n, |(dynMap c)^[t'] x - fixedPoint c| < ε}

lemma dynMixingTime_def (ε x c : ℝ) :
    dynMixingTime ε x c =
      sInf {t : ℕ∞ | ∃ n : ℕ, t = (n : ℕ∞) ∧
        ∀ t' ≥ n, |(dynMap c)^[t'] x - fixedPoint c| < ε} := (rfl)

/-- Extended `ℕ∞`-valued Markov chain `ε`-mixing time
`sup_{x ∈ S} inf {t ≥ 0 : ‖K^t(x, ·) - π‖_{TV} < ε}`. -/
noncomputable def emixingTime {S : Type*} [MeasurableSpace S]
    (ε : ℝ) (K : Kernel S S) (π : Measure S) : ℕ∞ :=
  ⨆ x : S, sInf {t : ℕ∞ | ∃ n : ℕ, t = (n : ℕ∞) ∧ probTvDist ((K ^ n) x) π < ε}

lemma emixingTime_def {S : Type*} [MeasurableSpace S]
    (ε : ℝ) (K : Kernel S S) (π : Measure S) :
    emixingTime ε K π =
      ⨆ x : S, sInf {t : ℕ∞ | ∃ n : ℕ, t = (n : ℕ∞) ∧ probTvDist ((K ^ n) x) π < ε} := (rfl)

/-- Natural-number Markov chain `ε`-mixing time
`τ(ε, K) = max_{x ∈ S} inf {t ≥ 0 : ‖K^t(x, ·) - π‖_{TV} < ε}` on a nonempty finite state space. -/
noncomputable def mixingTime {S : Type*} [Fintype S] [Nonempty S] [MeasurableSpace S]
    (ε : ℝ) (K : Kernel S S) (π : Measure S) : ℕ :=
  Finset.univ.sup' Finset.univ_nonempty fun x : S ↦ sInf {t : ℕ | probTvDist ((K ^ t) x) π < ε}

lemma mixingTime_def {S : Type*} [Fintype S] [Nonempty S] [MeasurableSpace S]
    (ε : ℝ) (K : Kernel S S) (π : Measure S) :
    mixingTime ε K π =
      Finset.univ.sup' Finset.univ_nonempty fun x : S ↦
        sInf {t : ℕ | probTvDist ((K ^ t) x) π < ε} := (rfl)

/-- Standard `1/4`-mixing time `τ(K) := τ(1/4, K)`. -/
noncomputable def tau {S : Type*} [Fintype S] [Nonempty S] [MeasurableSpace S]
    (K : Kernel S S) (π : Measure S) : ℕ :=
  mixingTime (1 / 4) K π

lemma tau_def {S : Type*} [Fintype S] [Nonempty S] [MeasurableSpace S]
    (K : Kernel S S) (π : Measure S) : tau K π = mixingTime (1 / 4) K π := (rfl)

end Papers.arxiv_2410_08423
