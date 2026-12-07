module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher L. Baldwin, "Sub-ballistic
   operator growth in spin chains with heavy-tailed random fields", arXiv:2409.17242 (v2),
   https://arxiv.org/abs/2409.17242, DOI: https://doi.org/10.1103/PhysRevB.111.184204. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Probability.Distributions.Bernoulli
import PaperLib.Probability.Concentration.MultiplicativeChernoff
import PaperLib.Probability.RandomMatrix.SpectralConcentration
import TauCeti.Probability.Distributions.Binomial.Basic

/-!
# Power-Law Random Fields, Obstacle Block Counting, and Borel-Cantelli Estimates

This module formalizes the probabilistic model of independent identically distributed heavy-tailed
random fields (Sec. II.A, Eq. (4)) and the obstacle-block counting theory (Sec. III.C, Eqs. (26),
(48)--(50)) together with the disjoint-block subsequence lemma for Sec. III.D (Eq. (55)) of
Baldwin (`arXiv:2409.17242v2`).

## Main declarations

- `Papers.«arxiv-2409.17242».PowerLawFieldModel`: i.i.d. sequence of real random fields `h_j`
  with power-law tail $\Pr[|h_j| > u] \sim C_0 u^{-\alpha}$ as $u \to \infty$ ($\alpha > 0$,
  $C_0 > 0$).
- `Papers.«arxiv-2409.17242».typicalProb`, `Papers.«arxiv-2409.17242».exists_typicalScale`:
  typical-field probability $p(h_0) := \Pr[|h_0| < h_0]$ and existence of $h_0 > 0$ with
  $p(h_0) \ge 1/2$ (Eq. (26)).
- `Papers.«arxiv-2409.17242».isObstacleBlock`, `Papers.«arxiv-2409.17242».obstacleCount`,
  `Papers.«arxiv-2409.17242».obstacleCenters`: 3-site obstacle blocks between $x$ and $x + r$
  with peripheral fields $< h_0$ and central field $> M$.
- `Papers.«arxiv-2409.17242».blockProb`, `Papers.«arxiv-2409.17242».measureReal_isObstacleBlock`,
  `Papers.«arxiv-2409.17242».hasLaw_obstacleCount`,
  `Papers.«arxiv-2409.17242».measureReal_obstacleCount_eq`,
  `Papers.«arxiv-2409.17242».integral_obstacleCount_eq`: single-block probability $\mu(M) = p^2
  \Pr[|h_0| > M]$, binomial law $\mathrm{Bin}(\lfloor r/3 \rfloor, \mu(M))$ and exact PMF (Eq.
  (49a)), and exact Bochner expectation $\int n(r)\,dP = \lfloor r/3 \rfloor \mu(M)$.
- `Papers.«arxiv-2409.17242».expectedObstacleCount`,
  `Papers.«arxiv-2409.17242».integral_obstacleCount_rpow_eq`,
  `Papers.«arxiv-2409.17242».tendsto_blockProb_rpow`,
  `Papers.«arxiv-2409.17242».tendsto_expectedObstacleCount`: asymptotic scaling
  $\mathbb{E}[n(r)] \sim C_0 p^2 r^{1 - \alpha \beta} / 3$.
- `Papers.«arxiv-2409.17242».obstacleCount_ratio_tendsto_one_ae`,
  `Papers.«arxiv-2409.17242».obstacleCount_div_integral_tendsto_one_ae`,
  `Papers.«arxiv-2409.17242».obstacleCount_eventually_ge_ae`: almost-sure convergence
  $n(r) / \mathbb{E}[n(r)] \to 1$ and eventual lower bound
  $n(r) \ge \frac{1}{2} \frac{C_0 p^2 r^{1 - \alpha \beta}}{3}$ (Eqs. (48)--(50)).
- `Papers.«arxiv-2409.17242».ae_exists_strongObstacle_along_seq`: almost-sure existence of a
  strong obstacle along every 3-site spaced arithmetic progression $y_m = x + R + 3m$ for
  Sec. III.D (Eq. (55)).

## Source correspondence

- `main.tex` (`arXiv:2409.17242v2`):
  - Sec. II.A (`\label{eq:local_field_distribution}`): `PowerLawFieldModel`.
  - Sec. III (`\label{eq:local_field_typical_scale}`): `typicalProb`, `exists_typicalScale`.
  - Sec. III.C (`\label{eq:targeted_block_number}`--
    `\label{eq:targeted_block_number_lower_bound}`): `blockProb`, `hasLaw_obstacleCount`,
    `measureReal_obstacleCount_eq`, `integral_obstacleCount_eq`, `expectedObstacleCount`,
    `integral_obstacleCount_rpow_eq`, `obstacleCount_ratio_tendsto_one_ae`,
    `obstacleCount_div_integral_tendsto_one_ae`, `obstacleCount_eventually_ge_ae`.
  - Sec. III.D (`\label{eq:very_strong_field_local_relationship}`):
    `ae_exists_strongObstacle_along_seq`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Topology unitInterval

namespace Papers.arxiv_2409_17242

section PowerLawModel

/-- Probability model of an i.i.d. sequence of real-valued random fields `field j` on a
probability space `(Ω, P)` with power-law upper tail
$\Pr[|h_0| > u] \sim C_0 u^{-\alpha}$ as $u \to \infty$. -/
structure PowerLawFieldModel {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] where
  /-- Random field `h_j` at lattice site `j : ℕ`. -/
  field : ℕ → Ω → ℝ
  /-- Measurability of each site field `h_j`. -/
  hmeas : ∀ j, Measurable (field j)
  /-- Mutual independence of the fields `{h_j}_{j ∈ ℕ}`. -/
  hindep : iIndepFun field P
  /-- Identical distribution of every site field `h_j` with `h_0`. -/
  hident : ∀ j, IdentDistrib (field j) (field 0) P P
  /-- Tail prefactor constant $C_0 > 0$. -/
  C₀ : ℝ
  /-- Strict positivity of the tail constant $C_0$. -/
  hC₀ : 0 < C₀
  /-- Power-law tail exponent $\alpha > 0$. -/
  α : ℝ
  /-- Strict positivity of the tail exponent $\alpha$. -/
  hα : 0 < α
  /-- Heavy-tail asymptotic $\Pr[|h_0| > u] / (C_0 u^{-\alpha}) \to 1$ as $u \to \infty$. -/
  htail : Tendsto (fun u : ℝ ↦ P.real {ω | u < |field 0 ω|} / (C₀ * u ^ (-α))) atTop (nhds 1)

/-- Probability $p(h_0) := \Pr[|h_0| < h_0]$ that a single field has magnitude below $h_0$. -/
def typicalProb {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (F : PowerLawFieldModel P) (h₀ : ℝ) : ℝ :=
  P.real {ω | |F.field 0 ω| < h₀}

/-- Definitional expansion of `typicalProb`. -/
lemma typicalProb_def {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (F : PowerLawFieldModel P) (h₀ : ℝ) :
    typicalProb F h₀ = P.real {ω | |F.field 0 ω| < h₀} := by
  rfl

/-- Nonnegativity of `typicalProb`. -/
lemma typicalProb_nonneg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (F : PowerLawFieldModel P) (h₀ : ℝ) :
    0 ≤ typicalProb F h₀ :=
  measureReal_nonneg

/-- Upper bound `typicalProb F h₀ ≤ 1`. -/
lemma typicalProb_le_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (F : PowerLawFieldModel P) (h₀ : ℝ) :
    typicalProb F h₀ ≤ 1 :=
  measureReal_le_one

/-- Identical distribution gives $\Pr[|h_j| < h_0] = p(h_0)$ for every site $j$. -/
lemma measureReal_abs_lt_eq_typicalProb {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (F : PowerLawFieldModel P) (j : ℕ) (h₀ : ℝ) :
    P.real {ω | |F.field j ω| < h₀} = typicalProb F h₀ := by
  have heq := ((F.hident j).comp continuous_abs.measurable).measure_mem_eq
    (s := Set.Iio h₀) measurableSet_Iio
  change P {ω | |F.field j ω| < h₀} = P {ω | |F.field 0 ω| < h₀} at heq
  rw [typicalProb_def, Measure.real_def, Measure.real_def, heq]

/-- Identical distribution gives $\Pr[|h_j| > M] = \Pr[|h_0| > M]$ for every site $j$. -/
lemma measureReal_abs_gt_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (F : PowerLawFieldModel P) (j : ℕ) (M : ℝ) :
    P.real {ω | M < |F.field j ω|} = P.real {ω | M < |F.field 0 ω|} := by
  have heq := ((F.hident j).comp continuous_abs.measurable).measure_mem_eq
    (s := Set.Ioi M) measurableSet_Ioi
  change P {ω | M < |F.field j ω|} = P {ω | M < |F.field 0 ω|} at heq
  rw [Measure.real_def, Measure.real_def, heq]

/-- Existence of a typical field scale $h_0 > 0$ satisfying $1 / 2 \le \Pr[|h_0| < h_0]$. -/
theorem exists_typicalScale {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (F : PowerLawFieldModel P) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ 1 / 2 ≤ typicalProb F h₀ := by
  let s : ℕ → Set Ω := fun n ↦ {ω | |F.field 0 ω| < (n : ℝ)}
  have hmono : Monotone s := fun m n hmn ω hω ↦
    (by exact hω : |F.field 0 ω| < (m : ℝ)).trans_le (Nat.cast_le.mpr hmn)
  have hunion : (⋃ n : ℕ, s n) = Set.univ := by
    ext ω; simpa only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true, s] using
      exists_nat_gt |F.field 0 ω|
  have htend := tendsto_measure_iUnion_atTop (μ := P) hmono
  rw [hunion, measure_univ] at htend
  have htend_real : Tendsto (fun n : ℕ ↦ P.real (s n)) atTop (𝓝 1) := by
    simpa only [Measure.real, Function.comp_def, ENNReal.toReal_one] using
      (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp htend
  rcases (htend_real.eventually (Ici_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)) |>.and
    (eventually_ge_atTop 1)).exists with ⟨n, hpn, hn1⟩
  exact ⟨(n : ℝ), by positivity, by simpa [typicalProb_def, s] using hpn⟩

end PowerLawModel

section ObstacleBlocks

/-- Predicate stating that block `b : ℕ` starting past site `x` (sites `x + 1 + 3 * b`,
`x + 2 + 3 * b`, `x + 3 + 3 * b`) is an obstacle with peripheral bound `h₀` and central lower
bound `M`. -/
def isObstacleBlock (h : ℕ → ℝ) (x : ℕ) (h₀ M : ℝ) (b : ℕ) : Prop :=
  |h (x + 1 + 3 * b)| < h₀ ∧ M < |h (x + 2 + 3 * b)| ∧ |h (x + 3 + 3 * b)| < h₀

/-- Characterization of `isObstacleBlock`. -/
@[simp]
lemma isObstacleBlock_iff (h : ℕ → ℝ) (x : ℕ) (h₀ M : ℝ) (b : ℕ) :
    isObstacleBlock h x h₀ M b ↔
      |h (x + 1 + 3 * b)| < h₀ ∧ M < |h (x + 2 + 3 * b)| ∧ |h (x + 3 + 3 * b)| < h₀ := by
  rfl

/-- Number of obstacle blocks among the first `r / 3` disjoint 3-site blocks after `x`. -/
def obstacleCount (h : ℕ → ℝ) (x r : ℕ) (h₀ M : ℝ) : ℕ :=
  (@Finset.filter ℕ (fun b ↦ isObstacleBlock h x h₀ M b)
    (fun _ ↦ Classical.propDecidable _) (Finset.range (r / 3))).card

/-- Definitional expansion of `obstacleCount`. -/
lemma obstacleCount_def (h : ℕ → ℝ) (x r : ℕ) (h₀ M : ℝ) :
    obstacleCount h x r h₀ M =
      (@Finset.filter ℕ (fun b ↦ isObstacleBlock h x h₀ M b)
        (fun _ ↦ Classical.propDecidable _) (Finset.range (r / 3))).card := by
  rfl

/-- Finset of central sites `x + 2 + 3 * b` of obstacle blocks among the first `r / 3` blocks
after `x`. -/
def obstacleCenters (h : ℕ → ℝ) (x r : ℕ) (h₀ M : ℝ) : Finset ℕ :=
  (@Finset.filter ℕ (fun b ↦ isObstacleBlock h x h₀ M b)
    (fun _ ↦ Classical.propDecidable _) (Finset.range (r / 3))).image
    (fun b ↦ x + 2 + 3 * b)

/-- Definitional expansion of `obstacleCenters`. -/
lemma obstacleCenters_def (h : ℕ → ℝ) (x r : ℕ) (h₀ M : ℝ) :
    obstacleCenters h x r h₀ M =
      (@Finset.filter ℕ (fun b ↦ isObstacleBlock h x h₀ M b)
        (fun _ ↦ Classical.propDecidable _) (Finset.range (r / 3))).image
        (fun b ↦ x + 2 + 3 * b) := by
  rfl

/-- Membership characterization for `obstacleCenters`. -/
@[simp]
lemma mem_obstacleCenters_iff (h : ℕ → ℝ) (x r : ℕ) (h₀ M : ℝ) (j : ℕ) :
    j ∈ obstacleCenters h x r h₀ M ↔
      ∃ b < r / 3, isObstacleBlock h x h₀ M b ∧ x + 2 + 3 * b = j := by
  simp [obstacleCenters_def, and_assoc]

/-- The cardinality of `obstacleCenters` equals `obstacleCount`. -/
@[simp]
lemma card_obstacleCenters_eq_obstacleCount (h : ℕ → ℝ) (x r : ℕ) (h₀ M : ℝ) :
    (obstacleCenters h x r h₀ M).card = obstacleCount h x r h₀ M := by
  rw [obstacleCenters_def, obstacleCount_def]
  exact Finset.card_image_of_injective _ fun b₁ b₂ hb ↦ by omega

/-- Indicator sum representation of `obstacleCount` over `Fin (r / 3)`. -/
lemma obstacleCount_eq_sum (h : ℕ → ℝ) (x r : ℕ) (h₀ M : ℝ) :
    obstacleCount h x r h₀ M =
      ∑ b : Fin (r / 3),
        @ite ℕ (isObstacleBlock h x h₀ M b.1) (Classical.propDecidable _) 1 0 := by
  rw [obstacleCount_def, Finset.card_filter, ← Fin.sum_univ_eq_sum_range]

end ObstacleBlocks

section BlockProbabilityAndLaw

/-- Single-block obstacle probability $\mu(M) = p(h_0)^2 \Pr[|h_0| > M]$. -/
def blockProb {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (F : PowerLawFieldModel P) (h₀ M : ℝ) : ℝ :=
  (typicalProb F h₀) ^ 2 * P.real {ω | M < |F.field 0 ω|}

/-- Definitional expansion of `blockProb`. -/
lemma blockProb_def {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (F : PowerLawFieldModel P) (h₀ M : ℝ) :
    blockProb F h₀ M = (typicalProb F h₀) ^ 2 * P.real {ω | M < |F.field 0 ω|} := by
  rfl

/-- Nonnegativity of `blockProb`. -/
lemma blockProb_nonneg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (F : PowerLawFieldModel P) (h₀ M : ℝ) :
    0 ≤ blockProb F h₀ M :=
  mul_nonneg (sq_nonneg _) measureReal_nonneg

/-- Upper bound `blockProb F h₀ M ≤ 1`. -/
lemma blockProb_le_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (F : PowerLawFieldModel P) (h₀ M : ℝ) :
    blockProb F h₀ M ≤ 1 := by
  rw [blockProb_def]
  calc
    (typicalProb F h₀) ^ 2 * P.real {ω | M < |F.field 0 ω|}
      ≤ (1 : ℝ) * 1 := by
        refine mul_le_mul ?_ measureReal_le_one measureReal_nonneg (by positivity)
        exact pow_le_one₀ (typicalProb_nonneg F h₀) (typicalProb_le_one F h₀)
    _ = 1 := by norm_num

private lemma measurableSet_isObstacleBlock {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (F : PowerLawFieldModel P) (x : ℕ) (h₀ M : ℝ) (b : ℕ) :
    MeasurableSet {ω | isObstacleBlock (fun j ↦ F.field j ω) x h₀ M b} := by
  have hm := fun j ↦ continuous_abs.measurable.comp (F.hmeas j)
  rw [show {ω | isObstacleBlock (fun j ↦ F.field j ω) x h₀ M b} =
    {ω | |F.field (x + 1 + 3 * b) ω| < h₀} ∩ ({ω | M < |F.field (x + 2 + 3 * b) ω|} ∩
      {ω | |F.field (x + 3 + 3 * b) ω| < h₀}) by ext ω; simp [isObstacleBlock_iff]]
  exact (measurableSet_Iio.preimage (hm _)).inter
    ((measurableSet_Ioi.preimage (hm _)).inter (measurableSet_Iio.preimage (hm _)))

/-- Each 3-site block is an obstacle with probability `blockProb F h₀ M`. -/
theorem measureReal_isObstacleBlock {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (F : PowerLawFieldModel P) (x : ℕ) (h₀ M : ℝ) (b : ℕ) :
    P.real {ω | isObstacleBlock (fun j ↦ F.field j ω) x h₀ M b} = blockProb F h₀ M := by
  let j₁ : ℕ := x + 1 + 3 * b
  let j₂ : ℕ := x + 2 + 3 * b
  let j₃ : ℕ := x + 3 + 3 * b
  have hj₁₂ : j₁ ≠ j₂ := by omega
  have hj₁₃ : j₁ ≠ j₃ := by omega
  have hj₂₃ : j₂ ≠ j₃ := by omega
  let S : Finset ℕ := {j₁, j₂, j₃}
  let sets : ℕ → Set ℝ := fun k ↦ if k = j₂ then abs ⁻¹' Set.Ioi M else abs ⁻¹' Set.Iio h₀
  have hsets : ∀ k ∈ S, MeasurableSet (sets k) := fun k _ ↦ by
    dsimp only [sets]; split_ifs
    · exact measurableSet_Ioi.preimage continuous_abs.measurable
    · exact measurableSet_Iio.preimage continuous_abs.measurable
  have hinter :
      (⋂ k ∈ S, F.field k ⁻¹' sets k) =
        {ω | isObstacleBlock (fun j ↦ F.field j ω) x h₀ M b} := by
    ext ω
    simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_ofPred_eq, isObstacleBlock_iff, S,
      Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun hω ↦ ⟨?_, ?_, ?_⟩, ?_⟩
    · simpa [sets, hj₁₂] using hω j₁ (Or.inl rfl)
    · simpa [sets] using hω j₂ (Or.inr (Or.inl rfl))
    · simpa [sets, hj₂₃.symm] using hω j₃ (Or.inr (Or.inr rfl))
    · rintro ⟨h1, h2, h3⟩ k (rfl | rfl | rfl)
      · simpa [sets, hj₁₂] using h1
      · simpa [sets] using h2
      · simpa [sets, hj₂₃.symm] using h3
  have hind := F.hindep.measure_inter_preimage_eq_mul S hsets
  rw [hinter] at hind
  have hj₁_not : j₁ ∉ ({j₂, j₃} : Finset ℕ) := by simp [hj₁₂, hj₁₃]
  have hj₂_not : j₂ ∉ ({j₃} : Finset ℕ) := Finset.notMem_singleton.mpr hj₂₃
  have hprod :
      ∏ k ∈ S, P (F.field k ⁻¹' sets k) =
        P {ω | |F.field j₁ ω| < h₀} *
          (P {ω | M < |F.field j₂ ω|} * P {ω | |F.field j₃ ω| < h₀}) := by
    change ∏ k ∈ insert j₁ (insert j₂ ({j₃} : Finset ℕ)), P (F.field k ⁻¹' sets k) = _
    rw [Finset.prod_insert hj₁_not, Finset.prod_insert hj₂_not, Finset.prod_singleton]
    simp only [sets, hj₁₂, hj₂₃.symm, ↓reduceIte]
    rfl
  rw [hprod] at hind
  have hreal := congrArg ENNReal.toReal hind
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul] at hreal
  change P.real {ω | isObstacleBlock (fun j ↦ F.field j ω) x h₀ M b} =
    P.real {ω | |F.field j₁ ω| < h₀} *
      (P.real {ω | M < |F.field j₂ ω|} * P.real {ω | |F.field j₃ ω| < h₀}) at hreal
  rw [measureReal_abs_lt_eq_typicalProb F j₁ h₀, measureReal_abs_gt_eq F j₂ M,
    measureReal_abs_lt_eq_typicalProb F j₃ h₀] at hreal
  rw [hreal, blockProb_def]; ring

/-- The obstacle count `obstacleCount` follows a binomial law
$\mathrm{Bin}(\lfloor r/3 \rfloor, \mu(M))$. -/
theorem hasLaw_obstacleCount {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (F : PowerLawFieldModel P) (x r : ℕ) (h₀ M : ℝ) :
    HasLaw (fun ω ↦ obstacleCount (fun j ↦ F.field j ω) x r h₀ M)
      (binomial (r / 3) ⟨blockProb F h₀ M, blockProb_nonneg F h₀ M, blockProb_le_one F h₀ M⟩)
      P := by
  let S : Fin (r / 3) → Finset ℕ := fun b ↦
    {x + 1 + 3 * b.1, x + 2 + 3 * b.1, x + 3 + 3 * b.1}
  have hdisj : Pairwise (Disjoint on S) := fun b₁ b₂ hne ↦ by
    change Disjoint (S b₁) (S b₂)
    rw [Finset.disjoint_left]
    intro k hk₁ hk₂
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hk₁ hk₂
    exact hne (Fin.ext (by omega))
  have hblocks :=
    ProbabilityTheory.iIndepFun.finsets_comp (fun k ↦ (F.hmeas k).aemeasurable) F.hindep S hdisj
  let g : ∀ b : Fin (r / 3), ((k : S b) → ℝ) → ℕ := fun b u ↦
    if |u ⟨x + 1 + 3 * b.1, by simp [S]⟩| < h₀ ∧
        M < |u ⟨x + 2 + 3 * b.1, by simp [S]⟩| ∧
        |u ⟨x + 3 + 3 * b.1, by simp [S]⟩| < h₀
    then 1 else 0
  have hg : ∀ b : Fin (r / 3), Measurable (g b) := fun b ↦ by
    have hm (k : S b) : Measurable (fun u : (k : S b) → ℝ ↦ |u k|) :=
      continuous_abs.measurable.comp (measurable_pi_apply k)
    exact Measurable.ite
      ((measurableSet_Iio.preimage (hm _)).inter
        ((measurableSet_Ioi.preimage (hm _)).inter (measurableSet_Iio.preimage (hm _))))
      measurable_const measurable_const
  let X : Fin (r / 3) → Ω → ℕ := fun b ω ↦ g b (fun k : S b ↦ F.field k.1 ω)
  let p : unitInterval := ⟨blockProb F h₀ M, blockProb_nonneg F h₀ M, blockProb_le_one F h₀ M⟩
  have hX : ∀ b : Fin (r / 3), HasLaw (X b) Ber((1 : ℕ), 0, p) P := fun b ↦ by
    let E : Set Ω := {ω | isObstacleBlock (fun j ↦ F.field j ω) x h₀ M b.1}
    have hlaw_ind := ProbabilityTheory.hasLaw_indicator_one_bernoulliMeasure (P := P) (M := ℕ)
      (measurableSet_isObstacleBlock F x h₀ M b.1).nullMeasurableSet
    rw [(Subtype.ext (measureReal_isObstacleBlock F x h₀ M b.1) :
      (⟨P.real E, measureReal_nonneg, measureReal_le_one⟩ : unitInterval) = p)] at hlaw_ind
    rwa [show X b = E.indicator (1 : Ω → ℕ) by
      ext ω; simp [X, g, E, Set.indicator_apply, isObstacleBlock_iff]]
  have hsum := TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli (hblocks.comp g hg) hX
  rw [Fintype.card_fin] at hsum
  have hsum_eq :
      (fun ω ↦ ∑ b : Fin (r / 3), (g b ∘ fun ω (k : S b) ↦ F.field k.1 ω) ω) =
        fun ω ↦ obstacleCount (fun j ↦ F.field j ω) x r h₀ M := by
    ext ω; rw [obstacleCount_eq_sum]; exact Finset.sum_congr rfl fun b _ ↦ by simp [g]
  rw [hsum_eq] at hsum
  exact hsum

/-- Exact Binomial probability mass formula for `obstacleCount` (Sec. III.C, Eq. (49a)):
$\Pr[n(r) = m] =
\binom{\lfloor r / 3 \rfloor}{m} \mu(M)^m (1 - \mu(M))^{\lfloor r / 3 \rfloor - m}$. -/
theorem measureReal_obstacleCount_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (F : PowerLawFieldModel P) (x r m : ℕ) (h₀ M : ℝ) :
    P.real {ω | obstacleCount (fun j ↦ F.field j ω) x r h₀ M = m} =
      ((r / 3).choose m : ℝ) * (blockProb F h₀ M) ^ m * (1 - blockProb F h₀ M) ^ (r / 3 - m) := by
  let X : Ω → ℕ := fun ω ↦ obstacleCount (fun j ↦ F.field j ω) x r h₀ M
  let p : unitInterval := ⟨blockProb F h₀ M, blockProb_nonneg F h₀ M, blockProb_le_one F h₀ M⟩
  have hlaw : HasLaw X (binomial (r / 3) p) P := hasLaw_obstacleCount F x r h₀ M
  have hpre : {ω | X ω = m} = X ⁻¹' {m} := rfl
  rw [hpre, Measure.real_def, ← Measure.map_apply_of_aemeasurable hlaw.aemeasurable
    (MeasurableSet.singleton m), hlaw.map_eq, ← Measure.real_def, binomial_real_singleton]

/-- Exact Bochner expectation of `obstacleCount` on the probability space `(Ω, P)`:
$\mathbb{E}[n(r)] = \int n(r)\,dP = \lfloor r / 3 \rfloor \mu(M)$. -/
theorem integral_obstacleCount_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (F : PowerLawFieldModel P) (x r : ℕ) (h₀ M : ℝ) :
    (∫ ω, (obstacleCount (fun j ↦ F.field j ω) x r h₀ M : ℝ) ∂P) =
      ((r / 3 : ℕ) : ℝ) * blockProb F h₀ M := by
  let p : unitInterval := ⟨blockProb F h₀ M, blockProb_nonneg F h₀ M, blockProb_le_one F h₀ M⟩
  have hlaw := hasLaw_obstacleCount F x r h₀ M
  have hm : Measurable (Nat.cast : ℕ → ℝ) := .of_discrete
  have hlaw_real :
      HasLaw (fun ω ↦ (obstacleCount (fun j ↦ F.field j ω) x r h₀ M : ℝ))
        ((binomial (r / 3) p).map (Nat.cast : ℕ → ℝ)) P :=
    { aemeasurable := hm.comp_aemeasurable hlaw.aemeasurable
      map_eq := by
        change Measure.map (Nat.cast ∘ fun ω ↦ obstacleCount (fun j ↦ F.field j ω) x r h₀ M) P = _
        rw [← AEMeasurable.map_map_of_aemeasurable hm.aemeasurable hlaw.aemeasurable, hlaw.map_eq] }
  have hint := ProbabilityTheory.integral_of_hasLaw_binomial hlaw_real
  simpa only [p, mul_comm] using hint

end BlockProbabilityAndLaw

section AsymptoticScaling

/-- Expected number of obstacle blocks $\mathbb{E}[n(r)] = \lfloor r / 3 \rfloor \mu(r^\beta)$.
-/
def expectedObstacleCount {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (F : PowerLawFieldModel P) (r : ℕ) (h₀ β : ℝ) : ℝ :=
  ((r / 3 : ℕ) : ℝ) * blockProb F h₀ ((r : ℝ) ^ β)

/-- Definitional expansion of `expectedObstacleCount`. -/
lemma expectedObstacleCount_def {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (F : PowerLawFieldModel P) (r : ℕ) (h₀ β : ℝ) :
    expectedObstacleCount F r h₀ β = ((r / 3 : ℕ) : ℝ) * blockProb F h₀ ((r : ℝ) ^ β) := by
  rfl

/-- `expectedObstacleCount F r h₀ β` agrees with the true probability-space expectation
$\int \omega, (n(r)(\omega) : \mathbb{R})\,dP(\omega)$. -/
lemma integral_obstacleCount_rpow_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (F : PowerLawFieldModel P) (x r : ℕ) (h₀ β : ℝ) :
    (∫ ω, (obstacleCount (fun j ↦ F.field j ω) x r h₀ ((r : ℝ) ^ β) : ℝ) ∂P) =
      expectedObstacleCount F r h₀ β := by
  rw [integral_obstacleCount_eq, expectedObstacleCount_def]

/-- Nonnegativity of `expectedObstacleCount`. -/
lemma expectedObstacleCount_nonneg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (F : PowerLawFieldModel P) (r : ℕ) (h₀ β : ℝ) :
    0 ≤ expectedObstacleCount F r h₀ β :=
  mul_nonneg (Nat.cast_nonneg _) (blockProb_nonneg F h₀ _)

/-- Asymptotic scaling of the single-block obstacle probability:
$\mu(r^\beta) / (C_0 p(h_0)^2 r^{-\alpha \beta}) \to 1$ as $r \to \infty$. -/
theorem tendsto_blockProb_rpow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (F : PowerLawFieldModel P) {h₀ β : ℝ} (hβ : 0 < β)
    (hp : 0 < typicalProb F h₀) :
    Tendsto
      (fun r : ℕ ↦
        blockProb F h₀ ((r : ℝ) ^ β) /
          (F.C₀ * (typicalProb F h₀) ^ 2 * (r : ℝ) ^ (-(F.α * β))))
      atTop (nhds 1) := by
  refine (F.htail.comp
    ((tendsto_rpow_atTop hβ).comp (tendsto_natCast_atTop_atTop (R := ℝ)))).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with r _
  have hrpow : ((r : ℝ) ^ β) ^ (-F.α) = (r : ℝ) ^ (-(F.α * β)) := by
    rw [← Real.rpow_mul (Nat.cast_nonneg r), mul_comm β (-F.α), neg_mul]
  dsimp only [Function.comp_def]
  rw [blockProb_def, hrpow]
  field_simp [hp.ne']

/-- Asymptotic scaling of the expected obstacle count:
$\mathbb{E}[n(r)] / (C_0 p(h_0)^2 r^{1 - \alpha \beta} / 3) \to 1$ as $r \to \infty$. -/
theorem tendsto_expectedObstacleCount {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (F : PowerLawFieldModel P) {h₀ β : ℝ} (hβ : 0 < β)
    (hp : 0 < typicalProb F h₀) :
    Tendsto
      (fun r : ℕ ↦
        expectedObstacleCount F r h₀ β /
          (F.C₀ * (typicalProb F h₀) ^ 2 * (r : ℝ) ^ (1 - F.α * β) / 3))
      atTop (nhds 1) := by
  have hdiv3 : Tendsto (fun r : ℕ ↦ ((r / 3 : ℕ) : ℝ) / ((r : ℝ) / 3)) atTop (nhds 1) := by
    have hlow : Tendsto (fun r : ℕ ↦ 1 - 3 / (r : ℝ)) atTop (nhds 1) := by
      simpa using tendsto_const_nhds.sub
        (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with r hr
      have hrpos : (0 : ℝ) < (r : ℝ) := by positivity
      have hcast : (r : ℝ) < 3 * ((r / 3 : ℕ) : ℝ) + 3 := by
        exact_mod_cast (by omega : r < 3 * (r / 3) + 3)
      rw [le_div_iff₀ (by positivity)]
      linarith [mul_div_cancel₀ (3 : ℝ) hrpos.ne']
    · filter_upwards [eventually_ge_atTop 1] with r hr
      have hcast : 3 * ((r / 3 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast Nat.mul_div_le r 3
      rw [div_le_one (by positivity)]
      linarith
  have hprod := hdiv3.mul (tendsto_blockProb_rpow F hβ hp)
  rw [one_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with r hr
  have hrpos : (0 : ℝ) < (r : ℝ) := by positivity
  have hrpow : (r : ℝ) ^ (1 - F.α * β) = (r : ℝ) * (r : ℝ) ^ (-(F.α * β)) := by
    rw [sub_eq_add_neg, Real.rpow_add hrpos, Real.rpow_one]
  rw [expectedObstacleCount_def, hrpow]
  field_simp [F.hC₀.ne', hp.ne', hrpos.ne', (Real.rpow_pos_of_pos hrpos _).ne']

end AsymptoticScaling

section ChernoffAndBorelCantelli

private lemma summable_exp_neg_mul_rpow {D γ : ℝ} (hD : 0 < D) (hγ : 0 < γ) :
    Summable (fun r : ℕ ↦ Real.exp (-D * (r : ℝ) ^ γ)) := by
  have ho := (isLittleO_exp_neg_mul_rpow_atTop hD (-(2 / γ))).comp_tendsto
    ((tendsto_rpow_atTop hγ).comp tendsto_natCast_atTop_atTop)
  have hbound := ho.bound zero_lt_one
  simp only [Function.comp_def, one_mul, Real.norm_of_nonneg (Real.exp_pos _).le] at hbound
  rw [Filter.eventually_atTop] at hbound
  rcases hbound with ⟨N, hN⟩
  have hs : Summable (fun r : ℕ ↦ 1 / (r : ℝ) ^ (2 : ℝ)) :=
    Real.summable_one_div_nat_rpow.mpr (by norm_num)
  rw [← summable_nat_add_iff (N + 1)] at hs ⊢
  refine hs.of_nonneg_of_le (fun n ↦ (Real.exp_pos _).le) (fun n ↦ ?_)
  have h1 : 0 < ((n + (N + 1) : ℕ) : ℝ) := by positivity
  have hr :
      (((n + (N + 1) : ℕ) : ℝ) ^ γ) ^ (-(2 / γ)) =
        1 / ((n + (N + 1) : ℕ) : ℝ) ^ (2 : ℝ) := by
    rw [← Real.rpow_mul h1.le, mul_neg, mul_div_cancel₀ _ hγ.ne', Real.rpow_neg h1.le, one_div]
  have hNn := hN (n + (N + 1)) (by omega)
  rw [hr, Real.norm_of_nonneg (by positivity)] at hNn
  exact hNn

private lemma ae_eventually_notMem_of_summable_measureReal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {s : ℕ → Set Ω}
    (hs : Summable (fun r ↦ P.real (s r))) :
    ∀ᵐ ω ∂P, ∀ᶠ r in atTop, ω ∉ s r := by
  refine ae_eventually_notMem ?_
  have htsum := hs.tsum_ofReal_ne_top
  simpa only [Measure.real, ENNReal.ofReal_toReal (measure_ne_top P _)] using htsum

/-- Almost-sure convergence of $n(r) / \mathbb{E}[n(r)] \to 1$ as $r \to \infty$ for
$0 < \beta < 1 / \alpha$ and $p(h_0) > 0$. -/
theorem obstacleCount_ratio_tendsto_one_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (F : PowerLawFieldModel P) (x : ℕ) {h₀ β : ℝ} (hβ : 0 < β)
    (hβα : β < 1 / F.α) (hp : 0 < typicalProb F h₀) :
    ∀ᵐ ω ∂P,
      Tendsto
        (fun r : ℕ ↦
          (obstacleCount (fun j ↦ F.field j ω) x r h₀ ((r : ℝ) ^ β) : ℝ) /
            expectedObstacleCount F r h₀ β)
        atTop (nhds 1) := by
  have hγ : 0 < 1 - F.α * β := by
    have hmul : F.α * β < 1 := (lt_div_iff₀' F.hα).mp hβα
    linarith
  let A : ℝ := F.C₀ * (typicalProb F h₀) ^ 2 / 3
  have hA : 0 < A := by positivity [F.hC₀, hp]
  have hev_mean :
      ∀ᶠ r : ℕ in atTop,
        (1 / 2 : ℝ) * (A * (r : ℝ) ^ (1 - F.α * β)) ≤ expectedObstacleCount F r h₀ β := by
    have hev_rat := (tendsto_expectedObstacleCount F hβ hp).eventually
      (Ici_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
    filter_upwards [hev_rat, eventually_ge_atTop 1] with r hr_rat _
    have hrpos : (0 : ℝ) < (r : ℝ) := by positivity
    have hden : 0 < F.C₀ * (typicalProb F h₀) ^ 2 * (r : ℝ) ^ (1 - F.α * β) / 3 := by
      have : 0 < (r : ℝ) ^ (1 - F.α * β) := Real.rpow_pos_of_pos hrpos _
      positivity [F.hC₀, hp]
    exact (show (1 / 2 : ℝ) * (A * (r : ℝ) ^ (1 - F.α * β)) =
      (1 / 2 : ℝ) * (F.C₀ * (typicalProb F h₀) ^ 2 * (r : ℝ) ^ (1 - F.α * β) / 3) by
        dsimp only [A]; ring).trans_le ((le_div_iff₀ hden).mp hr_rat)
  rw [Filter.eventually_atTop] at hev_mean
  rcases hev_mean with ⟨R₀, hR₀⟩
  let E_hi : ℕ → ℕ → Set Ω := fun k r ↦
    {ω | (1 + (1 / (k + 1 : ℝ))) * expectedObstacleCount F r h₀ β ≤
      (obstacleCount (fun j ↦ F.field j ω) x r h₀ ((r : ℝ) ^ β) : ℝ)}
  let E_lo : ℕ → ℕ → Set Ω := fun k r ↦
    {ω | (obstacleCount (fun j ↦ F.field j ω) x r h₀ ((r : ℝ) ^ β) : ℝ) ≤
      (1 - (1 / (k + 1 : ℝ))) * expectedObstacleCount F r h₀ β}
  have hmean_eq (r : ℕ) :
      (⟨blockProb F h₀ ((r : ℝ) ^ β),
        blockProb_nonneg F h₀ _, blockProb_le_one F h₀ _⟩ : unitInterval).1 *
        (r / 3 : ℕ) = expectedObstacleCount F r h₀ β := by
    rw [expectedObstacleCount_def, mul_comm]
  have hae_k :
      ∀ k : ℕ, ∀ᵐ ω ∂P,
        (∀ᶠ r in atTop, ω ∉ E_hi k r) ∧ (∀ᶠ r in atTop, ω ∉ E_lo k r) := fun k ↦ by
    let δ : ℝ := 1 / (k + 1 : ℝ)
    have hδ : 0 < δ := by positivity
    let D : ℝ := (1 / 2 : ℝ) * A * (δ ^ 2 / (2 + 2 * δ / 3))
    have hsum_exp : Summable (fun r : ℕ ↦ Real.exp (-D * (r : ℝ) ^ (1 - F.α * β))) :=
      summable_exp_neg_mul_rpow (by positivity) hγ
    have hD_eq (n : ℕ) :
        -D * ((n + R₀ : ℕ) : ℝ) ^ (1 - F.α * β) =
          -((1 / 2 : ℝ) * (A * ((n + R₀ : ℕ) : ℝ) ^ (1 - F.α * β)) *
            (δ ^ 2 / (2 + 2 * δ / 3))) := by dsimp only [D]; ring
    have hsum_hi : Summable (fun r : ℕ ↦ P.real (E_hi k r)) := by
      rw [← summable_nat_add_iff R₀] at hsum_exp ⊢
      refine hsum_exp.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_)
      have hch := ProbabilityTheory.measureReal_ge_one_add_mul_le_exp_of_hasLaw_binomial
        (hasLaw_obstacleCount F x (n + R₀) h₀ (((n + R₀ : ℕ) : ℝ) ^ β)) hδ.le
      rw [hmean_eq] at hch
      refine hch.trans (Real.exp_le_exp.mpr ?_)
      have hmul := mul_le_mul_of_nonneg_right (hR₀ (n + R₀) (by omega))
        (by positivity : 0 ≤ δ ^ 2 / (2 + 2 * δ / 3))
      linarith [show -(expectedObstacleCount F (n + R₀) h₀ β) * δ ^ 2 / (2 + 2 * δ / 3) =
        -(expectedObstacleCount F (n + R₀) h₀ β * (δ ^ 2 / (2 + 2 * δ / 3))) by ring, hD_eq n]
    have hsum_lo : Summable (fun r : ℕ ↦ P.real (E_lo k r)) := by
      rw [← summable_nat_add_iff R₀] at hsum_exp ⊢
      refine hsum_exp.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_)
      have hch := ProbabilityTheory.measureReal_le_one_sub_mul_le_exp_of_hasLaw_binomial
        (hasLaw_obstacleCount F x (n + R₀) h₀ (((n + R₀ : ℕ) : ℝ) ^ β)) hδ.le
      rw [hmean_eq] at hch
      refine hch.trans (Real.exp_le_exp.mpr ?_)
      have h1 :
          expectedObstacleCount F (n + R₀) h₀ β * (δ ^ 2 / (2 + 2 * δ / 3)) ≤
            expectedObstacleCount F (n + R₀) h₀ β * (δ ^ 2 / 2) :=
        mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_left (sq_nonneg δ) (by norm_num) (by linarith))
          (expectedObstacleCount_nonneg F _ _ _)
      have h2 := mul_le_mul_of_nonneg_right (hR₀ (n + R₀) (by omega))
        (by positivity : 0 ≤ δ ^ 2 / (2 + 2 * δ / 3))
      linarith [show -(expectedObstacleCount F (n + R₀) h₀ β) * δ ^ 2 / 2 =
        -(expectedObstacleCount F (n + R₀) h₀ β * (δ ^ 2 / 2)) by ring, hD_eq n]
    exact (ae_eventually_notMem_of_summable_measureReal hsum_hi).and
      (ae_eventually_notMem_of_summable_measureReal hsum_lo)
  filter_upwards [ae_all_iff.mpr hae_k] with ω hω
  rw [Metric.tendsto_atTop]
  intro ε hε
  rcases exists_nat_one_div_lt hε with ⟨k, hk⟩
  have hδ_lt : 1 / (k + 1 : ℝ) < ε := by simpa [one_div] using hk
  have hev_all :
      ∀ᶠ r in atTop,
        r ≥ max R₀ 1 ∧
          (obstacleCount (fun j ↦ F.field j ω) x r h₀ ((r : ℝ) ^ β) : ℝ) <
            (1 + 1 / (k + 1 : ℝ)) * expectedObstacleCount F r h₀ β ∧
          (1 - 1 / (k + 1 : ℝ)) * expectedObstacleCount F r h₀ β <
            (obstacleCount (fun j ↦ F.field j ω) x r h₀ ((r : ℝ) ^ β) : ℝ) := by
    filter_upwards [eventually_ge_atTop (max R₀ 1), (hω k).1, (hω k).2] with r hr hnhi hnlo
    simp only [E_hi, E_lo, Set.mem_ofPred_eq, not_le] at hnhi hnlo
    exact ⟨hr, hnhi, hnlo⟩
  rcases Filter.eventually_atTop.mp hev_all with ⟨N, hN⟩
  refine ⟨N, fun r hr ↦ ?_⟩
  rcases hN r hr with ⟨hr_max, hhi, hlo⟩
  have hrpos : (0 : ℝ) < (r : ℝ) := by
    have : 1 ≤ r := (le_max_right R₀ 1).trans hr_max
    positivity
  have hμ_pos : 0 < expectedObstacleCount F r h₀ β := by
    have : 0 < (r : ℝ) ^ (1 - F.α * β) := Real.rpow_pos_of_pos hrpos _
    exact lt_of_lt_of_le (by positivity) (hR₀ r ((le_max_left R₀ 1).trans hr_max))
  rw [Real.dist_eq, abs_lt]
  have hupper :
      (obstacleCount (fun j ↦ F.field j ω) x r h₀ ((r : ℝ) ^ β) : ℝ) /
          expectedObstacleCount F r h₀ β - 1 < 1 / (k + 1 : ℝ) := by
    linarith [(div_lt_iff₀ hμ_pos).mpr hhi]
  have hlower :
      -(1 / (k + 1 : ℝ)) <
        (obstacleCount (fun j ↦ F.field j ω) x r h₀ ((r : ℝ) ^ β) : ℝ) /
            expectedObstacleCount F r h₀ β - 1 := by
    linarith [(lt_div_iff₀ hμ_pos).mpr hlo]
  exact ⟨lt_of_lt_of_le (neg_lt_neg hδ_lt) hlower.le, hupper.trans hδ_lt⟩

/-- Almost-sure convergence $n(r) / \int n(r)\,dP \to 1$ expressed directly against the
probability-space Bochner expectation (Sec. III.C, Eq. (48)). -/
theorem obstacleCount_div_integral_tendsto_one_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (F : PowerLawFieldModel P) (x : ℕ) {h₀ β : ℝ} (hβ : 0 < β)
    (hβα : β < 1 / F.α) (hp : 0 < typicalProb F h₀) :
    ∀ᵐ ω ∂P,
      Tendsto
        (fun r : ℕ ↦
          (obstacleCount (fun j ↦ F.field j ω) x r h₀ ((r : ℝ) ^ β) : ℝ) /
            ∫ ω', (obstacleCount (fun j ↦ F.field j ω') x r h₀ ((r : ℝ) ^ β) : ℝ) ∂P)
        atTop (nhds 1) := by
  simp_rw [integral_obstacleCount_rpow_eq]
  exact obstacleCount_ratio_tendsto_one_ae F x hβ hβα hp

/-- Eventual almost-sure lower bound on `obstacleCount`:
$n(r) \ge \frac{1}{2} \frac{C_0 p(h_0)^2 r^{1 - \alpha \beta}}{3}$ eventually as $r \to \infty$.
-/
theorem obstacleCount_eventually_ge_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (F : PowerLawFieldModel P) (x : ℕ) {h₀ β : ℝ} (hβ : 0 < β)
    (hβα : β < 1 / F.α) (hp : 0 < typicalProb F h₀) :
    ∀ᵐ ω ∂P,
      ∀ᶠ r : ℕ in atTop,
        (1 / 2 : ℝ) * (F.C₀ * (typicalProb F h₀) ^ 2 * (r : ℝ) ^ (1 - F.α * β) / 3) ≤
          (obstacleCount (fun j ↦ F.field j ω) x r h₀ ((r : ℝ) ^ β) : ℝ) := by
  have hev_mean :
      ∀ᶠ r : ℕ in atTop,
        0 < expectedObstacleCount F r h₀ β ∧
          0 < F.C₀ * (typicalProb F h₀) ^ 2 * (r : ℝ) ^ (1 - F.α * β) / 3 := by
    have hev_rat := (tendsto_expectedObstacleCount F hβ hp).eventually
      (Ici_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
    filter_upwards [hev_rat, eventually_ge_atTop 1] with r hr_rat hr1
    have hrpos : (0 : ℝ) < (r : ℝ) := by positivity
    have hden : 0 < F.C₀ * (typicalProb F h₀) ^ 2 * (r : ℝ) ^ (1 - F.α * β) / 3 := by
      have : 0 < (r : ℝ) ^ (1 - F.α * β) := Real.rpow_pos_of_pos hrpos _
      positivity [F.hC₀, hp]
    exact ⟨lt_of_lt_of_le (by positivity) ((le_div_iff₀ hden).mp hr_rat), hden⟩
  filter_upwards [obstacleCount_ratio_tendsto_one_ae F x hβ hβα hp] with ω hω
  have hprod := hω.mul (tendsto_expectedObstacleCount F hβ hp)
  rw [one_mul] at hprod
  have hratio :
      Tendsto
        (fun r : ℕ ↦
          (obstacleCount (fun j ↦ F.field j ω) x r h₀ ((r : ℝ) ^ β) : ℝ) /
            (F.C₀ * (typicalProb F h₀) ^ 2 * (r : ℝ) ^ (1 - F.α * β) / 3))
        atTop (nhds 1) :=
    hprod.congr' (hev_mean.mono fun r hr ↦ div_mul_div_cancel₀ hr.1.ne')
  have hev_half := hratio.eventually (Ici_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  filter_upwards [hev_half, hev_mean] with r hr_half hr_pos
  exact (le_div_iff₀ hr_pos.2).mp hr_half

end ChernoffAndBorelCantelli

section DisjointBlockSubsequence

/-- Almost-sure existence of a strong obstacle along the 3-site spaced arithmetic progression
$y_m = x + R + 3 m$ ($R \ge 3$). -/
theorem ae_exists_strongObstacle_along_seq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (F : PowerLawFieldModel P) (x : ℕ) {R : ℕ} (hR : 3 ≤ R)
    {h₀ A : ℝ} (hp : 0 < typicalProb F h₀) (hA : 0 < A) :
    let y : ℕ → ℕ := fun m ↦ x + R + 3 * m
    ∀ᵐ ω ∂P,
      ∃ m : ℕ,
        |F.field (y m - 1) ω| < h₀ ∧
          A * ((y m + 1 - x : ℕ) : ℝ) ^ (1 / F.α) < |F.field (y m) ω| ∧
          |F.field (y m + 1) ω| < h₀ := by
  intro y
  let M : ℕ → ℝ := fun m ↦ A * ((y m + 1 - x : ℕ) : ℝ) ^ (1 / F.α)
  let S : ℕ → Set Ω := fun m ↦
    {ω | |F.field (y m - 1) ω| < h₀ ∧ M m < |F.field (y m) ω| ∧ |F.field (y m + 1) ω| < h₀}
  have hS_obs (m : ℕ) :
      S m = {ω | isObstacleBlock (fun j ↦ F.field j ω) (x + R - 2) h₀ (M m) m} := by
    ext ω
    simp only [S, Set.mem_ofPred_eq, isObstacleBlock_iff,
      show x + R - 2 + 1 + 3 * m = y m - 1 by dsimp only [y]; omega,
      show x + R - 2 + 2 + 3 * m = y m by dsimp only [y]; omega,
      show x + R - 2 + 3 + 3 * m = y m + 1 by dsimp only [y]; omega]
  have hS_meas (m : ℕ) : MeasurableSet (S m) := by
    rw [hS_obs m]; exact measurableSet_isObstacleBlock F (x + R - 2) h₀ (M m) m
  have hS_prob (m : ℕ) : P.real (S m) = blockProb F h₀ (M m) := by
    rw [hS_obs m]; exact measureReal_isObstacleBlock F (x + R - 2) h₀ (M m) m
  let B : ℕ → Finset ℕ := fun m ↦ {y m - 1, y m, y m + 1}
  have hdisj : Pairwise (Disjoint on B) := fun m₁ m₂ hne ↦ by
    change Disjoint (B m₁) (B m₂)
    rw [Finset.disjoint_left]
    intro k hk₁ hk₂
    simp only [B, Finset.mem_insert, Finset.mem_singleton, y] at hk₁ hk₂
    exact hne (by omega)
  have hblocks :=
    ProbabilityTheory.iIndepFun.finsets_comp (fun k ↦ (F.hmeas k).aemeasurable) F.hindep B hdisj
  let T : ∀ m : ℕ, Set ((k : B m) → ℝ) := fun m ↦
    {u | |u ⟨y m - 1, by simp [B]⟩| < h₀ ∧
      M m < |u ⟨y m, by simp [B]⟩| ∧
      |u ⟨y m + 1, by simp [B]⟩| < h₀}
  have hT_compl (m : ℕ) : MeasurableSet (T m)ᶜ := by
    refine MeasurableSet.compl ?_
    have hT_eq :
        T m =
          {u : (k : B m) → ℝ | |u ⟨y m - 1, by simp [B]⟩| < h₀} ∩
            ({u : (k : B m) → ℝ | M m < |u ⟨y m, by simp [B]⟩|} ∩
              {u : (k : B m) → ℝ | |u ⟨y m + 1, by simp [B]⟩| < h₀}) := by
      ext u; simp [T]
    have hm (k : B m) : Measurable (fun u : (k : B m) → ℝ ↦ |u k|) :=
      continuous_abs.measurable.comp (measurable_pi_apply k)
    rw [hT_eq]
    exact (measurableSet_Iio.preimage (hm _)).inter
      ((measurableSet_Ioi.preimage (hm _)).inter (measurableSet_Iio.preimage (hm _)))
  have hinter_exp (N : ℕ) :
      P.real (⋂ m ∈ Finset.range N, (S m)ᶜ) ≤ Real.exp (-∑ m ∈ Finset.range N, P.real (S m)) := by
    have hind := hblocks.measure_inter_preimage_eq_mul (Finset.range N) (fun m _ ↦ hT_compl m)
    simp_rw [show ∀ m : ℕ, (fun ω (k : B m) ↦ F.field k.1 ω) ⁻¹' (T m)ᶜ = (S m)ᶜ by
      intro m; ext ω; simp [T, S]] at hind
    rw [measureReal_def, hind, ENNReal.toReal_prod, Finset.prod_congr rfl fun m _ ↦ by
      rw [← Measure.real_def, measureReal_compl (hS_meas m), Measure.real_def, measure_univ,
        ENNReal.toReal_one]]
    refine (Finset.prod_le_prod₀ (fun m _ ↦ sub_nonneg.mpr measureReal_le_one) fun m _ ↦ ?_).trans
      (by rw [← Real.exp_sum, Finset.sum_neg_distrib])
    linarith [Real.add_one_le_exp (-P.real (S m))]
  have hM_tendsto : Tendsto M atTop atTop := by
    have hlin : Tendsto (fun m : ℕ ↦ ((y m + 1 - x : ℕ) : ℝ)) atTop atTop := by
      rw [show (fun m : ℕ ↦ ((y m + 1 - x : ℕ) : ℝ)) =
          fun m : ℕ ↦ (R + 1 : ℝ) + 3 * (m : ℝ) by
        ext m
        have hy_eq : y m + 1 - x = R + 1 + 3 * m := by
          dsimp only [y]
          omega
        rw [hy_eq]
        push_cast
        ring]
      exact tendsto_const_nhds.add_atTop
        (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))
    exact ((tendsto_rpow_atTop (one_div_pos.mpr F.hα)).comp hlin).const_mul_atTop hA
  rcases Filter.eventually_atTop.mp ((F.htail.comp hM_tendsto).eventually
    (Ici_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))) with ⟨m₀, hm₀⟩
  let c : ℝ := (typicalProb F h₀) ^ 2 * (1 / 2 : ℝ) * F.C₀ * A ^ (-F.α) / (R + 4 : ℝ)
  have hc_pos : 0 < c := by
    have : 0 < A ^ (-F.α) := Real.rpow_pos_of_pos hA _; positivity [hp, F.hC₀]
  have hm_ge (m : ℕ) (hm : m₀ ≤ m) : c * (1 / (m + 1 : ℝ)) ≤ P.real (S m) := by
    have hyx : y m + 1 - x = R + 1 + 3 * m := by dsimp only [y]; omega
    have hyx_pos : (0 : ℝ) < ((y m + 1 - x : ℕ) : ℝ) := by rw [hyx]; positivity
    have hM_rpow : (M m) ^ (-F.α) = A ^ (-F.α) / ((y m + 1 - x : ℕ) : ℝ) := by
      dsimp only [M]
      rw [Real.mul_rpow hA.le (Real.rpow_pos_of_pos hyx_pos _).le, ← Real.rpow_mul hyx_pos.le,
        show (1 / F.α) * (-F.α) = -1 by field_simp [F.hα.ne'], Real.rpow_neg_one, div_eq_mul_inv]
    have htail_m := (le_div_iff₀ (mul_pos F.hC₀
      (Real.rpow_pos_of_pos (mul_pos hA (Real.rpow_pos_of_pos hyx_pos _)) _))).mp (hm₀ m hm)
    rw [hM_rpow, ← mul_div_assoc] at htail_m
    have hinv_le := one_div_le_one_div_of_le hyx_pos (show ((y m + 1 - x : ℕ) : ℝ) ≤
      (R + 4 : ℝ) * (m + 1 : ℝ) by
        exact_mod_cast (by have := Nat.mul_le_mul_right m hR; dsimp only [y]; nlinarith :
          y m + 1 - x ≤ (R + 4) * (m + 1)))
    have hA_pow_nn : 0 ≤ A ^ (-F.α) := (Real.rpow_pos_of_pos hA _).le
    calc
      c * (1 / (m + 1 : ℝ))
        = (typicalProb F h₀) ^ 2 * ((1 / 2 : ℝ) * (F.C₀ * A ^ (-F.α) *
            (1 / ((R + 4 : ℝ) * (m + 1 : ℝ))))) := by dsimp only [c]; field_simp
      _ ≤ (typicalProb F h₀) ^ 2 * ((1 / 2 : ℝ) * (F.C₀ * A ^ (-F.α) /
            ((y m + 1 - x : ℕ) : ℝ))) := by
          rw [← mul_one_div (F.C₀ * A ^ (-F.α))]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hinv_le (mul_nonneg F.hC₀.le hA_pow_nn))
            (by norm_num)) (sq_nonneg _)
      _ ≤ P.real (S m) := by
          rw [hS_prob m, blockProb_def]; exact mul_le_mul_of_nonneg_left htail_m (sq_nonneg _)
  have hsum_atTop : Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.range N, P.real (S m)) atTop atTop := by
    let tailConst : ℝ := -(c * ∑ m ∈ Finset.range m₀, (1 / (m + 1 : ℝ)))
    refine tendsto_atTop_mono' atTop ?_
      ((Real.tendsto_sum_range_one_div_nat_succ_atTop.const_mul_atTop hc_pos).atTop_add
        (tendsto_const_nhds (x := tailConst)))
    filter_upwards [eventually_ge_atTop m₀] with N hN
    have hcon := Finset.sum_Ico_consecutive (fun m : ℕ ↦ (1 / (m + 1 : ℝ))) (Nat.zero_le m₀) hN
    rw [Nat.Ico_zero_eq_range, Nat.Ico_zero_eq_range] at hcon
    calc
      c * (∑ m ∈ Finset.range N, (1 / (m + 1 : ℝ))) + tailConst
        = ∑ m ∈ Finset.Ico m₀ N, c * (1 / (m + 1 : ℝ)) := by
          dsimp only [tailConst]
          rw [← Finset.mul_sum, show ∑ m ∈ Finset.Ico m₀ N, (1 / (m + 1 : ℝ)) =
            ∑ m ∈ Finset.range N, (1 / (m + 1 : ℝ)) -
              ∑ m ∈ Finset.range m₀, (1 / (m + 1 : ℝ)) by linarith, mul_sub]
          ring
      _ ≤ ∑ m ∈ Finset.Ico m₀ N, P.real (S m) :=
          Finset.sum_le_sum fun m hm ↦ hm_ge m (Finset.mem_Ico.mp hm).1
      _ ≤ ∑ m ∈ Finset.range N, P.real (S m) :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun _ hk ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2)
            fun _ _ _ ↦ measureReal_nonneg
  have hexp_zero := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hsum_atTop)
  have hle_zero : P.real (⋂ m : ℕ, (S m)ᶜ) ≤ 0 := ge_of_tendsto hexp_zero
    (Filter.Eventually.of_forall fun N ↦ (measureReal_mono
      (Set.subset_iInter₂ fun m _ ↦ Set.iInter_subset (fun m ↦ (S m)ᶜ) m)).trans (hinter_exp N))
  have hmeas_zero : P (⋂ m : ℕ, (S m)ᶜ) = 0 :=
    (measureReal_eq_zero_iff).mp (le_antisymm hle_zero measureReal_nonneg)
  have heq_set :
      {ω | ¬ ∃ m : ℕ, |F.field (y m - 1) ω| < h₀ ∧
          A * ((y m + 1 - x : ℕ) : ℝ) ^ (1 / F.α) < |F.field (y m) ω| ∧
          |F.field (y m + 1) ω| < h₀} = ⋂ m : ℕ, (S m)ᶜ := by
    ext ω; simp [S, M]
  rw [ae_iff, heq_set, hmeas_zero]

end DisjointBlockSubsequence

end Papers.arxiv_2409_17242
