module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Valery V. Ryzhikov,
"Around Krygin-Atkinson, Shneiberg theorems, the recurrence with zero integrals",
arXiv:2411.13486 (v1), https://arxiv.org/abs/2411.13486.
Original paper copyright (c) 2024 Valery V. Ryzhikov, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2411_13486.CylindricalFlow
public import Papers.arxiv_2411_13486.InfiniteCascade
public import Papers.arxiv_2411_13486.ZeroIntegralRecurrence

import PaperLib.Analysis.LectureErgodicTransformations.PointwiseErgodic
import Mathlib.Analysis.PSeries
import Mathlib.Dynamics.Ergodic.AddCircleAdd
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup

/-!
# Concrete Dynamical Non-Vacuity Witnesses for Zero-Sum and Zero-Integral Recurrence

This module constructs four non-degenerate intended-domain dynamical systems from Valery V.
Ryzhikov, *Around Krygin-Atkinson, Shneiberg theorems, the recurrence with zero integrals*
(`arXiv:2411.13486v1`), jointly satisfying all hypotheses of the discrete-time and continuous-time
conservativity and recurrence theorems in `CylindricalCascade`, `CylindricalFlow`, `SpecialFlow`,
`InfiniteCascade`, and `ZeroIntegralRecurrence`:

1. **Irrational circle rotation and everywhere-nonzero balanced $\mathbb{Z}$-cocycle**:
   On `UnitAddCircle` ($\mathbb{R}/\mathbb{Z}$) with Haar probability `volume`, the irrational
   rotation $x \mapsto x + \sqrt{2} \bmod 1$ (`circleSqrtTwoRot`) is
   ergodic and the
   piecewise $\pm 1$ cocycle `circleBalancedZ` ($+1$ on $[0, 1/2)$ and
   $-1$ on
   $[1/2, 1)$) is everywhere nonzero, measurable, integrable, and of zero mean, instantiating
   Weiss's sublinear zero-sum recurrence, Krygin–Atkinson cylindrical conservativity, and metric
   topological zero-sum recurrence.

2. **Two-dimensional irrational Kronecker torus winding and smooth cosine observable**:
   On `UnitAddTorus (Fin 2)` ($\mathbb{T}^2$) with Haar probability `volume`, the winding flow with
   $\mathbb{Q}$-linearly independent frequency $\omega = (1, \sqrt{2})$
   (`kroneckerFreq`) is ergodic, and the smooth non-constant cosine
   observable
   `torusCosObs` ($z \mapsto \mathrm{Re}(e^{2\pi i z_0})$, via
   `UnitAddTorus.mFourier ![1, 0]`) has zero mean and nonempty open positive cap
   `torusPosCap`, instantiating cylindrical flow conservativity,
   Shneiberg's theorem,
   Denisova's theorem, the open-positive metric flow corollary, Diophantine torus winding
   recurrence, and measurable set return.

3. **Planar Euclidean special ergodic flow with non-constant roof**:
   Over the planar base $S = [0, 1) \subseteq \mathbb{R}$ with normalized Lebesgue probability
   measure `planarBaseMeasure`, irrational rotation mod $1$
   (`planarIrrationalRot`), non-constant linear roof $r(a) = 1 + a$
   (`planarRoof`,
   total area $3/2$), and fiber-balanced observable $(a, b) \mapsto 2b - r(a)$
   (`planarFiberObs`), instantiating local positive-measure zero-integral
   return, planar
   Euclidean topological recurrence, and special-flow set return on
   `SpecialPhaseL2`.

4. **Infinite-measure ($\mu(X) = \infty$) atomless standard Borel Kakutani skyscraper**:
   Over `(UnitAddCircle, volume, circleSqrtTwoRot)` with non-integrable integer roof
   $h(x) = \lfloor \iota(x)^{-1} \rfloor + 1$ (`skyscraperRoof`,
   $\int h\,\mathrm{d}\mathrm{vol} = \infty$), the Kakutani tower
   `SkyscraperSpace`
   carries an infinite (`skyscraperMeasure univ = ⊤`), $\sigma$-finite, atomless
   (`NullSingletonClass`, `IsAtomless`) measure on a `StandardBorelSpace`, an ergodic conservative
   skyscraper automorphism `skyscraperMap`, and an integrable zero-mean
   base cocycle
   `skyscraperBalancedZ`, instantiating the infinite Krygin–Atkinson
   theorem in both
   its standard Borel atomless and conservative $\sigma$-finite forms.

## Main declarations

- `circleSqrtTwoRot`,
  `ergodic_circleSqrtTwoRot`,
  `circleBalancedZ`, `circleBalancedZ_ne_zero`,
  `integral_circleBalancedZ`,
  `tendsto_measure_birkhoffSum_circleBalancedZ_gt`,
  `ae_infinite_birkhoffSum_circleBalancedZ_eq_zero`,
  `conservative_cylindricalCascade_circleSqrtTwoRot`,
  `ae_exists_strictMono_tendsto_birkhoffSum_circleBalancedZ_eq_zero`,
  `ae_exists_strictMono_mem_birkhoffSum_circleBalancedZ_eq_zero`
- `kroneckerFreq`,
  `linearIndependent_kroneckerFreq`,
  `isErgodicSemiflow_torusWindingFlow_kroneckerFreq`,
  `torusCosObs`, `continuous_torusCosObs`,
  `integral_torusCosObs`, `torusPosCap`,
  `volume_torusPosCap_ne_zero`,
  `conservative_cylindricalFlow_kroneckerFreq_torusCosObs`,
  `ae_exists_strictMono_tendsto_atTop_kroneckerFreq_torusCosObs`,
  `ae_exists_strictMono_tendsto_zero_integral_kroneckerFreq_compact`,
  `ae_exists_strictMono_tendsto_zero_integral_kroneckerFreq_openPos`,
  `ae_exists_strictMono_tendsto_zero_integral_kroneckerFreq_torus`,
  `ae_restrict_torusPosCap_exists_strictMono_mem_zero_integral`
- `planarBaseMeasure`, `unitAddCircleEquivIco`,
  `planarIrrationalRot`,
  `ergodic_planarIrrationalRot`,
  `planarRoof`, `integral_planarRoof`,
  `planarFiberObs`, `integral_planarFiberObs`,
  `planarUpperPosSet`,
  `measure_planarUpperPosSet_ne_zero`,
  `exists_measurableSubset_pos_dist_lt_planarSpecialFlow`,
  `ae_exists_strictMono_tendsto_zero_integral_planarSpecialFlow`,
  `ae_restrict_planarUpperPosSet_exists_strictMono_mem_zero_integral`
- `skyscraperRoof`,
  `lintegral_skyscraperRoof_eq_top`,
  `skyscraperSet`, `SkyscraperSpace`,
  `skyscraperMeasure`,
  `skyscraperMeasure_univ_eq_top`,
  `skyscraperEquiv`, `skyscraperMap`,
  `ergodic_skyscraperMap`,
  `conservative_skyscraperMap`,
  `skyscraperBalancedZ`,
  `integral_skyscraperBalancedZ`,
  `conservative_cylindricalCascade_skyscraper_standardBorel`,
  `conservative_cylindricalCascade_skyscraper_sigmaFinite`,
  `ae_infinite_birkhoffSum_skyscraperBalancedZ_eq_zero`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2411.13486v1`):
- Section 1 (`lines 53–63`) and Section 3 (`lines 187–190`): ergodic circle rotation and balanced
  integer cocycle witnessing Krygin–Atkinson conservativity, metric zero-sum recurrence, and
  sublinear zero-sum recurrence (`circleSqrtTwoRot`,
  `circleBalancedZ`).
- Abstract (`line 39`), Section 1 (`lines 65–88`), and Section 2 (`lines 97–98, 137`): irrational
  torus winding flow and smooth zero-mean observable witnessing Shneiberg's theorem, Denisova's
  theorem, open-positive metric flow recurrence, Diophantine torus winding recurrence, and general
  set return (`kroneckerFreq`, `torusCosObs`,
  `torusPosCap`).
- Section 1 (`lines 82–83`) and Section 2 (`lines 91–98, 126–145`): planar under-graph special
  ergodic flow over $[0, 1) \subseteq \mathbb{R}$ with non-constant roof witnessing the positive
  local zero-integral return lemma, planar Euclidean topological recurrence, and special-flow set
  return (`planarIrrationalRot`, `planarRoof`,
  `planarFiberObs`).
- Section 3 (`lines 148–166`): genuinely infinite-measure ($\mu(X) = \infty$) atomless standard
  Borel Kakutani skyscraper witnessing the infinite Krygin–Atkinson theorem
  (`SkyscraperSpace`, `skyscraperMeasure`,
  `skyscraperMap`, `skyscraperBalancedZ`).
-/

@[expose] public section

open Filter Function Set TopologicalSpace
open scoped ENNReal Interval Topology

/-! ### 1. Irrational Circle Rotation and Everywhere-Nonzero Balanced `ℤ`-Cocycle -/

namespace Papers.arxiv_2411_13486

open MeasureTheory Dynamics

section CircleWitness
/-- Irrational rotation $x \mapsto x + \sqrt{2} \bmod 1$ on `UnitAddCircle` as a measurable
automorphism. -/
noncomputable def circleSqrtTwoRot : UnitAddCircle ≃ᵐ UnitAddCircle :=
  MeasurableEquiv.addRight ((Real.sqrt 2 : ℝ) : UnitAddCircle)
/-- Definitional unfolding of `circleSqrtTwoRot`. -/
lemma circleSqrtTwoRot_def :
    circleSqrtTwoRot = MeasurableEquiv.addRight ((Real.sqrt 2 : ℝ) : UnitAddCircle) := rfl

@[simp, grind =]
lemma circleSqrtTwoRot_apply (x : UnitAddCircle) :
    circleSqrtTwoRot x = x + ((Real.sqrt 2 : ℝ) : UnitAddCircle) := rfl

@[simp, grind =]
lemma circleSqrtTwoRot_symm_apply (x : UnitAddCircle) :
    circleSqrtTwoRot.symm x = x + -((Real.sqrt 2 : ℝ) : UnitAddCircle) := by
  simp [circleSqrtTwoRot_def]
/-- `circleSqrtTwoRot` preserves Haar probability `volume` on
`UnitAddCircle`. -/
theorem measurePreserving_circleSqrtTwoRot :
    MeasurePreserving circleSqrtTwoRot volume volume :=
  measurePreserving_add_right volume ((Real.sqrt 2 : ℝ) : UnitAddCircle)
/-- The irrational rotation `circleSqrtTwoRot` is ergodic with respect to
Haar
probability `volume` on `UnitAddCircle`. -/
theorem ergodic_circleSqrtTwoRot : Ergodic circleSqrtTwoRot volume := by
  change Ergodic (· + ((Real.sqrt 2 : ℝ) : UnitAddCircle)) volume
  rw [AddCircle.ergodic_add_right, ← AddCircle.denseRange_zsmul_iff,
    AddCircle.denseRange_zsmul_coe_iff, div_one]
  exact irrational_sqrt_two
/-- Everywhere-nonzero balanced integer cocycle on `UnitAddCircle`, taking value `+1` on $[0, 1/2)$
and `-1` on $[1/2, 1)$ under `AddCircle.equivIco 1 0`. -/
noncomputable def circleBalancedZ (x : UnitAddCircle) : ℤ :=
  if (AddCircle.equivIco 1 0 x : ℝ) < 1 / 2 then 1 else -1
/-- Definitional unfolding of `circleBalancedZ`. -/
lemma circleBalancedZ_def (x : UnitAddCircle) :
    circleBalancedZ x = if (AddCircle.equivIco 1 0 x : ℝ) < 1 / 2 then 1 else -1 := rfl
/-- At `0 : UnitAddCircle`, `circleBalancedZ` evaluates to `1`. -/
@[simp, grind =]
theorem circleBalancedZ_zero : circleBalancedZ 0 = 1 := by
  have heq : (AddCircle.equivIco 1 0 (0 : UnitAddCircle) : ℝ) = 0 := by
    simpa only [AddCircle.coe_zero] using
      AddCircle.equivIco_coe_of_mem (p := (1 : ℝ)) (a := 0) (by norm_num : (0 : ℝ) ∈ Ico 0 (0 + 1))
  rw [circleBalancedZ_def, heq]; norm_num
/-- At `(1 / 2 : ℝ) : UnitAddCircle`, `circleBalancedZ` evaluates to
`-1`. -/
theorem circleBalancedZ_half : circleBalancedZ ((1 / 2 : ℝ) : UnitAddCircle) = -1 := by
  have heq := AddCircle.equivIco_coe_of_mem (p := (1 : ℝ)) (a := 0)
    (by norm_num : (1 / 2 : ℝ) ∈ Ico 0 (0 + 1))
  rw [circleBalancedZ_def, heq]; norm_num
/-- `circleBalancedZ` is everywhere nonzero on `UnitAddCircle`. -/
theorem circleBalancedZ_ne_zero (x : UnitAddCircle) : circleBalancedZ x ≠ 0 := by
  rw [circleBalancedZ_def]; split_ifs <;> decide
/-- Borel measurability of `circleBalancedZ`. -/
theorem measurable_circleBalancedZ : Measurable circleBalancedZ := by
  have hcoord : Measurable (fun x : UnitAddCircle ↦ (AddCircle.equivIco 1 0 x : ℝ)) :=
    measurable_subtype_coe.comp (AddCircle.measurableEquivIco 1 0).measurable
  exact Measurable.ite (measurableSet_lt hcoord measurable_const) measurable_const measurable_const
/-- Real-valued integrability of `circleBalancedZ` on `UnitAddCircle`. -/
theorem integrable_circleBalancedZ :
    Integrable (fun x : UnitAddCircle ↦ (circleBalancedZ x : ℝ)) volume := by
  have hmeas : Measurable (fun x : UnitAddCircle ↦ (circleBalancedZ x : ℝ)) :=
    measurable_from_top.comp measurable_circleBalancedZ
  refine Integrable.of_bound hmeas.aestronglyMeasurable 1 (Eventually.of_forall fun x ↦ ?_)
  rw [circleBalancedZ_def]; split_ifs <;> norm_num
/-- `circleBalancedZ` has zero integral with respect to Haar `volume`. -/
theorem integral_circleBalancedZ :
    ∫ x : UnitAddCircle, (circleBalancedZ x : ℝ) = 0 := by
  rw [← AddCircle.intervalIntegral_preimage 1 0 (fun x ↦ (circleBalancedZ x : ℝ)), zero_add]
  have hbdd : ∀ t : ℝ, ‖(circleBalancedZ (t : UnitAddCircle) : ℝ)‖ ≤ 1 := fun t ↦ by
    rw [circleBalancedZ_def]; split_ifs <;> norm_num
  have hint : ∀ a b : ℝ,
      IntervalIntegrable (fun t : ℝ ↦ (circleBalancedZ (t : UnitAddCircle) : ℝ)) volume a b :=
    fun a b ↦ intervalIntegrable_iff.mpr <|
      Measure.integrableOn_of_bounded (M := 1) measure_Ioc_lt_top.ne
        ((measurable_from_top.comp measurable_circleBalancedZ).comp
          AddCircle.measurable_mk').aestronglyMeasurable
        (Eventually.of_forall hbdd)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 (1 / 2)) (hint (1 / 2) 1)]
  have h1 : ∫ t in (0 : ℝ)..(1 / 2), (circleBalancedZ (t : UnitAddCircle) : ℝ) = 1 / 2 := by
    have hne : ∀ᵐ t : ℝ ∂volume, t ≠ 1 / 2 := by rw [ae_iff]; simp
    have hae : ∀ᵐ t : ℝ ∂volume, t ∈ Ι (0 : ℝ) (1 / 2) →
        (circleBalancedZ (t : UnitAddCircle) : ℝ) = 1 := by
      filter_upwards [hne] with t ht_ne ht_mem
      rw [uIoc_of_le (by norm_num)] at ht_mem
      have ht_lt : t < 1 / 2 := lt_of_le_of_ne ht_mem.2 ht_ne
      have heq := AddCircle.equivIco_coe_of_mem (p := (1 : ℝ)) (a := 0) ⟨ht_mem.1.le, by linarith⟩
      rw [circleBalancedZ_def, heq, ite_eq_left ht_lt]; norm_num
    rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const]; norm_num
  have h2 : ∫ t in (1 / 2 : ℝ)..1, (circleBalancedZ (t : UnitAddCircle) : ℝ) = -(1 / 2) := by
    have hne : ∀ᵐ t : ℝ ∂volume, t ≠ 1 := by rw [ae_iff]; simp
    have hae : ∀ᵐ t : ℝ ∂volume, t ∈ Ι (1 / 2 : ℝ) 1 →
        (circleBalancedZ (t : UnitAddCircle) : ℝ) = -1 := by
      filter_upwards [hne] with t ht_ne ht_mem
      rw [uIoc_of_le (by norm_num)] at ht_mem
      have ht_lt1 : t < 1 := lt_of_le_of_ne ht_mem.2 ht_ne
      have heq := AddCircle.equivIco_coe_of_mem (p := (1 : ℝ)) (a := 0)
        ⟨by linarith [ht_mem.1], by linarith⟩
      rw [circleBalancedZ_def, heq, ite_eq_right (not_lt.mpr ht_mem.1.le)]; norm_num
    rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const]; norm_num
  linarith
private lemma measurable_birkhoffSum_circleBalancedZ (n : ℕ) :
    Measurable (birkhoffSum circleSqrtTwoRot circleBalancedZ n) := by
  induction n with
  | zero => rw [birkhoffSum_zero]; exact measurable_const
  | succ n ih =>
      rw [birkhoffSum_succ]
      exact ih.add (measurable_circleBalancedZ.comp (circleSqrtTwoRot.measurable.iterate n))
/-- Sublinear Birkhoff-sum growth in measure for `(circleSqrtTwoRot, circleBalancedZ)` on
`UnitAddCircle`: for every $\varepsilon > 0$,
$\mathrm{vol}\{x \mid |S_n f(x)| > \varepsilon n\} \to 0$ as $n \to \infty$. -/
theorem tendsto_measure_birkhoffSum_circleBalancedZ_gt {ε : ℝ} (hε : 0 < ε) :
    Tendsto
      (fun n : ℕ ↦ (volume : Measure UnitAddCircle)
        {x : UnitAddCircle |
          ε * (n : ℝ) < |(↑(birkhoffSum circleSqrtTwoRot circleBalancedZ n x) : ℝ)|})
      atTop (𝓝 0) := by
  let g : UnitAddCircle → ℝ := fun x ↦ (circleBalancedZ x : ℝ)
  have h_ae : ∀ᵐ x ∂(volume : Measure UnitAddCircle),
      Tendsto (fun n ↦ birkhoffAverage ℝ circleSqrtTwoRot g n x) atTop (𝓝 0) := by
    simpa only [g, integral_circleBalancedZ] using
      ergodic_circleSqrtTwoRot.ae_tendsto_birkhoffAverage_integral integrable_circleBalancedZ
  let E : ℕ → Set UnitAddCircle := fun n ↦
    {x | ε * (n : ℝ) < |(↑(birkhoffSum circleSqrtTwoRot circleBalancedZ n x) : ℝ)|}
  have hEm (n : ℕ) : MeasurableSet (E n) :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp
      (measurable_from_top.comp (measurable_birkhoffSum_circleBalancedZ n)))
  let Tail : ℕ → Set UnitAddCircle := fun N ↦ ⋃ k : ℕ, E (N + k)
  have hTail_meas (N : ℕ) : MeasurableSet (Tail N) := MeasurableSet.iUnion fun k ↦ hEm (N + k)
  have hTail_anti : Antitone Tail := fun M N hMN x hx ↦ by
    rcases mem_iUnion.mp hx with ⟨k, hxk⟩
    exact mem_iUnion.mpr ⟨(N - M) + k, by rwa [← add_assoc, Nat.add_sub_of_le hMN]⟩
  have hInter_null : (volume : Measure UnitAddCircle) (⋂ N : ℕ, Tail N) = 0 := by
    refine measure_mono_null (s := ⋂ N : ℕ, Tail N)
      (t := {x | ¬ Tendsto (fun n ↦ birkhoffAverage ℝ circleSqrtTwoRot g n x) atTop (𝓝 0)})
      (fun x hx ht ↦ ?_) h_ae
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (ht.eventually (Metric.ball_mem_nhds 0 hε))
    rcases mem_iUnion.mp (mem_iInter.mp hx (max N₀ 1)) with ⟨k, hxk⟩
    set n : ℕ := max N₀ 1 + k
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have havg_lt : |birkhoffAverage ℝ circleSqrtTwoRot g n x| < ε := by
      simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using
        hN₀ n (le_trans (le_max_left _ _) (Nat.le_add_right _ _))
    have hcast : (↑(birkhoffSum circleSqrtTwoRot circleBalancedZ n x) : ℝ) =
        birkhoffSum circleSqrtTwoRot g n x := by simp [g, birkhoffSum]
    have hsum_gt : ε * (n : ℝ) < |birkhoffSum circleSqrtTwoRot g n x| := by
      simpa only [E, mem_ofPred_eq, hcast] using hxk
    have hsum_eq : |birkhoffSum circleSqrtTwoRot g n x| =
        |birkhoffAverage ℝ circleSqrtTwoRot g n x| * (n : ℝ) := by
      rw [birkhoffAverage, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hn_pos, mul_comm _ (n : ℝ),
        ← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul]
    linarith [mul_lt_mul_of_pos_right havg_lt hn_pos]
  have htend_tail :
      Tendsto (fun N : ℕ ↦ (volume : Measure UnitAddCircle) (Tail N)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, hInter_null] using
      tendsto_measure_iInter_atTop (fun N ↦ (hTail_meas N).nullMeasurableSet) hTail_anti
        ⟨0, measure_ne_top volume _⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend_tail
    (fun _ ↦ zero_le) fun N ↦
      measure_mono fun _ hx ↦ mem_iUnion.mpr ⟨0, by simpa only [Nat.add_zero] using hx⟩
/-- Concrete instantiation of Weiss's sublinear zero-sum recurrence criterion on `UnitAddCircle`:
for almost every $x \in \mathbb{R}/\mathbb{Z}$, the Birkhoff sums of the everywhere-nonzero cocycle
`circleBalancedZ` over `circleSqrtTwoRot` vanish at infinitely many positive times $n \ge 1$. -/
theorem ae_infinite_birkhoffSum_circleBalancedZ_eq_zero :
    ∀ᵐ x ∂(volume : Measure UnitAddCircle),
      {n : ℕ | 1 ≤ n ∧ birkhoffSum circleSqrtTwoRot circleBalancedZ n x = 0}.Infinite :=
  ae_infinite_birkhoffSum_eq_zero_of_sublinear circleSqrtTwoRot
    measurePreserving_circleSqrtTwoRot measurable_circleBalancedZ
    fun _ hε ↦ tendsto_measure_birkhoffSum_circleBalancedZ_gt hε

/-- Concrete instantiation of Krygin–Atkinson cylindrical conservativity on `UnitAddCircle`:
`cylindricalCascade circleSqrtTwoRot circleBalancedZ` is conservative with respect to
`volume.prod Measure.count`. -/
theorem conservative_cylindricalCascade_circleSqrtTwoRot :
    Conservative (cylindricalCascade circleSqrtTwoRot circleBalancedZ)
      ((volume : Measure UnitAddCircle).prod Measure.count) :=
  conservative_cylindricalCascade_of_ergodic circleSqrtTwoRot ergodic_circleSqrtTwoRot
    measurable_circleBalancedZ integrable_circleBalancedZ integral_circleBalancedZ

/-- Concrete instantiation of metric Krygin–Atkinson zero-sum recurrence on `UnitAddCircle`: for
almost every $x \in \mathbb{R}/\mathbb{Z}$ there exists a strictly increasing sequence $n_k$ along
which `circleSqrtTwoRot^[n_k] x → x` and `birkhoffSum circleSqrtTwoRot circleBalancedZ n_k x = 0`.
-/
theorem ae_exists_strictMono_tendsto_birkhoffSum_circleBalancedZ_eq_zero :
    ∀ᵐ x ∂(volume : Measure UnitAddCircle), ∃ nk : ℕ → ℕ, StrictMono nk ∧
      Tendsto (fun k ↦ circleSqrtTwoRot^[nk k] x) atTop (𝓝 x) ∧
      ∀ k, birkhoffSum circleSqrtTwoRot circleBalancedZ (nk k) x = 0 :=
  ae_exists_strictMono_tendsto_and_birkhoffSum_eq_zero circleSqrtTwoRot ergodic_circleSqrtTwoRot
    measurable_circleBalancedZ integrable_circleBalancedZ integral_circleBalancedZ

/-- Concrete instantiation of Krygin–Atkinson set return on `UnitAddCircle`: for every measurable
set $B \subseteq \mathbb{R}/\mathbb{Z}$ and almost every $x \in B$, there exists a strictly
increasing sequence $n_k \ge 1$ returning to $B$ with vanishing Birkhoff sums of
`circleBalancedZ`. -/
theorem ae_exists_strictMono_mem_birkhoffSum_circleBalancedZ_eq_zero {B : Set UnitAddCircle}
    (hB : MeasurableSet B) :
    ∀ᵐ x ∂(volume : Measure UnitAddCircle), x ∈ B → ∃ nk : ℕ → ℕ, StrictMono nk ∧
      ∀ k, 1 ≤ nk k ∧ circleSqrtTwoRot^[nk k] x ∈ B ∧
        birkhoffSum circleSqrtTwoRot circleBalancedZ (nk k) x = 0 :=
  ae_exists_strictMono_mem_and_birkhoffSum_eq_zero circleSqrtTwoRot ergodic_circleSqrtTwoRot
    measurable_circleBalancedZ integrable_circleBalancedZ integral_circleBalancedZ hB
end CircleWitness

/-! ### 2. Two-Dimensional Irrational Kronecker Torus Winding and Trigonometric Observable -/

section KroneckerTorusWitness

/-- Irrational two-dimensional Kronecker frequency vector $\omega = (1, \sqrt{2})$. -/
noncomputable def kroneckerFreq : Fin 2 → ℝ := ![1, Real.sqrt 2]

/-- Definitional unfolding of `kroneckerFreq`. -/
lemma kroneckerFreq_def : kroneckerFreq = ![1, Real.sqrt 2] := rfl

@[simp, grind =]
lemma kroneckerFreq_zero : kroneckerFreq 0 = 1 := rfl

@[simp, grind =]
lemma kroneckerFreq_one : kroneckerFreq 1 = Real.sqrt 2 := rfl

/-- The frequency vector $\omega = (1, \sqrt{2})$ is linearly independent over $\mathbb{Q}$. -/
theorem linearIndependent_kroneckerFreq : LinearIndependent ℚ kroneckerFreq := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  simp only [Fin.sum_univ_two, kroneckerFreq_zero, kroneckerFreq_one, Rat.smul_def, mul_one] at hg
  have hg1 : g 1 = 0 := by
    by_contra hne
    have hne_r : (g 1 : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hne
    refine irrational_sqrt_two ⟨-g 0 / g 1, ?_⟩
    push_cast; field_simp [hne_r]; linarith
  have hg0 : g 0 = 0 := by simpa [hg1] using hg
  intro i; fin_cases i
  · exact hg0
  · exact hg1

/-- The linear torus winding flow driven by $\omega = (1, \sqrt{2})$ on `UnitAddTorus (Fin 2)` is
ergodic with respect to Haar probability `volume`. -/
theorem isErgodicSemiflow_torusWindingFlow_kroneckerFreq :
    IsErgodicSemiflow (torusWindingFlow kroneckerFreq) volume :=
  (isErgodicSemiflow_torusWindingFlow_iff_linearIndependent kroneckerFreq).mpr
    linearIndependent_kroneckerFreq

/-- Smooth zero-mean cosine observable $z \mapsto \mathrm{Re}(\chi_{(1, 0)}(z))$ on
`UnitAddTorus (Fin 2)`. -/
noncomputable def torusCosObs (z : UnitAddTorus (Fin 2)) : ℝ :=
  (UnitAddTorus.mFourier (![1, 0] : Fin 2 → ℤ) z).re

/-- Definitional unfolding of `torusCosObs`. -/
lemma torusCosObs_def (z : UnitAddTorus (Fin 2)) :
    torusCosObs z = (UnitAddTorus.mFourier (![1, 0] : Fin 2 → ℤ) z).re := rfl

/-- At the origin $0 \in \mathbb{T}^2$, `torusCosObs` evaluates to $1$. -/
@[simp, grind =]
theorem torusCosObs_zero : torusCosObs 0 = 1 := by
  simp [torusCosObs_def, UnitAddTorus.mFourier]

/-- At $(1/2, 0) \in \mathbb{T}^2$, `torusCosObs` evaluates to $-1$. -/
theorem torusCosObs_half_zero :
    torusCosObs ![((1 / 2 : ℝ) : UnitAddCircle), 0] = -1 := by
  rw [torusCosObs_def]
  change (∏ i : Fin 2, fourier ((![1, 0] : Fin 2 → ℤ) i)
    (![((1 / 2 : ℝ) : UnitAddCircle), 0] i)).re = -1
  rw [Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, fourier_zero,
    mul_one, fourier_coe_apply]
  have harg : 2 * ↑Real.pi * Complex.I * ↑(1 : ℤ) * ↑(1 / 2 : ℝ) / ↑(1 : ℝ) =
      ↑Real.pi * Complex.I := by push_cast; ring
  rw [harg, Complex.exp_pi_mul_I]; norm_num

/-- Continuity of `torusCosObs` on `UnitAddTorus (Fin 2)`. -/
theorem continuous_torusCosObs : Continuous torusCosObs :=
  Complex.continuous_re.comp (UnitAddTorus.mFourier (![1, 0] : Fin 2 → ℤ)).continuous

/-- Integrability of `torusCosObs` on `UnitAddTorus (Fin 2)`. -/
theorem integrable_torusCosObs : Integrable torusCosObs volume :=
  continuous_torusCosObs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- `torusCosObs` has zero integral with respect to Haar `volume` on
`UnitAddTorus (Fin 2)`. -/
theorem integral_torusCosObs : ∫ z : UnitAddTorus (Fin 2), torusCosObs z = 0 := by
  let shift : UnitAddTorus (Fin 2) := ![((1 / 2 : ℝ) : UnitAddCircle), 0]
  have hmp : MeasurePreserving (· + shift) (volume : Measure (UnitAddTorus (Fin 2))) volume :=
    measurePreserving_add_right volume shift
  have hanti : ∀ z : UnitAddTorus (Fin 2), torusCosObs (z + shift) = -torusCosObs z := fun z ↦ by
    rw [torusCosObs_def, torusCosObs_def]
    change (∏ i : Fin 2, fourier ((![1, 0] : Fin 2 → ℤ) i) ((z + shift) i)).re =
      -(∏ i : Fin 2, fourier ((![1, 0] : Fin 2 → ℤ) i) (z i)).re
    rw [Fin.prod_univ_two, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, fourier_zero,
      mul_one, Pi.add_apply, shift]
    rw [fourier_apply, smul_add, AddCircle.toCircle_add, Circle.coe_mul, ← fourier_apply,
      ← fourier_apply, fourier_coe_apply]
    have harg : 2 * ↑Real.pi * Complex.I * ↑(1 : ℤ) * ↑(1 / 2 : ℝ) / ↑(1 : ℝ) =
        ↑Real.pi * Complex.I := by push_cast; ring
    rw [harg, Complex.exp_pi_mul_I]; simp
  have heq : ∫ z : UnitAddTorus (Fin 2), torusCosObs z =
      ∫ z : UnitAddTorus (Fin 2), torusCosObs (z + shift) := by
    symm
    have hmap := hmp.map_eq
    rw [← integral_map hmp.measurable.aemeasurable
      (by rw [hmap]; exact integrable_torusCosObs.aestronglyMeasurable), hmap]
  simp_rw [hanti, integral_neg] at heq
  linarith

/-- Nonempty open positive-value cap $\{z \in \mathbb{T}^2 \mid 1/2 < \mathrm{torusCosObs}(z)\}$. -/
def torusPosCap : Set (UnitAddTorus (Fin 2)) := {z | 1 / 2 < torusCosObs z}

/-- Definitional unfolding of `torusPosCap`. -/
lemma torusPosCap_def : torusPosCap = {z : UnitAddTorus (Fin 2) | 1 / 2 < torusCosObs z} := rfl

@[simp, grind =]
lemma mem_torusPosCap_iff (z : UnitAddTorus (Fin 2)) :
    z ∈ torusPosCap ↔ 1 / 2 < torusCosObs z := Iff.rfl

/-- `torusPosCap` is an open subset of `UnitAddTorus (Fin 2)`. -/
theorem isOpen_torusPosCap : IsOpen torusPosCap :=
  isOpen_lt continuous_const continuous_torusCosObs

/-- `torusPosCap` is Borel measurable. -/
theorem measurableSet_torusPosCap : MeasurableSet torusPosCap := isOpen_torusPosCap.measurableSet

/-- The origin $0 \in \mathbb{T}^2$ lies in `torusPosCap`. -/
theorem zero_mem_torusPosCap : (0 : UnitAddTorus (Fin 2)) ∈ torusPosCap := by
  rw [mem_torusPosCap_iff, torusCosObs_zero]; norm_num

/-- `torusPosCap` has positive Haar measure on `UnitAddTorus (Fin 2)`. -/
theorem volume_torusPosCap_ne_zero :
    (volume : Measure (UnitAddTorus (Fin 2))) torusPosCap ≠ 0 :=
  isOpen_torusPosCap.measure_ne_zero volume ⟨0, zero_mem_torusPosCap⟩

/-- Concrete instantiation of cylindrical flow conservativity on `(torusWindingFlow kroneckerFreq,
torusCosObs)` at every positive step $d > 0$. -/
theorem conservative_cylindricalFlow_kroneckerFreq_torusCosObs {d : ℝ} (hd : 0 < d) :
    Conservative (cylindricalFlow (torusWindingFlow kroneckerFreq) torusCosObs d)
      ((volume : Measure (UnitAddTorus (Fin 2))).prod volume) :=
  conservative_cylindricalFlow_of_pos (torusWindingFlow kroneckerFreq).map_zero_apply
    (fun s t z ↦ add_comm s t ▸ (torusWindingFlow kroneckerFreq).map_add t s z)
    (torusWindingFlow kroneckerFreq).cont'.measurable
    (measurePreserving_torusWindingFlow kroneckerFreq)
    isErgodicSemiflow_torusWindingFlow_kroneckerFreq
    continuous_torusCosObs.measurable integrable_torusCosObs integral_torusCosObs hd

/-- Concrete instantiation of Shneiberg's theorem on `(torusWindingFlow kroneckerFreq,
torusCosObs)`: for Haar-almost every $z \in \mathbb{T}^2$, there exists a strictly increasing
sequence $t_k \to +\infty$ of zeros of $\int_0^{t_k} \mathrm{torusCosObs}(T_s z)\,\mathrm{d}s$. -/
theorem ae_exists_strictMono_tendsto_atTop_kroneckerFreq_torusCosObs :
    ∀ᵐ z ∂(volume : Measure (UnitAddTorus (Fin 2))),
      ∃ tk : ℕ → ℝ, StrictMono tk ∧ Tendsto tk atTop atTop ∧
        ∀ k, flowOrbitalIntegral (torusWindingFlow kroneckerFreq) torusCosObs (tk k) z = 0 :=
  ae_exists_strictMono_tendsto_atTop_flowOrbitalIntegral_eq_zero
    (torusWindingFlow kroneckerFreq).map_zero_apply
    (fun s t z ↦ add_comm s t ▸ (torusWindingFlow kroneckerFreq).map_add t s z)
    (torusWindingFlow kroneckerFreq).cont'.measurable
    (measurePreserving_torusWindingFlow kroneckerFreq)
    isErgodicSemiflow_torusWindingFlow_kroneckerFreq
    integrable_torusCosObs integral_torusCosObs

/-- Concrete instantiation of Denisova's compact continuous recurrence theorem on
`UnitAddTorus (Fin 2)` for `(torusWindingFlow kroneckerFreq, torusCosObs)`. -/
theorem ae_exists_strictMono_tendsto_zero_integral_kroneckerFreq_compact :
    ∀ᵐ z ∂(volume : Measure (UnitAddTorus (Fin 2))), torusCosObs z ≠ 0 →
      ∃ tk : ℕ → ℝ, StrictMono tk ∧ Tendsto tk atTop atTop ∧
        (∀ k, flowOrbitalIntegral (torusWindingFlow kroneckerFreq) torusCosObs (tk k) z = 0) ∧
        Tendsto (fun k ↦ torusWindingFlow kroneckerFreq (tk k) z) atTop (𝓝 z) :=
  ae_exists_strictMono_tendsto_zero_integral_of_compact_continuous
    (torusWindingFlow kroneckerFreq) (measurePreserving_torusWindingFlow kroneckerFreq)
    isErgodicSemiflow_torusWindingFlow_kroneckerFreq continuous_torusCosObs integral_torusCosObs

/-- Concrete instantiation of the open-positive metric flow recurrence corollary on
`UnitAddTorus (Fin 2)` for `(torusWindingFlow kroneckerFreq, torusCosObs)`. -/
theorem ae_exists_strictMono_tendsto_zero_integral_kroneckerFreq_openPos :
    ∀ᵐ z ∂(volume : Measure (UnitAddTorus (Fin 2))), torusCosObs z ≠ 0 →
      ∃ tk : ℕ → ℝ, StrictMono tk ∧ Tendsto tk atTop atTop ∧
        (∀ k, flowOrbitalIntegral (torusWindingFlow kroneckerFreq) torusCosObs (tk k) z = 0) ∧
        Tendsto (fun k ↦ torusWindingFlow kroneckerFreq (tk k) z) atTop (𝓝 z) :=
  ae_exists_strictMono_tendsto_zero_integral_of_isOpenPosMeasure
    (torusWindingFlow kroneckerFreq) (measurePreserving_torusWindingFlow kroneckerFreq)
    isErgodicSemiflow_torusWindingFlow_kroneckerFreq integrable_torusCosObs integral_torusCosObs

/-- Concrete instantiation of Diophantine linear torus winding zero-integral recurrence for
`kroneckerFreq = ![1, √2]` and `torusCosObs`. -/
theorem ae_exists_strictMono_tendsto_zero_integral_kroneckerFreq_torus :
    ∀ᵐ z ∂(volume : Measure (UnitAddTorus (Fin 2))), torusCosObs z ≠ 0 →
      ∃ tk : ℕ → ℝ, StrictMono tk ∧ Tendsto tk atTop atTop ∧
        (∀ k, flowOrbitalIntegral (torusWindingFlow kroneckerFreq) torusCosObs (tk k) z = 0) ∧
        Tendsto (fun k ↦ torusWindingFlow kroneckerFreq (tk k) z) atTop (𝓝 z) :=
  ae_exists_strictMono_tendsto_zero_integral_torusWindingFlow_of_linearIndependent
    linearIndependent_kroneckerFreq integrable_torusCosObs integral_torusCosObs

/-- Concrete instantiation of measurable-flow zero-integral set return on the positive-measure open
cap `torusPosCap` (where `torusCosObs z > 1/2 > 0` holds unconditionally): for almost every
$z \in \mathrm{torusPosCap}$ there exists $t_k \to +\infty$ with vanishing orbital integrals and
`torusWindingFlow kroneckerFreq (tk k) z ∈ torusPosCap`. -/
theorem ae_restrict_torusPosCap_exists_strictMono_mem_zero_integral :
    ∀ᵐ z ∂((volume : Measure (UnitAddTorus (Fin 2))).restrict torusPosCap),
      ∃ tk : ℕ → ℝ, StrictMono tk ∧ Tendsto tk atTop atTop ∧
        (∀ k, flowOrbitalIntegral (torusWindingFlow kroneckerFreq) torusCosObs (tk k) z = 0) ∧
        ∀ k, torusWindingFlow kroneckerFreq (tk k) z ∈ torusPosCap := by
  have hret := ae_restrict_exists_strictMono_mem_and_flowOrbitalIntegral_eq_zero
    (μ := (volume : Measure (UnitAddTorus (Fin 2))))
    (torusWindingFlow kroneckerFreq).map_zero_apply
    (fun s t z ↦ add_comm s t ▸ (torusWindingFlow kroneckerFreq).map_add t s z)
    (torusWindingFlow kroneckerFreq).cont'.measurable
    (measurePreserving_torusWindingFlow kroneckerFreq)
    isErgodicSemiflow_torusWindingFlow_kroneckerFreq
    integrable_torusCosObs integral_torusCosObs measurableSet_torusPosCap
  filter_upwards [hret, ae_restrict_mem measurableSet_torusPosCap] with z hz hz_mem
  exact hz (by linarith [mem_torusPosCap_iff z |>.mp hz_mem])
end KroneckerTorusWitness

/-! ### 3. Planar Non-Constant-Roof Special Ergodic Flow -/

section PlanarSpecialFlowWitness

/-- Normalized Lebesgue probability measure on the planar base interval $[0, 1) \subseteq
\mathbb{R}$. -/
noncomputable def planarBaseMeasure : Measure ↥(Ico (0 : ℝ) 1) :=
  (volume : Measure ℝ).comap Subtype.val

/-- Definitional unfolding of `planarBaseMeasure`. -/
lemma planarBaseMeasure_def :
    planarBaseMeasure = (volume : Measure ℝ).comap (Subtype.val : ↥(Ico (0 : ℝ) 1) → ℝ) := rfl

/-- Canonical measurable equivalence between `UnitAddCircle` and `↥(Ico (0 : ℝ) 1)`. -/
noncomputable def unitAddCircleEquivIco : UnitAddCircle ≃ᵐ ↥(Ico (0 : ℝ) 1) where
  toFun x := ⟨(AddCircle.equivIco 1 0 x).1,
    by simpa only [zero_add] using (AddCircle.equivIco 1 0 x).2⟩
  invFun a := ((a : ℝ) : UnitAddCircle)
  left_inv x := (AddCircle.equivIco 1 0).left_inv x
  right_inv a := Subtype.ext <|
    AddCircle.equivIco_coe_of_mem (p := (1 : ℝ)) (a := 0) (by simpa only [zero_add] using a.2)
  measurable_toFun := by
    exact (measurable_subtype_coe.comp (AddCircle.measurableEquivIco 1 0).measurable).subtype_mk
  measurable_invFun := AddCircle.measurable_mk'.comp measurable_subtype_coe

@[simp, grind =]
lemma coe_unitAddCircleEquivIco_apply (x : UnitAddCircle) :
    (unitAddCircleEquivIco x : ℝ) = (AddCircle.equivIco 1 0 x : ℝ) := rfl

@[simp, grind =]
lemma unitAddCircleEquivIco_symm_apply (a : ↥(Ico (0 : ℝ) 1)) :
    unitAddCircleEquivIco.symm a = ((a : ℝ) : UnitAddCircle) := rfl

/-- `unitAddCircleEquivIco` is measure-preserving between Haar `volume` on
`UnitAddCircle`
and `planarBaseMeasure` on `↥(Ico (0 : ℝ) 1)`. -/
theorem measurePreserving_unitAddCircleEquivIco :
    MeasurePreserving unitAddCircleEquivIco volume planarBaseMeasure := by
  suffices hsymm : MeasurePreserving unitAddCircleEquivIco.symm planarBaseMeasure volume from
    hsymm.symm unitAddCircleEquivIco.symm
  refine ⟨unitAddCircleEquivIco.symm.measurable, ?_⟩
  have hcomp : (unitAddCircleEquivIco.symm : ↥(Ico (0 : ℝ) 1) → UnitAddCircle) =
      ((↑) : ℝ → UnitAddCircle) ∘ (Subtype.val : ↥(Ico (0 : ℝ) 1) → ℝ) := rfl
  have hioc : Ioc (0 : ℝ) 1 = Ioc 0 (0 + 1) := by rw [zero_add]
  rw [hcomp, ← Measure.map_map AddCircle.measurable_mk' measurable_subtype_coe,
    planarBaseMeasure_def, map_comap_subtype_coe measurableSet_Ico,
    Measure.restrict_congr_set Ico_ae_eq_Ioc, hioc]
  exact (UnitAddCircle.measurePreserving_mk 0).map_eq

/-- `planarBaseMeasure` is a probability measure on `↥(Ico (0 : ℝ) 1)`. -/
noncomputable instance instIsProbabilityMeasurePlanarBaseMeasure :
    IsProbabilityMeasure planarBaseMeasure := by
  constructor
  rw [← measurePreserving_unitAddCircleEquivIco.map_eq,
    Measure.map_apply unitAddCircleEquivIco.measurable MeasurableSet.univ,
    preimage_univ, measure_univ]

/-- Irrational rotation modulo $1$ on the planar base `↥(Ico (0 : ℝ) 1)`, conjugate to
`circleSqrtTwoRot` via
`unitAddCircleEquivIco`. -/
noncomputable def planarIrrationalRot : ↥(Ico (0 : ℝ) 1) ≃ᵐ ↥(Ico (0 : ℝ) 1) :=
  unitAddCircleEquivIco.symm.trans (circleSqrtTwoRot.trans unitAddCircleEquivIco)

/-- Definitional unfolding of `planarIrrationalRot`. -/
lemma planarIrrationalRot_def :
    planarIrrationalRot =
      unitAddCircleEquivIco.symm.trans (circleSqrtTwoRot.trans unitAddCircleEquivIco) := rfl

@[simp, grind =]
lemma planarIrrationalRot_apply (a : ↥(Ico (0 : ℝ) 1)) :
    planarIrrationalRot a =
      unitAddCircleEquivIco (circleSqrtTwoRot (unitAddCircleEquivIco.symm a)) := rfl

@[simp, grind =]
lemma planarIrrationalRot_symm_apply (a : ↥(Ico (0 : ℝ) 1)) :
    planarIrrationalRot.symm a =
      unitAddCircleEquivIco (circleSqrtTwoRot.symm (unitAddCircleEquivIco.symm a)) := rfl

/-- Ergodicity of `planarIrrationalRot` with respect to
`planarBaseMeasure`. -/
theorem ergodic_planarIrrationalRot : Ergodic planarIrrationalRot planarBaseMeasure := by
  have heq : (planarIrrationalRot : ↥(Ico (0 : ℝ) 1) → ↥(Ico (0 : ℝ) 1)) =
      unitAddCircleEquivIco ∘ circleSqrtTwoRot ∘ unitAddCircleEquivIco.symm := rfl
  rw [heq]
  exact (measurePreserving_unitAddCircleEquivIco.ergodic_conjugate_iff
    (f := circleSqrtTwoRot)).mpr ergodic_circleSqrtTwoRot

/-- Strictly positive non-constant linear roof function $r(a) = 1 + a$ on `↥(Ico (0 : ℝ) 1)`. -/
def planarRoof (a : ↥(Ico (0 : ℝ) 1)) : ℝ := 1 + (a : ℝ)

/-- Definitional unfolding of `planarRoof`. -/
lemma planarRoof_def (a : ↥(Ico (0 : ℝ) 1)) : planarRoof a = 1 + (a : ℝ) := rfl

@[simp, grind =]
lemma planarRoof_mk (x : ℝ) (hx : x ∈ Ico (0 : ℝ) 1) : planarRoof ⟨x, hx⟩ = 1 + x := rfl

/-- `planarRoof` is genuinely non-constant on `↥(Ico (0 : ℝ) 1)`. -/
theorem planarRoof_ne_const :
    planarRoof ⟨0, by norm_num⟩ ≠ planarRoof ⟨1 / 2, by norm_num⟩ := by
  rw [planarRoof_mk, planarRoof_mk]; norm_num

/-- Uniform lower bound $1 \le r(a)$ for `planarRoof`. -/
theorem one_le_planarRoof (a : ↥(Ico (0 : ℝ) 1)) : 1 ≤ planarRoof a := by
  rw [planarRoof_def]; linarith [a.2.1]

/-- Strict upper bound $r(a) < 2$ for `planarRoof`. -/
theorem planarRoof_lt_two (a : ↥(Ico (0 : ℝ) 1)) : planarRoof a < 2 := by
  rw [planarRoof_def]; linarith [a.2.2]

/-- Strict positivity $0 < r(a)$ of `planarRoof` everywhere on `↥(Ico
(0 : ℝ) 1)`. -/
theorem planarRoof_pos (a : ↥(Ico (0 : ℝ) 1)) : 0 < planarRoof a :=
  zero_lt_one.trans_le (one_le_planarRoof a)

/-- Borel measurability of `planarRoof`. -/
theorem measurable_planarRoof : Measurable planarRoof :=
  measurable_const.add measurable_subtype_coe

/-- Integrability of `planarRoof` with respect to
`planarBaseMeasure`. -/
theorem integrable_planarRoof : Integrable planarRoof planarBaseMeasure :=
  Integrable.of_bound measurable_planarRoof.aestronglyMeasurable 2
    (Eventually.of_forall fun a ↦ by
      rw [Real.norm_of_nonneg (planarRoof_pos a).le]; exact (planarRoof_lt_two a).le)

/-- Exact area integral $\int_{[0, 1)} (1 + a)\,\mathrm{d}a = 3/2$ of
`planarRoof`. -/
theorem integral_planarRoof : ∫ a, planarRoof a ∂planarBaseMeasure = 3 / 2 := by
  rw [planarBaseMeasure_def]
  change ∫ a : ↥(Ico (0 : ℝ) 1), ((fun x : ℝ ↦ 1 + x) a.1) ∂(volume.comap Subtype.val) = 3 / 2
  rw [integral_subtype_comap measurableSet_Ico (fun x : ℝ ↦ 1 + x), integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]
  have hrefl := intervalIntegral.integral_comp_sub_left (fun x : ℝ ↦ 1 + x) 1 (a := 0) (b := 1)
  rw [sub_self, sub_zero] at hrefl
  have hsum : (∫ x in (0 : ℝ)..1, (1 + x)) + ∫ x in (0 : ℝ)..1, (1 + (1 - x)) =
      ∫ _ in (0 : ℝ)..1, (3 : ℝ) := by
    have hi1 : IntervalIntegrable (fun x : ℝ ↦ 1 + x) volume 0 1 :=
      (by fun_prop : Continuous fun x : ℝ ↦ 1 + x).intervalIntegrable 0 1
    have hi2 : IntervalIntegrable (fun x : ℝ ↦ 1 + (1 - x)) volume 0 1 :=
      (by fun_prop : Continuous fun x : ℝ ↦ 1 + (1 - x)).intervalIntegrable 0 1
    exact (intervalIntegral.integral_add hi1 hi2).symm.trans
      (intervalIntegral.integral_congr fun _ _ ↦ by ring)
  rw [hrefl, intervalIntegral.integral_const] at hsum
  simp only [sub_zero, smul_eq_mul, one_mul] at hsum
  linarith

/-- Normalized suspension probability measure property for
`planarRoof`. -/
theorem isProbabilityMeasure_planarSpecialPhaseL2 :
    IsProbabilityMeasure (specialPhaseL2Measure planarBaseMeasure planarRoof) :=
  isProbabilityMeasure_specialPhaseL2Measure planarBaseMeasure measurable_planarRoof
    integrable_planarRoof (by rw [integral_planarRoof]; norm_num) (fun a ↦ (planarRoof_pos a).le)

/-- Continuous fiber-balanced zero-mean observable $(a, b) \mapsto 2b - r(a)$ on
`SpecialPhaseL2 planarRoof`. -/
def planarFiberObs (x : SpecialPhaseL2 planarRoof) : ℝ :=
  2 * (WithLp.ofLp x.1).2 - planarRoof (WithLp.ofLp x.1).1

/-- Definitional unfolding of `planarFiberObs`. -/
lemma planarFiberObs_def (x : SpecialPhaseL2 planarRoof) :
    planarFiberObs x = 2 * (WithLp.ofLp x.1).2 - planarRoof (WithLp.ofLp x.1).1 := rfl

@[simp, grind =]
lemma planarFiberObs_toLp (p : ↥(Ico (0 : ℝ) 1) × ℝ)
    (hp : WithLp.toLp 2 p ∈ specialPhaseSetL2 planarRoof) :
    planarFiberObs ⟨WithLp.toLp 2 p, hp⟩ = 2 * p.2 - planarRoof p.1 := rfl

/-- Continuity of `planarFiberObs` on `SpecialPhaseL2 planarRoof`. -/
theorem continuous_planarFiberObs : Continuous planarFiberObs := by
  have hof : Continuous (fun x : SpecialPhaseL2 planarRoof ↦ WithLp.ofLp x.1) :=
    (WithLp.prod_continuous_ofLp 2 _ _).comp continuous_subtype_val
  have hr : Continuous planarRoof := continuous_const.add continuous_subtype_val
  exact (continuous_const.mul (continuous_snd.comp hof)).sub (hr.comp (continuous_fst.comp hof))

/-- Uniform bound $|\mathrm{planarFiberObs}(x)| \le 2$ across `SpecialPhaseL2 planarRoof`. -/
theorem abs_planarFiberObs_le_two (x : SpecialPhaseL2 planarRoof) :
    |planarFiberObs x| ≤ 2 := by
  obtain ⟨hb0, hbr⟩ := (mem_specialPhaseSetL2_iff planarRoof x.1).mp x.2
  have hr2 := planarRoof_lt_two (WithLp.ofLp x.1).1
  rw [planarFiberObs_def, abs_le]; exact ⟨by linarith, by linarith⟩

/-- Integrability of `planarFiberObs` on `SpecialPhaseL2 planarRoof`. -/
theorem integrable_planarFiberObs :
    Integrable planarFiberObs (specialPhaseL2Measure planarBaseMeasure planarRoof) :=
  Integrable.of_bound continuous_planarFiberObs.measurable.aestronglyMeasurable 2
    (Eventually.of_forall fun x ↦ Real.norm_eq_abs _ ▸ abs_planarFiberObs_le_two x)

/-- `planarFiberObs` has zero integral on `SpecialPhaseL2 planarRoof`
because
$\int_0^{r(a)} (2b - r(a))\,\mathrm{d}b = 0$ identically on every vertical fiber. -/
theorem integral_planarFiberObs :
    ∫ x, planarFiberObs x ∂(specialPhaseL2Measure planarBaseMeasure planarRoof) = 0 := by
  let ψ : ↥(Ico (0 : ℝ) 1) × ℝ → ℝ := fun p ↦ 2 * p.2 - planarRoof p.1
  have hψ_meas : Measurable ψ :=
    (measurable_const.mul measurable_snd).sub (measurable_planarRoof.comp measurable_fst)
  have hmp := measurePreserving_ofLp_coe_specialPhaseL2 planarBaseMeasure measurable_planarRoof
  have hsf_fin : (planarBaseMeasure.prod volume) (specialPhaseSpace planarRoof) < ⊤ := by
    rw [prod_volume_specialPhaseSpace planarBaseMeasure measurable_planarRoof]
    refine lt_of_le_of_lt (lintegral_mono fun a ↦
      ENNReal.ofReal_le_ofReal (planarRoof_lt_two a).le) ?_
    simp [lintegral_const]
  have hψ_intOn : IntegrableOn ψ (specialPhaseSpace planarRoof) (planarBaseMeasure.prod volume) :=
    Measure.integrableOn_of_bounded (M := 2) hsf_fin.ne hψ_meas.aestronglyMeasurable
      ((ae_restrict_iff' (measurableSet_specialPhaseSpace measurable_planarRoof)).mpr
        (Eventually.of_forall fun p hp ↦ by
          obtain ⟨hb0, hbr⟩ := (mem_specialPhaseSpace_iff planarRoof p).mp hp
          have hr2 := planarRoof_lt_two p.1
          rw [Real.norm_eq_abs, abs_le]; exact ⟨by dsimp [ψ]; linarith, by dsimp [ψ]; linarith⟩))
  have hr_pos_int : 0 < ∫ a, planarRoof a ∂planarBaseMeasure := by
    rw [integral_planarRoof]; norm_num
  have hmap_eq : ∫ x, planarFiberObs x ∂(specialPhaseL2Measure planarBaseMeasure planarRoof) =
      ∫ p, ψ p ∂(suspensionMeasure planarBaseMeasure planarRoof) := by
    have hmap := hmp.map_eq
    have hψ_susp : Integrable ψ (suspensionMeasure planarBaseMeasure planarRoof) := by
      rw [suspensionMeasure_of_integrable_pos planarBaseMeasure integrable_planarRoof hr_pos_int]
      exact hψ_intOn.integrable.smul_measure ENNReal.ofReal_ne_top
    change ∫ x, ψ (WithLp.ofLp x.1) ∂(specialPhaseL2Measure planarBaseMeasure planarRoof) = _
    symm
    rw [← integral_map hmp.measurable.aemeasurable
      (by rw [hmap]; exact hψ_susp.aestronglyMeasurable), hmap]
  rw [hmap_eq, integral_suspensionMeasure planarBaseMeasure measurable_planarRoof
    (fun a ↦ (planarRoof_pos a).le) integrable_planarRoof hr_pos_int hψ_intOn]
  have hfiber : ∀ a : ↥(Ico (0 : ℝ) 1), ∫ b in (0 : ℝ)..planarRoof a, ψ (a, b) = 0 := fun a ↦ by
    dsimp only [ψ]
    set r := planarRoof a
    have hrefl :=
      intervalIntegral.integral_comp_sub_left (fun b : ℝ ↦ 2 * b - r) r (a := 0) (b := r)
    rw [sub_self, sub_zero] at hrefl
    have hneg : (∫ b in (0 : ℝ)..r, (2 * (r - b) - r)) = -∫ b in (0 : ℝ)..r, (2 * b - r) := by
      have hcongr : ∫ b in (0 : ℝ)..r, (2 * (r - b) - r) = ∫ b in (0 : ℝ)..r, -(2 * b - r) :=
        intervalIntegral.integral_congr fun _ _ ↦ by ring
      rw [hcongr, intervalIntegral.integral_neg]
    linarith
  simp [hfiber]

/-- Positive-value upper half-phase subset $\{x \in \mathrm{SpecialPhaseL2}(r) \mid
\mathrm{planarFiberObs}(x) > 0\}$. -/
def planarUpperPosSet : Set (SpecialPhaseL2 planarRoof) := {x | 0 < planarFiberObs x}

/-- Definitional unfolding of `planarUpperPosSet`. -/
lemma planarUpperPosSet_def :
    planarUpperPosSet = {x : SpecialPhaseL2 planarRoof | 0 < planarFiberObs x} := rfl

@[simp, grind =]
lemma mem_planarUpperPosSet_iff (x : SpecialPhaseL2 planarRoof) :
    x ∈ planarUpperPosSet ↔ 0 < planarFiberObs x := Iff.rfl

/-- `planarUpperPosSet` is Borel measurable. -/
theorem measurableSet_planarUpperPosSet : MeasurableSet planarUpperPosSet :=
  measurableSet_lt measurable_const continuous_planarFiberObs.measurable

/-- `planarUpperPosSet` has strictly positive normalized suspension
measure. -/
theorem measure_planarUpperPosSet_ne_zero :
    specialPhaseL2Measure planarBaseMeasure planarRoof planarUpperPosSet ≠ 0 := by
  let B₀ : Set ↥(Ico (0 : ℝ) 1) := {a | (a : ℝ) < 1 / 2}
  let J₀ : Set ℝ := Ioo (3 / 4) 1
  have hB₀_meas : MeasurableSet B₀ := measurableSet_lt measurable_subtype_coe measurable_const
  have hB₀_pos : planarBaseMeasure B₀ ≠ 0 := by
    rw [planarBaseMeasure_def, comap_subtype_coe_apply measurableSet_Ico]
    have himg : (Subtype.val : ↥(Ico (0 : ℝ) 1) → ℝ) '' B₀ = Ico 0 (1 / 2) := by
      ext y; simp only [mem_image, Subtype.exists, mem_Ico, B₀, mem_ofPred_eq]
      exact ⟨by rintro ⟨u, ⟨hu0, _⟩, hu2, rfl⟩; exact ⟨hu0, hu2⟩,
        fun ⟨hy0, hy2⟩ ↦ ⟨y, ⟨hy0, by linarith⟩, hy2, rfl⟩⟩
    rw [himg, Real.volume_Ico]; norm_num
  have hJ₀_pos : volume J₀ ≠ 0 := by rw [Real.volume_Ioo]; norm_num
  have hbox_sub_sf : B₀ ×ˢ J₀ ⊆ specialPhaseSpace planarRoof := fun p ⟨_, hb⟩ ↦ by
    rw [mem_specialPhaseSpace_iff]
    exact ⟨by linarith [hb.1], by linarith [hb.2, one_le_planarRoof p.1]⟩
  have hpre_sub :
      (fun x : SpecialPhaseL2 planarRoof ↦ WithLp.ofLp x.1) ⁻¹' (B₀ ×ˢ J₀) ⊆ planarUpperPosSet :=
    fun x ⟨ha, hb⟩ ↦ by
      rw [mem_planarUpperPosSet_iff, planarFiberObs_def, planarRoof_def]
      change (WithLp.ofLp x.1).1.1 < 1 / 2 at ha; linarith [hb.1]
  have hmp := measurePreserving_ofLp_coe_specialPhaseL2 planarBaseMeasure measurable_planarRoof
  have hpre_pos : specialPhaseL2Measure planarBaseMeasure planarRoof
      ((fun x : SpecialPhaseL2 planarRoof ↦ WithLp.ofLp x.1) ⁻¹' (B₀ ×ˢ J₀)) ≠ 0 := by
    rw [hmp.measure_preimage (hB₀_meas.prod measurableSet_Ioo).nullMeasurableSet,
      suspensionMeasure_apply planarBaseMeasure measurable_planarRoof, integral_planarRoof,
      inter_eq_self_of_subset_left hbox_sub_sf, Measure.prod_prod]
    exact mul_ne_zero (by norm_num) (mul_ne_zero hB₀_pos hJ₀_pos)
  exact fun h0 ↦ hpre_pos (measure_mono_null hpre_sub h0)

/-- Concrete instantiation of the planar positive-measure local zero-integral return lemma on
`SpecialPhaseL2 planarRoof`: for every $N \ge 1$, `planarUpperPosSet` contains a positive-measure
measurable subset $B$ whose points return within Euclidean distance $< 1/N$ at some $t > N$ with
vanishing orbital integral of `planarFiberObs`. -/
theorem exists_measurableSubset_pos_dist_lt_planarSpecialFlow {N : ℕ} (hN : 1 ≤ N) :
    ∃ B : Set (SpecialPhaseL2 planarRoof),
      MeasurableSet B ∧ B ⊆ planarUpperPosSet ∧
      specialPhaseL2Measure planarBaseMeasure planarRoof B ≠ 0 ∧
      ∀ x ∈ B, ∃ t : ℝ, (N : ℝ) < t ∧
        dist x (specialFlowL2 planarIrrationalRot.toEquiv planarRoof t x) < 1 / (N : ℝ) ∧
        flowOrbitalIntegral (specialFlowL2 planarIrrationalRot.toEquiv planarRoof)
          planarFiberObs t x = 0 :=
  exists_measurableSubset_pos_dist_lt_and_orbitalIntegral_eq_zero_specialFlowL2_real
    planarIrrationalRot ergodic_planarIrrationalRot measurable_planarRoof planarRoof_pos
    integrable_planarRoof integrable_planarFiberObs integral_planarFiberObs
    measurableSet_planarUpperPosSet (fun _ hx ↦ hx) measure_planarUpperPosSet_ne_zero hN

/-- Concrete instantiation of planar Euclidean topological zero-integral recurrence on
`SpecialPhaseL2 planarRoof` over $[0, 1) \subseteq \mathbb{R}$ with non-constant roof
$r(a) = 1 + a$. -/
theorem ae_exists_strictMono_tendsto_zero_integral_planarSpecialFlow :
    ∀ᵐ x ∂(specialPhaseL2Measure planarBaseMeasure planarRoof), planarFiberObs x ≠ 0 →
      ∃ tk : ℕ → ℝ, StrictMono tk ∧ Tendsto tk atTop atTop ∧
        (∀ k, flowOrbitalIntegral (specialFlowL2 planarIrrationalRot.toEquiv planarRoof)
          planarFiberObs (tk k) x = 0) ∧
        Tendsto (fun k ↦ specialFlowL2 planarIrrationalRot.toEquiv planarRoof (tk k) x)
          atTop (𝓝 x) :=
  ae_exists_strictMono_tendsto_zero_integral_specialFlowL2_realSubtype
    planarIrrationalRot ergodic_planarIrrationalRot measurable_planarRoof planarRoof_pos
    integrable_planarRoof integrable_planarFiberObs integral_planarFiberObs

/-- Concrete instantiation of special-flow zero-integral set return on the positive-measure subset
`planarUpperPosSet` (discharging `planarFiberObs x ≠ 0` unconditionally). -/
theorem ae_restrict_planarUpperPosSet_exists_strictMono_mem_zero_integral :
    ∀ᵐ x ∂((specialPhaseL2Measure planarBaseMeasure planarRoof).restrict planarUpperPosSet),
      ∃ tk : ℕ → ℝ, StrictMono tk ∧ Tendsto tk atTop atTop ∧
        (∀ k, flowOrbitalIntegral (specialFlowL2 planarIrrationalRot.toEquiv planarRoof)
          planarFiberObs (tk k) x = 0) ∧
        ∀ k, specialFlowL2 planarIrrationalRot.toEquiv planarRoof (tk k) x ∈ planarUpperPosSet := by
  have hret := (ae_restrict_iff' measurableSet_planarUpperPosSet).mpr
    (ae_exists_strictMono_mem_and_flowOrbitalIntegral_eq_zero_specialFlowL2
      planarIrrationalRot ergodic_planarIrrationalRot measurable_planarRoof planarRoof_pos
      integrable_planarFiberObs integral_planarFiberObs measurableSet_planarUpperPosSet)
  filter_upwards [hret, ae_restrict_mem measurableSet_planarUpperPosSet] with x hx hx_mem
  exact hx (ne_of_gt (mem_planarUpperPosSet_iff x |>.mp hx_mem))
end PlanarSpecialFlowWitness

/-! ### 4. Infinite-Measure (`μ univ = ⊤`) Atomless Standard-Borel Kakutani Skyscraper -/

section InfiniteSkyscraperWitness

/-- Unbounded positive integer roof $h(x) = \lfloor \iota(x)^{-1} \rfloor + 1$ on `UnitAddCircle`,
where $\iota : \mathbb{R}/\mathbb{Z} \simeq [0, 1)$ is `AddCircle.equivIco 1 0`. -/
noncomputable def skyscraperRoof (x : UnitAddCircle) : ℕ :=
  ⌊(AddCircle.equivIco 1 0 x : ℝ)⁻¹⌋₊ + 1

/-- Definitional unfolding of `skyscraperRoof`. -/
lemma skyscraperRoof_def (x : UnitAddCircle) :
    skyscraperRoof x = ⌊(AddCircle.equivIco 1 0 x : ℝ)⁻¹⌋₊ + 1 := rfl

/-- At `0 : UnitAddCircle`, `skyscraperRoof` evaluates to `1`. -/
@[simp, grind =]
theorem skyscraperRoof_zero : skyscraperRoof 0 = 1 := by
  have heq : (AddCircle.equivIco 1 0 (0 : UnitAddCircle) : ℝ) = 0 := by
    simpa only [AddCircle.coe_zero] using
      AddCircle.equivIco_coe_of_mem (p := (1 : ℝ)) (a := 0) (by norm_num : (0 : ℝ) ∈ Ico 0 (0 + 1))
  simp [skyscraperRoof_def, heq]

/-- Strict positivity $0 < h(x)$ of `skyscraperRoof` everywhere on
`UnitAddCircle`. -/
theorem skyscraperRoof_pos (x : UnitAddCircle) : 0 < skyscraperRoof x := Nat.succ_pos _

/-- Borel measurability of `skyscraperRoof`. -/
theorem measurable_skyscraperRoof : Measurable skyscraperRoof :=
  ((measurable_subtype_coe.comp (AddCircle.measurableEquivIco 1 0).measurable).inv.nat_floor).add
    measurable_const

/-- `skyscraperRoof` has infinite Lebesgue integral
$\int_{\mathbb{R}/\mathbb{Z}} h(x)\,\mathrm{d}\mathrm{vol} = \infty$ by harmonic series divergence.
-/
theorem lintegral_skyscraperRoof_eq_top :
    ∫⁻ x : UnitAddCircle, (skyscraperRoof x : ℝ≥0∞) = ⊤ := by
  rw [← UnitAddCircle.lintegral_preimage 0]
  by_contra hne_top
  let J : ℕ → Set ℝ := fun m ↦ Ioc (1 / ((m : ℝ) + 3)) (1 / ((m : ℝ) + 2))
  have hJ_upper (m : ℕ) : 1 / ((m : ℝ) + 2) ≤ 1 / 2 :=
    one_div_le_one_div_of_le zero_lt_two (by linarith [Nat.cast_nonneg (α := ℝ) m])
  have hJ_sub (m : ℕ) : J m ⊆ Ioc 0 (0 + 1) := fun t ht ↦
    ⟨lt_trans (by positivity) ht.1, ht.2.trans (by linarith [hJ_upper m])⟩
  have hJ_lt : ∀ {a b : ℕ}, a < b → Disjoint (J a) (J b) := fun {a b} hab ↦
    disjoint_left.mpr fun t hta htb ↦ by
      have hab_le : (a : ℝ) + 3 ≤ (b : ℝ) + 2 := by
        have h1 : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast hab
        linarith
      linarith [hta.1, htb.2, one_div_le_one_div_of_le (by positivity) hab_le]
  have hJ_disj : PairwiseDisjoint (univ : Set ℕ) J := fun a _ b _ hab ↦
    (lt_or_gt_of_ne hab).elim hJ_lt fun hgt ↦ (hJ_lt hgt).symm
  have hpiece (m : ℕ) :
      ENNReal.ofReal (1 / ((m : ℝ) + 2)) ≤
        ∫⁻ t : ℝ in J m, (skyscraperRoof (t : UnitAddCircle) : ℝ≥0∞) := by
    have hpt : ∀ t ∈ J m, ((m + 3 : ℕ) : ℝ≥0∞) ≤ (skyscraperRoof (t : UnitAddCircle) : ℝ≥0∞) :=
      fun t ht ↦ by
        have ht_pos : 0 < t := lt_trans (by positivity) ht.1
        have hm2_pos : 0 < (m : ℝ) + 2 := by positivity
        have heq := AddCircle.equivIco_coe_of_mem (p := (1 : ℝ)) (a := 0)
          ⟨ht_pos.le, ht.2.trans_lt (by linarith [hJ_upper m])⟩
        have hinv : ((m + 2 : ℕ) : ℝ) ≤ t⁻¹ := by
          push_cast
          exact (le_inv_comm₀ hm2_pos ht_pos).mpr (one_div ((m : ℝ) + 2) ▸ ht.2)
        have hfl : m + 2 ≤ ⌊t⁻¹⌋₊ := Nat.le_floor hinv
        exact Nat.cast_le.mpr (by rw [skyscraperRoof_def, heq]; omega)
    calc
      ENNReal.ofReal (1 / ((m : ℝ) + 2))
          = ((m + 3 : ℕ) : ℝ≥0∞) * volume (J m) := by
            rw [Real.volume_Ioc, ← ENNReal.ofReal_natCast,
              ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
            congr 1
            have h1 : (m : ℝ) + 2 ≠ 0 := by positivity
            have h2 : (m : ℝ) + 3 ≠ 0 := by positivity
            push_cast; field_simp [h1, h2]; ring
      _ = ∫⁻ _ : ℝ in J m, ((m + 3 : ℕ) : ℝ≥0∞) := by
            rw [lintegral_const, Measure.restrict_apply_univ]
      _ ≤ ∫⁻ t : ℝ in J m, (skyscraperRoof (t : UnitAddCircle) : ℝ≥0∞) :=
            setLIntegral_mono' measurableSet_Ioc hpt
  have hsum_le (N : ℕ) :
      ∑ m ∈ Finset.range N, (1 / ((m : ℝ) + 2)) ≤
        (∫⁻ t : ℝ in Ioc (0 : ℝ) (0 + 1), (skyscraperRoof (t : UnitAddCircle) : ℝ≥0∞)).toReal := by
    have henn : ∑ m ∈ Finset.range N, ENNReal.ofReal (1 / ((m : ℝ) + 2)) ≤
        ∫⁻ t : ℝ in Ioc (0 : ℝ) (0 + 1), (skyscraperRoof (t : UnitAddCircle) : ℝ≥0∞) := calc
      ∑ m ∈ Finset.range N, ENNReal.ofReal (1 / ((m : ℝ) + 2))
          ≤ ∑ m ∈ Finset.range N, ∫⁻ t : ℝ in J m, (skyscraperRoof (t : UnitAddCircle) : ℝ≥0∞) :=
            Finset.sum_le_sum fun m _ ↦ hpiece m
      _ = ∫⁻ t : ℝ in (⋃ m ∈ Finset.range N, J m), (skyscraperRoof (t : UnitAddCircle) : ℝ≥0∞) :=
            (lintegral_biUnion_finset (hJ_disj.subset (subset_univ _))
              (fun _ _ ↦ measurableSet_Ioc) _).symm
      _ ≤ ∫⁻ t : ℝ in Ioc (0 : ℝ) (0 + 1), (skyscraperRoof (t : UnitAddCircle) : ℝ≥0∞) :=
            lintegral_mono_set (iUnion₂_subset fun m _ ↦ hJ_sub m)
    have htr := ENNReal.toReal_mono hne_top henn
    rwa [ENNReal.toReal_sum (fun _ _ ↦ ENNReal.ofReal_ne_top),
      Finset.sum_congr rfl fun m _ ↦ ENNReal.toReal_ofReal (by positivity)] at htr
  set C : ℝ := (∫⁻ t : ℝ in Ioc (0 : ℝ) (0 + 1), (skyscraperRoof (t : UnitAddCircle) : ℝ≥0∞)).toReal
  obtain ⟨K, hK⟩ := eventually_atTop.mp
    (Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually (eventually_gt_atTop (C + 2)))
  have hsplit : ∑ i ∈ Finset.range (K + 1), (1 / ((i : ℝ) + 1)) =
      1 + ∑ m ∈ Finset.range K, (1 / ((m : ℝ) + 2)) := by
    rw [Finset.sum_range_succ', Nat.cast_zero, zero_add, div_one, add_comm]
    congr 1
    exact Finset.sum_congr rfl fun _ _ ↦ by push_cast; ring
  linarith [hK (K + 1) (Nat.le_succ K), hsum_le K]

/-- Ambient measurable Kakutani tower set $\{(x, j) \in (\mathbb{R}/\mathbb{Z}) \times \mathbb{N}
\mid j < h(x)\}$ under `skyscraperRoof`. -/
def skyscraperSet : Set (UnitAddCircle × ℕ) := {p | p.2 < skyscraperRoof p.1}

/-- Definitional unfolding of `skyscraperSet`. -/
lemma skyscraperSet_def :
    skyscraperSet = {p : UnitAddCircle × ℕ | p.2 < skyscraperRoof p.1} := rfl

@[simp, grind =]
lemma mem_skyscraperSet_iff (p : UnitAddCircle × ℕ) :
    p ∈ skyscraperSet ↔ p.2 < skyscraperRoof p.1 := Iff.rfl

/-- `skyscraperSet` is Borel measurable in `UnitAddCircle × ℕ`. -/
theorem measurableSet_skyscraperSet : MeasurableSet skyscraperSet :=
  measurableSet_lt measurable_snd (measurable_skyscraperRoof.comp measurable_fst)

/-- The Kakutani skyscraper phase space `↥skyscraperSet` over `UnitAddCircle`. -/
abbrev SkyscraperSpace := ↥skyscraperSet

/-- `SkyscraperSpace` is a standard Borel space as a Borel-measurable
subspace of
`UnitAddCircle × ℕ`. -/
instance instStandardBorelSpaceSkyscraperSpace : StandardBorelSpace SkyscraperSpace :=
  measurableSet_skyscraperSet.standardBorel

/-- Infinite atomless $\sigma$-finite measure on `SkyscraperSpace`, pulled
back from
`volume.prod Measure.count` on `UnitAddCircle × ℕ`. -/
noncomputable def skyscraperMeasure : Measure SkyscraperSpace :=
  ((volume : Measure UnitAddCircle).prod Measure.count).comap Subtype.val

/-- Definitional unfolding of `skyscraperMeasure`. -/
lemma skyscraperMeasure_def :
    skyscraperMeasure =
      ((volume : Measure UnitAddCircle).prod Measure.count).comap
        (Subtype.val : SkyscraperSpace → UnitAddCircle × ℕ) := rfl

/-- `skyscraperMeasure` is $\sigma$-finite, spanned by bounded-height
slices. -/
noncomputable instance instSigmaFiniteSkyscraperMeasure : SigmaFinite skyscraperMeasure := by
  refine ⟨⟨{
    set := fun n ↦ {p : SkyscraperSpace | p.1.2 ≤ n}
    set_mem := fun _ ↦ trivial
    finite := fun n ↦ by
      have hemb := MeasurableEmbedding.subtype_coe measurableSet_skyscraperSet
      rw [skyscraperMeasure_def, hemb.comap_apply]
      have hsub : (Subtype.val : SkyscraperSpace → UnitAddCircle × ℕ) ''
          {p : SkyscraperSpace | p.1.2 ≤ n} ⊆ univ ×ˢ (Finset.range (n + 1) : Set ℕ) := by
        rintro _ ⟨p, hp, rfl⟩
        exact ⟨trivial, Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le hp))⟩
      refine (measure_mono hsub).trans_lt ?_
      rw [Measure.prod_prod, measure_univ, one_mul, Measure.count_apply_finset, Finset.card_range]
      exact ENNReal.natCast_lt_top (n + 1)
    spanning := by
      ext p; simp only [mem_iUnion, mem_ofPred_eq, mem_univ, iff_true]; exact ⟨p.1.2, le_rfl⟩ }⟩⟩
private lemma volume_singleton_unitAddCircle (x : UnitAddCircle) :
    (volume : Measure UnitAddCircle) {x} = 0 := by
  rw [← Metric.closedBall_zero, AddCircle.volume_closedBall]; simp

/-- Every singleton in `SkyscraperSpace` has `skyscraperMeasure` zero. -/
instance instNullSingletonClassSkyscraperMeasure : NullSingletonClass skyscraperMeasure := by
  refine ⟨fun p ↦ ?_⟩
  have hemb := MeasurableEmbedding.subtype_coe measurableSet_skyscraperSet
  rw [skyscraperMeasure_def, hemb.comap_apply, image_singleton]
  have hprod : ({p.1} : Set (UnitAddCircle × ℕ)) = ({p.1.1} : Set UnitAddCircle) ×ˢ {p.1.2} := by
    ext ⟨x, j⟩; simp [Prod.ext_iff]
  rw [hprod, Measure.prod_prod, volume_singleton_unitAddCircle, zero_mul]

/-- `skyscraperMeasure` is atomless
(`IsAtomless`). -/
instance instIsAtomlessSkyscraperMeasure : IsAtomless skyscraperMeasure :=
  isAtomless_iff_nullSingletonClass.mpr inferInstance

/-- `skyscraperMeasure` has genuinely infinite total mass
`skyscraperMeasure univ = ⊤`. -/
theorem skyscraperMeasure_univ_eq_top : skyscraperMeasure univ = ⊤ := by
  have hemb := MeasurableEmbedding.subtype_coe measurableSet_skyscraperSet
  rw [skyscraperMeasure_def, hemb.comap_apply, image_univ, Subtype.range_coe_subtype,
    ofPred_mem_eq, Measure.prod_apply measurableSet_skyscraperSet]
  have hslice (x : UnitAddCircle) :
      Measure.count (Prod.mk x ⁻¹' skyscraperSet) = (skyscraperRoof x : ℝ≥0∞) := by
    have heq : Prod.mk x ⁻¹' skyscraperSet = (Finset.range (skyscraperRoof x) : Set ℕ) := by
      ext j; simp
    rw [heq, Measure.count_apply_finset, Finset.card_range]
  simp_rw [hslice]
  exact lintegral_skyscraperRoof_eq_top

/-- The base slice $\{p \mid p_2 = 0\}$ in `SkyscraperSpace` has unit
mass. -/
theorem skyscraperMeasure_baseSlice_eq_one :
    skyscraperMeasure {p : SkyscraperSpace | p.1.2 = 0} = 1 := by
  have hemb := MeasurableEmbedding.subtype_coe measurableSet_skyscraperSet
  rw [skyscraperMeasure_def, hemb.comap_apply]
  have himg : (Subtype.val : SkyscraperSpace → UnitAddCircle × ℕ) ''
      {p : SkyscraperSpace | p.1.2 = 0} = univ ×ˢ ({0} : Set ℕ) := by
    ext ⟨x, j⟩
    simp only [mem_image, Subtype.exists, mem_skyscraperSet_iff, mem_ofPred_eq, mem_prod,
      mem_univ, mem_singleton_iff, true_and]
    exact ⟨by rintro ⟨⟨u, k⟩, _, hk0, hpair⟩; cases hpair; exact hk0,
      fun hj ↦ ⟨(x, 0), skyscraperRoof_pos x, rfl, Prod.ext rfl hj.symm⟩⟩
  rw [himg, Measure.prod_prod, measure_univ, Measure.count_singleton, mul_one]

/-- Kakutani skyscraper bijection on `SkyscraperSpace`, climbing one level
$(x, j) \mapsto (x, j + 1)$ below the roof and returning to the base via
`circleSqrtTwoRot` at the top level $j + 1 = h(x)$. -/
noncomputable def skyscraperEquiv : SkyscraperSpace ≃ SkyscraperSpace where
  toFun p :=
    if h : p.1.2 + 1 < skyscraperRoof p.1.1 then
      ⟨(p.1.1, p.1.2 + 1), h⟩
    else
      ⟨(circleSqrtTwoRot p.1.1, 0), skyscraperRoof_pos _⟩
  invFun q :=
    if q.1.2 = 0 then
      ⟨(circleSqrtTwoRot.symm q.1.1, skyscraperRoof (circleSqrtTwoRot.symm q.1.1) - 1),
        Nat.sub_lt (skyscraperRoof_pos _) zero_lt_one⟩
    else
      ⟨(q.1.1, q.1.2 - 1), Nat.lt_of_le_of_lt (Nat.sub_le _ _) q.2⟩
  left_inv p := Subtype.ext <| by
    rcases p with ⟨⟨x, j⟩, hj⟩
    rw [mem_skyscraperSet_iff] at hj
    dsimp only at hj ⊢
    by_cases h : j + 1 < skyscraperRoof x
    · rw [dite_eq_left h]; dsimp only
      rw [ite_eq_right (Nat.succ_ne_zero j)]; simp
    · rw [dite_eq_right h]; dsimp only
      rw [ite_eq_left rfl]
      simp [show skyscraperRoof x - 1 = j by omega]
  right_inv q := Subtype.ext <| by
    rcases q with ⟨⟨y, k⟩, hk⟩
    rw [mem_skyscraperSet_iff] at hk
    dsimp only at hk ⊢
    by_cases hk0 : k = 0
    · subst hk0
      rw [ite_eq_left rfl]
      have hnot : ¬ (skyscraperRoof (circleSqrtTwoRot.symm y) - 1 + 1 <
          skyscraperRoof (circleSqrtTwoRot.symm y)) := by
        have hpos := skyscraperRoof_pos (circleSqrtTwoRot.symm y); omega
      rw [dite_eq_right hnot]; simp
    · rw [ite_eq_right hk0]
      have hlt : k - 1 + 1 < skyscraperRoof y := by omega
      rw [dite_eq_left hlt]; dsimp only
      exact Prod.ext rfl (by omega)

/-- Ambient coordinate formula for `skyscraperEquiv`. -/
lemma coe_skyscraperEquiv_apply (p : SkyscraperSpace) :
    (skyscraperEquiv p : UnitAddCircle × ℕ) =
      if p.1.2 + 1 < skyscraperRoof p.1.1 then (p.1.1, p.1.2 + 1)
      else (circleSqrtTwoRot p.1.1, 0) := by
  change (if h : p.1.2 + 1 < skyscraperRoof p.1.1 then
      (⟨(p.1.1, p.1.2 + 1), h⟩ : SkyscraperSpace)
    else ⟨(circleSqrtTwoRot p.1.1, 0), skyscraperRoof_pos _⟩).1 = _
  split_ifs <;> rfl

/-- Ambient coordinate formula for `skyscraperEquiv.symm`. -/
lemma coe_skyscraperEquiv_symm_apply (q : SkyscraperSpace) :
    (skyscraperEquiv.symm q : UnitAddCircle × ℕ) =
      if q.1.2 = 0 then
        (circleSqrtTwoRot.symm q.1.1, skyscraperRoof (circleSqrtTwoRot.symm q.1.1) - 1)
      else (q.1.1, q.1.2 - 1) := by
  change (if q.1.2 = 0 then
      (⟨(circleSqrtTwoRot.symm q.1.1, skyscraperRoof (circleSqrtTwoRot.symm q.1.1) - 1),
        Nat.sub_lt (skyscraperRoof_pos _) zero_lt_one⟩ : SkyscraperSpace)
    else ⟨(q.1.1, q.1.2 - 1), Nat.lt_of_le_of_lt (Nat.sub_le _ _) q.2⟩).1 = _
  split_ifs <;> rfl

/-- Kakutani skyscraper measurable automorphism on `SkyscraperSpace`. -/
noncomputable def skyscraperMap : SkyscraperSpace ≃ᵐ SkyscraperSpace where
  toEquiv := skyscraperEquiv
  measurable_toFun := by
    refine Measurable.subtype_mk ?_
    change Measurable (fun p : SkyscraperSpace ↦ (skyscraperEquiv p : UnitAddCircle × ℕ))
    simp_rw [coe_skyscraperEquiv_apply]
    have hsucc : Measurable (fun p : SkyscraperSpace ↦ p.1.2 + 1) :=
      (measurable_of_countable (· + 1)).comp (measurable_snd.comp measurable_subtype_coe)
    exact Measurable.ite
      (measurableSet_lt hsucc
        (measurable_skyscraperRoof.comp (measurable_fst.comp measurable_subtype_coe)))
      ((measurable_fst.comp measurable_subtype_coe).prodMk hsucc)
      ((circleSqrtTwoRot.measurable.comp (measurable_fst.comp measurable_subtype_coe)).prodMk
        measurable_const)
  measurable_invFun := by
    refine Measurable.subtype_mk ?_
    change Measurable (fun q : SkyscraperSpace ↦ (skyscraperEquiv.symm q : UnitAddCircle × ℕ))
    simp_rw [coe_skyscraperEquiv_symm_apply]
    have hbase : Measurable (fun q : SkyscraperSpace ↦ circleSqrtTwoRot.symm q.1.1) :=
      circleSqrtTwoRot.symm.measurable.comp (measurable_fst.comp measurable_subtype_coe)
    exact Measurable.ite
      ((measurable_snd.comp measurable_subtype_coe) (measurableSet_singleton (0 : ℕ)))
      (hbase.prodMk ((measurable_of_countable (· - 1)).comp (measurable_skyscraperRoof.comp hbase)))
      ((measurable_fst.comp measurable_subtype_coe).prodMk
        ((measurable_of_countable (· - 1)).comp (measurable_snd.comp measurable_subtype_coe)))

/-- Ambient coordinate formula for `skyscraperMap`. -/
lemma coe_skyscraperMap_apply (p : SkyscraperSpace) :
    (skyscraperMap p : UnitAddCircle × ℕ) =
      if p.1.2 + 1 < skyscraperRoof p.1.1 then (p.1.1, p.1.2 + 1)
      else (circleSqrtTwoRot p.1.1, 0) :=
  coe_skyscraperEquiv_apply p

@[simp, grind =]
lemma skyscraperMap_of_lt {p : SkyscraperSpace} (h : p.1.2 + 1 < skyscraperRoof p.1.1) :
    skyscraperMap p = ⟨(p.1.1, p.1.2 + 1), h⟩ := by
  ext1; rw [coe_skyscraperMap_apply, ite_eq_left h]

@[simp, grind =]
lemma skyscraperMap_of_not_lt {p : SkyscraperSpace} (h : ¬ p.1.2 + 1 < skyscraperRoof p.1.1) :
    skyscraperMap p = ⟨(circleSqrtTwoRot p.1.1, 0), skyscraperRoof_pos _⟩ := by
  ext1; rw [coe_skyscraperMap_apply, ite_eq_right h]

/-- Ambient coordinate formula for `skyscraperMap.symm`. -/
lemma coe_skyscraperMap_symm_apply (q : SkyscraperSpace) :
    (skyscraperMap.symm q : UnitAddCircle × ℕ) =
      if q.1.2 = 0 then
        (circleSqrtTwoRot.symm q.1.1, skyscraperRoof (circleSqrtTwoRot.symm q.1.1) - 1)
      else (q.1.1, q.1.2 - 1) :=
  coe_skyscraperEquiv_symm_apply q

@[simp, grind =]
lemma skyscraperMap_symm_of_zero {q : SkyscraperSpace} (h : q.1.2 = 0) :
    skyscraperMap.symm q =
      ⟨(circleSqrtTwoRot.symm q.1.1, skyscraperRoof (circleSqrtTwoRot.symm q.1.1) - 1),
        Nat.sub_lt (skyscraperRoof_pos _) zero_lt_one⟩ := by
  ext1; rw [coe_skyscraperMap_symm_apply, ite_eq_left h]

@[simp, grind =]
lemma skyscraperMap_symm_of_ne_zero {q : SkyscraperSpace} (h : q.1.2 ≠ 0) :
    skyscraperMap.symm q = ⟨(q.1.1, q.1.2 - 1), Nat.lt_of_le_of_lt (Nat.sub_le _ _) q.2⟩ := by
  ext1; rw [coe_skyscraperMap_symm_apply, ite_eq_right h]

/-- `skyscraperMap` preserves
`skyscraperMeasure`. -/
theorem measurePreserving_skyscraperMap :
    MeasurePreserving skyscraperMap skyscraperMeasure skyscraperMeasure := by
  have hemb := MeasurableEmbedding.subtype_coe measurableSet_skyscraperSet
  refine ⟨skyscraperMap.measurable, Measure.ext fun E hE ↦ ?_⟩
  rw [Measure.map_apply skyscraperMap.measurable hE, skyscraperMeasure_def, hemb.comap_apply,
    hemb.comap_apply]
  let B : Set (UnitAddCircle × ℕ) := Subtype.val '' E
  have hBm : MeasurableSet B := hemb.measurableSet_image.mpr hE
  have hB_sub : B ⊆ skyscraperSet := Subtype.coe_image_subset skyscraperSet E
  let P : Set (UnitAddCircle × ℕ) := Subtype.val '' (skyscraperMap ⁻¹' E)
  have hPm : MeasurableSet P := hemb.measurableSet_image.mpr (skyscraperMap.measurable hE)
  rw [Measure.prod_apply hPm, Measure.prod_apply hBm]
  have hP_mem (x : UnitAddCircle) (j : ℕ) :
      (x, j) ∈ P ↔ j < skyscraperRoof x ∧
        (if j + 1 < skyscraperRoof x then (x, j + 1) else (circleSqrtTwoRot x, 0)) ∈ B := by
    simp only [P, B, mem_image, mem_preimage, Subtype.exists, mem_skyscraperSet_iff]
    constructor
    · rintro ⟨⟨u, k⟩, hk, hkE, hpair⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
      exact ⟨hk, skyscraperMap ⟨(u, k), hk⟩, (skyscraperMap ⟨(u, k), hk⟩).2, hkE,
        coe_skyscraperMap_apply ⟨(u, k), hk⟩⟩
    · rintro ⟨hj, q, hq, hqE, hpair⟩
      refine ⟨(x, j), hj, ?_, rfl⟩
      have heq_sub : skyscraperMap ⟨(x, j), hj⟩ = ⟨q, hq⟩ :=
        Subtype.ext ((coe_skyscraperMap_apply ⟨(x, j), hj⟩).trans hpair.symm)
      rwa [heq_sub]
  let g₁ : UnitAddCircle → ℝ≥0∞ := fun x ↦ Measure.count {k : ℕ | k ≠ 0 ∧ (x, k) ∈ B}
  let g₀ : UnitAddCircle → ℝ≥0∞ := fun x ↦ Measure.count {k : ℕ | k = 0 ∧ (x, k) ∈ B}
  have hg₁_meas : Measurable g₁ := by
    have heq1 : g₁ = fun x ↦
        Measure.count (Prod.mk x ⁻¹' (B ∩ (univ ×ˢ ({0} : Set ℕ)ᶜ))) :=
      funext fun x ↦ congrArg Measure.count (Set.ext fun k ↦ by simp [and_comm])
    rw [heq1]
    exact measurable_measure_prodMk_left
      (hBm.inter (MeasurableSet.univ.prod (measurableSet_singleton 0).compl))
  have hg₀_meas : Measurable g₀ := by
    have heq0 : g₀ = fun x ↦ Measure.count (Prod.mk x ⁻¹' (B ∩ (univ ×ˢ ({0} : Set ℕ)))) :=
      funext fun x ↦ congrArg Measure.count (Set.ext fun k ↦ by simp [and_comm])
    rw [heq0]
    exact measurable_measure_prodMk_left
      (hBm.inter (MeasurableSet.univ.prod (measurableSet_singleton 0)))
  have hP_slice (x : UnitAddCircle) :
      Measure.count (Prod.mk x ⁻¹' P) = g₁ x + g₀ (circleSqrtTwoRot x) := by
    let S₁ : Set ℕ := {j | j + 1 < skyscraperRoof x ∧ (x, j + 1) ∈ B}
    let S₀ : Set ℕ := {j | j = skyscraperRoof x - 1 ∧ (circleSqrtTwoRot x, 0) ∈ B}
    have hsplit : Prod.mk x ⁻¹' P = S₁ ∪ S₀ := by
      ext j; simp only [mem_preimage, hP_mem, S₁, S₀, mem_union, mem_ofPred_eq]
      by_cases hlt : j + 1 < skyscraperRoof x
      · simp [hlt, Nat.lt_of_succ_lt hlt, show j ≠ skyscraperRoof x - 1 by omega]
      · have hpos := skyscraperRoof_pos x
        simp [hlt, show j < skyscraperRoof x ↔ j = skyscraperRoof x - 1 by omega]
    have hdisj : Disjoint S₁ S₀ := disjoint_left.mpr fun _ hj1 hj0 ↦ by
      have := hj1.1; have := hj0.1; omega
    rw [hsplit, measure_union hdisj MeasurableSet.of_discrete]
    congr 1
    · have himg : (· + 1) '' S₁ = {k : ℕ | k ≠ 0 ∧ (x, k) ∈ B} := by
        ext k; simp only [S₁, mem_image, mem_ofPred_eq]
        refine ⟨by rintro ⟨j, ⟨_, hjB⟩, rfl⟩; exact ⟨Nat.succ_ne_zero j, hjB⟩, fun ⟨hk0, hkB⟩ ↦ ?_⟩
        have hk_lt : k < skyscraperRoof x := hB_sub hkB
        exact ⟨k - 1, ⟨by omega, by rwa [Nat.sub_add_cancel (Nat.pos_of_ne_zero hk0)]⟩,
          Nat.sub_add_cancel (Nat.pos_of_ne_zero hk0)⟩
      dsimp only [g₁]; rw [← himg, Measure.count_injective_image (fun _ _ h ↦ Nat.succ.inj h)]
    · by_cases hrotB : (circleSqrtTwoRot x, 0) ∈ B
      · have hS₀_eq : S₀ = {skyscraperRoof x - 1} := by
          ext j; simp only [S₀, mem_ofPred_eq, mem_singleton_iff, hrotB, and_true]
        have h0_eq : {k : ℕ | k = 0 ∧ (circleSqrtTwoRot x, k) ∈ B} = {0} := by
          ext k; exact ⟨by rintro ⟨rfl, _⟩; rfl, by rintro rfl; exact ⟨rfl, hrotB⟩⟩
        dsimp only [g₀]; rw [hS₀_eq, h0_eq, Measure.count_singleton, Measure.count_singleton]
      · have hS₀_empty : S₀ = ∅ := by
          ext j; simp only [S₀, mem_ofPred_eq, mem_empty_iff_false, hrotB, and_false]
        have h0_empty : {k : ℕ | k = 0 ∧ (circleSqrtTwoRot x, k) ∈ B} = ∅ := by
          ext k; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
          rintro rfl; exact hrotB
        dsimp only [g₀]; rw [hS₀_empty, h0_empty, measure_empty]
  have hB_slice (x : UnitAddCircle) : Measure.count (Prod.mk x ⁻¹' B) = g₁ x + g₀ x := by
    have hunion : Prod.mk x ⁻¹' B =
        {k : ℕ | k ≠ 0 ∧ (x, k) ∈ B} ∪ {k : ℕ | k = 0 ∧ (x, k) ∈ B} := by
      ext k; by_cases hk : k = 0 <;> simp [hk]
    have hdisj : Disjoint {k : ℕ | k ≠ 0 ∧ (x, k) ∈ B} {k : ℕ | k = 0 ∧ (x, k) ∈ B} :=
      disjoint_left.mpr fun _ h1 h2 ↦ h1.1 h2.1
    rw [hunion, measure_union hdisj MeasurableSet.of_discrete]
  simp_rw [hP_slice, hB_slice]
  rw [lintegral_add_left hg₁_meas, measurePreserving_circleSqrtTwoRot.lintegral_comp hg₀_meas,
    lintegral_add_left hg₁_meas]

/-- `skyscraperMap` is ergodic with respect to
`skyscraperMeasure`. -/
theorem ergodic_skyscraperMap : Ergodic skyscraperMap skyscraperMeasure := by
  have hemb := MeasurableEmbedding.subtype_coe measurableSet_skyscraperSet
  refine Ergodic.of_preimage_eq measurePreserving_skyscraperMap fun E hEm hE_inv ↦ ?_
  rw [eventuallyEmptyOrUniv_iff']
  let baseEmbed : UnitAddCircle → SkyscraperSpace := fun x ↦ ⟨(x, 0), skyscraperRoof_pos x⟩
  have hbase_meas : Measurable baseEmbed := (measurable_id.prodMk measurable_const).subtype_mk
  let B : Set UnitAddCircle := baseEmbed ⁻¹' E
  have hBm : MeasurableSet B := hbase_meas hEm
  have hcol : ∀ (x : UnitAddCircle) (j : ℕ) (hj : j < skyscraperRoof x),
      (⟨(x, j), hj⟩ : SkyscraperSpace) ∈ E ↔ x ∈ B := by
    intro x j; induction j with
    | zero => intro _; rfl
    | succ j ih =>
        intro hj1
        have hj : j < skyscraperRoof x := Nat.lt_of_succ_lt hj1
        have hstep : skyscraperMap ⟨(x, j), hj⟩ = ⟨(x, j + 1), hj1⟩ := skyscraperMap_of_lt hj1
        have hmem : skyscraperMap ⟨(x, j), hj⟩ ∈ E ↔ (⟨(x, j), hj⟩ : SkyscraperSpace) ∈ E :=
          Set.ext_iff.mp hE_inv ⟨(x, j), hj⟩
        rw [← hstep, hmem, ih hj]
  have hB_inv : circleSqrtTwoRot ⁻¹' B = B := by
    ext x
    have htop_lt : skyscraperRoof x - 1 < skyscraperRoof x :=
      Nat.sub_lt (skyscraperRoof_pos x) zero_lt_one
    let p_top : SkyscraperSpace := ⟨(x, skyscraperRoof x - 1), htop_lt⟩
    have hnot : ¬ (p_top.1.2 + 1 < skyscraperRoof p_top.1.1) := by
      dsimp [p_top]; have hpos := skyscraperRoof_pos x; omega
    have htop_map : skyscraperMap p_top = baseEmbed (circleSqrtTwoRot x) :=
      skyscraperMap_of_not_lt hnot
    have hmem : skyscraperMap p_top ∈ E ↔ p_top ∈ E := Set.ext_iff.mp hE_inv p_top
    change baseEmbed (circleSqrtTwoRot x) ∈ E ↔ x ∈ B
    rw [← htop_map, hmem]
    exact hcol x _ htop_lt
  have hB_ae : circleSqrtTwoRot ⁻¹' B =ᵐ[volume] B :=
    Eventually.of_forall fun x ↦ Set.ext_iff.mp hB_inv x
  rcases ergodic_circleSqrtTwoRot.measure_self_or_compl_eq_zero hBm.nullMeasurableSet hB_ae with
    hB0 | hBc0
  · left
    rw [ae_eq_empty, skyscraperMeasure_def, hemb.comap_apply]
    refine measure_mono_null (t := B ×ˢ univ) ?_ (by rw [Measure.prod_prod, hB0, zero_mul])
    rintro _ ⟨⟨⟨x, j⟩, hj⟩, hpE, rfl⟩; exact ⟨(hcol x j hj).mp hpE, trivial⟩
  · right
    rw [ae_eq_univ, skyscraperMeasure_def, hemb.comap_apply]
    refine measure_mono_null (t := Bᶜ ×ˢ univ) ?_ (by rw [Measure.prod_prod, hBc0, zero_mul])
    rintro _ ⟨⟨⟨x, j⟩, hj⟩, hpEc, rfl⟩; exact ⟨mt (hcol x j hj).mpr hpEc, trivial⟩

/-- `skyscraperMap` is conservative with respect to
`skyscraperMeasure`. -/
theorem conservative_skyscraperMap : Conservative skyscraperMap skyscraperMeasure :=
  conservative_of_ergodic_of_standardBorel_noAtoms skyscraperMap ergodic_skyscraperMap

/-- Nonzero integrable zero-mean integer cocycle on `SkyscraperSpace`,
supported on
the base level $j = 0$ where it equals `circleBalancedZ`. -/
noncomputable def skyscraperBalancedZ (p : SkyscraperSpace) : ℤ :=
  if p.1.2 = 0 then circleBalancedZ p.1.1 else 0

/-- Definitional unfolding of `skyscraperBalancedZ`. -/
lemma skyscraperBalancedZ_def (p : SkyscraperSpace) :
    skyscraperBalancedZ p = if p.1.2 = 0 then circleBalancedZ p.1.1 else 0 := rfl

@[simp, grind =]
lemma skyscraperBalancedZ_mk_zero (x : UnitAddCircle) :
    skyscraperBalancedZ ⟨(x, 0), skyscraperRoof_pos x⟩ = circleBalancedZ x := rfl

@[simp, grind =]
lemma skyscraperBalancedZ_of_ne_zero {p : SkyscraperSpace} (hp : p.1.2 ≠ 0) :
    skyscraperBalancedZ p = 0 := by
  rw [skyscraperBalancedZ_def, ite_eq_right hp]

/-- `skyscraperBalancedZ` is nonzero at every base point $(x, 0)$. -/
theorem skyscraperBalancedZ_ne_zero_on_base (x : UnitAddCircle) :
    skyscraperBalancedZ ⟨(x, 0), skyscraperRoof_pos x⟩ ≠ 0 :=
  circleBalancedZ_ne_zero x

/-- Borel measurability of `skyscraperBalancedZ`. -/
theorem measurable_skyscraperBalancedZ : Measurable skyscraperBalancedZ :=
  Measurable.ite ((measurable_snd.comp measurable_subtype_coe) (measurableSet_singleton 0))
    (measurable_circleBalancedZ.comp (measurable_fst.comp measurable_subtype_coe))
    measurable_const
private lemma skyscraperAmbientCocycle_eq_mul (q : UnitAddCircle × ℕ) :
    (if q.2 = 0 then (circleBalancedZ q.1 : ℝ) else 0) =
      (circleBalancedZ q.1 : ℝ) * ({(0 : ℕ)} : Set ℕ).indicator (fun _ ↦ (1 : ℝ)) q.2 := by
  by_cases hq : q.2 = 0 <;> simp [hq]

/-- Real-valued integrability of `skyscraperBalancedZ` on
`(SkyscraperSpace, skyscraperMeasure)`. -/
theorem integrable_skyscraperBalancedZ :
    Integrable (fun p : SkyscraperSpace ↦ (skyscraperBalancedZ p : ℝ)) skyscraperMeasure := by
  have hemb := MeasurableEmbedding.subtype_coe measurableSet_skyscraperSet
  let G : UnitAddCircle × ℕ → ℝ := fun q ↦ if q.2 = 0 then (circleBalancedZ q.1 : ℝ) else 0
  have hG_eq : G = fun q : UnitAddCircle × ℕ ↦
      (circleBalancedZ q.1 : ℝ) * ({(0 : ℕ)} : Set ℕ).indicator (fun _ ↦ (1 : ℝ)) q.2 :=
    funext skyscraperAmbientCocycle_eq_mul
  have hind_int : Integrable (({(0 : ℕ)} : Set ℕ).indicator (fun _ ↦ (1 : ℝ))) Measure.count :=
    (integrable_indicator_iff (measurableSet_singleton 0)).mpr (by simp)
  have hG_int : Integrable G ((volume : Measure UnitAddCircle).prod Measure.count) :=
    hG_eq ▸ integrable_circleBalancedZ.mul_prod hind_int
  have hcomp : (fun p : SkyscraperSpace ↦ (skyscraperBalancedZ p : ℝ)) = G ∘ Subtype.val := by
    ext p; dsimp [G]; rw [skyscraperBalancedZ_def]; split_ifs <;> simp
  rw [hcomp, skyscraperMeasure_def, ← hemb.integrable_map_iff,
    map_comap_subtype_coe measurableSet_skyscraperSet]
  exact hG_int.integrableOn

/-- `skyscraperBalancedZ` has zero integral on `(SkyscraperSpace,
skyscraperMeasure)`.
-/
theorem integral_skyscraperBalancedZ :
    ∫ p : SkyscraperSpace, (skyscraperBalancedZ p : ℝ) ∂skyscraperMeasure = 0 := by
  let G : UnitAddCircle × ℕ → ℝ := fun q ↦ if q.2 = 0 then (circleBalancedZ q.1 : ℝ) else 0
  have hG_eq : G = fun q : UnitAddCircle × ℕ ↦
      (circleBalancedZ q.1 : ℝ) * ({(0 : ℕ)} : Set ℕ).indicator (fun _ ↦ (1 : ℝ)) q.2 :=
    funext skyscraperAmbientCocycle_eq_mul
  have hcomp : (fun p : SkyscraperSpace ↦ (skyscraperBalancedZ p : ℝ)) = fun p ↦ G p.1 := by
    ext p; dsimp [G]; rw [skyscraperBalancedZ_def]; split_ifs <;> simp
  have hcompl : ∀ q : UnitAddCircle × ℕ, q ∉ skyscraperSet → G q = 0 := fun q hq ↦ by
    have hq0 : q.2 ≠ 0 := fun h0 ↦
      hq (by rw [mem_skyscraperSet_iff, h0]; exact skyscraperRoof_pos q.1)
    simp [G, hq0]
  rw [hcomp, skyscraperMeasure_def, integral_subtype_comap measurableSet_skyscraperSet G,
    setIntegral_eq_integral_of_forall_compl_eq_zero hcompl, hG_eq]
  dsimp only
  rw [integral_prod_mul (fun x : UnitAddCircle ↦ (circleBalancedZ x : ℝ))
    (({(0 : ℕ)} : Set ℕ).indicator fun _ ↦ (1 : ℝ)), integral_circleBalancedZ, zero_mul]

/-- Concrete instantiation of the standard Borel atomless infinite Krygin–Atkinson theorem on the
genuinely infinite-measure space `(SkyscraperSpace, skyscraperMeasure)`
(`skyscraperMeasure univ = ⊤`). -/
theorem conservative_cylindricalCascade_skyscraper_standardBorel :
    Conservative (cylindricalCascade skyscraperMap skyscraperBalancedZ)
      (skyscraperMeasure.prod Measure.count) :=
  conservative_cylindricalCascade_of_standardBorel_noAtoms skyscraperMap ergodic_skyscraperMap
    measurable_skyscraperBalancedZ integrable_skyscraperBalancedZ integral_skyscraperBalancedZ

/-- Concrete instantiation of the conservative $\sigma$-finite infinite Krygin–Atkinson theorem on
`(SkyscraperSpace, skyscraperMeasure)`. -/
theorem conservative_cylindricalCascade_skyscraper_sigmaFinite :
    Conservative (cylindricalCascade skyscraperMap skyscraperBalancedZ)
      (skyscraperMeasure.prod Measure.count) :=
  conservative_cylindricalCascade_of_sigmaFinite_conservative skyscraperMap ergodic_skyscraperMap
    conservative_skyscraperMap measurable_skyscraperBalancedZ integrable_skyscraperBalancedZ
    integral_skyscraperBalancedZ

/-- Concrete zero-sum Birkhoff recurrence for the infinite-measure Kakutani skyscraper: for every
measurable set $B \subseteq \mathrm{SkyscraperSpace}$ and `skyscraperMeasure`-almost every
$p \in B$, the orbit returns to $B$ with vanishing Birkhoff sum of `skyscraperBalancedZ` at
infinitely many positive times $n \ge 1$. -/
theorem ae_infinite_birkhoffSum_skyscraperBalancedZ_eq_zero {B : Set SkyscraperSpace}
    (hB : MeasurableSet B) :
    ∀ᵐ p ∂skyscraperMeasure, p ∈ B →
      {n : ℕ | 1 ≤ n ∧ skyscraperMap^[n] p ∈ B ∧
        birkhoffSum skyscraperMap skyscraperBalancedZ n p = 0}.Infinite :=
  ae_infinite_birkhoffSum_eq_zero_of_sigmaFinite_conservative skyscraperMap ergodic_skyscraperMap
    conservative_skyscraperMap measurable_skyscraperBalancedZ integrable_skyscraperBalancedZ
    integral_skyscraperBalancedZ hB
end InfiniteSkyscraperWitness
end Papers.arxiv_2411_13486

end
