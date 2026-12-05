module

public import Papers.arxiv_2407_00354.Defs

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Papers.arxiv_2407_00354.Asymptotics
import Papers.arxiv_2407_00354.Lyapunov

/-!
# Joint Non-Vacuity Witnesses and Source Discrepancy Disproofs (`arXiv:2407.00354`)

Constructs genuine intended-domain joint non-vacuity witnesses and compiling 4-point errata
counterexamples for Shen Bian and Jiale Bu, *On selection dynamics for a nonlocal
phenotype-structured model* (`main.tex`, `arXiv:2407.00354`).

## Main declarations

- **Concrete benchmark rate and initial-data profiles**:
  - `Papers.arxiv_2407_00354.stdBirth`, `Papers.arxiv_2407_00354.stdDeath`,
    `Papers.arxiv_2407_00354.unboundedDeath`, `Papers.arxiv_2407_00354.interiorPeakInit`,
    `Papers.arxiv_2407_00354.boundaryPeakInit`, `Papers.arxiv_2407_00354.unboundedInit`,
    `Papers.arxiv_2407_00354.spikeInit`, `Papers.arxiv_2407_00354.scaledInteriorInit`,
    `Papers.arxiv_2407_00354.boundaryTieBirth`.
- **Joint intended-domain non-vacuity witnesses** (every hypothesis of `\label{th1}`,
  `\label{0519}`, `\label{05191}`, and `\label{th2}` holds simultaneously on genuine PDE
  solutions):
  - `Papers.arxiv_2407_00354.witness_interior_peak`: interior peak `0 ∈ Ioo (-1) 1`.
  - `Papers.arxiv_2407_00354.witness_boundary_peak`: boundary peak `0 ∈ frontier (Ioo 0 1)` with
    `Ω ∩ B(0, δ)` mass saturation, everywhere pointwise extinction, and infinite-time blowup.
  - `Papers.arxiv_2407_00354.witness_unbounded_support`: `supp = univ`, non-trivially verifying
    `\label{assume5}` tail decay on `|x| ≥ 2`.
- **Compiling source counterexamples**:
  - `erratum_measure_zero_spike`: `\label{th1}` + `\label{assume3}` literally
    on `{0 < u₀}` fails when a measure-zero spike raises the pointwise maximum above the
    essential maximum on `(densityMeasure u₀).support`.
  - `erratum_boundary_tie_continuous_open`: `\label{th1}` + `\label{assume3}`
    fails even for continuous compactly supported `u₀` with open bounded `Ω = (0, 1)` when a
    boundary point `0 ∈ ∂Ω` ties the interior maximum and is locally flatter (`1024 x^4` vs
    `|x - 1/2|`), driving mass out of `(1/4, 3/4)` along arbitrarily large times.
  - `Papers.arxiv_2407_00354.erratum_remark_th2_open_boundary_empty`: Remark `\label{th2}`'s literal
    condition `x̄ ∈ Ω ∧ x̄ ∈ frontier Ω` is empty for every open `Ω : Set ℝ`.
  - `Papers.arxiv_2407_00354.erratum_negative_barRho_false`,
    `Papers.arxiv_2407_00354.erratum_negative_rM_false`,
    `Papers.arxiv_2407_00354.erratum_negative_rm_false`: negative quadratic roots of
    `r * (1 + r) = c` violate `\label{0519}` and `\label{05191}`.
  - `Papers.arxiv_2407_00354.erratum_step6_not_uniform_convergence`: Step 6's claim that `u(·, t)`
    converges uniformly fails even on `ℝ \ {x̄}` (hence on `ℝ`) for Dirac-concentrating solutions.

## Source correspondence

- `main.tex`: Section 2 (`\label{assume1}`–`\label{assume5}`,
  `\label{assume0}`, `\label{0519}`, `\label{th1}`, `\label{05191}`, Step 6 lines 340–343,
  Remark `\label{th2}` line 348), plus Abstract (line 120) and Item (iii) (line 142).
- `README.md#formalization-notes`.
-/

@[expose] public section

open BoundedContinuousFunction Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2407_00354

/-! ### 1. Concrete Benchmark Profiles and Shared Helpers -/

section ConcreteProfiles

/-- Standard smooth bounded birth rate `x ↦ 2 + 1 / (1 + x ^ 2)` with unique peak `3` at `0`. -/
noncomputable def stdBirth (x : ℝ) : ℝ :=
  2 + 1 / (1 + x ^ 2)

/-- Defining equation for `NonlocalSelection.stdBirth`. -/
theorem stdBirth_def (x : ℝ) : stdBirth x = 2 + 1 / (1 + x ^ 2) := rfl

/-- Standard unit constant death rate `x ↦ 1`. -/
def stdDeath : ℝ → ℝ := fun _ ↦ 1

/-- Defining equation for `NonlocalSelection.stdDeath`. -/
theorem stdDeath_def (x : ℝ) : stdDeath x = 1 := rfl

/-- Death rate `x ↦ 2 - 1 / (1 + x ^ 2)` attaining its strict global minimum `1` at `0`. -/
noncomputable def unboundedDeath (x : ℝ) : ℝ :=
  2 - 1 / (1 + x ^ 2)

/-- Defining equation for `NonlocalSelection.unboundedDeath`. -/
theorem unboundedDeath_def (x : ℝ) : unboundedDeath x = 2 - 1 / (1 + x ^ 2) := rfl

/-- Continuous compactly supported initial density `x ↦ max 0 ((1 + x) * (1 - x))` on `(-1, 1)`. -/
def interiorPeakInit (x : ℝ) : ℝ :=
  max 0 ((1 + x) * (1 - x))

/-- Defining equation for `NonlocalSelection.interiorPeakInit`. -/
theorem interiorPeakInit_def (x : ℝ) :
    interiorPeakInit x = max 0 ((1 + x) * (1 - x)) := rfl

/-- Continuous initial density `x ↦ max 0 (x * (1 - x))` positive on `(0, 1)`. -/
def boundaryPeakInit (x : ℝ) : ℝ :=
  max 0 (x * (1 - x))

/-- Defining equation for `NonlocalSelection.boundaryPeakInit`. -/
theorem boundaryPeakInit_def (x : ℝ) : boundaryPeakInit x = max 0 (x * (1 - x)) := rfl

/-- Globally positive integrable initial density `x ↦ 1 / (1 + x ^ 2)`. -/
noncomputable def unboundedInit (x : ℝ) : ℝ :=
  1 / (1 + x ^ 2)

/-- Defining equation for `NonlocalSelection.unboundedInit`. -/
theorem unboundedInit_def (x : ℝ) : unboundedInit x = 1 / (1 + x ^ 2) := rfl

/-- Measure-zero spike perturbation equal to `1` on `{0} ∪ (1, 2)` and `0` elsewhere. -/
noncomputable def spikeInit (x : ℝ) : ℝ :=
  if x = 0 ∨ x ∈ Ioo (1 : ℝ) 2 then 1 else 0

/-- Defining equation for `NonlocalSelection.spikeInit`. -/
theorem spikeInit_def (x : ℝ) :
    spikeInit x = if x = 0 ∨ x ∈ Ioo (1 : ℝ) 2 then 1 else 0 := rfl

/-- Scaled density `(1 / 100) * interiorPeakInit x` having initial mass `< posQuadRoot (1 / 2)`. -/
noncomputable def scaledInteriorInit (x : ℝ) : ℝ :=
  (1 / 100 : ℝ) * interiorPeakInit x

/-- Defining equation for `NonlocalSelection.scaledInteriorInit`. -/
theorem scaledInteriorInit_def (x : ℝ) :
    scaledInteriorInit x = (1 / 100 : ℝ) * interiorPeakInit x := rfl

/-- Continuous birth rate tying `3` at `0` (quartically flat) and `1/2` (linearly peaked). -/
noncomputable def boundaryTieBirth (x : ℝ) : ℝ :=
  max 2 (max (3 - 1024 * x ^ 4) (3 - |x - 1 / 2|))

/-- Defining equation for `NonlocalSelection.boundaryTieBirth`. -/
theorem boundaryTieBirth_def (x : ℝ) :
    boundaryTieBirth x = max 2 (max (3 - 1024 * x ^ 4) (3 - |x - 1 / 2|)) := rfl

private lemma integrable_of_continuous_Icc {f : ℝ → ℝ} {a b : ℝ}
    (hcont : Continuous f) (hsupp : ∀ x, f x ≠ 0 → x ∈ Icc a b) :
    Integrable f volume := by
  have hcomp : HasCompactSupport f :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc fun x hx ↦
      hsupp x (Function.mem_support.mp hx)
  exact hcont.integrable_of_hasCompactSupport hcomp

private lemma stdBirth_props :
    Continuous stdBirth ∧ (∀ x, (1 : ℝ) < stdBirth x) ∧ (∀ x, stdBirth x < 4) ∧
      (∀ x, stdBirth x ≤ 3) ∧ (∀ x, x ≠ 0 → stdBirth x < 3) := by
  have hcont : Continuous stdBirth := by
    have heq : stdBirth = fun x ↦ 2 + 1 / (1 + x ^ 2) := funext stdBirth_def
    rw [heq]
    exact continuous_const.add
      (continuous_const.div (continuous_const.add (continuous_pow 2)) fun x ↦ by positivity)
  refine ⟨hcont, fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_, fun x hx ↦ ?_⟩
  · rw [stdBirth_def]
    have hpos : 0 < 1 / (1 + x ^ 2) := by positivity
    linarith
  · rw [stdBirth_def]
    have hge1 : 1 ≤ 1 + x ^ 2 := by nlinarith [sq_nonneg x]
    have hle1 : 1 / (1 + x ^ 2) ≤ 1 := div_le_one_of_le₀ hge1 (by linarith)
    linarith
  · rw [stdBirth_def]
    have hge1 : 1 ≤ 1 + x ^ 2 := by nlinarith [sq_nonneg x]
    have hle1 : 1 / (1 + x ^ 2) ≤ 1 := div_le_one_of_le₀ hge1 (by linarith)
    linarith
  · rw [stdBirth_def]
    have hgt1 : 1 < 1 + x ^ 2 := by nlinarith [sq_pos_of_ne_zero hx]
    have hlt1 : 1 / (1 + x ^ 2) < 1 := (div_lt_one (by linarith)).mpr hgt1
    linarith

private lemma stdDeath_props :
    Continuous stdDeath ∧ (∀ x, (1 / 2 : ℝ) < stdDeath x) ∧ (∀ x, stdDeath x < 2) := by
  have hcont : Continuous stdDeath := by
    have heq : stdDeath = fun _ ↦ 1 := funext stdDeath_def
    rw [heq]; exact continuous_const
  exact ⟨hcont, fun x ↦ by rw [stdDeath_def]; norm_num, fun x ↦ by rw [stdDeath_def]; norm_num⟩

private lemma interiorPeakInit_props :
    Continuous interiorPeakInit ∧ (∀ x, 0 ≤ interiorPeakInit x) ∧
      Integrable interiorPeakInit volume ∧
      {x : ℝ | 0 < interiorPeakInit x} = Ioo (-1) 1 ∧
      0 < ∫ x, interiorPeakInit x := by
  have hcont : Continuous interiorPeakInit := by
    have heq : interiorPeakInit = fun x ↦ max 0 ((1 + x) * (1 - x)) :=
      funext interiorPeakInit_def
    rw [heq]
    exact continuous_const.max ((continuous_const.add continuous_id).mul
      (continuous_const.sub continuous_id))
  have hnn : ∀ x, 0 ≤ interiorPeakInit x := fun x ↦ by
    rw [interiorPeakInit_def]; exact le_max_left _ _
  have hpos_set : {x : ℝ | 0 < interiorPeakInit x} = Ioo (-1) 1 := by
    ext x
    simp only [mem_ofPred_eq, interiorPeakInit_def, lt_max_iff, lt_self_iff_false, false_or,
      mem_Ioo]
    constructor
    · intro h
      exact ⟨by by_contra hle; nlinarith, by by_contra hle; nlinarith⟩
    · rintro ⟨h1, h2⟩
      exact mul_pos (by linarith) (by linarith)
  have hint : Integrable interiorPeakInit volume :=
    integrable_of_continuous_Icc hcont fun x hne ↦ by
      have hpos : 0 < interiorPeakInit x := lt_of_le_of_ne (hnn x) hne.symm
      have hx : x ∈ Ioo (-1) 1 := hpos_set ▸ hpos
      exact ⟨hx.1.le, hx.2.le⟩
  have hsupp_eq : (densityMeasure interiorPeakInit).support = Icc (-1) 1 := by
    rw [support_densityMeasure_eq_closure hint.aemeasurable (hpos_set ▸ isOpen_Ioo), hpos_set,
      closure_Ioo (by norm_num)]
  have hint_pos : 0 < ∫ x, interiorPeakInit x := by
    have h := setIntegral_pos_of_mem_support_densityMeasure hnn hint
      (hsupp_eq ▸ ⟨by norm_num, by norm_num⟩ : (0 : ℝ) ∈ (densityMeasure interiorPeakInit).support)
      isOpen_univ (mem_univ 0)
    rwa [setIntegral_univ] at h
  exact ⟨hcont, hnn, hint, hpos_set, hint_pos⟩

private lemma boundaryPeakInit_props :
    Continuous boundaryPeakInit ∧ (∀ x, 0 ≤ boundaryPeakInit x) ∧
      Integrable boundaryPeakInit volume ∧
      {x : ℝ | 0 < boundaryPeakInit x} = Ioo 0 1 ∧
      0 < ∫ x, boundaryPeakInit x := by
  have hcont : Continuous boundaryPeakInit := by
    have heq : boundaryPeakInit = fun x ↦ max 0 (x * (1 - x)) :=
      funext boundaryPeakInit_def
    rw [heq]
    exact continuous_const.max (continuous_id.mul (continuous_const.sub continuous_id))
  have hnn : ∀ x, 0 ≤ boundaryPeakInit x := fun x ↦ by
    rw [boundaryPeakInit_def]; exact le_max_left _ _
  have hpos_set : {x : ℝ | 0 < boundaryPeakInit x} = Ioo 0 1 := by
    ext x
    simp only [mem_ofPred_eq, boundaryPeakInit_def, lt_max_iff, lt_self_iff_false, false_or,
      mem_Ioo]
    constructor
    · intro h
      by_cases h0 : 0 < x
      · refine ⟨h0, ?_⟩
        by_contra h1
        have hle : x * (1 - x) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h0.le (by linarith)
        linarith
      · have h1 : 0 ≤ 1 - x := by linarith
        have hle : x * (1 - x) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp h0) h1
        linarith
    · rintro ⟨h1, h2⟩
      exact mul_pos h1 (by linarith)
  have hint : Integrable boundaryPeakInit volume :=
    integrable_of_continuous_Icc hcont fun x hne ↦ by
      have hpos : 0 < boundaryPeakInit x := lt_of_le_of_ne (hnn x) hne.symm
      have hx : x ∈ Ioo 0 1 := hpos_set ▸ hpos
      exact ⟨hx.1.le, hx.2.le⟩
  have hsupp_eq : (densityMeasure boundaryPeakInit).support = Icc 0 1 := by
    rw [support_densityMeasure_eq_closure hint.aemeasurable (hpos_set ▸ isOpen_Ioo), hpos_set,
      closure_Ioo zero_ne_one]
  have hint_pos : 0 < ∫ x, boundaryPeakInit x := by
    have h := setIntegral_pos_of_mem_support_densityMeasure hnn hint
      (hsupp_eq ▸ ⟨by norm_num, by norm_num⟩ :
        (1 / 2 : ℝ) ∈ (densityMeasure boundaryPeakInit).support)
      isOpen_univ (mem_univ (1 / 2 : ℝ))
    rwa [setIntegral_univ] at h
  exact ⟨hcont, hnn, hint, hpos_set, hint_pos⟩

private lemma quad_root_neg_mul {c : ℝ} (hc : 0 ≤ c) :
    let r := (-1 - Real.sqrt (1 + 4 * c)) / 2
    r < 0 ∧ r * (1 + r) = c := by
  intro r
  have hsqrt_ge : 1 ≤ Real.sqrt (1 + 4 * c) := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (by linarith : (1 : ℝ) ≤ 1 + 4 * c)
  have hsq : Real.sqrt (1 + 4 * c) ^ 2 = 1 + 4 * c := Real.sq_sqrt (by linarith)
  refine ⟨by dsimp [r]; linarith, by dsimp [r]; nlinarith⟩

private lemma sq_mul_exp_neg_le {k : ℝ} (hk : 1 ≤ k) :
    k ^ 2 * Real.exp (-k) ≤ 256 / k ^ 2 := by
  have hk_pos : 0 < k := by linarith
  have hadd : k / 4 ≤ Real.exp (k / 4) := by linarith [Real.add_one_le_exp (k / 4)]
  have hpow : (k / 4) ^ 4 ≤ (Real.exp (k / 4)) ^ 4 :=
    pow_le_pow_left₀ (by positivity) hadd 4
  have hexp_eq : (Real.exp (k / 4)) ^ 4 = Real.exp k := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [hexp_eq] at hpow
  have hlb : k ^ 4 / 256 ≤ Real.exp k := by linarith [hpow]
  have hexp_inv : Real.exp (-k) ≤ 256 / k ^ 4 := by
    rw [Real.exp_neg, ← one_div]
    calc 1 / Real.exp k ≤ 1 / (k ^ 4 / 256) :=
          one_div_le_one_div_of_le (by positivity) hlb
      _ = 256 / k ^ 4 := by ring
  calc k ^ 2 * Real.exp (-k) ≤ k ^ 2 * (256 / k ^ 4) :=
        mul_le_mul_of_nonneg_left hexp_inv (sq_nonneg k)
    _ = 256 / k ^ 2 := by field_simp [hk_pos.ne']

private lemma stdBirth_div_stdDeath_lt (x : ℝ) (hne : x ≠ 0) :
    stdBirth x / stdDeath x < stdBirth 0 / stdDeath 0 := by
  obtain ⟨_, _, _, _, hb_lt3⟩ := stdBirth_props
  rw [stdDeath_def x, stdDeath_def 0, div_one, div_one]
  calc stdBirth x < 3 := hb_lt3 x hne
    _ = stdBirth 0 := by norm_num [stdBirth_def]

end ConcreteProfiles

/-! ### 2. Joint Intended-Domain Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- **Joint intended-domain witness 1 (interior peak, bounded open domain)**: concrete PDE
solution for `stdBirth`, `stdDeath`, and `interiorPeakInit` verifying all hypotheses and
conclusions of `\label{assume1}`–`\label{assume5}`, `\label{assume0}`, `\label{0519}`,
`\label{th1}`, and `\label{05191}` on `Ω = Ioo (-1) 1` with unique peak `0 ∈ Ω`. -/
theorem witness_interior_peak :
    ∃ (u : ℝ → ℝ → ℝ) (hu : IsSelectionSolution stdBirth stdDeath 1 interiorPeakInit u),
      (∀ v : ℝ → ℝ → ℝ, IsSelectionSolution stdBirth stdDeath 1 interiorPeakInit v →
        ∀ t ≥ 0, ∀ x, v t x = u t x) ∧
      {x : ℝ | 0 < interiorPeakInit x} = Ioo (-1) 1 ∧
      (densityMeasure interiorPeakInit).support = Icc (-1) 1 ∧
      (0 : ℝ) ∈ {x : ℝ | 0 < interiorPeakInit x} ∧
      0 < totalMass u 0 ∧
      (∀ t ≥ 0, min (posQuadRoot (1 / 2)) (totalMass u 0) ≤ totalMass u t ∧
        totalMass u t ≤ max (posQuadRoot 8) (totalMass u 0)) ∧
      Tendsto (totalMass u) atTop (𝓝 (posQuadRoot 3)) ∧
      Tendsto (solFiniteMeasure hu) atTop (𝓝 (scaledDiracFiniteMeasure (posQuadRoot 3) 0)) ∧
      ∀ x, x ≠ 0 → Tendsto (fun t ↦ u t x) atTop (𝓝 0) := by
  obtain ⟨hb_cont, hb_lo, hb_hi, _, _⟩ := stdBirth_props
  obtain ⟨hd_cont, hd_lo, hd_hi⟩ := stdDeath_props
  obtain ⟨_, hu0_nn, hu0_int, hpos_set, hint_pos⟩ := interiorPeakInit_props
  obtain ⟨u, hu, huniq⟩ := existsUnique_selectionSolution_of_assume1 hb_cont hd_cont
    zero_lt_one hb_lo hb_hi (by norm_num : (0 : ℝ) < 1 / 2) hd_lo hd_hi hu0_nn hu0_int
  have hsupp_eq : (densityMeasure interiorPeakInit).support = Icc (-1) 1 := by
    rw [support_densityMeasure_eq_closure hu0_int.aemeasurable (hpos_set ▸ isOpen_Ioo), hpos_set,
      closure_Ioo (by norm_num)]
  have hρ0 : 0 < totalMass u 0 := by
    have heq : totalMass u 0 = ∫ x, interiorPeakInit x := by
      rw [totalMass_def]
      exact integral_congr_ae (Eventually.of_forall hu.initial)
    linarith
  have h_max : ∀ x ∈ closure {x : ℝ | 0 < interiorPeakInit x}, x ≠ 0 →
      stdBirth x / stdDeath x < stdBirth 0 / stdDeath 0 :=
    fun x _ hne ↦ stdBirth_div_stdDeath_lt x hne
  have h_tail : ¬ Bornology.IsBounded {x : ℝ | 0 < interiorPeakInit x} →
      ∃ R > 0, ∃ δ > 0, ∃ α < 0,
        ∀ r ∈ Ioo (posQuadRoot 3 - δ) (posQuadRoot 3 + δ), ∀ x, R ≤ |x| →
          fitness stdBirth stdDeath 1 x r ≤ α := fun h_unbdd ↦
    False.elim (h_unbdd (hpos_set ▸ (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).isBounded.subset
      Ioo_subset_Icc_self))
  have h_rho : posQuadRoot 3 * (1 + posQuadRoot 3) = stdBirth 0 / stdDeath 0 := by
    rw [posQuadRoot_mul_one_add (by norm_num), stdBirth_def, stdDeath_def]; norm_num
  obtain ⟨h_bnd, hρ_tend, hweak, hpt⟩ := asymptoticBehaviour_of_open_pos_closure hu hb_cont hd_cont
    zero_lt_one hb_lo hb_hi (by norm_num : (0 : ℝ) < 1 / 2) hd_lo hd_hi
    (posQuadRoot_pos (by norm_num : (0 : ℝ) < 1 / 2)) (posQuadRoot_mul_one_add (by norm_num))
    (posQuadRoot_pos (by norm_num : (0 : ℝ) < 8))
    ((posQuadRoot_mul_one_add (c := 8) (by norm_num)).trans (by norm_num))
    hρ0 (hpos_set ▸ isOpen_Ioo) (by rw [hpos_set, closure_Ioo (by norm_num)]; norm_num)
    h_max (posQuadRoot_pos (by norm_num : (0 : ℝ) < 3)) h_rho h_tail
  exact ⟨u, hu, huniq, hpos_set, hsupp_eq, by rw [hpos_set]; norm_num, hρ0, h_bnd,
    hρ_tend, hweak, hpt⟩

/-- **Joint intended-domain witness 2 (boundary peak, `\label{th2}` & infinite-time blowup)**:
concrete PDE solution for `stdBirth`, `stdDeath`, and `boundaryPeakInit` (`Ω = Ioo 0 1`) with
unique peak `0 ∈ frontier Ω` satisfying all hypotheses of `boundary_concentration` and
`boundary_blowup`, including `Ω ∩ B(0, δ)` mass saturation, everywhere pointwise extinction,
infinite-time blowup near `0`, and failure of uniform convergence. -/
theorem witness_boundary_peak :
    ∃ (u : ℝ → ℝ → ℝ) (hu : IsSelectionSolution stdBirth stdDeath 1 boundaryPeakInit u),
      {x : ℝ | 0 < boundaryPeakInit x} = Ioo 0 1 ∧
      (0 : ℝ) ∈ frontier {x : ℝ | 0 < boundaryPeakInit x} ∧
      Tendsto (totalMass u) atTop (𝓝 (posQuadRoot 3)) ∧
      Tendsto (solFiniteMeasure hu) atTop (𝓝 (scaledDiracFiniteMeasure (posQuadRoot 3) 0)) ∧
      (∀ δ > 0, Tendsto (fun t ↦ ∫ x in Ioo 0 1 ∩ Metric.ball 0 δ, u t x)
        atTop (𝓝 (posQuadRoot 3))) ∧
      (∀ x : ℝ, Tendsto (fun t ↦ u t x) atTop (𝓝 0)) ∧
      (∀ δ > 0, ∀ M : ℝ, ∀ᶠ t in atTop,
        ∃ x ∈ Ioo (0 : ℝ) 1 ∩ Metric.ball 0 δ, M < u t x) ∧
      ∀ g : ℝ → ℝ, ¬ TendstoUniformlyOn (fun t x ↦ u t x) g atTop {x : ℝ | x ≠ 0} := by
  obtain ⟨hb_cont, hb_lo, hb_hi, _, _⟩ := stdBirth_props
  obtain ⟨hd_cont, hd_lo, hd_hi⟩ := stdDeath_props
  obtain ⟨_, hu0_nn, hu0_int, hpos_set, _⟩ := boundaryPeakInit_props
  obtain ⟨u, hu, _⟩ := existsUnique_selectionSolution_of_assume1 hb_cont hd_cont
    zero_lt_one hb_lo hb_hi (by norm_num : (0 : ℝ) < 1 / 2) hd_lo hd_hi hu0_nn hu0_int
  have hfront : (0 : ℝ) ∈ frontier {x : ℝ | 0 < boundaryPeakInit x} := by
    rw [hpos_set, frontier_Ioo zero_lt_one]
    exact Or.inl rfl
  have h_max : ∀ x ∈ closure {x : ℝ | 0 < boundaryPeakInit x}, x ≠ 0 →
      stdBirth x / stdDeath x < stdBirth 0 / stdDeath 0 :=
    fun x _ hne ↦ stdBirth_div_stdDeath_lt x hne
  have h_tail : ¬ Bornology.IsBounded {x : ℝ | 0 < boundaryPeakInit x} →
      ∃ R > 0, ∃ δ > 0, ∃ α < 0,
        ∀ r ∈ Ioo (posQuadRoot 3 - δ) (posQuadRoot 3 + δ), ∀ x, R ≤ |x| →
          fitness stdBirth stdDeath 1 x r ≤ α := fun h_unbdd ↦
    False.elim (h_unbdd (hpos_set ▸ (isCompact_Icc (a := (0 : ℝ)) (b := 1)).isBounded.subset
      Ioo_subset_Icc_self))
  have h_rho : posQuadRoot 3 * (1 + posQuadRoot 3) = stdBirth 0 / stdDeath 0 := by
    rw [posQuadRoot_mul_one_add (by norm_num), stdBirth_def, stdDeath_def]; norm_num
  obtain ⟨hρ_tend, hweak, hsat, _⟩ := boundary_concentration hu hb_cont hd_cont
    zero_lt_one hb_lo hb_hi (by norm_num : (0 : ℝ) < 1 / 2) hd_lo hd_hi
    (hpos_set ▸ isOpen_Ioo) hfront h_max (posQuadRoot_pos (by norm_num : (0 : ℝ) < 3)) h_rho h_tail
  obtain ⟨hpt_all, hblow, hnounif⟩ := boundary_blowup hu hb_cont hd_cont
    zero_lt_one hb_lo hb_hi (by norm_num : (0 : ℝ) < 1 / 2) hd_lo hd_hi
    (hpos_set ▸ isOpen_Ioo) hfront h_max (posQuadRoot_pos (by norm_num : (0 : ℝ) < 3)) h_rho h_tail
  exact ⟨u, hu, hpos_set, hfront, hρ_tend, hweak,
    fun δ hδ ↦ by simpa only [hpos_set] using hsat δ hδ, hpt_all,
    fun δ hδ M ↦ by simpa only [hpos_set] using hblow δ hδ M, hnounif⟩

/-- **Joint intended-domain witness 3 (unbounded support `supp = ℝ`, `\label{assume5}` active)**:
concrete PDE solution for `stdBirth`, `unboundedDeath`, and `unboundedInit` whose support is all
of `ℝ`, non-trivially verifying `\label{assume5}` (`R = 2, δ = 1/4, α = -1/2`) and proving all
conclusions of `\label{0519}`, `\label{th1}`, and `\label{05191}`. -/
theorem witness_unbounded_support :
    ∃ (u : ℝ → ℝ → ℝ) (hu : IsSelectionSolution stdBirth unboundedDeath 1 unboundedInit u),
      {x : ℝ | 0 < unboundedInit x} = univ ∧
      (densityMeasure unboundedInit).support = univ ∧
      ¬ Bornology.IsBounded (densityMeasure unboundedInit).support ∧
      (∃ R > 0, ∃ δ > 0, ∃ α < 0,
        ∀ r ∈ Ioo (posQuadRoot 3 - δ) (posQuadRoot 3 + δ), ∀ x, R ≤ |x| →
          fitness stdBirth unboundedDeath 1 x r ≤ α) ∧
      (∀ t ≥ 0, min (posQuadRoot (1 / 3)) (totalMass u 0) ≤ totalMass u t ∧
        totalMass u t ≤ max (posQuadRoot 8) (totalMass u 0)) ∧
      Tendsto (totalMass u) atTop (𝓝 (posQuadRoot 3)) ∧
      Tendsto (solFiniteMeasure hu) atTop (𝓝 (scaledDiracFiniteMeasure (posQuadRoot 3) 0)) ∧
      ∀ x, x ≠ 0 → Tendsto (fun t ↦ u t x) atTop (𝓝 0) := by
  obtain ⟨hb_cont, hb_lo, hb_hi, _, hb_lt3⟩ := stdBirth_props
  have hd_cont : Continuous unboundedDeath := by
    have heq : unboundedDeath = fun x ↦ 2 - 1 / (1 + x ^ 2) := funext unboundedDeath_def
    rw [heq]
    exact continuous_const.sub
      (continuous_const.div (continuous_const.add (continuous_pow 2)) fun x ↦ by positivity)
  have hd_lo : ∀ x, (1 / 2 : ℝ) < unboundedDeath x := fun x ↦ by
    rw [unboundedDeath_def]
    have hge1 : 1 ≤ 1 + x ^ 2 := by nlinarith [sq_nonneg x]
    have hle1 : 1 / (1 + x ^ 2) ≤ 1 := div_le_one_of_le₀ hge1 (by linarith)
    linarith
  have hd_hi : ∀ x, unboundedDeath x < 3 := fun x ↦ by
    rw [unboundedDeath_def]
    have hpos : 0 < 1 / (1 + x ^ 2) := by positivity
    linarith
  have hu0_nn : ∀ x, 0 ≤ unboundedInit x := fun x ↦ by
    rw [unboundedInit_def]; positivity
  have hu0_int : Integrable unboundedInit volume := by
    have heq : unboundedInit = fun x ↦ (1 + x ^ 2)⁻¹ := funext fun x ↦ by
      rw [unboundedInit_def, one_div]
    rw [heq]
    exact integrable_inv_one_add_sq
  have hpos_set : {x : ℝ | 0 < unboundedInit x} = univ := by
    ext x
    simp only [mem_ofPred_eq, unboundedInit_def, mem_univ, iff_true]
    positivity
  obtain ⟨u, hu, _⟩ := existsUnique_selectionSolution_of_assume1 hb_cont hd_cont
    zero_lt_one hb_lo hb_hi (by norm_num : (0 : ℝ) < 1 / 2) hd_lo hd_hi hu0_nn hu0_int
  have hsupp_eq : (densityMeasure unboundedInit).support = univ := by
    rw [support_densityMeasure_eq_closure hu0_int.aemeasurable (hpos_set ▸ isOpen_univ), hpos_set,
      closure_univ]
  have h_unbdd : ¬ Bornology.IsBounded (densityMeasure unboundedInit).support := by
    rw [hsupp_eq]
    intro h_bdd
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp h_bdd
    have hlt := hC (|C| + 1) (mem_univ _)
    rw [Real.norm_eq_abs] at hlt
    linarith [le_abs_self C, le_abs_self (|C| + 1)]
  have hρ0 : 0 < totalMass u 0 := by
    have heq : totalMass u 0 = ∫ x, (1 + x ^ 2)⁻¹ := by
      rw [totalMass_def]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      rw [hu.initial x, unboundedInit_def, one_div]
    rw [heq, integral_univ_inv_one_add_sq]
    exact Real.pi_pos
  have h_tail_wit : ∃ R > 0, ∃ δ > 0, ∃ α < 0,
      ∀ r ∈ Ioo (posQuadRoot 3 - δ) (posQuadRoot 3 + δ), ∀ x, R ≤ |x| →
        fitness stdBirth unboundedDeath 1 x r ≤ α := by
    refine ⟨2, by norm_num, 1 / 4, by norm_num, -1 / 2, by norm_num, fun r hr x hx ↦ ?_⟩
    have hsqrt : (18 / 5 : ℝ) < Real.sqrt 13 := Real.lt_sqrt_of_sq_lt (by norm_num)
    have hbar_lb : (13 / 10 : ℝ) < posQuadRoot 3 := by
      rw [posQuadRoot_def]
      have heq : (1 : ℝ) + 4 * 3 = 13 := by norm_num
      rw [heq]; linarith
    have hr_gt : (21 / 20 : ℝ) < r := by linarith [hr.1]
    have hx2 : 4 ≤ x ^ 2 := by
      have h := sq_abs x ▸ pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hx 2
      linarith
    have hinv_le : 1 / (1 + x ^ 2) ≤ 1 / 5 :=
      div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
    have hb_le : stdBirth x ≤ 11 / 5 := by rw [stdBirth_def]; linarith
    have hd_ge : 9 / 5 ≤ unboundedDeath x := by rw [unboundedDeath_def]; linarith
    have hdiv_le : stdBirth x / (1 + 1 * r) ≤ 11 / 10 := by
      have hden : (41 / 20 : ℝ) ≤ 1 + 1 * r := by linarith
      exact (div_le_div₀ (by norm_num) hb_le (by norm_num) hden).trans (by norm_num)
    have hmul_ge : (189 / 100 : ℝ) ≤ unboundedDeath x * r := by
      have hm := mul_le_mul hd_ge hr_gt.le (by norm_num) (by linarith)
      linarith
    rw [fitness_def]
    linarith
  have h_max : ∀ x ∈ closure {x : ℝ | 0 < unboundedInit x}, x ≠ 0 →
      stdBirth x / unboundedDeath x < stdBirth 0 / unboundedDeath 0 := by
    intro x _ hne
    have hbx : stdBirth x < 3 := hb_lt3 x hne
    have hdx : 1 < unboundedDeath x := by
      rw [unboundedDeath_def]
      have hgt1 : 1 < 1 + x ^ 2 := by nlinarith [sq_pos_of_ne_zero hne]
      have hlt1 : 1 / (1 + x ^ 2) < 1 := (div_lt_one (by linarith)).mpr hgt1
      linarith
    have hb0 : stdBirth 0 = 3 := by norm_num [stdBirth_def]
    have hd0 : unboundedDeath 0 = 1 := by norm_num [unboundedDeath_def]
    rw [hb0, hd0, div_one]
    exact (div_lt_iff₀ (zero_lt_one.trans hdx)).mpr (by nlinarith)
  have h_rho : posQuadRoot 3 * (1 + posQuadRoot 3) = stdBirth 0 / unboundedDeath 0 := by
    rw [posQuadRoot_mul_one_add (by norm_num), stdBirth_def, unboundedDeath_def]; norm_num
  obtain ⟨h_bnd, hρ_tend, hweak, hpt⟩ := asymptoticBehaviour_of_open_pos_closure hu hb_cont hd_cont
    zero_lt_one hb_lo hb_hi (by norm_num : (0 : ℝ) < 1 / 2) hd_lo hd_hi
    (posQuadRoot_pos (by norm_num : (0 : ℝ) < 1 / 3)) (posQuadRoot_mul_one_add (by norm_num))
    (posQuadRoot_pos (by norm_num : (0 : ℝ) < 8))
    ((posQuadRoot_mul_one_add (c := 8) (by norm_num)).trans (by norm_num))
    hρ0 (hpos_set ▸ isOpen_univ) (by rw [hpos_set]; simp) h_max
    (posQuadRoot_pos (by norm_num : (0 : ℝ) < 3)) h_rho (fun _ ↦ h_tail_wit)
  exact ⟨u, hu, hpos_set, hsupp_eq, h_unbdd, h_tail_wit, h_bnd, hρ_tend, hweak, hpt⟩

end NonVacuityWitnesses

/-! ### 3. Compiling Source Discrepancy Counterexamples -/

section ErrataDisproofs

/-- **Erratum 1a (Measure-zero spike falsifying literal `\label{assume3}` on `Ω = {0 < u₀}`)**
(`main.tex`, lines 169, 180–182, 198–215): with `stdBirth`, `stdDeath`, and `spikeInit` equal to
`1` on `{0} ∪ (1, 2)` and `0` elsewhere, all assumptions `\label{assume0}`, `\label{assume1}`,
`\label{assume2}`, `\label{assume5}` hold and `b / d` attains its unique strict maximum `3` on
`{0 < u₀}` at `x̄ = 0` (`barRho = posQuadRoot 3`), yet `totalMass u t → posQuadRoot (5 / 2) ≠
posQuadRoot 3` and `solFiniteMeasure hu t` fails to converge to `posQuadRoot 3 • δ₀`. -/
theorem erratum_measure_zero_spike :
    ∃ (u : ℝ → ℝ → ℝ) (hu : IsSelectionSolution stdBirth stdDeath 1 spikeInit u),
      (0 : ℝ) ∈ {x : ℝ | 0 < spikeInit x} ∧
      (∀ x ∈ {x : ℝ | 0 < spikeInit x}, x ≠ 0 →
        stdBirth x / stdDeath x < stdBirth 0 / stdDeath 0) ∧
      0 < totalMass u 0 ∧
      posQuadRoot 3 * (1 + posQuadRoot 3) = stdBirth 0 / stdDeath 0 ∧
      ¬ Tendsto (totalMass u) atTop (𝓝 (posQuadRoot 3)) ∧
      ¬ Tendsto (solFiniteMeasure hu) atTop (𝓝 (scaledDiracFiniteMeasure (posQuadRoot 3) 0)) := by
  obtain ⟨hb_cont, hb_lo, hb_hi, _, _⟩ := stdBirth_props
  obtain ⟨hd_cont, hd_lo, hd_hi⟩ := stdDeath_props
  have hu0_nn : ∀ x, 0 ≤ spikeInit x := fun x ↦ by
    rw [spikeInit_def]; split_ifs <;> norm_num
  have hind : spikeInit =ᵐ[volume] Set.indicator (Ioo (1 : ℝ) 2) (1 : ℝ → ℝ) := by
    have hne : {x : ℝ | spikeInit x ≠ Set.indicator (Ioo (1 : ℝ) 2) (1 : ℝ → ℝ) x} ⊆ {0} := by
      intro x hx
      simp only [mem_singleton_iff]
      by_contra h0
      apply hx
      rw [spikeInit_def]
      by_cases hx12 : x ∈ Ioo (1 : ℝ) 2
      · simp [h0, hx12]
      · simp [h0, hx12]
    exact ae_iff.mpr (measure_mono_null hne (measure_singleton 0))
  have hind_int : Integrable (Set.indicator (Ioo (1 : ℝ) 2) (1 : ℝ → ℝ)) volume :=
    (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)).integrable_indicator
      measurableSet_Ioo
  have hu0_int : Integrable spikeInit volume := hind_int.congr hind.symm
  obtain ⟨u, hu, _⟩ := existsUnique_selectionSolution_of_assume1 hb_cont hd_cont
    zero_lt_one hb_lo hb_hi (by norm_num : (0 : ℝ) < 1 / 2) hd_lo hd_hi hu0_nn hu0_int
  have h0_mem : (0 : ℝ) ∈ {x : ℝ | 0 < spikeInit x} := by
    simp only [mem_ofPred_eq, spikeInit_def]; simp
  have hmax_omega : ∀ x ∈ {x : ℝ | 0 < spikeInit x}, x ≠ 0 →
      stdBirth x / stdDeath x < stdBirth 0 / stdDeath 0 :=
    fun x _ hne ↦ stdBirth_div_stdDeath_lt x hne
  have hρ0 : 0 < totalMass u 0 := by
    have heq : totalMass u 0 = ∫ x, Set.indicator (Ioo (1 : ℝ) 2) (1 : ℝ → ℝ) x := by
      rw [totalMass_def]
      exact (integral_congr_ae (Eventually.of_forall hu.initial)).trans (integral_congr_ae hind)
    rw [heq, integral_indicator_one measurableSet_Ioo, measureReal_def, Real.volume_Ioo]
    norm_num
  have hsupp_eq : (densityMeasure spikeInit).support = Icc 1 2 := by
    have hdm_eq : densityMeasure spikeInit =
        densityMeasure (Set.indicator (Ioo (1 : ℝ) 2) (1 : ℝ → ℝ)) := by
      rw [densityMeasure_def, densityMeasure_def]
      exact withDensity_congr_ae (hind.mono fun x hx ↦ by dsimp only; rw [hx])
    have hopen_ind : {x : ℝ | 0 < Set.indicator (Ioo (1 : ℝ) 2) (1 : ℝ → ℝ) x} = Ioo 1 2 := by
      ext x
      simp only [mem_ofPred_eq, Set.indicator_apply, Pi.one_apply, mem_Ioo]
      split_ifs with h
      · simp [h]
      · simp [h]
    have hopen_isOpen : IsOpen {x : ℝ | 0 < Set.indicator (Ioo (1 : ℝ) 2) (1 : ℝ → ℝ) x} := by
      rw [hopen_ind]
      exact isOpen_Ioo
    rw [hdm_eq, support_densityMeasure_eq_closure hind_int.aemeasurable hopen_isOpen,
      hopen_ind, closure_Ioo (by norm_num)]
  have hmax_supp : ∀ x ∈ (densityMeasure spikeInit).support, x ≠ 1 →
      stdBirth x / stdDeath x < stdBirth 1 / stdDeath 1 := by
    intro x hx hne
    rw [hsupp_eq] at hx
    rw [stdDeath_def x, stdDeath_def 1, div_one, div_one, stdBirth_def, stdBirth_def]
    have hx_gt : 1 < x := lt_of_le_of_ne hx.1 hne.symm
    have hsq : (1 : ℝ) ^ 2 < x ^ 2 := by nlinarith
    have hden : 1 + (1 : ℝ) ^ 2 < 1 + x ^ 2 := by linarith
    linarith [div_lt_div_of_pos_left zero_lt_one (by norm_num : (0 : ℝ) < 1 + 1 ^ 2) hden]
  have h_rho_supp : posQuadRoot (5 / 2) * (1 + posQuadRoot (5 / 2)) =
      stdBirth 1 / stdDeath 1 := by
    rw [posQuadRoot_mul_one_add (by norm_num), stdBirth_def, stdDeath_def]; norm_num
  have h_rho_zero : posQuadRoot 3 * (1 + posQuadRoot 3) = stdBirth 0 / stdDeath 0 := by
    rw [posQuadRoot_mul_one_add (by norm_num), stdBirth_def, stdDeath_def]; norm_num
  have h_tail_supp : ¬ Bornology.IsBounded (densityMeasure spikeInit).support →
      ∃ R > 0, ∃ δ > 0, ∃ α < 0,
        ∀ r ∈ Ioo (posQuadRoot (5 / 2) - δ) (posQuadRoot (5 / 2) + δ), ∀ x, R ≤ |x| →
          fitness stdBirth stdDeath 1 x r ≤ α := fun h_unbdd ↦
    False.elim (h_unbdd (hsupp_eq ▸ isCompact_Icc.isBounded))
  obtain ⟨_, hρ_tend, hweak, _⟩ := asymptoticBehaviour hu hb_cont hd_cont
    zero_lt_one hb_lo hb_hi (by norm_num : (0 : ℝ) < 1 / 2) hd_lo hd_hi
    (posQuadRoot_pos (by norm_num : (0 : ℝ) < 1 / 2)) (posQuadRoot_mul_one_add (by norm_num))
    (posQuadRoot_pos (by norm_num : (0 : ℝ) < 8))
    ((posQuadRoot_mul_one_add (c := 8) (by norm_num)).trans (by norm_num))
    hρ0 (hsupp_eq ▸ ⟨le_rfl, by norm_num⟩) hmax_supp
    (posQuadRoot_pos (by norm_num : (0 : ℝ) < 5 / 2)) h_rho_supp h_tail_supp
  have hne_roots : posQuadRoot (5 / 2) ≠ posQuadRoot 3 := fun heq ↦ by
    have h1 := posQuadRoot_mul_one_add (c := (5 / 2 : ℝ)) (by norm_num)
    have h2 := posQuadRoot_mul_one_add (c := (3 : ℝ)) (by norm_num)
    rw [heq] at h1
    linarith
  refine ⟨u, hu, h0_mem, hmax_omega, hρ0, h_rho_zero, ?_, ?_⟩
  · intro h_tend
    exact hne_roots (tendsto_nhds_unique hρ_tend h_tend)
  · intro h_w
    have heq : scaledDiracFiniteMeasure (posQuadRoot (5 / 2)) 1 =
        scaledDiracFiniteMeasure (posQuadRoot 3) 0 := tendsto_nhds_unique hweak h_w
    let φ : ℝ →ᵇ ℝ := 1
    have h1 : ∫ x, φ x ∂(scaledDiracFiniteMeasure (posQuadRoot (5 / 2)) 1 : Measure ℝ) =
        posQuadRoot (5 / 2) := by
      rw [integral_scaledDiracFiniteMeasure (posQuadRoot_nonneg (by norm_num))]
      simp [φ]
    have h2 : ∫ x, φ x ∂(scaledDiracFiniteMeasure (posQuadRoot 3) 0 : Measure ℝ) =
        posQuadRoot 3 := by
      rw [integral_scaledDiracFiniteMeasure (posQuadRoot_nonneg (by norm_num))]
      simp [φ]
    rw [heq] at h1
    exact hne_roots (h1.symm.trans h2)

/-- **Erratum 1b (Boundary tie with continuous initial data and open bounded `Ω = (0, 1)`)**
(`main.tex`, lines 180–182, 198–215): even when `u₀ = boundaryPeakInit` is continuous, compactly
supported, and has open bounded positivity set `Ω = Ioo 0 1` (zero measure-zero spikes), and
`b / d = boundaryTieBirth / stdDeath` attains a unique strict maximum `3` on `Ω` at `x̄ = 1 / 2`,
the boundary tie `b(0) = 3` (which is quartically flatter at `0` than linearly peaked at `1/2`)
causes `∫_{Ioo (1/4) (3/4)} u(t_k, x) dx → 0` along a sequence `t_k → ∞`, refuting
`solFiniteMeasure hu t → scaledDiracFiniteMeasure (posQuadRoot 3) (1 / 2)`. -/
theorem erratum_boundary_tie_continuous_open :
    ∃ (u : ℝ → ℝ → ℝ) (hu : IsSelectionSolution boundaryTieBirth stdDeath 1 boundaryPeakInit u),
      Continuous boundaryTieBirth ∧
      (∀ x, (1 : ℝ) < boundaryTieBirth x ∧ boundaryTieBirth x < 4) ∧
      {x : ℝ | 0 < boundaryPeakInit x} = Ioo 0 1 ∧
      (1 / 2 : ℝ) ∈ {x : ℝ | 0 < boundaryPeakInit x} ∧
      (∀ x ∈ {x : ℝ | 0 < boundaryPeakInit x}, x ≠ 1 / 2 →
        boundaryTieBirth x / stdDeath x < boundaryTieBirth (1 / 2) / stdDeath (1 / 2)) ∧
      0 < totalMass u 0 ∧
      posQuadRoot 3 * (1 + posQuadRoot 3) = boundaryTieBirth (1 / 2) / stdDeath (1 / 2) ∧
      ¬ Tendsto (solFiniteMeasure hu) atTop
        (𝓝 (scaledDiracFiniteMeasure (posQuadRoot 3) (1 / 2))) := by
  have hb_cont : Continuous boundaryTieBirth := by
    have heq : boundaryTieBirth = fun x ↦
        max 2 (max (3 - 1024 * x ^ 4) (3 - |x - 1 / 2|)) := funext boundaryTieBirth_def
    rw [heq]
    exact continuous_const.max
      ((continuous_const.sub (continuous_const.mul (continuous_pow 4))).max
        (continuous_const.sub (continuous_id.sub continuous_const).abs))
  have hb_lo : ∀ x, (1 : ℝ) < boundaryTieBirth x := fun x ↦ by
    rw [boundaryTieBirth_def]; exact lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hb_le3 : ∀ x, boundaryTieBirth x ≤ 3 := fun x ↦ by
    rw [boundaryTieBirth_def]
    refine max_le (by norm_num) (max_le ?_ ?_)
    · linarith [pow_nonneg (sq_nonneg x) 2]
    · linarith [abs_nonneg (x - 1 / 2)]
  have hb_hi : ∀ x, boundaryTieBirth x < 4 := fun x ↦ (hb_le3 x).trans_lt (by norm_num)
  obtain ⟨hd_cont, hd_lo, hd_hi⟩ := stdDeath_props
  obtain ⟨_, hu0_nn, hu0_int, hpos_set, hint_pos⟩ := boundaryPeakInit_props
  obtain ⟨u, hu, _⟩ := existsUnique_selectionSolution_of_assume1 hb_cont hd_cont
    zero_lt_one hb_lo hb_hi (by norm_num : (0 : ℝ) < 1 / 2) hd_lo hd_hi hu0_nn hu0_int
  have hhalf_mem : (1 / 2 : ℝ) ∈ {x : ℝ | 0 < boundaryPeakInit x} := by
    rw [hpos_set]; norm_num
  have hmax_omega : ∀ x ∈ {x : ℝ | 0 < boundaryPeakInit x}, x ≠ 1 / 2 →
      boundaryTieBirth x / stdDeath x < boundaryTieBirth (1 / 2) / stdDeath (1 / 2) := by
    intro x hx hne
    rw [hpos_set] at hx
    rw [stdDeath_def x, stdDeath_def (1 / 2), div_one, div_one]
    have hval : boundaryTieBirth (1 / 2) = 3 := by
      refine le_antisymm (hb_le3 (1 / 2)) ?_
      rw [boundaryTieBirth_def]
      exact (le_of_eq (by norm_num)).trans ((le_max_right _ _).trans (le_max_right _ _))
    rw [hval, boundaryTieBirth_def]
    refine max_lt (by norm_num) (max_lt ?_ ?_)
    · have hpos4 : 0 < 1024 * x ^ 4 := by positivity [hx.1]
      linarith
    · have habs : 0 < |x - 1 / 2| := abs_pos.mpr (sub_ne_zero.mpr hne)
      linarith
  have hρ0 : 0 < totalMass u 0 := by
    have heq : totalMass u 0 = ∫ x, boundaryPeakInit x := by
      rw [totalMass_def]
      exact integral_congr_ae (Eventually.of_forall hu.initial)
    linarith
  have h_rho_half : posQuadRoot 3 * (1 + posQuadRoot 3) =
      boundaryTieBirth (1 / 2) / stdDeath (1 / 2) := by
    rw [posQuadRoot_mul_one_add (by norm_num), stdDeath_def, div_one]
    refine Eq.symm (le_antisymm (hb_le3 (1 / 2)) ?_)
    rw [boundaryTieBirth_def]
    exact (le_of_eq (by norm_num)).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨u, hu, hb_cont, fun x ↦ ⟨hb_lo x, hb_hi x⟩, hpos_set, hhalf_mem, hmax_omega, hρ0,
    h_rho_half, ?_⟩
  intro hweak
  have h_bnd := totalMass_mem_Icc hu hb_cont hd_cont zero_lt_one hb_lo hb_hi
    (by norm_num : (0 : ℝ) < 1 / 2) hd_lo hd_hi
    (posQuadRoot_pos (by norm_num : (0 : ℝ) < 1 / 2)) (posQuadRoot_mul_one_add (by norm_num))
    (posQuadRoot_pos (by norm_num : (0 : ℝ) < 8))
    ((posQuadRoot_mul_one_add (c := 8) (by norm_num)).trans (by norm_num)) hρ0
  set ρ_M := max (posQuadRoot 8) (totalMass u 0)
  have hρM_pos : 0 < ρ_M := lt_of_lt_of_le (posQuadRoot_pos (by norm_num : (0 : ℝ) < 8))
    (le_max_left _ _)
  let A : ℝ → ℝ := fun t ↦ ∫ s in 0..t, 1 / (1 + totalMass u s)
  let B : ℝ → ℝ := fun t ↦ ∫ s in 0..t, totalMass u s
  let φ : ℝ →ᵇ ℝ := BoundedContinuousFunction.mkOfBound
    ⟨fun x ↦ max 0 (1 - 4 * |x - 1 / 2|), continuous_const.max
      (continuous_const.sub (continuous_const.mul (continuous_id.sub continuous_const).abs))⟩
    1 fun x y ↦ by
      change |max (0 : ℝ) (1 - 4 * |x - 1 / 2|) - max 0 (1 - 4 * |y - 1 / 2|)| ≤ 1
      have hnn : ∀ z : ℝ, 0 ≤ max (0 : ℝ) (1 - 4 * |z - 1 / 2|) := fun _ ↦ le_max_left _ _
      have hle : ∀ z : ℝ, max (0 : ℝ) (1 - 4 * |z - 1 / 2|) ≤ 1 := fun z ↦
        max_le zero_le_one (by linarith [abs_nonneg (z - 1 / 2)])
      rw [abs_le]; constructor <;> linarith [hnn x, hnn y, hle x, hle y]
  have hφ_at : φ (1 / 2) = 1 := by simp [φ, abs_zero]
  have hφ_compl : ∀ x ∉ Ioo (1 / 4 : ℝ) (3 / 4), φ x = 0 := fun x hx ↦ by
    have hge : 1 / 4 ≤ |x - 1 / 2| := by
      rw [mem_Ioo, not_and_or, not_lt, not_lt] at hx
      rcases hx with hle | hge
      · exact le_trans (by linarith) (neg_le_abs _)
      · exact le_trans (by linarith) (le_abs_self _)
    simp only [φ, BoundedContinuousFunction.mkOfBound_coe, ContinuousMap.coe_mk, max_eq_left_iff]
    linarith
  have h_lim := (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hweak) φ
  have hcongr : (fun t ↦ ∫ x, φ x ∂(solFiniteMeasure hu t : Measure ℝ)) =ᶠ[atTop]
      fun t ↦ ∫ x, φ x * u t x := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact integral_solFiniteMeasure_of_nonneg hu ht φ
  have hbar_pos : 0 < posQuadRoot 3 := posQuadRoot_pos (by norm_num : (0 : ℝ) < 3)
  rw [tendsto_congr' hcongr, integral_scaledDiracFiniteMeasure hbar_pos.le (1 / 2) φ,
    hφ_at, mul_one] at h_lim
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (h_lim.eventually (lt_mem_nhds (half_lt_self hbar_pos)))
  set k : ℕ := max 256 (max (Nat.ceil T₀) (Nat.ceil (40 * Real.exp 64 * ρ_M / posQuadRoot 3) + 1))
  have hk_ge : (256 : ℝ) ≤ (k : ℝ) := by
    exact_mod_cast le_max_left _ _
  have hk_ge_T₀ : T₀ ≤ (k : ℝ) := by
    have h1 : T₀ ≤ Nat.ceil T₀ := Nat.le_ceil T₀
    have h2 : (Nat.ceil T₀ : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast (le_max_left _ _).trans (le_max_right 256 _)
    linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by linarith
  have hk_large : 40 * Real.exp 64 * ρ_M / posQuadRoot 3 < (k : ℝ) := by
    have h1 : 40 * Real.exp 64 * ρ_M / posQuadRoot 3 ≤
        Nat.ceil (40 * Real.exp 64 * ρ_M / posQuadRoot 3) := Nat.le_ceil _
    have h2 : (Nat.ceil (40 * Real.exp 64 * ρ_M / posQuadRoot 3) : ℝ) + 1 ≤ (k : ℝ) := by
      exact_mod_cast (le_max_right _ _).trans (le_max_right 256 _)
    linarith
  set T₂ : ℝ := (1 + ρ_M) * (k : ℝ) ^ 4
  have hT₂_nn : 0 ≤ T₂ := mul_nonneg (by linarith) (by positivity)
  have hf_cont : ContinuousOn (fun s ↦ 1 / (1 + totalMass u s)) (Icc 0 T₂) :=
    continuousOn_const.div (continuousOn_const.add (hu.continuousOn_totalMass.mono
      Icc_subset_Ici_self)) fun s hs ↦ by
        dsimp; linarith [totalMass_nonneg (hu.nonneg hs.1)]
  have hA_cont : ContinuousOn A (Icc 0 T₂) := by
    have hprim := intervalIntegral.continuousOn_primitive (a := (0 : ℝ)) (b := T₂) (μ := volume)
      hf_cont.integrableOn_Icc
    exact hprim.congr fun s hs ↦ by
      dsimp [A]
      rw [intervalIntegral.integral_of_le hs.1]
  have hA0 : A 0 = 0 := intervalIntegral.integral_same
  have hAT₂ : (k : ℝ) ^ 4 ≤ A T₂ := by
    have hint_lb : ∫ _ in (0 : ℝ)..T₂, 1 / (1 + ρ_M) ≤ A T₂ := by
      refine intervalIntegral.integral_mono_on hT₂_nn intervalIntegrable_const
        ((hf_cont.mono (by rw [uIcc_of_le hT₂_nn])).intervalIntegrable) fun s hs ↦ ?_
      have hρ_le : totalMass u s ≤ ρ_M := (h_bnd s hs.1).2
      exact one_div_le_one_div_of_le (by linarith [totalMass_nonneg (hu.nonneg hs.1)])
        (by linarith)
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hint_lb
    have hcalc : T₂ * (1 / (1 + ρ_M)) = (k : ℝ) ^ 4 := by
      dsimp [T₂]; field_simp [show (1 + ρ_M) ≠ 0 by linarith]
    rwa [hcalc] at hint_lb
  obtain ⟨t, ht_icc, ht_eq⟩ := intermediate_value_Icc hT₂_nn hA_cont
    ⟨by rw [hA0]; positivity, hAT₂⟩
  have ht_nn : 0 ≤ t := ht_icc.1
  have ht_ge_k4 : (k : ℝ) ^ 4 ≤ t := by
    have hint_ub : A t ≤ ∫ _ in (0 : ℝ)..t, (1 : ℝ) := by
      refine intervalIntegral.integral_mono_on ht_nn
        ((hf_cont.mono (by
          rw [uIcc_of_le ht_nn]; exact Icc_subset_Icc_right ht_icc.2)).intervalIntegrable)
        intervalIntegrable_const fun s hs ↦ ?_
      have hden : 1 ≤ 1 + totalMass u s := by linarith [totalMass_nonneg (hu.nonneg hs.1)]
      exact div_le_one_of_le₀ hden (by linarith)
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one] at hint_ub
    linarith
  have hk_le_k4 : (k : ℝ) ≤ (k : ℝ) ^ 4 := by
    have h1 : (k : ℝ) ^ 1 ≤ (k : ℝ) ^ 4 := pow_le_pow_right₀ hk_ge1 (by norm_num)
    simpa only [pow_one] using h1
  have ht_ge_T₀ : T₀ ≤ t := hk_ge_T₀.trans (hk_le_k4.trans ht_ge_k4)
  have hgt_bar : posQuadRoot 3 / 2 < ∫ x, φ x * u t x := hT₀ t ht_ge_T₀
  have hexp_ub : Real.exp (3 * (k : ℝ) ^ 4 - B t) ≤ 32 * Real.exp 64 * ρ_M * (k : ℝ) ^ 2 := by
    set a_lo : ℝ := 1 / (4 * (k : ℝ))
    set b_hi : ℝ := 1 / (2 * (k : ℝ))
    have hab : a_lo ≤ b_hi := by
      dsimp [a_lo, b_hi]
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    have hpt_lb : ∀ x ∈ Icc a_lo b_hi,
        (1 / (8 * (k : ℝ)) * Real.exp (-64)) * Real.exp (3 * (k : ℝ) ^ 4 - B t) ≤ u t x := by
      intro x hx
      rw [semiExplicit_formula_split zero_le_one hu t ht_nn x]
      simp only [one_mul]
      change _ ≤ boundaryPeakInit x * Real.exp (boundaryTieBirth x * A t - stdDeath x * B t)
      rw [stdDeath_def x, one_mul, ht_eq]
      have hx_pos : 0 < x := lt_of_lt_of_le (by dsimp [a_lo]; positivity) hx.1
      have hx_le_half : x ≤ 1 / 2 := hx.2.trans (by
        dsimp [b_hi]
        exact (div_le_div_iff₀ (by positivity) zero_lt_two).mpr (by linarith))
      have h1mx : 1 / 2 ≤ 1 - x := by linarith
      have hu0_lb : 1 / (8 * (k : ℝ)) ≤ boundaryPeakInit x := by
        rw [boundaryPeakInit_def]
        refine le_trans ?_ (le_max_right _ _)
        calc 1 / (8 * (k : ℝ)) = a_lo * (1 / 2) := by dsimp [a_lo]; ring
          _ ≤ x * (1 - x) := mul_le_mul hx.1 h1mx (by norm_num) hx_pos.le
      have hx4_le : 1024 * x ^ 4 ≤ 64 / (k : ℝ) ^ 4 := by
        have hxpow : x ^ 4 ≤ b_hi ^ 4 := pow_le_pow_left₀ hx_pos.le hx.2 4
        have hbpow : 1024 * b_hi ^ 4 = 64 / (k : ℝ) ^ 4 := by
          dsimp [b_hi]; ring
        linarith
      have hbirth_lb : 3 - 64 / (k : ℝ) ^ 4 ≤ boundaryTieBirth x := by
        rw [boundaryTieBirth_def]
        exact le_trans (by linarith) ((le_max_left _ _).trans (le_max_right _ _))
      have hexp_arg : -64 + (3 * (k : ℝ) ^ 4 - B t) ≤ boundaryTieBirth x * (k : ℝ) ^ 4 - B t := by
        have hmul : (3 - 64 / (k : ℝ) ^ 4) * (k : ℝ) ^ 4 ≤ boundaryTieBirth x * (k : ℝ) ^ 4 :=
          mul_le_mul_of_nonneg_right hbirth_lb (by positivity)
        have hcalc : (3 - 64 / (k : ℝ) ^ 4) * (k : ℝ) ^ 4 = 3 * (k : ℝ) ^ 4 - 64 := by
          field_simp [hk_pos.ne']
        linarith
      have hexp_lb : Real.exp (-64) * Real.exp (3 * (k : ℝ) ^ 4 - B t) ≤
          Real.exp (boundaryTieBirth x * (k : ℝ) ^ 4 - B t) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr hexp_arg
      calc (1 / (8 * (k : ℝ)) * Real.exp (-64)) * Real.exp (3 * (k : ℝ) ^ 4 - B t)
          = (1 / (8 * (k : ℝ))) * (Real.exp (-64) * Real.exp (3 * (k : ℝ) ^ 4 - B t)) := by ring
        _ ≤ boundaryPeakInit x * Real.exp (boundaryTieBirth x * (k : ℝ) ^ 4 - B t) :=
            mul_le_mul hu0_lb hexp_lb (by positivity) (hu0_nn x)
    set c₀ := (1 / (8 * (k : ℝ)) * Real.exp (-64)) * Real.exp (3 * (k : ℝ) ^ 4 - B t)
    have hIcc_fin : volume (Icc a_lo b_hi) ≠ ⊤ := by
      rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
    have hmono := setIntegral_mono_on (integrableOn_const hIcc_fin)
      (hu.integrable ht_nn).integrableOn measurableSet_Icc hpt_lb
    rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Icc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hab)] at hmono
    have hle_mass : ∫ x in Icc a_lo b_hi, u t x ≤ ρ_M :=
      (setIntegral_le_integral (hu.integrable ht_nn)
        (Eventually.of_forall (hu.nonneg ht_nn))).trans
        ((totalMass_def u t).symm ▸ (h_bnd t ht_nn).2)
    have hlen : b_hi - a_lo = 1 / (4 * (k : ℝ)) := by dsimp [a_lo, b_hi]; ring
    have hprod_le : (1 / (4 * (k : ℝ))) * c₀ ≤ ρ_M := by
      rw [hlen] at hmono
      exact hmono.trans hle_mass
    have hrew : Real.exp (3 * (k : ℝ) ^ 4 - B t) =
        32 * Real.exp 64 * (k : ℝ) ^ 2 * ((1 / (4 * (k : ℝ))) * c₀) := by
      dsimp [c₀]
      rw [Real.exp_neg]
      field_simp [hk_pos.ne']
      ring
    rw [hrew]
    exact (mul_le_mul_of_nonneg_left hprod_le (by positivity)).trans_eq (by ring)
  set S₁ : Set ℝ := Ioo (1 / 4 : ℝ) (3 / 4) ∩ Metric.ball (1 / 2) (1 / (k : ℝ) ^ 3)
  set S₂ : Set ℝ := Ioo (1 / 4 : ℝ) (3 / 4) \ Metric.ball (1 / 2) (1 / (k : ℝ) ^ 3)
  have hu0_le_qtr : ∀ x, boundaryPeakInit x ≤ 1 / 4 := fun x ↦ by
    rw [boundaryPeakInit_def]
    refine max_le (by norm_num) ?_
    nlinarith [sq_nonneg (x - 1 / 2)]
  have hS₁_meas : MeasurableSet S₁ := measurableSet_Ioo.inter Metric.isOpen_ball.measurableSet
  have hS₂_meas : MeasurableSet S₂ := measurableSet_Ioo.diff Metric.isOpen_ball.measurableSet
  have hS₁_fin : volume S₁ ≠ ⊤ := ne_top_of_le_ne_top
    (by rw [Real.volume_ball]; exact ENNReal.ofReal_ne_top) (measure_mono inter_subset_right)
  have hS₂_fin : volume S₂ ≠ ⊤ := ne_top_of_le_ne_top
    (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top) (measure_mono Set.sdiff_subset)
  have hS₁_int : ∫ x in S₁, u t x ≤ 16 * Real.exp 64 * ρ_M / (k : ℝ) := by
    have hpt1 : ∀ x ∈ S₁, u t x ≤ (1 / 4 : ℝ) * Real.exp (3 * (k : ℝ) ^ 4 - B t) := fun x _ ↦ by
      rw [semiExplicit_formula_split zero_le_one hu t ht_nn x]
      simp only [one_mul]
      change boundaryPeakInit x * Real.exp (boundaryTieBirth x * A t - stdDeath x * B t) ≤ _
      rw [stdDeath_def x, one_mul, ht_eq]
      refine mul_le_mul (hu0_le_qtr x) (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (by norm_num)
      have hmul : boundaryTieBirth x * (k : ℝ) ^ 4 ≤ 3 * (k : ℝ) ^ 4 :=
        mul_le_mul_of_nonneg_right (hb_le3 x) (by positivity)
      linarith
    have hmono1 := setIntegral_mono_on (hu.integrable ht_nn).integrableOn
      (integrableOn_const hS₁_fin) hS₁_meas hpt1
    rw [setIntegral_const, smul_eq_mul, mul_comm] at hmono1
    have hvol1 : volume.real S₁ ≤ 2 / (k : ℝ) ^ 3 := by
      have hm := measureReal_mono (inter_subset_right : S₁ ⊆ Metric.ball (1 / 2) (1 / (k : ℝ) ^ 3))
        (by rw [Real.volume_ball]; exact ENNReal.ofReal_ne_top)
      rw [measureReal_def, measureReal_def, Real.volume_ball,
        ENNReal.toReal_ofReal (by positivity)] at hm
      exact hm.trans_eq (by ring)
    calc ∫ x in S₁, u t x
        ≤ ((1 / 4 : ℝ) * Real.exp (3 * (k : ℝ) ^ 4 - B t)) * volume.real S₁ := hmono1
      _ ≤ ((1 / 4 : ℝ) * (32 * Real.exp 64 * ρ_M * (k : ℝ) ^ 2)) * (2 / (k : ℝ) ^ 3) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hexp_ub (by norm_num)) hvol1
            measureReal_nonneg (by positivity)
      _ = 16 * Real.exp 64 * ρ_M / (k : ℝ) := by field_simp [hk_pos.ne']; ring
  have hS₂_int : ∫ x in S₂, u t x ≤ 4 * Real.exp 64 * ρ_M / (k : ℝ) := by
    have hpt2 : ∀ x ∈ S₂,
        u t x ≤ 8 * Real.exp 64 * ρ_M * ((k : ℝ) ^ 2 * Real.exp (-(k : ℝ))) := fun x hx ↦ by
      rw [semiExplicit_formula_split zero_le_one hu t ht_nn x]
      simp only [one_mul]
      change boundaryPeakInit x * Real.exp (boundaryTieBirth x * A t - stdDeath x * B t) ≤ _
      rw [stdDeath_def x, one_mul, ht_eq]
      have hx_qtr : 1 / 4 ≤ x := hx.1.1.le
      have hx_qtr4 : 4 ≤ 1024 * x ^ 4 := by
        have h4 : (1 / 4 : ℝ) ^ 4 ≤ x ^ 4 := pow_le_pow_left₀ (by norm_num) hx_qtr 4
        linarith
      have h_dist : 1 / (k : ℝ) ^ 3 ≤ |x - 1 / 2| := by
        simpa only [Metric.mem_ball, Real.dist_eq, not_lt] using hx.2
      have h_two : (2 : ℝ) ≤ 3 - 1 / (k : ℝ) ^ 3 := by
        have hk3 : (1 : ℝ) ≤ (k : ℝ) ^ 3 := one_le_pow₀ hk_ge1
        have hinv : 1 / (k : ℝ) ^ 3 ≤ 1 := div_le_one_of_le₀ hk3 (by positivity)
        linarith
      have hbirth_le : boundaryTieBirth x ≤ 3 - 1 / (k : ℝ) ^ 3 := by
        rw [boundaryTieBirth_def]
        exact max_le h_two (max_le (by linarith) (by linarith))
      have harg : boundaryTieBirth x * (k : ℝ) ^ 4 - B t ≤
          (3 * (k : ℝ) ^ 4 - B t) + (-(k : ℝ)) := by
        have hmul : boundaryTieBirth x * (k : ℝ) ^ 4 ≤ (3 - 1 / (k : ℝ) ^ 3) * (k : ℝ) ^ 4 :=
          mul_le_mul_of_nonneg_right hbirth_le (by positivity)
        have hcalc : (3 - 1 / (k : ℝ) ^ 3) * (k : ℝ) ^ 4 = 3 * (k : ℝ) ^ 4 - (k : ℝ) := by
          field_simp [hk_pos.ne']
        linarith
      have hexp_le2 : Real.exp (boundaryTieBirth x * (k : ℝ) ^ 4 - B t) ≤
          Real.exp (3 * (k : ℝ) ^ 4 - B t) * Real.exp (-(k : ℝ)) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr harg
      calc boundaryPeakInit x * Real.exp (boundaryTieBirth x * (k : ℝ) ^ 4 - B t)
          ≤ (1 / 4 : ℝ) * (Real.exp (3 * (k : ℝ) ^ 4 - B t) * Real.exp (-(k : ℝ))) :=
            mul_le_mul (hu0_le_qtr x) hexp_le2 (Real.exp_pos _).le (by norm_num)
        _ ≤ (1 / 4 : ℝ) * ((32 * Real.exp 64 * ρ_M * (k : ℝ) ^ 2) * Real.exp (-(k : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hexp_ub (Real.exp_pos _).le)
              (by norm_num)
        _ = 8 * Real.exp 64 * ρ_M * ((k : ℝ) ^ 2 * Real.exp (-(k : ℝ))) := by ring
    have hmono2 := setIntegral_mono_on (hu.integrable ht_nn).integrableOn
      (integrableOn_const hS₂_fin) hS₂_meas hpt2
    rw [setIntegral_const, smul_eq_mul, mul_comm] at hmono2
    have hvol2 : volume.real S₂ ≤ 1 / 2 := by
      have hm := measureReal_mono (Set.sdiff_subset : S₂ ⊆ Ioo (1 / 4 : ℝ) (3 / 4))
        (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
      rw [measureReal_def, measureReal_def, Real.volume_Ioo,
        ENNReal.toReal_ofReal (by norm_num)] at hm
      exact hm.trans_eq (by norm_num)
    have hexp_k := sq_mul_exp_neg_le hk_ge1
    have hrat_le : (256 : ℝ) / (k : ℝ) ^ 2 ≤ 1 / (k : ℝ) := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hk_pos) hk_pos]
      nlinarith
    calc ∫ x in S₂, u t x
        ≤ (8 * Real.exp 64 * ρ_M * ((k : ℝ) ^ 2 * Real.exp (-(k : ℝ)))) * volume.real S₂ := hmono2
      _ ≤ (8 * Real.exp 64 * ρ_M * (256 / (k : ℝ) ^ 2)) * (1 / 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hexp_k (by positivity)) hvol2
            measureReal_nonneg (by positivity)
      _ ≤ (8 * Real.exp 64 * ρ_M * (1 / (k : ℝ))) * (1 / 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrat_le (by positivity))
            (by norm_num)
      _ = 4 * Real.exp 64 * ρ_M / (k : ℝ) := by ring
  have hIoo_eq : Ioo (1 / 4 : ℝ) (3 / 4) = S₁ ∪ S₂ := by
    ext x
    simp only [S₁, S₂, mem_union, mem_inter_iff, Set.mem_sdiff]
    tauto
  have hdisj : Disjoint S₁ S₂ := by
    rw [disjoint_left]; intro x hx1 hx2; exact hx2.2 hx1.2
  have hIoo_le : ∫ x in Ioo (1 / 4 : ℝ) (3 / 4), u t x ≤ 20 * Real.exp 64 * ρ_M / (k : ℝ) := by
    rw [hIoo_eq, setIntegral_union hdisj hS₂_meas (hu.integrable ht_nn).integrableOn
      (hu.integrable ht_nn).integrableOn]
    have h20 : 16 * Real.exp 64 * ρ_M / (k : ℝ) + 4 * Real.exp 64 * ρ_M / (k : ℝ) =
        20 * Real.exp 64 * ρ_M / (k : ℝ) := by ring
    linarith
  have hφ_le_Ioo : ∫ x, φ x * u t x ≤ ∫ x in Ioo (1 / 4 : ℝ) (3 / 4), u t x := by
    have h_eq : ∫ x, φ x * u t x = ∫ x in Ioo (1 / 4 : ℝ) (3 / 4), φ x * u t x :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        rw [hφ_compl x hx, zero_mul]).symm
    have hφ_int : IntegrableOn (fun x ↦ φ x * u t x) (Ioo (1 / 4 : ℝ) (3 / 4)) volume :=
      ((hu.integrable ht_nn).bdd_mul φ.continuous.aestronglyMeasurable
        (Eventually.of_forall fun x ↦ by
          change ‖max (0 : ℝ) (1 - 4 * |x - 1 / 2|)‖ ≤ 1
          have hnn : 0 ≤ max (0 : ℝ) (1 - 4 * |x - 1 / 2|) := le_max_left _ _
          have hle : max (0 : ℝ) (1 - 4 * |x - 1 / 2|) ≤ 1 :=
            max_le zero_le_one (by linarith [abs_nonneg (x - 1 / 2)])
          rw [Real.norm_eq_abs, abs_of_nonneg hnn]
          exact hle)).integrableOn
    rw [h_eq]
    refine setIntegral_mono_on hφ_int (hu.integrable ht_nn).integrableOn measurableSet_Ioo
      fun x _ ↦ ?_
    have hle1 : φ x ≤ 1 := by
      change max (0 : ℝ) (1 - 4 * |x - 1 / 2|) ≤ 1
      exact max_le zero_le_one (by linarith [abs_nonneg (x - 1 / 2)])
    calc φ x * u t x ≤ 1 * u t x := mul_le_mul_of_nonneg_right hle1 (hu.nonneg ht_nn x)
      _ = u t x := one_mul _
  have h_le_half : 20 * Real.exp 64 * ρ_M / (k : ℝ) < posQuadRoot 3 / 2 := by
    rw [div_lt_div_iff₀ hk_pos zero_lt_two]
    rw [div_lt_iff₀ hbar_pos] at hk_large
    linarith
  linarith

/-- **Erratum 1c (Vacuity of Remark `\label{th2}`'s literal phrasing for open `Ω`)**
(`main.tex`, line 348): if `Ω` is open, no point can lie in both `Ω` and `frontier Ω`. -/
theorem erratum_remark_th2_open_boundary_empty {Ω : Set ℝ} (hΩ : IsOpen Ω) :
    ¬ ∃ barX : ℝ, barX ∈ Ω ∧ barX ∈ frontier Ω := by
  rintro ⟨barX, hxΩ, hx_front⟩
  exact (mem_interior_iff_notMem_frontier hxΩ).mp (hΩ.interior_eq.symm ▸ hxΩ) hx_front

/-- **Erratum 2a (Negative quadratic root falsifying `\label{assume2}` convergence)**
(`main.tex`, lines 183–186, 214): for `stdBirth`, `stdDeath`, and `scaledInteriorInit` at
`barX = 0`, the negative root `barRho = (-1 - √13) / 2 < 0` solves `barRho * (1 + barRho) = 3`,
yet `totalMass u t` fails to converge to `barRho`. -/
theorem erratum_negative_barRho_false :
    ∃ u : ℝ → ℝ → ℝ, IsSelectionSolution stdBirth stdDeath 1 scaledInteriorInit u ∧
      let barRho := (-1 - Real.sqrt (1 + 4 * (stdBirth 0 / stdDeath 0))) / 2
      barRho < 0 ∧
      barRho * (1 + barRho) = stdBirth 0 / stdDeath 0 ∧
      ¬ Tendsto (totalMass u) atTop (𝓝 barRho) := by
  obtain ⟨hb_cont, hb_lo, hb_hi, _, _⟩ := stdBirth_props
  obtain ⟨hd_cont, hd_lo, hd_hi⟩ := stdDeath_props
  obtain ⟨_, hu0_nn, hu0_int, _, _⟩ := interiorPeakInit_props
  have hnn : ∀ x, 0 ≤ scaledInteriorInit x := fun x ↦ by
    rw [scaledInteriorInit_def]; exact mul_nonneg (by norm_num) (hu0_nn x)
  have hint : Integrable scaledInteriorInit volume := by
    have heq : scaledInteriorInit = fun x ↦ (1 / 100 : ℝ) * interiorPeakInit x :=
      funext scaledInteriorInit_def
    rw [heq]; exact hu0_int.const_mul _
  obtain ⟨u, hu, _⟩ := existsUnique_selectionSolution_of_assume1 hb_cont hd_cont
    zero_lt_one hb_lo hb_hi (by norm_num : (0 : ℝ) < 1 / 2) hd_lo hd_hi hnn hint
  have hc : 0 ≤ stdBirth 0 / stdDeath 0 := by norm_num [stdBirth_def, stdDeath_def]
  obtain ⟨hr_neg, hr_eq⟩ := quad_root_neg_mul hc
  refine ⟨u, hu, hr_neg, hr_eq, fun h_tend ↦ ?_⟩
  have h_le : (-1 - Real.sqrt (1 + 4 * (stdBirth 0 / stdDeath 0))) / 2 ≥ 0 :=
    ge_of_tendsto h_tend (Eventually.mono (eventually_ge_atTop (0 : ℝ)) fun t ht ↦
      totalMass_nonneg (hu.nonneg ht))
  linarith

/-- **Erratum 2b (Negative quadratic root falsifying `\label{0519}` upper mass bound)**
(`main.tex`, lines 204–211): choosing the negative root `r_M < 0` of `r_M * (1 + r_M) = b_M / d_m`
gives `max r_M (totalMass u 0) = totalMass u 0 ≤ 1 / 50 < posQuadRoot 3`, so `\label{0519}`'s
upper bound `∀ t ≥ 0, totalMass u t ≤ max r_M (totalMass u 0)` fails. -/
theorem erratum_negative_rM_false :
    ∃ u : ℝ → ℝ → ℝ, IsSelectionSolution stdBirth stdDeath 1 scaledInteriorInit u ∧
      let r_M := (-1 - Real.sqrt (1 + 4 * (4 / (1 / 2 : ℝ)))) / 2
      r_M < 0 ∧
      r_M * (1 + r_M) = (4 : ℝ) / (1 / 2) ∧
      ¬ (∀ t ≥ 0, totalMass u t ≤ max r_M (totalMass u 0)) := by
  obtain ⟨hb_cont, hb_lo, hb_hi, _, _⟩ := stdBirth_props
  obtain ⟨hd_cont, hd_lo, hd_hi⟩ := stdDeath_props
  obtain ⟨_, hu0_nn, hu0_int, hpos_set, _⟩ := interiorPeakInit_props
  have hnn : ∀ x, 0 ≤ scaledInteriorInit x := fun x ↦ by
    rw [scaledInteriorInit_def]; exact mul_nonneg (by norm_num) (hu0_nn x)
  have hint : Integrable scaledInteriorInit volume := by
    have heq : scaledInteriorInit = fun x ↦ (1 / 100 : ℝ) * interiorPeakInit x :=
      funext scaledInteriorInit_def
    rw [heq]; exact hu0_int.const_mul _
  obtain ⟨u, hu, _⟩ := existsUnique_selectionSolution_of_assume1 hb_cont hd_cont
    zero_lt_one hb_lo hb_hi (by norm_num : (0 : ℝ) < 1 / 2) hd_lo hd_hi hnn hint
  obtain ⟨hr_neg, hr_eq⟩ := quad_root_neg_mul (c := (4 : ℝ) / (1 / 2)) (by norm_num)
  have hρ0_pos : 0 < totalMass u 0 := by
    have heq : totalMass u 0 = (1 / 100 : ℝ) * ∫ x, interiorPeakInit x := by
      rw [totalMass_def, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      rw [hu.initial x, scaledInteriorInit_def]
    have hsupp_eq : (densityMeasure interiorPeakInit).support = Icc (-1) 1 := by
      rw [support_densityMeasure_eq_closure hu0_int.aemeasurable (hpos_set ▸ isOpen_Ioo), hpos_set,
        closure_Ioo (by norm_num)]
    have hpos : 0 < ∫ x, interiorPeakInit x := by
      have hmem : (0 : ℝ) ∈ (densityMeasure interiorPeakInit).support :=
        hsupp_eq ▸ ⟨by norm_num, by norm_num⟩
      have h := setIntegral_pos_of_mem_support_densityMeasure hu0_nn hu0_int hmem
        isOpen_univ (mem_univ 0)
      rwa [setIntegral_univ] at h
    linarith
  have hρ0_le : totalMass u 0 ≤ 1 / 50 := by
    have h_eq : totalMass u 0 = ∫ x in Icc (-1 : ℝ) 1, scaledInteriorInit x := by
      rw [totalMass_def]
      refine (integral_congr_ae (Eventually.of_forall hu.initial)).trans ?_
      symm
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
      rw [scaledInteriorInit_def]
      have h0 : interiorPeakInit x = 0 := by
        by_contra hne
        have hpos : 0 < interiorPeakInit x := lt_of_le_of_ne (hu0_nn x) (Ne.symm hne)
        have hmem : x ∈ Ioo (-1) 1 := hpos_set ▸ hpos
        exact hx ⟨hmem.1.le, hmem.2.le⟩
      rw [h0, mul_zero]
    have hpt : ∀ x ∈ Icc (-1 : ℝ) 1, scaledInteriorInit x ≤ (1 / 100 : ℝ) := fun x _ ↦ by
      rw [scaledInteriorInit_def, interiorPeakInit_def]
      have h1 : (1 + x) * (1 - x) ≤ 1 := by nlinarith [sq_nonneg x]
      have h2 : max 0 ((1 + x) * (1 - x)) ≤ 1 := max_le zero_le_one h1
      linarith
    have hIcc_fin : volume (Icc (-1 : ℝ) 1) ≠ ⊤ := by
      rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
    have hmono := setIntegral_mono_on hint.integrableOn (integrableOn_const hIcc_fin)
      measurableSet_Icc hpt
    rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Icc,
      ENNReal.toReal_ofReal (by norm_num)] at hmono
    linarith
  have h_open_scaled : {x : ℝ | 0 < scaledInteriorInit x} = Ioo (-1) 1 := by
    ext x
    change 0 < scaledInteriorInit x ↔ x ∈ Ioo (-1) 1
    rw [scaledInteriorInit_def, mul_pos_iff_of_pos_left (by norm_num)]
    exact Set.ext_iff.mp hpos_set x
  have h_max : ∀ x ∈ closure {x : ℝ | 0 < scaledInteriorInit x}, x ≠ 0 →
      stdBirth x / stdDeath x < stdBirth 0 / stdDeath 0 :=
    fun x _ hne ↦ stdBirth_div_stdDeath_lt x hne
  have h_tail : ¬ Bornology.IsBounded {x : ℝ | 0 < scaledInteriorInit x} →
      ∃ R > 0, ∃ δ > 0, ∃ α < 0,
        ∀ r ∈ Ioo (posQuadRoot 3 - δ) (posQuadRoot 3 + δ), ∀ x, R ≤ |x| →
          fitness stdBirth stdDeath 1 x r ≤ α := fun h_unbdd ↦
    False.elim (h_unbdd (h_open_scaled ▸
      (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).isBounded.subset Ioo_subset_Icc_self))
  have h_rho : posQuadRoot 3 * (1 + posQuadRoot 3) = stdBirth 0 / stdDeath 0 := by
    rw [posQuadRoot_mul_one_add (by norm_num), stdBirth_def, stdDeath_def]; norm_num
  obtain ⟨_, hρ_tend, _, _⟩ := asymptoticBehaviour_of_open_pos_closure hu hb_cont hd_cont
    zero_lt_one hb_lo hb_hi (by norm_num : (0 : ℝ) < 1 / 2) hd_lo hd_hi
    (posQuadRoot_pos (by norm_num : (0 : ℝ) < 1 / 2)) (posQuadRoot_mul_one_add (by norm_num))
    (posQuadRoot_pos (by norm_num : (0 : ℝ) < 8))
    ((posQuadRoot_mul_one_add (c := 8) (by norm_num)).trans (by norm_num))
    hρ0_pos (h_open_scaled ▸ isOpen_Ioo)
    (by rw [h_open_scaled, closure_Ioo (by norm_num)]; norm_num)
    h_max (posQuadRoot_pos (by norm_num : (0 : ℝ) < 3)) h_rho h_tail
  refine ⟨u, hu, hr_neg, hr_eq, fun h_ub ↦ ?_⟩
  have hlim_le : posQuadRoot 3 ≤ max ((-1 - Real.sqrt (1 + 4 * (4 / (1 / 2 : ℝ)))) / 2)
      (totalMass u 0) :=
    le_of_tendsto hρ_tend (Eventually.mono (eventually_ge_atTop (0 : ℝ)) h_ub)
  have hmax_eq : max ((-1 - Real.sqrt (1 + 4 * (4 / (1 / 2 : ℝ)))) / 2) (totalMass u 0) =
      totalMass u 0 := max_eq_right (hr_neg.le.trans hρ0_pos.le)
  have hbar_gt : (1 : ℝ) < posQuadRoot 3 := by
    have hquad := posQuadRoot_mul_one_add (c := 3) (by norm_num)
    nlinarith [posQuadRoot_nonneg (c := 3) (by norm_num)]
  linarith

/-- **Erratum 2c (Negative quadratic root falsifying positive lower mass bound in `\label{0519}`)**
(`main.tex`, lines 204–211, 317): choosing `r_m < 0` for `r_m * (1 + r_m) = b_m / d_M`
gives `min r_m (totalMass u 0) = r_m < 0`, violating the positive lower bound `0 < ρ_m` needed in
Step 4. -/
theorem erratum_negative_rm_false :
    let r_m := (-1 - Real.sqrt (1 + 4 * ((1 : ℝ) / 2))) / 2
    r_m < 0 ∧ r_m * (1 + r_m) = (1 : ℝ) / 2 ∧
      ∀ ρ₀ : ℝ, ¬ (0 < min r_m ρ₀) := by
  obtain ⟨hr_neg, hr_eq⟩ := quad_root_neg_mul (c := (1 : ℝ) / 2) (by norm_num)
  exact ⟨hr_neg, hr_eq, fun ρ₀ hpos ↦ hr_neg.not_gt (lt_of_lt_of_le hpos (min_le_left _ _))⟩

/-- **Erratum 3 (Failure of Step 6 uniform convergence claim)** (`main.tex`, Step 6,
lines 340–343): for `witness_interior_peak` concentrating at `barX = 0`, `u(t, x) → 0` pointwise
for every `x ≠ 0`, yet no function `g : ℝ → ℝ` makes `u(t, x) → g(x)` uniformly on `{x | x ≠ 0}`
(and hence not on `univ`). -/
theorem erratum_step6_not_uniform_convergence :
    ∃ u : ℝ → ℝ → ℝ, IsSelectionSolution stdBirth stdDeath 1 interiorPeakInit u ∧
      (∀ x, x ≠ 0 → Tendsto (fun t ↦ u t x) atTop (𝓝 0)) ∧
      (∀ g : ℝ → ℝ, ¬ TendstoUniformlyOn (fun t x ↦ u t x) g atTop {x : ℝ | x ≠ 0}) ∧
      ∀ g : ℝ → ℝ, ¬ TendstoUniformlyOn (fun t x ↦ u t x) g atTop univ := by
  obtain ⟨u, hu, _, _, _, _, _, _, _, hweak, hpt⟩ := witness_interior_peak
  have hnounif : ∀ g : ℝ → ℝ,
      ¬ TendstoUniformlyOn (fun t x ↦ u t x) g atTop {x : ℝ | x ≠ 0} :=
    not_tendstoUniformlyOn_of_dirac_concentration hu (posQuadRoot_pos (by norm_num : (0 : ℝ) < 3))
      hweak zero_lt_one (fun _ hx ↦ hx.2) (fun x hx ↦ hpt x hx.2)
  exact ⟨u, hu, hpt, hnounif, fun g hg ↦ hnounif g (hg.mono (subset_univ _))⟩

end ErrataDisproofs

end Papers.arxiv_2407_00354
