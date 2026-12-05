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

public import Papers.arxiv_2409_19874.StochasticRecursion
public import Papers.arxiv_2409_19874.TotalVariation

import Mathlib.Topology.MetricSpace.Polish

/-!
# Example: When Minorization Fails (`arXiv:2409.19874`, Section 4.4)

Formalizes Section 4.4 of Takashi Kamihigashi and John Stachurski,
*Quantitative convergence rates for stochastically monotone Markov chains* (`arXiv:2409.19874`),
under standard Lean axioms: failure of small-set Doeblin minorization for
`X_{t+1} = X_t/2 + W_{t+1}` with `W_t ~ Unif{0, 1}` on any set containing a rational and an
irrational, and repaired Theorem 3.1 bounds with `e = 1/4 ≤ ε`, `λ = 1/2`, `β = 1`, `d = 2` on
`Set.Ici (0 : ℝ)` (`V(x) = x + 1`, `C = [0, 1]`) and on `ℝ` (`V(x) = 1 + |x|`, `C = [-1, 1]`).

## Source correspondence & errata

* `ocb2.tex` Section 4.4 (`\label{ss:wmf}`, lines 845–872).
* `ocb2.tex:867–868` writes `V(x) = x + 1` and `d = 1` with `C = {V ≤ 2} = [0, 1]` on `X = ℝ`:
  on `ℝ`, `x + 1 < 1` for `x < 0`, `d = 1` gives `{V ≤ 1}`, and `{x ∈ ℝ | x + 1 ≤ 2} = (-∞, 1]`
  yields `e = 0` (`wmf_srsOrderMixLower_Iic_eq_zero`). Both repairs above satisfy
  `IsGeometricDrift` with `λ = 1/2`, `β = 1`, `d = 2` and give `e = 1/4 ≤ ε`.
-/

public section
noncomputable section

namespace Papers.arxiv_2409_19874

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory

section WmfExample

/-- Local Polish-space instance for `[0, ∞)` realized as `Set.Ici (0 : ℝ)`. -/
local instance instPolishSpaceIciZeroWmf : PolishSpace (Set.Ici (0 : ℝ)) :=
  isClosed_Ici.polishSpace

/-! ### Shock Distribution and Transition Kernel (`ocb2.tex:853–856`) -/

/-- Fair Bernoulli `{0, 1}` shock distribution `P{W = 0} = P{W = 1} = 1 / 2`. -/
def wmfNoise : Measure ℝ :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac 0 + (2⁻¹ : ℝ≥0∞) • Measure.dirac 1

/-- Definitional unfolding of `wmfNoise`. -/
theorem wmfNoise_def :
    wmfNoise = (2⁻¹ : ℝ≥0∞) • Measure.dirac 0 + (2⁻¹ : ℝ≥0∞) • Measure.dirac 1 := by rfl

/-- `wmfNoise` is a probability measure on `ℝ`. -/
instance isProbabilityMeasure_wmfNoise : IsProbabilityMeasure wmfNoise := by
  refine ⟨?_⟩
  rw [wmfNoise_def, _root_.add_apply, _root_.smul_apply, _root_.smul_apply,
    measure_univ, measure_univ, smul_eq_mul, mul_one, ENNReal.inv_two_add_inv_two]

/-- Eventwise evaluation of `wmfNoise`. -/
@[simp] theorem wmfNoise_apply (B : Set ℝ) :
    wmfNoise B = (2⁻¹ : ℝ≥0∞) * Measure.dirac 0 B + (2⁻¹ : ℝ≥0∞) * Measure.dirac 1 B := by
  rw [wmfNoise_def, _root_.add_apply, _root_.smul_apply, _root_.smul_apply,
    smul_eq_mul, smul_eq_mul]

private lemma wmfNoise_prod_eq :
    wmfNoise.prod wmfNoise = (4⁻¹ : ℝ≥0∞) • (Measure.dirac (0, 0) + Measure.dirac (0, 1) +
      Measure.dirac (1, 0) + Measure.dirac (1, 1)) := by
  have hhalf : (2⁻¹ : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) = (4⁻¹ : ℝ≥0∞) := by
    rw [← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]; norm_num
  have hmap (x : ℝ) : (Measure.dirac x).prod wmfNoise =
      (2⁻¹ : ℝ≥0∞) • Measure.dirac (x, 0) + (2⁻¹ : ℝ≥0∞) • Measure.dirac (x, 1) := by
    have hm : Measurable (Prod.mk x : ℝ → ℝ × ℝ) := measurable_prodMk_left
    rw [Measure.dirac_prod, wmfNoise_def, Measure.map_add _ _ hm,
      Measure.map_smul _ hm.aemeasurable, Measure.map_smul _ hm.aemeasurable,
      Measure.map_dirac' hm, Measure.map_dirac' hm]
  nth_rw 1 [wmfNoise_def]
  rw [Measure.add_prod, Measure.prod_smul_left, Measure.prod_smul_left, hmap 0, hmap 1,
    smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul, hhalf,
    smul_add, smul_add, smul_add]
  simp only [add_assoc]

/-- Finite-support product formula for `(wmfNoise.prod wmfNoise) S`. -/
theorem wmfNoise_prod_apply (S : Set (ℝ × ℝ)) :
    (wmfNoise.prod wmfNoise) S = (4⁻¹ : ℝ≥0∞) *
      (Measure.dirac (0, 0) S + Measure.dirac (0, 1) S +
        Measure.dirac (1, 0) S + Measure.dirac (1, 1) S) := by
  rw [wmfNoise_prod_eq, _root_.smul_apply, smul_eq_mul,
    _root_.add_apply, _root_.add_apply, _root_.add_apply]

private lemma fourth_le_wmfNoise_prod_real {S : Set (ℝ × ℝ)} (h10 : (1, 0) ∈ S) :
    1 / 4 ≤ (wmfNoise.prod wmfNoise).real S := by
  have h1_le : (1 : ℝ≥0∞) ≤ Measure.dirac (0, 0) S + Measure.dirac (0, 1) S +
      Measure.dirac (1, 0) S + Measure.dirac (1, 1) S := by
    rw [Measure.dirac_apply_of_mem h10]; exact le_add_self.trans le_self_add
  have hmono : (4⁻¹ : ℝ≥0∞) ≤ (wmfNoise.prod wmfNoise) S := by
    rw [wmfNoise_prod_apply]
    exact (mul_one (4⁻¹ : ℝ≥0∞)).symm.le.trans (mul_le_mul_right h1_le _)
  have htr := ENNReal.toReal_mono (measure_ne_top (wmfNoise.prod wmfNoise) S) hmono
  rw [ENNReal.toReal_inv, ENNReal.toReal_ofNat, ← measureReal_def] at htr; linarith

private lemma wmfNoise_prod_real_eq_fourth_of {S : Set (ℝ × ℝ)}
    (h00 : (0, 0) ∉ S) (h01 : (0, 1) ∉ S) (h10 : (1, 0) ∈ S) (h11 : (1, 1) ∉ S) :
    (wmfNoise.prod wmfNoise).real S = 1 / 4 := by
  have hmeas : (wmfNoise.prod wmfNoise) S = (4⁻¹ : ℝ≥0∞) := by
    rw [wmfNoise_prod_apply, Measure.dirac_apply, Set.indicator_of_notMem h00,
      Measure.dirac_apply, Set.indicator_of_notMem h01, Measure.dirac_apply_of_mem h10,
      Measure.dirac_apply, Set.indicator_of_notMem h11]
    norm_num
  rw [measureReal_def, hmeas, ENNReal.toReal_inv, ENNReal.toReal_ofNat]; norm_num

private lemma integrable_wmfNoise (g : ℝ → ℝ) : Integrable g wmfNoise := by
  rw [wmfNoise_def]
  have hinv : (2⁻¹ : ℝ≥0∞) ≠ ⊤ := ENNReal.inv_ne_top.mpr (by norm_num)
  exact ((integrable_dirac (by simp)).smul_measure hinv).add_measure
    ((integrable_dirac (by simp)).smul_measure hinv)

private lemma integral_wmfNoise (g : ℝ → ℝ) : ∫ w, g w ∂wmfNoise = (g 0 + g 1) / 2 := by
  have hinv : (2⁻¹ : ℝ≥0∞) ≠ ⊤ := ENNReal.inv_ne_top.mpr (by norm_num)
  rw [wmfNoise_def, integral_add_measure ((integrable_dirac (by simp)).smul_measure hinv)
      ((integrable_dirac (by simp)).smul_measure hinv),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]; ring

/-- Recursion map `F(x, w) = x / 2 + w` on `ℝ` (`ocb2.tex:853`). -/
def wmfStep (x w : ℝ) : ℝ := x / 2 + w

/-- Definitional unfolding of `wmfStep`. -/
theorem wmfStep_def : wmfStep = fun x w ↦ x / 2 + w := by rfl

/-- Pointwise evaluation of `wmfStep`. -/
@[simp] theorem wmfStep_apply (x w : ℝ) : wmfStep x w = x / 2 + w := by rfl

/-- Joint measurability of `Function.uncurry wmfStep`. -/
theorem measurable_wmfStep : Measurable (Function.uncurry wmfStep) :=
  (measurable_fst.div_const 2).add measurable_snd

/-- Monotonicity of `x ↦ wmfStep x w` for every shock `w`. -/
theorem monotone_wmfStep (w : ℝ) : Monotone (fun x ↦ wmfStep x w) := fun _ _ hxy ↦ by
  simp only [wmfStep_apply]; linarith

/-- Transition kernel `Q(x, B) = wmfNoise {w | x / 2 + w ∈ B}` on `ℝ`. -/
def wmfKernel : Kernel ℝ ℝ := srsKernel wmfStep measurable_wmfStep wmfNoise

/-- Definitional unfolding of `wmfKernel`. -/
theorem wmfKernel_def : wmfKernel = srsKernel wmfStep measurable_wmfStep wmfNoise := by rfl

/-- Fiberwise evaluation of `wmfKernel`. -/
@[simp] theorem wmfKernel_apply (x : ℝ) : wmfKernel x = wmfNoise.map (wmfStep x) := by
  rw [wmfKernel_def, srsKernel_apply]

/-- `wmfKernel` is a Markov kernel on `ℝ`. -/
instance isMarkovKernel_wmfKernel : IsMarkovKernel wmfKernel := by
  rw [wmfKernel_def]; infer_instance

/-- `wmfKernel` is stochastically monotone on `ℝ`. -/
theorem isStochasticallyMonotoneKernel_wmfKernel : IsStochasticallyMonotoneKernel wmfKernel := by
  rw [wmfKernel_def]
  exact isStochasticallyMonotoneKernel_srsKernel _ measurable_wmfStep wmfNoise monotone_wmfStep

/-! ### Failure of Doeblin Minorization (`ocb2.tex:858–866`) -/

/-- Any Borel measure `μ` minorizing `wmfKernel` on a set `C ⊆ ℝ` containing both a rational
and an irrational point must vanish identically (`ocb2.tex:858–864`). -/
theorem wmf_minorization_measure_eq_zero {C : Set ℝ} {q : ℚ} (hq : (q : ℝ) ∈ C)
    {r : ℝ} (hr : r ∈ C) (hr_irr : r ∉ Set.range ((↑) : ℚ → ℝ))
    {μ : Measure ℝ} (hμ : ∀ x ∈ C, ∀ B, MeasurableSet B → μ B ≤ wmfKernel x B) :
    μ = 0 := by
  let Q : Set ℝ := Set.range ((↑) : ℚ → ℝ)
  have hQ_meas : MeasurableSet Q := (Set.countable_range _).measurableSet
  have hQc_zero : μ Qᶜ = 0 := by
    have hle := hμ (q : ℝ) hq Qᶜ hQ_meas.compl
    rw [wmfKernel_def, srsKernel_apply_mem _ _ _ _ hQ_meas.compl, wmfNoise_apply] at hle
    have h0 : (q : ℝ) / 2 ∈ Q := ⟨q / 2, by push_cast; ring⟩
    have h1 : (q : ℝ) / 2 + 1 ∈ Q := ⟨q / 2 + 1, by push_cast; ring⟩
    exact le_bot_iff.mp (hle.trans_eq (by simp [Measure.dirac_apply, h0, h1]))
  have hQ_zero : μ Q = 0 := by
    have hle := hμ r hr Q hQ_meas
    rw [wmfKernel_def, srsKernel_apply_mem _ _ _ _ hQ_meas, wmfNoise_apply] at hle
    have h0 : r / 2 ∉ Q := fun ⟨p, _⟩ ↦ hr_irr ⟨2 * p, by push_cast; linarith⟩
    have h1 : r / 2 + 1 ∉ Q := fun ⟨p, _⟩ ↦ hr_irr ⟨2 * (p - 1), by push_cast; linarith⟩
    exact le_bot_iff.mp (hle.trans_eq (by simp [Measure.dirac_apply, h0, h1]))
  refine Measure.measure_univ_eq_zero.mp (le_bot_iff.mp ?_)
  calc μ Set.univ ≤ μ (Q ∪ Qᶜ) := measure_mono (by simp)
    _ ≤ μ Q + μ Qᶜ := measure_union_le Q Qᶜ
    _ = 0 := by rw [hQ_zero, hQc_zero, add_zero]

/-- Small-set Doeblin minorization fails for `wmfKernel` on any set `C ⊆ ℝ` containing both a
rational and an irrational point (`ocb2.tex:864–866`). -/
theorem wmf_not_isSmallSetDoeblinMinorized {C : Set ℝ} {q : ℚ} (hq : (q : ℝ) ∈ C)
    {r : ℝ} (hr : r ∈ C) (hr_irr : r ∉ Set.range ((↑) : ℚ → ℝ)) :
    ¬ ∃ (hatEps : ℝ) (ν : Measure ℝ), 0 < hatEps ∧
      IsSmallSetDoeblinMinorized wmfKernel C hatEps ν := by
  rintro ⟨hatEps, ν, hpos, hmin⟩
  have hprob : IsProbabilityMeasure ν := hmin.isProbabilityMeasure
  have hzero : ENNReal.ofReal hatEps • ν = 0 :=
    wmf_minorization_measure_eq_zero hq hr hr_irr fun x hx B hB ↦ by
      simpa only [_root_.smul_apply, smul_eq_mul] using hmin.le_apply hx hB
  have huniv := congrArg (fun m : Measure ℝ ↦ m Set.univ) hzero
  simp only [_root_.smul_apply, smul_eq_mul, measure_univ, mul_one, FunLike.coe_zero,
    Pi.zero_apply, ENNReal.ofReal_eq_zero] at huniv
  linarith

/-! ### Nonnegative State Space `[0, ∞)` Repair (`ocb2.tex:867–871`) -/

/-- Nonnegative-state recursion map on `Set.Ici (0 : ℝ)` matching `x / 2 + w` for `x, w ≥ 0`. -/
def wmfNonnegStep (x : Set.Ici (0 : ℝ)) (w : ℝ) : Set.Ici (0 : ℝ) :=
  ⟨max 0 ((x : ℝ) / 2 + w), le_max_left _ _⟩

/-- Definitional unfolding of `wmfNonnegStep`. -/
theorem wmfNonnegStep_def :
    wmfNonnegStep = fun (x : Set.Ici (0 : ℝ)) (w : ℝ) ↦
      (⟨max 0 ((x : ℝ) / 2 + w), le_max_left _ _⟩ : Set.Ici (0 : ℝ)) := by rfl

/-- Pointwise evaluation of `wmfNonnegStep`. -/
@[simp] theorem wmfNonnegStep_apply (x : Set.Ici (0 : ℝ)) (w : ℝ) :
    wmfNonnegStep x w = ⟨max 0 ((x : ℝ) / 2 + w), le_max_left _ _⟩ := by rfl

/-- Joint measurability of `Function.uncurry wmfNonnegStep`. -/
theorem measurable_wmfNonnegStep : Measurable (Function.uncurry wmfNonnegStep) :=
  Measurable.subtype_mk (measurable_const.max
    (((measurable_subtype_coe.comp measurable_fst).div_const 2).add measurable_snd))

/-- Monotonicity of `x ↦ wmfNonnegStep x w` on `Set.Ici (0 : ℝ)` for every `w : ℝ`. -/
theorem monotone_wmfNonnegStep (w : ℝ) : Monotone (fun x ↦ wmfNonnegStep x w) := fun x y hxy ↦ by
  change (wmfNonnegStep x w : ℝ) ≤ (wmfNonnegStep y w : ℝ)
  simp only [wmfNonnegStep_apply]
  exact max_le_max le_rfl (by have hcoe : (x : ℝ) ≤ y := hxy; linarith)

/-- Markov kernel on `Set.Ici (0 : ℝ)` induced by `wmfNonnegStep` and `wmfNoise`. -/
def wmfNonnegKernel : Kernel (Set.Ici (0 : ℝ)) (Set.Ici (0 : ℝ)) :=
  srsKernel wmfNonnegStep measurable_wmfNonnegStep wmfNoise

/-- Definitional unfolding of `wmfNonnegKernel`. -/
theorem wmfNonnegKernel_def :
    wmfNonnegKernel = srsKernel wmfNonnegStep measurable_wmfNonnegStep wmfNoise := by rfl

/-- Fiberwise evaluation of `wmfNonnegKernel`. -/
@[simp] theorem wmfNonnegKernel_apply (x : Set.Ici (0 : ℝ)) :
    wmfNonnegKernel x = wmfNoise.map (wmfNonnegStep x) := by
  rw [wmfNonnegKernel_def, srsKernel_apply]

/-- `wmfNonnegKernel` is a Markov kernel on `Set.Ici (0 : ℝ)`. -/
instance isMarkovKernel_wmfNonnegKernel : IsMarkovKernel wmfNonnegKernel := by
  rw [wmfNonnegKernel_def]; infer_instance

/-- `wmfNonnegKernel` is stochastically monotone on `Set.Ici (0 : ℝ)`. -/
theorem isStochasticallyMonotoneKernel_wmfNonnegKernel :
    IsStochasticallyMonotoneKernel wmfNonnegKernel := by
  rw [wmfNonnegKernel_def]
  exact isStochasticallyMonotoneKernel_srsKernel _ measurable_wmfNonnegStep wmfNoise
    monotone_wmfNonnegStep

/-- Lyapunov function `V(x) = x + 1` on `Set.Ici (0 : ℝ)`. -/
def wmfNonnegV (x : Set.Ici (0 : ℝ)) : ℝ := (x : ℝ) + 1

/-- Definitional unfolding of `wmfNonnegV`. -/
theorem wmfNonnegV_def : wmfNonnegV = fun x : Set.Ici (0 : ℝ) ↦ (x : ℝ) + 1 := by rfl

/-- Pointwise evaluation of `wmfNonnegV`. -/
@[simp] theorem wmfNonnegV_apply (x : Set.Ici (0 : ℝ)) : wmfNonnegV x = (x : ℝ) + 1 := by rfl

/-- Measurability of `wmfNonnegV`. -/
theorem measurable_wmfNonnegV : Measurable wmfNonnegV := by
  rw [wmfNonnegV_def]; exact measurable_subtype_coe.add measurable_const

/-- Geometric drift condition for `wmfNonnegKernel` and `wmfNonnegV` with `λ = 1 / 2`, `β = 1`. -/
theorem wmfNonneg_isGeometricDrift : IsGeometricDrift wmfNonnegKernel wmfNonnegV (1 / 2) 1 := by
  rw [wmfNonnegKernel_def, isGeometricDrift_srsKernel_iff _ _ _ measurable_wmfNonnegV]
  refine ⟨by norm_num, by norm_num, fun x ↦ ?_, fun x ↦ integrable_wmfNoise _, fun x ↦ ?_⟩
  · simp only [wmfNonnegV_apply]; linarith [show (0 : ℝ) ≤ x from x.2]
  · rw [integral_wmfNoise]; have hx : (0 : ℝ) ≤ x := x.2
    simp only [wmfNonnegV_apply, wmfNonnegStep_apply]
    rw [max_eq_right (by linarith), max_eq_right (by linarith)]; linarith

/-- Small set `{x : Set.Ici (0 : ℝ) | wmfNonnegV x ≤ 2}` equals `[0, 1]` (`ocb2.tex:868`). -/
theorem driftSmallSet_wmfNonnegV_two :
    driftSmallSet wmfNonnegV 2 = {x : Set.Ici (0 : ℝ) | (x : ℝ) ≤ 1} := by
  ext x; simp only [mem_driftSmallSet_iff, wmfNonnegV_apply, mem_ofPred_eq]
  constructor <;> intro h <;> linarith

/-- Exact value `e = 1 / 4` of `srsOrderMixLower` on `[0, 1] ⊆ Set.Ici (0 : ℝ)`
(`ocb2.tex:869–870`). -/
theorem wmfNonneg_srsOrderMixLower_eq :
    srsOrderMixLower wmfNonnegStep {x : Set.Ici (0 : ℝ) | (x : ℝ) ≤ 1} wmfNoise = 1 / 4 := by
  let C : Set (Set.Ici (0 : ℝ)) := {x : Set.Ici (0 : ℝ) | (x : ℝ) ≤ 1}
  have h0 : (⟨0, le_rfl⟩ : Set.Ici (0 : ℝ)) ∈ C := by simp [C]
  have h1 : (⟨1, zero_le_one⟩ : Set.Ici (0 : ℝ)) ∈ C := by simp [C]
  have hlower : 1 / 4 ≤ srsOrderMixLower wmfNonnegStep C wmfNoise := by
    refine le_srsOrderMixLower wmfNonnegStep C wmfNoise (by norm_num) fun ⟨x, x'⟩ ⟨_, hx'⟩ ↦ ?_
    have hx : (0 : ℝ) ≤ x := x.2; have hx'0 : (0 : ℝ) ≤ x' := x'.2
    have hx'1 : (x' : ℝ) ≤ 1 := hx'
    refine fourth_le_wmfNoise_prod_real ?_
    change (wmfNonnegStep x' 0 : ℝ) ≤ (wmfNonnegStep x 1 : ℝ); simp only [wmfNonnegStep_apply]
    rw [max_eq_right (by linarith), max_eq_right (by linarith)]; linarith
  have hupper : srsOrderMixLower wmfNonnegStep C wmfNoise ≤ 1 / 4 := by
    refine (srsOrderMixLower_le_apply wmfNonnegStep C wmfNoise (mk_mem_prod h0 h1)).trans_eq ?_
    refine wmfNoise_prod_real_eq_fourth_of ?_ ?_ ?_ ?_ <;>
      · simp only [mem_ofPred_eq, wmfNonnegStep_apply]; norm_num
  exact le_antisymm hupper hlower

/-- Lower bound `1 / 4 ≤ ε` on `smallSetOrderMixEps wmfNonnegKernel {x | (x : ℝ) ≤ 1}`
(`ocb2.tex:871`). -/
theorem wmfNonneg_smallSetOrderMixEps_ge :
    1 / 4 ≤ smallSetOrderMixEps wmfNonnegKernel {x : Set.Ici (0 : ℝ) | (x : ℝ) ≤ 1} := by
  rw [← wmfNonneg_srsOrderMixLower_eq, wmfNonnegKernel_def]
  exact srsOrderMixLower_le_smallSetOrderMixEps wmfNonnegStep measurable_wmfNonnegStep _ wmfNoise

/-- **Theorem 3.1 specialization on `[0, ∞)`** (`ocb2.tex:871`): quantitative Kolmogorov
convergence rate with order-mixing contraction factor `(3 / 4) ^ j`. -/
theorem wmfNonneg_kolmogorovMetric_le (μ μ' : Measure (Set.Ici (0 : ℝ)))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure μ'] (hμ : Integrable wmfNonnegV μ)
    (hμ' : Integrable wmfNonnegV μ') (j t : ℕ) :
    kolmogorovMetric (iterLeftMarkovOp μ wmfNonnegKernel t)
        (iterLeftMarkovOp μ' wmfNonnegKernel t) ≤
      (3 / 4 : ℝ) ^ j + (3 / 2 : ℝ) ^ t * (2 : ℝ) ^ ((j : ℤ) - 1) * driftH wmfNonnegV μ μ' := by
  have h := kolmogorovMetric_srs_iterLeftMarkovOp_le wmfNonnegStep measurable_wmfNonnegStep
    wmfNoise monotone_wmfNonnegStep wmfNonneg_isGeometricDrift (d := 2) (by norm_num) μ μ'
    hμ hμ' j t
  rw [← wmfNonnegKernel_def, driftSmallSet_wmfNonnegV_two, wmfNonneg_srsOrderMixLower_eq,
    show driftGamma (1 / 2) 1 2 = (3 / 2 : ℝ) by rw [driftGamma_def]; norm_num] at h
  norm_num at h ⊢; exact h

/-- Extended-nonnegative **Theorem 3.1 specialization on `[0, ∞)`** without integrability
hypotheses on `wmfNonnegV`. -/
theorem wmfNonneg_kolmogorovMetric_le_ennreal (μ μ' : Measure (Set.Ici (0 : ℝ)))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure μ'] (j t : ℕ) :
    ENNReal.ofReal (kolmogorovMetric (iterLeftMarkovOp μ wmfNonnegKernel t)
        (iterLeftMarkovOp μ' wmfNonnegKernel t)) ≤
      ENNReal.ofReal ((3 / 4 : ℝ) ^ j) +
        ENNReal.ofReal ((3 / 2 : ℝ) ^ t * (2 : ℝ) ^ ((j : ℤ) - 1)) *
          ennrealDriftH wmfNonnegV μ μ' := by
  have h := kolmogorovMetric_srs_iterLeftMarkovOp_le_ennreal wmfNonnegStep
    measurable_wmfNonnegStep wmfNoise monotone_wmfNonnegStep wmfNonneg_isGeometricDrift (d := 2)
    (by norm_num) μ μ' j t
  rw [← wmfNonnegKernel_def, driftSmallSet_wmfNonnegV_two, wmfNonneg_srsOrderMixLower_eq,
    show driftGamma (1 / 2) 1 2 = (3 / 2 : ℝ) by rw [driftGamma_def]; norm_num] at h
  norm_num at h ⊢; exact h

/-! ### Global `ℝ` Repair via `V(x) = 1 + |x|` (`ocb2.tex:867–871`) -/

/-- Global Lyapunov function `V(x) = 1 + |x|` on `ℝ`. -/
def wmfAbsV (x : ℝ) : ℝ := 1 + |x|

/-- Definitional unfolding of `wmfAbsV`. -/
theorem wmfAbsV_def : wmfAbsV = fun x : ℝ ↦ 1 + |x| := by rfl

/-- Pointwise evaluation of `wmfAbsV`. -/
@[simp] theorem wmfAbsV_apply (x : ℝ) : wmfAbsV x = 1 + |x| := by rfl

/-- Measurability of `wmfAbsV`. -/
theorem measurable_wmfAbsV : Measurable wmfAbsV := by
  rw [wmfAbsV_def]; exact measurable_const.add continuous_abs.measurable

/-- Geometric drift condition for `wmfKernel` and `wmfAbsV` on `ℝ` with `λ = 1 / 2`, `β = 1`. -/
theorem wmf_isGeometricDrift_abs : IsGeometricDrift wmfKernel wmfAbsV (1 / 2) 1 := by
  rw [wmfKernel_def, isGeometricDrift_srsKernel_iff _ _ _ measurable_wmfAbsV]
  refine ⟨by norm_num, by norm_num, fun x ↦ ?_, fun x ↦ integrable_wmfNoise _, fun x ↦ ?_⟩
  · simp only [wmfAbsV_apply]; linarith [abs_nonneg x]
  · rw [integral_wmfNoise]; simp only [wmfAbsV_apply, wmfStep_apply, add_zero]
    have hhalf : |x / 2| = |x| / 2 := by rw [abs_div, abs_two]
    have htri : |x / 2 + 1| ≤ |x| / 2 + 1 :=
      (abs_add_le (x / 2) 1).trans (by rw [hhalf, abs_one])
    linarith

/-- Small set `{x : ℝ | wmfAbsV x ≤ 2}` equals `Set.Icc (-1) 1`. -/
theorem driftSmallSet_wmfAbsV_two : driftSmallSet wmfAbsV 2 = Set.Icc (-1) 1 := by
  ext x; simp only [mem_driftSmallSet_iff, wmfAbsV_apply, mem_Icc]; rw [← abs_le]
  constructor <;> intro h <;> linarith

/-- Exact value `e = 1 / 4` of `srsOrderMixLower` on `Set.Icc (-1) 1` for `wmfStep`. -/
theorem wmf_srsOrderMixLower_Icc_eq :
    srsOrderMixLower wmfStep (Set.Icc (-1) 1) wmfNoise = 1 / 4 := by
  have h1 : (-1 : ℝ) ∈ Set.Icc (-1) 1 := by norm_num
  have h2 : (1 : ℝ) ∈ Set.Icc (-1) 1 := by norm_num
  have hlower : 1 / 4 ≤ srsOrderMixLower wmfStep (Set.Icc (-1) 1) wmfNoise := by
    refine le_srsOrderMixLower wmfStep (Set.Icc (-1) 1) wmfNoise (by norm_num) ?_
    rintro ⟨x, x'⟩ ⟨⟨hx1, _⟩, ⟨_, hx'2⟩⟩
    exact fourth_le_wmfNoise_prod_real (show x' / 2 + 0 ≤ x / 2 + 1 by linarith)
  have hupper : srsOrderMixLower wmfStep (Set.Icc (-1) 1) wmfNoise ≤ 1 / 4 := by
    refine (srsOrderMixLower_le_apply wmfStep _ wmfNoise (mk_mem_prod h1 h2)).trans_eq ?_
    refine wmfNoise_prod_real_eq_fourth_of ?_ ?_ ?_ ?_ <;> simp [wmfStep_apply] <;> norm_num
  exact le_antisymm hupper hlower

/-- Lower bound `1 / 4 ≤ ε` on `smallSetOrderMixEps wmfKernel (Set.Icc (-1) 1)`. -/
theorem wmf_smallSetOrderMixEps_ge :
    1 / 4 ≤ smallSetOrderMixEps wmfKernel (Set.Icc (-1) 1) := by
  rw [← wmf_srsOrderMixLower_Icc_eq, wmfKernel_def]
  exact srsOrderMixLower_le_smallSetOrderMixEps wmfStep measurable_wmfStep _ wmfNoise

/-- **Theorem 3.1 specialization on `ℝ`**: quantitative Kolmogorov convergence rate for
`wmfKernel` with `wmfAbsV` (`λ = 1 / 2`, `β = 1`, `d = 2`) and contraction `(3 / 4) ^ j`. -/
theorem wmf_kolmogorovMetric_le (μ μ' : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure μ'] (hμ : Integrable wmfAbsV μ) (hμ' : Integrable wmfAbsV μ')
    (j t : ℕ) :
    kolmogorovMetric (iterLeftMarkovOp μ wmfKernel t) (iterLeftMarkovOp μ' wmfKernel t) ≤
      (3 / 4 : ℝ) ^ j + (3 / 2 : ℝ) ^ t * (2 : ℝ) ^ ((j : ℤ) - 1) * driftH wmfAbsV μ μ' := by
  have h := kolmogorovMetric_srs_iterLeftMarkovOp_le wmfStep measurable_wmfStep wmfNoise
    monotone_wmfStep wmf_isGeometricDrift_abs (d := 2) (by norm_num) μ μ' hμ hμ' j t
  rw [← wmfKernel_def, driftSmallSet_wmfAbsV_two, wmf_srsOrderMixLower_Icc_eq,
    show driftGamma (1 / 2) 1 2 = (3 / 2 : ℝ) by rw [driftGamma_def]; norm_num] at h
  norm_num at h ⊢; exact h

/-- Extended-nonnegative **Theorem 3.1 specialization on `ℝ`** without integrability
hypotheses on `wmfAbsV`. -/
theorem wmf_kolmogorovMetric_le_ennreal (μ μ' : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure μ'] (j t : ℕ) :
    ENNReal.ofReal
        (kolmogorovMetric (iterLeftMarkovOp μ wmfKernel t) (iterLeftMarkovOp μ' wmfKernel t)) ≤
      ENNReal.ofReal ((3 / 4 : ℝ) ^ j) +
        ENNReal.ofReal ((3 / 2 : ℝ) ^ t * (2 : ℝ) ^ ((j : ℤ) - 1)) *
          ennrealDriftH wmfAbsV μ μ' := by
  have h := kolmogorovMetric_srs_iterLeftMarkovOp_le_ennreal wmfStep measurable_wmfStep
    wmfNoise monotone_wmfStep wmf_isGeometricDrift_abs (d := 2) (by norm_num) μ μ' j t
  rw [← wmfKernel_def, driftSmallSet_wmfAbsV_two, wmf_srsOrderMixLower_Icc_eq,
    show driftGamma (1 / 2) 1 2 = (3 / 2 : ℝ) by rw [driftGamma_def]; norm_num] at h
  norm_num at h ⊢; exact h

/-- Witness to `ocb2.tex:867–868` erratum: on `(-∞, 1] = {x : ℝ | x + 1 ≤ 2}`, the lower bound
`srsOrderMixLower` vanishes (`e = 0`). -/
theorem wmf_srsOrderMixLower_Iic_eq_zero :
    srsOrderMixLower wmfStep (Set.Iic 1) wmfNoise = 0 := by
  have h := srsOrderMixLower_le_apply wmfStep (Set.Iic 1) wmfNoise
    (mk_mem_prod (by norm_num : (-4 : ℝ) ∈ Set.Iic 1) (by norm_num : (1 : ℝ) ∈ Set.Iic 1))
  let S : Set (ℝ × ℝ) := {q : ℝ × ℝ | wmfStep 1 q.2 ≤ wmfStep (-4) q.1}
  have hnot : ∀ p ∈ ({(0, 0), (0, 1), (1, 0), (1, 1)} : Finset (ℝ × ℝ)), p ∉ S := by
    intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> simp [S] <;> norm_num
  have hmeas : (wmfNoise.prod wmfNoise) S = 0 := by
    rw [wmfNoise_prod_apply]
    simp [Measure.dirac_apply, hnot (0, 0) (by simp), hnot (0, 1) (by simp),
      hnot (1, 0) (by simp), hnot (1, 1) (by simp)]
  exact le_antisymm (h.trans_eq (by rw [measureReal_def, hmeas, ENNReal.toReal_zero]))
    (srsOrderMixLower_nonneg _ _ _)

end WmfExample
end Papers.arxiv_2409_19874
