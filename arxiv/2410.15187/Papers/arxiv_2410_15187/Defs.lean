module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dhrubajyoti Ghosh, Tucker McElroy,
   Soumendra Lahiri, "Polyspectral Mean Estimation of General Nonlinear Processes",
   arXiv:2410.15187 (v1, arXiv:2410.15187v2), https://arxiv.org/abs/2410.15187. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/
public import PaperLib.Statistics.TimeSeries.Polyspectrum
public import Mathlib.MeasureTheory.Integral.IntegrableOn

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Core Definitions for Polyspectral Mean Estimation (`arXiv:2410.15187v2`)

Defines the canonical torus domains, Assumption A[r], weight regularity predicates (`eq:sym-g`,
`eq:g-cond`, boundedness, and a.e. continuity), polyspectral means `M_g(f_k)` (`\eqref{psp-m}`)
and estimators `\widehat{M_g(f_k)}` (`\eqref{eq:polyHat}`), `L^p` integrability, and odd-`T` /
boundary imaginary-part decompositions for `arXiv:2410.15187v2` under standard Lean axioms.
-/

@[expose] public section
namespace Papers.arxiv_2410_15187
open Complex ComplexConjugate Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### 1. Torus Domains, Zero-Mean Stationarity, and Assumption A[r] -/
section TorusAndAssumptions

/-- Closed `k`-dimensional torus `[-π, π]^k`. -/
noncomputable def torusBox (k : ℕ) : Set (Fin k → ℝ) :=
  Set.pi Set.univ fun _ : Fin k ↦ Icc (-Real.pi) Real.pi
theorem torusBox_def (k : ℕ) :
    torusBox k = Set.pi Set.univ fun _ : Fin k ↦ Icc (-Real.pi) Real.pi := rfl

/-- Half-open `k`-dimensional torus `(-π, π]^k`. -/
noncomputable def torusIocBox (k : ℕ) : Set (Fin k → ℝ) :=
  Set.pi Set.univ fun _ : Fin k ↦ Ioc (-Real.pi) Real.pi
theorem torusIocBox_def (k : ℕ) :
    torusIocBox k = Set.pi Set.univ fun _ : Fin k ↦ Ioc (-Real.pi) Real.pi := rfl

/-- Canonical `k`-dimensional Lebesgue measure on `Fin k → ℝ`. -/
noncomputable def torusMeasure (k : ℕ) : Measure (Fin k → ℝ) :=
  Measure.pi fun _ : Fin k ↦ (volume : Measure ℝ)
theorem torusMeasure_def (k : ℕ) :
    torusMeasure k = Measure.pi fun _ : Fin k ↦ (volume : Measure ℝ) := rfl

theorem measurableSet_torusBox (k : ℕ) : MeasurableSet (torusBox k) :=
  MeasurableSet.pi (Set.to_countable _) fun _ _ ↦ measurableSet_Icc

theorem measurableSet_torusIocBox (k : ℕ) : MeasurableSet (torusIocBox k) :=
  MeasurableSet.pi (Set.to_countable _) fun _ _ ↦ measurableSet_Ioc

theorem torusIocBox_subset_torusBox (k : ℕ) : torusIocBox k ⊆ torusBox k := fun _ hx j _ ↦
  Ioc_subset_Icc_self (hx j trivial)

theorem torusIocBox_ae_eq_torusBox (k : ℕ) : torusIocBox k =ᵐ[torusMeasure k] torusBox k :=
  Measure.pi_Ioc_ae_eq_pi_Icc

theorem torusMeasure_torusBox_lt_top (k : ℕ) : torusMeasure k (torusBox k) < ∞ := by
  rw [torusMeasure_def, torusBox_def, Measure.pi_pi]
  simp only [Real.volume_Icc, sub_neg_eq_add, prod_const, card_univ, Fintype.card_fin]
  exact ENNReal.pow_lt_top ENNReal.ofReal_lt_top

theorem torusMeasure_torusIocBox_lt_top (k : ℕ) : torusMeasure k (torusIocBox k) < ∞ :=
  (measure_mono (torusIocBox_subset_torusBox k)).trans_lt (torusMeasure_torusBox_lt_top k)

theorem torusMeasure_torusBox_real (k : ℕ) :
    (torusMeasure k).real (torusBox k) = (2 * Real.pi) ^ k := by
  have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  rw [measureReal_def, torusMeasure_def, torusBox_def, Measure.pi_pi]
  simp only [Real.volume_Icc, sub_neg_eq_add, prod_const, card_univ, Fintype.card_fin, ← two_mul,
    ← ENNReal.ofReal_pow h2pi, ENNReal.toReal_ofReal (pow_nonneg h2pi k)]

theorem torusMeasure_torusIocBox_real (k : ℕ) :
    (torusMeasure k).real (torusIocBox k) = (2 * Real.pi) ^ k := by
  rw [measureReal_def, measure_congr (torusIocBox_ae_eq_torusBox k), ← measureReal_def,
    torusMeasure_torusBox_real]

theorem torusBox_neg_preimage (k : ℕ) :
    (fun θ : Fin k → ℝ ↦ -θ) ⁻¹' torusBox k = torusBox k := by
  ext θ
  simp only [Set.mem_preimage, torusBox_def, Set.mem_pi, Set.mem_univ, Set.mem_Icc, Pi.neg_apply]
  exact forall₂_congr fun _ _ ↦ ⟨fun ⟨h₁, h₂⟩ ↦ ⟨by linarith, by linarith⟩,
    fun ⟨h₁, h₂⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-- Standing zero-mean assumption `E[X_t] = 0` for all `t ∈ ℤ`. -/
def IsZeroMean {Ω : Type*} [MeasurableSpace Ω] (X : ℤ → Ω → ℝ) (P : Measure Ω) : Prop :=
  ∀ t : ℤ, ∫ ω, X t ω ∂P = 0
theorem isZeroMean_def {Ω : Type*} [MeasurableSpace Ω] (X : ℤ → Ω → ℝ) (P : Measure Ω) :
    IsZeroMean X P ↔ ∀ t : ℤ, ∫ ω, X t ω ∂P = 0 := Iff.rfl

theorem IsZeroMean.of_isMomentStationaryUpTo {Ω : Type*} [MeasurableSpace Ω] {r : ℕ}
    (hr : 1 ≤ r) {X : ℤ → Ω → ℝ} {P : Measure Ω} (hX : IsMomentStationaryUpTo r X P)
    (h0 : ∫ ω, X 0 ω ∂P = 0) : IsZeroMean X P := fun t ↦ (hX.integral_eq hr t).trans h0

/-- Brillinger's first-moment lag summability condition **Assumption A[r]** on the `r`-th order
autocumulant (`r ≥ 2` uses `r - 1` lags). -/
def HasAssumptionA (r : ℕ) {Ω : Type*} [MeasurableSpace Ω] (X : ℤ → Ω → ℝ) (P : Measure Ω) :
    Prop :=
  HasCumulantFirstMoment (r - 1) X P
theorem hasAssumptionA_def (r : ℕ) {Ω : Type*} [MeasurableSpace Ω] (X : ℤ → Ω → ℝ)
    (P : Measure Ω) :
    HasAssumptionA r X P ↔ HasCumulantFirstMoment (r - 1) X P := Iff.rfl
@[simp] theorem hasAssumptionA_succ_iff (m : ℕ) {Ω : Type*} [MeasurableSpace Ω]
    (X : ℤ → Ω → ℝ) (P : Measure Ω) :
    HasAssumptionA (m + 1) X P ↔ HasCumulantFirstMoment m X P := Iff.rfl

end TorusAndAssumptions

/-! ### 2. Weight Function Classes and Torus Integrability -/
section WeightClasses

variable {k : ℕ}

/-- Hermitian symmetry condition `\eqref{eq:sym-g}`: `g(θ) = conj (g(-θ))`. -/
def IsHermitianWeight (g : (Fin k → ℝ) → ℂ) : Prop := ∀ θ : Fin k → ℝ, g θ = conj (g (-θ))
theorem isHermitianWeight_def (g : (Fin k → ℝ) → ℂ) :
    IsHermitianWeight g ↔ ∀ θ : Fin k → ℝ, g θ = conj (g (-θ)) := Iff.rfl

theorem IsHermitianWeight.conj_neg {g : (Fin k → ℝ) → ℂ} (hg : IsHermitianWeight g)
    (θ : Fin k → ℝ) : conj (g (-θ)) = g θ := (hg θ).symm
theorem IsHermitianWeight.neg_eq_conj {g : (Fin k → ℝ) → ℂ} (hg : IsHermitianWeight g)
    (θ : Fin k → ℝ) : g (-θ) = conj (g θ) := by simpa using hg (-θ)
theorem IsHermitianWeight.add {g₁ g₂ : (Fin k → ℝ) → ℂ} (h₁ : IsHermitianWeight g₁)
    (h₂ : IsHermitianWeight g₂) : IsHermitianWeight (fun θ ↦ g₁ θ + g₂ θ) := fun θ ↦ by
  dsimp only; rw [map_add]; exact congrArg₂ (· + ·) (h₁ θ) (h₂ θ)
theorem IsHermitianWeight.smul_real (c : ℝ) {g : (Fin k → ℝ) → ℂ} (hg : IsHermitianWeight g) :
    IsHermitianWeight (fun θ ↦ (c : ℂ) * g θ) := fun θ ↦ by
  dsimp only; rw [map_mul, conj_ofReal]; exact congrArg ((c : ℂ) * ·) (hg θ)
theorem IsHermitianWeight.sum {ι : Type*} (s : Finset ι) {g : ι → (Fin k → ℝ) → ℂ}
    (hg : ∀ i ∈ s, IsHermitianWeight (g i)) :
    IsHermitianWeight (fun θ ↦ ∑ i ∈ s, g i θ) := fun θ ↦ by
  dsimp only; rw [map_sum]; exact sum_congr rfl fun i hi ↦ hg i hi θ

/-- Uniform boundedness of `g` on the compact torus `[-π, π]^k`. -/
def IsBoundedOnTorus (g : (Fin k → ℝ) → ℂ) : Prop :=
  ∃ B : ℝ, ∀ θ : Fin k → ℝ, θ ∈ torusBox k → ‖g θ‖ ≤ B
theorem isBoundedOnTorus_def (g : (Fin k → ℝ) → ℂ) :
    IsBoundedOnTorus g ↔ ∃ B : ℝ, ∀ θ : Fin k → ℝ, θ ∈ torusBox k → ‖g θ‖ ≤ B := Iff.rfl

theorem IsBoundedOnTorus.exists_nonneg {g : (Fin k → ℝ) → ℂ} (hg : IsBoundedOnTorus g) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ θ : Fin k → ℝ, θ ∈ torusBox k → ‖g θ‖ ≤ B :=
  let ⟨B, hB⟩ := hg
  ⟨B, (norm_nonneg _).trans (hB 0 fun _ _ ↦ ⟨neg_nonpos.mpr Real.pi_pos.le, Real.pi_pos.le⟩), hB⟩
theorem IsBoundedOnTorus.zero : IsBoundedOnTorus (fun _ : Fin k → ℝ ↦ (0 : ℂ)) :=
  ⟨0, fun _ _ ↦ by simp⟩
theorem IsBoundedOnTorus.const (c : ℂ) : IsBoundedOnTorus (fun _ : Fin k → ℝ ↦ c) :=
  ⟨‖c‖, fun _ _ ↦ le_rfl⟩
theorem IsBoundedOnTorus.add {g₁ g₂ : (Fin k → ℝ) → ℂ} (h₁ : IsBoundedOnTorus g₁)
    (h₂ : IsBoundedOnTorus g₂) : IsBoundedOnTorus (fun θ ↦ g₁ θ + g₂ θ) :=
  let ⟨B₁, hB₁⟩ := h₁; let ⟨B₂, hB₂⟩ := h₂
  ⟨B₁ + B₂, fun θ hθ ↦ (norm_add_le _ _).trans (add_le_add (hB₁ θ hθ) (hB₂ θ hθ))⟩
theorem IsBoundedOnTorus.smul (c : ℂ) {g : (Fin k → ℝ) → ℂ} (hg : IsBoundedOnTorus g) :
    IsBoundedOnTorus (fun θ ↦ c * g θ) :=
  let ⟨B, _, hB⟩ := hg.exists_nonneg
  ⟨‖c‖ * B, fun θ hθ ↦
    (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (hB θ hθ) (norm_nonneg _))⟩
theorem IsBoundedOnTorus.conj {g : (Fin k → ℝ) → ℂ} (hg : IsBoundedOnTorus g) :
    IsBoundedOnTorus (fun θ ↦ conj (g θ)) :=
  let ⟨B, hB⟩ := hg; ⟨B, fun θ hθ ↦ by simpa using hB θ hθ⟩
theorem IsBoundedOnTorus.sum {ι : Type*} (s : Finset ι) {g : ι → (Fin k → ℝ) → ℂ}
    (hg : ∀ i ∈ s, IsBoundedOnTorus (g i)) : IsBoundedOnTorus (fun θ ↦ ∑ i ∈ s, g i θ) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using IsBoundedOnTorus.zero
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hg a (mem_insert_self a s)).add (ih fun i hi ↦ hg i (mem_insert_of_mem hi))

/-- Almost-everywhere continuity of `g` on `[-π, π]^k` (Riemann integrability). -/
def IsAEContinuousOnTorus (g : (Fin k → ℝ) → ℂ) : Prop :=
  ∀ᵐ θ ∂((torusMeasure k).restrict (torusBox k)), ContinuousAt g θ
theorem isAEContinuousOnTorus_def (g : (Fin k → ℝ) → ℂ) :
    IsAEContinuousOnTorus g ↔
      ∀ᵐ θ ∂((torusMeasure k).restrict (torusBox k)), ContinuousAt g θ := Iff.rfl

theorem IsAEContinuousOnTorus.of_continuous {g : (Fin k → ℝ) → ℂ} (hg : Continuous g) :
    IsAEContinuousOnTorus g := ae_of_all _ fun _ ↦ hg.continuousAt
theorem IsAEContinuousOnTorus.add {g₁ g₂ : (Fin k → ℝ) → ℂ} (h₁ : IsAEContinuousOnTorus g₁)
    (h₂ : IsAEContinuousOnTorus g₂) : IsAEContinuousOnTorus (fun θ ↦ g₁ θ + g₂ θ) :=
  (h₁.and h₂).mono fun _ ⟨c₁, c₂⟩ ↦ c₁.add c₂
theorem IsAEContinuousOnTorus.smul (c : ℂ) {g : (Fin k → ℝ) → ℂ} (hg : IsAEContinuousOnTorus g) :
    IsAEContinuousOnTorus (fun θ ↦ c * g θ) :=
  hg.mono fun _ hc ↦ continuousAt_const.mul hc
theorem IsAEContinuousOnTorus.conj {g : (Fin k → ℝ) → ℂ} (hg : IsAEContinuousOnTorus g) :
    IsAEContinuousOnTorus (fun θ ↦ conj (g θ)) :=
  hg.mono fun _ hc ↦ Complex.continuous_conj.continuousAt.comp hc
theorem IsAEContinuousOnTorus.sum {ι : Type*} (s : Finset ι) {g : ι → (Fin k → ℝ) → ℂ}
    (hg : ∀ i ∈ s, IsAEContinuousOnTorus (g i)) :
    IsAEContinuousOnTorus (fun θ ↦ ∑ i ∈ s, g i θ) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using IsAEContinuousOnTorus.of_continuous continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hg a (mem_insert_self a s)).add (ih fun i hi ↦ hg i (mem_insert_of_mem hi))

/-- Step-discretization rate condition `\eqref{eq:g-cond}`:
`∫_{(-π,π]^k} ‖g(ω) - g_T(ω)‖ dω = O(T⁻¹)`. -/
def HasDiscretizationRate (g : (Fin k → ℝ) → ℂ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℕ, 1 ≤ T →
    (∫ ω in torusIocBox k, ‖g ω - torusStepApprox T g ω‖ ∂(torusMeasure k)) ≤ C / (T : ℝ)
theorem hasDiscretizationRate_def (g : (Fin k → ℝ) → ℂ) :
    HasDiscretizationRate g ↔ ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℕ, 1 ≤ T →
      (∫ ω in torusIocBox k, ‖g ω - torusStepApprox T g ω‖ ∂(torusMeasure k)) ≤
        C / (T : ℝ) := Iff.rfl

private lemma torusStepApprox_add (T : ℕ) (g₁ g₂ : (Fin k → ℝ) → ℂ) (ω : Fin k → ℝ) :
    torusStepApprox T (fun θ ↦ g₁ θ + g₂ θ) ω =
      torusStepApprox T g₁ ω + torusStepApprox T g₂ ω := by
  classical
  simp only [torusStepApprox_def, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ ↦ by split_ifs <;> simp

private lemma torusStepApprox_smul (T : ℕ) (c : ℂ) (g : (Fin k → ℝ) → ℂ) (ω : Fin k → ℝ) :
    torusStepApprox T (fun θ ↦ c * g θ) ω = c * torusStepApprox T g ω := by
  classical
  simp only [torusStepApprox_def, mul_sum]
  exact sum_congr rfl fun _ _ ↦ by split_ifs <;> simp

theorem aestronglyMeasurable_of_isAEContinuousOnTorus {g : (Fin k → ℝ) → ℂ}
    (hg : IsAEContinuousOnTorus g) :
    AEStronglyMeasurable g ((torusMeasure k).restrict (torusBox k)) := by
  have hioo : ∀ᵐ θ ∂((torusMeasure k).restrict (torusBox k)),
      θ ∈ Set.pi Set.univ fun _ : Fin k ↦ Ioo (-Real.pi) Real.pi := by
    rw [torusMeasure_def, torusBox_def, Measure.restrict_congr_set Measure.pi_Ioc_ae_eq_pi_Icc.symm,
      Measure.restrict_congr_set Measure.pi_Ioo_ae_eq_pi_Ioc.symm]
    exact ae_restrict_mem (MeasurableSet.pi (Set.to_countable _) fun _ _ ↦ measurableSet_Ioo)
  refine aestronglyMeasurable_of_tendsto_ae atTop
    (fun T ↦ (stronglyMeasurable_torusStepApprox T g).aestronglyMeasurable) ?_
  filter_upwards [hioo, hg] with θ hθ hc
  exact tendsto_torusStepApprox_of_continuousAt (fun j ↦ hθ j trivial) hc

theorem integrableOn_of_isBoundedOnTorus_isAEContinuousOnTorus {g : (Fin k → ℝ) → ℂ}
    (hb : IsBoundedOnTorus g) (hc : IsAEContinuousOnTorus g) :
    IntegrableOn g (torusBox k) (torusMeasure k) :=
  let ⟨B, _, hB⟩ := hb.exists_nonneg
  IntegrableOn.of_bound (torusMeasure_torusBox_lt_top k)
    (aestronglyMeasurable_of_isAEContinuousOnTorus hc) B
    (ae_restrict_of_forall_mem (measurableSet_torusBox k) hB)

theorem integrableOn_torusIocBox_of_isBoundedOnTorus_isAEContinuousOnTorus
    {g : (Fin k → ℝ) → ℂ} (hb : IsBoundedOnTorus g) (hc : IsAEContinuousOnTorus g) :
    IntegrableOn g (torusIocBox k) (torusMeasure k) :=
  (integrableOn_of_isBoundedOnTorus_isAEContinuousOnTorus hb hc).mono_set
    (torusIocBox_subset_torusBox k)

theorem integrableOn_mul_of_continuous_of_isBoundedOnTorus {f g : (Fin k → ℝ) → ℂ}
    (hf : Continuous f) (hb : IsBoundedOnTorus g) (hc : IsAEContinuousOnTorus g) :
    IntegrableOn (fun θ ↦ f θ * g θ) (torusBox k) (torusMeasure k) := by
  have hm : AEStronglyMeasurable (fun θ ↦ f θ * g θ) ((torusMeasure k).restrict (torusBox k)) :=
    hf.aestronglyMeasurable.mul (aestronglyMeasurable_of_isAEContinuousOnTorus hc)
  have hcp : IsCompact (torusBox k) := isCompact_univ_pi fun _ ↦ isCompact_Icc
  obtain ⟨Bf, hBf⟩ : ∃ Bf : ℝ, ∀ θ ∈ torusBox k, ‖f θ‖ ≤ Bf := by
    rcases (hcp.image hf.norm).bddAbove with ⟨Bf, hBf⟩
    exact ⟨Bf, fun θ hθ ↦ hBf ⟨θ, hθ, rfl⟩⟩
  obtain ⟨Bg, _, hBg⟩ := hb.exists_nonneg
  exact IntegrableOn.of_bound (torusMeasure_torusBox_lt_top k) hm (Bf * Bg)
    (ae_restrict_of_forall_mem (measurableSet_torusBox k) fun θ hθ ↦
      (norm_mul_le _ _).trans (mul_le_mul (hBf θ hθ) (hBg θ hθ) (norm_nonneg _)
        ((norm_nonneg _).trans (hBf θ hθ))))

theorem HasDiscretizationRate.add {g₁ g₂ : (Fin k → ℝ) → ℂ}
    (hb₁ : IsBoundedOnTorus g₁) (hc₁ : IsAEContinuousOnTorus g₁)
    (hb₂ : IsBoundedOnTorus g₂) (hc₂ : IsAEContinuousOnTorus g₂)
    (hr₁ : HasDiscretizationRate g₁) (hr₂ : HasDiscretizationRate g₂) :
    HasDiscretizationRate (fun θ ↦ g₁ θ + g₂ θ) := by
  obtain ⟨C₁, hC₁, h₁⟩ := hr₁; obtain ⟨C₂, hC₂, h₂⟩ := hr₂
  refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, fun T hT ↦ ?_⟩
  have hint₁ : IntegrableOn (fun ω ↦ ‖g₁ ω - torusStepApprox T g₁ ω‖)
      (torusIocBox k) (torusMeasure k) :=
    ((integrableOn_torusIocBox_of_isBoundedOnTorus_isAEContinuousOnTorus hb₁ hc₁).sub
      (integrableOn_torusStepApprox T g₁)).norm
  have hint₂ : IntegrableOn (fun ω ↦ ‖g₂ ω - torusStepApprox T g₂ ω‖)
      (torusIocBox k) (torusMeasure k) :=
    ((integrableOn_torusIocBox_of_isBoundedOnTorus_isAEContinuousOnTorus hb₂ hc₂).sub
      (integrableOn_torusStepApprox T g₂)).norm
  have hint_sum : IntegrableOn (fun ω ↦ ‖(g₁ ω + g₂ ω) -
      torusStepApprox T (fun θ ↦ g₁ θ + g₂ θ) ω‖) (torusIocBox k) (torusMeasure k) :=
    (((integrableOn_torusIocBox_of_isBoundedOnTorus_isAEContinuousOnTorus
      (hb₁.add hb₂) (hc₁.add hc₂))).sub (integrableOn_torusStepApprox T _)).norm
  have hle : ∫ ω in torusIocBox k, ‖(g₁ ω + g₂ ω) -
        torusStepApprox T (fun θ ↦ g₁ θ + g₂ θ) ω‖ ∂(torusMeasure k) ≤
      ∫ ω in torusIocBox k, ‖g₁ ω - torusStepApprox T g₁ ω‖ +
        ‖g₂ ω - torusStepApprox T g₂ ω‖ ∂(torusMeasure k) :=
    setIntegral_mono hint_sum (hint₁.add hint₂) fun ω ↦ by
      rw [torusStepApprox_add, add_sub_add_comm]; exact norm_add_le _ _
  rw [integral_add hint₁ hint₂] at hle
  exact hle.trans ((add_le_add (h₁ T hT) (h₂ T hT)).trans_eq (by ring))

theorem HasDiscretizationRate.smul (c : ℂ) {g : (Fin k → ℝ) → ℂ} (hr : HasDiscretizationRate g) :
    HasDiscretizationRate (fun θ ↦ c * g θ) := by
  obtain ⟨C, hC, h⟩ := hr
  refine ⟨‖c‖ * C, mul_nonneg (norm_nonneg _) hC, fun T hT ↦ ?_⟩
  simp_rw [torusStepApprox_smul, ← mul_sub, norm_mul]
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left (h T hT) (norm_nonneg _)).trans_eq (by ring)

theorem HasDiscretizationRate.sum {ι : Type*} (s : Finset ι) {g : ι → (Fin k → ℝ) → ℂ}
    (hb : ∀ i ∈ s, IsBoundedOnTorus (g i)) (hc : ∀ i ∈ s, IsAEContinuousOnTorus (g i))
    (hr : ∀ i ∈ s, HasDiscretizationRate (g i)) :
    HasDiscretizationRate (fun θ ↦ ∑ i ∈ s, g i θ) := by
  classical
  induction s using Finset.induction with
  | empty =>
    refine ⟨0, le_rfl, fun T _ ↦ ?_⟩
    have hz : torusStepApprox T (fun _ : Fin k → ℝ ↦ (0 : ℂ)) = fun _ ↦ 0 := by
      ext ω; simp [torusStepApprox_def]
    simp [hz]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hr a (mem_insert_self a s)).add (hb a (mem_insert_self a s))
      (hc a (mem_insert_self a s)) (IsBoundedOnTorus.sum s fun i hi ↦ hb i (mem_insert_of_mem hi))
      (IsAEContinuousOnTorus.sum s fun i hi ↦ hc i (mem_insert_of_mem hi))
      (ih (fun i hi ↦ hb i (mem_insert_of_mem hi)) (fun i hi ↦ hc i (mem_insert_of_mem hi))
        (fun i hi ↦ hr i (mem_insert_of_mem hi)))

private lemma one_sub_pow_le_mul (k : ℕ) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    1 - (1 - a) ^ k ≤ (k : ℝ) * a := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1a : 0 ≤ 1 - a := sub_nonneg.mpr ha1
    have hpow : (1 - a) ^ k ≤ 1 := pow_le_one₀ h1a (by linarith)
    push_cast; rw [pow_succ']
    nlinarith [pow_nonneg h1a k]

/-- Any function `g` that is bounded and `ℓ¹`-Lipschitz on `[-π, π]^k` satisfies
`IsBoundedOnTorus`, `IsAEContinuousOnTorus`, and `HasDiscretizationRate`. -/
theorem hasDiscretizationRate_of_lipschitz {g : (Fin k → ℝ) → ℂ} {B L : ℝ} (hL : 0 ≤ L)
    (hbdd : ∀ x : Fin k → ℝ, x ∈ torusBox k → ‖g x‖ ≤ B)
    (hlip : ∀ x y : Fin k → ℝ, x ∈ torusBox k → y ∈ torusBox k →
      ‖g x - g y‖ ≤ L * ∑ j : Fin k, |x j - y j|) :
    IsBoundedOnTorus g ∧ IsAEContinuousOnTorus g ∧ HasDiscretizationRate g := by
  have hB : 0 ≤ B := (norm_nonneg (g 0)).trans
    (hbdd 0 fun _ _ ↦ ⟨neg_nonpos.mpr Real.pi_pos.le, Real.pi_pos.le⟩)
  have hcont : ContinuousOn g (torusBox k) := by
    rw [Metric.continuousOn_iff]; intro x hx ε hε
    let D : ℝ := (L + 1) * ((k : ℝ) + 1); have hD : 0 < D := by positivity
    refine ⟨ε / D, div_pos hε hD, fun y hy hxy ↦ ?_⟩; rw [dist_eq_norm]
    have hsum : ∑ j : Fin k, |y j - x j| ≤ (k : ℝ) * (ε / D) :=
      (sum_le_sum (g := fun _ : Fin k ↦ ε / D) fun j _ ↦ by
        rw [← Real.dist_eq]; exact (dist_le_pi_dist y x j).trans hxy.le).trans_eq (by simp)
    have hLD : L * (k : ℝ) < D := by dsimp [D]; nlinarith [Nat.cast_nonneg (α := ℝ) k]
    exact (hlip y x hy hx).trans_lt ((mul_le_mul_of_nonneg_left hsum hL).trans_lt
      (by
        rw [← mul_assoc]
        exact (mul_lt_mul_of_pos_right hLD (div_pos hε hD)).trans_eq
          (mul_div_cancel₀ _ hD.ne')))
  have hae : IsAEContinuousOnTorus g := by
    have hioo : ∀ᵐ θ ∂((torusMeasure k).restrict (torusBox k)),
        θ ∈ Set.pi Set.univ fun _ : Fin k ↦ Ioo (-Real.pi) Real.pi := by
      rw [torusMeasure_def, torusBox_def,
        Measure.restrict_congr_set Measure.pi_Ioc_ae_eq_pi_Icc.symm,
        Measure.restrict_congr_set Measure.pi_Ioo_ae_eq_pi_Ioc.symm]
      exact ae_restrict_mem (MeasurableSet.pi (Set.to_countable _) fun _ _ ↦ measurableSet_Ioo)
    filter_upwards [hioo] with θ hθ
    exact hcont.continuousAt (mem_of_superset
      ((isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo).mem_nhds hθ)
      fun _ hx j _ ↦ Ioo_subset_Icc_self (hx j trivial))
  have hrate : HasDiscretizationRate g := by
    classical
    let C : ℝ := (2 * Real.pi) ^ k * (L * (k : ℝ) * (2 * Real.pi) + 2 * B * (k : ℝ))
    refine ⟨C, by positivity, fun T hT ↦ ?_⟩
    have hT_pos : (0 : ℝ) < T := by exact_mod_cast hT
    let topθ : ℝ := angularFourierFreq T ((T / 2 : ℕ) : ℤ)
    let gridInt : Finset ℝ := (angularFourierGrid T).erase topθ
    have htop_mem : topθ ∈ angularFourierGrid T :=
      Finset.mem_image_of_mem _ ((mem_fourierGridIdx_iff hT).mpr (by omega))
    have hgridInt_card : gridInt.card = T - 1 := by
      rw [card_erase_of_mem htop_mem, card_angularFourierGrid]
    let G_int : Finset (Fin k → ℝ) := Fintype.piFinset fun _ ↦ gridInt
    have hG_sub (x : Fin k → ℝ) (hx : x ∈ G_int) :
        x ∈ Fintype.piFinset fun _ : Fin k ↦ angularFourierGrid T :=
      Fintype.mem_piFinset.mpr fun j ↦ erase_subset _ _ (Fintype.mem_piFinset.mp hx j)
    have hcell_sub {x : Fin k → ℝ} (hx : x ∈ G_int) : torusGridCell T x ⊆ torusIocBox k := by
      intro ω hω j _
      obtain ⟨ℓ, hℓ, hxj⟩ := Finset.mem_image.mp (erase_subset _ _ (Fintype.mem_piFinset.mp hx j))
      rw [mem_fourierGridIdx_iff hT] at hℓ
      have hne : ℓ ≠ ((T / 2 : ℕ) : ℤ) := fun hEq ↦
        (mem_erase.mp (Fintype.mem_piFinset.mp hx j)).1 (by rw [← hxj, hEq])
      have h2l : 2 * ℓ + 2 ≤ (T : ℤ) := by omega
      have hω1 : -Real.pi < ω j :=
        ((mem_angularFourierGrid_iff hT).mp (erase_subset _ _
          (Fintype.mem_piFinset.mp hx j))).1.1.trans (hω j).1
      have hω2 : ω j ≤ Real.pi := (hω j).2.trans <| by
        rw [← hxj, angularFourierFreq_def, ← add_div, div_le_iff₀ hT_pos]
        have h2lr : 2 * (ℓ : ℝ) + 2 ≤ (T : ℝ) := by exact_mod_cast h2l
        nlinarith [Real.pi_pos]
      exact ⟨hω1, hω2⟩
    let U : Set (Fin k → ℝ) := ⋃ x ∈ G_int, torusGridCell T x
    have hU_sub : U ⊆ torusIocBox k := iUnion₂_subset fun _ hx ↦ hcell_sub hx
    have hU_meas : MeasurableSet U :=
      MeasurableSet.biUnion (Finset.countable_toSet G_int) fun x _ ↦ measurableSet_torusGridCell T x
    have hG_card : G_int.card = (T - 1) ^ k := by
      dsimp only [G_int]
      rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, hgridInt_card]
    have hU_vol : (torusMeasure k).real U =
        ((T - 1 : ℕ) : ℝ) ^ k * (2 * Real.pi / (T : ℝ)) ^ k := by
      rw [measureReal_def, measure_biUnion_finset (fun x hx y hy hxy ↦
        pairwiseDisjoint_torusGridCell hT (hG_sub x hx) (hG_sub y hy) hxy)
        (fun x _ ↦ measurableSet_torusGridCell T x)]
      simp only [torusMeasure_def, volume_torusGridCell hT, sum_const, nsmul_eq_mul, hG_card]
      rw [← Nat.cast_pow, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
        ENNReal.toReal_ofReal (by positivity)]
    have hIoc_lt : torusMeasure k (torusIocBox k) < ∞ := torusMeasure_torusIocBox_lt_top k
    have hC_vol : (torusMeasure k).real (torusIocBox k \ U) ≤
        (k : ℝ) * (2 * Real.pi) ^ k / (T : ℝ) := by
      rw [measureReal_sdiff hU_sub hU_meas hIoc_lt.ne, torusMeasure_torusIocBox_real, hU_vol]
      have hpow : ((T - 1 : ℕ) : ℝ) ^ k * (2 * Real.pi / (T : ℝ)) ^ k =
          (1 - (T : ℝ)⁻¹) ^ k * (2 * Real.pi) ^ k := by
        rw [← mul_pow, ← mul_pow]; congr 1
        rw [Nat.cast_sub hT, Nat.cast_one]; field_simp [hT_pos.ne']
      rw [hpow, show (2 * Real.pi) ^ k - (1 - (T : ℝ)⁻¹) ^ k * (2 * Real.pi) ^ k =
          (1 - (1 - (T : ℝ)⁻¹) ^ k) * (2 * Real.pi) ^ k by ring]
      refine (mul_le_mul_of_nonneg_right
        (one_sub_pow_le_mul k (by positivity) (inv_le_one_of_one_le₀ (by exact_mod_cast hT)))
        (by positivity)).trans_eq (by ring)
    have hint_f : IntegrableOn (fun ω ↦ ‖g ω - torusStepApprox T g ω‖)
        (torusIocBox k) (torusMeasure k) :=
      ((integrableOn_torusIocBox_of_isBoundedOnTorus_isAEContinuousOnTorus ⟨B, hbdd⟩ hae).sub
        (integrableOn_torusStepApprox T g)).norm
    have hpt : ∀ ω ∈ torusIocBox k, ‖g ω - torusStepApprox T g ω‖ ≤
        L * (k : ℝ) * (2 * Real.pi) * (T : ℝ)⁻¹ +
          (torusIocBox k \ U).indicator (fun _ ↦ 2 * B) ω := fun ω hω ↦ by
      by_cases hωU : ω ∈ U
      · obtain ⟨x, hx, hωx⟩ := Set.mem_iUnion₂.mp hωU
        rw [Set.indicator_of_notMem (s := torusIocBox k \ U) (fun h ↦ h.2 hωU), add_zero,
          torusStepApprox_eq_of_mem hT g (hG_sub x hx) hωx]
        refine (hlip ω x (torusIocBox_subset_torusBox k hω) fun j _ ↦ Ioc_subset_Icc_self
          ((mem_angularFourierGrid_iff hT).mp (Fintype.mem_piFinset.mp (hG_sub x hx) j)).1).trans ?_
        have hsum_le : ∑ j : Fin k, |ω j - x j| ≤ (k : ℝ) * (2 * Real.pi) * (T : ℝ)⁻¹ :=
          (sum_le_sum (g := fun _ : Fin k ↦ 2 * Real.pi / (T : ℝ)) fun j _ ↦ by
            rw [abs_of_pos (sub_pos.mpr (hωx j).1)]; linarith [(hωx j).2]).trans_eq
            (by simp; ring)
        exact (mul_le_mul_of_nonneg_left hsum_le hL).trans_eq (by ring)
      · rw [Set.indicator_of_mem (s := torusIocBox k \ U) ⟨hω, hωU⟩]
        have hg_le := hbdd ω (torusIocBox_subset_torusBox k hω)
        have hstep_le := torusStepApprox_norm_le T g hB (fun x hx ↦ hbdd x fun j _ ↦ hx j) ω
        have htri := (norm_sub_le (g ω) (torusStepApprox T g ω)).trans (add_le_add hg_le hstep_le)
        exact htri.trans (le_add_of_nonneg_of_le (by positivity) (by linarith))
    have hdiff_meas : MeasurableSet (torusIocBox k \ U) :=
      (measurableSet_torusIocBox k).diff hU_meas
    have hint_maj : IntegrableOn (fun ω ↦ L * (k : ℝ) * (2 * Real.pi) * (T : ℝ)⁻¹ +
        (torusIocBox k \ U).indicator (fun _ ↦ 2 * B) ω) (torusIocBox k) (torusMeasure k) :=
      (integrableOn_const hIoc_lt.ne).add
        ((integrableOn_const hIoc_lt.ne).indicator hdiff_meas)
    refine (setIntegral_mono_on hint_f hint_maj (measurableSet_torusIocBox k) hpt).trans ?_
    rw [integral_add (integrableOn_const hIoc_lt.ne)
        ((integrableOn_const hIoc_lt.ne).indicator hdiff_meas),
      integral_indicator hdiff_meas, setIntegral_const, setIntegral_const, smul_eq_mul,
      smul_eq_mul, torusMeasure_torusIocBox_real, measureReal_def,
      Measure.restrict_apply hdiff_meas, Set.inter_eq_left.mpr Set.sdiff_subset, ← measureReal_def]
    refine (add_le_add le_rfl (mul_le_mul_of_nonneg_right hC_vol (by linarith))).trans_eq ?_
    dsimp only [C]; ring
  exact ⟨⟨B, hbdd⟩, hae, hrate⟩

end WeightClasses

/-! ### 3. Polyspectral Mean, Estimator, `L^p` Bounds, and Symmetry -/
section PolyspectralMeanAndEst

/-- `k`-th order polyspectral mean `M_g(f_k) = ∫_{[-π, π]^k} f_k(θ) g(θ) dθ` (`\eqref{psp-m}`). -/
noncomputable def polyspectralMean {k : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (X : ℤ → Ω → ℝ) (P : Measure Ω) (g : (Fin k → ℝ) → ℂ) : ℂ :=
  ∫ θ in torusBox k, polyspectralDensity X P θ * g θ ∂(torusMeasure k)

theorem polyspectralMean_def {k : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (X : ℤ → Ω → ℝ) (P : Measure Ω) (g : (Fin k → ℝ) → ℂ) :
    polyspectralMean X P g =
      ∫ θ in torusBox k, polyspectralDensity X P θ * g θ ∂(torusMeasure k) := rfl

theorem polyspectralMean_eq_Ioc {k : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (X : ℤ → Ω → ℝ) (P : Measure Ω) (g : (Fin k → ℝ) → ℂ) :
    polyspectralMean X P g =
      ∫ θ in torusIocBox k, polyspectralDensity X P θ * g θ ∂(torusMeasure k) :=
  (setIntegral_congr_set (torusIocBox_ae_eq_torusBox k)).symm

theorem polyspectralMean_eq_restrict_nonResonant {k : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (X : ℤ → Ω → ℝ) (P : Measure Ω) (g : (Fin k → ℝ) → ℂ) :
    polyspectralMean X P g =
      ∫ θ in torusBox k,
        polyspectralDensity X P θ * g θ * (nonResonantIndicator θ : ℂ) ∂(torusMeasure k) := by
  refine setIntegral_congr_ae (measurableSet_torusBox k) ?_
  have hae : ∀ᵐ θ ∂torusMeasure k, θ ∈ torusBox k → isNonResonantFreq θ := by
    rw [ae_iff]
    simpa only [not_imp, torusMeasure_def, torusBox_def, Set.mem_pi, Set.mem_univ, true_implies]
      using volume_pi_Icc_not_isNonResonantFreq_zero k
  filter_upwards [hae] with θ hθ hθ_box
  simp [hθ hθ_box]

theorem polyspectralMean_add {k : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (X : ℤ → Ω → ℝ) (P : Measure Ω) {g₁ g₂ : (Fin k → ℝ) → ℂ}
    (hsum : Summable fun h : Fin k → ℤ ↦ |autocumulant X P h|)
    (hb₁ : IsBoundedOnTorus g₁) (hc₁ : IsAEContinuousOnTorus g₁)
    (hb₂ : IsBoundedOnTorus g₂) (hc₂ : IsAEContinuousOnTorus g₂) :
    polyspectralMean X P (fun θ ↦ g₁ θ + g₂ θ) =
      polyspectralMean X P g₁ + polyspectralMean X P g₂ := by
  simp only [polyspectralMean_def, mul_add]
  have hf := continuous_polyspectralDensity hsum
  exact integral_add (integrableOn_mul_of_continuous_of_isBoundedOnTorus hf hb₁ hc₁)
    (integrableOn_mul_of_continuous_of_isBoundedOnTorus hf hb₂ hc₂)

theorem polyspectralMean_smul {k : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (X : ℤ → Ω → ℝ) (P : Measure Ω) (c : ℂ) (g : (Fin k → ℝ) → ℂ) :
    polyspectralMean X P (fun θ ↦ c * g θ) = c * polyspectralMean X P g := by
  simp only [polyspectralMean_def, show ∀ θ, polyspectralDensity X P θ * (c * g θ) =
    c * (polyspectralDensity X P θ * g θ) by intro θ; ring, integral_const_mul]

/-- Under Hermitian symmetry `\eqref{eq:sym-g}`, `M_g(f_k)` is real (`conj M_g(f_k) = M_g(f_k)`).
-/
theorem polyspectralMean_conj_eq {k : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (X : ℤ → Ω → ℝ) (P : Measure Ω) {g : (Fin k → ℝ) → ℂ} (hg : IsHermitianWeight g) :
    conj (polyspectralMean X P g) = polyspectralMean X P g := by
  rw [polyspectralMean_def, ← integral_conj]
  have hneg_mp : MeasurePreserving (fun θ : Fin k → ℝ ↦ -θ) (torusMeasure k) (torusMeasure k) :=
    measurePreserving_pi _ _ fun _ ↦ Measure.measurePreserving_neg volume
  have heq : (∫ θ in torusBox k, conj (polyspectralDensity X P θ * g θ) ∂(torusMeasure k)) =
      ∫ θ in (fun θ : Fin k → ℝ ↦ -θ) ⁻¹' torusBox k,
        conj (polyspectralDensity X P (-θ) * g (-θ)) ∂(torusMeasure k) :=
    (hneg_mp.setIntegral_preimage_emb (MeasurableEquiv.neg (Fin k → ℝ)).measurableEmbedding
      (fun θ ↦ conj (polyspectralDensity X P θ * g θ)) (torusBox k)).symm
  rw [heq, torusBox_neg_preimage]
  refine setIntegral_congr_fun (measurableSet_torusBox k) fun θ _ ↦ ?_
  rw [map_mul, conj_polyspectralDensity, hg.conj_neg, neg_neg]

theorem polyspectralMean_im_eq_zero {k : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (X : ℤ → Ω → ℝ) (P : Measure Ω) {g : (Fin k → ℝ) → ℂ} (hg : IsHermitianWeight g) :
    (polyspectralMean X P g).im = 0 :=
  Complex.conj_eq_iff_im.mp (polyspectralMean_conj_eq X P hg)

/-- Polyspectral mean estimator `\widehat{M_g(f_k)}` (`\eqref{eq:polyHat}`). -/
noncomputable def polyspectralMeanEst {k : ℕ} {Ω : Type*} (T : ℕ)
    (X : ℤ → Ω → ℝ) (g : (Fin k → ℝ) → ℂ) (ω : Ω) : ℂ :=
  ((2 * Real.pi / (T : ℝ)) ^ k : ℂ) *
    ∑ θ ∈ Fintype.piFinset (fun _ : Fin k ↦ angularFourierGrid T),
      higherPeriodogram T k X θ ω * g θ * (nonResonantIndicator θ : ℂ)

theorem polyspectralMeanEst_def {k : ℕ} {Ω : Type*} (T : ℕ) (X : ℤ → Ω → ℝ)
    (g : (Fin k → ℝ) → ℂ) (ω : Ω) :
    polyspectralMeanEst T X g ω = ((2 * Real.pi / (T : ℝ)) ^ k : ℂ) *
      ∑ θ ∈ Fintype.piFinset (fun _ : Fin k ↦ angularFourierGrid T),
        higherPeriodogram T k X θ ω * g θ * (nonResonantIndicator θ : ℂ) := rfl

@[simp] theorem polyspectralMeanEst_zero {k : ℕ} {Ω : Type*} (X : ℤ → Ω → ℝ)
    (g : (Fin k → ℝ) → ℂ) (hk : 1 ≤ k) (ω : Ω) :
    polyspectralMeanEst 0 X g ω = 0 := by
  simp only [polyspectralMeanEst_def, Nat.cast_zero, div_zero, zero_pow (by omega : k ≠ 0),
    ofReal_zero, zero_mul]

theorem polyspectralMeanEst_eq_sum_sampleDFT {k T : ℕ} {Ω : Type*} (X : ℤ → Ω → ℝ)
    (g : (Fin k → ℝ) → ℂ) (ω : Ω) :
    polyspectralMeanEst T X g ω =
      ((2 * Real.pi : ℂ) ^ k) / (T : ℂ) ^ (k + 1) *
        ∑ θ ∈ Fintype.piFinset (fun _ : Fin k ↦ angularFourierGrid T),
          (∏ j : Fin (k + 1), sampleDFT T X (zeroSumAugment θ j) ω) * g θ *
            (nonResonantIndicator θ : ℂ) := by
  rcases eq_or_ne T 0 with rfl | hT
  · rcases eq_or_ne k 0 with rfl | hk
    · simp [polyspectralMeanEst_def, higherPeriodogram_def]
    · simp [polyspectralMeanEst_def, zero_pow hk]
  · simp only [polyspectralMeanEst_def, higherPeriodogram_def, mul_assoc, ← mul_sum,
      ofReal_natCast, div_pow, pow_succ]
    ring

theorem polyspectralMeanEst_add {k T : ℕ} {Ω : Type*} (X : ℤ → Ω → ℝ)
    (g₁ g₂ : (Fin k → ℝ) → ℂ) (ω : Ω) :
    polyspectralMeanEst T X (fun θ ↦ g₁ θ + g₂ θ) ω =
      polyspectralMeanEst T X g₁ ω + polyspectralMeanEst T X g₂ ω := by
  simp only [polyspectralMeanEst_def, ← mul_add, ← sum_add_distrib]
  congr 1; exact sum_congr rfl fun _ _ ↦ by ring

theorem polyspectralMeanEst_smul {k T : ℕ} {Ω : Type*} (X : ℤ → Ω → ℝ)
    (c : ℂ) (g : (Fin k → ℝ) → ℂ) (ω : Ω) :
    polyspectralMeanEst T X (fun θ ↦ c * g θ) ω = c * polyspectralMeanEst T X g ω := by
  rw [polyspectralMeanEst_def, polyspectralMeanEst_def, mul_left_comm]
  congr 1; rw [mul_sum]
  exact sum_congr rfl fun _ _ ↦ by ring

theorem polyspectralMeanEst_sum {ι : Type*} {k T : ℕ} {Ω : Type*} (s : Finset ι)
    (X : ℤ → Ω → ℝ) (g : ι → (Fin k → ℝ) → ℂ) (ω : Ω) :
    polyspectralMeanEst T X (fun θ ↦ ∑ i ∈ s, g i θ) ω =
      ∑ i ∈ s, polyspectralMeanEst T X (g i) ω := by
  classical
  induction s using Finset.induction with
  | empty => simp [polyspectralMeanEst_def]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha, polyspectralMeanEst_add, ih]

/-! #### `L^p` Integrability and Symmetry of `polyspectralMeanEst` -/
section LpAndSymmetry

theorem aestronglyMeasurable_sampleDFT {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℤ → Ω → ℝ} (hX : ∀ t : ℤ, AEStronglyMeasurable (X t) P) (T : ℕ) (θ : ℝ) :
    AEStronglyMeasurable (sampleDFT T X θ) P := by
  rw [show sampleDFT T X θ = fun ω ↦ ∑ t ∈ Icc 1 T, (X t ω : ℂ) * cexp (-I * ↑θ * ↑t) from
    funext fun ω ↦ sampleDFT_def T X θ ω]
  exact Finset.aestronglyMeasurable_fun_sum _ fun t _ ↦
    (Complex.continuous_ofReal.comp_aestronglyMeasurable (hX t)).mul_const _

theorem memLp_sampleDFT {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : ℝ≥0∞}
    {X : ℤ → Ω → ℝ} (hX : ∀ t : ℤ, MemLp (X t) p P) (T : ℕ) (θ : ℝ) :
    MemLp (sampleDFT T X θ) p P := by
  rw [show sampleDFT T X θ = fun ω ↦ ∑ t ∈ Icc 1 T, (X t ω : ℂ) * cexp (-I * ↑θ * ↑t) from
    funext fun ω ↦ sampleDFT_def T X θ ω]
  exact memLp_finsetSum _ fun t _ ↦ ((hX t).ofReal (K := ℂ)).mul_const _

theorem memLp_higherPeriodogram {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {k : ℕ} {r : ℕ} (hr : 1 ≤ r) {X : ℤ → Ω → ℝ}
    (hX : ∀ t : ℤ, MemLp (X t) ((r * (k + 1) : ℕ) : ℝ≥0∞) P) (T : ℕ) (θ : Fin k → ℝ) :
    MemLp (higherPeriodogram T k X θ) (r : ℝ≥0∞) P := by
  rw [show higherPeriodogram T k X θ = fun ω ↦
      ((T : ℂ)⁻¹) * ∏ j : Fin (k + 1), sampleDFT T X (zeroSumAugment θ j) ω from
    funext fun ω ↦ higherPeriodogram_def T k X θ ω]
  refine MemLp.const_mul ?_ _
  have hsum_inv : ((r : ℝ≥0∞))⁻¹ = ∑ _j : Fin (k + 1), (((r * (k + 1) : ℕ) : ℝ≥0∞))⁻¹ := by
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul,
      ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr (by omega)))
        (Or.inl (ENNReal.natCast_ne_top _)), mul_comm, mul_assoc,
      ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k))
        (ENNReal.natCast_ne_top _), mul_one]
  have hinv_eq : (r : ℝ≥0∞) = (∑ _j : Fin (k + 1), (((r * (k + 1) : ℕ) : ℝ≥0∞))⁻¹)⁻¹ := by
    rw [← hsum_inv, inv_inv]
  rw [hinv_eq]
  exact MemLp.fun_prod fun j _ ↦ memLp_sampleDFT hX T (zeroSumAugment θ j)

theorem memLp_polyspectralMeanEst {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {k r : ℕ} (hr : 1 ≤ r) {X : ℤ → Ω → ℝ}
    (hX : ∀ t : ℤ, MemLp (X t) ((r * (k + 1) : ℕ) : ℝ≥0∞) P) (T : ℕ)
    (g : (Fin k → ℝ) → ℂ) :
    MemLp (polyspectralMeanEst T X g) (r : ℝ≥0∞) P := by
  rw [show polyspectralMeanEst T X g = fun ω ↦ ((2 * Real.pi / (T : ℝ)) ^ k : ℂ) *
      ∑ θ ∈ Fintype.piFinset (fun _ : Fin k ↦ angularFourierGrid T),
        higherPeriodogram T k X θ ω * g θ * (nonResonantIndicator θ : ℂ) from
    funext fun ω ↦ polyspectralMeanEst_def T X g ω]
  exact (memLp_finsetSum _ fun θ _ ↦
    ((memLp_higherPeriodogram hr hX T θ).mul_const _).mul_const _).const_mul _

theorem integrable_polyspectralMeanEst {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {k : ℕ} {X : ℤ → Ω → ℝ}
    (hX : IsMomentStationaryUpTo (k + 1) X P) (T : ℕ) (g : (Fin k → ℝ) → ℂ) :
    Integrable (polyspectralMeanEst T X g) P := by
  rw [← memLp_one_iff_integrable]
  simpa using memLp_polyspectralMeanEst (r := 1) le_rfl (fun t ↦ by simpa using hX.memLp t) T g

theorem aestronglyMeasurable_polyspectralMeanEst {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {k r : ℕ} (hr : 1 ≤ r) {X : ℤ → Ω → ℝ}
    (hX : ∀ t : ℤ, MemLp (X t) ((r * (k + 1) : ℕ) : ℝ≥0∞) P) (T : ℕ)
    (g : (Fin k → ℝ) → ℂ) :
    AEStronglyMeasurable (polyspectralMeanEst T X g) P :=
  (memLp_polyspectralMeanEst hr hX T g).aestronglyMeasurable

theorem memLp_re_polyspectralMeanEst {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {k r : ℕ} (hr : 1 ≤ r) {X : ℤ → Ω → ℝ}
    (hX : ∀ t : ℤ, MemLp (X t) ((r * (k + 1) : ℕ) : ℝ≥0∞) P) (T : ℕ)
    (g : (Fin k → ℝ) → ℂ) :
    MemLp (fun ω ↦ (polyspectralMeanEst T X g ω).re) (r : ℝ≥0∞) P :=
  Complex.reCLM.comp_memLp' (memLp_polyspectralMeanEst hr hX T g)

private lemma neg_mem_angularFourierGrid_of_ne_pi {T : ℕ} (hT : 1 ≤ T) {θ : ℝ}
    (hθ : θ ∈ angularFourierGrid T) (hne : θ ≠ Real.pi) : -θ ∈ angularFourierGrid T := by
  obtain ⟨hIoc, ℓ, rfl⟩ := (mem_angularFourierGrid_iff hT).mp hθ
  refine (mem_angularFourierGrid_iff hT).mpr ⟨⟨?_, ?_⟩, -ℓ, (angularFourierFreq_neg T ℓ).symm⟩
  · have hlt : angularFourierFreq T ℓ < Real.pi := lt_of_le_of_ne hIoc.2 hne
    linarith
  · linarith [hIoc.1]

private lemma pi_notMem_angularFourierGrid_of_odd {T : ℕ} (hT : 1 ≤ T) (hodd : Odd T) :
    Real.pi ∉ angularFourierGrid T := by
  intro hpi
  obtain ⟨_, ℓ, hℓ⟩ := (mem_angularFourierGrid_iff hT).mp hpi
  have hT_ne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [angularFourierFreq_def, eq_div_iff hT_ne] at hℓ
  have h2l : (2 : ℤ) * ℓ = (T : ℤ) := Int.cast_injective (α := ℝ) <| by
    push_cast
    exact mul_right_cancel₀ Real.pi_ne_zero (by linarith)
  exact Nat.not_odd_iff_even.mpr ⟨ℓ.toNat, by omega⟩ hodd

private lemma higherPeriodogram_neg_sub_term {k T : ℕ} {Ω : Type*} (X : ℤ → Ω → ℝ)
    (g : (Fin k → ℝ) → ℂ) (hg : IsHermitianWeight g) (θ : Fin k → ℝ) (ω : Ω) :
    higherPeriodogram T k X (-θ) ω * g (-θ) * (nonResonantIndicator (-θ) : ℂ) =
      conj (higherPeriodogram T k X θ ω * g θ * (nonResonantIndicator θ : ℂ)) := by
  simp only [map_mul, conj_higherPeriodogram, hg.neg_eq_conj, nonResonantIndicator_neg,
    conj_ofReal]

/-- For odd sample size `T` and Hermitian weight `g`, `polyspectralMeanEst` is purely real. -/
theorem polyspectralMeanEst_odd_T_im_eq_zero {k T : ℕ} {Ω : Type*} (hodd : Odd T)
    (X : ℤ → Ω → ℝ) {g : (Fin k → ℝ) → ℂ} (hg : IsHermitianWeight g) (ω : Ω) :
    (polyspectralMeanEst T X g ω).im = 0 := by
  rcases eq_or_ne T 0 with rfl | hT0
  · exact absurd hodd (by decide)
  have hT : 1 ≤ T := Nat.pos_of_ne_zero hT0
  have hconj : conj ((2 * Real.pi / (T : ℝ)) ^ k : ℂ) = ((2 * Real.pi / (T : ℝ)) ^ k : ℂ) := by
    simp [map_ofNat]
  rw [← Complex.conj_eq_iff_im, polyspectralMeanEst_def, map_mul, hconj, map_sum]
  congr 1
  have hmem : ∀ θ ∈ Fintype.piFinset (fun _ : Fin k ↦ angularFourierGrid T),
      -θ ∈ Fintype.piFinset (fun _ : Fin k ↦ angularFourierGrid T) := fun θ hθ ↦
    Fintype.mem_piFinset.mpr fun j ↦ neg_mem_angularFourierGrid_of_ne_pi hT
      (Fintype.mem_piFinset.mp hθ j) fun hpi ↦
      pi_notMem_angularFourierGrid_of_odd hT hodd (hpi ▸ Fintype.mem_piFinset.mp hθ j)
  exact Finset.sum_bij (fun θ _ ↦ -θ) hmem (fun _ _ _ _ h ↦ neg_injective h)
    (fun θ hθ ↦ ⟨-θ, hmem θ hθ, neg_neg θ⟩)
    (fun θ _ ↦ (higherPeriodogram_neg_sub_term X g hg θ ω).symm)

/-- Exact decomposition showing `Im(polyspectralMeanEst)` arises solely from the boundary slice
`{θ ∈ F_T^k | ∃ j, θ j = π}`. -/
theorem polyspectralMeanEst_im_eq_boundary {k T : ℕ} {Ω : Type*} (hT : 1 ≤ T)
    (X : ℤ → Ω → ℝ) {g : (Fin k → ℝ) → ℂ} (hg : IsHermitianWeight g) (ω : Ω) :
    (polyspectralMeanEst T X g ω).im =
      (((2 * Real.pi / (T : ℝ)) ^ k : ℂ) *
        ∑ θ ∈ (Fintype.piFinset fun _ : Fin k ↦ angularFourierGrid T).filter
            (fun θ ↦ ∃ j : Fin k, θ j = Real.pi),
          higherPeriodogram T k X θ ω * g θ * (nonResonantIndicator θ : ℂ)).im := by
  let G := Fintype.piFinset (fun _ : Fin k ↦ angularFourierGrid T)
  let Gint := G.filter fun θ ↦ ¬ ∃ j : Fin k, θ j = Real.pi
  let Gbnd := G.filter fun θ ↦ ∃ j : Fin k, θ j = Real.pi
  let f : (Fin k → ℝ) → ℂ := fun θ ↦
    higherPeriodogram T k X θ ω * g θ * (nonResonantIndicator θ : ℂ)
  have hsplit : ∑ θ ∈ G, f θ = (∑ θ ∈ Gint, f θ) + ∑ θ ∈ Gbnd, f θ := by
    rw [← sum_filter_add_sum_filter_not G (fun θ ↦ ∃ j : Fin k, θ j = Real.pi) f, add_comm]
  have hmem : ∀ θ ∈ Gint, -θ ∈ Gint := fun θ hθ ↦ by
    obtain ⟨hθG, hnot⟩ := mem_filter.mp hθ
    push Not at hnot
    refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun j ↦
      neg_mem_angularFourierGrid_of_ne_pi hT (Fintype.mem_piFinset.mp hθG j) (hnot j), ?_⟩
    rintro ⟨j, hj⟩
    rw [Pi.neg_apply] at hj
    have hneg_mem := ((mem_angularFourierGrid_iff hT).mp (Fintype.mem_piFinset.mp hθG j)).1.1
    have : θ j = -Real.pi := by linarith
    linarith
  have hint_real : conj (∑ θ ∈ Gint, f θ) = ∑ θ ∈ Gint, f θ := by
    rw [map_sum]
    exact Finset.sum_bij (fun θ _ ↦ -θ) hmem (fun _ _ _ _ h ↦ neg_injective h)
      (fun θ hθ ↦ ⟨-θ, hmem θ hθ, neg_neg θ⟩)
      (fun θ _ ↦ (higherPeriodogram_neg_sub_term X g hg θ ω).symm)
  have hconj : conj ((2 * Real.pi / (T : ℝ)) ^ k : ℂ) = ((2 * Real.pi / (T : ℝ)) ^ k : ℂ) := by
    simp [map_ofNat]
  have hint_im : (((2 * Real.pi / (T : ℝ)) ^ k : ℂ) * ∑ θ ∈ Gint, f θ).im = 0 := by
    rw [← Complex.conj_eq_iff_im, map_mul, hconj, hint_real]
  rw [polyspectralMeanEst_def]
  change (((2 * Real.pi / (T : ℝ)) ^ k : ℂ) * ∑ θ ∈ G, f θ).im = _
  rw [hsplit, mul_add, Complex.add_im, hint_im, zero_add]

end LpAndSymmetry
end PolyspectralMeanAndEst

end Papers.arxiv_2410_15187
