module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Brennecke, Adrien Schertzer, "On
   the Replica Symmetry of a Variant of the Sherrington-Kirkpatrick Spin Glass",
   arXiv:2412.04336, https://arxiv.org/abs/2412.04336, DOI: https://doi.org/10.1214/25-ecp697.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.SpinGlassConformalKPZ.ParisiFormula
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Bolthausen's Quartic-Corrected Sherrington–Kirkpatrick Toy Model: Core Definitions

Core probability measures, observables, phase sets, binary entropy rate function, critical
magnetization threshold, and magnetization-slice partition decompositions for Christian Brennecke
and Adrien Schertzer, *On the Replica Symmetry of a Variant of the Sherrington-Kirkpatrick Spin
Glass* (`main.tex`).

## Main declarations

- **Spin measure & expectation**: `Papers.arxiv_2412_04336.bolthausenSpinWeight`,
  `Papers.arxiv_2412_04336.bolthausenBaseMeasure`,
  `Papers.arxiv_2412_04336.bolthausenSpinExpect`,
  `Papers.arxiv_2412_04336.sum_bolthausenSpinWeight`,
  `Papers.arxiv_2412_04336.integral_bolthausenBaseMeasure`.
- **Disorder, Hamiltonian & partition function**:
  `Papers.arxiv_2412_04336.bolthausenCouplingMeasure`,
  `Papers.arxiv_2412_04336.map_scale_skCouplingMeasure`,
  `Papers.arxiv_2412_04336.bolthausenHamiltonian`,
  `Papers.arxiv_2412_04336.integral_exp_bolthausenHamiltonian`,
  `Papers.arxiv_2412_04336.bolthausenPartition`,
  `Papers.arxiv_2412_04336.integral_bolthausenPartition`,
  `Papers.arxiv_2412_04336.integrable_log_bolthausenPartition`.
- **Phase sets & critical magnetization**: `Papers.arxiv_2412_04336.bolthausenHighTempSet`,
  `Papers.arxiv_2412_04336.bolthausenATSet`,
  `Papers.arxiv_2412_04336.bolthausenATSet_eq_Icc`,
  `Papers.arxiv_2412_04336.bolthausenBinaryEntropy`,
  `Papers.arxiv_2412_04336.bolthausenCriticalMag`,
  `Papers.arxiv_2412_04336.existsUnique_bolthausenCriticalMag`,
  `Papers.arxiv_2412_04336.bolthausenBinaryEntropy_lt_quarter_iff`,
  `Papers.arxiv_2412_04336.bolthausenCriticalMag_lt_nine_tenths`.
- **Magnetization slice & restricted partition functions**:
  `Papers.arxiv_2412_04336.bolthausenSampleMag`,
  `Papers.arxiv_2412_04336.sum_centered_sq_eq`,
  `Papers.arxiv_2412_04336.bolthausenMagSlice`,
  `Papers.arxiv_2412_04336.bolthausenRestrictedPartition`,
  `Papers.arxiv_2412_04336.bolthausenComplPartition`,
  `Papers.arxiv_2412_04336.bolthausenPartition_eq_add_compl`,
  `Papers.arxiv_2412_04336.bolthausenRestrictedFreeEnergy`.

## Source correspondence

In `main.tex`:
- `\label{eq:model}` (lines 119–120, 151, 154–155): `bolthausenSpinWeight`, `bolthausenBaseMeasure`,
  `bolthausenSpinExpect`, `bolthausenCouplingMeasure`, `bolthausenHamiltonian`,
  `bolthausenPartition`.
- `\label{eq:setRSm}`, `\label{eq:setATm}`: `bolthausenHighTempSet`,
  `bolthausenATSet`.
- `\label{eq:bient}`, `\label{thm:main}`: `bolthausenBinaryEntropy`,
  `existsUnique_bolthausenCriticalMag`, `bolthausenCriticalMag`.
- Lines 152, 160–161, 216, 234: `bolthausenSampleMag`, `sum_centered_sq_eq`, `bolthausenMagSlice`,
  `bolthausenRestrictedPartition`, `bolthausenComplPartition`, `bolthausenRestrictedFreeEnergy`.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2412_04336

/-! ### Spin weights, product base measure, and spin expectation -/

/-- Product spin weight $p_m(\sigma) = \prod_{i=1}^N \frac{1 + m \sigma_i}{2}$. -/
noncomputable def bolthausenSpinWeight (N : ℕ) (m : ℝ) (σ : Fin N → Bool) : ℝ :=
  ∏ i : Fin N, ((1 + m * isingSpin (σ i)) / 2)

/-- Definitional unfolding of `bolthausenSpinWeight`. -/
theorem bolthausenSpinWeight_def (N : ℕ) (m : ℝ) (σ : Fin N → Bool) :
    bolthausenSpinWeight N m σ = ∏ i : Fin N, ((1 + m * isingSpin (σ i)) / 2) := rfl

@[simp, grind =] theorem bolthausenSpinWeight_zero_size (m : ℝ) (σ : Fin 0 → Bool) :
    bolthausenSpinWeight 0 m σ = 1 := by simp [bolthausenSpinWeight_def]

@[simp, grind =] theorem bolthausenSpinWeight_flipConfig (N : ℕ) (m : ℝ) (σ : Fin N → Bool) :
    bolthausenSpinWeight N (-m) (flipConfig σ) = bolthausenSpinWeight N m σ := by
  simp [bolthausenSpinWeight_def]

/-- For $m \in [-1, 1]$, every configuration spin weight $p_m(\sigma)$ is nonnegative. -/
theorem bolthausenSpinWeight_nonneg {N : ℕ} {m : ℝ} (hm : m ∈ Set.Icc (-1) 1)
    (σ : Fin N → Bool) : 0 ≤ bolthausenSpinWeight N m σ := by
  rw [bolthausenSpinWeight_def]; refine Finset.prod_nonneg fun i _ ↦ ?_
  cases σ i <;> simp <;> linarith [hm.1, hm.2]

/-- For $m \in (-1, 1)$, every configuration spin weight $p_m(\sigma)$ is strictly positive. -/
theorem bolthausenSpinWeight_pos {N : ℕ} {m : ℝ} (hm : m ∈ Set.Ioo (-1) 1)
    (σ : Fin N → Bool) : 0 < bolthausenSpinWeight N m σ := by
  rw [bolthausenSpinWeight_def]; refine Finset.prod_pos fun i _ ↦ ?_
  cases σ i <;> simp <;> linarith [hm.1, hm.2]

/-- Total mass identity $\sum_{\sigma \in \{-1, 1\}^N} p_m(\sigma) = 1$. -/
@[simp, grind =] theorem sum_bolthausenSpinWeight (N : ℕ) (m : ℝ) :
    (∑ σ : Fin N → Bool, bolthausenSpinWeight N m σ) = 1 := by
  simp_rw [bolthausenSpinWeight_def,
    ← Fintype.prod_sum fun (_ : Fin N) (b : Bool) ↦ (1 + m * isingSpin b) / 2]
  have h1 : (∑ b : Bool, (1 + m * isingSpin b) / 2) = 1 := by
    rw [Fintype.sum_bool, isingSpin_true, isingSpin_false]; ring
  rw [h1, Finset.prod_const_one]

/-- Product Bernoulli base measure $p_m = \bigotimes_{i=1}^N \mathrm{Ber}((1+m)/2)$ for
$m \in [-1, 1]$. -/
noncomputable def bolthausenBaseMeasure (N : ℕ) (m : ℝ) (hm : m ∈ Set.Icc (-1) 1) :
    Measure (Fin N → Bool) :=
  bernoulliHomMeasure (Fin N) ⟨(1 + m) / 2, by constructor <;> linarith [hm.1, hm.2]⟩

/-- Definitional unfolding of `bolthausenBaseMeasure`. -/
theorem bolthausenBaseMeasure_def (N : ℕ) (m : ℝ) (hm : m ∈ Set.Icc (-1) 1) :
    bolthausenBaseMeasure N m hm =
      bernoulliHomMeasure (Fin N) ⟨(1 + m) / 2, by constructor <;> linarith [hm.1, hm.2]⟩ := rfl

/-- `bolthausenBaseMeasure N m hm` is a probability measure. -/
instance instIsProbabilityMeasureBolthausenBaseMeasure (N : ℕ) (m : ℝ)
    (hm : m ∈ Set.Icc (-1) 1) : IsProbabilityMeasure (bolthausenBaseMeasure N m hm) := by
  rw [bolthausenBaseMeasure_def]; infer_instance

@[simp, grind =] theorem bolthausenBaseMeasure_real_singleton (N : ℕ) (m : ℝ)
    (hm : m ∈ Set.Icc (-1) 1) (σ : Fin N → Bool) :
    (bolthausenBaseMeasure N m hm).real {σ} = bolthausenSpinWeight N m σ := by
  rw [bolthausenBaseMeasure_def, bernoulliHomMeasure_def, bernoulliProdMeasure_real_singleton,
    bolthausenSpinWeight_def]
  refine Finset.prod_congr rfl fun i _ ↦ ?_; cases σ i <;> simp; ring

/-- Real probability of $S \subseteq (\mathrm{Fin}\,N \to \mathrm{Bool})$ under
`bolthausenBaseMeasure N m hm`. -/
theorem bolthausenBaseMeasure_real_apply_finset (N : ℕ) (m : ℝ) (hm : m ∈ Set.Icc (-1) 1)
    (S : Finset (Fin N → Bool)) :
    (bolthausenBaseMeasure N m hm).real (S : Set (Fin N → Bool)) =
      ∑ σ ∈ S, bolthausenSpinWeight N m σ := by
  rw [bolthausenBaseMeasure_def, bernoulliHomMeasure_def, bernoulliProdMeasure_real_apply_finset]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_; rw [bolthausenSpinWeight_def]
  refine Finset.prod_congr rfl fun i _ ↦ ?_; cases σ i <;> simp; ring

/-- Bochner integral against `bolthausenBaseMeasure N m hm` as a finite weighted sum. -/
theorem integral_bolthausenBaseMeasure (N : ℕ) (m : ℝ) (hm : m ∈ Set.Icc (-1) 1)
    (f : (Fin N → Bool) → ℝ) :
    ∫ σ, f σ ∂bolthausenBaseMeasure N m hm =
      ∑ σ : Fin N → Bool, bolthausenSpinWeight N m σ * f σ := by
  rw [bolthausenBaseMeasure_def, bernoulliHomMeasure_def, integral_bernoulliProdMeasure_fintype,
    tsum_fintype]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_; congr 1; rw [bolthausenSpinWeight_def]
  refine Finset.prod_congr rfl fun i _ ↦ ?_; cases σ i <;> simp; ring

/-- Algebraic spin expectation $E_m(f) = \sum_{\sigma} p_m(\sigma) f(\sigma)$. -/
noncomputable def bolthausenSpinExpect (N : ℕ) (m : ℝ) (f : (Fin N → Bool) → ℝ) : ℝ :=
  ∑ σ : Fin N → Bool, bolthausenSpinWeight N m σ * f σ

/-- Definitional unfolding of `bolthausenSpinExpect`. -/
theorem bolthausenSpinExpect_def (N : ℕ) (m : ℝ) (f : (Fin N → Bool) → ℝ) :
    bolthausenSpinExpect N m f = ∑ σ : Fin N → Bool, bolthausenSpinWeight N m σ * f σ := rfl

@[simp] theorem bolthausenSpinExpect_const (N : ℕ) (m c : ℝ) :
    bolthausenSpinExpect N m (fun _ ↦ c) = c := by
  rw [bolthausenSpinExpect_def, ← Finset.sum_mul, sum_bolthausenSpinWeight, one_mul]

/-- Agreement of `bolthausenSpinExpect` with integration against `bolthausenBaseMeasure`. -/
theorem bolthausenSpinExpect_eq_integral (N : ℕ) (m : ℝ) (hm : m ∈ Set.Icc (-1) 1)
    (f : (Fin N → Bool) → ℝ) :
    bolthausenSpinExpect N m f = ∫ σ, f σ ∂bolthausenBaseMeasure N m hm :=
  (integral_bolthausenBaseMeasure N m hm f).symm

/-- Nonnegativity of `bolthausenSpinExpect N m f` for $m \in [-1, 1]$ and $f \ge 0$. -/
theorem bolthausenSpinExpect_nonneg {N : ℕ} {m : ℝ} (hm : m ∈ Set.Icc (-1) 1)
    {f : (Fin N → Bool) → ℝ} (hf : ∀ σ, 0 ≤ f σ) : 0 ≤ bolthausenSpinExpect N m f :=
  Finset.sum_nonneg fun σ _ ↦ mul_nonneg (bolthausenSpinWeight_nonneg hm σ) (hf σ)

/-- Pointwise monotonicity of `bolthausenSpinExpect N m` for $m \in [-1, 1]$. -/
theorem bolthausenSpinExpect_mono {N : ℕ} {m : ℝ} (hm : m ∈ Set.Icc (-1) 1)
    {f g : (Fin N → Bool) → ℝ} (hfg : ∀ σ, f σ ≤ g σ) :
    bolthausenSpinExpect N m f ≤ bolthausenSpinExpect N m g :=
  Finset.sum_le_sum fun σ _ ↦ mul_le_mul_of_nonneg_left (hfg σ) (bolthausenSpinWeight_nonneg hm σ)

private lemma bolthausenSpinExpect_indicator_finset (N : ℕ) (m : ℝ) (S : Finset (Fin N → Bool))
    (f : (Fin N → Bool) → ℝ) :
    bolthausenSpinExpect N m (fun σ ↦ Set.indicator (S : Set (Fin N → Bool)) f σ) =
      ∑ σ ∈ S, bolthausenSpinWeight N m σ * f σ := by
  rw [bolthausenSpinExpect_def, ← Finset.sum_subset (Finset.subset_univ S)]
  · exact Finset.sum_congr rfl fun σ hσ ↦ by simp [show σ ∈ (S : Set _) by simpa using hσ]
  · exact fun σ _ hnot ↦ by simp [show σ ∉ (S : Set _) by simpa using hnot]

/-! ### Coupling disorder, quartic-corrected Hamiltonian, and partition function -/

/-- Product Gaussian coupling disorder $\bigotimes_{p} \mathcal{N}(0, N^{-1})$. -/
noncomputable def bolthausenCouplingMeasure (N : ℕ) : Measure (Fin N × Fin N → ℝ) :=
  Measure.pi fun _ : Fin N × Fin N ↦ gaussianReal 0 (N : ℝ≥0)⁻¹

/-- Definitional unfolding of `bolthausenCouplingMeasure`. -/
theorem bolthausenCouplingMeasure_def (N : ℕ) :
    bolthausenCouplingMeasure N =
      Measure.pi fun _ : Fin N × Fin N ↦ gaussianReal 0 (N : ℝ≥0)⁻¹ := rfl

/-- `bolthausenCouplingMeasure N` is a probability measure for every $N \in \mathbb{N}$. -/
instance instIsProbabilityMeasureBolthausenCouplingMeasure (N : ℕ) :
    IsProbabilityMeasure (bolthausenCouplingMeasure N) := by
  rw [bolthausenCouplingMeasure_def]; infer_instance

/-- Scaling $z \mapsto N^{-1/2} z$ is measure-preserving from `skCouplingMeasure N` to
`bolthausenCouplingMeasure N` for $N \ne 0$. -/
theorem measurePreserving_scale_skCouplingMeasure {N : ℕ} (hN : N ≠ 0) :
    MeasurePreserving (fun (z : Fin N × Fin N → ℝ) p ↦ (Real.sqrt (N : ℝ))⁻¹ * z p)
      (skCouplingMeasure N) (bolthausenCouplingMeasure N) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
  rw [skCouplingMeasure_def, bolthausenCouplingMeasure_def]
  refine measurePreserving_pi _ _ fun _ ↦ ⟨by fun_prop, ?_⟩
  rw [gaussianReal_map_const_mul]; congr 1
  · ring
  · ext; simp [inv_pow, Real.sq_sqrt hNpos.le]

/-- Pushing `skCouplingMeasure N` forward along $z \mapsto N^{-1/2} z$ yields
`bolthausenCouplingMeasure N` for $N \ne 0$. -/
theorem map_scale_skCouplingMeasure {N : ℕ} (hN : N ≠ 0) :
    (skCouplingMeasure N).map (fun z p ↦ (Real.sqrt (N : ℝ))⁻¹ * z p) =
      bolthausenCouplingMeasure N :=
  (measurePreserving_scale_skCouplingMeasure hN).map_eq

/-- Every coordinate $g_p$ has mean zero under `bolthausenCouplingMeasure N`. -/
theorem integral_eval_bolthausenCouplingMeasure (N : ℕ) (p : Fin N × Fin N) :
    (∫ g, g p ∂bolthausenCouplingMeasure N) = 0 := by
  have hmp := measurePreserving_eval (fun _ : Fin N × Fin N ↦ gaussianReal 0 (N : ℝ≥0)⁻¹) p
  rw [bolthausenCouplingMeasure_def]
  simpa [hmp.map_eq, integral_id_gaussianReal] using
    (integral_map (μ := Measure.pi fun _ : Fin N × Fin N ↦ gaussianReal 0 (N : ℝ≥0)⁻¹)
      hmp.measurable.aemeasurable (f := id) aestronglyMeasurable_id).symm

/-- Every coordinate $g \mapsto g_p$ lies in $L^2$ under `bolthausenCouplingMeasure N`. -/
theorem memLp_eval_two_bolthausenCouplingMeasure (N : ℕ) (p : Fin N × Fin N) :
    MemLp (fun g : Fin N × Fin N → ℝ ↦ g p) 2 (bolthausenCouplingMeasure N) := by
  rw [bolthausenCouplingMeasure_def]
  exact (memLp_id_gaussianReal' (μ := 0) (v := (N : ℝ≥0)⁻¹) 2 (by simp)).comp_measurePreserving
    (measurePreserving_eval (fun _ : Fin N × Fin N ↦ gaussianReal 0 (N : ℝ≥0)⁻¹) p)

/-- Exponential integrability of $\sum_{p} c_p g_p$ under `bolthausenCouplingMeasure N`. -/
theorem integrable_exp_sum_bolthausenCouplingMeasure (N : ℕ) (c : Fin N × Fin N → ℝ) :
    Integrable (fun g : Fin N × Fin N → ℝ ↦ Real.exp (∑ p : Fin N × Fin N, c p * g p))
      (bolthausenCouplingMeasure N) := by
  simp_rw [Real.exp_sum, bolthausenCouplingMeasure_def]
  exact Integrable.fintype_prod (f := fun p x ↦ Real.exp (c p * x))
    fun p ↦ integrable_exp_mul_gaussianReal (c p)

/-- Gaussian MGF identity $\mathbb{E}[\exp(\sum_p c_p g_p)] = \exp((2N)^{-1} \sum_p c_p^2)$
for $N \ne 0$. -/
theorem integral_exp_sum_bolthausenCouplingMeasure {N : ℕ} (hN : N ≠ 0)
    (c : Fin N × Fin N → ℝ) :
    (∫ g, Real.exp (∑ p : Fin N × Fin N, c p * g p) ∂bolthausenCouplingMeasure N) =
      Real.exp ((2 * (N : ℝ))⁻¹ * ∑ p : Fin N × Fin N, c p ^ 2) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
  simp_rw [Real.exp_sum, bolthausenCouplingMeasure_def]
  rw [integral_fintype_prod_eq_prod (f := fun p (x : ℝ) ↦ Real.exp (c p * x))]
  have h1 (p : Fin N × Fin N) :
      (∫ x : ℝ, Real.exp (c p * x) ∂gaussianReal 0 (N : ℝ≥0)⁻¹) =
        Real.exp ((2 * (N : ℝ))⁻¹ * c p ^ 2) := by
    have h := congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := (N : ℝ≥0)⁻¹)) (c p)
    simp only [mgf, zero_mul, zero_add, NNReal.coe_inv, NNReal.coe_natCast] at h
    rw [h]; congr 1; field_simp [hNpos.ne']
  simp_rw [h1, ← Real.exp_sum, Finset.mul_sum]

/-- Quartic-corrected SK Hamiltonian $H_{N,\beta,m}(\sigma) = \sum_{i,j} \frac{\beta}{\sqrt{2}}
g_{ij} \widehat{\sigma}_i \widehat{\sigma}_j - \frac{\beta^2}{4N} \sum_{i,j}
\widehat{\sigma}_i^2 \widehat{\sigma}_j^2$ with $\widehat{\sigma}_i = \sigma_i - m$. -/
noncomputable def bolthausenHamiltonian {N : ℕ} (β m : ℝ) (g : Fin N × Fin N → ℝ)
    (σ : Fin N → Bool) : ℝ :=
  (∑ p, (β / Real.sqrt 2) * g p * (isingSpin (σ p.1) - m) * (isingSpin (σ p.2) - m)) -
    (β ^ 2 / (4 * (N : ℝ))) * ∑ p : Fin N × Fin N, (isingSpin (σ p.1) - m) ^ 2 *
      (isingSpin (σ p.2) - m) ^ 2

/-- Definitional unfolding of `bolthausenHamiltonian`. -/
theorem bolthausenHamiltonian_def {N : ℕ} (β m : ℝ) (g : Fin N × Fin N → ℝ)
    (σ : Fin N → Bool) : bolthausenHamiltonian β m g σ =
      (∑ p, (β / Real.sqrt 2) * g p * (isingSpin (σ p.1) - m) * (isingSpin (σ p.2) - m)) -
        (β ^ 2 / (4 * (N : ℝ))) * ∑ p : Fin N × Fin N, (isingSpin (σ p.1) - m) ^ 2 *
          (isingSpin (σ p.2) - m) ^ 2 := rfl

@[simp, grind =] theorem bolthausenHamiltonian_zero_temp {N : ℕ} (m : ℝ)
    (g : Fin N × Fin N → ℝ) (σ : Fin N → Bool) : bolthausenHamiltonian 0 m g σ = 0 := by
  simp [bolthausenHamiltonian_def]

@[simp, grind =] theorem bolthausenHamiltonian_zero_size (β m : ℝ)
    (g : Fin 0 × Fin 0 → ℝ) (σ : Fin 0 → Bool) : bolthausenHamiltonian β m g σ = 0 := by
  simp [bolthausenHamiltonian_def]

@[simp, grind =] theorem bolthausenHamiltonian_flipConfig {N : ℕ} (β m : ℝ)
    (g : Fin N × Fin N → ℝ) (σ : Fin N → Bool) :
    bolthausenHamiltonian β (-m) g (flipConfig σ) = bolthausenHamiltonian β m g σ := by
  simp only [bolthausenHamiltonian_def, isingSpin_flipConfig]; congr 1
  · exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma exp_bolthausenHamiltonian_eq {N : ℕ} (β m : ℝ) (g : Fin N × Fin N → ℝ)
    (σ : Fin N → Bool) : Real.exp (bolthausenHamiltonian β m g σ) =
      Real.exp (∑ p : Fin N × Fin N,
          ((β / Real.sqrt 2) * (isingSpin (σ p.1) - m) * (isingSpin (σ p.2) - m)) * g p) *
        Real.exp (-((β ^ 2 / (4 * (N : ℝ))) *
          ∑ p : Fin N × Fin N, (isingSpin (σ p.1) - m) ^ 2 * (isingSpin (σ p.2) - m) ^ 2)) := by
  rw [bolthausenHamiltonian_def, sub_eq_add_neg, Real.exp_add]
  congr 2; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma integrable_exp_bolthausenHamiltonian (N : ℕ) (β m : ℝ) (σ : Fin N → Bool) :
    Integrable (fun g ↦ Real.exp (bolthausenHamiltonian β m g σ))
      (bolthausenCouplingMeasure N) := by
  simp_rw [exp_bolthausenHamiltonian_eq]
  exact (integrable_exp_sum_bolthausenCouplingMeasure N _).mul_const _

/-- Unit annealed expectation $\mathbb{E}[\exp(H_{N,\beta,m}(\sigma))] = 1$ ($N \ne 0$). -/
theorem integral_exp_bolthausenHamiltonian {N : ℕ} (hN : N ≠ 0) (β m : ℝ) (σ : Fin N → Bool) :
    (∫ g, Real.exp (bolthausenHamiltonian β m g σ) ∂bolthausenCouplingMeasure N) = 1 := by
  simp_rw [exp_bolthausenHamiltonian_eq]
  rw [integral_mul_const, integral_exp_sum_bolthausenCouplingMeasure hN, ← Real.exp_add]
  have hsq (p : Fin N × Fin N) : ((β / Real.sqrt 2) * (isingSpin (σ p.1) - m) *
      (isingSpin (σ p.2) - m)) ^ 2 = (β ^ 2 / 2) * ((isingSpin (σ p.1) - m) ^ 2 *
        (isingSpin (σ p.2) - m) ^ 2) := by
    rw [show ((β / Real.sqrt 2) * (isingSpin (σ p.1) - m) * (isingSpin (σ p.2) - m)) ^ 2 =
      (β ^ 2 / (Real.sqrt 2) ^ 2) * ((isingSpin (σ p.1) - m) ^ 2 * (isingSpin (σ p.2) - m) ^ 2)
      by ring, Real.sq_sqrt (by positivity)]
  simp_rw [hsq, ← Finset.mul_sum]
  rw [show (2 * (N : ℝ))⁻¹ * ((β ^ 2 / 2) *
        ∑ p : Fin N × Fin N, (isingSpin (σ p.1) - m) ^ 2 * (isingSpin (σ p.2) - m) ^ 2) +
      -((β ^ 2 / (4 * (N : ℝ))) *
        ∑ p : Fin N × Fin N, (isingSpin (σ p.1) - m) ^ 2 * (isingSpin (σ p.2) - m) ^ 2) = 0 by ring,
    Real.exp_zero]

private noncomputable def hamiltonianEnvelope (N : ℕ) (β m : ℝ) (g : Fin N × Fin N → ℝ) : ℝ :=
  (|β| * (1 + |m|) ^ 2) * (∑ p : Fin N × Fin N, |g p|) + β ^ 2 * (1 + |m|) ^ 4 * ((N : ℝ) ^ 2 / 4)

private lemma integrable_hamiltonianEnvelope (N : ℕ) (β m : ℝ) :
    Integrable (hamiltonianEnvelope N β m) (bolthausenCouplingMeasure N) := by
  unfold hamiltonianEnvelope
  refine ((integrable_finsetSum _ fun p _ ↦ ?_).const_mul _).add (integrable_const _)
  simpa [Real.norm_eq_abs] using
    ((memLp_eval_two_bolthausenCouplingMeasure N p).integrable one_le_two).norm

private lemma abs_bolthausenHamiltonian_le {N : ℕ} (β m : ℝ) (g : Fin N × Fin N → ℝ)
    (σ : Fin N → Bool) : |bolthausenHamiltonian β m g σ| ≤ hamiltonianEnvelope N β m g := by
  have hspin (b : Bool) : |isingSpin b - m| ≤ 1 + |m| :=
    (abs_sub _ _).trans_eq (by rw [abs_isingSpin])
  have hsq (b : Bool) : (isingSpin b - m) ^ 2 ≤ (1 + |m|) ^ 2 :=
    (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) (hspin b) 2)
  have hterm1 : |∑ p : Fin N × Fin N,
      (β / Real.sqrt 2) * g p * (isingSpin (σ p.1) - m) * (isingSpin (σ p.2) - m)| ≤
      (|β| * (1 + |m|) ^ 2) * ∑ p : Fin N × Fin N, |g p| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun p _ ↦ ?_).trans_eq (Finset.mul_sum _ _ _).symm)
    rw [abs_mul, abs_mul, abs_mul, abs_div, abs_of_pos (by positivity : (0 : ℝ) < Real.sqrt 2)]
    have h1 := mul_le_mul_of_nonneg_right (div_le_self (abs_nonneg β)
      (show (1 : ℝ) ≤ Real.sqrt 2 from Real.sqrt_one ▸ Real.sqrt_le_sqrt (by norm_num)))
      (abs_nonneg (g p))
    have h2 : |isingSpin (σ p.1) - m| * |isingSpin (σ p.2) - m| ≤ (1 + |m|) ^ 2 := by
      simpa only [sq] using mul_le_mul (hspin _) (hspin _) (abs_nonneg _) (by positivity)
    exact (by ring : _ = ((|β| / Real.sqrt 2) * |g p|) *
      (|isingSpin (σ p.1) - m| * |isingSpin (σ p.2) - m|)).trans_le
      ((mul_le_mul h1 h2 (by positivity) (by positivity)).trans_eq (by ring))
  have hterm2 : |(β ^ 2 / (4 * (N : ℝ))) *
      ∑ p : Fin N × Fin N, (isingSpin (σ p.1) - m) ^ 2 * (isingSpin (σ p.2) - m) ^ 2| ≤
      β ^ 2 * (1 + |m|) ^ 4 * ((N : ℝ) ^ 2 / 4) := by
    rcases eq_or_ne N 0 with rfl | hN
    · simp
    · have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.pos_of_ne_zero hN
      rw [abs_of_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity))]
      have hsum : (∑ p : Fin N × Fin N, (isingSpin (σ p.1) - m) ^ 2 * (isingSpin (σ p.2) - m) ^ 2) ≤
          (N : ℝ) ^ 2 * (1 + |m|) ^ 4 := by
        refine (Finset.sum_le_sum fun p _ ↦
          mul_le_mul (hsq (σ p.1)) (hsq (σ p.2)) (sq_nonneg _) (by positivity)).trans_eq ?_
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_mul]; ring
      exact (mul_le_mul (by gcongr; linarith : β ^ 2 / (4 * (N : ℝ)) ≤ β ^ 2 / 4) hsum
        (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)).trans_eq (by ring)
  rw [bolthausenHamiltonian_def]; exact (abs_sub _ _).trans (add_le_add hterm1 hterm2)

private lemma integrable_log_of_weighted_exp_bounds {N : ℕ} (β m : ℝ) {W : ℝ}
    {Z : (Fin N × Fin N → ℝ) → ℝ} (hW : 0 < W) (hcont : Continuous Z)
    (hlo : ∀ g, W * Real.exp (-hamiltonianEnvelope N β m g) ≤ Z g)
    (hup : ∀ g, Z g ≤ W * Real.exp (hamiltonianEnvelope N β m g)) :
    Integrable (fun g ↦ Real.log (Z g)) (bolthausenCouplingMeasure N) := by
  have hpos (g : Fin N × Fin N → ℝ) : 0 < Z g := (mul_pos hW (Real.exp_pos _)).trans_le (hlo g)
  refine ((integrable_const |Real.log W|).add (integrable_hamiltonianEnvelope N β m)).mono'
    (hcont.log fun g ↦ (hpos g).ne').aestronglyMeasurable (ae_of_all _ fun g ↦ ?_)
  rw [Real.norm_eq_abs, Pi.add_apply, abs_le]; constructor
  · have h := Real.log_le_log (mul_pos hW (Real.exp_pos _)) (hlo g)
    rw [Real.log_mul hW.ne' (Real.exp_ne_zero _), Real.log_exp] at h
    linarith [neg_abs_le (Real.log W)]
  · have h := Real.log_le_log (hpos g) (hup g)
    rw [Real.log_mul hW.ne' (Real.exp_ne_zero _), Real.log_exp] at h
    linarith [le_abs_self (Real.log W)]

/-- Partition function $Z_{N,\beta,m}(g) = E_m[\exp(H_{N,\beta,m}(\sigma))]$. -/
noncomputable def bolthausenPartition (N : ℕ) (β m : ℝ) (g : Fin N × Fin N → ℝ) : ℝ :=
  bolthausenSpinExpect N m (fun σ ↦ Real.exp (bolthausenHamiltonian β m g σ))

/-- Definitional unfolding of `bolthausenPartition`. -/
theorem bolthausenPartition_def (N : ℕ) (β m : ℝ) (g : Fin N × Fin N → ℝ) :
    bolthausenPartition N β m g =
      bolthausenSpinExpect N m (fun σ ↦ Real.exp (bolthausenHamiltonian β m g σ)) := rfl

/-- Explicit finite-sum representation of `bolthausenPartition`. -/
theorem bolthausenPartition_eq_sum (N : ℕ) (β m : ℝ) (g : Fin N × Fin N → ℝ) :
    bolthausenPartition N β m g =
      ∑ σ : Fin N → Bool,
        bolthausenSpinWeight N m σ * Real.exp (bolthausenHamiltonian β m g σ) := rfl

@[simp, grind =] theorem bolthausenPartition_zero_temp (N : ℕ) (m : ℝ) (g : Fin N × Fin N → ℝ) :
    bolthausenPartition N 0 m g = 1 := by simp [bolthausenPartition_def]

@[simp, grind =] theorem bolthausenPartition_zero_size (β m : ℝ) (g : Fin 0 × Fin 0 → ℝ) :
    bolthausenPartition 0 β m g = 1 := by simp [bolthausenPartition_def]

@[simp, grind =] theorem bolthausenPartition_neg_mag (N : ℕ) (β m : ℝ) (g : Fin N × Fin N → ℝ) :
    bolthausenPartition N β (-m) g = bolthausenPartition N β m g := by
  rw [bolthausenPartition_eq_sum, bolthausenPartition_eq_sum]
  let e : (Fin N → Bool) ≃ (Fin N → Bool) :=
    ⟨flipConfig, flipConfig, flipConfig_flipConfig, flipConfig_flipConfig⟩
  rw [← Equiv.sum_comp e]; exact Finset.sum_congr rfl fun σ _ ↦ by simp [e]

/-- Strict positivity of `bolthausenPartition N β m g` for every $m \in [-1, 1]$. -/
theorem bolthausenPartition_pos {m : ℝ} (hm : m ∈ Set.Icc (-1) 1) (N : ℕ) (β : ℝ)
    (g : Fin N × Fin N → ℝ) : 0 < bolthausenPartition N β m g := by
  have hlo : Real.exp (-hamiltonianEnvelope N β m g) ≤ bolthausenPartition N β m g := by
    rw [← bolthausenSpinExpect_const N m (Real.exp (-hamiltonianEnvelope N β m g)),
      bolthausenPartition_def]
    exact bolthausenSpinExpect_mono hm fun σ ↦
      Real.exp_le_exp.mpr (neg_le_of_abs_le (abs_bolthausenHamiltonian_le β m g σ))
  exact (Real.exp_pos _).trans_le hlo

/-- Continuity of `bolthausenPartition N β m` in the coupling array $g$. -/
@[fun_prop] theorem continuous_bolthausenPartition (N : ℕ) (β m : ℝ) :
    Continuous (bolthausenPartition N β m) := by
  change Continuous fun g ↦ bolthausenPartition N β m g
  simp_rw [bolthausenPartition_eq_sum, bolthausenHamiltonian_def]; fun_prop

/-- Exact annealed partition function identity $\mathbb{E}[Z_{N,\beta,m}] = 1$ for $N \ne 0$. -/
theorem integral_bolthausenPartition {N : ℕ} (hN : N ≠ 0) (β m : ℝ) :
    (∫ g, bolthausenPartition N β m g ∂bolthausenCouplingMeasure N) = 1 := by
  simp_rw [bolthausenPartition_eq_sum]
  rw [integral_finsetSum _ fun σ _ ↦ (integrable_exp_bolthausenHamiltonian N β m σ).const_mul _]
  simp_rw [integral_const_mul, integral_exp_bolthausenHamiltonian hN, mul_one]
  exact sum_bolthausenSpinWeight N m

/-- Integrability of $\log Z_{N,\beta,m}(g)$ under `bolthausenCouplingMeasure N`
for $m \in [-1, 1]$. -/
theorem integrable_log_bolthausenPartition {m : ℝ} (hm : m ∈ Set.Icc (-1) 1) (N : ℕ) (β : ℝ) :
    Integrable (fun g ↦ Real.log (bolthausenPartition N β m g)) (bolthausenCouplingMeasure N) := by
  refine integrable_log_of_weighted_exp_bounds β m zero_lt_one
    (continuous_bolthausenPartition N β m) (fun g ↦ ?_) (fun g ↦ ?_)
  · rw [one_mul, ← bolthausenSpinExpect_const N m (Real.exp (-hamiltonianEnvelope N β m g)),
      bolthausenPartition_def]
    exact bolthausenSpinExpect_mono hm fun σ ↦
      Real.exp_le_exp.mpr (neg_le_of_abs_le (abs_bolthausenHamiltonian_le β m g σ))
  · rw [one_mul, ← bolthausenSpinExpect_const N m (Real.exp (hamiltonianEnvelope N β m g)),
      bolthausenPartition_def]
    exact bolthausenSpinExpect_mono hm fun σ ↦
      Real.exp_le_exp.mpr ((le_abs_self _).trans (abs_bolthausenHamiltonian_le β m g σ))

/-! ### High-temperature and de Almeida–Thouless phase sets -/

/-- High-temperature region $\mathrm{HT}_m = \{\beta \ge 0 : \lim_{N \to \infty}
\mathbb{E}[\frac{1}{N} \log Z_{N,\beta,m}] = 0\}$. -/
def bolthausenHighTempSet (m : ℝ) : Set ℝ :=
  {β : ℝ | 0 ≤ β ∧ Tendsto (fun N : ℕ ↦
    ∫ g, ((N : ℝ)⁻¹ * Real.log (bolthausenPartition N β m g)) ∂bolthausenCouplingMeasure N)
    atTop (𝓝 0)}

/-- Definitional unfolding of `bolthausenHighTempSet`. -/
theorem bolthausenHighTempSet_def (m : ℝ) : bolthausenHighTempSet m =
    {β : ℝ | 0 ≤ β ∧ Tendsto (fun N : ℕ ↦
      ∫ g, ((N : ℝ)⁻¹ * Real.log (bolthausenPartition N β m g)) ∂bolthausenCouplingMeasure N)
      atTop (𝓝 0)} := rfl

@[simp, grind =] theorem mem_bolthausenHighTempSet_iff {m β : ℝ} :
    β ∈ bolthausenHighTempSet m ↔ 0 ≤ β ∧ Tendsto (fun N : ℕ ↦
      ∫ g, ((N : ℝ)⁻¹ * Real.log (bolthausenPartition N β m g)) ∂bolthausenCouplingMeasure N)
      atTop (𝓝 0) := Iff.rfl

/-- Infinite temperature $\beta = 0$ lies in `bolthausenHighTempSet m` for every $m$. -/
theorem zero_mem_bolthausenHighTempSet (m : ℝ) : 0 ∈ bolthausenHighTempSet m := by simp

@[simp, grind =] theorem bolthausenHighTempSet_neg (m : ℝ) :
    bolthausenHighTempSet (-m) = bolthausenHighTempSet m := by ext β; simp

/-- Toy-model de Almeida–Thouless candidate region
$\mathrm{AT}_m = \{\beta \ge 0 : \beta^2 (1 - m^2)^2 \le 1\}$. -/
def bolthausenATSet (m : ℝ) : Set ℝ := {β : ℝ | 0 ≤ β ∧ β ^ 2 * (1 - m ^ 2) ^ 2 ≤ 1}

/-- Definitional unfolding of `bolthausenATSet`. -/
theorem bolthausenATSet_def (m : ℝ) :
    bolthausenATSet m = {β : ℝ | 0 ≤ β ∧ β ^ 2 * (1 - m ^ 2) ^ 2 ≤ 1} := rfl

@[simp, grind =] theorem mem_bolthausenATSet_iff {m β : ℝ} :
    β ∈ bolthausenATSet m ↔ 0 ≤ β ∧ β ^ 2 * (1 - m ^ 2) ^ 2 ≤ 1 := Iff.rfl

/-- Infinite temperature $\beta = 0$ lies in `bolthausenATSet m` for every $m$. -/
theorem zero_mem_bolthausenATSet (m : ℝ) : 0 ∈ bolthausenATSet m := by simp

@[simp, grind =] theorem bolthausenATSet_neg (m : ℝ) :
    bolthausenATSet (-m) = bolthausenATSet m := by ext β; simp

/-- For $m \in (-1, 1)$, $\mathrm{AT}_m = [0, (1 - m^2)^{-1}]$. -/
theorem bolthausenATSet_eq_Icc {m : ℝ} (hm : m ∈ Set.Ioo (-1) 1) :
    bolthausenATSet m = Set.Icc 0 ((1 - m ^ 2)⁻¹) := by
  have hu : 0 < 1 - m ^ 2 := by nlinarith [hm.1, hm.2]
  ext β; simp only [mem_bolthausenATSet_iff, Set.mem_Icc]
  refine ⟨fun ⟨hβ, hle⟩ ↦ ⟨hβ, ?_⟩, fun ⟨hβ, hle⟩ ↦ ⟨hβ, ?_⟩⟩
  · rw [← mul_le_mul_iff_left₀ hu, inv_mul_cancel₀ hu.ne']; nlinarith [mul_nonneg hβ hu.le]
  · have hprod : β * (1 - m ^ 2) ≤ 1 := by
      simpa [inv_mul_cancel₀ hu.ne'] using mul_le_mul_of_nonneg_right hle hu.le
    nlinarith [mul_nonneg hβ hu.le]

/-! ### Binary entropy rate function and critical magnetization -/

/-- Spin-magnetization binary entropy
$I(s) = -\frac{1+s}{2} \log \frac{1+s}{2} - \frac{1-s}{2} \log \frac{1-s}{2}$. -/
noncomputable def bolthausenBinaryEntropy (s : ℝ) : ℝ :=
  -((1 + s) / 2) * Real.log ((1 + s) / 2) - ((1 - s) / 2) * Real.log ((1 - s) / 2)

/-- Definitional unfolding of `bolthausenBinaryEntropy`. -/
theorem bolthausenBinaryEntropy_def (s : ℝ) :
    bolthausenBinaryEntropy s =
      -((1 + s) / 2) * Real.log ((1 + s) / 2) - ((1 - s) / 2) * Real.log ((1 - s) / 2) := rfl

/-- Identification of `bolthausenBinaryEntropy s` with `Real.binEntropy ((1 + s) / 2)`. -/
theorem bolthausenBinaryEntropy_eq_binEntropy (s : ℝ) :
    bolthausenBinaryEntropy s = Real.binEntropy ((1 + s) / 2) := by
  rw [bolthausenBinaryEntropy_def, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
    Real.negMulLog_def]; dsimp only
  rw [show 1 - (1 + s) / 2 = (1 - s) / 2 by ring]; ring

@[simp, grind =] theorem bolthausenBinaryEntropy_neg (s : ℝ) :
    bolthausenBinaryEntropy (-s) = bolthausenBinaryEntropy s := by
  rw [bolthausenBinaryEntropy_def, bolthausenBinaryEntropy_def,
    show (1 + -s) / 2 = (1 - s) / 2 by ring, show (1 - -s) / 2 = (1 + s) / 2 by ring]; ring

@[simp, grind =] theorem bolthausenBinaryEntropy_zero : bolthausenBinaryEntropy 0 = Real.log 2 := by
  rw [bolthausenBinaryEntropy_eq_binEntropy, show (1 + (0 : ℝ)) / 2 = 2⁻¹ by norm_num,
    Real.binEntropy_two_inv]

@[simp, grind =] theorem bolthausenBinaryEntropy_one : bolthausenBinaryEntropy 1 = 0 := by
  rw [bolthausenBinaryEntropy_eq_binEntropy]; norm_num

@[grind =] theorem bolthausenBinaryEntropy_neg_one : bolthausenBinaryEntropy (-1) = 0 := by simp

/-- Continuity of `bolthausenBinaryEntropy` on all of $\mathbb{R}$. -/
@[fun_prop] theorem continuous_bolthausenBinaryEntropy : Continuous bolthausenBinaryEntropy := by
  change Continuous fun s ↦ bolthausenBinaryEntropy s
  simp_rw [bolthausenBinaryEntropy_eq_binEntropy]; fun_prop

/-- Strict concavity of `bolthausenBinaryEntropy` on $[-1, 1]$. -/
theorem strictConcaveOn_bolthausenBinaryEntropy :
    StrictConcaveOn ℝ (Set.Icc (-1) 1) bolthausenBinaryEntropy := by
  refine ⟨convex_Icc (-1) 1, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  simp only [bolthausenBinaryEntropy_eq_binEntropy, smul_eq_mul]
  have hx' : (1 + x) / 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hy' : (1 + y) / 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hy.1], by linarith [hy.2]⟩
  rw [show (1 + (a * x + b * y)) / 2 = a * ((1 + x) / 2) + b * ((1 + y) / 2) by
    nth_rw 1 [← hab]; ring]
  exact Real.strictConcave_binEntropy.2 hx' hy' (fun h ↦ hxy (by linarith)) ha hb hab

/-- `bolthausenBinaryEntropy` is strictly decreasing on $[0, 1]$. -/
theorem strictAntiOn_bolthausenBinaryEntropy :
    StrictAntiOn bolthausenBinaryEntropy (Set.Icc 0 1) := fun _ hx _ hy hxy ↦ by
  rw [bolthausenBinaryEntropy_eq_binEntropy, bolthausenBinaryEntropy_eq_binEntropy]
  exact Real.binEntropy_strictAntiOn ⟨by linarith [hx.1], by linarith [hx.2]⟩
    ⟨by linarith [hy.1], by linarith [hy.2]⟩ (by linarith)

/-- Strict positivity of `bolthausenBinaryEntropy s` on $(-1, 1)$. -/
theorem bolthausenBinaryEntropy_pos {s : ℝ} (hs : s ∈ Set.Ioo (-1) 1) :
    0 < bolthausenBinaryEntropy s :=
  bolthausenBinaryEntropy_eq_binEntropy s ▸ Real.binEntropy_pos (by linarith [hs.1])
    (by linarith [hs.2])

/-- `bolthausenBinaryEntropy` maps $[-1, 1]$ into $[0, 1]$. -/
theorem bolthausenBinaryEntropy_mem_Icc {s : ℝ} (hs : s ∈ Set.Icc (-1) 1) :
    bolthausenBinaryEntropy s ∈ Set.Icc 0 1 := by
  rw [bolthausenBinaryEntropy_eq_binEntropy]
  refine ⟨Real.binEntropy_nonneg (by linarith [hs.1]) (by linarith [hs.2]), ?_⟩
  have hlog2 := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num)
  exact Real.binEntropy_le_log_two.trans (by linarith)

/-- Existence and uniqueness of $m_* > 0$ solving $I(m_*) = 1/4$. -/
theorem existsUnique_bolthausenCriticalMag :
    ∃! s : ℝ, 0 < s ∧ bolthausenBinaryEntropy s = 1 / 4 := by
  have hlt1_of_eq {s : ℝ} (hI : bolthausenBinaryEntropy s = 1 / 4) : s < 1 := by
    by_contra! hge
    have hle : bolthausenBinaryEntropy s ≤ 0 :=
      bolthausenBinaryEntropy_eq_binEntropy s ▸ Real.binEntropy_nonpos_of_one_le (by linarith)
    linarith
  have hquarter_mem : (1 / 4 : ℝ) ∈
      Set.Icc (bolthausenBinaryEntropy 1) (bolthausenBinaryEntropy 0) := by
    rw [bolthausenBinaryEntropy_one, bolthausenBinaryEntropy_zero]
    exact ⟨by norm_num, by linarith [Real.log_two_gt_d9]⟩
  obtain ⟨s₀, hs₀, hIs₀⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1)
    continuous_bolthausenBinaryEntropy.continuousOn hquarter_mem
  have hs₀_pos : 0 < s₀ := lt_of_le_of_ne hs₀.1 fun h0 ↦ by
    rw [← h0, bolthausenBinaryEntropy_zero] at hIs₀; linarith [Real.log_two_gt_d9]
  exact ⟨s₀, ⟨hs₀_pos, hIs₀⟩, fun s ⟨hs, hIs⟩ ↦ strictAntiOn_bolthausenBinaryEntropy.injOn
    ⟨hs.le, (hlt1_of_eq hIs).le⟩ hs₀ (hIs.trans hIs₀.symm)⟩

/-- Positive critical magnetization threshold $m_* \in (0, 1)$ solving $I(m_*) = 1/4$. -/
noncomputable def bolthausenCriticalMag : ℝ :=
  Classical.choose existsUnique_bolthausenCriticalMag.exists

/-- Strict positivity $m_* > 0$ of `bolthausenCriticalMag`. -/
theorem bolthausenCriticalMag_pos : 0 < bolthausenCriticalMag :=
  (Classical.choose_spec existsUnique_bolthausenCriticalMag.exists).1

@[simp, grind =] theorem bolthausenBinaryEntropy_bolthausenCriticalMag :
    bolthausenBinaryEntropy bolthausenCriticalMag = 1 / 4 :=
  (Classical.choose_spec existsUnique_bolthausenCriticalMag.exists).2

/-- Upper bound $m_* < 1$ on `bolthausenCriticalMag`. -/
theorem bolthausenCriticalMag_lt_one : bolthausenCriticalMag < 1 := by
  by_contra! hge
  have hle : bolthausenBinaryEntropy bolthausenCriticalMag ≤ 0 :=
    bolthausenBinaryEntropy_eq_binEntropy _ ▸ Real.binEntropy_nonpos_of_one_le (by linarith)
  linarith [bolthausenBinaryEntropy_bolthausenCriticalMag]

/-- Membership $m_* \in (0, 1)$ of `bolthausenCriticalMag`. -/
theorem bolthausenCriticalMag_mem_Ioo : bolthausenCriticalMag ∈ Set.Ioo 0 1 :=
  ⟨bolthausenCriticalMag_pos, bolthausenCriticalMag_lt_one⟩

/-- Any $s > 0$ solving $I(s) = 1/4$ equals `bolthausenCriticalMag`. -/
theorem bolthausenCriticalMag_eq {s : ℝ} (hs : 0 < s)
    (hI : bolthausenBinaryEntropy s = 1 / 4) : s = bolthausenCriticalMag :=
  existsUnique_bolthausenCriticalMag.unique ⟨hs, hI⟩
    ⟨bolthausenCriticalMag_pos, bolthausenBinaryEntropy_bolthausenCriticalMag⟩

/-- For $s \in [-1, 1]$, $I(s) < 1/4$ holds if and only if $|s| > m_*$. -/
theorem bolthausenBinaryEntropy_lt_quarter_iff {s : ℝ} (hs : s ∈ Set.Icc (-1) 1) :
    bolthausenBinaryEntropy s < 1 / 4 ↔ bolthausenCriticalMag < |s| := by
  have habs_eq : bolthausenBinaryEntropy |s| = bolthausenBinaryEntropy s := by
    rcases le_or_gt 0 s with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h, bolthausenBinaryEntropy_neg]
  have habs_mem : |s| ∈ Set.Icc (0 : ℝ) 1 := ⟨abs_nonneg s, abs_le.mpr hs⟩
  have hm_mem : bolthausenCriticalMag ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨bolthausenCriticalMag_pos.le, bolthausenCriticalMag_lt_one.le⟩
  rw [← habs_eq, ← bolthausenBinaryEntropy_bolthausenCriticalMag]
  rcases lt_trichotomy bolthausenCriticalMag |s| with hlt | heq | hgt
  · exact iff_of_true (strictAntiOn_bolthausenBinaryEntropy hm_mem habs_mem hlt) hlt
  · rw [heq]; simp
  · exact iff_of_false (not_lt_of_gt (strictAntiOn_bolthausenBinaryEntropy habs_mem hm_mem hgt))
      (not_lt_of_gt hgt)

/-- Quantitative upper bound $m_* < 9/10$ on `bolthausenCriticalMag`. -/
theorem bolthausenCriticalMag_lt_nine_tenths : bolthausenCriticalMag < 9 / 10 := by
  have hiff := bolthausenBinaryEntropy_lt_quarter_iff
    (show (9 / 10 : ℝ) ∈ Set.Icc (-1) 1 by constructor <;> norm_num)
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 9 / 10)] at hiff; refine hiff.mp ?_
  have heval : bolthausenBinaryEntropy (9 / 10) =
      (19 / 20 : ℝ) * Real.log (20 / 19) + (1 / 20 : ℝ) * Real.log 20 := by
    rw [bolthausenBinaryEntropy_def, show (1 + 9 / 10 : ℝ) / 2 = (20 / 19 : ℝ)⁻¹ by norm_num,
      show (1 - 9 / 10 : ℝ) / 2 = (20 : ℝ)⁻¹ by norm_num, Real.log_inv, Real.log_inv]; ring
  have hlog1 := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 20 / 19) (by norm_num)
  have hexp4 : (20 : ℝ) < Real.exp 4 := by
    have hp4 := pow_lt_pow_left₀ (lt_trans (by norm_num : (5 / 2 : ℝ) < 2.7182818283)
      Real.exp_one_gt_d9) (by norm_num) (by decide : 4 ≠ 0)
    have hexp_pow : (Real.exp 1) ^ 4 = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
    linarith
  have hlog20 : Real.log 20 < 4 := by
    simpa [Real.log_exp] using Real.log_lt_log (by norm_num : (0 : ℝ) < 20) hexp4
  rw [heval]; linarith

/-! ### Magnetization slice, restricted/complementary partitions, and restricted free energy -/

/-- Empirical sample magnetization $s_\sigma = \frac{1}{N} \sum_{i=1}^N \sigma_i$. -/
noncomputable def bolthausenSampleMag {N : ℕ} (σ : Fin N → Bool) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, isingSpin (σ i)

/-- Definitional unfolding of `bolthausenSampleMag`. -/
theorem bolthausenSampleMag_def {N : ℕ} (σ : Fin N → Bool) :
    bolthausenSampleMag σ = (N : ℝ)⁻¹ * ∑ i : Fin N, isingSpin (σ i) := rfl

/-- The empirical magnetization `bolthausenSampleMag σ` always lies in $[-1, 1]$. -/
theorem abs_bolthausenSampleMag_le_one {N : ℕ} (σ : Fin N → Bool) :
    |bolthausenSampleMag σ| ≤ 1 := by
  rw [bolthausenSampleMag_def, abs_mul, abs_inv, abs_of_nonneg (Nat.cast_nonneg N)]
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  · have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    have hsum : |∑ i : Fin N, isingSpin (σ i)| ≤ (N : ℝ) :=
      (Finset.abs_sum_le_sum_abs _ _).trans_eq (by simp [abs_isingSpin])
    exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hNpos.le)).trans_eq
      (inv_mul_cancel₀ hNpos.ne')

/-- Empirical second-moment identity
$\frac{1}{N} \sum_{i=1}^N (\sigma_i - m)^2 = 1 + m^2 - 2 m s_\sigma$ for $N \ne 0$. -/
theorem sum_centered_sq_eq {N : ℕ} (hN : N ≠ 0) (m : ℝ) (σ : Fin N → Bool) :
    (N : ℝ)⁻¹ * (∑ i : Fin N, (isingSpin (σ i) - m) ^ 2) =
      1 + m ^ 2 - 2 * m * bolthausenSampleMag σ := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have hsq (i : Fin N) : (isingSpin (σ i) - m) ^ 2 = (1 + m ^ 2) - 2 * m * isingSpin (σ i) := by
    rw [sub_sq, isingSpin_sq]; ring
  simp_rw [hsq, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum, bolthausenSampleMag_def]
  field_simp [hNne]

/-- Magnetization slice $S_{N,m,\varepsilon} = \{\sigma : s_\sigma \in
[m - \varepsilon, m + \varepsilon]\}$. -/
noncomputable def bolthausenMagSlice (N : ℕ) (m ε : ℝ) : Finset (Fin N → Bool) :=
  Finset.univ.filter fun σ ↦ bolthausenSampleMag σ ∈ Set.Icc (m - ε) (m + ε)

/-- Definitional unfolding of `bolthausenMagSlice`. -/
theorem bolthausenMagSlice_def (N : ℕ) (m ε : ℝ) :
    bolthausenMagSlice N m ε =
      Finset.univ.filter fun σ ↦ bolthausenSampleMag σ ∈ Set.Icc (m - ε) (m + ε) := rfl

@[simp, grind =] theorem mem_bolthausenMagSlice_iff {N : ℕ} {m ε : ℝ} {σ : Fin N → Bool} :
    σ ∈ bolthausenMagSlice N m ε ↔ bolthausenSampleMag σ ∈ Set.Icc (m - ε) (m + ε) := by
  simp [bolthausenMagSlice_def]

/-- Restricted partition function
$Z_{N,\beta,m}^{\le \varepsilon}(g) = E_m[\mathbf{1}_{S_{N,m,\varepsilon}} \exp(H_{N,\beta,m})]$. -/
noncomputable def bolthausenRestrictedPartition (N : ℕ) (β m ε : ℝ)
    (g : Fin N × Fin N → ℝ) : ℝ :=
  bolthausenSpinExpect N m (fun σ ↦
    Set.indicator (bolthausenMagSlice N m ε : Set (Fin N → Bool))
      (fun τ ↦ Real.exp (bolthausenHamiltonian β m g τ)) σ)

/-- Definitional unfolding of `bolthausenRestrictedPartition`. -/
theorem bolthausenRestrictedPartition_def (N : ℕ) (β m ε : ℝ) (g : Fin N × Fin N → ℝ) :
    bolthausenRestrictedPartition N β m ε g =
      bolthausenSpinExpect N m (fun σ ↦
        Set.indicator (bolthausenMagSlice N m ε : Set (Fin N → Bool))
          (fun τ ↦ Real.exp (bolthausenHamiltonian β m g τ)) σ) := rfl

/-- Sum representation of `bolthausenRestrictedPartition` over `bolthausenMagSlice N m ε`. -/
theorem bolthausenRestrictedPartition_eq_sum (N : ℕ) (β m ε : ℝ) (g : Fin N × Fin N → ℝ) :
    bolthausenRestrictedPartition N β m ε g =
      ∑ σ ∈ bolthausenMagSlice N m ε,
        bolthausenSpinWeight N m σ * Real.exp (bolthausenHamiltonian β m g σ) :=
  bolthausenSpinExpect_indicator_finset N m (bolthausenMagSlice N m ε) _

/-- Strict positivity of `bolthausenRestrictedPartition` for $m \in (-1, 1)$ on a nonempty slice. -/
theorem bolthausenRestrictedPartition_pos {N : ℕ} {m ε : ℝ} (hm : m ∈ Set.Ioo (-1) 1)
    (hS : (bolthausenMagSlice N m ε).Nonempty) (β : ℝ) (g : Fin N × Fin N → ℝ) :
    0 < bolthausenRestrictedPartition N β m ε g := by
  rw [bolthausenRestrictedPartition_eq_sum]
  exact Finset.sum_pos (fun σ _ ↦ mul_pos (bolthausenSpinWeight_pos hm σ) (Real.exp_pos _)) hS

/-- Continuity of `bolthausenRestrictedPartition N β m ε` in the coupling array $g$. -/
@[fun_prop] theorem continuous_bolthausenRestrictedPartition (N : ℕ) (β m ε : ℝ) :
    Continuous (bolthausenRestrictedPartition N β m ε) := by
  change Continuous fun g ↦ bolthausenRestrictedPartition N β m ε g
  simp_rw [bolthausenRestrictedPartition_eq_sum, bolthausenHamiltonian_def]; fun_prop

/-- Annealed expectation $\mathbb{E}[Z_{N,\beta,m}^{\le \varepsilon}] =
\sum_{\sigma \in S_{N,m,\varepsilon}} p_m(\sigma)$ for $N \ne 0$. -/
theorem integral_bolthausenRestrictedPartition {N : ℕ} (hN : N ≠ 0) (β m ε : ℝ) :
    (∫ g, bolthausenRestrictedPartition N β m ε g ∂bolthausenCouplingMeasure N) =
      ∑ σ ∈ bolthausenMagSlice N m ε, bolthausenSpinWeight N m σ := by
  simp_rw [bolthausenRestrictedPartition_eq_sum]
  rw [integral_finsetSum _ fun σ _ ↦ (integrable_exp_bolthausenHamiltonian N β m σ).const_mul _]
  simp_rw [integral_const_mul, integral_exp_bolthausenHamiltonian hN, mul_one]

/-- Integrability of $\log Z_{N,\beta,m}^{\le \varepsilon}(g)$ under `bolthausenCouplingMeasure N`
when $m \in (-1, 1)$ and `bolthausenMagSlice N m ε` is nonempty. -/
theorem integrable_log_bolthausenRestrictedPartition {N : ℕ} {m ε : ℝ} (hm : m ∈ Set.Ioo (-1) 1)
    (hS : (bolthausenMagSlice N m ε).Nonempty) (β : ℝ) :
    Integrable (fun g ↦ Real.log (bolthausenRestrictedPartition N β m ε g))
      (bolthausenCouplingMeasure N) := by
  refine integrable_log_of_weighted_exp_bounds β m
    (Finset.sum_pos (fun σ _ ↦ bolthausenSpinWeight_pos hm σ) hS)
    (continuous_bolthausenRestrictedPartition N β m ε) (fun g ↦ ?_) (fun g ↦ ?_)
  · rw [bolthausenRestrictedPartition_eq_sum, Finset.sum_mul]
    exact Finset.sum_le_sum fun σ _ ↦ mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (neg_le_of_abs_le (abs_bolthausenHamiltonian_le β m g σ)))
      (bolthausenSpinWeight_pos hm σ).le
  · rw [bolthausenRestrictedPartition_eq_sum, Finset.sum_mul]
    exact Finset.sum_le_sum fun σ _ ↦ mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr ((le_abs_self _).trans (abs_bolthausenHamiltonian_le β m g σ)))
      (bolthausenSpinWeight_pos hm σ).le

/-- Complementary partition function
$Z_{N,\beta,m}^{> \varepsilon}(g) = E_m[\mathbf{1}_{S_{N,m,\varepsilon}^\complement}
\exp(H_{N,\beta,m})]$. -/
noncomputable def bolthausenComplPartition (N : ℕ) (β m ε : ℝ)
    (g : Fin N × Fin N → ℝ) : ℝ :=
  bolthausenSpinExpect N m (fun σ ↦
    Set.indicator (bolthausenMagSlice N m ε : Set (Fin N → Bool))ᶜ
      (fun τ ↦ Real.exp (bolthausenHamiltonian β m g τ)) σ)

/-- Definitional unfolding of `bolthausenComplPartition`. -/
theorem bolthausenComplPartition_def (N : ℕ) (β m ε : ℝ) (g : Fin N × Fin N → ℝ) :
    bolthausenComplPartition N β m ε g =
      bolthausenSpinExpect N m (fun σ ↦
        Set.indicator (bolthausenMagSlice N m ε : Set (Fin N → Bool))ᶜ
          (fun τ ↦ Real.exp (bolthausenHamiltonian β m g τ)) σ) := rfl

/-- Sum representation of `bolthausenComplPartition` over `(bolthausenMagSlice N m ε)ᶜ`. -/
theorem bolthausenComplPartition_eq_sum (N : ℕ) (β m ε : ℝ) (g : Fin N × Fin N → ℝ) :
    bolthausenComplPartition N β m ε g =
      ∑ σ ∈ (bolthausenMagSlice N m ε)ᶜ,
        bolthausenSpinWeight N m σ * Real.exp (bolthausenHamiltonian β m g σ) := by
  rw [bolthausenComplPartition_def, ← Finset.coe_compl]
  exact bolthausenSpinExpect_indicator_finset N m (bolthausenMagSlice N m ε)ᶜ _

/-- Nonnegativity of `bolthausenComplPartition` for $m \in [-1, 1]$. -/
theorem bolthausenComplPartition_nonneg {N : ℕ} {m : ℝ} (hm : m ∈ Set.Icc (-1) 1) (β ε : ℝ)
    (g : Fin N × Fin N → ℝ) : 0 ≤ bolthausenComplPartition N β m ε g := by
  rw [bolthausenComplPartition_eq_sum]
  exact Finset.sum_nonneg fun σ _ ↦
    mul_nonneg (bolthausenSpinWeight_nonneg hm σ) (Real.exp_pos _).le

/-- Partition decomposition
$Z_{N,\beta,m} = Z_{N,\beta,m}^{\le \varepsilon} + Z_{N,\beta,m}^{> \varepsilon}$. -/
theorem bolthausenPartition_eq_add_compl (N : ℕ) (β m ε : ℝ) (g : Fin N × Fin N → ℝ) :
    bolthausenPartition N β m g =
      bolthausenRestrictedPartition N β m ε g + bolthausenComplPartition N β m ε g := by
  rw [bolthausenPartition_def, bolthausenRestrictedPartition_def, bolthausenComplPartition_def,
    bolthausenSpinExpect_def, bolthausenSpinExpect_def, bolthausenSpinExpect_def,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  by_cases hσ : σ ∈ (bolthausenMagSlice N m ε : Set (Fin N → Bool)) <;> simp [hσ]

/-- Integrability of `bolthausenComplPartition N β m ε` under `bolthausenCouplingMeasure N`. -/
theorem integrable_bolthausenComplPartition (N : ℕ) (β m ε : ℝ) :
    Integrable (bolthausenComplPartition N β m ε) (bolthausenCouplingMeasure N) := by
  change Integrable (fun g ↦ bolthausenComplPartition N β m ε g) (bolthausenCouplingMeasure N)
  simp_rw [bolthausenComplPartition_eq_sum]
  exact integrable_finsetSum _ fun σ _ ↦
    (integrable_exp_bolthausenHamiltonian N β m σ).const_mul _

/-- Annealed expectation $\mathbb{E}[Z_{N,\beta,m}^{> \varepsilon}] =
\sum_{\sigma \in S_{N,m,\varepsilon}^\complement} p_m(\sigma)$ for $N \ne 0$. -/
theorem integral_bolthausenComplPartition {N : ℕ} (hN : N ≠ 0) (β m ε : ℝ) :
    (∫ g, bolthausenComplPartition N β m ε g ∂bolthausenCouplingMeasure N) =
      ∑ σ ∈ (bolthausenMagSlice N m ε)ᶜ, bolthausenSpinWeight N m σ := by
  simp_rw [bolthausenComplPartition_eq_sum]
  rw [integral_finsetSum _ fun σ _ ↦ (integrable_exp_bolthausenHamiltonian N β m σ).const_mul _]
  simp_rw [integral_const_mul, integral_exp_bolthausenHamiltonian hN, mul_one]

/-- Quenched restricted free energy per spin
$F_{N,\beta,m}^{\le \varepsilon} = \mathbb{E}[\frac{1}{N} \log Z_{N,\beta,m}^{\le \varepsilon}]$. -/
noncomputable def bolthausenRestrictedFreeEnergy (N : ℕ) (β m ε : ℝ) : ℝ :=
  ∫ g, ((N : ℝ)⁻¹ * Real.log (bolthausenRestrictedPartition N β m ε g))
    ∂bolthausenCouplingMeasure N

/-- Definitional unfolding of `bolthausenRestrictedFreeEnergy`. -/
theorem bolthausenRestrictedFreeEnergy_def (N : ℕ) (β m ε : ℝ) :
    bolthausenRestrictedFreeEnergy N β m ε =
      ∫ g, ((N : ℝ)⁻¹ * Real.log (bolthausenRestrictedPartition N β m ε g))
        ∂bolthausenCouplingMeasure N := rfl

end Papers.arxiv_2412_04336
