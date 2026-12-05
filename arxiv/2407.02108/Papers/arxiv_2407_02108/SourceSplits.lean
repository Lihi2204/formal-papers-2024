module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olivier Pironneau, "Numerical Simulation of
   Polarized Light and Temperature with a Refractive Interface", arXiv:2407.02108,
   https://arxiv.org/abs/2407.02108. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_02108.ModelAndStokes
public import Papers.arxiv_2407_02108.FresnelConditions
public import Papers.arxiv_2407_02108.CharacteristicsAndGluing

import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Tactic.FinCases

/-!
# Half-Moments, Symmetric Kernels, Quadratic Source Splits, and Positivity (Section 8)

Formalization of the moment operators, attenuation kernels, quadratic source decompositions, and
nonnegativity/monotonicity properties of Section 8 of Olivier Pironneau, *"Numerical Simulation of
Polarized Light and Temperature with a Refractive Interface"* (`arXiv:2407.02108`), using standard
Lean axioms:

1. Half-moment operator `halfMoment`, nonnegativity, monotonicity, additivity, subtractivity, and
   basis transformation `[I_l, I_r]^T ↦ [I, Q]^T`.
2. Symmetric attenuation kernel `psiKernel` and direct volume kernel `directKernel`.
3. Repaired quadratic source splits `iqSourceSplit` (with `S_2^0 = -H, S_2^2 = H`) and
   `ilIrSourceSplit` (with factor-of-2 repaired scattering coefficients), plus basis equivalence.
4. Section 8.2 moment identities (`two_J0_sub_two_J2_eq`, `three_J0_sub_two_J2_eq`) and
   nonnegativity/monotonicity of `ilIrSource`.
-/

public section

namespace Papers.arxiv_2407_02108
noncomputable section

open Matrix MeasureTheory Filter
open scoped Topology Interval

private lemma eval_intervalIntegral_fin2 {f : ℝ → Fin 2 → ℝ} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) (i : Fin 2) :
    (∫ x in a..b, f x) i = ∫ x in a..b, f x i := by
  let p := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i
  simpa [p] using (p.intervalIntegral_comp_comm hf).symm

private lemma intervalIntegrable_fin2_iff {f : ℝ → Fin 2 → ℝ} {a b : ℝ} :
    IntervalIntegrable f volume a b ↔
      ∀ i : Fin 2, IntervalIntegrable (fun x ↦ f x i) volume a b := by
  simp only [intervalIntegrable_iff]; exact integrable_pi_iff

private lemma intervalIntegrable_pow_smul_fin2 {f : ℝ → Fin 2 → ℝ} {a b : ℝ} (k : ℕ)
    (hf : IntervalIntegrable f volume a b) :
    IntervalIntegrable (fun μ ↦ μ ^ k • f μ) volume a b :=
  hf.continuousOn_smul ((continuous_pow k).continuousOn)

/-! ### 1. Half-Moments -/

/-- Half-moment operator $M_k(f) = \frac{1}{2} \int_{-1}^1 \mu^k f(\mu)\,d\mu$. -/
def halfMoment (f : ℝ → Fin 2 → ℝ) (k : ℕ) : Fin 2 → ℝ :=
  (1 / 2 : ℝ) • ∫ μ in (-1 : ℝ)..1, μ ^ k • f μ

/-- Definitional unfolding of `halfMoment`. -/
theorem halfMoment_def : halfMoment = fun f k ↦
    (1 / 2 : ℝ) • ∫ μ in (-1 : ℝ)..1, μ ^ k • f μ := (rfl)

/-- Evaluation formula for `halfMoment`. -/
@[simp, grind =] theorem halfMoment_apply (f : ℝ → Fin 2 → ℝ) (k : ℕ) :
    halfMoment f k = (1 / 2 : ℝ) • ∫ μ in (-1 : ℝ)..1, μ ^ k • f μ := (rfl)

/-- Nonnegativity of `halfMoment f k` for even `k` and nonnegative `f` on `[-1, 1]`. -/
theorem halfMoment_nonneg {f : ℝ → Fin 2 → ℝ} {k : ℕ} (hk : Even k)
    (hf_nn : ∀ μ ∈ Set.Icc (-1 : ℝ) 1, ∀ i, 0 ≤ f μ i) (i : Fin 2) :
    0 ≤ halfMoment f k i := by
  rw [halfMoment_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hint : IntervalIntegrable (fun μ ↦ μ ^ k • f μ) volume (-1) 1
  · rw [eval_intervalIntegral_fin2 hint i]
    refine mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg (by norm_num) fun μ hμ ↦ ?_)
    exact mul_nonneg (hk.pow_nonneg μ) (hf_nn μ hμ i)
  · rw [intervalIntegral.integral_undef hint]; simp

/-- Monotonicity of `halfMoment f k` for even `k` on integrable functions over `[-1, 1]`. -/
theorem halfMoment_mono {f g : ℝ → Fin 2 → ℝ} {k : ℕ} (hk : Even k)
    (hf : IntervalIntegrable f volume (-1) 1) (hg : IntervalIntegrable g volume (-1) 1)
    (hfg : ∀ μ ∈ Set.Icc (-1 : ℝ) 1, ∀ i, f μ i ≤ g μ i) (i : Fin 2) :
    halfMoment f k i ≤ halfMoment g k i := by
  have hf' := intervalIntegrable_pow_smul_fin2 k hf
  have hg' := intervalIntegrable_pow_smul_fin2 k hg
  rw [halfMoment_apply, halfMoment_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    eval_intervalIntegral_fin2 hf' i, eval_intervalIntegral_fin2 hg' i]
  refine mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on (by norm_num)
    ((intervalIntegrable_fin2_iff.mp hf') i) ((intervalIntegrable_fin2_iff.mp hg') i)
    fun μ hμ ↦ mul_le_mul_of_nonneg_left (hfg μ hμ i) (hk.pow_nonneg μ)) (by norm_num)

/-- Additivity of `halfMoment`. -/
theorem halfMoment_add {f g : ℝ → Fin 2 → ℝ} (k : ℕ)
    (hf : IntervalIntegrable f volume (-1) 1) (hg : IntervalIntegrable g volume (-1) 1) :
    halfMoment (fun μ ↦ f μ + g μ) k = halfMoment f k + halfMoment g k := by
  have hf' := intervalIntegrable_pow_smul_fin2 k hf
  have hg' := intervalIntegrable_pow_smul_fin2 k hg
  simp only [halfMoment_apply]
  rw [show (fun μ ↦ μ ^ k • (f μ + g μ)) = fun μ ↦ μ ^ k • f μ + μ ^ k • g μ from
      funext fun μ ↦ smul_add _ _ _,
    intervalIntegral.integral_add hf' hg', smul_add]

/-- Subtractivity of `halfMoment`. -/
theorem halfMoment_sub {f g : ℝ → Fin 2 → ℝ} (k : ℕ)
    (hf : IntervalIntegrable f volume (-1) 1) (hg : IntervalIntegrable g volume (-1) 1) :
    halfMoment (fun μ ↦ f μ - g μ) k = halfMoment f k - halfMoment g k := by
  have hf' := intervalIntegrable_pow_smul_fin2 k hf
  have hg' := intervalIntegrable_pow_smul_fin2 k hg
  simp only [halfMoment_apply]
  rw [show (fun μ ↦ μ ^ k • (f μ - g μ)) = fun μ ↦ μ ^ k • f μ - μ ^ k • g μ from
      funext fun μ ↦ smul_sub _ _ _,
    intervalIntegral.integral_sub hf' hg', smul_sub]

/-- Basis change for half-moments: $[J_k, K_k]^T = \mathbf{T} [J'_k, K'_k]^T$. -/
theorem halfMoment_ilIrToIQ {f : ℝ → Fin 2 → ℝ} (k : ℕ)
    (hf : IntervalIntegrable f volume (-1) 1) :
    halfMoment (fun μ ↦ ilIrToIQMatrix *ᵥ f μ) k = ilIrToIQMatrix *ᵥ halfMoment f k := by
  let L := (Matrix.mulVecLin ilIrToIQMatrix).toContinuousLinearMap
  have hf' := intervalIntegrable_pow_smul_fin2 k hf
  simp only [halfMoment_apply]
  have hcomm : ∫ μ in (-1 : ℝ)..1, μ ^ k • (ilIrToIQMatrix *ᵥ f μ) =
      ilIrToIQMatrix *ᵥ ∫ μ in (-1 : ℝ)..1, μ ^ k • f μ := by
    change ∫ μ in (-1 : ℝ)..1, μ ^ k • L (f μ) = L (∫ μ in (-1 : ℝ)..1, μ ^ k • f μ)
    rw [← L.intervalIntegral_comp_comm hf']
    exact intervalIntegral.integral_congr fun μ _ ↦ by simp
  rw [hcomm, Matrix.mulVec_smul]

/-! ### 2. Symmetric Attenuation Kernel and Direct Kernel -/

/-- Symmetric attenuation kernel $\psi(z, z') = \mathbf{1}_{z'<z}\phi(z',z) +
\mathbf{1}_{z<z'}\phi(z,z') + \mathbf{1}_{z=z'}$. -/
def psiKernel (κ n : ℝ → ℝ) (z μ z' : ℝ) : ℝ :=
  if z' < z then attenuation κ n z μ z' z
  else if z < z' then attenuation κ n z μ z z' else 1

/-- Definitional unfolding of `psiKernel`. -/
theorem psiKernel_def : psiKernel = fun κ n z μ z' ↦
    if z' < z then attenuation κ n z μ z' z
    else if z < z' then attenuation κ n z μ z z' else 1 := (rfl)

/-- Evaluation formula for `psiKernel`. -/
@[simp, grind =] theorem psiKernel_apply (κ n : ℝ → ℝ) (z μ z' : ℝ) :
    psiKernel κ n z μ z' =
      if z' < z then attenuation κ n z μ z' z
      else if z < z' then attenuation κ n z μ z z' else 1 := (rfl)

/-- Nonnegativity of `psiKernel` everywhere. -/
theorem psiKernel_nonneg (κ n : ℝ → ℝ) (z μ z' : ℝ) : 0 ≤ psiKernel κ n z μ z' := by
  rw [psiKernel_apply]; split_ifs
  · exact (attenuation_pos κ n z μ z' z).le
  · exact (attenuation_pos κ n z μ z z').le
  · exact zero_le_one

/-- Upper bound `psiKernel ≤ 1` when `κ ≥ 0` on `[[z, z']]`. -/
theorem psiKernel_le_one {κ n : ℝ → ℝ} {z μ z' : ℝ} (hκ : ∀ y ∈ Set.uIcc z z', 0 ≤ κ y) :
    psiKernel κ n z μ z' ≤ 1 := by
  rw [psiKernel_apply]; split_ifs with h1 h2
  · rw [Set.uIcc_of_ge h1.le] at hκ
    exact attenuation_le_one h1.le hκ
  · rw [Set.uIcc_of_le h2.le] at hκ
    exact attenuation_le_one h2.le hκ
  · exact le_rfl

/-- Direct volume kernel $\int_0^1 \mu^k \psi(z, \mu, z') \eta^p(n_z / n_{z'})\,d\mu$
guarded by `0 < charSnellCos n z μ z'`. -/
def directKernel (κ n : ℝ → ℝ) (k : ℕ) (p : ℤ) (z z' : ℝ) : ℝ :=
  ∫ μ in (0 : ℝ)..1, μ ^ k * psiKernel κ n z μ z' *
    (if 0 < charSnellCos n z μ z' then charSnellCos n z μ z' ^ p else 0)

/-- Definitional unfolding of `directKernel`. -/
theorem directKernel_def : directKernel = fun κ n k p z z' ↦
    ∫ μ in (0 : ℝ)..1, μ ^ k * psiKernel κ n z μ z' *
      (if 0 < charSnellCos n z μ z' then charSnellCos n z μ z' ^ p else 0) := (rfl)

/-- Evaluation formula for `directKernel`. -/
@[simp, grind =] theorem directKernel_apply (κ n : ℝ → ℝ) (k : ℕ) (p : ℤ) (z z' : ℝ) :
    directKernel κ n k p z z' = ∫ μ in (0 : ℝ)..1, μ ^ k * psiKernel κ n z μ z' *
      (if 0 < charSnellCos n z μ z' then charSnellCos n z μ z' ^ p else 0) := (rfl)

/-- Nonnegativity of `directKernel` everywhere. -/
theorem directKernel_nonneg (κ n : ℝ → ℝ) (k : ℕ) (p : ℤ) (z z' : ℝ) :
    0 ≤ directKernel κ n k p z z' := by
  rw [directKernel_apply]
  refine intervalIntegral.integral_nonneg zero_le_one fun μ hμ ↦ ?_
  refine mul_nonneg (mul_nonneg (pow_nonneg hμ.1 k) (psiKernel_nonneg κ n z μ z')) ?_
  split_ifs with h
  · exact zpow_nonneg h.le p
  · exact le_rfl

/-! ### 3. Repaired Quadratic Source Splits -/

/-- Repaired quadratic decomposition `(S_0, S_2)` of the `[I, Q]^T` source `\eqref{SS}`
(`S_2^0 = -H` and `S_2^2 = H`, repairing L851-L853). -/
def iqSourceSplit (κ a_s β tildeB J0 J2 K0 K2 : ℝ) : (Fin 2 → ℝ) × (Fin 2 → ℝ) :=
  let H := (9 * β * scatteringCoeff κ a_s / 8) * (J2 - J0 / 3 - K0 + K2)
  (![absorptionCoeff κ a_s * tildeB + scatteringCoeff κ a_s * J0 - H / 3, -H], ![H, H])

/-- Definitional unfolding of `iqSourceSplit`. -/
theorem iqSourceSplit_def : iqSourceSplit = fun κ a_s β tildeB J0 J2 K0 K2 ↦
    let H := (9 * β * scatteringCoeff κ a_s / 8) * (J2 - J0 / 3 - K0 + K2)
    (![absorptionCoeff κ a_s * tildeB + scatteringCoeff κ a_s * J0 - H / 3, -H], ![H, H]) := (rfl)

/-- Evaluation formula for `iqSourceSplit`. -/
@[simp, grind =] theorem iqSourceSplit_apply (κ a_s β tildeB J0 J2 K0 K2 : ℝ) :
    iqSourceSplit κ a_s β tildeB J0 J2 K0 K2 =
      let H := (9 * β * scatteringCoeff κ a_s / 8) * (J2 - J0 / 3 - K0 + K2)
      (![absorptionCoeff κ a_s * tildeB + scatteringCoeff κ a_s * J0 - H / 3, -H], ![H, H]) :=
  (rfl)

/-- Equivalence between `iqSourceSplit` and `iqSource` on half-moments of `(I, Q)`. -/
theorem iqSourceSplit_eq_iqSource (κ a_s β tildeB : ℝ) {IQ : ℝ → Fin 2 → ℝ}
    (hIQ : IntervalIntegrable IQ volume (-1) 1) (μ : ℝ) :
    let sp := iqSourceSplit κ a_s β tildeB (halfMoment IQ 0 0) (halfMoment IQ 2 0)
      (halfMoment IQ 0 1) (halfMoment IQ 2 1)
    sp.1 + (μ ^ 2) • sp.2 =
      iqSource κ a_s β tildeB (fun μ' ↦ IQ μ' 0) (fun μ' ↦ IQ μ' 1) μ := by
  have hI : IntervalIntegrable (fun μ' ↦ IQ μ' 0) volume (-1) 1 :=
    (intervalIntegrable_fin2_iff.mp hIQ) 0
  have hQ : IntervalIntegrable (fun μ' ↦ IQ μ' 1) volume (-1) 1 :=
    (intervalIntegrable_fin2_iff.mp hIQ) 1
  have hI2 : IntervalIntegrable (fun μ' ↦ μ' ^ 2 * IQ μ' 0) volume (-1) 1 :=
    hI.continuousOn_mul ((continuous_pow 2).continuousOn)
  have hQ2 : IntervalIntegrable (fun μ' ↦ μ' ^ 2 * IQ μ' 1) volume (-1) 1 :=
    hQ.continuousOn_mul ((continuous_pow 2).continuousOn)
  have hJ0 : halfMoment IQ 0 0 = (1 / 2 : ℝ) * ∫ μ' in (-1 : ℝ)..1, IQ μ' 0 := by
    rw [halfMoment_apply, Pi.smul_apply, smul_eq_mul,
      eval_intervalIntegral_fin2 (intervalIntegrable_pow_smul_fin2 0 hIQ) 0]
    simp
  have hK0 : halfMoment IQ 0 1 = (1 / 2 : ℝ) * ∫ μ' in (-1 : ℝ)..1, IQ μ' 1 := by
    rw [halfMoment_apply, Pi.smul_apply, smul_eq_mul,
      eval_intervalIntegral_fin2 (intervalIntegrable_pow_smul_fin2 0 hIQ) 1]
    simp
  have hJ2 : halfMoment IQ 2 0 = (1 / 2 : ℝ) * ∫ μ' in (-1 : ℝ)..1, μ' ^ 2 * IQ μ' 0 := by
    rw [halfMoment_apply, Pi.smul_apply, smul_eq_mul,
      eval_intervalIntegral_fin2 (intervalIntegrable_pow_smul_fin2 2 hIQ) 0]
    simp
  have hK2 : halfMoment IQ 2 1 = (1 / 2 : ℝ) * ∫ μ' in (-1 : ℝ)..1, μ' ^ 2 * IQ μ' 1 := by
    rw [halfMoment_apply, Pi.smul_apply, smul_eq_mul,
      eval_intervalIntegral_fin2 (intervalIntegrable_pow_smul_fin2 2 hIQ) 1]
    simp
  have hint_iq : ∫ μ' in (-1 : ℝ)..1,
      (legendreP2 μ' * IQ μ' 0 - (1 - legendreP2 μ') * IQ μ' 1) =
      (3 / 2 : ℝ) * (∫ μ' in (-1 : ℝ)..1, μ' ^ 2 * IQ μ' 0) -
        (1 / 2 : ℝ) * (∫ μ' in (-1 : ℝ)..1, IQ μ' 0) -
        (3 / 2 : ℝ) * (∫ μ' in (-1 : ℝ)..1, IQ μ' 1) +
        (3 / 2 : ℝ) * (∫ μ' in (-1 : ℝ)..1, μ' ^ 2 * IQ μ' 1) := by
    have hfun : (fun μ' ↦ legendreP2 μ' * IQ μ' 0 - (1 - legendreP2 μ') * IQ μ' 1) =
        fun μ' ↦ ((3 / 2 : ℝ) * (μ' ^ 2 * IQ μ' 0) - (1 / 2 : ℝ) * IQ μ' 0) -
          ((3 / 2 : ℝ) * IQ μ' 1 - (3 / 2 : ℝ) * (μ' ^ 2 * IQ μ' 1)) := by
      ext μ'; rw [legendreP2_eq]; ring
    rw [hfun, intervalIntegral.integral_sub ((hI2.const_mul _).sub (hI.const_mul _))
      ((hQ.const_mul _).sub (hQ2.const_mul _)),
      intervalIntegral.integral_sub (hI2.const_mul _) (hI.const_mul _),
      intervalIntegral.integral_sub (hQ.const_mul _) (hQ2.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    ring
  dsimp only
  ext i; fin_cases i
  · simp only [Fin.reduceFinMk, iqSourceSplit_apply, iqSource_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Matrix.cons_val_zero]
    rw [hint_iq, hJ0, hJ2, hK0, hK2, legendreP2_eq]; ring
  · simp only [Fin.reduceFinMk, iqSourceSplit_apply, iqSource_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [hint_iq, hJ0, hJ2, hK0, hK2, legendreP2_eq]; ring

/-- Factor-of-2 repaired quadratic decomposition `(S'_0, S'_2)` of the `[I_l, I_r]^T` source
`\eqref{sourcep}` (`3 * β * κ_s / 4` and `(1 - β) * κ_s / 2`, repairing L902-L909 and
L917-L925). -/
def ilIrSourceSplit (κ a_s β tildeB J0' J2' K0' : ℝ) : (Fin 2 → ℝ) × (Fin 2 → ℝ) :=
  let ks := scatteringCoeff κ a_s
  let ka := absorptionCoeff κ a_s
  (![(3 * β * ks / 4) * (2 * J0' - 2 * J2') + ((1 - β) * ks / 2) * (J0' + K0') + ka / 2 * tildeB,
     (3 * β * ks / 4) * (J2' + K0') + ((1 - β) * ks / 2) * (J0' + K0') + ka / 2 * tildeB],
   ![(3 * β * ks / 4) * (3 * J2' - 2 * J0' + K0'), 0])

/-- Definitional unfolding of `ilIrSourceSplit`. -/
theorem ilIrSourceSplit_def : ilIrSourceSplit = fun κ a_s β tildeB J0' J2' K0' ↦
    let ks := scatteringCoeff κ a_s
    let ka := absorptionCoeff κ a_s
    (![(3 * β * ks / 4) * (2 * J0' - 2 * J2') +
        ((1 - β) * ks / 2) * (J0' + K0') + ka / 2 * tildeB,
       (3 * β * ks / 4) * (J2' + K0') +
        ((1 - β) * ks / 2) * (J0' + K0') + ka / 2 * tildeB],
     ![(3 * β * ks / 4) * (3 * J2' - 2 * J0' + K0'), 0]) := (rfl)

/-- Evaluation formula for `ilIrSourceSplit`. -/
@[simp, grind =] theorem ilIrSourceSplit_apply (κ a_s β tildeB J0' J2' K0' : ℝ) :
    ilIrSourceSplit κ a_s β tildeB J0' J2' K0' =
      let ks := scatteringCoeff κ a_s
      let ka := absorptionCoeff κ a_s
      (![(3 * β * ks / 4) * (2 * J0' - 2 * J2') +
          ((1 - β) * ks / 2) * (J0' + K0') + ka / 2 * tildeB,
         (3 * β * ks / 4) * (J2' + K0') +
          ((1 - β) * ks / 2) * (J0' + K0') + ka / 2 * tildeB],
       ![(3 * β * ks / 4) * (3 * J2' - 2 * J0' + K0'), 0]) := (rfl)

/-- Equivalence between `ilIrSourceSplit` and `ilIrSource` on half-moments of `(I_l, I_r)`. -/
theorem ilIrSourceSplit_eq_ilIrSource (κ a_s β tildeB : ℝ) {IlIr : ℝ → Fin 2 → ℝ}
    (hIlIr : IntervalIntegrable IlIr volume (-1) 1) (μ : ℝ) :
    let sp := ilIrSourceSplit κ a_s β tildeB (halfMoment IlIr 0 0) (halfMoment IlIr 2 0)
      (halfMoment IlIr 0 1)
    sp.1 + (μ ^ 2) • sp.2 =
      ilIrSource κ a_s β tildeB (fun μ' ↦ IlIr μ' 0) (fun μ' ↦ IlIr μ' 1) μ := by
  have hIl : IntervalIntegrable (fun μ' ↦ IlIr μ' 0) volume (-1) 1 :=
    (intervalIntegrable_fin2_iff.mp hIlIr) 0
  have hIr : IntervalIntegrable (fun μ' ↦ IlIr μ' 1) volume (-1) 1 :=
    (intervalIntegrable_fin2_iff.mp hIlIr) 1
  have hIl2 : IntervalIntegrable (fun μ' ↦ μ' ^ 2 * IlIr μ' 0) volume (-1) 1 :=
    hIl.continuousOn_mul ((continuous_pow 2).continuousOn)
  have hJ0' : halfMoment IlIr 0 0 = (1 / 2 : ℝ) * ∫ μ' in (-1 : ℝ)..1, IlIr μ' 0 := by
    rw [halfMoment_apply, Pi.smul_apply, smul_eq_mul,
      eval_intervalIntegral_fin2 (intervalIntegrable_pow_smul_fin2 0 hIlIr) 0]; simp
  have hK0' : halfMoment IlIr 0 1 = (1 / 2 : ℝ) * ∫ μ' in (-1 : ℝ)..1, IlIr μ' 1 := by
    rw [halfMoment_apply, Pi.smul_apply, smul_eq_mul,
      eval_intervalIntegral_fin2 (intervalIntegrable_pow_smul_fin2 0 hIlIr) 1]; simp
  have hJ2' : halfMoment IlIr 2 0 = (1 / 2 : ℝ) * ∫ μ' in (-1 : ℝ)..1, μ' ^ 2 * IlIr μ' 0 := by
    rw [halfMoment_apply, Pi.smul_apply, smul_eq_mul,
      eval_intervalIntegral_fin2 (intervalIntegrable_pow_smul_fin2 2 hIlIr) 0]; simp
  have hint0 : ∫ μ' in (-1 : ℝ)..1,
      ((2 * (1 - μ' ^ 2) * (1 - μ ^ 2) + μ' ^ 2 * μ ^ 2) * IlIr μ' 0 + μ ^ 2 * IlIr μ' 1) =
      2 * (1 - μ ^ 2) * (∫ μ' in (-1 : ℝ)..1, IlIr μ' 0) +
        (3 * μ ^ 2 - 2) * (∫ μ' in (-1 : ℝ)..1, μ' ^ 2 * IlIr μ' 0) +
        μ ^ 2 * (∫ μ' in (-1 : ℝ)..1, IlIr μ' 1) := by
    have hfun : (fun μ' ↦ (2 * (1 - μ' ^ 2) * (1 - μ ^ 2) + μ' ^ 2 * μ ^ 2) * IlIr μ' 0 +
        μ ^ 2 * IlIr μ' 1) = fun μ' ↦ (2 * (1 - μ ^ 2)) * IlIr μ' 0 +
          (3 * μ ^ 2 - 2) * (μ' ^ 2 * IlIr μ' 0) + μ ^ 2 * IlIr μ' 1 := by
      ext μ'; ring
    rw [hfun, intervalIntegral.integral_add ((hIl.const_mul _).add (hIl2.const_mul _))
        (hIr.const_mul _),
      intervalIntegral.integral_add (hIl.const_mul _) (hIl2.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
  have hint1 : ∫ μ' in (-1 : ℝ)..1, (μ' ^ 2 * IlIr μ' 0 + IlIr μ' 1) =
      (∫ μ' in (-1 : ℝ)..1, μ' ^ 2 * IlIr μ' 0) + ∫ μ' in (-1 : ℝ)..1, IlIr μ' 1 :=
    intervalIntegral.integral_add hIl2 hIr
  have hint_sum : ∫ μ' in (-1 : ℝ)..1, (IlIr μ' 0 + IlIr μ' 1) =
      (∫ μ' in (-1 : ℝ)..1, IlIr μ' 0) + ∫ μ' in (-1 : ℝ)..1, IlIr μ' 1 :=
    intervalIntegral.integral_add hIl hIr
  dsimp only
  ext i; fin_cases i
  · simp only [Fin.reduceFinMk, ilIrSourceSplit_apply, ilIrSource_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
    rw [hint0, hint_sum, hJ0', hJ2', hK0']; ring
  · simp only [Fin.reduceFinMk, ilIrSourceSplit_apply, ilIrSource_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [hint1, hint_sum, hJ0', hJ2', hK0']; ring

/-- Matrix transformation `ilIrToIQMatrix *ᵥ S'_0 = S_0` and `ilIrToIQMatrix *ᵥ S'_2 = S_2`
under `[J_k, K_k]^T = ilIrToIQMatrix *ᵥ [J'_k, K'_k]^T`. -/
theorem ilIrToIQ_sourceSplit_eq (κ a_s β tildeB J0' J2' K0' K2' : ℝ) :
    let JK0 := ilIrToIQMatrix *ᵥ ![J0', K0']
    let JK2 := ilIrToIQMatrix *ᵥ ![J2', K2']
    let sp' := ilIrSourceSplit κ a_s β tildeB J0' J2' K0'
    let sp := iqSourceSplit κ a_s β tildeB (JK0 0) (JK2 0) (JK0 1) (JK2 1)
    ilIrToIQMatrix *ᵥ sp'.1 = sp.1 ∧ ilIrToIQMatrix *ᵥ sp'.2 = sp.2 := by
  dsimp only; constructor <;> ext i <;> fin_cases i <;>
    simp only [Fin.reduceFinMk, Matrix.mulVec, dotProduct, Fin.sum_univ_two, ilIrToIQMatrix_apply,
      iqSourceSplit_apply, ilIrSourceSplit_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.isValue, zero_ne_one, and_self, and_false, false_and, ↓reduceIte, one_mul,
      neg_one_mul] <;> ring

/-! ### 4. Section 8.2 Nonnegativity and Monotonicity of `ilIrSource` -/

/-- Moment identity $2J'_0 - 2J'_2 = \int_{-1}^1 (1 - \mu'^2) I_l(\mu')\,d\mu'$ (L952). -/
theorem two_J0_sub_two_J2_eq {f : ℝ → Fin 2 → ℝ} (hf : IntervalIntegrable f volume (-1) 1) :
    2 * halfMoment f 0 0 - 2 * halfMoment f 2 0 =
      ∫ μ' in (-1 : ℝ)..1, (1 - μ' ^ 2) * f μ' 0 := by
  have h0 : IntervalIntegrable (fun μ' ↦ f μ' 0) volume (-1) 1 :=
    (intervalIntegrable_fin2_iff.mp hf) 0
  have h2 : IntervalIntegrable (fun μ' ↦ μ' ^ 2 * f μ' 0) volume (-1) 1 :=
    h0.continuousOn_mul ((continuous_pow 2).continuousOn)
  rw [halfMoment_apply, halfMoment_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    eval_intervalIntegral_fin2 (intervalIntegrable_pow_smul_fin2 0 hf) 0,
    eval_intervalIntegral_fin2 (intervalIntegrable_pow_smul_fin2 2 hf) 0]
  simp only [pow_zero, Pi.smul_apply, smul_eq_mul, one_mul]
  rw [show 2 * (1 / 2 * ∫ μ' in (-1 : ℝ)..1, f μ' 0) -
      2 * (1 / 2 * ∫ μ' in (-1 : ℝ)..1, μ' ^ 2 * f μ' 0) =
      (∫ μ' in (-1 : ℝ)..1, f μ' 0) - ∫ μ' in (-1 : ℝ)..1, μ' ^ 2 * f μ' 0 by ring,
    ← intervalIntegral.integral_sub h0 h2]
  exact intervalIntegral.integral_congr fun μ' _ ↦ by ring

/-- Nonnegativity of $2J'_0 - 2J'_2$ when $I_l \ge 0$ on $[-1, 1]$ (L952). -/
theorem two_J0_sub_two_J2_nonneg {f : ℝ → Fin 2 → ℝ} (hf : IntervalIntegrable f volume (-1) 1)
    (hf_nn : ∀ μ' ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ f μ' 0) :
    0 ≤ 2 * halfMoment f 0 0 - 2 * halfMoment f 2 0 := by
  rw [two_J0_sub_two_J2_eq hf]
  exact intervalIntegral.integral_nonneg (by norm_num) fun μ' hμ' ↦
    mul_nonneg (by nlinarith [hμ'.1, hμ'.2]) (hf_nn μ' hμ')

/-- Moment identity $3J'_0 - 2J'_2 = \frac{1}{2}\int_{-1}^1 (3 - 2\mu'^2) I_l(\mu')\,d\mu'$
(with the exact factor $\frac{1}{2}$ for L954). -/
theorem three_J0_sub_two_J2_eq {f : ℝ → Fin 2 → ℝ} (hf : IntervalIntegrable f volume (-1) 1) :
    3 * halfMoment f 0 0 - 2 * halfMoment f 2 0 =
      (1 / 2 : ℝ) * ∫ μ' in (-1 : ℝ)..1, (3 - 2 * μ' ^ 2) * f μ' 0 := by
  have h0 := ((intervalIntegrable_fin2_iff.mp hf) 0).const_mul 3
  have h2 := (((intervalIntegrable_fin2_iff.mp hf) 0).continuousOn_mul
    ((continuous_pow 2).continuousOn)).const_mul 2
  rw [halfMoment_apply, halfMoment_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    eval_intervalIntegral_fin2 (intervalIntegrable_pow_smul_fin2 0 hf) 0,
    eval_intervalIntegral_fin2 (intervalIntegrable_pow_smul_fin2 2 hf) 0]
  simp only [pow_zero, Pi.smul_apply, smul_eq_mul, one_mul]
  rw [show 3 * (1 / 2 * ∫ μ' in (-1 : ℝ)..1, f μ' 0) -
      2 * (1 / 2 * ∫ μ' in (-1 : ℝ)..1, μ' ^ 2 * f μ' 0) =
      (1 / 2 : ℝ) * ((∫ μ' in (-1 : ℝ)..1, 3 * f μ' 0) -
        ∫ μ' in (-1 : ℝ)..1, 2 * (μ' ^ 2 * f μ' 0)) by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]; ring,
    ← intervalIntegral.integral_sub h0 h2]
  congr 1; exact intervalIntegral.integral_congr fun μ' _ ↦ by ring

/-- Nonnegativity of $3J'_0 - 2J'_2$ when $I_l \ge 0$ on $[-1, 1]$ (L954). -/
theorem three_J0_sub_two_J2_nonneg {f : ℝ → Fin 2 → ℝ} (hf : IntervalIntegrable f volume (-1) 1)
    (hf_nn : ∀ μ' ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ f μ' 0) :
    0 ≤ 3 * halfMoment f 0 0 - 2 * halfMoment f 2 0 := by
  rw [three_J0_sub_two_J2_eq hf]
  exact mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg (by norm_num) fun μ' hμ' ↦
    mul_nonneg (by nlinarith [hμ'.1, hμ'.2]) (hf_nn μ' hμ'))

/-- Componentwise nonnegativity of `ilIrSource` on `μ ∈ [-1, 1]` (Section 8.2 Remark, L956). -/
theorem ilIrSource_nonneg {κ a_s β tildeB μ : ℝ} {Il Ir : ℝ → ℝ}
    (hκ : 0 ≤ κ) (ha : a_s ∈ Set.Icc (0 : ℝ) 1) (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    (hB : 0 ≤ tildeB) (hIl : ∀ μ' ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ Il μ')
    (hIr : ∀ μ' ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ Ir μ') (hμ : μ ∈ Set.Icc (-1 : ℝ) 1)
    (i : Fin 2) : 0 ≤ ilIrSource κ a_s β tildeB Il Ir μ i := by
  have hks : 0 ≤ scatteringCoeff κ a_s := by
    rw [scatteringCoeff_apply]; exact mul_nonneg hκ ha.1
  have hka : 0 ≤ absorptionCoeff κ a_s := by
    rw [absorptionCoeff_apply]; exact mul_nonneg hκ (sub_nonneg.mpr ha.2)
  have h1β : 0 ≤ 1 - β := sub_nonneg.mpr hβ.2
  have hβ0 : 0 ≤ β := hβ.1
  have hμ2 : 0 ≤ 1 - μ ^ 2 := by nlinarith [hμ.1, hμ.2]
  fin_cases i <;> simp only [ilIrSource_apply] <;>
    refine add_nonneg (add_nonneg (mul_nonneg (by positivity)
      (intervalIntegral.integral_nonneg (by norm_num) fun μ' hμ' ↦ ?_))
      (mul_nonneg (by positivity)
        (intervalIntegral.integral_nonneg (by norm_num) fun μ' hμ' ↦
          add_nonneg (hIl μ' hμ') (hIr μ' hμ')))) (by positivity)
  · have hμ'2 : 0 ≤ 1 - μ' ^ 2 := by nlinarith [hμ'.1, hμ'.2]
    exact add_nonneg (mul_nonneg (by positivity) (hIl μ' hμ'))
      (mul_nonneg (sq_nonneg _) (hIr μ' hμ'))
  · exact add_nonneg (mul_nonneg (sq_nonneg _) (hIl μ' hμ')) (hIr μ' hμ')

/-- Componentwise monotonicity of `ilIrSource` in `(Il, Ir, tildeB)` for `μ ∈ [-1, 1]`. -/
theorem ilIrSource_mono {κ a_s β tildeB1 tildeB2 μ : ℝ} {Il1 Il2 Ir1 Ir2 : ℝ → ℝ}
    (hκ : 0 ≤ κ) (ha : a_s ∈ Set.Icc (0 : ℝ) 1) (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    (hB : tildeB1 ≤ tildeB2)
    (hIl1 : IntervalIntegrable Il1 volume (-1) 1) (hIl2 : IntervalIntegrable Il2 volume (-1) 1)
    (hIr1 : IntervalIntegrable Ir1 volume (-1) 1) (hIr2 : IntervalIntegrable Ir2 volume (-1) 1)
    (hIl : ∀ μ' ∈ Set.Icc (-1 : ℝ) 1, Il1 μ' ≤ Il2 μ')
    (hIr : ∀ μ' ∈ Set.Icc (-1 : ℝ) 1, Ir1 μ' ≤ Ir2 μ')
    (hμ : μ ∈ Set.Icc (-1 : ℝ) 1) (i : Fin 2) :
    ilIrSource κ a_s β tildeB1 Il1 Ir1 μ i ≤ ilIrSource κ a_s β tildeB2 Il2 Ir2 μ i := by
  have hks : 0 ≤ scatteringCoeff κ a_s := by
    rw [scatteringCoeff_apply]; exact mul_nonneg hκ ha.1
  have hka : 0 ≤ absorptionCoeff κ a_s := by
    rw [absorptionCoeff_apply]; exact mul_nonneg hκ (sub_nonneg.mpr ha.2)
  have h1β : 0 ≤ 1 - β := sub_nonneg.mpr hβ.2
  have hβ0 : 0 ≤ β := hβ.1
  have hμ2 : 0 ≤ 1 - μ ^ 2 := by nlinarith [hμ.1, hμ.2]
  have hw_c : Continuous fun μ' : ℝ ↦ 2 * (1 - μ' ^ 2) * (1 - μ ^ 2) + μ' ^ 2 * μ ^ 2 := by
    fun_prop
  have hs1 := intervalIntegral.integral_mono_on (by norm_num) (hIl1.add hIr1) (hIl2.add hIr2)
    fun μ' hμ' ↦ add_le_add (hIl μ' hμ') (hIr μ' hμ')
  fin_cases i <;> simp only [ilIrSource_apply] <;>
    refine add_le_add (add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity))
      (mul_le_mul_of_nonneg_left hs1 (by positivity)))
      (mul_le_mul_of_nonneg_left hB (by positivity))
  · exact intervalIntegral.integral_mono_on (by norm_num)
      ((hIl1.continuousOn_mul hw_c.continuousOn).add (hIr1.const_mul _))
      ((hIl2.continuousOn_mul hw_c.continuousOn).add (hIr2.const_mul _)) fun μ' hμ' ↦ by
        have hμ'2 : 0 ≤ 1 - μ' ^ 2 := by nlinarith [hμ'.1, hμ'.2]
        exact add_le_add (mul_le_mul_of_nonneg_left (hIl μ' hμ') (by positivity))
          (mul_le_mul_of_nonneg_left (hIr μ' hμ') (sq_nonneg _))
  · exact intervalIntegral.integral_mono_on (by norm_num)
      ((hIl1.continuousOn_mul (continuous_pow 2).continuousOn).add hIr1)
      ((hIl2.continuousOn_mul (continuous_pow 2).continuousOn).add hIr2) fun μ' hμ' ↦
        add_le_add (mul_le_mul_of_nonneg_left (hIl μ' hμ') (sq_nonneg _)) (hIr μ' hμ')

end
end Papers.arxiv_2407_02108
