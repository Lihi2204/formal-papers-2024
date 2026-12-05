module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Najib Khachiaa, "Discrete Zak Transform and
   Multi-window Gabor Systems on Discrete Periodic Sets", arXiv:2409.03423,
   https://arxiv.org/abs/2409.03423. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_03423.Defs
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Discrete Zak Transform and Matrix-Valued Zak Representations

Formalization of the discrete Zak transform $z_K$ and matrix-valued Zak transforms $Z_f, Z_g$
from Sections 1–3 of Khachiaa (`arXiv:2409.03423`):

- Transport between `Lp ℂ 2` on `AddCircle (1 : ℝ)` and `L²([0, 1))`, using Mathlib's orthonormal
  Fourier basis `fourierBasis`.
- The discrete Zak transform `zakSlice` (in `L²`) and `zakFun` (`z_K f (j, θ)`), together with
  1-periodicity in `θ`, quasi-periodicity `z_K f (j + mK, θ + l) = e^{-2πi m θ} z_K f (j, θ)`,
  and pointwise evaluation on summable / finitely supported sequences.
- **Lemma 1** (`\label{lem1.1}`, `zak_norm_sq_eq`, `zak_norm_sq_l2Subspace_eq`,
  `exists_unique_lp_of_zakData`, `exists_unique_l2Subspace_of_zakData`): unitarity of
  `z_K : ℓ²(𝕊) → ℓ²(𝕊_K × [0, 1))`.
- Matrix-valued Zak transforms `zakMatrixF` ($Z_f(j, \theta) \in \mathcal{M}_{q,p}$) and
  `zakMatrixG` ($Z_g(j, \theta) \in \mathcal{M}_{qL,p}$), and **Lemma 3**
  (`exists_unique_lp_of_zakMatrixF`, `exists_unique_l2Subspace_of_zakMatrixF`).
- **Lemma 8** (`\label{lem2.8}`, `zakMatrixF_mul_projMatrixK`):
  $Z_f(j, \theta)\mathcal{K}(j) = Z_f(j, \theta)$ for $f \in \ell^2(\mathbb{S})$.
- **Lemma 10** (`\label{lem2.2}`, `rank_zakMatrixG_add_mul`) and **Proposition 2**
  (`\label{prop2.1}`, `rank_zakMatrixG_periodic_j`, `rank_zakMatrixG_periodic_theta`,
  `rank_zakMatrixG_le_card_indexSetK`).

## Main declarations

- `UnitCircle`, `unitCircleHaar`, `circleFourierBasis`, `integral_unitCircleHaar_eq_integral_Ico`.
- `residueLp`, `zakSlice`, `zakFun`, `zakFun_add_int`, `zakFun_quasiPeriodic`,
  `zakFun_ae_eq_zakSlice`, `zakFun_eq_tsum_of_summable`.
- `zak_norm_sq_eq`, `zak_norm_sq_l2Subspace_eq`, `exists_unique_lp_of_zakData`,
  `exists_unique_l2Subspace_of_zakData`.
- `zakMatrixF`, `zakMatrixG`, `zakMatrixGFlat`, `exists_unique_lp_of_zakMatrixF`,
  `exists_unique_l2Subspace_of_zakMatrixF`.
- `zakMatrixF_mul_projMatrixK`, `rank_zakMatrixG_add_mul`, `rank_zakMatrixG_periodic_j`,
  `rank_zakMatrixG_periodic_theta`, `rank_zakMatrixG_le_card_indexSetK`.

## Source correspondence

From `khachiaa.tex`:
- Section 1 (lines 144–148): `zakSlice`, `zakFun`, `zakFun_add_int`, `zakFun_quasiPeriodic`.
- Section 2, Lemma 1 / `\label{lem1.1}` (lines 154–157): `zak_norm_sq_eq`,
  `zak_norm_sq_l2Subspace_eq`, `exists_unique_lp_of_zakData`, `exists_unique_l2Subspace_of_zakData`.
- Section 2, Lemma 3 (unlabelled, lines 164–177): `zakMatrixF`, `zakMatrixG`, `zakMatrixGFlat`,
  `exists_unique_lp_of_zakMatrixF`, `exists_unique_l2Subspace_of_zakMatrixF`.
- Section 2, Lemma 8 / `\label{lem2.8}` (lines 218–236): `zakMatrixF_mul_projMatrixK`.
- Section 3, Proposition 2 / `\label{prop2.1}` & Lemma 10 / `\label{lem2.2}` (lines 258–317):
  `rank_zakMatrixG_add_mul`, `rank_zakMatrixG_periodic_j`, `rank_zakMatrixG_periodic_theta`,
  `rank_zakMatrixG_le_card_indexSetK`.
-/

@[expose] public section
noncomputable section

open Complex Filter Function MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace ComplexConjugate Matrix lp

namespace Papers.arxiv_2409_03423

/-! ### Circle Haar measure, Fourier basis, and `[0, 1)` transport -/

/-- The unit circle `ℝ / ℤ`. -/
abbrev UnitCircle := AddCircle (1 : ℝ)

/-- Normalized Haar probability measure on `UnitCircle`. -/
abbrev unitCircleHaar : Measure UnitCircle :=
  @AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩

/-- Orthonormal Fourier basis `{t ↦ e^{2πi k t}}_{k ∈ ℤ}` of `Lp ℂ 2 unitCircleHaar`. -/
def circleFourierBasis : HilbertBasis ℤ ℂ (Lp ℂ 2 unitCircleHaar) :=
  @fourierBasis 1 ⟨zero_lt_one⟩

theorem circleFourierBasis_repr (f : Lp ℂ 2 unitCircleHaar) (n : ℤ) :
    (circleFourierBasis.repr f : ℤ → ℂ) n =
      @fourierCoeff 1 ⟨zero_lt_one⟩ ℂ _ _ (f : UnitCircle → ℂ) n :=
  @fourierBasis_repr 1 ⟨zero_lt_one⟩ f n

theorem fourier_one_coe_eq_unitExp (k : ℤ) (θ : ℝ) :
    (_root_.fourier (T := 1) k (θ : UnitCircle) : ℂ) = unitExp ((k : ℝ) * θ) := by
  rw [_root_.fourier_coe_apply, unitExp_def]
  congr 1
  push_cast
  ring

theorem integral_unitCircleHaar_eq_integral_Ico {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (g : UnitCircle → E) :
    ∫ t : UnitCircle, g t ∂unitCircleHaar = ∫ θ in Set.Ico (0 : ℝ) 1, g (θ : UnitCircle) := by
  rw [unitCircleHaar, @AddCircle.integral_haarAddCircle 1 ⟨zero_lt_one⟩ E _ _ g, inv_one, one_smul]
  simpa only [zero_add] using
    (@AddCircle.intervalIntegral_preimage 1 ⟨zero_lt_one⟩ E _ _ 0 g).symm.trans
      (by rw [zero_add, intervalIntegral.integral_of_le zero_le_one,
        MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ico_eq_integral_Ioo])

theorem lintegral_unitCircleHaar_eq_lintegral_Ico (g : UnitCircle → ℝ≥0∞) :
    ∫⁻ t : UnitCircle, g t ∂unitCircleHaar = ∫⁻ θ in Set.Ico (0 : ℝ) 1, g (θ : UnitCircle) := by
  have hvol : (volume : Measure UnitCircle) = unitCircleHaar := by
    rw [unitCircleHaar, AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]
  rw [← hvol, ← @AddCircle.lintegral_preimage 1 ⟨zero_lt_one⟩ 0 g, zero_add,
    ← Set.Ioo_union_right zero_lt_one, lintegral_union (measurableSet_singleton 1) (by simp),
    lintegral_singleton, measure_singleton, mul_zero, add_zero,
    ← Set.Ioo_union_left zero_lt_one, lintegral_union (measurableSet_singleton 0) (by simp),
    lintegral_singleton, measure_singleton, mul_zero, add_zero]

theorem ae_restrict_Ico_of_ae_unitCircleHaar {P : UnitCircle → Prop}
    (hPm : MeasurableSet {t : UnitCircle | P t}) (hP : ∀ᵐ t ∂unitCircleHaar, P t) :
    ∀ᵐ (θ : ℝ) ∂((volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)), P (θ : UnitCircle) := by
  have hcompl : MeasurableSet {t : UnitCircle | ¬ P t} := hPm.compl
  have hzero : unitCircleHaar {t : UnitCircle | ¬ P t} = 0 :=
    (ae_iff (μ := unitCircleHaar)).mp hP
  have hlin : ∫⁻ (θ : ℝ) in Set.Ico (0 : ℝ) 1,
      (QuotientAddGroup.mk ⁻¹' {t : UnitCircle | ¬ P t}).indicator
        (fun _ ↦ (1 : ℝ≥0∞)) θ = 0 := by
    change ∫⁻ (θ : ℝ) in Set.Ico (0 : ℝ) 1,
      {t : UnitCircle | ¬ P t}.indicator (fun _ ↦ (1 : ℝ≥0∞)) (θ : UnitCircle) = 0
    rw [← lintegral_unitCircleHaar_eq_lintegral_Ico, lintegral_indicator hcompl,
      setLIntegral_one, hzero]
  rw [lintegral_indicator (hcompl.preimage AddCircle.measurable_mk'),
    setLIntegral_one] at hlin
  exact (ae_iff (μ := (volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1))).mpr hlin

/-- Lift a function `φ : ℝ → ℂ` on `[0, 1)` to `UnitCircle` via `AddCircle.equivIco 1 0`. -/
def liftIcoToCircle (φ : ℝ → ℂ) (t : UnitCircle) : ℂ :=
  φ ((AddCircle.equivIco (1 : ℝ) 0 t : Set.Ico (0 : ℝ) (0 + 1)) : ℝ)

theorem liftIcoToCircle_coe {φ : ℝ → ℂ} {θ : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 1) :
    liftIcoToCircle φ (θ : UnitCircle) = φ θ := by
  have h0 : θ ∈ Set.Ico (0 : ℝ) (0 + 1) := by simpa using hθ
  rw [liftIcoToCircle, AddCircle.equivIco_coe_eq h0]

theorem measurable_liftIcoToCircle {φ : ℝ → ℂ} (hφ : Measurable φ) :
    Measurable (liftIcoToCircle φ) :=
  hφ.comp (measurable_subtype_coe.comp (AddCircle.measurableEquivIco (1 : ℝ) 0).measurable)

theorem memLp_liftIcoToCircle_of_memLp {φ : ℝ → ℂ} (hφm : Measurable φ)
    (hφ : MemLp φ 2 ((volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1))) :
    MemLp (liftIcoToCircle φ) 2 unitCircleHaar := by
  rw [MemLp]
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  rw [eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num),
    h2, lintegral_unitCircleHaar_eq_lintegral_Ico]
  · have hcongr : (fun θ : ℝ ↦ (‖liftIcoToCircle φ (θ : UnitCircle)‖ₑ) ^ (2 : ℝ)) =ᵐ[
        (volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)] fun θ : ℝ ↦ (‖φ θ‖ₑ) ^ (2 : ℝ) := by
      filter_upwards [ae_restrict_mem measurableSet_Ico] with θ hθ
      rw [liftIcoToCircle_coe hθ]
    rw [lintegral_congr_ae hcongr]
    have hlt := hφ
    rw [MemLp, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num), h2]
      at hlt
    · exact hlt
    · exact hφm.aestronglyMeasurable
  · exact (measurable_liftIcoToCircle hφm).aestronglyMeasurable

theorem memLp_lift_circleLp (ψ : Lp ℂ 2 unitCircleHaar) :
    MemLp (fun θ : ℝ ↦ (ψ : UnitCircle → ℂ) (θ : UnitCircle)) 2
      ((volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)) := by
  rw [MemLp]
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  have hψm : Measurable (fun θ : ℝ ↦ (ψ : UnitCircle → ℂ) (θ : UnitCircle)) :=
    (Lp.stronglyMeasurable ψ).measurable.comp AddCircle.measurable_mk'
  rw [eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num), h2,
    ← lintegral_unitCircleHaar_eq_lintegral_Ico
      (fun t ↦ (‖(ψ : UnitCircle → ℂ) t‖ₑ) ^ (2 : ℝ))]
  · have hlt := Lp.memLp ψ
    rw [MemLp, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num), h2]
      at hlt
    · exact hlt
    · exact Lp.aestronglyMeasurable ψ
  · exact hψm.aestronglyMeasurable

theorem integral_norm_sq_lift_circleLp (ψ : Lp ℂ 2 unitCircleHaar) :
    ∫ θ in Set.Ico (0 : ℝ) 1, ‖(ψ : UnitCircle → ℂ) (θ : UnitCircle)‖ ^ 2 = ‖ψ‖ ^ 2 := by
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  have hlp := (Lp.memLp ψ).eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)
  rw [h2] at hlp
  have hnorm : ‖ψ‖ = ((∫ t : UnitCircle, ‖(ψ : UnitCircle → ℂ) t‖ ^ (2 : ℝ) ∂unitCircleHaar) ^
      ((1 : ℝ) / 2)) := by
    rw [Lp.norm_def, hlp, ENNReal.toReal_ofReal (Real.rpow_nonneg
      (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _)]
    norm_num
  rw [hnorm, ← Real.rpow_two, ← Real.rpow_mul
    (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
  norm_num
  exact (integral_unitCircleHaar_eq_integral_Ico
    (fun t : UnitCircle ↦ ‖(ψ : UnitCircle → ℂ) t‖ ^ 2)).symm

/-! ### Residue slices `residueLp`, `L²` Zak transform `zakSlice`, and `zakFun` -/

/-- The `j`-th `K`-subsampled sequence `k ↦ f (j + kK)` in `ℓ²(ℤ)`. -/
def residueLp (K : ℕ) (hK : 0 < K) (f : lp (fun _ : ℤ ↦ ℂ) 2) (j : ℤ) :
    lp (fun _ : ℤ ↦ ℂ) 2 :=
  ⟨fun k : ℤ ↦ f (j + k * (K : ℤ)), by
    have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
    refine memℓp_gen ?_
    have hsum := (lp.memℓp f).summable (by rw [h2]; positivity)
    rw [h2] at hsum ⊢
    have hinj : Function.Injective (fun k : ℤ ↦ j + k * (K : ℤ)) := by
      intro k₁ k₂ h
      have hK0 : (K : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hK)
      exact mul_right_cancel₀ hK0 (by linarith)
    exact hsum.comp_injective hinj⟩

@[simp] theorem residueLp_apply (K : ℕ) (hK : 0 < K) (f : lp (fun _ : ℤ ↦ ℂ) 2) (j k : ℤ) :
    residueLp K hK f j k = f (j + k * (K : ℤ)) := rfl

theorem norm_residueLp_sq_eq_tsum (K : ℕ) (hK : 0 < K) (f : lp (fun _ : ℤ ↦ ℂ) 2) (j : ℤ) :
    ‖residueLp K hK f j‖ ^ 2 = ∑' k : ℤ, ‖f (j + k * (K : ℤ))‖ ^ 2 := by
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  have h := lp.norm_rpow_eq_tsum (p := 2) (by rw [h2]; positivity) (residueLp K hK f j)
  rw [h2] at h
  simpa [Real.rpow_two] using h

/-- The `L²` discrete Zak transform slice `z_K f (j, ·) ∈ Lp ℂ 2 unitCircleHaar`. -/
def zakSlice (K : ℕ) (hK : 0 < K) (f : lp (fun _ : ℤ ↦ ℂ) 2) (j : ℤ) :
    Lp ℂ 2 unitCircleHaar :=
  circleFourierBasis.repr.symm (residueLp K hK f j)

theorem zakSlice_add (K : ℕ) (hK : 0 < K) (f g : lp (fun _ : ℤ ↦ ℂ) 2) (j : ℤ) :
    zakSlice K hK (f + g) j = zakSlice K hK f j + zakSlice K hK g j := by
  have hres : residueLp K hK (f + g) j = residueLp K hK f j + residueLp K hK g j := by
    ext k; simp
  simp [zakSlice, hres, map_add]

theorem zakSlice_sub (K : ℕ) (hK : 0 < K) (f g : lp (fun _ : ℤ ↦ ℂ) 2) (j : ℤ) :
    zakSlice K hK (f - g) j = zakSlice K hK f j - zakSlice K hK g j := by
  have hres : residueLp K hK (f - g) j = residueLp K hK f j - residueLp K hK g j := by
    ext k; simp
  simp [zakSlice, hres, map_sub]

theorem zakSlice_smul (K : ℕ) (hK : 0 < K) (c : ℂ) (f : lp (fun _ : ℤ ↦ ℂ) 2) (j : ℤ) :
    zakSlice K hK (c • f) j = c • zakSlice K hK f j := by
  have hres : residueLp K hK (c • f) j = c • residueLp K hK f j := by
    ext k; simp
  simp [zakSlice, hres, map_smul]

theorem norm_zakSlice (K : ℕ) (hK : 0 < K) (f : lp (fun _ : ℤ ↦ ℂ) 2) (j : ℤ) :
    ‖zakSlice K hK f j‖ = ‖residueLp K hK f j‖ :=
  circleFourierBasis.repr.symm.norm_map _

theorem circleFourierBasis_repr_zakSlice (K : ℕ) (hK : 0 < K) (f : lp (fun _ : ℤ ↦ ℂ) 2)
    (j k : ℤ) :
    circleFourierBasis.repr (zakSlice K hK f j) k = f (j + k * (K : ℤ)) := by
  simp [zakSlice]

theorem zakSlice_quasiPeriodic (K : ℕ) (hK : 0 < K) (f : lp (fun _ : ℤ ↦ ℂ) 2) (j m : ℤ) :
    (zakSlice K hK f (j + m * (K : ℤ)) : UnitCircle → ℂ) =ᵐ[unitCircleHaar]
      fun t ↦ (_root_.fourier (T := 1) (-m) t : ℂ) *
        (zakSlice K hK f j : UnitCircle → ℂ) t := by
  let ψFn : UnitCircle → ℂ := fun t ↦
    (_root_.fourier (T := 1) (-m) t : ℂ) * (zakSlice K hK f j : UnitCircle → ℂ) t
  have hψMeas : AEStronglyMeasurable ψFn unitCircleHaar :=
    (Continuous.aestronglyMeasurable (by fun_prop)).mul (Lp.aestronglyMeasurable _)
  have hψMem : MemLp ψFn 2 unitCircleHaar := by
    rw [MemLp]
    calc eLpNorm ψFn 2 unitCircleHaar
        ≤ eLpNorm (zakSlice K hK f j : UnitCircle → ℂ) 2 unitCircleHaar := by
          refine eLpNorm_mono hψMeas fun t ↦ ?_
          dsimp only [ψFn]
          rw [norm_mul, fourier_apply, Circle.norm_coe, one_mul]
      _ < ⊤ := Lp.memLp (zakSlice K hK f j)
  let φ : Lp ℂ 2 unitCircleHaar := hψMem.toLp ψFn
  have hφ_ae : (φ : UnitCircle → ℂ) =ᵐ[unitCircleHaar] ψFn := MemLp.coeFn_toLp hψMem
  have hφ_eq : zakSlice K hK f (j + m * (K : ℤ)) = φ := by
    apply circleFourierBasis.repr.injective
    ext k
    rw [circleFourierBasis_repr_zakSlice, circleFourierBasis,
      @fourierBasis_repr 1 ⟨zero_lt_one⟩ φ k,
      @fourierCoeff_congr_ae 1 ⟨zero_lt_one⟩ ℂ _ _ _ _ hφ_ae]
    have hcoeff : @fourierCoeff 1 ⟨zero_lt_one⟩ ℂ _ _ ψFn k =
        @fourierCoeff 1 ⟨zero_lt_one⟩ ℂ _ _ (zakSlice K hK f j : UnitCircle → ℂ) (k + m) := by
      simp only [fourierCoeff, ψFn, smul_eq_mul]
      refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
      dsimp only
      rw [← mul_assoc, ← _root_.fourier_add, neg_add_rev, add_comm]
    rw [hcoeff, ← @fourierBasis_repr 1 ⟨zero_lt_one⟩ (zakSlice K hK f j) (k + m)]
    symm
    change circleFourierBasis.repr (zakSlice K hK f j) (k + m) = f (j + m * (K : ℤ) + k * (K : ℤ))
    rw [circleFourierBasis_repr_zakSlice]
    exact congrArg f (by ring)
  rw [hφ_eq]
  exact hφ_ae

theorem zakSlice_ae_eq_tsum_of_summable (K : ℕ) (hK : 0 < K) (f : lp (fun _ : ℤ ↦ ℂ) 2) (j : ℤ)
    (hsum : Summable (fun k : ℤ ↦ f (j + k * (K : ℤ)))) :
    (zakSlice K hK f j : UnitCircle → ℂ) =ᵐ[unitCircleHaar]
      fun t ↦ ∑' k : ℤ, f (j + k * (K : ℤ)) * (_root_.fourier (T := 1) k t : ℂ) := by
  have hnorm : Summable (fun k : ℤ ↦ ‖f (j + k * (K : ℤ)) • _root_.fourier (T := 1) k‖) := by
    simp_rw [norm_smul, @fourier_norm 1 ⟨zero_lt_one⟩, mul_one]
    exact hsum.norm
  let F : C(UnitCircle, ℂ) := ∑' k : ℤ, f (j + k * (K : ℤ)) • _root_.fourier (T := 1) k
  have hF : HasSum (fun k : ℤ ↦ f (j + k * (K : ℤ)) • _root_.fourier (T := 1) k) F :=
    hnorm.of_norm.hasSum
  have hF_coeff : ∀ n : ℤ, @fourierCoeff 1 ⟨zero_lt_one⟩ ℂ _ _ F n = f (j + n * (K : ℤ)) := by
    intro n
    let lm : C(UnitCircle, ℂ) →ₗ[ℂ] ℂ :=
      { toFun := fun g ↦ @fourierCoeff 1 ⟨zero_lt_one⟩ ℂ _ _ g n
        map_add' := fun g₁ g₂ ↦ by
          simpa using congrFun (@fourierCoeff.add 1 ⟨zero_lt_one⟩ ℂ _ _ g₁ g₂
            (g₁.continuous.integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace g₁))
            (g₂.continuous.integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace g₂))) n
        map_smul' := fun c g ↦ @fourierCoeff.const_smul 1 ⟨zero_lt_one⟩ ℂ _ _ g c n }
    let hcont : C(UnitCircle, ℂ) →L[ℂ] ℂ :=
      lm.mkContinuous 1 fun g ↦ by
        rw [one_mul]
        change ‖@fourierCoeff 1 ⟨zero_lt_one⟩ ℂ _ _ g n‖ ≤ ‖g‖
        rw [fourierCoeff]
        calc ‖∫ t : UnitCircle, (_root_.fourier (T := 1) (-n) t : ℂ) • g t ∂unitCircleHaar‖
            ≤ ∫ t : UnitCircle, ‖(_root_.fourier (T := 1) (-n) t : ℂ) • g t‖ ∂unitCircleHaar :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ _ : UnitCircle, ‖g‖ ∂unitCircleHaar := by
              refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
                (integrable_const _) (ae_of_all _ fun t ↦ ?_)
              dsimp only
              rw [norm_smul, fourier_apply, Circle.norm_coe, one_mul]
              exact g.norm_coe_le_norm t
          _ = ‖g‖ := by simp
    have hsum_coeff := hcont.hasSum hF
    have hterm : ∀ k : ℤ,
        hcont (f (j + k * (K : ℤ)) • _root_.fourier (T := 1) k) =
          if k = n then f (j + n * (K : ℤ)) else 0 := by
      intro k
      change @fourierCoeff 1 ⟨zero_lt_one⟩ ℂ _ _
        (f (j + k * (K : ℤ)) • (fun t ↦ (_root_.fourier (T := 1) k t : ℂ))) n = _
      rw [@fourierCoeff.const_smul 1 ⟨zero_lt_one⟩ ℂ _ _
        (fun t ↦ (_root_.fourier (T := 1) k t : ℂ)) (f (j + k * (K : ℤ))) n,
        @fourierCoeff_fourier 1 ⟨zero_lt_one⟩ k]
      by_cases hkn : k = n
      · subst hkn; simp
      · simp [hkn]
    simp_rw [hterm] at hsum_coeff
    change HasSum _ (@fourierCoeff 1 ⟨zero_lt_one⟩ ℂ _ _ F n) at hsum_coeff
    exact hsum_coeff.unique (hasSum_ite_eq n (f (j + n * (K : ℤ))))
  have hzak_eq : zakSlice K hK f j = ContinuousMap.toLp 2 unitCircleHaar ℂ F := by
    apply circleFourierBasis.repr.injective
    ext n
    rw [circleFourierBasis_repr_zakSlice, circleFourierBasis,
      @fourierBasis_repr 1 ⟨zero_lt_one⟩ _ n,
      @fourierCoeff_toLp 1 ⟨zero_lt_one⟩ F n, hF_coeff n]
  rw [hzak_eq]
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) unitCircleHaar (𝕜 := ℂ) F] with t ht
  rw [ht]
  let evalT : C(UnitCircle, ℂ) →L[ℂ] ℂ :=
    LinearMap.mkContinuous
      { toFun := fun g ↦ g t
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
      1 fun g ↦ by rw [one_mul]; exact g.norm_coe_le_norm t
  change evalT (∑' k : ℤ, f (j + k * (K : ℤ)) • _root_.fourier (T := 1) k) = _
  rw [evalT.map_tsum hF.summable]
  refine tsum_congr fun k ↦ ?_
  change f (j + k * (K : ℤ)) * (_root_.fourier (T := 1) k t : ℂ) = _
  ring

/-- The discrete Zak transform `z_K f (j, θ)` of `f ∈ ℓ²(ℤ)` at `(j, θ) ∈ ℤ × ℝ`.
Defined via Euclidean reduction `j = r₀ + q₀ K` and `θ₀ = θ - ⌊θ⌋ ∈ [0, 1)` so that 1-periodicity
in `θ`, quasi-periodicity in `j`, measurability in `θ`, and pointwise `tsum` evaluation on
summable sequences all hold simultaneously. -/
def zakFun (K : ℕ) (hK : 0 < K) (f : lp (fun _ : ℤ ↦ ℂ) 2) (j : ℤ) (θ : ℝ) : ℂ := by
  classical
  let r₀ : ℤ := j % (K : ℤ)
  let q₀ : ℤ := j / (K : ℤ)
  let θ₀ : ℝ := θ - (⌊θ⌋ : ℝ)
  exact unitExp (-(q₀ : ℝ) * θ) *
    if Summable (fun k : ℤ ↦ f (r₀ + k * (K : ℤ))) then
      ∑' k : ℤ, f (r₀ + k * (K : ℤ)) * unitExp ((k : ℝ) * θ₀)
    else
      (zakSlice K hK f r₀ : UnitCircle → ℂ) (θ₀ : UnitCircle)

theorem zakFun_add_int (K : ℕ) (hK : 0 < K) (f : lp (fun _ : ℤ ↦ ℂ) 2) (j l : ℤ) (θ : ℝ) :
    zakFun K hK f j (θ + l) = zakFun K hK f j θ := by
  dsimp only [zakFun]
  have hfl : (θ + (l : ℝ)) - ((⌊θ + (l : ℝ)⌋ : ℤ) : ℝ) = θ - ((⌊θ⌋ : ℤ) : ℝ) := by
    rw [Int.floor_add_intCast]; push_cast; ring
  have hexp : unitExp (-((j / (K : ℤ) : ℤ) : ℝ) * (θ + (l : ℝ))) =
      unitExp (-((j / (K : ℤ) : ℤ) : ℝ) * θ) := by
    have harg : -((j / (K : ℤ) : ℤ) : ℝ) * (θ + (l : ℝ)) =
        -((j / (K : ℤ) : ℤ) : ℝ) * θ + ((-((j / (K : ℤ)) * l) : ℤ) : ℝ) := by
      push_cast; ring
    rw [harg, unitExp_add_int]
  rw [hfl, hexp]

theorem zakFun_quasiPeriodic (K : ℕ) (hK : 0 < K) (f : lp (fun _ : ℤ ↦ ℂ) 2) (j m : ℤ) (θ : ℝ) :
    zakFun K hK f (j + m * (K : ℤ)) θ = unitExp (-(m : ℝ) * θ) * zakFun K hK f j θ := by
  have hK0 : (K : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hK)
  dsimp only [zakFun]
  have hmod : (j + m * (K : ℤ)) % (K : ℤ) = j % (K : ℤ) := Int.add_mul_emod_self_right j m K
  have hdiv : (j + m * (K : ℤ)) / (K : ℤ) = j / (K : ℤ) + m := Int.add_mul_ediv_right j m hK0
  rw [hmod, hdiv]
  have hexp : unitExp (-((j / (K : ℤ) + m : ℤ) : ℝ) * θ) =
      unitExp (-(m : ℝ) * θ) * unitExp (-((j / (K : ℤ) : ℤ) : ℝ) * θ) := by
    rw [← unitExp_add]; congr 1; push_cast; ring
  rw [hexp, mul_assoc]

theorem zakFun_quasiPeriodic_add_int (K : ℕ) (hK : 0 < K) (f : lp (fun _ : ℤ ↦ ℂ) 2)
    (j m l : ℤ) (θ : ℝ) :
    zakFun K hK f (j + m * (K : ℤ)) (θ + l) = unitExp (-(m : ℝ) * θ) * zakFun K hK f j θ := by
  rw [zakFun_add_int, zakFun_quasiPeriodic]

theorem measurable_zakFun (K : ℕ) (hK : 0 < K) (f : lp (fun _ : ℤ ↦ ℂ) 2) (j : ℤ) :
    Measurable (zakFun K hK f j) := by
  classical
  unfold zakFun
  have hfl : Measurable (fun θ : ℝ ↦ θ - ((⌊θ⌋ : ℤ) : ℝ)) :=
    measurable_id.sub ((measurable_of_countable (Int.cast : ℤ → ℝ)).comp Int.floor_mono.measurable)
  have hexp : Measurable (fun θ : ℝ ↦ unitExp (-((j / (K : ℤ) : ℤ) : ℝ) * θ)) := by
    simp only [unitExp_def]; fun_prop
  refine hexp.mul ?_
  split_ifs
  · refine Measurable.tsum fun k ↦ Measurable.const_mul ?_ _
    simp only [unitExp_def]
    exact Complex.measurable_exp.comp (Measurable.const_mul
      (Complex.measurable_ofReal.comp (Measurable.const_mul hfl _)) _)
  · exact ((Lp.stronglyMeasurable _).measurable.comp AddCircle.measurable_mk').comp hfl

theorem zakFun_ae_eq_zakSlice (K : ℕ) (hK : 0 < K) (f : lp (fun _ : ℤ ↦ ℂ) 2) (j : ℤ) :
    ∀ᵐ (θ : ℝ) ∂((volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)),
      zakFun K hK f j θ = (zakSlice K hK f j : UnitCircle → ℂ) (θ : UnitCircle) := by
  classical
  set r₀ : ℤ := j % (K : ℤ)
  set q₀ : ℤ := j / (K : ℤ)
  have hj_eq : j = r₀ + q₀ * (K : ℤ) := (Int.emod_add_mul_ediv j (K : ℤ)).symm.trans (by ring)
  have hqp : (zakSlice K hK f j : UnitCircle → ℂ) =ᵐ[unitCircleHaar]
      fun t ↦ (_root_.fourier (T := 1) (-q₀) t : ℂ) *
        (zakSlice K hK f r₀ : UnitCircle → ℂ) t := by
    rw [hj_eq]
    exact zakSlice_quasiPeriodic K hK f r₀ q₀
  have hqp_ico : ∀ᵐ (θ : ℝ) ∂((volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)),
      (zakSlice K hK f j : UnitCircle → ℂ) (θ : UnitCircle) =
        (_root_.fourier (T := 1) (-q₀) (θ : UnitCircle) : ℂ) *
          (zakSlice K hK f r₀ : UnitCircle → ℂ) (θ : UnitCircle) := by
    refine ae_restrict_Ico_of_ae_unitCircleHaar ?_ hqp
    exact measurableSet_eq_fun (Lp.stronglyMeasurable (zakSlice K hK f j)).measurable
      ((by fun_prop : Continuous fun t : UnitCircle ↦
          (_root_.fourier (T := 1) (-q₀) t : ℂ)).measurable.mul
        (Lp.stronglyMeasurable (zakSlice K hK f r₀)).measurable)
  by_cases hsum : Summable (fun k : ℤ ↦ f (r₀ + k * (K : ℤ)))
  · have htsum := zakSlice_ae_eq_tsum_of_summable K hK f r₀ hsum
    have htsum_ico : ∀ᵐ (θ : ℝ) ∂((volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)),
        (zakSlice K hK f r₀ : UnitCircle → ℂ) (θ : UnitCircle) =
          ∑' k : ℤ, f (r₀ + k * (K : ℤ)) * (_root_.fourier (T := 1) k (θ : UnitCircle) : ℂ) := by
      refine ae_restrict_Ico_of_ae_unitCircleHaar ?_ htsum
      refine measurableSet_eq_fun (Lp.stronglyMeasurable (zakSlice K hK f r₀)).measurable ?_
      refine Measurable.tsum fun k ↦ ?_
      exact (by fun_prop : Continuous fun t : UnitCircle ↦
        (_root_.fourier (T := 1) k t : ℂ)).measurable.const_mul _
    filter_upwards [ae_restrict_mem measurableSet_Ico, hqp_ico, htsum_ico] with θ hθ h1 h2
    have hfl : ⌊θ⌋ = 0 := Int.floor_eq_zero_iff.mpr hθ
    simp only [zakFun, r₀, q₀, hfl, Int.cast_zero, sub_zero, hsum, ↓reduceIte, h1, h2]
    congr 1
    · rw [fourier_one_coe_eq_unitExp]; push_cast; ring
    · refine tsum_congr fun k ↦ ?_
      rw [fourier_one_coe_eq_unitExp]
  · filter_upwards [ae_restrict_mem measurableSet_Ico, hqp_ico] with θ hθ h1
    have hfl : ⌊θ⌋ = 0 := Int.floor_eq_zero_iff.mpr hθ
    simp only [zakFun, r₀, q₀, hfl, Int.cast_zero, sub_zero, hsum, ↓reduceIte, h1]
    congr 1
    rw [fourier_one_coe_eq_unitExp]; push_cast; ring

theorem zakFun_add_ae (K : ℕ) (hK : 0 < K) (f g : lp (fun _ : ℤ ↦ ℂ) 2) (j : ℤ) :
    ∀ᵐ (θ : ℝ) ∂((volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)),
      zakFun K hK (f + g) j θ = zakFun K hK f j θ + zakFun K hK g j θ := by
  have hlin : (zakSlice K hK (f + g) j : UnitCircle → ℂ) =ᵐ[unitCircleHaar]
      fun t ↦ (zakSlice K hK f j : UnitCircle → ℂ) t + (zakSlice K hK g j : UnitCircle → ℂ) t := by
    rw [zakSlice_add]
    exact Lp.coeFn_add (zakSlice K hK f j) (zakSlice K hK g j)
  have hlin_ico : ∀ᵐ (θ : ℝ) ∂((volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)),
      (zakSlice K hK (f + g) j : UnitCircle → ℂ) (θ : UnitCircle) =
        (zakSlice K hK f j : UnitCircle → ℂ) (θ : UnitCircle) +
          (zakSlice K hK g j : UnitCircle → ℂ) (θ : UnitCircle) := by
    refine ae_restrict_Ico_of_ae_unitCircleHaar ?_ hlin
    exact measurableSet_eq_fun (Lp.stronglyMeasurable (zakSlice K hK (f + g) j)).measurable
      ((Lp.stronglyMeasurable (zakSlice K hK f j)).measurable.add
        (Lp.stronglyMeasurable (zakSlice K hK g j)).measurable)
  filter_upwards [zakFun_ae_eq_zakSlice K hK (f + g) j,
    zakFun_ae_eq_zakSlice K hK f j, zakFun_ae_eq_zakSlice K hK g j, hlin_ico] with θ h1 h2 h3 h4
  rw [h1, h2, h3, h4]

theorem zakFun_sub_ae (K : ℕ) (hK : 0 < K) (f g : lp (fun _ : ℤ ↦ ℂ) 2) (j : ℤ) :
    ∀ᵐ (θ : ℝ) ∂((volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)),
      zakFun K hK (f - g) j θ = zakFun K hK f j θ - zakFun K hK g j θ := by
  have hlin : (zakSlice K hK (f - g) j : UnitCircle → ℂ) =ᵐ[unitCircleHaar]
      fun t ↦ (zakSlice K hK f j : UnitCircle → ℂ) t - (zakSlice K hK g j : UnitCircle → ℂ) t := by
    rw [zakSlice_sub]
    exact Lp.coeFn_sub (zakSlice K hK f j) (zakSlice K hK g j)
  have hlin_ico : ∀ᵐ (θ : ℝ) ∂((volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)),
      (zakSlice K hK (f - g) j : UnitCircle → ℂ) (θ : UnitCircle) =
        (zakSlice K hK f j : UnitCircle → ℂ) (θ : UnitCircle) -
          (zakSlice K hK g j : UnitCircle → ℂ) (θ : UnitCircle) := by
    refine ae_restrict_Ico_of_ae_unitCircleHaar ?_ hlin
    exact measurableSet_eq_fun (Lp.stronglyMeasurable (zakSlice K hK (f - g) j)).measurable
      ((Lp.stronglyMeasurable (zakSlice K hK f j)).measurable.sub
        (Lp.stronglyMeasurable (zakSlice K hK g j)).measurable)
  filter_upwards [zakFun_ae_eq_zakSlice K hK (f - g) j,
    zakFun_ae_eq_zakSlice K hK f j, zakFun_ae_eq_zakSlice K hK g j, hlin_ico] with θ h1 h2 h3 h4
  rw [h1, h2, h3, h4]

theorem zakFun_smul_ae (K : ℕ) (hK : 0 < K) (c : ℂ) (f : lp (fun _ : ℤ ↦ ℂ) 2) (j : ℤ) :
    ∀ᵐ (θ : ℝ) ∂((volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)),
      zakFun K hK (c • f) j θ = c * zakFun K hK f j θ := by
  have hlin : (zakSlice K hK (c • f) j : UnitCircle → ℂ) =ᵐ[unitCircleHaar]
      fun t ↦ c * (zakSlice K hK f j : UnitCircle → ℂ) t := by
    rw [zakSlice_smul]
    exact Lp.coeFn_smul c (zakSlice K hK f j)
  have hlin_ico : ∀ᵐ (θ : ℝ) ∂((volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)),
      (zakSlice K hK (c • f) j : UnitCircle → ℂ) (θ : UnitCircle) =
        c * (zakSlice K hK f j : UnitCircle → ℂ) (θ : UnitCircle) := by
    refine ae_restrict_Ico_of_ae_unitCircleHaar ?_ hlin
    exact measurableSet_eq_fun (Lp.stronglyMeasurable (zakSlice K hK (c • f) j)).measurable
      ((Lp.stronglyMeasurable (zakSlice K hK f j)).measurable.const_mul c)
  filter_upwards [zakFun_ae_eq_zakSlice K hK (c • f) j,
    zakFun_ae_eq_zakSlice K hK f j, hlin_ico] with θ h1 h2 h3
  rw [h1, h2, h3]

theorem zakFun_eq_tsum_of_summable (K : ℕ) (hK : 0 < K) (f : lp (fun _ : ℤ ↦ ℂ) 2) (j : ℤ)
    (hsum : Summable (fun k : ℤ ↦ f (j + k * (K : ℤ)))) (θ : ℝ) :
    zakFun K hK f j θ = ∑' k : ℤ, f (j + k * (K : ℤ)) * unitExp ((k : ℝ) * θ) := by
  classical
  let r₀ : ℤ := j % (K : ℤ)
  let q₀ : ℤ := j / (K : ℤ)
  have hj_eq : j = r₀ + q₀ * (K : ℤ) := (Int.emod_add_mul_ediv j (K : ℤ)).symm.trans (by ring)
  have hsum_r : Summable (fun k : ℤ ↦ f (r₀ + k * (K : ℤ))) := by
    have hshift : (fun k : ℤ ↦ f (r₀ + k * (K : ℤ))) =
        (fun k : ℤ ↦ f (j + (k - q₀) * (K : ℤ))) := by
      ext k
      have harg : r₀ + k * (K : ℤ) = j + (k - q₀) * (K : ℤ) := by rw [hj_eq]; ring
      rw [harg]
    rw [hshift]
    exact (Equiv.subRight q₀).summable_iff.mpr hsum
  unfold zakFun
  change unitExp (-(q₀ : ℝ) * θ) *
      (if Summable (fun k : ℤ ↦ f (r₀ + k * (K : ℤ))) then
        ∑' k : ℤ, f (r₀ + k * (K : ℤ)) * unitExp ((k : ℝ) * (θ - ((⌊θ⌋ : ℤ) : ℝ)))
      else
        (zakSlice K hK f r₀ : UnitCircle → ℂ) ((θ - ((⌊θ⌋ : ℤ) : ℝ) : ℝ) : UnitCircle)) = _
  split_ifs
  have hfl_exp : ∀ k : ℤ,
      unitExp ((k : ℝ) * (θ - ((⌊θ⌋ : ℤ) : ℝ))) = unitExp ((k : ℝ) * θ) := by
    intro k
    have harg : (k : ℝ) * (θ - ((⌊θ⌋ : ℤ) : ℝ)) =
        (k : ℝ) * θ + ((-k * ⌊θ⌋ : ℤ) : ℝ) := by push_cast; ring
    rw [harg, unitExp_add_int]
  simp_rw [hfl_exp, ← tsum_mul_left]
  have heq_tsum : (∑' k : ℤ, unitExp (-(q₀ : ℝ) * θ) *
      (f (r₀ + k * (K : ℤ)) * unitExp ((k : ℝ) * θ))) =
      ∑' k : ℤ, f (r₀ + (k + q₀) * (K : ℤ)) * unitExp ((k : ℝ) * θ) := by
    refine ((Equiv.addRight q₀).tsum_eq fun k ↦
      unitExp (-(q₀ : ℝ) * θ) * (f (r₀ + k * (K : ℤ)) * unitExp ((k : ℝ) * θ))).symm.trans ?_
    refine tsum_congr fun k ↦ ?_
    dsimp only [Equiv.coe_addRight]
    have hexp : unitExp (-(q₀ : ℝ) * θ) * unitExp (((k + q₀ : ℤ) : ℝ) * θ) =
        unitExp ((k : ℝ) * θ) := by
      rw [← unitExp_add]; congr 1; push_cast; ring
    calc unitExp (-(q₀ : ℝ) * θ) *
          (f (r₀ + (k + q₀) * (K : ℤ)) * unitExp (((k + q₀ : ℤ) : ℝ) * θ))
        = (unitExp (-(q₀ : ℝ) * θ) * unitExp (((k + q₀ : ℤ) : ℝ) * θ)) *
            f (r₀ + (k + q₀) * (K : ℤ)) := by ring
      _ = unitExp ((k : ℝ) * θ) * f (r₀ + (k + q₀) * (K : ℤ)) := by rw [hexp]
      _ = f (r₀ + (k + q₀) * (K : ℤ)) * unitExp ((k : ℝ) * θ) := mul_comm _ _
  rw [heq_tsum]
  refine tsum_congr fun k ↦ ?_
  have harg : r₀ + (k + q₀) * (K : ℤ) = j + k * (K : ℤ) := by rw [hj_eq]; ring
  rw [harg]

theorem zakFun_eq_zero_of_forall_zero (K : ℕ) (hK : 0 < K) (f : lp (fun _ : ℤ ↦ ℂ) 2) (j : ℤ)
    (hz : ∀ k : ℤ, f (j + k * (K : ℤ)) = 0) (θ : ℝ) :
    zakFun K hK f j θ = 0 := by
  have hfun : (fun k : ℤ ↦ f (j + k * (K : ℤ))) = 0 := funext hz
  rw [zakFun_eq_tsum_of_summable K hK f j (by rw [hfun]; exact summable_zero)]
  simp [hz]

/-! ### Lemma 1 (`\label{lem1.1}`): Unitarity of `z_K` on `ℓ²(𝕊)` -/

theorem integral_norm_sq_zakFun_eq (K : ℕ) (hK : 0 < K) (f : lp (fun _ : ℤ ↦ ℂ) 2) (j : ℤ) :
    ∫ θ in Set.Ico (0 : ℝ) 1, ‖zakFun K hK f j θ‖ ^ 2 =
      ∑' k : ℤ, ‖f (j + k * (K : ℤ))‖ ^ 2 := by
  have hcongr : ∫ θ in Set.Ico (0 : ℝ) 1, ‖zakFun K hK f j θ‖ ^ 2 =
      ∫ θ in Set.Ico (0 : ℝ) 1, ‖(zakSlice K hK f j : UnitCircle → ℂ) (θ : UnitCircle)‖ ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [zakFun_ae_eq_zakSlice K hK f j] with θ hθ
    rw [hθ]
  rw [hcongr, integral_norm_sq_lift_circleLp, norm_zakSlice, norm_residueLp_sq_eq_tsum]

/-- Lemma 1 (global norm identity, `\label{lem1.1}`):
`∑_{j ∈ Fin K} ∫_0^1 |z_K f(j, θ)|^2 dθ = ‖f‖^2`. -/
theorem zak_norm_sq_eq (K : ℕ) (hK : 0 < K) (f : lp (fun _ : ℤ ↦ ℂ) 2) :
    ∑ j : Fin K, ∫ θ in Set.Ico (0 : ℝ) 1, ‖zakFun K hK f j θ‖ ^ 2 = ‖f‖ ^ 2 := by
  simp_rw [integral_norm_sq_zakFun_eq]
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  have hnorm := lp.norm_rpow_eq_tsum (p := 2) (by rw [h2]; positivity) f
  rw [h2] at hnorm
  simp only [Real.rpow_two] at hnorm
  rw [hnorm]
  have hK0 : (K : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hK)
  have hKpos : (0 : ℤ) < (K : ℤ) := Nat.cast_pos.mpr hK
  let e : Fin K × ℤ ≃ ℤ :=
    { toFun := fun ⟨j, k⟩ ↦ (j : ℤ) + k * (K : ℤ)
      invFun := fun n ↦
        ⟨⟨(n % (K : ℤ)).toNat, by
            have h1 := Int.emod_lt_of_pos n hKpos
            have h2' := Int.emod_nonneg n hK0
            omega⟩,
          n / (K : ℤ)⟩
      left_inv := fun ⟨j, k⟩ ↦ by
        ext
        · dsimp only
          have hj_lt : (j : ℤ) < (K : ℤ) := Nat.cast_lt.mpr j.isLt
          have hj_nn : (0 : ℤ) ≤ (j : ℤ) := Nat.cast_nonneg _
          have hmod : ((j : ℤ) + k * (K : ℤ)) % (K : ℤ) = (j : ℤ) := by
            rw [Int.add_mul_emod_self_right, Int.emod_eq_of_lt hj_nn hj_lt]
          rw [hmod, Int.toNat_natCast]
        · dsimp only
          have hj_lt : (j : ℤ) < (K : ℤ) := Nat.cast_lt.mpr j.isLt
          have hj_nn : (0 : ℤ) ≤ (j : ℤ) := Nat.cast_nonneg _
          rw [Int.add_mul_ediv_right _ _ hK0, Int.ediv_eq_zero_of_lt hj_nn hj_lt, zero_add]
      right_inv := fun n ↦ by
        dsimp only
        have hrem : ((n % (K : ℤ)).toNat : ℤ) = n % (K : ℤ) :=
          Int.toNat_of_nonneg (Int.emod_nonneg n hK0)
        rw [hrem, mul_comm (n / (K : ℤ)) (K : ℤ)]
        exact Int.emod_add_mul_ediv n (K : ℤ) }
  have hsum : Summable (fun n : ℤ ↦ ‖f n‖ ^ 2) := by
    have hs := (lp.memℓp f).summable (by rw [h2]; positivity)
    rw [h2] at hs
    simpa [Real.rpow_two] using hs
  have hprod : Summable (fun c : Fin K × ℤ ↦ ‖f (e c)‖ ^ 2) := e.summable_iff.mpr hsum
  rw [(hasSum_fintype _).tsum_eq.symm, ← e.tsum_eq (fun n : ℤ ↦ ‖f n‖ ^ 2)]
  exact hprod.tsum_prod.symm

/-- Lemma 1 (inner product identity, `\label{lem1.1}`):
`⟪f, g⟫ = ∑_{j ∈ Fin K} ∫_0^1 z_K g(j, θ) * conj(z_K f(j, θ)) dθ`. -/
theorem zak_inner_eq (K : ℕ) (hK : 0 < K) (f g : lp (fun _ : ℤ ↦ ℂ) 2) :
    ⟪f, g⟫_ℂ = ∑ j : Fin K,
      ∫ θ in Set.Ico (0 : ℝ) 1, zakFun K hK g j θ * star (zakFun K hK f j θ) := by
  have h1 : ∀ j : Fin K,
      ∫ θ in Set.Ico (0 : ℝ) 1, zakFun K hK g j θ * star (zakFun K hK f j θ) =
        ⟪zakSlice K hK f j, zakSlice K hK g j⟫_ℂ := by
    intro j
    rw [L2.inner_def, integral_unitCircleHaar_eq_integral_Ico]
    refine integral_congr_ae ?_
    filter_upwards [zakFun_ae_eq_zakSlice K hK f j, zakFun_ae_eq_zakSlice K hK g j] with θ hf hg
    rw [hf, hg, RCLike.inner_apply']
    exact mul_comm _ _
  simp_rw [h1]
  have h2 : ∀ j : Fin K,
      ⟪zakSlice K hK f j, zakSlice K hK g j⟫_ℂ =
        ⟪residueLp K hK f j, residueLp K hK g j⟫_ℂ := fun j ↦ by
    simp [zakSlice]
  simp_rw [h2, lp.inner_eq_tsum]
  have hK0 : (K : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hK)
  have hKpos : (0 : ℤ) < (K : ℤ) := Nat.cast_pos.mpr hK
  let e : Fin K × ℤ ≃ ℤ :=
    { toFun := fun ⟨j, k⟩ ↦ (j : ℤ) + k * (K : ℤ)
      invFun := fun n ↦
        ⟨⟨(n % (K : ℤ)).toNat, by
            have h1' := Int.emod_lt_of_pos n hKpos
            have h2' := Int.emod_nonneg n hK0
            omega⟩,
          n / (K : ℤ)⟩
      left_inv := fun ⟨j, k⟩ ↦ by
        ext
        · dsimp only
          have hj_lt : (j : ℤ) < (K : ℤ) := Nat.cast_lt.mpr j.isLt
          have hj_nn : (0 : ℤ) ≤ (j : ℤ) := Nat.cast_nonneg _
          rw [Int.add_mul_emod_self_right, Int.emod_eq_of_lt hj_nn hj_lt, Int.toNat_natCast]
        · dsimp only
          have hj_lt : (j : ℤ) < (K : ℤ) := Nat.cast_lt.mpr j.isLt
          have hj_nn : (0 : ℤ) ≤ (j : ℤ) := Nat.cast_nonneg _
          rw [Int.add_mul_ediv_right _ _ hK0, Int.ediv_eq_zero_of_lt hj_nn hj_lt, zero_add]
      right_inv := fun n ↦ by
        dsimp only
        have hrem : ((n % (K : ℤ)).toNat : ℤ) = n % (K : ℤ) :=
          Int.toNat_of_nonneg (Int.emod_nonneg n hK0)
        rw [hrem, mul_comm (n / (K : ℤ)) (K : ℤ)]
        exact Int.emod_add_mul_ediv n (K : ℤ) }
  have hsum : Summable (fun n : ℤ ↦ ⟪f n, g n⟫_ℂ) := lp.summable_inner f g
  have hprod : Summable (fun c : Fin K × ℤ ↦ ⟪f (e c), g (e c)⟫_ℂ) := e.summable_iff.mpr hsum
  rw [(hasSum_fintype _).tsum_eq.symm, ← e.tsum_eq (fun n : ℤ ↦ ⟪f n, g n⟫_ℂ)]
  exact hprod.tsum_prod

/-- Lemma 1 (norm identity on `ℓ²(𝕊)`, `\label{lem1.1}`): for `Kℤ`-periodic `𝕊` and `f ∈ ℓ²(𝕊)`,
`∑_{j ∈ 𝕊_K} ∫_0^1 |z_K f(j, θ)|^2 dθ = ‖f‖^2`. -/
theorem zak_norm_sq_l2Subspace_eq {K : ℕ} (hK : 0 < K) {S : Set ℤ} (hS : IsPeriodicSet K S)
    (f : l2Subspace S) :
    ∑ j ∈ periodSection K S, ∫ θ in Set.Ico (0 : ℝ) 1, ‖zakFun K hK f.1 j θ‖ ^ 2 = ‖f‖ ^ 2 := by
  have hnorm : ‖f‖ ^ 2 = ‖f.1‖ ^ 2 := rfl
  rw [hnorm, ← zak_norm_sq_eq K hK f.1,
    ← Finset.sum_subset (Finset.subset_univ (periodSection K S))]
  intro j _ hj
  rw [mem_periodSection_iff] at hj
  have hz : ∀ θ : ℝ, zakFun K hK f.1 j θ = 0 :=
    zakFun_eq_zero_of_forall_zero K hK f.1 j fun k ↦
      f.2 _ (fun hmem ↦ hj ((hS.mem_add_int_mul_iff (j : ℤ) k).mp hmem))
  simp [hz]

/-- Lemma 1 (surjectivity and uniqueness on `ℓ²(ℤ)`, `\label{lem1.1}`): every family
`Ψ : Fin K → ℝ → ℂ` in `L²([0, 1))` determines a unique `f ∈ ℓ²(ℤ)` with
`z_K f(j, θ) = Ψ(j, θ)` for a.e. `θ ∈ [0, 1)`. -/
theorem exists_unique_lp_of_zakData (K : ℕ) (hK : 0 < K) (Ψ : Fin K → ℝ → ℂ)
    (hΨm : ∀ j : Fin K, Measurable (Ψ j))
    (hΨL2 : ∀ j : Fin K, MemLp (Ψ j) 2 (volume.restrict (Set.Ico (0 : ℝ) 1))) :
    ∃! f : lp (fun _ : ℤ ↦ ℂ) 2,
      ∀ j : Fin K, ∀ᵐ θ ∂(volume.restrict (Set.Ico (0 : ℝ) 1)), zakFun K hK f j θ = Ψ j θ := by
  have hK0 : (K : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hK)
  have hKpos : (0 : ℤ) < (K : ℤ) := Nat.cast_pos.mpr hK
  let Φ : Fin K → Lp ℂ 2 unitCircleHaar := fun j ↦
    (memLp_liftIcoToCircle_of_memLp (hΨm j) (hΨL2 j)).toLp (liftIcoToCircle (Ψ j))
  let c : Fin K → lp (fun _ : ℤ ↦ ℂ) 2 := fun j ↦ circleFourierBasis.repr (Φ j)
  let e : ℤ ≃ Fin K × ℤ :=
    { toFun := fun n ↦
        ⟨⟨(n % (K : ℤ)).toNat, by
            have h1 := Int.emod_lt_of_pos n hKpos
            have h2' := Int.emod_nonneg n hK0
            omega⟩,
          n / (K : ℤ)⟩
      invFun := fun ⟨j, k⟩ ↦ (j : ℤ) + k * (K : ℤ)
      left_inv := fun n ↦ by
        dsimp only
        have hrem : ((n % (K : ℤ)).toNat : ℤ) = n % (K : ℤ) :=
          Int.toNat_of_nonneg (Int.emod_nonneg n hK0)
        rw [hrem, mul_comm (n / (K : ℤ)) (K : ℤ)]
        exact Int.emod_add_mul_ediv n (K : ℤ)
      right_inv := fun ⟨j, k⟩ ↦ by
        ext
        · dsimp only
          have hj_lt : (j : ℤ) < (K : ℤ) := Nat.cast_lt.mpr j.isLt
          have hj_nn : (0 : ℤ) ≤ (j : ℤ) := Nat.cast_nonneg _
          rw [Int.add_mul_emod_self_right, Int.emod_eq_of_lt hj_nn hj_lt, Int.toNat_natCast]
        · dsimp only
          have hj_lt : (j : ℤ) < (K : ℤ) := Nat.cast_lt.mpr j.isLt
          have hj_nn : (0 : ℤ) ≤ (j : ℤ) := Nat.cast_nonneg _
          rw [Int.add_mul_ediv_right _ _ hK0, Int.ediv_eq_zero_of_lt hj_nn hj_lt, zero_add] }
  have hmem : Memℓp (fun n : ℤ ↦ c (e n).1 (e n).2) 2 := by
    have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
    refine memℓp_gen ?_
    rw [h2]
    have hsum_j : ∀ j : Fin K, Summable (fun k : ℤ ↦ ‖c j k‖ ^ (2 : ℝ)) := fun j ↦ by
      have hs := (lp.memℓp (c j)).summable (by rw [h2]; positivity)
      rwa [h2] at hs
    have hprod : Summable (fun p : Fin K × ℤ ↦ ‖c p.1 p.2‖ ^ (2 : ℝ)) :=
      (summable_prod_of_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _).mpr
        ⟨hsum_j, (hasSum_fintype _).summable⟩
    exact e.summable_iff.mpr hprod
  let f : lp (fun _ : ℤ ↦ ℂ) 2 := ⟨fun n : ℤ ↦ c (e n).1 (e n).2, hmem⟩
  have hzak_eq : ∀ j : Fin K, zakSlice K hK f j = Φ j := by
    intro j
    apply circleFourierBasis.repr.injective
    ext k
    rw [circleFourierBasis_repr_zakSlice]
    change c (e ((j : ℤ) + k * (K : ℤ))).1 (e ((j : ℤ) + k * (K : ℤ))).2 = c j k
    have her : e ((j : ℤ) + k * (K : ℤ)) = ⟨j, k⟩ := e.right_inv ⟨j, k⟩
    rw [her]
  have hzak_ae : ∀ j : Fin K, ∀ᵐ (θ : ℝ) ∂((volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)),
      zakFun K hK f j θ = Ψ j θ := by
    intro j
    have hcoe : (Φ j : UnitCircle → ℂ) =ᵐ[unitCircleHaar] liftIcoToCircle (Ψ j) :=
      MemLp.coeFn_toLp (memLp_liftIcoToCircle_of_memLp (hΨm j) (hΨL2 j))
    have hcoe_ico : ∀ᵐ (θ : ℝ) ∂((volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)),
        (Φ j : UnitCircle → ℂ) (θ : UnitCircle) = liftIcoToCircle (Ψ j) (θ : UnitCircle) := by
      refine ae_restrict_Ico_of_ae_unitCircleHaar ?_ hcoe
      exact measurableSet_eq_fun (Lp.stronglyMeasurable (Φ j)).measurable
        (measurable_liftIcoToCircle (hΨm j))
    filter_upwards [zakFun_ae_eq_zakSlice K hK f j, hcoe_ico,
      ae_restrict_mem measurableSet_Ico] with θ h1 h2 hθ
    rw [h1, hzak_eq j, h2, liftIcoToCircle_coe hθ]
  refine ⟨f, hzak_ae, fun g hg ↦ ?_⟩
  have hdiff_zero : ‖g - f‖ ^ 2 = 0 := by
    rw [← zak_norm_sq_eq K hK (g - f)]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    refine integral_eq_zero_of_ae ?_
    filter_upwards [zakFun_sub_ae K hK g f j, hg j, hzak_ae j] with θ hsub hgj hfj
    simp [hsub, hgj, hfj]
  have hnorm0 : ‖g - f‖ = 0 := sq_eq_zero_iff.mp hdiff_zero
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)

/-- Lemma 1 (surjectivity and uniqueness on `ℓ²(𝕊)`, `\label{lem1.1}`): every family
`Ψ : Fin K → ℝ → ℂ` in `L²([0, 1))` vanishing a.e. outside `𝕊_K` determines a unique `f ∈ ℓ²(𝕊)`
with `z_K f(j, θ) = Ψ(j, θ)` for a.e. `θ ∈ [0, 1)`. -/
theorem exists_unique_l2Subspace_of_zakData {K : ℕ} (hK : 0 < K) {S : Set ℤ}
    (hS : IsPeriodicSet K S) (Ψ : Fin K → ℝ → ℂ) (hΨm : ∀ j : Fin K, Measurable (Ψ j))
    (hΨL2 : ∀ j : Fin K, MemLp (Ψ j) 2 (volume.restrict (Set.Ico (0 : ℝ) 1)))
    (hΨS : ∀ j : Fin K, j ∉ periodSection K S →
      ∀ᵐ θ ∂(volume.restrict (Set.Ico (0 : ℝ) 1)), Ψ j θ = 0) :
    ∃! f : l2Subspace S,
      ∀ j : Fin K, ∀ᵐ θ ∂(volume.restrict (Set.Ico (0 : ℝ) 1)), zakFun K hK f.1 j θ = Ψ j θ := by
  obtain ⟨f, hf, huniq⟩ := exists_unique_lp_of_zakData K hK Ψ hΨm hΨL2
  have hK0 : (K : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hK)
  have hKpos : (0 : ℤ) < (K : ℤ) := Nat.cast_pos.mpr hK
  have hfS : f ∈ l2Subspace S := by
    intro n hn
    let r : Fin K := ⟨(n % (K : ℤ)).toNat, by
      have h1 := Int.emod_lt_of_pos n hKpos
      have h2 := Int.emod_nonneg n hK0
      omega⟩
    have hr_eq : (r : ℤ) = n % (K : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg n hK0)
    have hn_eq : n = (r : ℤ) + (n / (K : ℤ)) * (K : ℤ) := by
      have hdiv := Int.mul_ediv_add_emod n (K : ℤ)
      linarith
    have hrS : r ∉ periodSection K S := by
      rw [mem_periodSection_iff]
      intro hr_in
      apply hn
      rw [hn_eq]
      exact hS.add_int_mul hr_in (n / (K : ℤ))
    have hint0 : ∫ θ in Set.Ico (0 : ℝ) 1, ‖zakFun K hK f r θ‖ ^ 2 = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hf r, hΨS r hrS] with θ h1 h2
      simp [h1, h2]
    rw [integral_norm_sq_zakFun_eq] at hint0
    have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
    have hsum : Summable (fun k : ℤ ↦ ‖f ((r : ℤ) + k * (K : ℤ))‖ ^ 2) := by
      have hs := (lp.memℓp (residueLp K hK f r)).summable (by rw [h2]; positivity)
      rw [h2] at hs
      simpa [Real.rpow_two] using hs
    have hle : ‖f ((r : ℤ) + (n / (K : ℤ)) * (K : ℤ))‖ ^ 2 ≤ 0 :=
      hint0 ▸ hsum.le_tsum (n / (K : ℤ)) (fun _ _ ↦ sq_nonneg _)
    have hall : ‖f ((r : ℤ) + (n / (K : ℤ)) * (K : ℤ))‖ ^ 2 = 0 :=
      le_antisymm hle (sq_nonneg _)
    rw [← hn_eq] at hall
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hall)
  refine ⟨⟨f, hfS⟩, hf, fun g hg ↦ Subtype.ext (huniq g.1 hg)⟩

/-! ### Matrix-valued Zak transforms `Z_f` and `Z_g` (Section 2) -/

/-- The `q × p` Zak matrix `Z_f(j, θ)_{r, k} = z_{pM} f(j + kM - rN, θ)` for `f ∈ ℓ²(ℤ)`. -/
def zakMatrixF (M N p q : ℕ) (hM : 0 < M) (hp : 0 < p) (f : lp (fun _ : ℤ ↦ ℂ) 2)
    (j : ℤ) (θ : ℝ) : Matrix (Fin q) (Fin p) ℂ :=
  Matrix.of fun (r : Fin q) (k : Fin p) ↦
    zakFun (p * M) (Nat.mul_pos hp hM) f (j + (k : ℤ) * (M : ℤ) - (r : ℤ) * (N : ℤ)) θ

@[simp] theorem zakMatrixF_apply (M N p q : ℕ) (hM : 0 < M) (hp : 0 < p)
    (f : lp (fun _ : ℤ ↦ ℂ) 2) (j : ℤ) (θ : ℝ) (r : Fin q) (k : Fin p) :
    zakMatrixF M N p q hM hp f j θ r k =
      zakFun (p * M) (Nat.mul_pos hp hM) f (j + (k : ℤ) * (M : ℤ) - (r : ℤ) * (N : ℤ)) θ := rfl

/-- The `qL × p` block Zak matrix `Z_g(j, θ)` stacking `Z_{g_0}(j, θ), …, Z_{g_{L-1}}(j, θ)`,
indexed on `Fin L × Fin q` by `Fin p`. -/
def zakMatrixG {L : ℕ} (M N p q : ℕ) (hM : 0 < M) (hp : 0 < p)
    (g : Fin L → lp (fun _ : ℤ ↦ ℂ) 2) (j : ℤ) (θ : ℝ) :
    Matrix (Fin L × Fin q) (Fin p) ℂ :=
  Matrix.of fun (lr : Fin L × Fin q) (k : Fin p) ↦
    zakMatrixF M N p q hM hp (g lr.1) j θ lr.2 k

@[simp] theorem zakMatrixG_apply {L : ℕ} (M N p q : ℕ) (hM : 0 < M) (hp : 0 < p)
    (g : Fin L → lp (fun _ : ℤ ↦ ℂ) 2) (j : ℤ) (θ : ℝ) (l : Fin L) (r : Fin q) (k : Fin p) :
    zakMatrixG M N p q hM hp g j θ (l, r) k = zakMatrixF M N p q hM hp (g l) j θ r k := rfl

/-- Flat `(L * q) × p` representation of `Z_g(j, θ)` via `finProdFinEquiv`. -/
def zakMatrixGFlat {L : ℕ} (M N p q : ℕ) (hM : 0 < M) (hp : 0 < p)
    (g : Fin L → lp (fun _ : ℤ ↦ ℂ) 2) (j : ℤ) (θ : ℝ) :
    Matrix (Fin (L * q)) (Fin p) ℂ :=
  (zakMatrixG M N p q hM hp g j θ).submatrix finProdFinEquiv.symm (Equiv.refl (Fin p))

theorem rank_zakMatrixGFlat_eq {L : ℕ} (M N p q : ℕ) (hM : 0 < M) (hp : 0 < p)
    (g : Fin L → lp (fun _ : ℤ ↦ ℂ) 2) (j : ℤ) (θ : ℝ) :
    (zakMatrixGFlat M N p q hM hp g j θ).rank = (zakMatrixG M N p q hM hp g j θ).rank :=
  Matrix.rank_submatrix _ finProdFinEquiv.symm (Equiv.refl (Fin p))

/-- Lemma 3 (Section 2, unlabelled, lines 166–170): a matrix-valued function
`Z : Fin (M / q) → ℝ → Matrix (Fin q) (Fin p) ℂ` with entries in `L²([0, 1))` determines a unique
`f ∈ ℓ²(ℤ)` such that `Z_f(j, θ) = Z(j, θ)` for all `j ∈ Fin (M / q)` and a.e. `θ ∈ [0, 1)`. -/
theorem exists_unique_lp_of_zakMatrixF {M N p q : ℕ} (hM : 0 < M) (hN : 0 < N) (hq : 0 < q)
    (hcop : Nat.Coprime p q) (hratio : N * q = p * M)
    (Z : Fin (M / q) → ℝ → Matrix (Fin q) (Fin p) ℂ)
    (hZm : ∀ (j : Fin (M / q)) (r : Fin q) (k : Fin p), Measurable fun θ : ℝ ↦ Z j θ r k)
    (hZL2 : ∀ (j : Fin (M / q)) (r : Fin q) (k : Fin p),
      MemLp (fun θ : ℝ ↦ Z j θ r k) 2 (volume.restrict (Set.Ico (0 : ℝ) 1))) :
    ∃! f : lp (fun _ : ℤ ↦ ℂ) 2,
      ∀ j : Fin (M / q), ∀ᵐ θ ∂(volume.restrict (Set.Ico (0 : ℝ) 1)),
        zakMatrixF M N p q hM (by
          by_contra h0; simp only [not_lt, Nat.le_zero] at h0; subst h0; simp at hratio; omega)
          f j θ = Z j θ := by
  have hp : 0 < p := by
    by_contra h0; simp only [not_lt, Nat.le_zero] at h0; subst h0; simp at hratio; omega
  have hpM_pos : 0 < p * M := Nat.mul_pos hp hM
  have hpM_eq_qN : p * M = q * N := by linarith
  have hpM_z : ((p * M : ℕ) : ℤ) = (q : ℤ) * (N : ℤ) := by exact_mod_cast hpM_eq_qN
  have huniq_param : ∀ m : Fin (p * M),
      ∃! t : Fin (M / q) × Fin q × Fin p × ℤ,
        (m : ℤ) = (t.1 : ℤ) + (t.2.2.1 : ℤ) * (M : ℤ) - (t.2.1 : ℤ) * (N : ℤ) +
          t.2.2.2 * (q : ℤ) * (N : ℤ) :=
    fun m ↦ existsUnique_decomp_param hM hp hq hcop hratio (m : ℤ)
  let tOf : Fin (p * M) → Fin (M / q) × Fin q × Fin p × ℤ := fun m ↦ (huniq_param m).choose
  have htOf_spec : ∀ m : Fin (p * M),
      (m : ℤ) = ((tOf m).1 : ℤ) + ((tOf m).2.2.1 : ℤ) * (M : ℤ) -
        ((tOf m).2.1 : ℤ) * (N : ℤ) + (tOf m).2.2.2 * ((p * M : ℕ) : ℤ) := by
    intro m
    have h := (huniq_param m).choose_spec.1
    dsimp only at h
    calc (m : ℤ)
        = ((tOf m).1 : ℤ) + ((tOf m).2.2.1 : ℤ) * (M : ℤ) -
            ((tOf m).2.1 : ℤ) * (N : ℤ) + (tOf m).2.2.2 * (q : ℤ) * (N : ℤ) := h
      _ = ((tOf m).1 : ℤ) + ((tOf m).2.2.1 : ℤ) * (M : ℤ) -
            ((tOf m).2.1 : ℤ) * (N : ℤ) + (tOf m).2.2.2 * ((p * M : ℕ) : ℤ) := by
          rw [hpM_z]; ring
  let Ψ : Fin (p * M) → ℝ → ℂ := fun m θ ↦
    unitExp (-((tOf m).2.2.2 : ℝ) * θ) * Z (tOf m).1 θ (tOf m).2.1 (tOf m).2.2.1
  have hΨm : ∀ m : Fin (p * M), Measurable (Ψ m) := by
    intro m
    refine Measurable.mul ?_ (hZm _ _ _)
    simp only [unitExp_def]; fun_prop
  have hΨL2 : ∀ m : Fin (p * M),
      MemLp (Ψ m) 2 ((volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)) := by
    intro m
    rw [MemLp]
    calc eLpNorm (Ψ m) 2 ((volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1))
        ≤ eLpNorm (fun θ : ℝ ↦ Z (tOf m).1 θ (tOf m).2.1 (tOf m).2.2.1) 2
            ((volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)) := by
          refine eLpNorm_mono (hΨm m).aestronglyMeasurable fun θ ↦ ?_
          dsimp only [Ψ]
          rw [norm_mul, norm_unitExp, one_mul]
      _ < ⊤ := hZL2 (tOf m).1 (tOf m).2.1 (tOf m).2.2.1
  obtain ⟨f, hf, huniq⟩ := exists_unique_lp_of_zakData (p * M) hpM_pos Ψ hΨm hΨL2
  refine ⟨f, fun j ↦ ?_, fun g hg ↦ ?_⟩
  · have hall : ∀ (r : Fin q) (k : Fin p),
        ∀ᵐ θ ∂((volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)),
          zakMatrixF M N p q hM hp f j θ r k = Z j θ r k := by
      intro r k
      let a : ℤ := (j : ℤ) + (k : ℤ) * (M : ℤ) - (r : ℤ) * (N : ℤ)
      have hpM0 : ((p * M : ℕ) : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hpM_pos)
      have hpMpos : (0 : ℤ) < ((p * M : ℕ) : ℤ) := Nat.cast_pos.mpr hpM_pos
      have ha_nn : (0 : ℤ) ≤ a % ((p * M : ℕ) : ℤ) := Int.emod_nonneg a hpM0
      have ha_lt : a % ((p * M : ℕ) : ℤ) < ((p * M : ℕ) : ℤ) := Int.emod_lt_of_pos a hpMpos
      let m : Fin (p * M) := ⟨(a % ((p * M : ℕ) : ℤ)).toNat, by omega⟩
      have hm_eq : (m : ℤ) = a % ((p * M : ℕ) : ℤ) := Int.toNat_of_nonneg ha_nn
      let ℓ : ℤ := a / ((p * M : ℕ) : ℤ)
      have ha_decomp : a = (m : ℤ) + ℓ * ((p * M : ℕ) : ℤ) := by
        have hdiv := Int.mul_ediv_add_emod a ((p * M : ℕ) : ℤ)
        dsimp only [ℓ]; linarith
      have hm_param : (m : ℤ) = (j : ℤ) + (k : ℤ) * (M : ℤ) - (r : ℤ) * (N : ℤ) +
          (-ℓ) * (q : ℤ) * (N : ℤ) := by
        dsimp only [a] at ha_decomp; rw [hpM_z] at ha_decomp; linarith
      have ht_eq : tOf m = ⟨j, r, k, -ℓ⟩ :=
        ((huniq_param m).choose_spec.2 ⟨j, r, k, -ℓ⟩ hm_param).symm
      filter_upwards [hf m] with θ hfm
      rw [zakMatrixF_apply]
      change zakFun (p * M) hpM_pos f a θ = Z j θ r k
      rw [ha_decomp, zakFun_quasiPeriodic, hfm]
      simp only [Ψ, ht_eq]
      have hexp1 : unitExp (-((-ℓ : ℤ) : ℝ) * θ) = unitExp ((ℓ : ℝ) * θ) := by
        congr 1; push_cast; ring
      rw [hexp1, ← mul_assoc, ← unitExp_add]
      have h0 : -(ℓ : ℝ) * θ + (ℓ : ℝ) * θ = 0 := by ring
      rw [h0, unitExp_zero, one_mul]
    have hall' : ∀ᵐ θ ∂((volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)),
        ∀ (r : Fin q) (k : Fin p), zakMatrixF M N p q hM hp f j θ r k = Z j θ r k :=
      ae_all_iff.mpr fun r ↦ ae_all_iff.mpr fun k ↦ hall r k
    filter_upwards [hall'] with θ hθ
    ext r k
    exact hθ r k
  · apply huniq
    intro m
    filter_upwards [hg (tOf m).1] with θ hgj
    have hentry := congrFun (congrFun hgj (tOf m).2.1) (tOf m).2.2.1
    rw [zakMatrixF_apply] at hentry
    dsimp only [Ψ]
    rw [← hentry, htOf_spec m, zakFun_quasiPeriodic]

/-- Corollary of Lemma 3 for `ℓ²(𝕊)`: if `Z(j, θ)_{r, k} = 0` for `k ∉ 𝒦_j`, then the
reconstructed sequence `f` lies in `ℓ²(𝕊)`. -/
theorem exists_unique_l2Subspace_of_zakMatrixF {M N p q : ℕ} (hM : 0 < M) (hN : 0 < N)
    (hq : 0 < q) (hcop : Nat.Coprime p q) (hratio : N * q = p * M) {S : Set ℤ}
    (hS : IsPeriodicSet N S) (Z : Fin (M / q) → ℝ → Matrix (Fin q) (Fin p) ℂ)
    (hZm : ∀ (j : Fin (M / q)) (r : Fin q) (k : Fin p), Measurable fun θ : ℝ ↦ Z j θ r k)
    (hZL2 : ∀ (j : Fin (M / q)) (r : Fin q) (k : Fin p),
      MemLp (fun θ : ℝ ↦ Z j θ r k) 2 ((volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)))
    (hZK : ∀ (j : Fin (M / q)) (r : Fin q) (k : Fin p),
      k ∉ indexSetK S M p (j : ℤ) →
        ∀ᵐ θ ∂((volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)), Z j θ r k = 0) :
    ∃! f : l2Subspace S,
      ∀ j : Fin (M / q), ∀ᵐ θ ∂((volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)),
        zakMatrixF M N p q hM (by
          by_contra h0; simp only [not_lt, Nat.le_zero] at h0; subst h0; simp at hratio; omega)
          f.1 j θ = Z j θ := by
  have hp : 0 < p := by
    by_contra h0; simp only [not_lt, Nat.le_zero] at h0; subst h0; simp at hratio; omega
  have hpM_pos : 0 < p * M := Nat.mul_pos hp hM
  have hpM_eq_qN : p * M = q * N := by linarith
  have hpM_z : ((p * M : ℕ) : ℤ) = (q : ℤ) * (N : ℤ) := by exact_mod_cast hpM_eq_qN
  obtain ⟨f, hf, huniq⟩ := exists_unique_lp_of_zakMatrixF hM hN hq hcop hratio Z hZm hZL2
  have hfS : f ∈ l2Subspace S := by
    intro n hn
    obtain ⟨⟨j, r, k, ℓ⟩, hn_eq, _⟩ := existsUnique_decomp_param hM hp hq hcop hratio n
    dsimp only at hn_eq
    have hk_not : k ∉ indexSetK S M p (j : ℤ) := by
      rw [mem_indexSetK_iff]
      intro hmem
      apply hn
      rw [hn_eq]
      have h1 : (j : ℤ) + (k : ℤ) * (M : ℤ) + (-(r : ℤ) + ℓ * (q : ℤ)) * (N : ℤ) ∈ S :=
        hS.add_int_mul hmem (-(r : ℤ) + ℓ * (q : ℤ))
      convert h1 using 1; ring
    have hint0 : ∫ θ in Set.Ico (0 : ℝ) 1,
        ‖zakFun (p * M) hpM_pos f ((j : ℤ) + (k : ℤ) * (M : ℤ) - (r : ℤ) * (N : ℤ)) θ‖ ^ 2 = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hf j, hZK j r k hk_not] with θ hfj h0
      have hentry := congrFun (congrFun hfj r) k
      rw [zakMatrixF_apply] at hentry
      simp [hentry, h0]
    rw [integral_norm_sq_zakFun_eq] at hint0
    have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
    have hsum : Summable (fun m : ℤ ↦
        ‖f (((j : ℤ) + (k : ℤ) * (M : ℤ) - (r : ℤ) * (N : ℤ)) + m * ((p * M : ℕ) : ℤ))‖ ^ 2) := by
      have hs := (lp.memℓp (residueLp (p * M) hpM_pos f
        ((j : ℤ) + (k : ℤ) * (M : ℤ) - (r : ℤ) * (N : ℤ)))).summable (by rw [h2]; positivity)
      rw [h2] at hs
      simpa [Real.rpow_two] using hs
    have hle : ‖f (((j : ℤ) + (k : ℤ) * (M : ℤ) - (r : ℤ) * (N : ℤ)) +
        ℓ * ((p * M : ℕ) : ℤ))‖ ^ 2 ≤ 0 :=
      hint0 ▸ hsum.le_tsum ℓ (fun _ _ ↦ sq_nonneg _)
    have hall : ‖f (((j : ℤ) + (k : ℤ) * (M : ℤ) - (r : ℤ) * (N : ℤ)) +
        ℓ * ((p * M : ℕ) : ℤ))‖ ^ 2 = 0 :=
      le_antisymm hle (sq_nonneg _)
    have hn_eq' : ((j : ℤ) + (k : ℤ) * (M : ℤ) - (r : ℤ) * (N : ℤ)) +
        ℓ * ((p * M : ℕ) : ℤ) = n := by
      rw [hn_eq, hpM_z]; ring
    rw [hn_eq'] at hall
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hall)
  refine ⟨⟨f, hfS⟩, hf, fun g hg ↦ Subtype.ext (huniq g.1 hg)⟩

/-! ### Lemma 8, Lemma 10, and Proposition 2 -/

/-- Lemma 8 (`\label{lem2.8}`): If `f ∈ ℓ²(𝕊)` (where `𝕊` is `Nℤ`-periodic and `N * q = p * M`),
then for all `j : ℤ` and all `θ : ℝ`, `Z_f(j, θ) * 𝒦(j) = Z_f(j, θ)`. -/
theorem zakMatrixF_mul_projMatrixK {M N p q : ℕ} (hM : 0 < M) (hp : 0 < p)
    (hratio : N * q = p * M) {S : Set ℤ} (hS : IsPeriodicSet N S)
    (f : l2Subspace S) (j : ℤ) (θ : ℝ) :
    zakMatrixF M N p q hM hp f.1 j θ * projMatrixK S M p j = zakMatrixF M N p q hM hp f.1 j θ := by
  have hpM_z : ((p * M : ℕ) : ℤ) = (q : ℤ) * (N : ℤ) :=
    by exact_mod_cast (show p * M = q * N by linarith)
  ext r t
  simp only [Matrix.mul_apply, projMatrixK_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single t]
  · simp only [↓reduceIte]
    by_cases ht : t ∈ indexSetK S M p j
    · simp [ht]
    · simp only [ht, ↓reduceIte]
      rw [mem_indexSetK_iff] at ht
      rw [zakMatrixF_apply]
      symm
      refine zakFun_eq_zero_of_forall_zero (p * M) (Nat.mul_pos hp hM) f.1 _ (fun k ↦ ?_) θ
      refine f.2 _ fun hmem ↦ ht ?_
      have hsub := hS.sub_int_mul hmem (-(r : ℤ) + k * (q : ℤ))
      convert hsub using 1
      rw [hpM_z]; ring
  · intro k _ hkt
    simp [hkt]
  · intro ht
    exact False.elim (ht (Finset.mem_univ t))

/-- Lemma 10 (`\label{lem2.2}`): For all `j : ℤ`, `θ : ℝ`, `k' : Fin p`, and `r' : Fin q`,
`rank(Z_g(j, θ)) = rank(Z_g(j + k'M + r'N, θ))`. -/
theorem rank_zakMatrixG_add_mul {L M N p q : ℕ} (hM : 0 < M) (hp : 0 < p)
    (hratio : N * q = p * M) (g : Fin L → lp (fun _ : ℤ ↦ ℂ) 2)
    (j : ℤ) (θ : ℝ) (k' : Fin p) (r' : Fin q) :
    (zakMatrixG M N p q hM hp g (j + (k' : ℤ) * (M : ℤ) + (r' : ℤ) * (N : ℤ)) θ).rank =
      (zakMatrixG M N p q hM hp g j θ).rank := by
  have hq : 0 < q := by
    by_contra h0; simp only [not_lt, Nat.le_zero] at h0; subst h0; simp at hratio; omega
  have hpM_z : ((p * M : ℕ) : ℤ) = (q : ℤ) * (N : ℤ) :=
    by exact_mod_cast (show p * M = q * N by linarith)
  have hcol : ∀ j₀ : ℤ,
      (zakMatrixG M N p q hM hp g (j₀ + (k' : ℤ) * (M : ℤ)) θ).rank =
        (zakMatrixG M N p q hM hp g j₀ θ).rank := by
    intro j₀
    let φ : Equiv.Perm (Fin p) :=
      { toFun := fun k ↦ ⟨(k.1 + k'.1) % p, Nat.mod_lt _ hp⟩
        invFun := fun k ↦ ⟨(k.1 + p - k'.1) % p, Nat.mod_lt _ hp⟩
        left_inv := fun k ↦ by
          ext; dsimp only
          have h1 := k.isLt; have h2 := k'.isLt
          by_cases hk : k.1 + k'.1 < p
          · have hsub : k.1 + k'.1 + p - k'.1 = k.1 + p := by omega
            rw [Nat.mod_eq_of_lt hk, hsub, Nat.add_mod_right, Nat.mod_eq_of_lt h1]
          · have hge : p ≤ k.1 + k'.1 := Nat.not_lt.mp hk
            have hmod : (k.1 + k'.1) % p = k.1 + k'.1 - p := by
              rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
            have hsub : k.1 + k'.1 - p + p - k'.1 = k.1 := by omega
            rw [hmod, hsub, Nat.mod_eq_of_lt h1]
        right_inv := fun k ↦ by
          ext; dsimp only
          have h1 := k.isLt; have h2 := k'.isLt
          by_cases hk : k'.1 ≤ k.1
          · have hmod : (k.1 + p - k'.1) % p = k.1 - k'.1 := by
              have hsub : k.1 + p - k'.1 = (k.1 - k'.1) + p := by omega
              rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            have hsub2 : k.1 - k'.1 + k'.1 = k.1 := by omega
            rw [hmod, hsub2, Nat.mod_eq_of_lt h1]
          · have hlt : k.1 < k'.1 := Nat.not_le.mp hk
            have hmod : (k.1 + p - k'.1) % p = k.1 + p - k'.1 := Nat.mod_eq_of_lt (by omega)
            have hsub : k.1 + p - k'.1 + k'.1 = k.1 + p := by omega
            rw [hmod, hsub, Nat.add_mod_right, Nat.mod_eq_of_lt h1] }
    let c : Fin p → ℂ := fun k ↦ if k.1 + k'.1 < p then 1 else unitExp (-θ)
    let cinv : Fin p → ℂ := fun k ↦ if k.1 + k'.1 < p then 1 else unitExp θ
    let B := (zakMatrixG M N p q hM hp g j₀ θ).submatrix (Equiv.refl (Fin L × Fin q)) φ
    have hmat : zakMatrixG M N p q hM hp g (j₀ + (k' : ℤ) * (M : ℤ)) θ =
        B * Matrix.diagonal c := by
      ext lr k
      simp only [Matrix.mul_diagonal, Matrix.submatrix_apply, Equiv.refl_apply,
        zakMatrixG, zakMatrixF, Matrix.of_apply, c, B]
      by_cases hk : k.1 + k'.1 < p
      · have hval : ((φ k : Fin p) : ℤ) = (k : ℤ) + (k' : ℤ) := by
          change (((k.1 + k'.1) % p : ℕ) : ℤ) = (k : ℤ) + (k' : ℤ)
          rw [Nat.mod_eq_of_lt hk]; push_cast; ring
        simp only [hk, ↓reduceIte, mul_one, hval]
        congr 1; ring
      · have hge : p ≤ k.1 + k'.1 := Nat.not_lt.mp hk
        have h1 := k.isLt; have h2 := k'.isLt
        have hmod : (k.1 + k'.1) % p = k.1 + k'.1 - p := by
          rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
        have hval : ((φ k : Fin p) : ℤ) = (k : ℤ) + (k' : ℤ) - (p : ℤ) := by
          change (((k.1 + k'.1) % p : ℕ) : ℤ) = (k : ℤ) + (k' : ℤ) - (p : ℤ)
          rw [hmod]; omega
        simp only [hk, ↓reduceIte]
        have harg : (j₀ + (k' : ℤ) * (M : ℤ)) + (k : ℤ) * (M : ℤ) - (lr.2 : ℤ) * (N : ℤ) =
            (j₀ + ((φ k : Fin p) : ℤ) * (M : ℤ) - (lr.2 : ℤ) * (N : ℤ)) +
              (1 : ℤ) * ((p * M : ℕ) : ℤ) := by
          rw [hval]; push_cast; ring
        rw [harg, zakFun_quasiPeriodic]
        simp only [Int.cast_one, neg_mul, one_mul]
        ring
    have hmul_inv : (B * Matrix.diagonal c) * Matrix.diagonal cinv = B := by
      rw [Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
      have h1 : Matrix.diagonal (fun k ↦ c k * cinv k) = (1 : Matrix (Fin p) (Fin p) ℂ) := by
        ext k₁ k₂
        simp only [Matrix.diagonal_apply, Matrix.one_apply]
        split_ifs with hk₁₂
        · subst hk₁₂
          dsimp only [c, cinv]
          split_ifs
          · exact mul_one 1
          · rw [← unitExp_add, neg_add_cancel, unitExp_zero]
        · rfl
      rw [h1, Matrix.mul_one]
    have hrank_eq : (B * Matrix.diagonal c).rank = B.rank := by
      refine le_antisymm (Matrix.rank_mul_le_left _ _) ?_
      calc B.rank = ((B * Matrix.diagonal c) * Matrix.diagonal cinv).rank := by rw [hmul_inv]
        _ ≤ (B * Matrix.diagonal c).rank := Matrix.rank_mul_le_left _ _
    rw [hmat, hrank_eq]
    exact Matrix.rank_submatrix _ (Equiv.refl (Fin L × Fin q)) φ
  have hrow :
      (zakMatrixG M N p q hM hp g (j + (r' : ℤ) * (N : ℤ)) θ).rank =
        (zakMatrixG M N p q hM hp g j θ).rank := by
    let ψ : Equiv.Perm (Fin L × Fin q) :=
      { toFun := fun ⟨l, r⟩ ↦ ⟨l, ⟨(r.1 + q - r'.1) % q, Nat.mod_lt _ hq⟩⟩
        invFun := fun ⟨l, r⟩ ↦ ⟨l, ⟨(r.1 + r'.1) % q, Nat.mod_lt _ hq⟩⟩
        left_inv := fun ⟨l, r⟩ ↦ by
          ext
          · rfl
          · dsimp only
            have h1 := r.isLt; have h2 := r'.isLt
            by_cases hr : r'.1 ≤ r.1
            · have hmod : (r.1 + q - r'.1) % q = r.1 - r'.1 := by
                have hsub : r.1 + q - r'.1 = (r.1 - r'.1) + q := by omega
                rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              have hsub2 : r.1 - r'.1 + r'.1 = r.1 := by omega
              rw [hmod, hsub2, Nat.mod_eq_of_lt h1]
            · have hlt : r.1 < r'.1 := Nat.not_le.mp hr
              have hmod : (r.1 + q - r'.1) % q = r.1 + q - r'.1 := Nat.mod_eq_of_lt (by omega)
              have hsub : r.1 + q - r'.1 + r'.1 = r.1 + q := by omega
              rw [hmod, hsub, Nat.add_mod_right, Nat.mod_eq_of_lt h1]
        right_inv := fun ⟨l, r⟩ ↦ by
          ext
          · rfl
          · dsimp only
            have h1 := r.isLt; have h2 := r'.isLt
            by_cases hr : r.1 + r'.1 < q
            · have hsub : r.1 + r'.1 + q - r'.1 = r.1 + q := by omega
              rw [Nat.mod_eq_of_lt hr, hsub, Nat.add_mod_right, Nat.mod_eq_of_lt h1]
            · have hge : q ≤ r.1 + r'.1 := Nat.not_lt.mp hr
              have hmod : (r.1 + r'.1) % q = r.1 + r'.1 - q := by
                rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
              have hsub : r.1 + r'.1 - q + q - r'.1 = r.1 := by omega
              rw [hmod, hsub, Nat.mod_eq_of_lt h1] }
    let d : Fin L × Fin q → ℂ := fun lr ↦ if r'.1 ≤ lr.2.1 then 1 else unitExp (-θ)
    let dinv : Fin L × Fin q → ℂ := fun lr ↦ if r'.1 ≤ lr.2.1 then 1 else unitExp θ
    let A := (zakMatrixG M N p q hM hp g j θ).submatrix ψ (Equiv.refl (Fin p))
    have hmat : zakMatrixG M N p q hM hp g (j + (r' : ℤ) * (N : ℤ)) θ =
        Matrix.diagonal d * A := by
      ext lr k
      simp only [Matrix.diagonal_mul, Matrix.submatrix_apply, Equiv.refl_apply,
        zakMatrixG, zakMatrixF, Matrix.of_apply, d, A]
      have hψ1 : (ψ lr).1 = lr.1 := rfl
      by_cases hr : r'.1 ≤ lr.2.1
      · have h1 := lr.2.isLt
        have hmod : (lr.2.1 + q - r'.1) % q = lr.2.1 - r'.1 := by
          have hsub : lr.2.1 + q - r'.1 = (lr.2.1 - r'.1) + q := by omega
          rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have hval : ((ψ lr).2 : ℤ) = (lr.2 : ℤ) - (r' : ℤ) := by
          change (((lr.2.1 + q - r'.1) % q : ℕ) : ℤ) = (lr.2 : ℤ) - (r' : ℤ)
          rw [hmod]; omega
        simp only [hr, ↓reduceIte, one_mul, hψ1, hval]
        congr 1; ring
      · have hlt : lr.2.1 < r'.1 := Nat.not_le.mp hr
        have h1 := lr.2.isLt; have h2 := r'.isLt
        have hmod : (lr.2.1 + q - r'.1) % q = lr.2.1 + q - r'.1 := Nat.mod_eq_of_lt (by omega)
        have hval : ((ψ lr).2 : ℤ) = (lr.2 : ℤ) - (r' : ℤ) + (q : ℤ) := by
          change (((lr.2.1 + q - r'.1) % q : ℕ) : ℤ) = (lr.2 : ℤ) - (r' : ℤ) + (q : ℤ)
          rw [hmod]; omega
        simp only [hr, ↓reduceIte, hψ1]
        have harg : (j + (r' : ℤ) * (N : ℤ)) + (k : ℤ) * (M : ℤ) - (lr.2 : ℤ) * (N : ℤ) =
            (j + (k : ℤ) * (M : ℤ) - ((ψ lr).2 : ℤ) * (N : ℤ)) +
              (1 : ℤ) * ((p * M : ℕ) : ℤ) := by
          rw [hval, hpM_z]; ring
        rw [harg, zakFun_quasiPeriodic]
        simp only [Int.cast_one, neg_mul, one_mul]
    have hinv_mul : Matrix.diagonal dinv * (Matrix.diagonal d * A) = A := by
      rw [← Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
      have h1 : Matrix.diagonal (fun lr ↦ dinv lr * d lr) = (1 : Matrix (Fin L × Fin q) _ ℂ) := by
        ext lr₁ lr₂
        simp only [Matrix.diagonal_apply, Matrix.one_apply]
        split_ifs with hlr
        · subst hlr
          dsimp only [dinv, d]
          split_ifs
          · exact mul_one 1
          · rw [← unitExp_add, add_neg_cancel, unitExp_zero]
        · rfl
      rw [h1, Matrix.one_mul]
    have hrank_eq : (Matrix.diagonal d * A).rank = A.rank := by
      refine le_antisymm (Matrix.rank_mul_le_right _ _) ?_
      calc A.rank = (Matrix.diagonal dinv * (Matrix.diagonal d * A)).rank := by rw [hinv_mul]
        _ ≤ (Matrix.diagonal d * A).rank := Matrix.rank_mul_le_right _ _
    rw [hmat, hrank_eq]
    exact Matrix.rank_submatrix _ ψ (Equiv.refl (Fin p))
  have hassoc : j + (k' : ℤ) * (M : ℤ) + (r' : ℤ) * (N : ℤ) =
      (j + (r' : ℤ) * (N : ℤ)) + (k' : ℤ) * (M : ℤ) := by ring
  rw [hassoc, hcol, hrow]

/-- Proposition 2 (part 1, `\label{prop2.1}`): `j ↦ rank(Z_g(j, θ))` is `(M / q)`-periodic on
`ℤ`. -/
theorem rank_zakMatrixG_periodic_j {L M N p q : ℕ} (hM : 0 < M) (hp : 0 < p) (hq : 0 < q)
    (hcop : Nat.Coprime p q) (hratio : N * q = p * M)
    (g : Fin L → lp (fun _ : ℤ ↦ ℂ) 2) (j s : ℤ) (θ : ℝ) :
    (zakMatrixG M N p q hM hp g (j + ((M / q : ℕ) : ℤ) * s) θ).rank =
      (zakMatrixG M N p q hM hp g j θ).rank := by
  have hq_dvd_M : q ∣ M := hcop.symm.dvd_of_dvd_mul_left ⟨N, by linarith⟩
  obtain ⟨u, hu⟩ := hq_dvd_M
  have hu_eq : M / q = u := by rw [hu]; exact Nat.mul_div_cancel_left u hq
  have hN_eq : N = u * p := by
    have : N * q = (u * p) * q := by
      calc N * q = p * M := hratio
        _ = p * (q * u) := by rw [hu]
        _ = (u * p) * q := by ring
    exact Nat.eq_of_mul_eq_mul_right hq this
  obtain ⟨⟨k₀, m₀, r₀⟩, hs_eq, _⟩ := existsUnique_bezout_quot_rem hp hq hcop s
  dsimp only at hs_eq
  have hM_z : (M : ℤ) = (q : ℤ) * (u : ℤ) := by exact_mod_cast hu
  have hN_z : (N : ℤ) = (u : ℤ) * (p : ℤ) := by exact_mod_cast hN_eq
  have hshift : j + ((M / q : ℕ) : ℤ) * s =
      (j + (k₀ : ℤ) * (M : ℤ) + (r₀ : ℤ) * (N : ℤ)) + m₀ * ((p * M : ℕ) : ℤ) := by
    rw [hu_eq, hs_eq]; push_cast; rw [hM_z, hN_z]; ring
  let Z₀ := zakMatrixG M N p q hM hp g (j + (k₀ : ℤ) * (M : ℤ) + (r₀ : ℤ) * (N : ℤ)) θ
  let c : ℂ := unitExp (-(m₀ : ℝ) * θ)
  let cinv : ℂ := unitExp ((m₀ : ℝ) * θ)
  have hmat : zakMatrixG M N p q hM hp g (j + ((M / q : ℕ) : ℤ) * s) θ =
      Matrix.diagonal (fun _ : Fin L × Fin q ↦ c) * Z₀ := by
    ext lr k
    simp only [Matrix.diagonal_mul, zakMatrixG, zakMatrixF, Matrix.of_apply, c, Z₀]
    have harg : (j + ((M / q : ℕ) : ℤ) * s) + (k : ℤ) * (M : ℤ) - (lr.2 : ℤ) * (N : ℤ) =
        ((j + (k₀ : ℤ) * (M : ℤ) + (r₀ : ℤ) * (N : ℤ)) +
          (k : ℤ) * (M : ℤ) - (lr.2 : ℤ) * (N : ℤ)) + m₀ * ((p * M : ℕ) : ℤ) := by
      rw [hshift]; ring
    rw [harg, zakFun_quasiPeriodic]
  have hinv_mul : Matrix.diagonal (fun _ : Fin L × Fin q ↦ cinv) *
      (Matrix.diagonal (fun _ : Fin L × Fin q ↦ c) * Z₀) = Z₀ := by
    rw [← Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
    have h1 : Matrix.diagonal (fun _ : Fin L × Fin q ↦ cinv * c) =
        (1 : Matrix (Fin L × Fin q) _ ℂ) := by
      ext lr₁ lr₂
      simp only [Matrix.diagonal_apply, Matrix.one_apply]
      split_ifs with hlr
      · subst hlr
        dsimp only [cinv, c]
        rw [← unitExp_add]
        have h0 : (m₀ : ℝ) * θ + -(m₀ : ℝ) * θ = 0 := by ring
        rw [h0, unitExp_zero]
      · rfl
    rw [h1, Matrix.one_mul]
  have hrank_eq : (Matrix.diagonal (fun _ : Fin L × Fin q ↦ c) * Z₀).rank = Z₀.rank := by
    refine le_antisymm (Matrix.rank_mul_le_right _ _) ?_
    calc Z₀.rank = (Matrix.diagonal (fun _ : Fin L × Fin q ↦ cinv) *
          (Matrix.diagonal (fun _ : Fin L × Fin q ↦ c) * Z₀)).rank := by rw [hinv_mul]
      _ ≤ (Matrix.diagonal (fun _ : Fin L × Fin q ↦ c) * Z₀).rank := Matrix.rank_mul_le_right _ _
  rw [hmat, hrank_eq]
  exact rank_zakMatrixG_add_mul hM hp hratio g j θ k₀ r₀

/-- Proposition 2 (part 2, `\label{prop2.1}`): `θ ↦ rank(Z_g(j, θ))` is `1`-periodic on `ℝ`. -/
theorem rank_zakMatrixG_periodic_theta {L M N p q : ℕ} (hM : 0 < M) (hp : 0 < p)
    (g : Fin L → lp (fun _ : ℤ ↦ ℂ) 2) (j : ℤ) (l : ℤ) (θ : ℝ) :
    (zakMatrixG M N p q hM hp g j (θ + l)).rank = (zakMatrixG M N p q hM hp g j θ).rank := by
  have hmat : zakMatrixG M N p q hM hp g j (θ + l) = zakMatrixG M N p q hM hp g j θ := by
    ext lr k
    simp only [zakMatrixG, zakMatrixF, Matrix.of_apply, zakFun_add_int]
  rw [hmat]

/-- Proposition 2 (part 3, `\label{prop2.1}`): For `g : Fin L → ℓ²(𝕊)`,
`rank(Z_g(j, θ)) ≤ card(𝒦_j)`. -/
theorem rank_zakMatrixG_le_card_indexSetK {L M N p q : ℕ} (hM : 0 < M) (hp : 0 < p)
    (hratio : N * q = p * M) {S : Set ℤ} (hS : IsPeriodicSet N S)
    (g : Fin L → l2Subspace S) (j : ℤ) (θ : ℝ) :
    (zakMatrixG M N p q hM hp (fun l ↦ (g l).1) j θ).rank ≤ (indexSetK S M p j).card := by
  let Z := zakMatrixG M N p q hM hp (fun l ↦ (g l).1) j θ
  let M₁ : Matrix (Fin p) (indexSetK S M p j) ℂ :=
    Matrix.of fun k t ↦ if k = t.1 then 1 else 0
  let M₂ : Matrix (indexSetK S M p j) (Fin p) ℂ :=
    Matrix.of fun t k ↦ if t.1 = k then 1 else 0
  have hZ_fac : Z = (Z * M₁) * M₂ := by
    ext lr k
    have hmulK := congrFun (congrFun
      (zakMatrixF_mul_projMatrixK hM hp hratio hS (g lr.1) j θ) lr.2) k
    have hZ_entry : Z lr k =
        (zakMatrixF M N p q hM hp (g lr.1).1 j θ * projMatrixK S M p j) lr.2 k := hmulK.symm
    rw [hZ_entry]
    simp only [Matrix.mul_apply, M₁, M₂, Matrix.of_apply, projMatrixK_apply]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k' _ ↦ ?_
    by_cases hk : k ∈ indexSetK S M p j
    · simp only [hk, ↓reduceIte]
      symm
      rw [Finset.sum_eq_single ⟨k, hk⟩]
      · simp [Z, zakMatrixG, zakMatrixF_apply]
      · intro t _ ht
        have hne : t.1 ≠ k := fun h ↦ ht (Subtype.ext h)
        simp [hne]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ _))
    · simp only [hk, ↓reduceIte, ite_self, mul_zero]
      have hzero :
          (∑ t : indexSetK S M p j, (Z lr k' * if k' = t.1 then 1 else 0) *
            if t.1 = k then 1 else 0) = 0 := by
        refine Finset.sum_eq_zero fun t _ ↦ ?_
        have hne : t.1 ≠ k := fun h ↦ hk (h ▸ t.2)
        simp [hne]
      exact hzero.symm
  change Z.rank ≤ (indexSetK S M p j).card
  calc Z.rank = ((Z * M₁) * M₂).rank := by rw [← hZ_fac]
    _ ≤ M₂.rank := Matrix.rank_mul_le_right _ _
    _ ≤ Fintype.card (indexSetK S M p j) := Matrix.rank_le_card_height M₂
    _ = (indexSetK S M p j).card := Fintype.card_coe _

end Papers.arxiv_2409_03423
