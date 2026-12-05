module

public import PaperLib.Analysis.Spectral.DynamicalTightness
public import Papers.arxiv_2408_01913.Potential
public import Papers.arxiv_2408_01913.SobolevNorm

import PaperLib.Analysis.Spectral.LebesgueDecomposition.Decomposition
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.NumberTheory.Real.Irrational
import TauCeti.Analysis.InnerProductSpace.Parseval
import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.MatrixElement
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Shnol's Theorem, Eigenfunction Expansions, and Uniform Weyl Equidistribution

This module provides the spectral-theoretic and equidistribution foundations for the localization
and integrated-density-of-states theorems in `arXiv:2408.01913v1`:

1. **Shnol's theorem for long-range operators on `ℓ²(ℤ^d)`** (Han 2019, cited in Section 5):
   If a bounded self-adjoint operator `H : L2Op d` (`d ≥ 1`) has finite `d`-Sobolev norm
   `sobolevNorm (d : ℝ) H < ⊤`, then almost every energy `E` with respect to the weighted total
   spectral measure `ρ = ∑' n, (1 + ‖n‖)^{-2d} μ_{δ_n, δ_n}` admits a nontrivial generalized
   eigenfunction `ψ` satisfying `‖ψ n‖ ≤ (1 + ‖n‖)^d` and `∑' n, H(m, n) ψ(n) = E ψ(m)` for all
   `m ∈ ℤ^d`. Consequently, if every generalized eigenfunction lies in `ℓ²(ℤ^d)`, then `H` has
   pure-point spectrum `(H.realSpectralPVM hH).purePointSubspace = ⊤`.
2. **Complete orthonormal eigenbasis and Schrödinger evolution expansion** (Section 6):
   Whenever `(H.realSpectralPVM hH).purePointSubspace = ⊤` (`d ≥ 1`), there exists a Hilbert
   basis `φ : HilbertBasis (Fin d → ℤ) ℂ (L2Lattice d)` of eigenvectors `H (φ q) = (E q : ℂ) • φ q`
   with real eigenvalues `E : (Fin d → ℤ) → ℝ`, together with the completeness identity
   `∑' q, ‖φ q x‖ ^ 2 = 1` and the Schrödinger evolution expansion
   `⟪H.schrodingerGroup hH (-t) (deltaBasis x), deltaBasis y⟫_ℂ` as a sum over `q`.
3. **Uniform Weyl equidistribution upper bound on lattice boxes `Λ_N`** (Section 7):
   For `d ≥ 1`, any Diophantine frequency `ω ∈ DC_{τ, γ}` (`γ > 0`), and any `ρ > 0`, the fraction
   of sites `k ∈ Λ_N` (or shifted boxes `k + shift`) with `‖α + k · ω‖_𝕋 < ρ` is bounded by `4 ρ`
   uniformly in `α : ℝ` for all sufficiently large `N`.

## Main declarations

- `IsGeneralizedEigenpair`, `isGeneralizedEigenpair_def`:
  polynomially bounded generalized eigenpairs `|ψ(n)| ≤ (1 + ‖n‖)^d` of `H : L2Op d`.
- `shnol_purePoint_of_generalizedEigenpair`:
  Shnol's pure-point spectrum criterion for long-range operators with `sobolevNorm (d : ℝ) H < ⊤`.
- `exists_orthonormalBasis_eigenvectors_of_purePoint`:
  existence of a `(Fin d → ℤ)`-indexed Hilbert basis of eigenvectors when `purePointSubspace = ⊤`.
- `tsum_norm_sq_eigenvectors_eq_one`,
  `inner_schrodingerGroup_eq_tsum`,
  `norm_inner_schrodingerGroup_le_tsum`:
  Parseval completeness and Schrödinger evolution matrix-element expansion.
- `latticeBoxFinset`, `uniform_weyl_count_le`,
  `uniform_weyl_shifted_count_le`:
  uniform Weyl upper bound on integer and shifted lattice boxes `Λ_N`.

## Source correspondence

Corresponds to `ShiWen-manuscript.tex` (`arXiv:2408.01913v1`), Section 5 (Shnol's theorem, lines
2678–2682), Section 6 (complete eigenbasis and Schrödinger expansion, lines 2818–2829), and
Section 7 (uniform Weyl equidistribution bound in Theorem `\ref{tids}`, lines 3019–3023).
-/

public section

noncomputable section

namespace Papers.arxiv_2408_01913
open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal InnerProductSpace ComplexConjugate

/-! ### 1. Shnol's Theorem for Long-Range Operators on `ℓ²(ℤ^d)` -/

section Shnol

/-- A generalized eigenpair `(E, ψ)` of `H : L2Op d` with polynomial growth
`‖ψ n‖ ≤ (1 + ‖n‖) ^ d`: `ψ ≠ 0`, `‖ψ n‖ ≤ (1 + ‖n‖) ^ d` for all `n`, and for every `m` the
row series `∑' n, H(m, n) * ψ(n)` converges and equals `E * ψ(m)`. -/
def IsGeneralizedEigenpair {d : ℕ} (H : L2Op d) (E : ℝ) (ψ : (Fin d → ℤ) → ℂ) : Prop :=
  ψ ≠ 0 ∧ (∀ n, ‖ψ n‖ ≤ (1 + ‖n‖) ^ d) ∧
    ∀ m, Summable (fun n ↦ opEntry H m n * ψ n) ∧
      (∑' n, opEntry H m n * ψ n) = (E : ℂ) * ψ m

theorem isGeneralizedEigenpair_def {d : ℕ} (H : L2Op d) (E : ℝ) (ψ : (Fin d → ℤ) → ℂ) :
    IsGeneralizedEigenpair H E ψ ↔
      ψ ≠ 0 ∧ (∀ n, ‖ψ n‖ ≤ (1 + ‖n‖) ^ d) ∧
        ∀ m, Summable (fun n ↦ opEntry H m n * ψ n) ∧
          (∑' n, opEntry H m n * ψ n) = (E : ℂ) * ψ m := Iff.rfl

private lemma one_add_norm_pos_local {d : ℕ} (k : Fin d → ℤ) : 0 < 1 + ‖k‖ := by
  linarith [norm_nonneg k]

private lemma one_add_norm_le_mul {d : ℕ} (m n : Fin d → ℤ) :
    1 + ‖n‖ ≤ (1 + ‖m‖) * (1 + ‖m - n‖) := by
  have h1 : ‖n‖ ≤ ‖m‖ + ‖m - n‖ := by
    calc ‖n‖ = ‖m - (m - n)‖ := by rw [sub_sub_cancel]
      _ ≤ ‖m‖ + ‖m - n‖ := norm_sub_le m (m - n)
  nlinarith [norm_nonneg m, norm_nonneg (m - n)]

private lemma summable_weight_sq {d : ℕ} (hd : 1 ≤ d) :
    Summable fun n : Fin d → ℤ ↦ ((1 + ‖n‖) ^ d)⁻¹ ^ 2 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hd)
  have hlt : rowsConst d (2 * (d : ℝ)) < ⊤ := rowsConst_lt_top d (by linarith)
  have hne : (∑' n : Fin d → ℤ, ENNReal.ofReal ((1 + ‖n‖) ^ (-(2 * (d : ℝ))))) ≠ ⊤ := by
    simpa only [rowsConst_def] using hlt.ne
  have hs := ENNReal.summable_toReal hne
  refine hs.congr fun n ↦ ?_
  have hpos : 0 < 1 + ‖n‖ := one_add_norm_pos_local n
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hpos.le _), Real.rpow_neg hpos.le,
    show (2 * (d : ℝ)) = ((2 * d : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast,
    inv_pow, ← pow_mul, mul_comm d 2]

private lemma summable_opEntry_mul_poly {d : ℕ} {H : L2Op d}
    (hsob : sobolevNorm (d : ℝ) H < ⊤) (m : Fin d → ℤ) :
    Summable fun n : Fin d → ℤ ↦ ‖opEntry H m n‖ * (1 + ‖n‖) ^ d := by
  have htsum_ne : (∑' k : Fin d → ℤ,
      (⨆ l : Fin d → ℤ, (‖opEntry H (k + l) l‖₊ : ℝ≥0∞)) *
        ENNReal.ofReal ((1 + ‖k‖) ^ (d : ℝ))) ≠ ⊤ := by
    simpa only [sobolevNorm_def] using hsob.ne
  have hsum_k : Summable fun k : Fin d → ℤ ↦
      ((⨆ l : Fin d → ℤ, (‖opEntry H (k + l) l‖₊ : ℝ≥0∞)) *
        ENNReal.ofReal ((1 + ‖k‖) ^ (d : ℝ))).toReal :=
    ENNReal.summable_toReal htsum_ne
  have hsum_n : Summable fun n : Fin d → ℤ ↦
      ((⨆ l : Fin d → ℤ, (‖opEntry H ((m - n) + l) l‖₊ : ℝ≥0∞)) *
        ENNReal.ofReal ((1 + ‖m - n‖) ^ (d : ℝ))).toReal * (1 + ‖m‖) ^ d :=
    (hsum_k.comp_injective (sub_right_injective : Function.Injective (fun n ↦ m - n))).mul_right
      ((1 + ‖m‖) ^ d)
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hsum_n
  have hterm_lt : (⨆ l : Fin d → ℤ, (‖opEntry H ((m - n) + l) l‖₊ : ℝ≥0∞)) *
      ENNReal.ofReal ((1 + ‖m - n‖) ^ (d : ℝ)) < ⊤ :=
    lt_of_le_of_lt (le_tsum (fun k ↦ (⨆ l : Fin d → ℤ, (‖opEntry H (k + l) l‖₊ : ℝ≥0∞)) *
      ENNReal.ofReal ((1 + ‖k‖) ^ (d : ℝ))) (m - n)) (by simpa only [sobolevNorm_def] using hsob)
  have hle_enn : ENNReal.ofReal (‖opEntry H m n‖ * (1 + ‖m - n‖) ^ d) ≤
      (⨆ l : Fin d → ℤ, (‖opEntry H ((m - n) + l) l‖₊ : ℝ≥0∞)) *
        ENNReal.ofReal ((1 + ‖m - n‖) ^ (d : ℝ)) := by
    rw [ENNReal.ofReal_mul (norm_nonneg _), ← coe_nnNorm, ENNReal.ofReal_coe_nnreal,
      Real.rpow_natCast]
    refine mul_le_mul_left ?_ _
    simpa only [sub_add_cancel] using
      le_iSup (fun l : Fin d → ℤ ↦ (‖opEntry H ((m - n) + l) l‖₊ : ℝ≥0∞)) n
  have hle_real : ‖opEntry H m n‖ * (1 + ‖m - n‖) ^ d ≤
      ((⨆ l : Fin d → ℤ, (‖opEntry H ((m - n) + l) l‖₊ : ℝ≥0∞)) *
        ENNReal.ofReal ((1 + ‖m - n‖) ^ (d : ℝ))).toReal := by
    have := ENNReal.toReal_mono hterm_lt.ne hle_enn
    rwa [ENNReal.toReal_ofReal (by positivity)] at this
  calc ‖opEntry H m n‖ * (1 + ‖n‖) ^ d
      ≤ ‖opEntry H m n‖ * ((1 + ‖m‖) * (1 + ‖m - n‖)) ^ d := by
        gcongr; exact one_add_norm_le_mul m n
    _ = (‖opEntry H m n‖ * (1 + ‖m - n‖) ^ d) * (1 + ‖m‖) ^ d := by rw [mul_pow]; ring
    _ ≤ _ := by gcongr

private lemma realSpectralPVM_has_cutoff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) :
    ∃ g : TauCeti.BoundedBorelFunction ℝ,
      (T.realSpectralPVM hT).integral g = T ∧
        ∀ x : ℝ, x ∈ Icc (-‖T‖) ‖T‖ → g x = (x : ℂ) := by
  have := hT.isStarNormal
  let f₀ : ℝ → ℂ := (Icc (-‖T‖) ‖T‖).indicator fun x : ℝ ↦ (x : ℂ)
  have hf₀_meas : Measurable f₀ :=
    Complex.continuous_ofReal.measurable.indicator measurableSet_Icc
  have hf₀_bound : ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, ‖f₀ x‖ ≤ M := by
    refine ⟨‖T‖, norm_nonneg T, fun x ↦ ?_⟩
    by_cases hx : x ∈ Icc (-‖T‖) ‖T‖
    · simp only [f₀, indicator_of_mem hx, Complex.norm_real, Real.norm_eq_abs]; exact abs_le.2 hx
    · simp [f₀, indicator_of_notMem hx, norm_nonneg T]
  let g : TauCeti.BoundedBorelFunction ℝ :=
    TauCeti.BoundedBorelFunction.ofFunction f₀ hf₀_meas hf₀_bound
  refine ⟨g, ?_, fun x hx ↦ by simp [g, f₀, indicator_of_mem hx]⟩
  rw [T.integral_realSpectralPVM hT g]
  have hcomp : TauCeti.BoundedBorelFunction.compStarAlgHom'
      (fun z : spectrum ℂ T ↦ (z : ℂ).re)
      (Complex.continuous_re.measurable.comp measurable_subtype_coe) g =
      TauCeti.BoundedBorelFunction.ofContinuousMap
        ((ContinuousMap.id ℂ).restrict (spectrum ℂ T)) := by
    ext z
    by_cases hH : Nontrivial H
    · have hnorm : |(z : ℂ).re| ≤ ‖T‖ :=
        (Complex.abs_re_le_norm (z : ℂ)).trans (spectrum.norm_le_norm_of_mem z.2)
      have hzIcc : (z : ℂ).re ∈ Icc (-‖T‖) ‖T‖ := abs_le.1 hnorm
      rw [TauCeti.BoundedBorelFunction.compStarAlgHom'_apply,
        TauCeti.BoundedBorelFunction.ofContinuousMap_apply, ContinuousMap.restrict_apply,
        ContinuousMap.id_apply]
      dsimp only [g]; rw [TauCeti.BoundedBorelFunction.ofFunction_apply]
      simpa only [f₀, indicator_of_mem hzIcc] using (hT.mem_spectrum_eq_re z.2).symm
    · have : Subsingleton H := not_nontrivial_iff_subsingleton.1 hH
      exact False.elim (by simpa [spectrum.of_subsingleton] using z.2)
  rw [hcomp, T.borelCalculus_restrict_id]

private lemma realSpectralPVM_diag_compl_Icc_eq_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) (ψ : H) :
    (T.realSpectralPVM hT).diag ψ (Icc (-‖T‖) ‖T‖)ᶜ = 0 := by
  have := hT.isStarNormal
  have hmeas : Measurable (fun z : spectrum ℂ T ↦ (z : ℂ).re) :=
    Complex.continuous_re.measurable.comp measurable_subtype_coe
  rw [T.realSpectralPVM_diag hT ψ, Measure.map_apply hmeas measurableSet_Icc.compl]
  have hempty : ((fun z : spectrum ℂ T ↦ (z : ℂ).re) ⁻¹' (Icc (-‖T‖) ‖T‖)ᶜ) = ∅ := by
    ext z
    simp only [mem_preimage, mem_compl_iff, mem_Icc, mem_empty_iff_false, iff_false, not_not]
    exact abs_le.1 <| (Complex.abs_re_le_norm (z : ℂ)).trans <|
      (spectrum.norm_le_norm_mul_of_mem z.2).trans <| by
        change ‖T‖ * ‖ContinuousLinearMap.id ℂ H‖ ≤ ‖T‖
        simpa using mul_le_mul_of_nonneg_left
          (ContinuousLinearMap.norm_id_le (𝕜 := ℂ) (E := H)) (norm_nonneg T)
  rw [hempty, measure_empty]

private lemma inner_proj_eq_setIntegral_polar_density {d : ℕ}
    (T : L2Op d) (hT : IsSelfAdjoint T) (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (habs : ∀ ψ : L2Lattice d, (T.realSpectralPVM hT).diag ψ ≪ ρ)
    (hsupp : ρ (Icc (-‖T‖) ‖T‖)ᶜ = 0)
    (u v : L2Lattice d) :
    ∃ D : ℝ → ℂ, Measurable D ∧ Integrable D ρ ∧
      (∀ B : Set ℝ, (hB : MeasurableSet B) →
        ⟪u, (T.realSpectralPVM hT).proj B hB v⟫_ℂ = ∫ x in B, D x ∂ρ) ∧
      (∀ᵐ x ∂ρ, ‖D x‖ ≤ Real.sqrt (((T.realSpectralPVM hT).diag u).rnDeriv ρ x).toReal *
        Real.sqrt (((T.realSpectralPVM hT).diag v).rnDeriv ρ x).toReal) ∧
      (∀ B : Set ℝ, (hB : MeasurableSet B) →
        ⟪u, T ((T.realSpectralPVM hT).proj B hB v)⟫_ℂ = ∫ x in B, (x : ℂ) * D x ∂ρ) := by
  let P := T.realSpectralPVM hT
  let p (w : L2Lattice d) : ℝ → ℝ := fun x ↦ ((P.diag w).rnDeriv ρ x).toReal
  have hp_meas (w : L2Lattice d) : Measurable (p w) :=
    (Measure.measurable_rnDeriv (P.diag w) ρ).ennreal_toReal
  have hp_nonneg (w : L2Lattice d) (x : ℝ) : 0 ≤ p w x := ENNReal.toReal_nonneg
  have hp_int (w : L2Lattice d) : Integrable (p w) ρ := by
    refine ⟨(hp_meas w).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall (hp_nonneg w))]
    refine lt_of_le_of_lt (lintegral_mono fun x ↦ ENNReal.ofReal_toReal_le) ?_
    rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ,
      Measure.withDensity_rnDeriv_eq _ _ (habs w)]
    exact measure_lt_top (P.diag w) Set.univ
  have hp_set (w : L2Lattice d) (B : Set ℝ) (hB : MeasurableSet B) :
      ∫ x in B, p w x ∂ρ = ((P.diag w) B).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (hp_nonneg w))
      (hp_meas w).aestronglyMeasurable.restrict]
    congr 1
    have hlt : ∀ᵐ x ∂ρ.restrict B, (P.diag w).rnDeriv ρ x ≠ ⊤ :=
      ae_restrict_of_ae (by
        filter_upwards [Measure.rnDeriv_lt_top (P.diag w) ρ] with x hx using hx.ne)
    rw [lintegral_congr_ae (by
      filter_upwards [hlt] with x hx using ENNReal.ofReal_toReal hx)]
    rw [← withDensity_apply _ hB, Measure.withDensity_rnDeriv_eq _ _ (habs w)]
  let D : ℝ → ℂ := fun x ↦ (1 / 4 : ℂ) *
    (((p (v + u) x : ℂ)) + Complex.I * ((p (v + Complex.I • u) x : ℂ)) -
      ((p (v - u) x : ℂ)) - Complex.I * ((p (v - Complex.I • u) x : ℂ)))
  have hD_meas : Measurable D := by
    refine measurable_const.mul ((((Complex.continuous_ofReal.measurable.comp (hp_meas _)).add
      (measurable_const.mul (Complex.continuous_ofReal.measurable.comp (hp_meas _)))).sub
      (Complex.continuous_ofReal.measurable.comp (hp_meas _))).sub
      (measurable_const.mul (Complex.continuous_ofReal.measurable.comp (hp_meas _))))
  have hD_int : Integrable D ρ :=
    ((((hp_int _).ofReal.add ((hp_int _).ofReal.const_mul Complex.I)).sub
      (hp_int _).ofReal).sub ((hp_int _).ofReal.const_mul Complex.I)).const_mul (1 / 4 : ℂ)
  have hD_set (B : Set ℝ) (hB : MeasurableSet B) :
      ⟪u, P.proj B hB v⟫_ℂ = ∫ x in B, D x ∂ρ := by
    have hpol := ContinuousLinearMap.inner_polarization (P.proj B hB) u v
    rw [P.inner_proj B hB (v + u), P.inner_proj B hB (v + Complex.I • u),
      P.inner_proj B hB (v - u), P.inner_proj B hB (v - Complex.I • u)] at hpol
    have hcomp (w : L2Lattice d) :
        ∫ x in B, (p w x : ℂ) ∂ρ = (((P.diag w) B).toReal : ℂ) := by
      rw [integral_complex_ofReal, hp_set w B hB]
    have h1 : Integrable (fun x ↦ (p (v + u) x : ℂ)) (ρ.restrict B) :=
      (hp_int _).ofReal.integrableOn
    have h2 : Integrable (fun x ↦ Complex.I * (p (v + Complex.I • u) x : ℂ)) (ρ.restrict B) :=
      ((hp_int _).ofReal.const_mul Complex.I).integrableOn
    have h3 : Integrable (fun x ↦ (p (v - u) x : ℂ)) (ρ.restrict B) :=
      (hp_int _).ofReal.integrableOn
    have h4 : Integrable (fun x ↦ Complex.I * (p (v - Complex.I • u) x : ℂ)) (ρ.restrict B) :=
      ((hp_int _).ofReal.const_mul Complex.I).integrableOn
    rw [← hpol]
    dsimp only [D]
    rw [integral_const_mul]
    congr 1
    have hs1 : ∫ x in B,
        ((p (v + u) x : ℂ) + Complex.I * (p (v + Complex.I • u) x : ℂ) -
          (p (v - u) x : ℂ) - Complex.I * (p (v - Complex.I • u) x : ℂ)) ∂ρ =
        (∫ x in B, ((p (v + u) x : ℂ) + Complex.I * (p (v + Complex.I • u) x : ℂ) -
          (p (v - u) x : ℂ)) ∂ρ) -
        ∫ x in B, Complex.I * (p (v - Complex.I • u) x : ℂ) ∂ρ :=
      integral_sub ((h1.add h2).sub h3) h4
    have hs2 : ∫ x in B,
        ((p (v + u) x : ℂ) + Complex.I * (p (v + Complex.I • u) x : ℂ) -
          (p (v - u) x : ℂ)) ∂ρ =
        (∫ x in B, ((p (v + u) x : ℂ) + Complex.I * (p (v + Complex.I • u) x : ℂ)) ∂ρ) -
        ∫ x in B, (p (v - u) x : ℂ) ∂ρ :=
      integral_sub (h1.add h2) h3
    have hs3 : ∫ x in B,
        ((p (v + u) x : ℂ) + Complex.I * (p (v + Complex.I • u) x : ℂ)) ∂ρ =
        (∫ x in B, (p (v + u) x : ℂ) ∂ρ) +
        ∫ x in B, Complex.I * (p (v + Complex.I • u) x : ℂ) ∂ρ :=
      integral_add h1 h2
    rw [hs1, hs2, hs3, integral_const_mul, integral_const_mul, hcomp, hcomp, hcomp, hcomp]
  have hD_withDensity : P.polarizedComplexMeasure u v = ρ.withDensityᵥ D := by
    ext B hB
    rw [P.polarizedComplexMeasure_apply u v B hB, withDensityᵥ_apply hD_int hB, hD_set B hB]
  -- Pointwise Cauchy-Schwarz bound via rational-test quadratic form
  have hcs_ae : ∀ᵐ x ∂ρ, ‖D x‖ ≤ Real.sqrt (p u x) * Real.sqrt (p v x) := by
    have hquad_ae (c : ℂ) : ∀ᵐ x ∂ρ,
        0 ≤ (‖c‖ ^ 2) * p u x + 2 * (star c * D x).re + p v x := by
      have hi1 : Integrable (fun x ↦ (‖c‖ ^ 2) * p u x) ρ := (hp_int u).const_mul _
      have hi2 : Integrable (fun x ↦ 2 * (star c * D x).re) ρ :=
        (Complex.reCLM.integrable_comp (hD_int.const_mul (star c))).const_mul 2
      have hi3 : Integrable (fun x ↦ p v x) ρ := hp_int v
      refine ae_nonneg_of_forall_setIntegral_nonneg ((hi1.add hi2).add hi3) fun B hB _ ↦ ?_
      have hadd1 : ∫ x in B, ((‖c‖ ^ 2) * p u x + 2 * (star c * D x).re + p v x) ∂ρ =
          (∫ x in B, ((‖c‖ ^ 2) * p u x + 2 * (star c * D x).re) ∂ρ) + ∫ x in B, p v x ∂ρ :=
        integral_add (hi1.add hi2).integrableOn hi3.integrableOn
      have hadd2 : ∫ x in B, ((‖c‖ ^ 2) * p u x + 2 * (star c * D x).re) ∂ρ =
          (∫ x in B, (‖c‖ ^ 2) * p u x ∂ρ) + ∫ x in B, 2 * (star c * D x).re ∂ρ :=
        integral_add hi1.integrableOn hi2.integrableOn
      rw [hadd1, hadd2, integral_const_mul, integral_const_mul, hp_set u B hB, hp_set v B hB]
      have hre : ∫ x in B, (star c * D x).re ∂ρ = (star c * ⟪u, P.proj B hB v⟫_ℂ).re := by
        rw [hD_set B hB, ← integral_const_mul]
        exact Complex.reCLM.integral_comp_comm (hD_int.const_mul (star c)).integrableOn
      rw [hre]
      have hnn : 0 ≤ ‖P.proj B hB (c • u + v)‖ ^ 2 := sq_nonneg _
      have hexpand : ‖P.proj B hB (c • u + v)‖ ^ 2 =
          ‖c‖ ^ 2 * ((P.diag u) B).toReal + 2 * (star c * ⟪u, P.proj B hB v⟫_ℂ).re +
            ((P.diag v) B).toReal := by
        rw [← P.norm_sq_proj_apply B hB u, ← P.norm_sq_proj_apply B hB v, map_add, map_smul,
          norm_add_sq (𝕜 := ℂ), norm_smul, mul_pow, inner_smul_left,
          P.inner_proj_eq_inner_proj_proj B hB u v]
        simp only [RCLike.re_to_complex, starRingEnd_apply]
      linarith
    have hall : ∀ᵐ x ∂ρ, ∀ (a b : ℚ),
        0 ≤ (‖((a : ℝ) : ℂ) + ((b : ℝ) : ℂ) * Complex.I‖ ^ 2) * p u x +
          2 * (star (((a : ℝ) : ℂ) + ((b : ℝ) : ℂ) * Complex.I) * D x).re + p v x := by
      rw [ae_all_iff]; intro a; rw [ae_all_iff]; intro b
      exact hquad_ae (((a : ℝ) : ℂ) + ((b : ℝ) : ℂ) * Complex.I)
    filter_upwards [hall] with x hx
    have hcont_c : ∀ c : ℂ, 0 ≤ ‖c‖ ^ 2 * p u x + 2 * (star c * D x).re + p v x := by
      intro c
      have hseq : ∀ n : ℕ, ∃ (a b : ℚ), |((a : ℝ) - c.re)| < 1 / ((n : ℝ) + 1) ∧
          |((b : ℝ) - c.im)| < 1 / ((n : ℝ) + 1) := fun n ↦ by
        obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn
          (show c.re - 1 / ((n : ℝ) + 1) < c.re + 1 / ((n : ℝ) + 1) by
            have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
            linarith)
        obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn
          (show c.im - 1 / ((n : ℝ) + 1) < c.im + 1 / ((n : ℝ) + 1) by
            have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
            linarith)
        exact ⟨a, b, abs_lt.2 ⟨by linarith, by linarith⟩, abs_lt.2 ⟨by linarith, by linarith⟩⟩
      choose a b hab using hseq
      let cn : ℕ → ℂ := fun n ↦ ((a n : ℝ) : ℂ) + ((b n : ℝ) : ℂ) * Complex.I
      have hcn_tend : Tendsto cn atTop (𝓝 c) := by
        rw [Metric.tendsto_atTop]; intro ε hε
        obtain ⟨N, hN⟩ := exists_nat_gt (2 / ε)
        refine ⟨N, fun n hn ↦ ?_⟩
        rw [dist_eq_norm]
        have h1 : 1 / ((n : ℝ) + 1) < ε / 2 := by
          rw [div_lt_div_iff₀ (by positivity) zero_lt_two]
          have hN' : 2 / ε < (n : ℝ) + 1 := by
            have : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
            linarith
          have := (div_lt_iff₀ hε).1 hN'
          linarith
        have hre : |(cn n - c).re| < ε / 2 := by simpa [cn] using (hab n).1.trans h1
        have him : |(cn n - c).im| < ε / 2 := by simpa [cn] using (hab n).2.trans h1
        have hle := Complex.norm_le_abs_re_add_abs_im (cn n - c)
        linarith
      have hf_cont : Continuous (fun z : ℂ ↦ ‖z‖ ^ 2 * p u x + 2 * (star z * D x).re + p v x) :=
        by fun_prop
      exact ge_of_tendsto' (hf_cont.tendsto c |>.comp hcn_tend) fun n ↦ hx (a n) (b n)
    have hpu : 0 ≤ p u x := hp_nonneg u x
    have hpv : 0 ≤ p v x := hp_nonneg v x
    have hre_scaled (r : ℝ) : (star ((r : ℂ) * D x) * D x).re = r * ‖D x‖ ^ 2 := by
      rw [star_mul, Complex.star_def, Complex.conj_ofReal, mul_comm (conj (D x)),
        mul_assoc, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
    by_cases hD0 : D x = 0
    · rw [hD0, norm_zero]; positivity
    · have hDn : 0 < ‖D x‖ := norm_pos_iff.2 hD0
      by_cases hpu0 : p u x = 0
      · have hneg (t : ℝ) : 0 ≤ -2 * t * ‖D x‖ + p v x := by
          let c : ℂ := ((-t / ‖D x‖ : ℝ) : ℂ) * D x
          have h1 := hcont_c c
          rw [hpu0, mul_zero, zero_add, hre_scaled] at h1
          have hcalc : (-t / ‖D x‖) * ‖D x‖ ^ 2 = -t * ‖D x‖ := by field_simp [hDn.ne']
          rw [hcalc] at h1; linarith
        have := hneg ((p v x + 1) / (2 * ‖D x‖))
        have hcalc : -2 * ((p v x + 1) / (2 * ‖D x‖)) * ‖D x‖ + p v x = -1 := by
          field_simp [hDn.ne']; ring
        linarith
      · have hpu_pos : 0 < p u x := lt_of_le_of_ne hpu (Ne.symm hpu0)
        let c : ℂ := ((-1 / p u x : ℝ) : ℂ) * D x
        have h1 := hcont_c c
        have hc_norm : ‖c‖ ^ 2 = ‖D x‖ ^ 2 / p u x ^ 2 := by
          dsimp only [c]
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_neg, abs_one,
            abs_of_pos hpu_pos, mul_pow, div_pow, one_pow, one_div_mul_eq_div]
        rw [hc_norm, hre_scaled] at h1
        have hsq : ‖D x‖ ^ 2 ≤ p u x * p v x := by
          have h2 : ‖D x‖ ^ 2 / p u x ^ 2 * p u x + 2 * (-1 / p u x * ‖D x‖ ^ 2) + p v x =
              p v x - ‖D x‖ ^ 2 / p u x := by field_simp [hpu_pos.ne']; ring
          rw [h2] at h1
          exact (div_le_iff₀ hpu_pos).1 (by linarith) |>.trans_eq (mul_comm _ _)
        calc ‖D x‖ = Real.sqrt (‖D x‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
          _ ≤ Real.sqrt (p u x * p v x) := Real.sqrt_le_sqrt hsq
          _ = Real.sqrt (p u x) * Real.sqrt (p v x) := Real.sqrt_mul hpu _
  refine ⟨D, hD_meas, hD_int, hD_set, hcs_ae, fun B hB ↦ ?_⟩
  obtain ⟨g, hg, hg_eq⟩ := realSpectralPVM_has_cutoff T hT
  have hmul : T ((P.proj B hB) v) =
      P.integral (g * TauCeti.BoundedBorelFunction.indicator B hB 1) v := by
    rw [map_mul, hg, P.integral_indicator hB]; rfl
  rw [hmul, ← P.integral_polarizedComplexMeasure_eq_inner_integral, hD_withDensity,
    VectorMeasure.integral_mul_withDensityᵥ hD_int, ← integral_indicator hB]
  refine integral_congr_ae ?_
  have hae : ∀ᵐ x ∂ρ, x ∈ Icc (-‖T‖) ‖T‖ := by
    rw [ae_iff]; exact hsupp
  filter_upwards [hae] with x hx
  by_cases hxB : x ∈ B
  · simp [hxB, hg_eq x hx]
  · simp [hxB]

private lemma countable_of_orthonormal_separable {E ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [TopologicalSpace.SeparableSpace E]
    {v : ι → E} (hv : Orthonormal ℂ v) : Countable ι := by
  refine Pairwise.countable_of_isOpen_disjoint (s := fun i ↦ Metric.ball (v i) (1 / 2))
    (fun i j hij ↦ Metric.ball_disjoint_ball ?_) (fun _ ↦ Metric.isOpen_ball)
    (fun _ ↦ Metric.nonempty_ball.2 (by positivity))
  have hsq : ‖v i - v j‖ ^ 2 = 2 := by
    rw [norm_sub_sq (𝕜 := ℂ), hv.1 i, hv.1 j, hv.2 hij, map_zero]; ring
  have hnorm : 1 ≤ ‖v i - v j‖ := (sq_le_sq₀ zero_le_one (norm_nonneg _)).1 (by linarith)
  rw [dist_eq_norm]; linarith

private lemma l2_span_deltaBasis_topologicalClosure {d : ℕ} :
    (Submodule.span ℂ (Set.range (deltaBasis (d := d)))).topologicalClosure = ⊤ := by
  rw [eq_top_iff]; intro u _
  have hsum : HasSum (fun k : Fin d → ℤ ↦ u k • deltaBasis k) u :=
    (lp.hasSum_single (E := fun _ : Fin d → ℤ ↦ ℂ) (p := 2) ENNReal.ofNat_ne_top u).congr_fun
      fun k ↦ by ext j; simp [deltaBasis_apply, lp.single_apply, Pi.single_apply]
  exact mem_closure_of_tendsto hsum <| Eventually.of_forall fun s ↦
    Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

/-- **Shnol's theorem for long-range operators on `ℓ²(ℤ^d)`** (Han 2019):
Let `d ≥ 1` and let `H : L2Op d` be a bounded self-adjoint operator with finite `d`-Sobolev norm
`sobolevNorm (d : ℝ) H < ⊤`. If every polynomially bounded generalized eigenfunction `ψ` of `H`
(`IsGeneralizedEigenpair H E ψ`) belongs to `ℓ²(ℤ^d)`, then `H` has pure-point spectrum:
`(H.realSpectralPVM hH).purePointSubspace = ⊤`. -/
theorem shnol_purePoint_of_generalizedEigenpair {d : ℕ} (hd : 1 ≤ d) (H : L2Op d)
    (hH : IsSelfAdjoint H) (hsob : sobolevNorm (d : ℝ) H < ⊤)
    (hgen : ∀ (E : ℝ) (ψ : (Fin d → ℤ) → ℂ),
      IsGeneralizedEigenpair H E ψ → Memℓp ψ 2) :
    (H.realSpectralPVM hH).purePointSubspace = ⊤ := by
  let P := H.realSpectralPVM hH
  -- Weight sequence `w n = (1 + ‖n‖)^{-d}` with `∑' n, w(n)^2 < ∞`
  let w : (Fin d → ℤ) → ℝ := fun n ↦ ((1 + ‖n‖) ^ d)⁻¹
  have hw_pos (n : Fin d → ℤ) : 0 < w n := inv_pos.2 (pow_pos (one_add_norm_pos_local n) d)
  have hw_sq_sum : Summable fun n : Fin d → ℤ ↦ w n ^ 2 := summable_weight_sq hd
  -- Weighted total spectral measure `ρ = ∑' n, ENNReal.ofReal (w n ^ 2) • P.diag (deltaBasis n)`
  let ρ : Measure ℝ := Measure.sum fun n : Fin d → ℤ ↦
    ENNReal.ofReal (w n ^ 2) • P.diag (deltaBasis n)
  have hρ_finite : IsFiniteMeasure ρ := by
    refine ⟨?_⟩
    rw [Measure.sum_apply _ MeasurableSet.univ]
    have hterm (n : Fin d → ℤ) :
        (ENNReal.ofReal (w n ^ 2) • P.diag (deltaBasis n)) Set.univ = ENNReal.ofReal (w n ^ 2) := by
      rw [smul_apply, smul_eq_mul, P.diag_univ, ← ofReal_norm, norm_deltaBasis,
        ENNReal.ofReal_one, one_pow, mul_one]
    simp_rw [hterm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hw_sq_sum]
    exact ENNReal.ofReal_lt_top
  have hρ_supp : ρ (Icc (-‖H‖) ‖H‖)ᶜ = 0 := by
    rw [Measure.sum_apply _ measurableSet_Icc.compl]
    have hterm0 (n : Fin d → ℤ) :
        (ENNReal.ofReal (w n ^ 2) • P.diag (deltaBasis n)) (Icc (-‖H‖) ‖H‖)ᶜ = 0 := by
      rw [smul_apply, smul_eq_mul, realSpectralPVM_diag_compl_Icc_eq_zero H hH, mul_zero]
    simp_rw [hterm0]
    exact tsum_zero
  have hS_cyclic : (Submodule.span ℂ
      {u : L2Lattice d | ∃ (B : Set ℝ) (hB : MeasurableSet B) (v : L2Lattice d),
        v ∈ Set.range (deltaBasis (d := d)) ∧ u = P.proj B hB v}).topologicalClosure = ⊤ := by
    rw [eq_top_iff, ← l2_span_deltaBasis_topologicalClosure (d := d)]
    refine Submodule.topologicalClosure_mono (Submodule.span_mono ?_)
    rintro _ ⟨n, rfl⟩
    exact ⟨Set.univ, MeasurableSet.univ, deltaBasis n, ⟨n, rfl⟩, by simp⟩
  have habs_all (ψ : L2Lattice d) : P.diag ψ ≪ ρ := by
    refine Measure.AbsolutelyContinuous.mk fun B hB hBρ ↦ ?_
    have hproj0 : P.proj B hB = 0 := by
      rw [P.proj_eq_zero_iff_forall_mem_diag_eq_zero hS_cyclic hB]
      rintro _ ⟨n, rfl⟩
      rw [Measure.sum_apply _ hB] at hBρ
      have hterm0 : (ENNReal.ofReal (w n ^ 2) • P.diag (deltaBasis n)) B = 0 :=
        le_antisymm ((le_tsum (fun k ↦ (ENNReal.ofReal (w k ^ 2) •
          P.diag (deltaBasis k)) B) n).trans hBρ.le) zero_le
      rw [smul_apply, smul_eq_mul, mul_eq_zero] at hterm0
      exact hterm0.resolve_left (ENNReal.ofReal_pos.2 (sq_pos_of_pos (hw_pos n))).ne'
    exact (P.proj_eq_zero_iff_forall_diag_apply_eq_zero B hB).1 hproj0 ψ
  -- Polarized Radon-Nikodym densities `D m n` for pairs `(deltaBasis m, deltaBasis n)`
  have hD_ex (m n : Fin d → ℤ) :=
    inner_proj_eq_setIntegral_polar_density H hH ρ habs_all hρ_supp (deltaBasis m) (deltaBasis n)
  choose D hD_meas hD_int hD_set hD_cs hD_H using hD_ex
  let p : (Fin d → ℤ) → ℝ → ℝ := fun n x ↦ ((P.diag (deltaBasis n)).rnDeriv ρ x).toReal
  have hp_meas (n : Fin d → ℤ) : Measurable (p n) :=
    (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have hp_nn (n : Fin d → ℤ) (x : ℝ) : 0 ≤ p n x := ENNReal.toReal_nonneg
  -- Normalization: `∑' n, w(n)^2 * p n x = 1` for `ρ`-a.e. `x`, hence `w(n)^2 * p n x ≤ 1`
  have htrace_ae : ∀ᵐ x ∂ρ, (∑' n : Fin d → ℤ, ENNReal.ofReal (w n ^ 2) *
      (P.diag (deltaBasis n)).rnDeriv ρ x) = 1 := by
    have hle_eq (B : Set ℝ) (hB : MeasurableSet B) :
        ∫⁻ x in B, (∑' n : Fin d → ℤ, ENNReal.ofReal (w n ^ 2) *
          (P.diag (deltaBasis n)).rnDeriv ρ x) ∂ρ = ρ B := by
      rw [lintegral_tsum fun n ↦ ((Measure.measurable_rnDeriv _ _).const_mul _).aemeasurable]
      rw [Measure.sum_apply _ hB]
      refine tsum_congr fun n ↦ ?_
      rw [lintegral_const_mul _ (Measure.measurable_rnDeriv _ _), ← withDensity_apply _ hB,
        Measure.withDensity_rnDeriv_eq _ _ (habs_all (deltaBasis n)),
        smul_apply, smul_eq_mul]
    have hwd : ρ.withDensity (fun x ↦ ∑' n : Fin d → ℤ, ENNReal.ofReal (w n ^ 2) *
        (P.diag (deltaBasis n)).rnDeriv ρ x) = ρ := by
      ext B hB; rw [withDensity_apply _ hB]; exact hle_eq B hB
    have hmeas_sum : Measurable (fun x ↦ ∑' n : Fin d → ℤ, ENNReal.ofReal (w n ^ 2) *
        (P.diag (deltaBasis n)).rnDeriv ρ x) :=
      Measurable.tsum fun n ↦
        (Measure.measurable_rnDeriv (P.diag (deltaBasis n)) ρ).const_mul (ENNReal.ofReal (w n ^ 2))
    have h1 := Measure.rnDeriv_withDensity ρ hmeas_sum
    rw [hwd] at h1
    filter_upwards [h1, Measure.rnDeriv_self ρ] with x hx1 hx2
    rw [← hx1, hx2]
  have hp_bound_ae : ∀ᵐ x ∂ρ, ∀ n : Fin d → ℤ, p n x ≤ (w n ^ 2)⁻¹ := by
    filter_upwards [htrace_ae] with x hx n
    have hle1 : ENNReal.ofReal (w n ^ 2) * (P.diag (deltaBasis n)).rnDeriv ρ x ≤ 1 := by
      rw [← hx]
      exact le_tsum (fun k ↦ ENNReal.ofReal (w k ^ 2) * (P.diag (deltaBasis k)).rnDeriv ρ x) n
    have hne_top : (P.diag (deltaBasis n)).rnDeriv ρ x ≠ ⊤ := by
      intro htop
      rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 (sq_pos_of_pos (hw_pos n))).ne'] at hle1
      exact absurd (top_le_iff.1 hle1) ENNReal.one_ne_top
    have hreal := ENNReal.toReal_mono ENNReal.one_ne_top hle1
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _), ENNReal.toReal_one] at hreal
    change (w n ^ 2) * p n x ≤ 1 at hreal
    change p n x ≤ (w n ^ 2)⁻¹
    exact (le_mul_inv_iff₀' (sq_pos_of_pos (hw_pos n))).2
      (by simpa [mul_one] using hreal) |>.trans_eq (one_mul _)
  have hp_diag_eq_ae (n : Fin d → ℤ) : ∀ᵐ x ∂ρ, D n n x = (p n x : ℂ) := by
    have hp_int_n : Integrable (fun x ↦ (p n x : ℂ)) ρ := by
      have hreal : Integrable (p n) ρ := by
        refine ⟨(hp_meas n).aestronglyMeasurable, ?_⟩
        rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall (hp_nn n))]
        refine lt_of_le_of_lt (lintegral_mono fun x ↦ ENNReal.ofReal_toReal_le) ?_
        rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ,
          Measure.withDensity_rnDeriv_eq _ _ (habs_all (deltaBasis n))]
        exact measure_lt_top _ _
      exact hreal.ofReal
    refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ (hD_int n n) hp_int_n fun B hB _ ↦ ?_
    rw [← hD_set n n B hB, P.inner_proj B hB (deltaBasis n), integral_complex_ofReal]
    congr 1
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (hp_nn n))
      (hp_meas n).aestronglyMeasurable.restrict]
    congr 1
    have hlt : ∀ᵐ x ∂ρ.restrict B, (P.diag (deltaBasis n)).rnDeriv ρ x ≠ ⊤ :=
      ae_restrict_of_ae (by
        filter_upwards [Measure.rnDeriv_lt_top (P.diag (deltaBasis n)) ρ] with x hx using hx.ne)
    rw [lintegral_congr_ae (by
      filter_upwards [hlt] with x hx using ENNReal.ofReal_toReal hx),
      ← withDensity_apply _ hB, Measure.withDensity_rnDeriv_eq _ _ (habs_all (deltaBasis n))]
  have hp_exists_pos_ae : ∀ᵐ x ∂ρ, ∃ n₀ : Fin d → ℤ, 0 < p n₀ x := by
    filter_upwards [htrace_ae, hp_bound_ae] with x hx hbd
    by_contra hno
    push Not at hno
    have hzero (n : Fin d → ℤ) : (P.diag (deltaBasis n)).rnDeriv ρ x = 0 := by
      have hle0 : p n x = 0 := le_antisymm (hno n) (hp_nn n x)
      have hne_top : (P.diag (deltaBasis n)).rnDeriv ρ x ≠ ⊤ := by
        have hle1 : ENNReal.ofReal (w n ^ 2) * (P.diag (deltaBasis n)).rnDeriv ρ x ≤ 1 := by
          rw [← hx]
          exact le_tsum (fun k ↦ ENNReal.ofReal (w k ^ 2) * (P.diag (deltaBasis k)).rnDeriv ρ x) n
        intro htop
        rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 (sq_pos_of_pos (hw_pos n))).ne'] at hle1
        exact absurd (top_le_iff.1 hle1) ENNReal.one_ne_top
      exact (ENNReal.toReal_eq_zero_iff _).1 hle0 |>.resolve_right hne_top
    simp [hzero] at hx
  -- Eigenvalue equation for every `(m, n₀)`: `∑' k, H(m, k) * D k n₀ x = x * D m n₀ x` a.e.
  have hD_cs_all : ∀ᵐ x ∂ρ, ∀ m n : Fin d → ℤ,
      ‖D m n x‖ ≤ Real.sqrt (p m x) * Real.sqrt (p n x) := by
    rw [ae_all_iff]; intro m; rw [ae_all_iff]; intro n; exact hD_cs m n
  have hD_poly_ae : ∀ᵐ x ∂ρ, ∀ m n : Fin d → ℤ,
      ‖D m n x‖ ≤ (1 + ‖m‖) ^ d * (1 + ‖n‖) ^ d := by
    filter_upwards [hD_cs_all, hp_bound_ae] with x hcs hbd m n
    have hsqrt (k : Fin d → ℤ) : Real.sqrt (p k x) ≤ (1 + ‖k‖) ^ d := by
      have h1 : Real.sqrt (p k x) ≤ Real.sqrt ((w k ^ 2)⁻¹) := Real.sqrt_le_sqrt (hbd k)
      have h2 : Real.sqrt ((w k ^ 2)⁻¹) = (1 + ‖k‖) ^ d := by
        dsimp only [w]
        rw [inv_pow, inv_inv, Real.sqrt_sq (pow_nonneg (one_add_norm_pos_local k).le d)]
      exact h1.trans_eq h2
    exact (hcs m n).trans (mul_le_mul (hsqrt m) (hsqrt n) (Real.sqrt_nonneg _) (by positivity))
  have heigen_ae (m n₀ : Fin d → ℤ) : ∀ᵐ x ∂ρ,
      (∑' k : Fin d → ℤ, opEntry H m k * D k n₀ x) = (x : ℂ) * D m n₀ x := by
    have hnorm_dom (k : Fin d → ℤ) :
        ∀ᵐ x ∂ρ, ‖opEntry H m k * D k n₀ x‖ ≤
          ‖opEntry H m k‖ * ((1 + ‖k‖) ^ d * (1 + ‖n₀‖) ^ d) := by
      filter_upwards [hD_poly_ae] with x hx
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hx k n₀) (norm_nonneg _)
    have hbound_sum : Summable fun k : Fin d → ℤ ↦
        ‖opEntry H m k‖ * ((1 + ‖k‖) ^ d * (1 + ‖n₀‖) ^ d) :=
      ((summable_opEntry_mul_poly hsob m).mul_right ((1 + ‖n₀‖) ^ d)).congr fun k ↦ by ring
    have htsum_int : Integrable (fun x ↦ ∑' k : Fin d → ℤ, opEntry H m k * D k n₀ x) ρ := by
      have hmeas_sum :
          AEStronglyMeasurable (fun x ↦ ∑' k : Fin d → ℤ, opEntry H m k * D k n₀ x) ρ :=
        AEStronglyMeasurable.tsum fun k ↦ ((hD_meas k n₀).const_mul _).aestronglyMeasurable
      refine ⟨hmeas_sum, ?_⟩
      let C : ℝ := ∑' k : Fin d → ℤ, ‖opEntry H m k‖ * ((1 + ‖k‖) ^ d * (1 + ‖n₀‖) ^ d)
      refine (hasFiniteIntegral_const (μ := ρ) C).mono' ?_
      filter_upwards [hD_poly_ae] with x hx
      have hsum_k : Summable fun k : Fin d → ℤ ↦ ‖opEntry H m k * D k n₀ x‖ :=
        Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
          (fun k ↦ by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hx k n₀) (norm_nonneg _))
          hbound_sum
      calc ‖∑' k : Fin d → ℤ, opEntry H m k * D k n₀ x‖
          ≤ ∑' k : Fin d → ℤ, ‖opEntry H m k * D k n₀ x‖ := norm_tsum_le_tsum_norm hsum_k
        _ ≤ C := hsum_k.tsum_le_tsum
            (fun k ↦ by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hx k n₀) (norm_nonneg _))
            hbound_sum
    have hrhs_int : Integrable (fun x : ℝ ↦ (x : ℂ) * D m n₀ x) ρ := by
      refine Integrable.mono' ((hD_int m n₀).norm.const_mul ‖H‖)
        ((Complex.continuous_ofReal.measurable.mul (hD_meas m n₀)).aestronglyMeasurable) ?_
      have hae : ∀ᵐ x : ℝ ∂ρ, x ∈ Icc (-‖H‖) ‖H‖ := by rw [ae_iff]; exact hρ_supp
      filter_upwards [hae] with x hx
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (abs_le.2 hx) (norm_nonneg _)
    refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ htsum_int hrhs_int fun B hB _ ↦ ?_
    have hF_int (k : Fin d → ℤ) : Integrable (fun x ↦ opEntry H m k * D k n₀ x) (ρ.restrict B) :=
      ((hD_int k n₀).const_mul _).integrableOn
    have hF_norm_sum : Summable fun k : Fin d → ℤ ↦
        ∫ x in B, ‖opEntry H m k * D k n₀ x‖ ∂ρ := by
      refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
        (fun k ↦ ?_) (hbound_sum.mul_right (ρ.real B))
      calc ∫ x in B, ‖opEntry H m k * D k n₀ x‖ ∂ρ
          ≤ ∫ _ in B, (‖opEntry H m k‖ * ((1 + ‖k‖) ^ d * (1 + ‖n₀‖) ^ d)) ∂ρ :=
            integral_mono_ae (hF_int k).norm (integrable_const _)
              (ae_restrict_of_ae (hnorm_dom k))
        _ = ‖opEntry H m k‖ * ((1 + ‖k‖) ^ d * (1 + ‖n₀‖) ^ d) * ρ.real B := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
    rw [← integral_tsum_of_summable_integral_norm hF_int hF_norm_sum]
    have hterm (k : Fin d → ℤ) :
        ∫ x in B, opEntry H m k * D k n₀ x ∂ρ =
          opEntry H m k * (P.proj B hB (deltaBasis n₀) k) := by
      rw [integral_const_mul, ← hD_set k n₀ B hB, inner_deltaBasis_left]
    simp_rw [hterm]
    rw [← apply_eq_tsum_opEntry H (P.proj B hB (deltaBasis n₀)) m, ← inner_deltaBasis_left,
      hD_H m n₀ B hB]
  -- Combine all countable a.e. properties to build generalized eigenpairs for ρ-a.e. E
  have hgood_ae : ∀ᵐ E ∂ρ,
      (∃ n₀ : Fin d → ℤ, 0 < p n₀ E) ∧
      (∀ n : Fin d → ℤ, p n E ≤ (w n ^ 2)⁻¹) ∧
      (∀ n : Fin d → ℤ, D n n E = (p n E : ℂ)) ∧
      (∀ m n : Fin d → ℤ, ‖D m n E‖ ≤ Real.sqrt (p m E) * Real.sqrt (p n E)) ∧
      (∀ m n₀ : Fin d → ℤ,
        (∑' k : Fin d → ℤ, opEntry H m k * D k n₀ E) = (E : ℂ) * D m n₀ E) := by
    refine hp_exists_pos_ae.and (hp_bound_ae.and ((ae_all_iff.2 hp_diag_eq_ae).and
      (hD_cs_all.and (ae_all_iff.2 fun m ↦ ae_all_iff.2 fun n₀ ↦ heigen_ae m n₀))))
  -- For every good E, construct a generalized eigenpair, hence an L2 eigenvector, hence E is an
  -- eigenvalue of H; the set of eigenvalues of H on separable `L2Lattice d` is countable!
  let Ev : Set ℝ := {E : ℝ | ∃ ψ : L2Lattice d, ψ ≠ 0 ∧ H ψ = (E : ℂ) • ψ}
  have hEv_ae : ∀ᵐ E ∂ρ, E ∈ Ev := by
    filter_upwards [hgood_ae] with E ⟨⟨n₀, hn₀_pos⟩, hbd, hdiag, hcs, heq⟩
    let s₀ : ℝ := Real.sqrt (p n₀ E)
    have hs₀_pos : 0 < s₀ := Real.sqrt_pos.2 hn₀_pos
    let ψ : (Fin d → ℤ) → ℂ := fun m ↦ D m n₀ E / (s₀ : ℂ)
    have hψ_bound (m : Fin d → ℤ) : ‖ψ m‖ ≤ (1 + ‖m‖) ^ d := by
      dsimp only [ψ]
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs₀_pos,
        div_le_iff₀ hs₀_pos]
      have hsqrt_m : Real.sqrt (p m E) ≤ (1 + ‖m‖) ^ d := by
        have h1 := Real.sqrt_le_sqrt (hbd m)
        have h2 : Real.sqrt ((w m ^ 2)⁻¹) = (1 + ‖m‖) ^ d := by
          dsimp only [w]
          rw [inv_pow, inv_inv, Real.sqrt_sq (pow_nonneg (one_add_norm_pos_local m).le d)]
        exact h1.trans_eq h2
      exact (hcs m n₀).trans (mul_le_mul_of_nonneg_right hsqrt_m hs₀_pos.le)
    have hψ_ne : ψ ≠ 0 := by
      intro h0
      have hn₀ : ψ n₀ = 0 := congrFun h0 n₀
      dsimp only [ψ] at hn₀
      rw [hdiag n₀, div_eq_zero_iff, Complex.ofReal_eq_zero, Complex.ofReal_eq_zero] at hn₀
      rcases hn₀ with h1 | h2
      · exact hn₀_pos.ne' h1
      · exact hs₀_pos.ne' h2
    have hψ_eq (m : Fin d → ℤ) :
        Summable (fun k ↦ opEntry H m k * ψ k) ∧ (∑' k, opEntry H m k * ψ k) = (E : ℂ) * ψ m := by
      have hsum : Summable (fun k ↦ opEntry H m k * ψ k) :=
        Summable.of_norm_bounded (summable_opEntry_mul_poly hsob m) fun k ↦ by
          rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hψ_bound k) (norm_nonneg _)
      refine ⟨hsum, ?_⟩
      have hrew : (fun k ↦ opEntry H m k * ψ k) = fun k ↦ (opEntry H m k * D k n₀ E) / (s₀ : ℂ) :=
        funext fun k ↦ by dsimp only [ψ]; ring
      rw [hrew, tsum_div_const, heq m n₀]
      dsimp only [ψ]; ring
    have hmem : Memℓp ψ 2 := hgen E ψ ⟨hψ_ne, hψ_bound, hψ_eq⟩
    refine ⟨⟨ψ, hmem⟩, fun h0 ↦ hψ_ne (by ext m; exact congrFun (congrArg Subtype.val h0) m), ?_⟩
    ext m
    rw [apply_eq_tsum_opEntry]
    exact (hψ_eq m).2
  -- Show `Ev` is countable: eigenvectors for distinct eigenvalues of self-adjoint `H` are
  -- orthogonal in the separable Hilbert space `L2Lattice d`.
  have hEv_countable : Ev.Countable := by
    choose v hv_ne hv_eig using fun E : Ev ↦ E.2
    let u : Ev → L2Lattice d := fun E ↦ (‖v E‖⁻¹ : ℂ) • v E
    have hu_orth : Orthonormal ℂ u := by
      classical
      rw [orthonormal_iff_ite]
      intro E₁ E₂
      by_cases hE : E₁ = E₂
      · subst hE
        have hnorm : ‖v E₁‖ ≠ 0 := norm_ne_zero_iff.2 (hv_ne E₁)
        rw [ite_eq_left rfl, inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K]
        simp only [map_inv₀, Complex.conj_ofReal]
        have hc : ((‖v E₁‖ : ℂ)) ≠ 0 := Complex.ofReal_ne_zero.2 hnorm
        change (‖v E₁‖ : ℂ)⁻¹ * ((‖v E₁‖ : ℂ)⁻¹ * (‖v E₁‖ : ℂ) ^ 2) = 1
        field_simp [hc]
      · rw [ite_eq_right hE]
        have hval_ne : (E₁ : ℝ) ≠ (E₂ : ℝ) := fun h ↦ hE (Subtype.ext h)
        have hsym : ⟪H (v E₁), v E₂⟫_ℂ = ⟪v E₁, H (v E₂)⟫_ℂ := hH.isSymmetric (v E₁) (v E₂)
        rw [hv_eig E₁, hv_eig E₂, inner_smul_left, inner_smul_right] at hsym
        simp only [Complex.conj_ofReal] at hsym
        have hzero : ((E₁ : ℝ) - (E₂ : ℝ) : ℂ) * ⟪v E₁, v E₂⟫_ℂ = 0 := by
          linear_combination hsym
        have hsub_ne : ((E₁ : ℝ) - (E₂ : ℝ) : ℂ) ≠ 0 := by
          rw [← Complex.ofReal_sub, Complex.ofReal_ne_zero]; exact sub_ne_zero.2 hval_ne
        have hinner0 : ⟪v E₁, v E₂⟫_ℂ = 0 := (mul_eq_zero.1 hzero).resolve_left hsub_ne
        simp [u, inner_smul_left, inner_smul_right, hinner0]
    have : TopologicalSpace.SeparableSpace (L2Lattice d) := lp.separableSpace ENNReal.ofNat_ne_top
    have hcount_type : Countable Ev := countable_of_orthonormal_separable hu_orth
    exact Set.countable_coe_iff.1 hcount_type
  -- Since `ρ Evᶜ = 0` and `Ev` is countable, `P.diag ψ` is supported on the countable set `Ev`.
  have hρ_compl_Ev : ρ Evᶜ = 0 := by rwa [ae_iff] at hEv_ae
  rw [eq_top_iff]; intro ψ _
  rw [TauCeti.ProjValMeasure.mem_purePointSubspace_iff]
  have hdiag_compl : P.diag ψ Evᶜ = 0 := habs_all ψ hρ_compl_Ev
  have hsub : (Measure.positiveSingletons (P.diag ψ))ᶜ ⊆
      Evᶜ ∪ (Ev \ Measure.positiveSingletons (P.diag ψ)) := by
    intro x hx; by_cases hxE : x ∈ Ev
    · exact Or.inr ⟨hxE, hx⟩
    · exact Or.inl hxE
  refine measure_mono_null hsub (measure_union_null hdiag_compl ?_)
  have hsc : (Ev \ Measure.positiveSingletons (P.diag ψ)).Countable :=
    hEv_countable.mono Set.sdiff_subset
  have : Countable ↥(Ev \ Measure.positiveSingletons (P.diag ψ)) := hsc.to_subtype
  have hcov : Ev \ Measure.positiveSingletons (P.diag ψ) =
      ⋃ x : ↥(Ev \ Measure.positiveSingletons (P.diag ψ)), ({(x : ℝ)} : Set ℝ) := by ext; simp
  rw [hcov]
  refine measure_iUnion_null fun x ↦ ?_
  have hxnot : (x : ℝ) ∉ Measure.positiveSingletons (P.diag ψ) := x.2.2
  rw [Measure.mem_positiveSingletons_iff, not_not] at hxnot
  exact hxnot

end Shnol

/-! ### 2. Complete Orthonormal Eigenbasis and Schrödinger Evolution Expansion -/

section Eigenbasis

private lemma separableSpace_l2Lattice (d : ℕ) :
    TopologicalSpace.SeparableSpace (L2Lattice d) :=
  lp.separableSpace ENNReal.ofNat_ne_top

/-- Existence of a `(Fin d → ℤ)`-indexed orthonormal Hilbert basis of eigenvectors for any bounded
self-adjoint operator `H : L2Op d` (`d ≥ 1`) with pure-point spectrum
`(H.realSpectralPVM hH).purePointSubspace = ⊤`. -/
theorem exists_orthonormalBasis_eigenvectors_of_purePoint {d : ℕ} (hd : 1 ≤ d) (H : L2Op d)
    (hH : IsSelfAdjoint H) (hpp : (H.realSpectralPVM hH).purePointSubspace = ⊤) :
    ∃ (φ : HilbertBasis (Fin d → ℤ) ℂ (L2Lattice d)) (E : (Fin d → ℤ) → ℝ),
      ∀ q, H (φ q) = (E q : ℂ) • φ q := by
  have : TopologicalSpace.SeparableSpace (L2Lattice d) := separableSpace_l2Lattice d
  let eig (μ : ℝ) : Submodule ℂ (L2Lattice d) :=
    (H - (μ : ℂ) • ContinuousLinearMap.id ℂ (L2Lattice d)).ker
  have (μ : ℝ) : CompleteSpace (eig μ) :=
    ((H - (μ : ℂ) • ContinuousLinearMap.id ℂ (L2Lattice d)).isClosed_ker).completeSpace_coe
  have hbasis_ex (μ : ℝ) := exists_hilbertBasis ℂ (eig μ)
  choose S b hb_coe using hbasis_ex
  -- Collect all eigenbasis vectors across all real eigenvalues `μ : ℝ`
  let ι : Type := Σ μ : ℝ, S μ
  let v : ι → L2Lattice d := fun p ↦ ((b p.1 p.2 : eig p.1) : L2Lattice d)
  have hv_eig (p : ι) : H (v p) = (p.1 : ℂ) • v p := by
    have hmem : (b p.1 p.2 : L2Lattice d) ∈ eig p.1 := (b p.1 p.2).2
    rw [LinearMap.mem_ker] at hmem
    have hsub : (H - (p.1 : ℂ) • ContinuousLinearMap.id ℂ (L2Lattice d)) (v p) = 0 := hmem
    rw [sub_apply, smul_apply, ContinuousLinearMap.id_apply, sub_eq_zero] at hsub
    exact hsub
  have hv_orth : Orthonormal ℂ v := by
    classical
    rw [orthonormal_iff_ite]; intro p₁ p₂
    by_cases hμ : p₁.1 = p₂.1
    · rcases p₁ with ⟨μ₁, x₁⟩; rcases p₂ with ⟨μ₂, x₂⟩; dsimp only at hμ; subst hμ
      have hinner : ⟪v ⟨μ₁, x₁⟩, v ⟨μ₁, x₂⟩⟫_ℂ = ⟪b μ₁ x₁, b μ₁ x₂⟫_ℂ := rfl
      rw [hinner, orthonormal_iff_ite.1 (b μ₁).orthonormal x₁ x₂]
      by_cases hx : x₁ = x₂
      · subst hx; simp
      · have hne : (⟨μ₁, x₁⟩ : ι) ≠ ⟨μ₁, x₂⟩ := fun h ↦ hx (by simpa using h)
        simp [hx, hne]
    · have hne : p₁ ≠ p₂ := fun h ↦ hμ (congrArg Sigma.fst h)
      rw [ite_eq_right hne]
      have hsym : ⟪H (v p₁), v p₂⟫_ℂ = ⟪v p₁, H (v p₂)⟫_ℂ := hH.isSymmetric (v p₁) (v p₂)
      rw [hv_eig p₁, hv_eig p₂, inner_smul_left, inner_smul_right] at hsym
      simp only [Complex.conj_ofReal] at hsym
      have hzero : ((p₁.1 : ℝ) - (p₂.1 : ℝ) : ℂ) * ⟪v p₁, v p₂⟫_ℂ = 0 := by
        linear_combination hsym
      have hsub_ne : ((p₁.1 : ℝ) - (p₂.1 : ℝ) : ℂ) ≠ 0 := by
        rw [← Complex.ofReal_sub, Complex.ofReal_ne_zero]; exact sub_ne_zero.2 hμ
      exact (mul_eq_zero.1 hzero).resolve_left hsub_ne
  have hv_top : ⊤ ≤ (Submodule.span ℂ (Set.range v)).topologicalClosure := by
    rw [← hpp, H.purePointSubspace_realSpectralPVM hH]
    refine Submodule.topologicalClosure_minimal _ (iSup_le fun μ x hx ↦ ?_)
      (Submodule.isClosed_topologicalClosure _)
    have hsum : HasSum (fun i : S μ ↦ (b μ).repr ⟨x, hx⟩ i • (b μ i : L2Lattice d)) x :=
      ((b μ).hasSum_repr ⟨x, hx⟩).map (eig μ).subtype.toAddMonoidHom continuous_subtype_val
    exact mem_closure_of_tendsto hsum <| Eventually.of_forall fun F ↦
      Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨μ, i⟩, rfl⟩)
  let B : HilbertBasis ι ℂ (L2Lattice d) := HilbertBasis.mk hv_orth hv_top
  have : Countable ι := countable_of_orthonormal_separable hv_orth
  have : Infinite (Fin d → ℤ) := by
    let i₀ : Fin d := ⟨0, hd⟩
    exact Infinite.of_injective (fun z : ℤ ↦ Pi.single i₀ z) fun a b hab ↦ by
      simpa [Pi.single_eq_same] using congrFun hab i₀
  have : Infinite ι := by
    by_contra hfin
    rw [not_infinite_iff_finite] at hfin
    have : Fintype ι := Fintype.ofFinite ι
    have : FiniteDimensional ℂ (L2Lattice d) :=
      Module.Finite.of_basis B.toOrthonormalBasis.toBasis
    have hlin : LinearIndependent ℂ (deltaBasis (d := d)) := by
      have hon : Orthonormal ℂ (deltaBasis (d := d)) := by
        rw [orthonormal_iff_ite]; intro m n
        rw [inner_deltaBasis_left, deltaBasis_apply, eq_comm]
      exact hon.linearIndependent
    have : Finite (Fin d → ℤ) := hlin.finite
    exact not_finite (Fin d → ℤ)
  obtain ⟨e⟩ : Nonempty ((Fin d → ℤ) ≃ ι) := nonempty_equiv_of_countable
  have hv_orth' : Orthonormal ℂ (v ∘ e) := hv_orth.comp e e.injective
  have hv_top' : ⊤ ≤ (Submodule.span ℂ (Set.range (v ∘ e))).topologicalClosure := by
    rw [Set.range_comp, e.surjective.range_eq, Set.image_univ]
    exact hv_top
  refine ⟨HilbertBasis.mk hv_orth' hv_top', fun q ↦ (e q).1, fun q ↦ ?_⟩
  rw [HilbertBasis.coe_mk]
  exact hv_eig (e q)

/-- Parseval completeness for any `(Fin d → ℤ)`-indexed Hilbert basis of `ℓ²(ℤ^d; ℂ)`:
`∑' q, ‖φ q x‖ ^ 2 = 1` for every site `x : Fin d → ℤ`. -/
theorem tsum_norm_sq_eigenvectors_eq_one {d : ℕ}
    (φ : HilbertBasis (Fin d → ℤ) ℂ (L2Lattice d)) (x : Fin d → ℤ) :
    (∑' q : Fin d → ℤ, ‖φ q x‖ ^ 2) = 1 := by
  have h := φ.tsum_norm_sq_inner (deltaBasis x)
  rw [norm_deltaBasis, one_pow] at h
  refine (tsum_congr fun q ↦ ?_).trans h
  rw [← inner_conj_symm, inner_deltaBasis_left, RCLike.norm_conj]

/-- Schrödinger evolution matrix-element expansion in an eigenbasis:
for `H : L2Op d` self-adjoint and a Hilbert basis `φ` of eigenvectors `H (φ q) = E q • φ q`,
`⟪H.schrodingerGroup hH (-t) (deltaBasis x), deltaBasis y⟫_ℂ` equals
`∑' q, Complex.exp (-Complex.I * (t : ℂ) * (E q : ℂ)) * φ q x * star (φ q y)`. -/
theorem inner_schrodingerGroup_eq_tsum {d : ℕ} (H : L2Op d) (hH : IsSelfAdjoint H)
    (φ : HilbertBasis (Fin d → ℤ) ℂ (L2Lattice d)) (E : (Fin d → ℤ) → ℝ)
    (heig : ∀ q, H (φ q) = (E q : ℂ) • φ q) (t : ℝ) (x y : Fin d → ℤ) :
    ⟪H.schrodingerGroup hH (-t) (deltaBasis x), deltaBasis y⟫_ℂ =
      ∑' q : Fin d → ℤ,
        Complex.exp (-Complex.I * (t : ℂ) * (E q : ℂ)) * φ q x * star (φ q y) := by
  have hparseval := φ.hasSum_inner_mul_inner (H.schrodingerGroup hH (-t) (deltaBasis x))
    (deltaBasis y)
  rw [← hparseval.tsum_eq]
  refine tsum_congr fun q ↦ ?_
  have h1 : ⟪H.schrodingerGroup hH (-t) (deltaBasis x), φ q⟫_ℂ =
      Complex.exp (-Complex.I * (t : ℂ) * (E q : ℂ)) * φ q x := by
    rw [← ContinuousLinearMap.adjoint_inner_right, H.adjoint_schrodingerGroup hH (-t), neg_neg]
    have hmem : φ q ∈ (H - (E q : ℂ) • ContinuousLinearMap.id ℂ (L2Lattice d)).ker := by
      rw [LinearMap.mem_ker]
      change (H - (E q : ℂ) • ContinuousLinearMap.id ℂ (L2Lattice d)) (φ q) = 0
      rw [sub_apply, smul_apply, ContinuousLinearMap.id_apply, heig q, sub_self]
    rw [H.schrodingerGroup_apply_of_mem_ker hH hmem t, inner_smul_right, inner_deltaBasis_left]
  have h2 : ⟪φ q, deltaBasis y⟫_ℂ = star (φ q y) := by
    rw [← inner_conj_symm, inner_deltaBasis_left, RCLike.star_def]
  rw [h1, h2, mul_assoc]

/-- Absolute upper bound on Schrödinger matrix elements from the eigenbasis expansion:
`‖⟪H.schrodingerGroup hH (-t) (deltaBasis 0), deltaBasis n⟫_ℂ‖ ≤ ∑' q, ‖φ q 0‖ * ‖φ q n‖`. -/
theorem norm_inner_schrodingerGroup_le_tsum {d : ℕ} (H : L2Op d) (hH : IsSelfAdjoint H)
    (φ : HilbertBasis (Fin d → ℤ) ℂ (L2Lattice d)) (E : (Fin d → ℤ) → ℝ)
    (heig : ∀ q, H (φ q) = (E q : ℂ) • φ q) (t : ℝ) (x y : Fin d → ℤ) :
    ‖⟪H.schrodingerGroup hH (-t) (deltaBasis x), deltaBasis y⟫_ℂ‖ ≤
      ∑' q : Fin d → ℤ, ‖φ q x‖ * ‖φ q y‖ := by
  rw [inner_schrodingerGroup_eq_tsum H hH φ E heig t x y]
  have hx_sum : Summable fun q : Fin d → ℤ ↦ ‖φ q x‖ ^ 2 := by
    refine (φ.summable_norm_sq_inner (deltaBasis x)).congr fun q ↦ ?_
    rw [← inner_conj_symm, inner_deltaBasis_left, RCLike.norm_conj]
  have hy_sum : Summable fun q : Fin d → ℤ ↦ ‖φ q y‖ ^ 2 := by
    refine (φ.summable_norm_sq_inner (deltaBasis y)).congr fun q ↦ ?_
    rw [← inner_conj_symm, inner_deltaBasis_left, RCLike.norm_conj]
  have hprod_sum : Summable fun q : Fin d → ℤ ↦ ‖φ q x‖ * ‖φ q y‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity)
      (fun q ↦ by nlinarith [sq_nonneg (‖φ q x‖ - ‖φ q y‖)])
      ((hx_sum.add hy_sum).mul_left (1 / 2 : ℝ))
  have hterm_norm (q : Fin d → ℤ) :
      ‖Complex.exp (-Complex.I * (t : ℂ) * (E q : ℂ)) * φ q x * star (φ q y)‖ =
        ‖φ q x‖ * ‖φ q y‖ := by
    rw [norm_mul, norm_mul, norm_star]
    have hexp : ‖Complex.exp (-Complex.I * (t : ℂ) * (E q : ℂ))‖ = 1 := by
      have : -Complex.I * (t : ℂ) * (E q : ℂ) = ((-(t * E q) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    rw [hexp, one_mul]
  have hsum_norm : Summable fun q : Fin d → ℤ ↦
      ‖Complex.exp (-Complex.I * (t : ℂ) * (E q : ℂ)) * φ q x * star (φ q y)‖ :=
    hprod_sum.congr fun q ↦ (hterm_norm q).symm
  exact (norm_tsum_le_tsum_norm hsum_norm).trans_eq (tsum_congr hterm_norm)

end Eigenbasis

/-! ### 3. Uniform Weyl Equidistribution Upper Bound on `Λ_N` -/

section UniformWeyl

/-- Finite integer box `Λ_N = {k : Fin d → ℤ | ∀ i, |k i| ≤ N}` as a `Finset`. -/
def latticeBoxFinset {d : ℕ} (N : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(N : ℤ)) (N : ℤ)

theorem latticeBoxFinset_def {d : ℕ} (N : ℕ) :
    latticeBoxFinset (d := d) N =
      Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(N : ℤ)) (N : ℤ) := by rfl

@[grind =] theorem mem_latticeBoxFinset {d : ℕ} {N : ℕ} {k : Fin d → ℤ} :
    k ∈ latticeBoxFinset N ↔ ∀ i : Fin d, -(N : ℤ) ≤ k i ∧ k i ≤ (N : ℤ) := by
  simp [latticeBoxFinset_def]

theorem card_latticeBoxFinset {d : ℕ} (N : ℕ) :
    (latticeBoxFinset (d := d) N).card = (2 * N + 1) ^ d := by
  rw [latticeBoxFinset_def, Fintype.card_piFinset]
  simp only [Int.card_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1; omega

private lemma geom_sum_exp_bound {β : ℝ} (hβ : Irrational β) {m : ℤ} (hm : m ≠ 0)
    (α : ℝ) (N : ℕ) :
    ‖∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * ((α + (k : ℝ) * β : ℝ) : ℂ))‖ ≤
      2 / ‖Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (β : ℂ)) - 1‖ := by
  set z : ℂ := Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (β : ℂ))
  have hz_ne_one : z ≠ 1 := by
    intro hz1
    rw [Complex.exp_eq_one_iff] at hz1
    obtain ⟨l, hl⟩ := hz1
    have hre : (m : ℝ) * β = (l : ℝ) := by
      have hmul : (2 * (Real.pi : ℂ) * Complex.I) * ((m : ℂ) * (β : ℂ)) =
          (2 * (Real.pi : ℂ) * Complex.I) * (l : ℂ) := by
        linear_combination hl
      have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hceq := mul_left_cancel₀ h2piI hmul
      exact_mod_cast hceq
    have hm0 : (m : ℝ) ≠ 0 := Int.cast_ne_zero.2 hm
    apply hβ
    refine ⟨(l : ℚ) / (m : ℚ), ?_⟩
    push_cast
    exact (div_eq_iff hm0).2 (by linarith)
  have hz_norm : ‖z‖ = 1 := by
    have : 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (β : ℂ) =
        ((2 * Real.pi * (m : ℝ) * β : ℝ) : ℂ) * Complex.I := by push_cast; ring
    dsimp only [z]
    rw [this, Complex.norm_exp_ofReal_mul_I]
  -- Shift `k ∈ [-N, N]` to `j ∈ range (2 * N + 1)` via `k = j - N`
  have hsum_eq : ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * ((α + (k : ℝ) * β : ℝ) : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * ((α - (N : ℝ) * β : ℝ) : ℂ)) *
        ∑ j ∈ Finset.range (2 * N + 1), z ^ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun k _ ↦ Int.toNat (k + N)) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
    · intro k₁ hk₁ k₂ hk₂ heq; rw [Finset.mem_Icc] at hk₁ hk₂; omega
    · intro j hj; rw [Finset.mem_range] at hj
      refine ⟨(j : ℤ) - (N : ℤ), Finset.mem_Icc.2 ⟨by omega, by omega⟩, by omega⟩
    · intro k hk; rw [Finset.mem_Icc] at hk
      rw [← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1
      have hcast : ((Int.toNat (k + N) : ℕ) : ℝ) = (k : ℝ) + (N : ℝ) := by
        have hnn : 0 ≤ k + (N : ℤ) := by omega
        exact_mod_cast Int.toNat_of_nonneg hnn
      have hcastC : ((Int.toNat (k + N) : ℕ) : ℂ) = (k : ℂ) + (N : ℂ) := by
        exact_mod_cast hcast
      push_cast; rw [hcastC]; ring
  rw [hsum_eq, norm_mul]
  have hpre_norm :
      ‖Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * ((α - (N : ℝ) * β : ℝ) : ℂ))‖ = 1 := by
    have : 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * ((α - (N : ℝ) * β : ℝ) : ℂ) =
        ((2 * Real.pi * (m : ℝ) * (α - (N : ℝ) * β) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  rw [hpre_norm, one_mul, geom_sum_eq hz_ne_one, norm_div]
  refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
  calc ‖z ^ (2 * N + 1) - 1‖ ≤ ‖z ^ (2 * N + 1)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = 2 := by rw [norm_pow, hz_norm, one_pow, norm_one]; norm_num

private lemma uniform_weyl_1d {β : ℝ} (hβ : Irrational β) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ α : ℝ,
      ((Finset.filter (fun k : ℤ ↦ torusRealNorm (α + (k : ℝ) * β) < ρ)
        (Finset.Icc (-(N : ℤ)) (N : ℤ))).card : ℝ) ≤ 4 * ρ * (2 * (N : ℝ) + 1) := by
  -- If `1 / 4 ≤ ρ`, then `4 * ρ ≥ 1` and the bound is trivial!
  by_cases hρ_big : 1 / 4 ≤ ρ
  · refine ⟨0, fun N _ α ↦ ?_⟩
    have hcard : ((Finset.filter (fun k : ℤ ↦ torusRealNorm (α + (k : ℝ) * β) < ρ)
        (Finset.Icc (-(N : ℤ)) (N : ℤ))).card : ℝ) ≤
        ((Finset.Icc (-(N : ℤ)) (N : ℤ)).card : ℝ) := by
      exact_mod_cast Finset.card_filter_le _ _
    have hIcc : ((Finset.Icc (-(N : ℤ)) (N : ℤ)).card : ℝ) = 2 * (N : ℝ) + 1 := by
      rw [Int.card_Icc]
      have : ((N : ℤ) + 1 - -(N : ℤ)).toNat = 2 * N + 1 := by omega
      rw [this]; push_cast; ring
    rw [hIcc] at hcard
    nlinarith [show (0 : ℝ) ≤ 2 * (N : ℝ) + 1 by positivity]
  push Not at hρ_big
  -- Now `0 < ρ < 1 / 4`, so `3 * ρ / 2 < 1 / 2`. Build a continuous tent function on `AddCircle 1`.
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  let gR : ℝ → ℝ := fun x ↦ max 0 (min 1 (3 - 2 * torusRealNorm x / ρ))
  have hgR_cont : Continuous gR :=
    continuous_const.max (continuous_const.min
      (continuous_const.sub ((continuous_const.mul continuous_torusRealNorm).div_const ρ)))
  have hgR_per : Function.Periodic gR 1 := fun x ↦ by
    dsimp only [gR]; rw [show x + 1 = x + (1 : ℤ) by simp, torusRealNorm_add_int]
  have hgR_lift_cont : Continuous (hgR_per.lift : AddCircle (1 : ℝ) → ℝ) :=
    continuous_quot_lift (r := QuotientAddGroup.leftRel (AddSubgroup.zmultiples (1 : ℝ))) _
      hgR_cont
  let gC : C(AddCircle (1 : ℝ), ℂ) :=
    ⟨fun z ↦ (hgR_per.lift z : ℂ), Complex.continuous_ofReal.comp hgR_lift_cont⟩
  -- Properties of `gR`: `0 ≤ gR ≤ 1`, `gR x = 1` if `torusRealNorm x ≤ ρ`, `gR x = 0` if `≥ 3/2 ρ`
  have hgR_nonneg (x : ℝ) : 0 ≤ gR x := le_max_left _ _
  have hgR_le_one (x : ℝ) : gR x ≤ 1 := max_le zero_le_one (min_le_left _ _)
  have hgR_eq_one {x : ℝ} (hx : torusRealNorm x < ρ) : gR x = 1 := by
    have h1 : 1 ≤ 3 - 2 * torusRealNorm x / ρ := by
      have : 2 * torusRealNorm x / ρ < 2 := by
        rw [div_lt_iff₀ hρ]; linarith
      linarith
    dsimp only [gR]
    rw [min_eq_left h1, max_eq_right zero_le_one]
  have hgR_eq_zero {x : ℝ} (hx : 3 / 2 * ρ ≤ torusRealNorm x) : gR x = 0 := by
    have h1 : 3 - 2 * torusRealNorm x / ρ ≤ 0 := by
      have : 3 ≤ 2 * torusRealNorm x / ρ := by
        rw [le_div_iff₀ hρ]; linarith
      linarith
    dsimp only [gR]
    rw [min_eq_right (h1.trans zero_le_one), max_eq_left h1]
  -- Integral bound: `∫ x in (-1/2)..(1/2), gR x ≤ 3 * ρ`
  have hgR_int_le : ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), gR x ≤ 3 * ρ := by
    have hle_ind (x : ℝ) (hx : x ∈ Set.uIcc (-1 / 2 : ℝ) (1 / 2 : ℝ)) :
        gR x ≤ (Icc (-(3 / 2 * ρ)) (3 / 2 * ρ)).indicator (fun _ ↦ (1 : ℝ)) x := by
      by_cases hmem : x ∈ Icc (-(3 / 2 * ρ)) (3 / 2 * ρ)
      · rw [indicator_of_mem hmem]; exact hgR_le_one x
      · rw [indicator_of_notMem hmem]
        rw [Set.uIcc_of_le (by norm_num)] at hx
        have habs : |x| ≤ 1 / 2 := abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
        have htn : torusRealNorm x = |x| := torusRealNorm_eq_abs_of_abs_le_half habs
        have hgt : 3 / 2 * ρ < |x| := by
          rw [mem_Icc, not_and_or, not_le, not_le] at hmem
          rcases hmem with h1 | h2
          · rw [abs_of_neg (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; linarith
        rw [hgR_eq_zero (htn.symm ▸ hgt.le)]
    have hint1 : IntervalIntegrable gR volume (-1 / 2 : ℝ) (1 / 2 : ℝ) :=
      hgR_cont.intervalIntegrable _ _
    have hint2 : IntervalIntegrable
        ((Icc (-(3 / 2 * ρ)) (3 / 2 * ρ)).indicator (fun _ ↦ (1 : ℝ)))
        volume (-1 / 2 : ℝ) (1 / 2 : ℝ) := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
      exact (integrableOn_const (by simp)).indicator measurableSet_Icc
    calc ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), gR x
        ≤ ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
            (Icc (-(3 / 2 * ρ)) (3 / 2 * ρ)).indicator (fun _ ↦ (1 : ℝ)) x :=
          intervalIntegral.integral_mono_on (by norm_num) hint1 hint2
            (fun x hx ↦ hle_ind x (by rwa [Set.uIcc_of_le (by norm_num)]))
      _ = ∫ x in Ioc (-1 / 2 : ℝ) (1 / 2 : ℝ),
            (Icc (-(3 / 2 * ρ)) (3 / 2 * ρ)).indicator (fun _ ↦ (1 : ℝ)) x :=
          intervalIntegral.integral_of_le (by norm_num)
      _ = (volume (Ioc (-1 / 2 : ℝ) (1 / 2 : ℝ) ∩ Icc (-(3 / 2 * ρ)) (3 / 2 * ρ))).toReal := by
          rw [setIntegral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one,
            measureReal_def]
      _ ≤ (volume (Icc (-(3 / 2 * ρ)) (3 / 2 * ρ))).toReal :=
          ENNReal.toReal_mono (by simp) (measure_mono inter_subset_right)
      _ = 3 * ρ := by
          rw [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]; ring
  -- Approximate `gC` within `ρ / 4` by a finite trigonometric polynomial via Stone-Weierstrass
  have hdense :
      gC ∈ (Submodule.span ℂ (Set.range (fourier (T := (1 : ℝ))))).topologicalClosure := by
    rw [span_fourier_closure_eq_top]; trivial
  obtain ⟨P, hP_mem, hP_dist⟩ := Metric.mem_closure_iff.1 hdense (ρ / 4) (by positivity)
  change P ∈ Submodule.span ℂ (Set.range (fourier (T := (1 : ℝ)))) at hP_mem
  rw [Finsupp.mem_span_range_iff_exists_finsupp] at hP_mem
  obtain ⟨c, hcP⟩ := hP_mem
  let S : Finset ℤ := c.support
  -- Constant term `c 0` equals the integral of `P` on `[-1/2, 1/2]`, within `ρ / 4` of `∫ gR`.
  have hP_eval (x : ℝ) : P (x : AddCircle (1 : ℝ)) =
      ∑ m ∈ S, c m * Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (x : ℂ)) := by
    rw [← hcP, Finsupp.sum]
    simp only [S, ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.coe_smul, Pi.smul_apply,
      smul_eq_mul, fourier_coe_apply, Complex.ofReal_one, div_one]
  have hP_int : ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), P (x : AddCircle (1 : ℝ)) = c 0 := by
    simp_rw [hP_eval]
    rw [intervalIntegral.integral_finsetSum (f := fun m x ↦
      c m * Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (x : ℂ))) fun m _ ↦
      ((continuous_const.mul (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable _ _)]
    have hmode (m : ℤ) :
        ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
          c m * Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (x : ℂ)) =
          if m = 0 then c 0 else 0 := by
      rw [intervalIntegral.integral_const_mul]
      by_cases hm : m = 0
      · subst hm; simp; ring
      · rw [ite_eq_right hm]
        have hne : (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)) ≠ 0 := by
          simp [Real.pi_ne_zero, Complex.I_ne_zero, hm]
        have hcomp := integral_exp_mul_complex hne (a := (-1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
        have hrew : (fun x : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (x : ℂ))) =
            fun x : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * x) := rfl
        rw [hrew, hcomp]
        have hdiff : Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * ((1 / 2 : ℝ) : ℂ)) =
            Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * ((-1 / 2 : ℝ) : ℂ)) := by
          rw [show 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * ((1 / 2 : ℝ) : ℂ) =
              2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * ((-1 / 2 : ℝ) : ℂ) +
                (m : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
            Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
        rw [hdiff, sub_self, zero_div, mul_zero]
    simp_rw [hmode]
    by_cases h0 : (0 : ℤ) ∈ S
    · simp [h0]
    · have hc0 : c 0 = 0 := by simpa [S, Finsupp.mem_support_iff] using h0
      simp [hc0]
  have hP_re_close (x : ℝ) : |(P (x : AddCircle (1 : ℝ))).re - gR x| ≤ ρ / 4 := by
    have h1 : ‖P (x : AddCircle (1 : ℝ)) - gC (x : AddCircle (1 : ℝ))‖ < ρ / 4 := by
      calc ‖P (x : AddCircle (1 : ℝ)) - gC (x : AddCircle (1 : ℝ))‖
          ≤ ‖P - gC‖ := ContinuousMap.norm_coe_le_norm (P - gC) _
        _ = dist gC P := by rw [dist_comm, dist_eq_norm]
        _ < ρ / 4 := hP_dist
    have hre_g : (gC (x : AddCircle (1 : ℝ))).re = gR x := by
      change ((hgR_per.lift (x : AddCircle (1 : ℝ)) : ℝ) : ℂ).re = gR x
      rw [Complex.ofReal_re, Function.Periodic.lift_coe]
    calc |(P (x : AddCircle (1 : ℝ))).re - gR x|
        = |(P (x : AddCircle (1 : ℝ)) - gC (x : AddCircle (1 : ℝ))).re| := by
          rw [Complex.sub_re, hre_g]
      _ ≤ ‖P (x : AddCircle (1 : ℝ)) - gC (x : AddCircle (1 : ℝ))‖ := Complex.abs_re_le_norm _
      _ ≤ ρ / 4 := h1.le
  have hc0_re_le : (c 0).re ≤ 3 * ρ + ρ / 4 := by
    have hre_int : (c 0).re = ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), (P (x : AddCircle (1 : ℝ))).re := by
      rw [← hP_int]
      have hintP : IntervalIntegrable (fun x : ℝ ↦ P (x : AddCircle (1 : ℝ)))
          volume (-1 / 2 : ℝ) (1 / 2 : ℝ) :=
        (P.continuous.comp QuotientAddGroup.continuous_mk).intervalIntegrable _ _
      exact (Complex.reCLM.intervalIntegral_comp_comm hintP).symm
    rw [hre_int]
    have hint1 : IntervalIntegrable (fun x : ℝ ↦ (P (x : AddCircle (1 : ℝ))).re)
        volume (-1 / 2 : ℝ) (1 / 2 : ℝ) :=
      (Complex.continuous_re.comp
        (P.continuous.comp QuotientAddGroup.continuous_mk)).intervalIntegrable _ _
    have hint2 : IntervalIntegrable (fun x : ℝ ↦ gR x + ρ / 4) volume (-1 / 2 : ℝ) (1 / 2 : ℝ) :=
      (hgR_cont.add continuous_const).intervalIntegrable _ _
    have hmono := intervalIntegral.integral_mono_on (by norm_num) hint1 hint2 fun x _ ↦
      by linarith [(abs_le.1 (hP_re_close x)).2]
    rw [intervalIntegral.integral_add (hgR_cont.intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const] at hmono
    norm_num at hmono
    linarith
  -- Bound the nonzero Fourier modes uniformly in `α`
  let S0 : Finset ℤ := S.erase 0
  let B_osc : ℝ := ∑ m ∈ S0,
    ‖c m‖ * (2 / ‖Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (β : ℂ)) - 1‖)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (B_osc / (ρ / 2))
  refine ⟨N₀, fun N hN α ↦ ?_⟩
  have hIcc_card : ((Finset.Icc (-(N : ℤ)) (N : ℤ)).card : ℝ) = 2 * (N : ℝ) + 1 := by
    rw [Int.card_Icc]
    have : ((N : ℤ) + 1 - -(N : ℤ)).toNat = 2 * N + 1 := by omega
    rw [this]; push_cast; ring
  have hfilt_le :
      ((Finset.filter (fun k : ℤ ↦ torusRealNorm (α + (k : ℝ) * β) < ρ)
        (Finset.Icc (-(N : ℤ)) (N : ℤ))).card : ℝ) ≤
        ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), gR (α + (k : ℝ) * β) := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    split_ifs with hk
    · rw [Nat.cast_one, hgR_eq_one hk]
    · simpa using hgR_nonneg _
  have hgR_le_P :
      ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), gR (α + (k : ℝ) * β) ≤
        (∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          P ((α + (k : ℝ) * β : ℝ) : AddCircle (1 : ℝ))).re +
        (ρ / 4) * (2 * (N : ℝ) + 1) := by
    rw [Complex.re_sum]
    have hsum_le : ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), gR (α + (k : ℝ) * β) ≤
        ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          ((P ((α + (k : ℝ) * β : ℝ) : AddCircle (1 : ℝ))).re + ρ / 4) :=
      Finset.sum_le_sum fun k _ ↦ by linarith [(abs_le.1 (hP_re_close (α + (k : ℝ) * β))).1]
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hIcc_card,
      mul_comm (2 * (N : ℝ) + 1) (ρ / 4)] at hsum_le
    exact hsum_le
  have hP_sum_split :
      (∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        P ((α + (k : ℝ) * β : ℝ) : AddCircle (1 : ℝ))).re ≤
        (c 0).re * (2 * (N : ℝ) + 1) + B_osc := by
    simp_rw [hP_eval]
    rw [Finset.sum_comm]
    have hsplit : ∑ m ∈ S, ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        c m * Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * ((α + (k : ℝ) * β : ℝ) : ℂ)) =
        (if (0 : ℤ) ∈ S then ((2 * (N : ℝ) + 1 : ℝ) : ℂ) * c 0 else 0) +
        ∑ m ∈ S0, c m * ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * ((α + (k : ℝ) * β : ℝ) : ℂ)) := by
      have hconst0 : ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          c 0 * Complex.exp (2 * Real.pi * Complex.I * ((0 : ℤ) : ℂ) *
            ((α + (k : ℝ) * β : ℝ) : ℂ)) = ((2 * (N : ℝ) + 1 : ℝ) : ℂ) * c 0 := by
        simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one,
          Finset.sum_const, nsmul_eq_mul]
        congr 1
        exact_mod_cast hIcc_card
      by_cases h0 : (0 : ℤ) ∈ S
      · rw [← Finset.add_sum_erase _ _ h0, ite_eq_left h0, hconst0]
        congr 1; exact Finset.sum_congr rfl fun m _ ↦ (Finset.mul_sum ..).symm
      · rw [ite_eq_right h0, zero_add, show S0 = S from Finset.erase_eq_of_notMem h0]
        exact Finset.sum_congr rfl fun m _ ↦ (Finset.mul_sum ..).symm
    rw [hsplit, Complex.add_re]
    have hterm0 : (if (0 : ℤ) ∈ S then ((2 * (N : ℝ) + 1 : ℝ) : ℂ) * c 0 else 0).re =
        (c 0).re * (2 * (N : ℝ) + 1) := by
      by_cases h0 : (0 : ℤ) ∈ S
      · rw [ite_eq_left h0, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
          sub_zero, mul_comm]
      · have hc0 : c 0 = 0 := by simpa [S, Finsupp.mem_support_iff] using h0
        rw [ite_eq_right h0, hc0]; simp
    rw [hterm0]
    have hosc_le : (∑ m ∈ S0, c m * ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * ((α + (k : ℝ) * β : ℝ) : ℂ))).re ≤
        B_osc := by
      calc _ ≤ ‖∑ m ∈ S0, c m * ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
              Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * ((α + (k : ℝ) * β : ℝ) : ℂ))‖ :=
            (le_abs_self _).trans (Complex.abs_re_le_norm _)
        _ ≤ ∑ m ∈ S0, ‖c m * ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
              Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * ((α + (k : ℝ) * β : ℝ) : ℂ))‖ :=
            norm_sum_le _ _
        _ ≤ B_osc := Finset.sum_le_sum fun m hm ↦ by
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_left
              (geom_sum_exp_bound hβ (Finset.mem_erase.1 hm).1 α N) (norm_nonneg _)
    linarith
  have hBosc_le : B_osc ≤ (ρ / 2) * (2 * (N : ℝ) + 1) := by
    have hN' : B_osc / (ρ / 2) < 2 * (N : ℝ) + 1 := by
      have : (N₀ : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith
    exact ((div_lt_iff₀ (by positivity : 0 < ρ / 2)).1 hN').le |>.trans_eq (mul_comm _ _)
  have h2Npos : (0 : ℝ) < 2 * (N : ℝ) + 1 := by positivity
  nlinarith

/-- **Uniform Weyl equidistribution upper bound on `Λ_N`**:
For `d ≥ 1`, any Diophantine frequency `ω ∈ DC_{τ, γ}` with `γ > 0`, and any `ρ > 0`, there
exists `N₀ : ℕ` such that for all `N ≥ N₀` and all `α : ℝ`,
`#{k ∈ Λ_N | ‖α + k · ω‖_𝕋 < ρ} ≤ 4 * ρ * #Λ_N`. -/
theorem uniform_weyl_count_le {d : ℕ} (hd : 1 ≤ d) {τ γ : ℝ} (hγ : 0 < γ)
    {ω : Fin d → ℝ} (hω : IsDiophantine τ γ ω) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ α : ℝ,
      ((Finset.filter (fun k ↦ torusRealNorm (α + dotOmega k ω) < ρ)
        (latticeBoxFinset N)).card : ℝ) ≤ 4 * ρ * ((latticeBoxFinset (d := d) N).card : ℝ) := by
  classical
  let i₀ : Fin d := ⟨0, hd⟩
  have hirr : Irrational (ω i₀) := by
    rintro ⟨q, hq⟩
    let n : Fin d → ℤ := Pi.single i₀ (q.den : ℤ)
    have hn : n ≠ 0 := fun h0 ↦ q.den_nz <| by simpa [n] using congrFun h0 i₀
    have hdot : dotOmega n ω = (q.num : ℝ) := by
      rw [dotOmega_def, Finset.sum_eq_single i₀
        (fun j _ hji ↦ by simp [n, Pi.single_eq_of_ne hji])
        (fun hi ↦ absurd (Finset.mem_univ i₀) hi)]
      simp only [n, Pi.single_eq_same, Int.cast_natCast, ← hq, Rat.cast_def]
      field_simp [Nat.cast_ne_zero.mpr q.den_nz]
    have hdio := (isDiophantine_def τ γ ω).mp hω |>.2 n hn
    rw [hdot, torusRealNorm_int] at hdio
    linarith [div_pos hγ (Real.rpow_pos_of_pos (norm_pos_iff.mpr hn) τ)]
  obtain ⟨N₀, hN₀⟩ := uniform_weyl_1d hirr hρ
  refine ⟨N₀, fun N hN α ↦ ?_⟩
  -- Split `Fin d → ℤ` into coordinate `i₀` and the remaining coordinates `{j : Fin d // j ≠ i₀}`
  let I : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
  let Rest : Finset ({j : Fin d // j ≠ i₀} → ℤ) := Fintype.piFinset fun _ ↦ I
  let splitEquiv : (Fin d → ℤ) ≃ ℤ × ({j : Fin d // j ≠ i₀} → ℤ) :=
    { toFun := fun k ↦ (k i₀, fun j ↦ k j.1)
      invFun := fun p j ↦ if hj : j = i₀ then p.1 else p.2 ⟨j, hj⟩
      left_inv := fun k ↦ funext fun j ↦ by by_cases hj : j = i₀ <;> simp [hj]
      right_inv := fun ⟨a, r⟩ ↦ Prod.ext (by simp) (funext fun ⟨j, hj⟩ ↦ by simp [hj]) }
  have hcard_box :
      ((Finset.filter (fun k ↦ torusRealNorm (α + dotOmega k ω) < ρ)
        (latticeBoxFinset N)).card : ℝ) =
      ∑ r ∈ Rest,
        ((Finset.filter (fun k₀ : ℤ ↦
          torusRealNorm ((α + ∑ j : {j : Fin d // j ≠ i₀}, (r j : ℝ) * ω j.1) +
            (k₀ : ℝ) * ω i₀) < ρ) I).card : ℝ) := by
    rw [← Nat.cast_sum]
    congr 1
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun k _ ↦ ⟨fun j ↦ k j.1, k i₀⟩) ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_filter, mem_latticeBoxFinset] at hk
      rw [Finset.mem_sigma, Finset.mem_filter]
      refine ⟨Fintype.mem_piFinset.2 fun j ↦ Finset.mem_Icc.2 (hk.1 j.1),
        Finset.mem_Icc.2 (hk.1 i₀), ?_⟩
      have hdot : dotOmega k ω =
          (∑ j : {j : Fin d // j ≠ i₀}, (k j.1 : ℝ) * ω j.1) + (k i₀ : ℝ) * ω i₀ := by
        rw [dotOmega_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), add_comm]
        congr 1
        refine (Finset.sum_bij (κ := Fin d) (fun (j : {j : Fin d // j ≠ i₀}) _ ↦ j.1)
          ?_ ?_ ?_ ?_).symm
        · intro j _; exact Finset.mem_erase.2 ⟨j.2, Finset.mem_univ _⟩
        · intro _ _ _ _ h; exact Subtype.ext h
        · intro j hj; exact ⟨⟨j, (Finset.mem_erase.1 hj).1⟩, Finset.mem_univ _, rfl⟩
        · intro _ _; rfl
      have := hk.2; rw [hdot] at this; convert this using 2; ring
    · intro k₁ _ k₂ _ heq
      have h1 : (fun j : {j : Fin d // j ≠ i₀} ↦ k₁ j.1) = fun j ↦ k₂ j.1 :=
        congrArg Sigma.fst heq
      have h2 : k₁ i₀ = k₂ i₀ := by
        simpa using congrArg Sigma.snd heq
      funext j
      by_cases hj : j = i₀
      · subst hj; exact h2
      · exact congrFun h1 ⟨j, hj⟩
    · rintro ⟨r, k₀⟩ hmem
      rw [Finset.mem_sigma, Finset.mem_filter] at hmem
      let k : Fin d → ℤ := splitEquiv.symm (k₀, r)
      refine ⟨k, ?_, ?_⟩
      · rw [Finset.mem_filter, mem_latticeBoxFinset]
        refine ⟨fun j ↦ ?_, ?_⟩
        · by_cases hj : j = i₀
          · subst hj; simpa [k, splitEquiv] using Finset.mem_Icc.1 hmem.2.1
          · simpa [k, splitEquiv, hj] using
              Finset.mem_Icc.1 (Fintype.mem_piFinset.1 hmem.1 ⟨j, hj⟩)
        · have hdot : dotOmega k ω =
              (∑ j : {j : Fin d // j ≠ i₀}, (r j : ℝ) * ω j.1) + (k₀ : ℝ) * ω i₀ := by
            rw [dotOmega_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), add_comm]
            have h0 : k i₀ = k₀ := by simp [k, splitEquiv]
            rw [h0]
            congr 1
            refine (Finset.sum_bij (κ := Fin d) (fun (j : {j : Fin d // j ≠ i₀}) _ ↦ j.1)
              ?_ ?_ ?_ ?_).symm
            · intro j _; exact Finset.mem_erase.2 ⟨j.2, Finset.mem_univ _⟩
            · intro _ _ _ _ h; exact Subtype.ext h
            · intro j hj; exact ⟨⟨j, (Finset.mem_erase.1 hj).1⟩, Finset.mem_univ _, rfl⟩
            · intro j _; simp [k, splitEquiv, j.2]
          rw [hdot]; convert hmem.2.2 using 2; ring
      · apply Sigma.ext
        · funext j; simp [k, splitEquiv, j.2]
        · simp [k, splitEquiv]
  rw [hcard_box]
  have hRest_card : (Rest.card : ℝ) * (2 * (N : ℝ) + 1) =
      ((latticeBoxFinset (d := d) N).card : ℝ) := by
    rw [card_latticeBoxFinset, Fintype.card_piFinset]
    simp only [I, Int.card_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_subtype_compl,
      Fintype.card_fin, Fintype.card_unique]
    have hI : ((N : ℤ) + 1 - -(N : ℤ)).toNat = 2 * N + 1 := by omega
    rw [hI]
    norm_cast
    rw [← pow_succ, Nat.sub_add_cancel hd]
  calc ∑ r ∈ Rest, ((Finset.filter (fun k₀ : ℤ ↦
          torusRealNorm ((α + ∑ j : {j : Fin d // j ≠ i₀}, (r j : ℝ) * ω j.1) +
            (k₀ : ℝ) * ω i₀) < ρ) I).card : ℝ)
      ≤ ∑ _r ∈ Rest, (4 * ρ * (2 * (N : ℝ) + 1)) :=
        Finset.sum_le_sum fun r _ ↦ hN₀ N hN _
    _ = 4 * ρ * ((Rest.card : ℝ) * (2 * (N : ℝ) + 1)) := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ = 4 * ρ * ((latticeBoxFinset (d := d) N).card : ℝ) := by rw [hRest_card]

/-- **Shifted-box uniform Weyl upper bound**: for any real shift `shift : Fin d → ℝ`,
`#{k ∈ Λ_N | ‖α + (k + shift) · ω‖_𝕋 < ρ} ≤ 4 * ρ * #Λ_N` uniformly in `α` and `shift`
for all `N ≥ N₀`. -/
theorem uniform_weyl_shifted_count_le {d : ℕ} (hd : 1 ≤ d) {τ γ : ℝ} (hγ : 0 < γ)
    {ω : Fin d → ℝ} (hω : IsDiophantine τ γ ω) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (α : ℝ) (shift : Fin d → ℝ),
      ((Finset.filter
        (fun k ↦ torusRealNorm (α + realDotOmega ((fun i ↦ (k i : ℝ)) + shift) ω) < ρ)
        (latticeBoxFinset N)).card : ℝ) ≤ 4 * ρ * ((latticeBoxFinset (d := d) N).card : ℝ) := by
  obtain ⟨N₀, hN₀⟩ := uniform_weyl_count_le hd hγ hω hρ
  refine ⟨N₀, fun N hN α shift ↦ ?_⟩
  have hrew : ∀ k : Fin d → ℤ,
      α + realDotOmega ((fun i ↦ (k i : ℝ)) + shift) ω =
        (α + realDotOmega shift ω) + dotOmega k ω := fun k ↦ by
    rw [realDotOmega_add, realDotOmega_intCast]; ring
  simp_rw [hrew]
  exact hN₀ N hN (α + realDotOmega shift ω)

end UniformWeyl

end Papers.arxiv_2408_01913
