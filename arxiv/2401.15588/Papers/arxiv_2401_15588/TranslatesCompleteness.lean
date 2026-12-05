module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nir Lev, "Completeness of uniformly
   discrete translates in $L^p(\mathbb{R})$", arXiv:2401.15588,
   https://arxiv.org/abs/2401.15588. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Distribution.Support
public import Mathlib.Analysis.Distribution.TemperedDistribution
public import Papers.arxiv_2401_15588.ResidualCompleteness
import PaperLib.Analysis.Distribution.OneDimDistribution
import PaperLib.Analysis.Distribution.SchwartzSpace.FlatSubmodule
import PaperLib.Analysis.Distribution.TemperedSupport
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.Distribution.TemperedDistribution.Convolution
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Normed.Module.Annihilator
import TauCeti.MeasureTheory.Function.Lp.Dual

/-!
# Completeness of Uniformly Discrete Translates in Admissible Spaces and `L^p(ℝ)`

This module formalizes Section 5 (conditions `\label{it:ou1}` and `\label{it:ou2}`, Theorem
`\label{thm:B1}`, and Proposition `\label{prop:xlp}`) together with Theorem `\label{thm:A1}`
(Section 1.2) and the uniform discreteness property `\label{eq:uddef}` (Section 1.1) of Nir Lev,
*Completeness of uniformly discrete translates in $L^p(\mathbb{R})$* (`arXiv:2401.15588v1`),
under standard Lean axioms.

## Main definitions and results

* `Papers.arxiv_2401_15588.IsAdmissibleTranslateSpace`: Banach spaces `X` admitting a
  continuous dense embedding `ι : 𝓢(ℝ, ℂ) →L[ℂ] X` whose dual functionals `Λ ∈ X*` vanish
  whenever the distributional Fourier support of `Λ ∘ ι ∈ 𝓢'(ℝ, ℂ)` is contained in `ℤ`
  (Section 5.1, conditions `\label{it:ou1}` and `\label{it:ou2}`).
* `Papers.arxiv_2401_15588.lp_isAdmissibleTranslateSpace`: for every `1 < p < ∞`, the space
  `L^p(ℝ)` equipped with `SchwartzMap.toLpCLM` satisfies `IsAdmissibleTranslateSpace`
  (Proposition `\label{prop:xlp}`), with unconditional Hilbert-space specialization
  `Papers.arxiv_2401_15588.lp_two_isAdmissibleTranslateSpace`.
* `Papers.arxiv_2401_15588.dense_fourierImage_I0_of_admissible`: in every admissible translate
  space `X`, the embedded Fourier image of the flat Schwartz subspace `I0` is dense in `X`
  (Section 5.1, proof of Theorem `\label{thm:B1}`).
* `Papers.arxiv_2401_15588.complete_translates_of_complete_weighted_exponentials`: tail
  completeness of weighted exponentials in `I0` transfers via the Fourier transform to tail
  completeness of Schwartz translates in every admissible translate space `X`.
* `Papers.arxiv_2401_15588.exists_complete_translates_admissible`: existence of a real sequence
  `lam` with `lam n - n → 0` and a Schwartz function `f` whose tail translates `{f(· - lam n)}`
  for `n > N` are complete in every admissible translate space `X` (Theorem `\label{thm:B1}`).
* `Papers.arxiv_2401_15588.exists_complete_translates_Lp`: existence of a real sequence `lam`
  with `lam n - n → 0` and a Schwartz function `f` whose tail translates `{f(· - lam n)}` for
  `n > N` are complete in `L^p(ℝ)` for every `1 < p < ∞` (Theorem `\label{thm:A1}`).
* `Papers.arxiv_2401_15588.exists_uniformly_discrete_tail_of_tendsto_sub_nat`: any sequence
  `lam` satisfying `lam n - n → 0` has strictly positive, uniformly discrete tails with minimum
  separation at least `1 / 2` (connecting `lam n = n + o(1)` to equation `\label{eq:uddef}`).
-/

public section

universe u

namespace Papers.arxiv_2401_15588

open Complex Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions ENNReal FourierTransform LineDeriv RealInnerProductSpace
  SchwartzMap Topology

/-- A complex Banach space `X` equipped with a continuous linear map `ι : 𝓢(ℝ, ℂ) →L[ℂ] X` is an
admissible translate space if `ι` has dense range and every continuous linear functional `Λ` on `X`
whose pulled-back tempered distribution `Λ ∘ ι ∈ 𝓢'(ℝ, ℂ)` has Fourier support contained in `ℤ`
vanishes identically. -/
structure IsAdmissibleTranslateSpace (X : Type*) [NormedAddCommGroup X]
    [NormedSpace ℂ X] [CompleteSpace X] (ι : 𝓢(ℝ, ℂ) →L[ℂ] X) : Prop where
  /-- The Schwartz space is densely embedded in `X` via `ι`. -/
  denseRange_embed : DenseRange ι
  /-- Any continuous linear functional on `X` whose distributional Fourier transform is supported
  in `ℤ` must be zero. -/
  eq_zero_of_dsupport_fourier_subset_int :
    ∀ Λ : StrongDual ℂ X,
      Distribution.dsupport
        (𝓕 (ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (.id ℂ) 𝓢(ℝ, ℂ) ℂ (Λ.comp ι)) :
          𝓢'(ℝ, ℂ)) ⊆ Set.range (Int.cast : ℤ → ℝ) → Λ = 0

/-- Characterization of `IsAdmissibleTranslateSpace` in terms of dense Schwartz range and
triviality of dual functionals with integer-supported Fourier transform. -/
theorem isAdmissibleTranslateSpace_iff {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [CompleteSpace X] (ι : 𝓢(ℝ, ℂ) →L[ℂ] X) :
    IsAdmissibleTranslateSpace X ι ↔
      DenseRange ι ∧
        ∀ Λ : StrongDual ℂ X,
          Distribution.dsupport
            (𝓕 (ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (.id ℂ) 𝓢(ℝ, ℂ) ℂ (Λ.comp ι)) :
              𝓢'(ℝ, ℂ)) ⊆ Set.range (Int.cast : ℤ → ℝ) → Λ = 0 :=
  ⟨fun h ↦ ⟨h.1, h.2⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-! ### Auxiliary lemmas for `L^p(ℝ)` admissibility -/

/-- For a nonzero complex polynomial `P`, `‖P(x)‖` is bounded away from zero for all sufficiently
large real `x`. -/
private lemma exists_pos_le_norm_eval_of_ne_zero {P : Polynomial ℂ} (hP : P ≠ 0) :
    ∃ (δ : ℝ) (R : ℝ), 0 < δ ∧ ∀ x : ℝ, R ≤ x → δ ≤ ‖P.eval (x : ℂ)‖ := by
  by_cases hd : P.natDegree = 0
  · rw [Polynomial.eq_C_of_natDegree_eq_zero hd] at hP ⊢
    have hc : P.coeff 0 ≠ 0 := fun h0 ↦ hP (by simp [h0])
    refine ⟨‖P.coeff 0‖, 0, norm_pos_iff.mpr hc, fun x _ ↦ ?_⟩
    simp
  · have hd_pos : 1 ≤ P.natDegree := Nat.one_le_iff_ne_zero.mpr hd
    have hlead : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP
    let S : ℝ := ∑ i ∈ Finset.range P.natDegree, ‖P.coeff i‖
    let R : ℝ := max 1 (2 * S / ‖P.leadingCoeff‖)
    refine ⟨‖P.leadingCoeff‖ / 2, R, half_pos (norm_pos_iff.mpr hlead), fun x hx ↦ ?_⟩
    have hx1 : 1 ≤ x := (le_max_left _ _).trans hx
    have hx0 : 0 ≤ x := zero_le_one.trans hx1
    have hxR : 2 * S / ‖P.leadingCoeff‖ ≤ x := (le_max_right _ _).trans hx
    have hsplit : P.eval (x : ℂ) =
        P.leadingCoeff * (x : ℂ) ^ P.natDegree +
          ∑ i ∈ Finset.range P.natDegree, P.coeff i * (x : ℂ) ^ i := by
      rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, add_comm, Polynomial.leadingCoeff]
    have hrem : ‖∑ i ∈ Finset.range P.natDegree, P.coeff i * (x : ℂ) ^ i‖ ≤
        S * x ^ (P.natDegree - 1) := by
      calc ‖∑ i ∈ Finset.range P.natDegree, P.coeff i * (x : ℂ) ^ i‖
          ≤ ∑ i ∈ Finset.range P.natDegree, ‖P.coeff i * (x : ℂ) ^ i‖ := norm_sum_le _ _
        _ = ∑ i ∈ Finset.range P.natDegree, ‖P.coeff i‖ * x ^ i := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hx0]
        _ ≤ ∑ i ∈ Finset.range P.natDegree, ‖P.coeff i‖ * x ^ (P.natDegree - 1) := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            have hi_le : i ≤ P.natDegree - 1 := Nat.le_sub_one_of_lt (Finset.mem_range.mp hi)
            exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx1 hi_le) (norm_nonneg _)
        _ = S * x ^ (P.natDegree - 1) := (Finset.sum_mul _ _ _).symm
    have hrem2 : S * x ^ (P.natDegree - 1) ≤ (‖P.leadingCoeff‖ / 2) * x ^ P.natDegree := by
      have hpow : x ^ P.natDegree = x * x ^ (P.natDegree - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hd_pos, pow_succ']
      rw [hpow, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hx0 _)
      have hpos : 0 < ‖P.leadingCoeff‖ := norm_pos_iff.mpr hlead
      have hxR' : 2 * S ≤ x * ‖P.leadingCoeff‖ := (div_le_iff₀ hpos).mp hxR
      linarith
    have hmain : ‖P.leadingCoeff * (x : ℂ) ^ P.natDegree‖ =
        ‖P.leadingCoeff‖ * x ^ P.natDegree := by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hx0]
    have htri : ‖P.leadingCoeff * (x : ℂ) ^ P.natDegree‖ -
        ‖∑ i ∈ Finset.range P.natDegree, P.coeff i * (x : ℂ) ^ i‖ ≤ ‖P.eval (x : ℂ)‖ := by
      have h := norm_add_le (P.eval (x : ℂ))
        (-(∑ i ∈ Finset.range P.natDegree, P.coeff i * (x : ℂ) ^ i))
      rw [hsplit, add_neg_cancel_right, norm_neg] at h
      rw [hsplit]
      linarith
    have hx_pow_ge : 1 ≤ x ^ P.natDegree := one_le_pow₀ hx1
    have hhalf_pos : 0 ≤ ‖P.leadingCoeff‖ / 2 := le_of_lt (half_pos (norm_pos_iff.mpr hlead))
    calc ‖P.leadingCoeff‖ / 2
        ≤ (‖P.leadingCoeff‖ / 2) * x ^ P.natDegree := le_mul_of_one_le_right hhalf_pos hx_pow_ge
      _ = ‖P.leadingCoeff‖ * x ^ P.natDegree - (‖P.leadingCoeff‖ / 2) * x ^ P.natDegree := by ring
      _ ≤ ‖P.leadingCoeff * (x : ℂ) ^ P.natDegree‖ -
            ‖∑ i ∈ Finset.range P.natDegree, P.coeff i * (x : ℂ) ^ i‖ := by
          rw [hmain]; linarith [hrem.trans hrem2]
      _ ≤ ‖P.eval (x : ℂ)‖ := htri

/-- No nonzero complex polynomial belongs to `L^q(ℝ)` for `1 ≤ q < ∞`. -/
private lemma eq_zero_of_polynomial_memLp {q : ℝ≥0∞} (hq1 : 1 ≤ q) (hq_top : q ≠ ⊤)
    {P : Polynomial ℂ} (hP : MemLp (fun x : ℝ ↦ P.eval (x : ℂ)) q (volume : Measure ℝ)) :
    P = 0 := by
  by_contra hne
  obtain ⟨δ, R, hδ, hbound⟩ := exists_pos_le_norm_eval_of_ne_zero hne
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq1).ne'
  have hind_meas : AEStronglyMeasurable ((Set.Ici R).indicator fun _ : ℝ ↦ (δ : ℂ)) volume :=
    (stronglyMeasurable_const.indicator measurableSet_Ici).aestronglyMeasurable
  have hind_le :
      eLpNorm ((Set.Ici R).indicator fun _ : ℝ ↦ (δ : ℂ)) q (volume : Measure ℝ) ≤
        eLpNorm (fun x : ℝ ↦ P.eval (x : ℂ)) q (volume : Measure ℝ) := by
    refine eLpNorm_mono hind_meas fun x ↦ ?_
    by_cases hx : x ∈ Set.Ici R
    · simp only [Set.indicator_of_mem hx, Complex.norm_real, Real.norm_of_nonneg hδ.le]
      exact hbound x hx
    · simp [Set.indicator_of_notMem hx]
  have hind_eq :
      eLpNorm ((Set.Ici R).indicator fun _ : ℝ ↦ (δ : ℂ)) q (volume : Measure ℝ) = ⊤ := by
    rw [eLpNorm_indicator_const measurableSet_Ici.nullMeasurableSet hq0 hq_top, Real.volume_Ici]
    have hq_toReal_pos : 0 < 1 / q.toReal :=
      div_pos zero_lt_one (ENNReal.toReal_pos hq0 hq_top)
    rw [ENNReal.top_rpow_of_pos hq_toReal_pos]
    have hδ_ne : ‖(δ : ℂ)‖ₑ ≠ 0 := by simp [hδ.ne']
    exact ENNReal.mul_top hδ_ne
  exact (hP.eLpNorm_lt_top.not_ge (hind_eq ▸ hind_le)).elim

/-- Under `realToFin1CLE.symm`, the 1D Dirac derivative `diracDeriv1D k` corresponds to the `k`-th
iterated derivative of `TemperedDistribution.delta 0` on `ℝ`. -/
private lemma realToFin1CLE_symm_diracDeriv1D (k : ℕ) :
    TemperedDistribution.realToFin1CLE.symm (TemperedDistribution.diracDeriv1D k) =
      (LineDeriv.lineDerivOp (1 : ℝ))^[k] (TemperedDistribution.delta (0 : ℝ)) := by
  induction k with
  | zero =>
    apply TemperedDistribution.realToFin1CLE.injective
    rw [ContinuousLinearEquiv.apply_symm_apply, TemperedDistribution.diracDeriv1D_zero,
      Function.iterate_zero_apply, TemperedDistribution.realToFin1CLE_delta]
    congr 1
    ext i
    fin_cases i
    simp
  | succ k ih =>
    apply TemperedDistribution.realToFin1CLE.injective
    rw [ContinuousLinearEquiv.apply_symm_apply, TemperedDistribution.diracDeriv1D_succ,
      Function.iterate_succ_apply', ← ih, ← TemperedDistribution.lineDerivOp_realToFin1CLE,
      ContinuousLinearEquiv.apply_symm_apply]

/-- The inverse Fourier transform of `(∂_{1})^[k] (delta 0)` pairs with any Schwartz test function
`φ` as integration against `(-(2 * π * I) * x) ^ k`. -/
private lemma fourierInv_iterate_lineDerivOp_delta_apply (k : ℕ) (φ : 𝓢(ℝ, ℂ)) :
    (𝓕⁻ ((LineDeriv.lineDerivOp (1 : ℝ))^[k] (TemperedDistribution.delta (0 : ℝ)) :
      𝓢'(ℝ, ℂ)) : 𝓢'(ℝ, ℂ)) φ =
        ∫ x : ℝ, φ x * (-(2 * ↑Real.pi * Complex.I) * (x : ℂ)) ^ k := by
  induction k generalizing φ with
  | zero =>
    rw [Function.iterate_zero_apply, TemperedDistribution.fourierInv_apply,
      TemperedDistribution.delta_apply, SchwartzMap.fourierInv_coe]
    simp [Real.fourierInv_eq]
  | succ k ih =>
    rw [Function.iterate_succ_apply', TemperedDistribution.fourierInv_lineDerivOp_eq]
    simp only [smul_apply, TemperedDistribution.smulLeftCLM_apply_apply, smul_eq_mul]
    rw [ih, ← integral_const_mul]
    have hfn : (fun x : ℝ ↦ ((inner ℝ x (1 : ℝ) : ℝ) : ℂ)) = ⇑Complex.ofRealCLM := by
      ext x
      simp
    have htg : Function.HasTemperateGrowth (fun x : ℝ ↦ ((inner ℝ x (1 : ℝ) : ℝ) : ℂ)) := by
      rw [hfn]
      exact Complex.ofRealCLM.hasTemperateGrowth
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    have hsmul :
        (SchwartzMap.smulLeftCLM ℂ (fun y : ℝ ↦ ((inner ℝ y (1 : ℝ) : ℝ) : ℂ)) φ) x =
          (x : ℂ) * φ x := by
      have happ := congrFun (SchwartzMap.smulLeftCLM_apply htg φ) x
      simpa [real_inner_comm] using happ
    dsimp only
    rw [hsmul, pow_succ]
    ring

/-- Pointwise Fourier transform of a translated Schwartz function `compSubConstCLM ℂ a φ`. -/
private lemma fourier_compSubConstCLM_apply (a : ℝ) (φ : 𝓢(ℝ, ℂ)) (x : ℝ) :
    𝓕 (SchwartzMap.compSubConstCLM ℂ a φ) x =
      Complex.exp (-2 * Real.pi * Complex.I * a * x) * 𝓕 φ x := by
  rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe]
  simp only [Real.fourier_eq', SchwartzMap.compSubConstCLM_apply, smul_eq_mul,
    RCLike.inner_apply, conj_trivial]
  rw [← integral_add_right_eq_self _ a, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only
  rw [add_sub_cancel_right, ← mul_assoc (Complex.exp _), ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- **Origin case of condition `(ii)`**: if `g ∈ L^q(ℝ)` (`1 ≤ q < ∞`) has distributional Fourier
support contained in `ℤ`, then `𝓕 g` vanishes on `(-1/3, 1/3)`. -/
private lemma isVanishingOn_Ioo_zero_of_dsupport_fourier_subset_int
    {q : ℝ≥0∞} [hq : Fact (1 ≤ q)] (hq_top : q ≠ ⊤) (g : Lp ℂ q (volume : Measure ℝ))
    (hsupp : Distribution.dsupport (𝓕 (g : 𝓢'(ℝ, ℂ)) : 𝓢'(ℝ, ℂ)) ⊆
      Set.range (Int.cast : ℤ → ℝ)) :
    Distribution.IsVanishingOn (𝓕 (g : 𝓢'(ℝ, ℂ)) : 𝓢'(ℝ, ℂ)) (Set.Ioo (-1 / 3 : ℝ) (1 / 3)) := by
  let ρ : ContDiffBump (0 : ℝ) := ⟨1 / 3, 2 / 3, by positivity, by norm_num⟩
  let χ₀ : 𝓓((⊤ : Opens ℝ), ℝ) := ⟨ρ, ρ.contDiff, ρ.hasCompactSupport, fun _ _ ↦ trivial⟩
  let σ : 𝓢(ℝ, ℂ) := TestFunction.toSchwartzCLM χ₀
  let α : 𝓢'(ℝ, ℂ) := (g : 𝓢'(ℝ, ℂ))
  let β : 𝓢'(ℝ, ℂ) := TemperedDistribution.smulLeftCLM ℂ (σ : ℝ → ℂ) (𝓕 α)
  obtain ⟨h, hh, -⟩ := TemperedDistribution.exists_fourierMultiplierCLM_eq_and_norm_le σ g
  have hβ_eq_fourier_h : 𝓕 (h : 𝓢'(ℝ, ℂ)) = β := by
    rw [← hh, TemperedDistribution.fourierMultiplierCLM_apply]
    exact FourierInvPair.fourier_fourierInv_eq β
  have hβ_van : Distribution.IsVanishingOn β ({(0 : ℝ)}ᶜ) := by
    intro φ hφ
    rw [TemperedDistribution.smulLeftCLM_apply_apply]
    refine TemperedDistribution.apply_eq_zero_of_disjoint_dsupport ?_
    rw [Set.disjoint_left]
    intro t ht_smul ht_supp
    obtain ⟨m, rfl⟩ := hsupp ht_supp
    have hsmul_fn :
        (SchwartzMap.smulLeftCLM ℂ (σ : ℝ → ℂ) φ : ℝ → ℂ) = fun s ↦ σ s * φ s := by
      ext s
      have happ := congrFun (SchwartzMap.smulLeftCLM_apply σ.hasTemperateGrowth φ) s
      simpa using happ
    rw [hsmul_fn] at ht_smul
    have ht_φ : (m : ℝ) ∈ tsupport (φ : ℝ → ℂ) := tsupport_mul_subset_right ht_smul
    have ht_σ : (m : ℝ) ∈ tsupport (σ : ℝ → ℂ) := tsupport_mul_subset_left ht_smul
    have hm0 : (m : ℝ) ≠ 0 := hφ ht_φ
    have hm_int0 : m ≠ 0 := fun h0 ↦ hm0 (by simp [h0])
    have hm_ge : (1 : ℝ) ≤ |(m : ℝ)| := by
      have h1 : (1 : ℤ) ≤ |m| := Int.one_le_abs hm_int0
      exact_mod_cast h1
    have hσ_sub : tsupport (σ : ℝ → ℂ) ⊆ tsupport (ρ : ℝ → ℝ) :=
      tsupport_comp_subset Complex.ofReal_zero (ρ : ℝ → ℝ)
    have ht_ball : (m : ℝ) ∈ Metric.closedBall (0 : ℝ) (2 / 3) := by
      rw [← ρ.tsupport_eq]
      exact hσ_sub ht_σ
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at ht_ball
    linarith
  have hβ_supp : Distribution.dsupport β ⊆ {(0 : ℝ)} := by
    have hdisj :=
      (TemperedDistribution.isVanishingOn_iff_disjoint_dsupport β
        isClosed_singleton.isOpen_compl).mp hβ_van
    exact Set.disjoint_compl_left_iff_subset.mp hdisj
  have hβ_fin1_supp :
      Distribution.dsupport
        (TemperedDistribution.toDistributionLM (TemperedDistribution.realToFin1CLE β)) ⊆
          {(0 : EuclideanSpace ℝ (Fin 1))} := by
    rw [TemperedDistribution.toDistributionLM_realToFin1CLE]
    intro x hx
    have hx0_mem : x 0 ∈ Distribution.dsupport (TemperedDistribution.toDistributionLM β) :=
      Distribution.dsupport_realToFin1CLE_subset _ hx
    rw [← TemperedDistribution.dsupport_eq_dsupport_toDistributionLM] at hx0_mem
    have hx0 : x 0 = 0 := Set.mem_singleton_iff.mp (hβ_supp hx0_mem)
    rw [Set.mem_singleton_iff]
    ext i
    fin_cases i
    exact hx0
  obtain ⟨N, c, hβ_fin1⟩ :=
    (TemperedDistribution.dsupport_toDistributionLM_subset_zero_iff _).mp hβ_fin1_supp
  have hβ_sum :
      β = ∑ j : Fin (N + 1),
        c j • (LineDeriv.lineDerivOp (1 : ℝ))^[j.1] (TemperedDistribution.delta (0 : ℝ)) := by
    have hsymm := congrArg TemperedDistribution.realToFin1CLE.symm hβ_fin1
    rw [ContinuousLinearEquiv.symm_apply_apply, map_sum] at hsymm
    rw [hsymm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, realToFin1CLE_symm_diracDeriv1D]
  have hh_sum :
      (h : 𝓢'(ℝ, ℂ)) = ∑ j : Fin (N + 1),
        c j • 𝓕⁻ ((LineDeriv.lineDerivOp (1 : ℝ))^[j.1]
          (TemperedDistribution.delta (0 : ℝ)) : 𝓢'(ℝ, ℂ)) := by
    have hinv : 𝓕⁻ (𝓕 (h : 𝓢'(ℝ, ℂ)) : 𝓢'(ℝ, ℂ)) = 𝓕⁻ β := congrArg 𝓕⁻ hβ_eq_fourier_h
    rw [FourierPair.fourierInv_fourier_eq, hβ_sum] at hinv
    rw [hinv]
    have hlin : ∀ s : Finset (Fin (N + 1)),
        𝓕⁻ (∑ j ∈ s, c j • ((LineDeriv.lineDerivOp (1 : ℝ))^[j.1]
          (TemperedDistribution.delta (0 : ℝ)) : 𝓢'(ℝ, ℂ))) =
            ∑ j ∈ s, c j • 𝓕⁻ ((LineDeriv.lineDerivOp (1 : ℝ))^[j.1]
              (TemperedDistribution.delta (0 : ℝ)) : 𝓢'(ℝ, ℂ)) := by
      intro s
      induction s using Finset.induction with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, FourierInvAdd.fourierInv_add,
          FourierInvSMul.fourierInv_smul, ih]
    exact hlin Finset.univ
  let P : Polynomial ℂ :=
    ∑ j : Fin (N + 1),
      Polynomial.C (c j * (-(2 * ↑Real.pi * Complex.I)) ^ j.1) * Polynomial.X ^ j.1
  have hP_cont : Continuous (fun x : ℝ ↦ P.eval (x : ℂ)) :=
    P.continuous.comp Complex.continuous_ofReal
  have hh_pair : ∀ φ : 𝓢(ℝ, ℂ), (h : 𝓢'(ℝ, ℂ)) φ = ∫ x : ℝ, φ x • P.eval (x : ℂ) := by
    intro φ
    rw [hh_sum]
    have heval : ∀ s : Finset (Fin (N + 1)),
        (∑ j ∈ s, c j • 𝓕⁻ ((LineDeriv.lineDerivOp (1 : ℝ))^[j.1]
          (TemperedDistribution.delta (0 : ℝ)) : 𝓢'(ℝ, ℂ))) φ =
            ∑ j ∈ s, c j * (𝓕⁻ ((LineDeriv.lineDerivOp (1 : ℝ))^[j.1]
              (TemperedDistribution.delta (0 : ℝ)) : 𝓢'(ℝ, ℂ))) φ := by
      intro s
      induction s using Finset.induction with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, smul_apply, smul_eq_mul, ih]
    rw [heval Finset.univ]
    simp_rw [fourierInv_iterate_lineDerivOp_delta_apply, ← integral_const_mul]
    let F : Fin (N + 1) → ℝ → ℂ := fun j x ↦
      c j * (φ x * (-(2 * ↑Real.pi * Complex.I) * (x : ℂ)) ^ j.1)
    have hint : ∀ j : Fin (N + 1), Integrable (F j) volume := fun j ↦ by
      have hdom : Integrable (fun x : ℝ ↦
          (‖c j‖ * (2 * Real.pi) ^ j.1) * (‖x‖ ^ j.1 * ‖φ x‖)) volume :=
        (φ.integrable_pow_mul volume j.1).const_mul _
      have hmeas : AEStronglyMeasurable (F j) volume :=
        (continuous_const.mul (φ.continuous.mul
          ((continuous_const.mul Complex.continuous_ofReal).pow j.1))).aestronglyMeasurable
      refine hdom.mono' hmeas (Filter.Eventually.of_forall fun x ↦ ?_)
      simp only [F, norm_mul, norm_pow, norm_neg, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one]
      exact le_of_eq (by ring)
    have hsum_int : ∀ s : Finset (Fin (N + 1)),
        Integrable (fun x : ℝ ↦ ∑ j ∈ s, F j x) volume ∧
          (∑ j ∈ s, ∫ x : ℝ, F j x) = ∫ x : ℝ, ∑ j ∈ s, F j x := by
      intro s
      induction s using Finset.induction with
      | empty => simp
      | insert a s ha ih =>
        refine ⟨?_, ?_⟩
        · have hfn : (fun x : ℝ ↦ ∑ j ∈ insert a s, F j x) =
              fun x : ℝ ↦ F a x + ∑ j ∈ s, F j x := by
            ext x
            exact Finset.sum_insert ha
          rw [hfn]
          exact (hint a).add ih.1
        · rw [Finset.sum_insert ha, ih.2, ← integral_add (hint a) ih.1]
          refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
          exact (Finset.sum_insert (f := fun j ↦ F j x) ha).symm
    change (∑ j : Fin (N + 1), ∫ x : ℝ, F j x) = ∫ x : ℝ, φ x • P.eval (x : ℂ)
    rw [(hsum_int Finset.univ).2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    have hevalP : P.eval (x : ℂ) =
        ∑ j : Fin (N + 1), c j * (-(2 * ↑Real.pi * Complex.I) * (x : ℂ)) ^ j.1 := by
      change (Polynomial.evalRingHom (x : ℂ)) P = _
      dsimp only [P]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change ((Polynomial.C (c j * (-(2 * (Real.pi : ℂ) * Complex.I)) ^ j.1) *
        Polynomial.X ^ j.1).eval (x : ℂ)) = _
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      rw [mul_pow]
      ring
    dsimp only [F]
    rw [hevalP, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hh_ae : (h : ℝ → ℂ) =ᵐ[volume] fun x : ℝ ↦ P.eval (x : ℂ) :=
    MeasureTheory.Lp.ae_eq_of_toTemperedDistribution_apply_eq h hP_cont.locallyIntegrable hh_pair
  have hP_memLp : MemLp (fun x : ℝ ↦ P.eval (x : ℂ)) q (volume : Measure ℝ) :=
    (Lp.memLp h).ae_eq hh_ae
  have hP0 : P = 0 := eq_zero_of_polynomial_memLp hq.out hq_top hP_memLp
  have hh0 : h = 0 := by
    apply Lp.ext
    refine hh_ae.trans ?_
    filter_upwards [Lp.coeFn_zero ℂ q (volume : Measure ℝ)] with x hx
    rw [hP0, Polynomial.eval_zero, hx]
    rfl
  have hβ0 : β = 0 := by
    rw [← hβ_eq_fourier_h, hh0, MeasureTheory.Lp.toTemperedDistribution_zero,
      FourierTransform.fourier_zero]
  intro φ hφ
  have hsmul_eq : SchwartzMap.smulLeftCLM ℂ (σ : ℝ → ℂ) φ = φ := by
    ext t
    have happ := congrFun (SchwartzMap.smulLeftCLM_apply σ.hasTemperateGrowth φ) t
    change (SchwartzMap.smulLeftCLM ℂ (σ : ℝ → ℂ) φ) t = φ t
    rw [happ, smul_eq_mul]
    by_cases ht : t ∈ Set.Ioo (-1 / 3 : ℝ) (1 / 3)
    · have ht_ball : t ∈ Metric.closedBall (0 : ℝ) (1 / 3) := by
        rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le]
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hρ1 : ρ t = 1 := ρ.one_of_mem_closedBall ht_ball
      have hσ1 : σ t = 1 := by
        rw [TestFunction.toSchwartzCLM_apply]
        change (ρ t : ℂ) = 1
        simp [hρ1]
      rw [hσ1, one_mul]
    · have ht_not : t ∉ tsupport (φ : ℝ → ℂ) := fun hmem ↦ ht (hφ hmem)
      have hφ0 : φ t = 0 := image_eq_zero_of_notMem_tsupport ht_not
      rw [hφ0, mul_zero]
  calc (𝓕 α) φ
      = (𝓕 α) (SchwartzMap.smulLeftCLM ℂ (σ : ℝ → ℂ) φ) := by rw [hsmul_eq]
    _ = β φ := (TemperedDistribution.smulLeftCLM_apply_apply _ _ _).symm
    _ = 0 := by rw [hβ0]; rfl

/-- **Integer-shift reduction of condition `(ii)`**: if `g ∈ L^q(ℝ)` (`1 ≤ q < ∞`) has
distributional Fourier support contained in `ℤ`, then no integer `k : ℤ` lies in
`dsupport (𝓕 g)`. -/
private lemma intCast_notMem_dsupport_fourier_of_subset_int
    {q : ℝ≥0∞} [hq : Fact (1 ≤ q)] (hq_top : q ≠ ⊤) (g : Lp ℂ q (volume : Measure ℝ))
    (hsupp : Distribution.dsupport (𝓕 (g : 𝓢'(ℝ, ℂ)) : 𝓢'(ℝ, ℂ)) ⊆
      Set.range (Int.cast : ℤ → ℝ))
    (k : ℤ) :
    (k : ℝ) ∉ Distribution.dsupport (𝓕 (g : 𝓢'(ℝ, ℂ)) : 𝓢'(ℝ, ℂ)) := by
  let m : ℝ → ℂ := fun x ↦ Complex.exp (-2 * Real.pi * Complex.I * (k : ℝ) * x)
  have hm_cont : Continuous m := by
    unfold m
    fun_prop
  have hm_norm : ∀ x : ℝ, ‖m x‖ = 1 := fun x ↦ by
    have hexp : m x = Complex.exp (((-2 * Real.pi * (k : ℝ) * x : ℝ) : ℂ) * Complex.I) := by
      dsimp only [m]
      congr 1
      push_cast
      ring
    rw [hexp, Complex.norm_exp_ofReal_mul_I]
  have hgk_mem : MemLp (fun x : ℝ ↦ m x * g x) q (volume : Measure ℝ) := by
    refine (Lp.memLp g).of_le_mul (c := 1)
      (hm_cont.aestronglyMeasurable.mul (Lp.aestronglyMeasurable g))
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [norm_mul, hm_norm x]
  let gk : Lp ℂ q (volume : Measure ℝ) := hgk_mem.toLp (fun x : ℝ ↦ m x * g x)
  have hfourier_gk : ∀ φ : 𝓢(ℝ, ℂ),
      (𝓕 (gk : 𝓢'(ℝ, ℂ)) : 𝓢'(ℝ, ℂ)) φ =
        (𝓕 (g : 𝓢'(ℝ, ℂ)) : 𝓢'(ℝ, ℂ)) (SchwartzMap.compSubConstCLM ℂ (k : ℝ) φ) := by
    intro φ
    rw [TemperedDistribution.fourier_apply, TemperedDistribution.fourier_apply,
      MeasureTheory.Lp.toTemperedDistribution_apply,
      MeasureTheory.Lp.toTemperedDistribution_apply]
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp hgk_mem] with x hx
    rw [hx, fourier_compSubConstCLM_apply, smul_eq_mul, smul_eq_mul]
    ring
  have hgk_van_compl :
      Distribution.IsVanishingOn (𝓕 (gk : 𝓢'(ℝ, ℂ)) : 𝓢'(ℝ, ℂ))
        ((Set.range (Int.cast : ℤ → ℝ))ᶜ) := by
    intro φ hφ
    rw [hfourier_gk]
    refine TemperedDistribution.apply_eq_zero_of_disjoint_dsupport ?_
    rw [Set.disjoint_left]
    intro t ht_tr ht_g
    obtain ⟨n, rfl⟩ := hsupp ht_g
    have hfn : (SchwartzMap.compSubConstCLM ℂ (k : ℝ) φ : ℝ → ℂ) =
        (φ : ℝ → ℂ) ∘ (Homeomorph.subRight (k : ℝ)) := rfl
    rw [hfn, tsupport_comp_eq_preimage] at ht_tr
    have hnk : (n : ℝ) - (k : ℝ) ∈ (Set.range (Int.cast : ℤ → ℝ))ᶜ := hφ ht_tr
    exact hnk ⟨n - k, by push_cast; ring⟩
  have hgk_supp :
      Distribution.dsupport (𝓕 (gk : 𝓢'(ℝ, ℂ)) : 𝓢'(ℝ, ℂ)) ⊆ Set.range (Int.cast : ℤ → ℝ) := by
    have hopen : IsOpen ((Set.range (Int.cast : ℤ → ℝ))ᶜ) :=
      Int.isClosedEmbedding_coe_real.isClosed_range.isOpen_compl
    have hdisj :=
      (TemperedDistribution.isVanishingOn_iff_disjoint_dsupport _ hopen).mp hgk_van_compl
    exact Set.disjoint_compl_left_iff_subset.mp hdisj
  have hgk_van0 :
      Distribution.IsVanishingOn (𝓕 (gk : 𝓢'(ℝ, ℂ)) : 𝓢'(ℝ, ℂ))
        (Set.Ioo (-1 / 3 : ℝ) (1 / 3)) :=
    isVanishingOn_Ioo_zero_of_dsupport_fourier_subset_int hq_top gk hgk_supp
  have hg_van_k :
      Distribution.IsVanishingOn (𝓕 (g : 𝓢'(ℝ, ℂ)) : 𝓢'(ℝ, ℂ))
        (Set.Ioo ((k : ℝ) - 1 / 3) ((k : ℝ) + 1 / 3)) := by
    intro ψ hψ
    let φ : 𝓢(ℝ, ℂ) := SchwartzMap.compSubConstCLM ℂ (-(k : ℝ)) ψ
    have hcomp : SchwartzMap.compSubConstCLM ℂ (k : ℝ) φ = ψ := by
      ext t
      simp [φ]
    have hφ_supp : tsupport (φ : ℝ → ℂ) ⊆ Set.Ioo (-1 / 3 : ℝ) (1 / 3) := by
      have hfn : (φ : ℝ → ℂ) = (ψ : ℝ → ℂ) ∘ (Homeomorph.subRight (-(k : ℝ))) := rfl
      rw [hfn, tsupport_comp_eq_preimage]
      intro s hs
      have hs' : s - -(k : ℝ) ∈ Set.Ioo ((k : ℝ) - 1 / 3) ((k : ℝ) + 1 / 3) := hψ hs
      exact ⟨by linarith [hs'.1], by linarith [hs'.2]⟩
    rw [← hcomp, ← hfourier_gk φ]
    exact hgk_van0 φ hφ_supp
  have hdisj_k :=
    (TemperedDistribution.isVanishingOn_iff_disjoint_dsupport _ isOpen_Ioo).mp hg_van_k
  have hk_mem : (k : ℝ) ∈ Set.Ioo ((k : ℝ) - 1 / 3) ((k : ℝ) + 1 / 3) :=
    ⟨by linarith, by linarith⟩
  exact Set.disjoint_left.mp hdisj_k hk_mem

/-! ### Main admissibility theorem for `L^p(ℝ)` -/

/-- For every `1 < p < ∞`, the Lebesgue space `L^p(ℝ)` equipped with the canonical Schwartz
embedding `SchwartzMap.toLpCLM` satisfies conditions `(i)` and `(ii)` of
`IsAdmissibleTranslateSpace`. -/
theorem lp_isAdmissibleTranslateSpace {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)] :
    IsAdmissibleTranslateSpace (MeasureTheory.Lp ℂ (ENNReal.ofReal p) MeasureTheory.volume)
      (SchwartzMap.toLpCLM ℂ ℂ (ENNReal.ofReal p) MeasureTheory.volume) where
  denseRange_embed := SchwartzMap.denseRange_toLpCLM ENNReal.ofReal_ne_top
  eq_zero_of_dsupport_fourier_subset_int := by
    intro Λ hsupp
    let p_enn : ℝ≥0∞ := ENNReal.ofReal p
    let q : ℝ := p / (p - 1)
    let q_enn : ℝ≥0∞ := ENNReal.ofReal q
    have hp_pos : 0 < p := zero_lt_one.trans hp
    have hp_sub_pos : 0 < p - 1 := sub_pos.mpr hp
    have hq_gt_one : 1 < q := (one_lt_div hp_sub_pos).mpr (by linarith)
    have hq_pos : 0 < q := zero_lt_one.trans hq_gt_one
    have hp1_enn : 1 < p_enn := ENNReal.one_lt_ofReal.mpr hp
    have hp_top : p_enn ≠ ⊤ := ENNReal.ofReal_ne_top
    have hq_top : q_enn ≠ ⊤ := ENNReal.ofReal_ne_top
    have hq_fact : Fact (1 ≤ q_enn) := ⟨ENNReal.one_le_ofReal.mpr hq_gt_one.le⟩
    have hconj : q_enn.HolderConjugate p_enn := by
      rw [ENNReal.holderConjugate_iff, ← ENNReal.ofReal_inv_of_pos hq_pos,
        ← ENNReal.ofReal_inv_of_pos hp_pos,
        ← ENNReal.ofReal_add (inv_nonneg.mpr hq_pos.le) (inv_nonneg.mpr hp_pos.le)]
      have hsum : q⁻¹ + p⁻¹ = 1 := by
        dsimp only [q]
        field_simp [hp_pos.ne', hp_sub_pos.ne']
        ring
      rw [hsum, ENNReal.ofReal_one]
    let dualEq := MeasureTheory.Lp.dualEquiv ℂ (volume : Measure ℝ) q_enn p_enn hp1_enn hp_top
    let g : Lp ℂ q_enn (volume : Measure ℝ) := dualEq.symm Λ
    have hα_eq :
        ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (.id ℂ) 𝓢(ℝ, ℂ) ℂ
          (Λ.comp (SchwartzMap.toLpCLM ℂ ℂ p_enn (volume : Measure ℝ))) =
            (g : 𝓢'(ℝ, ℂ)) := by
      ext φ
      change Λ (SchwartzMap.toLpCLM ℂ ℂ p_enn (volume : Measure ℝ) φ) = (g : 𝓢'(ℝ, ℂ)) φ
      rw [SchwartzMap.toLpCLM_apply,
        ← MeasureTheory.Lp.integral_dualEquiv_symm_mul (p := q_enn) hp1_enn hp_top,
        MeasureTheory.Lp.toTemperedDistribution_apply]
      refine integral_congr_ae ?_
      filter_upwards [φ.coeFn_toLp p_enn (volume : Measure ℝ)] with x hx
      rw [hx, smul_eq_mul, mul_comm]
    rw [hα_eq] at hsupp
    have hsupp_empty : Distribution.dsupport (𝓕 (g : 𝓢'(ℝ, ℂ)) : 𝓢'(ℝ, ℂ)) = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.mpr fun t ht ↦ ?_
      obtain ⟨k, rfl⟩ := hsupp ht
      exact intCast_notMem_dsupport_fourier_of_subset_int hq_top g hsupp k ht
    have hfourier_zero : (𝓕 (g : 𝓢'(ℝ, ℂ)) : 𝓢'(ℝ, ℂ)) = 0 :=
      (TemperedDistribution.dsupport_eq_empty_iff _).mp hsupp_empty
    have hg_dist_zero : (g : 𝓢'(ℝ, ℂ)) = 0 := by
      have hinv := congrArg (𝓕⁻ : 𝓢'(ℝ, ℂ) → 𝓢'(ℝ, ℂ)) hfourier_zero
      rw [FourierPair.fourierInv_fourier_eq, FourierTransform.fourierInv_zero] at hinv
      exact hinv
    have hg0 : g = 0 := by
      have hker :
          g ∈ (MeasureTheory.Lp.toTemperedDistributionCLM ℂ (volume : Measure ℝ) q_enn).ker := by
        rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
          MeasureTheory.Lp.toTemperedDistributionCLM_apply]
        exact hg_dist_zero
      rw [MeasureTheory.Lp.ker_toTemperedDistributionCLM_eq_bot] at hker
      exact hker
    exact dualEq.symm.map_eq_zero_iff.mp hg0

/-- Unconditional admissibility of the Hilbert space `L^2(ℝ)` equipped with
`SchwartzMap.toLpCLM`. -/
theorem lp_two_isAdmissibleTranslateSpace :
    IsAdmissibleTranslateSpace
      (MeasureTheory.Lp ℂ (2 : ℝ≥0∞) (MeasureTheory.volume : MeasureTheory.Measure ℝ))
      (SchwartzMap.toLpCLM ℂ ℂ (2 : ℝ≥0∞) (MeasureTheory.volume : MeasureTheory.Measure ℝ)) := by
  have hfact : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) := ⟨by norm_num⟩
  have h2 : ENNReal.ofReal (2 : ℝ) = (2 : ℝ≥0∞) := by norm_num
  convert lp_isAdmissibleTranslateSpace (p := 2) (by norm_num) <;> exact h2.symm

/-- For every `p : ℝ≥0∞` with `1 < p` and `p ≠ ⊤`, the Lebesgue space `L^p(ℝ)` equipped with
`SchwartzMap.toLpCLM` satisfies `IsAdmissibleTranslateSpace`. -/
theorem lp_ennreal_isAdmissibleTranslateSpace {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p)
    (hp_top : p ≠ ⊤) :
    IsAdmissibleTranslateSpace
      (MeasureTheory.Lp ℂ p (MeasureTheory.volume : MeasureTheory.Measure ℝ))
      (SchwartzMap.toLpCLM ℂ ℂ p (MeasureTheory.volume : MeasureTheory.Measure ℝ)) := by
  have htoReal : 1 < p.toReal := by
    have h1 := (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp_top).mpr hp
    simpa using h1
  have hofReal : ENNReal.ofReal p.toReal = p := ENNReal.ofReal_toReal hp_top
  have hfact : Fact (1 ≤ ENNReal.ofReal p.toReal) := ⟨by rw [hofReal]; exact Fact.out⟩
  convert lp_isAdmissibleTranslateSpace htoReal <;> exact hofReal.symm

/-! ### Completeness of translates in admissible spaces and in `L^p(ℝ)` -/

/-- If a tempered distribution on `ℝ` annihilates the flat Schwartz submodule `I0`, then its
distributional support is contained in `ℤ`. -/
private lemma dsupport_subset_range_intCast_of_eq_zero_on_I0
    {β : 𝓢'(ℝ, ℂ)} (hβ : ∀ ψ ∈ I0, β ψ = 0) :
    Distribution.dsupport β ⊆ Set.range (Int.cast : ℤ → ℝ) := by
  have hopen : IsOpen ((Set.range (Int.cast : ℤ → ℝ))ᶜ) :=
    isClosed_range_intCast.isOpen_compl
  have hvan : Distribution.IsVanishingOn β ((Set.range (Int.cast : ℤ → ℝ))ᶜ) := by
    intro φ hφ
    have hdisj : Disjoint (tsupport (φ : ℝ → ℂ)) (Set.range (Int.cast : ℤ → ℝ)) :=
      Set.disjoint_left.mpr fun _ hx hy ↦ hφ hx hy
    have hmem : φ ∈ I0 := by
      rw [I0_def]
      exact SchwartzMap.mem_flatSubmodule_of_disjoint_tsupport hdisj
    exact hβ φ hmem
  have hdisj := (TemperedDistribution.isVanishingOn_iff_disjoint_dsupport β hopen).mp hvan
  exact Set.disjoint_compl_left_iff_subset.mp hdisj

/-- In every admissible translate space `X`, the embedded Fourier image of the flat Schwartz
subspace `I0` is dense in `X`. -/
theorem dense_fourierImage_I0_of_admissible {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [CompleteSpace X] {ι : 𝓢(ℝ, ℂ) →L[ℂ] X}
    (hX : IsAdmissibleTranslateSpace X ι) :
    Dense (Set.range fun ψ : I0 ↦ ι (𝓕 ψ.1)) := by
  let L : 𝓢(ℝ, ℂ) →ₗ[ℂ] X :=
    ι.toLinearMap.comp (SchwartzMap.fourierTransformCLM ℂ).toLinearMap
  let M : Submodule ℂ X := I0.map L
  have hrange : (Set.range fun ψ : I0 ↦ ι (𝓕 ψ.1)) = (M : Set X) := by
    ext x
    simp only [Set.mem_range, Subtype.exists, SetLike.mem_coe, Submodule.mem_map, L, M,
      LinearMap.coe_comp, ContinuousLinearMap.coe_coe, Function.comp_apply,
      SchwartzMap.fourierTransformCLM_apply]
    exact ⟨fun ⟨a, ha, h⟩ ↦ ⟨a, ha, h⟩, fun ⟨a, ha, h⟩ ↦ ⟨a, ha, h⟩⟩
  rw [hrange]
  intro x
  rw [← M.topologicalClosure_coe, SetLike.mem_coe,
    Submodule.mem_topologicalClosure_iff_forall_dual_eq_zero]
  intro Λ hΛ
  let α : 𝓢'(ℝ, ℂ) :=
    ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (.id ℂ) 𝓢(ℝ, ℂ) ℂ (Λ.comp ι)
  have hfourier_zero : ∀ ψ ∈ I0, (𝓕 α : 𝓢'(ℝ, ℂ)) ψ = 0 := by
    intro ψ hψ
    rw [TemperedDistribution.fourier_apply]
    change Λ (ι (𝓕 ψ)) = 0
    have hmem : ι (𝓕 ψ) ∈ M := by
      refine Submodule.mem_map.mpr ⟨ψ, hψ, ?_⟩
      simp [L, SchwartzMap.fourierTransformCLM_apply]
    exact hΛ (ι (𝓕 ψ)) hmem
  have hsupp : Distribution.dsupport (𝓕 α : 𝓢'(ℝ, ℂ)) ⊆ Set.range (Int.cast : ℤ → ℝ) :=
    dsupport_subset_range_intCast_of_eq_zero_on_I0 hfourier_zero
  have hΛ0 : Λ = 0 := hX.eq_zero_of_dsupport_fourier_subset_int Λ hsupp
  simp [hΛ0]

/-- If the tail weighted exponential system `{weightedExpI0 φ (lam n) | n > N}` spans a dense
subspace of `I0`, then the corresponding Schwartz translates of `𝓕 φ.1` have dense linear span in
every admissible translate space `X`. -/
theorem complete_translates_of_complete_weighted_exponentials
    {lam : ℕ → ℝ} {φ : I0} {N : ℕ}
    (hdense : Dense (Submodule.span ℂ
      (Set.range fun n : {n : ℕ // N < n} ↦ weightedExpI0 φ (lam n.1)) : Set I0))
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    {ι : 𝓢(ℝ, ℂ) →L[ℂ] X} (hX : IsAdmissibleTranslateSpace X ι) :
    Dense (Submodule.span ℂ
      (Set.range fun n : {n : ℕ // N < n} ↦
        ι (SchwartzMap.compSubConstCLM ℂ (lam n.1) (𝓕 φ.1))) : Set X) := by
  let T : I0 →L[ℂ] X := (ι.comp (SchwartzMap.fourierTransformCLM ℂ)).comp I0.subtypeL
  have hT_apply : ∀ ψ : I0, T ψ = ι (𝓕 ψ.1) := fun ψ ↦ by
    simp [T, SchwartzMap.fourierTransformCLM_apply]
  have hT_dense : DenseRange T := by
    have hT_fn : (T : I0 → X) = fun ψ : I0 ↦ ι (𝓕 ψ.1) := funext hT_apply
    rw [DenseRange, hT_fn]
    exact dense_fourierImage_I0_of_admissible hX
  have himage :
      T '' (Submodule.span ℂ
        (Set.range fun n : {n : ℕ // N < n} ↦ weightedExpI0 φ (lam n.1)) : Set I0) =
      (Submodule.span ℂ
        (Set.range fun n : {n : ℕ // N < n} ↦
          ι (SchwartzMap.compSubConstCLM ℂ (lam n.1) (𝓕 φ.1))) : Set X) := by
    change ⇑T.toLinearMap '' _ = _
    rw [← Submodule.map_coe T.toLinearMap, LinearMap.map_span]
    congr 2
    rw [← Set.range_comp]
    ext x
    constructor <;> rintro ⟨n, rfl⟩ <;> refine ⟨n, ?_⟩
    · simp [Function.comp_apply, hT_apply, fourier_weightedExpI0]
    · simp [Function.comp_apply, hT_apply, fourier_weightedExpI0]
  rw [← himage]
  exact hT_dense.dense_image T.continuous hdense

/-- Existence of a sequence `lam : ℕ → ℝ` satisfying `lam n - n → 0` and a Schwartz function
`f : 𝓢(ℝ, ℂ)` whose tail translates `{f(· - lam n) | n > N}` have dense linear span in every
admissible translate space `X`. -/
theorem exists_complete_translates_admissible :
    ∃ (lam : ℕ → ℝ) (f : 𝓢(ℝ, ℂ)),
      Filter.Tendsto (fun n : ℕ ↦ lam n - (n : ℝ)) Filter.atTop (𝓝 0) ∧
      ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
        (ι : 𝓢(ℝ, ℂ) →L[ℂ] X),
        IsAdmissibleTranslateSpace X ι →
        ∀ N : ℕ, Dense (Submodule.span ℂ
          (Set.range fun n : {n : ℕ // N < n} ↦
            ι (SchwartzMap.compSubConstCLM ℂ (lam n.1) f)) : Set X) := by
  obtain ⟨lam, φ, hlam, hdense⟩ := exists_complete_weighted_exponentials_I0
  refine ⟨lam, 𝓕 φ.1, hlam, fun X _ _ _ ι hX N ↦ ?_⟩
  exact complete_translates_of_complete_weighted_exponentials (hdense N) hX

/-- Existence of a sequence `lam : ℕ → ℝ` satisfying `lam n - n → 0` and a Schwartz function
`f : 𝓢(ℝ, ℂ)` whose tail translates `{f(· - lam n) | n > N}` have dense linear span in `L^p(ℝ)`
for every `1 < p < ∞` and every `N : ℕ`. -/
theorem exists_complete_translates_Lp :
    ∃ (lam : ℕ → ℝ) (f : 𝓢(ℝ, ℂ)),
      Filter.Tendsto (fun n : ℕ ↦ lam n - (n : ℝ)) Filter.atTop (𝓝 0) ∧
      ∀ (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)], 1 < p → ∀ (N : ℕ),
        Dense (Submodule.span ℂ
          (Set.range fun n : {n : ℕ // N < n} ↦
            (SchwartzMap.compSubConstCLM ℂ (lam n.1) f).toLp
              (ENNReal.ofReal p) (MeasureTheory.volume : MeasureTheory.Measure ℝ)) :
          Set (MeasureTheory.Lp ℂ (ENNReal.ofReal p)
            (MeasureTheory.volume : MeasureTheory.Measure ℝ))) := by
  obtain ⟨lam, f, hlam, hcomp⟩ := exists_complete_translates_admissible.{0}
  refine ⟨lam, f, hlam, fun p _ hp N ↦ ?_⟩
  simpa only [SchwartzMap.toLpCLM_apply] using
    hcomp (MeasureTheory.Lp ℂ (ENNReal.ofReal p) (MeasureTheory.volume : MeasureTheory.Measure ℝ))
      (SchwartzMap.toLpCLM ℂ ℂ (ENNReal.ofReal p)
        (MeasureTheory.volume : MeasureTheory.Measure ℝ))
      (lp_isAdmissibleTranslateSpace hp) N

/-- Existence of a sequence `lam : ℕ → ℝ` satisfying `lam n - n → 0` and a Schwartz function
`f : 𝓢(ℝ, ℂ)` whose tail translates `{f(· - lam n) | n > N}` have dense linear span in
`MeasureTheory.Lp ℂ p volume` for every `p : ℝ≥0∞` with `1 < p < ⊤` and every `N : ℕ`. -/
theorem exists_complete_translates_Lp_ennreal :
    ∃ (lam : ℕ → ℝ) (f : 𝓢(ℝ, ℂ)),
      Filter.Tendsto (fun n : ℕ ↦ lam n - (n : ℝ)) Filter.atTop (𝓝 0) ∧
      ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], 1 < p → p ≠ ⊤ → ∀ (N : ℕ),
        Dense (Submodule.span ℂ
          (Set.range fun n : {n : ℕ // N < n} ↦
            (SchwartzMap.compSubConstCLM ℂ (lam n.1) f).toLp p
              (MeasureTheory.volume : MeasureTheory.Measure ℝ)) :
          Set (MeasureTheory.Lp ℂ p (MeasureTheory.volume : MeasureTheory.Measure ℝ))) := by
  obtain ⟨lam, f, hlam, hcomp⟩ := exists_complete_translates_admissible.{0}
  refine ⟨lam, f, hlam, fun p _ hp hp_top N ↦ ?_⟩
  simpa only [SchwartzMap.toLpCLM_apply] using
    hcomp (MeasureTheory.Lp ℂ p (MeasureTheory.volume : MeasureTheory.Measure ℝ))
      (SchwartzMap.toLpCLM ℂ ℂ p (MeasureTheory.volume : MeasureTheory.Measure ℝ))
      (lp_ennreal_isAdmissibleTranslateSpace hp hp_top) N

/-- Almost-everywhere pointwise formula for the `L^p(ℝ)` embedding of a translated Schwartz
function `(SchwartzMap.compSubConstCLM ℂ a f).toLp q volume`. -/
theorem coeFn_compSubConstCLM_toLp (f : 𝓢(ℝ, ℂ)) (a : ℝ) (q : ℝ≥0∞) :
    ((SchwartzMap.compSubConstCLM ℂ a f).toLp q
      (MeasureTheory.volume : MeasureTheory.Measure ℝ) : ℝ → ℂ) =ᵐ[MeasureTheory.volume]
        fun x : ℝ ↦ f (x - a) := by
  filter_upwards [(SchwartzMap.compSubConstCLM ℂ a f).coeFn_toLp q
    (MeasureTheory.volume : MeasureTheory.Measure ℝ)] with x hx
  simpa [SchwartzMap.compSubConstCLM_apply] using hx

/-- Any sequence `lam : ℕ → ℝ` satisfying `lam n - n → 0` has a tail `{lam n | n > N₀}` of
strictly positive reals that is uniformly discrete with minimum separation at least `1 / 2`. -/
theorem exists_uniformly_discrete_tail_of_tendsto_sub_nat {lam : ℕ → ℝ}
    (hlam : Filter.Tendsto (fun n : ℕ ↦ lam n - (n : ℝ)) Filter.atTop (𝓝 0)) :
    ∃ N₀ : ℕ, (∀ n : ℕ, N₀ < n → 0 < lam n) ∧
      ∀ m n : ℕ, N₀ < m → N₀ < n → m ≠ n → (1 / 2 : ℝ) ≤ |lam m - lam n| := by
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hlam (1 / 4) (by positivity)
  refine ⟨N₀, fun n hn ↦ ?_, fun m n hm hn hne ↦ ?_⟩
  · have hdist : |lam n - (n : ℝ)| < 1 / 4 := by
      simpa [Real.dist_eq] using hN₀ n hn.le
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_of_lt hn
    linarith [(abs_lt.mp hdist).1]
  · have hm_dist : |lam m - (m : ℝ)| < 1 / 4 := by
      simpa [Real.dist_eq] using hN₀ m hm.le
    have hn_dist : |lam n - (n : ℝ)| < 1 / 4 := by
      simpa [Real.dist_eq] using hN₀ n hn.le
    have hmn_ge : (1 : ℝ) ≤ |(m : ℝ) - (n : ℝ)| := by
      rcases lt_trichotomy m n with hlt | rfl | hgt
      · have hle : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
        rw [abs_of_nonpos (by linarith)]
        linarith
      · exact (hne rfl).elim
      · have hle : (n : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
        rw [abs_of_nonneg (by linarith)]
        linarith
    have htri : |(m : ℝ) - (n : ℝ)| ≤
        |lam m - lam n| + |lam m - (m : ℝ)| + |lam n - (n : ℝ)| := by
      have hsplit : (m : ℝ) - (n : ℝ) =
          (lam m - lam n) - (lam m - (m : ℝ)) + (lam n - (n : ℝ)) := by ring
      calc |(m : ℝ) - (n : ℝ)|
          = |(lam m - lam n) - (lam m - (m : ℝ)) + (lam n - (n : ℝ))| := by rw [hsplit]
        _ ≤ |(lam m - lam n) - (lam m - (m : ℝ))| + |lam n - (n : ℝ)| := abs_add_le _ _
        _ ≤ |lam m - lam n| + |lam m - (m : ℝ)| + |lam n - (n : ℝ)| := by
            linarith [abs_sub (lam m - lam n) (lam m - (m : ℝ))]
    linarith

end Papers.arxiv_2401_15588
