module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timon Ruben Weinmann, "The Coherent State
   Transform and an Application to the Hyperbolic Laplacian", arXiv:2406.16657 (v2),
   https://arxiv.org/abs/2406.16657v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_16657.HyperbolicTransform

import Papers.arxiv_2406_16657.HyperbolicTransformContDiff
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Sobolev.W1p.Density

/-!
# Coherent State Transform Quadratic-Form Identities (Lemmas 3.3 and 3.4)

Formalization of `Lemma 3.3` and `Lemma 3.4` of Timon Ruben Weinmann, *The Coherent State
Transform and an Application to the Hyperbolic Laplacian* (`arXiv:2406.16657v2`), extending the
phase-space quadratic-form identities for `Φ^* ξ₁² Φ` to `H¹(ℝⁿ⁺¹)` and `Φ^* e^{2y₁} |\tilde{ξ}|² Φ`
to compactly supported `H¹(ℝⁿ⁺¹)` functions via `W^{1,2}` density under standard Lean axioms.

## Source correspondence

- **Section 3.3 (`main.tex` lines `372–446`)** (`arXiv:2406.16657v2`):
  - `integrable_xi0_sq_norm_coherentTransform`, `integral_xi0_sq_norm_coherentTransform`:
    `Lemma 3.3` (`main.tex` lines `372–375`, proof at lines `376–404`).
  - `integrable_exp_xiTilde_sq_norm_coherentTransform`,
    `integral_exp_xiTilde_sq_norm_coherentTransform`:
    `Lemma 3.4` (`main.tex` lines `405–410`, proof at lines `411–446`).
  - `coherentTransform_quadraticForm_nonvacuity_witness`: unconditional joint-hypothesis
    non-vacuity witness for `Lemma 3.3` and `Lemma 3.4`.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Set Topology TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace

namespace Papers.arxiv_2406_16657

/-! ### Section 3.3: Sobolev Density Extensions (Lemmas 3.3 and 3.4) -/

section HyperbolicTransformAndUpperBound

private abbrev ℝE (n : ℕ) := EuclideanSpace ℝ (Fin (n + 1))

private abbrev w1pTopOf {n : ℕ} (φ : 𝓓((⊤ : Opens (ℝE n)), ℝ)) :
    TauCeti.W1p volume (⊤ : Opens (ℝE n)) 2 :=
  TauCeti.W1p.ofTestFunctionₗ volume (⊤ : Opens (ℝE n)) 2 φ

private lemma w1pTopOf_sub {n : ℕ} (φ₁ φ₂ : 𝓓((⊤ : Opens (ℝE n)), ℝ)) :
    w1pTopOf (φ₁ - φ₂) = w1pTopOf φ₁ - w1pTopOf φ₂ :=
  map_sub (TauCeti.W1p.ofTestFunctionₗ volume (⊤ : Opens (ℝE n)) 2) φ₁ φ₂

private lemma l2_norm_sq_eq_integral_norm {α F : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup F] (u : Lp F 2 μ) :
    ‖u‖ ^ 2 = ∫ x, ‖(u : α → F) x‖ ^ 2 ∂μ := by
  rw [Lp.norm_def,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      (Lp.aestronglyMeasurable u),
    integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _)
      ((Lp.memLp u).integrable_norm_pow two_ne_zero).aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, one_div]
  rw [← ENNReal.toReal_pow, ← ENNReal.rpow_natCast _ 2, ← ENNReal.rpow_mul,
    show (2 : ℝ)⁻¹ * ((2 : ℕ) : ℝ) = 1 by norm_num, ENNReal.rpow_one]
  congr 2; ext x; rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ENNReal.rpow_two]

private lemma l2_norm_sq_real {α : Type*} [MeasurableSpace α] {μ : Measure α} (u : Lp ℝ 2 μ) :
    ‖u‖ ^ 2 = ∫ x, (u x) ^ 2 ∂μ := by
  rw [l2_norm_sq_eq_integral_norm]
  exact integral_congr_ae (.of_forall fun _ ↦ by simp only [Real.norm_eq_abs, sq_abs])

private lemma memLp_gradCoord {n : ℕ} (u : TauCeti.W1p volume (⊤ : Opens (ℝE n)) 2)
    (i : Fin (n + 1)) : MemLp (fun x ↦ TauCeti.W1p.gradient u x i) 2 (volume : Measure (ℝE n)) := by
  have hg : MemLp (TauCeti.W1p.gradient u : ℝE n → ℝE n) 2 volume := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using Lp.memLp (TauCeti.W1p.gradient u)
  exact hg.of_le ((EuclideanSpace.proj i).continuous.comp_aestronglyMeasurable
    hg.aestronglyMeasurable) (.of_forall fun x ↦ PiLp.norm_apply_le (TauCeti.W1p.gradient u x) i)

private def gradCoordLp {n : ℕ} (i : Fin (n + 1))
    (u : TauCeti.W1p volume (⊤ : Opens (ℝE n)) 2) : Lp ℝ 2 (volume : Measure (ℝE n)) :=
  (memLp_gradCoord u i).toLp (fun x ↦ TauCeti.W1p.gradient u x i)

private lemma coeFn_gradCoordLp {n : ℕ} (i : Fin (n + 1))
    (u : TauCeti.W1p volume (⊤ : Opens (ℝE n)) 2) :
    (gradCoordLp i u : ℝE n → ℝ) =ᵐ[volume] fun x ↦ TauCeti.W1p.gradient u x i :=
  (memLp_gradCoord u i).coeFn_toLp

private lemma integrable_gradCoord_sq {n : ℕ} (i : Fin (n + 1))
    (u : TauCeti.W1p volume (⊤ : Opens (ℝE n)) 2) :
    Integrable (fun x ↦ (TauCeti.W1p.gradient u x i) ^ 2) volume :=
  (memLp_gradCoord u i).integrable_sq

private lemma norm_sq_gradCoordLp {n : ℕ} (i : Fin (n + 1))
    (u : TauCeti.W1p volume (⊤ : Opens (ℝE n)) 2) :
    ‖gradCoordLp i u‖ ^ 2 = ∫ x, (TauCeti.W1p.gradient u x i) ^ 2 := by
  rw [l2_norm_sq_real]
  exact integral_congr_ae ((coeFn_gradCoordLp i u).mono fun x hx ↦ by dsimp only; rw [hx])

private lemma norm_gradCoordLp_le {n : ℕ} (i : Fin (n + 1))
    (u : TauCeti.W1p volume (⊤ : Opens (ℝE n)) 2) : ‖gradCoordLp i u‖ ≤ ‖u‖ := by
  have hgrad_sq : ∫ x, ‖TauCeti.W1p.gradient u x‖ ^ 2 = ‖TauCeti.W1p.gradient u‖ ^ 2 := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using
      TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq u
  have hgi : Integrable (fun x ↦ ‖TauCeti.W1p.gradient u x‖ ^ 2) volume := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using
      (Lp.memLp (TauCeti.W1p.gradient u)).integrable_norm_pow two_ne_zero
  refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
  calc ‖gradCoordLp i u‖ ^ 2
      = ∫ x, (TauCeti.W1p.gradient u x i) ^ 2 := norm_sq_gradCoordLp i u
    _ ≤ ∫ x, ‖TauCeti.W1p.gradient u x‖ ^ 2 :=
        integral_mono (integrable_gradCoord_sq i u) hgi fun x ↦ by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _)
            (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (TauCeti.W1p.gradient u x) i) 2
    _ = ‖TauCeti.W1p.gradient u‖ ^ 2 := hgrad_sq
    _ ≤ ‖u‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (TauCeti.W1p.norm_gradient_le u) 2

private lemma gradCoordLp_sub {n : ℕ} (i : Fin (n + 1))
    (u v : TauCeti.W1p volume (⊤ : Opens (ℝE n)) 2) :
    gradCoordLp i (u - v) = gradCoordLp i u - gradCoordLp i v := by
  refine Lp.ext ?_
  have hgsub : (TauCeti.W1p.gradient (u - v) : ℝE n → ℝE n) =ᵐ[volume]
      (TauCeti.W1p.gradient u : ℝE n → ℝE n) - (TauCeti.W1p.gradient v : ℝE n → ℝE n) := by
    have h := Lp.coeFn_sub (TauCeti.W1p.gradient u) (TauCeti.W1p.gradient v)
    rw [← TauCeti.W1p.gradient_sub] at h
    simpa only [Opens.coe_top, Measure.restrict_univ] using h
  filter_upwards [coeFn_gradCoordLp i (u - v), Lp.coeFn_sub (gradCoordLp i u) (gradCoordLp i v),
    coeFn_gradCoordLp i u, coeFn_gradCoordLp i v, hgsub] with x huv hsub hu hv hg
  rw [huv, hsub, Pi.sub_apply, hu, hv, hg, Pi.sub_apply, PiLp.sub_apply]

private lemma tendsto_gradCoordLp {n : ℕ} (i : Fin (n + 1))
    {u_seq : ℕ → TauCeti.W1p volume (⊤ : Opens (ℝE n)) 2}
    {u : TauCeti.W1p volume (⊤ : Opens (ℝE n)) 2} (hu : Tendsto u_seq atTop (𝓝 u)) :
    Tendsto (fun m ↦ gradCoordLp i (u_seq m)) atTop (𝓝 (gradCoordLp i u)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero] at hu ⊢
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hu
  rw [← gradCoordLp_sub]
  exact norm_gradCoordLp_le i (u_seq m - u)

private def complexTestFun {n : ℕ} (φ_re φ_im : 𝓓((⊤ : Opens (ℝE n)), ℝ)) (x : ℝE n) : ℂ :=
  (φ_re x : ℂ) + Complex.I * (φ_im x : ℂ)

private lemma contDiff_complexTestFun {n : ℕ} (φ_re φ_im : 𝓓((⊤ : Opens (ℝE n)), ℝ)) :
    ContDiff ℝ 2 (complexTestFun φ_re φ_im) :=
  (Complex.ofRealCLM.contDiff.comp (φ_re.contDiff.of_le (WithTop.coe_le_coe.mpr le_top))).add
    (contDiff_const.mul
      (Complex.ofRealCLM.contDiff.comp (φ_im.contDiff.of_le (WithTop.coe_le_coe.mpr le_top))))

private lemma hasCompactSupport_complexTestFun {n : ℕ}
    (φ_re φ_im : 𝓓((⊤ : Opens (ℝE n)), ℝ)) : HasCompactSupport (complexTestFun φ_re φ_im) :=
  (φ_re.hasCompactSupport.comp_left Complex.ofReal_zero).add
    ((φ_im.hasCompactSupport.comp_left Complex.ofReal_zero).comp_left (mul_zero Complex.I))

private def complexTestFunLp {n : ℕ} (φ_re φ_im : 𝓓((⊤ : Opens (ℝE n)), ℝ)) :
    Lp ℂ 2 (volume : Measure (ℝE n)) :=
  ((contDiff_complexTestFun φ_re φ_im).continuous.memLp_of_hasCompactSupport
    (p := 2) (μ := volume) (hasCompactSupport_complexTestFun φ_re φ_im)).toLp
    (complexTestFun φ_re φ_im)

private lemma coeFn_complexTestFunLp {n : ℕ} (φ_re φ_im : 𝓓((⊤ : Opens (ℝE n)), ℝ)) :
    (complexTestFunLp φ_re φ_im : ℝE n → ℂ) =ᵐ[volume] complexTestFun φ_re φ_im :=
  ((contDiff_complexTestFun φ_re φ_im).continuous.memLp_of_hasCompactSupport
    (p := 2) (μ := volume) (hasCompactSupport_complexTestFun φ_re φ_im)).coeFn_toLp

private lemma complexTestFunLp_sub {n : ℕ} (φ₁_re φ₁_im φ₂_re φ₂_im : 𝓓((⊤ : Opens (ℝE n)), ℝ)) :
    complexTestFunLp (φ₁_re - φ₂_re) (φ₁_im - φ₂_im) =
      complexTestFunLp φ₁_re φ₁_im - complexTestFunLp φ₂_re φ₂_im := by
  refine Lp.ext ?_
  filter_upwards [coeFn_complexTestFunLp (φ₁_re - φ₂_re) (φ₁_im - φ₂_im),
    Lp.coeFn_sub (complexTestFunLp φ₁_re φ₁_im) (complexTestFunLp φ₂_re φ₂_im),
    coeFn_complexTestFunLp φ₁_re φ₁_im, coeFn_complexTestFunLp φ₂_re φ₂_im]
    with x h12 hsub h1 h2
  rw [h12, hsub, Pi.sub_apply, h1, h2]
  simp only [complexTestFun, FunLike.coe_sub, Pi.sub_apply, Complex.ofReal_sub]
  ring

private lemma partialCoordComplex_complexTestFun {n : ℕ} (φ_re φ_im : 𝓓((⊤ : Opens (ℝE n)), ℝ))
    (i : Fin (n + 1)) (x : ℝE n) :
    partialCoordComplex (complexTestFun φ_re φ_im) i x =
      (partialCoord φ_re i x : ℂ) + Complex.I * (partialCoord φ_im i x : ℂ) := by
  have h1 : HasFDerivAt (fun w ↦ (φ_re w : ℂ)) (Complex.ofRealCLM.comp (fderiv ℝ φ_re x)) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x
      ((φ_re.contDiff.differentiable (by simp)).differentiableAt.hasFDerivAt)
  have h2 : HasFDerivAt (fun w ↦ Complex.I * (φ_im w : ℂ))
      (Complex.I • (Complex.ofRealCLM.comp (fderiv ℝ φ_im x))) x :=
    (Complex.ofRealCLM.hasFDerivAt.comp x
      ((φ_im.contDiff.differentiable (by simp)).differentiableAt.hasFDerivAt)).const_mul Complex.I
  rw [partialCoordComplex_def]
  change (fderiv ℝ ((fun w ↦ (φ_re w : ℂ)) + fun w ↦ Complex.I * (φ_im w : ℂ)) x)
    (EuclideanSpace.single i 1) = _
  rw [(h1.add h2).fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
    smul_eq_mul, partialCoord_def]

private lemma norm_sq_complexTestFun {n : ℕ} (φ_re φ_im : 𝓓((⊤ : Opens (ℝE n)), ℝ))
    (x : ℝE n) : ‖complexTestFun φ_re φ_im x‖ ^ 2 = (φ_re x) ^ 2 + (φ_im x) ^ 2 := by
  rw [complexTestFun, ← Complex.normSq_eq_norm_sq, mul_comm Complex.I, Complex.normSq_add_mul_I, sq,
    sq]

private lemma norm_sq_partialCoordComplex_complexTestFun {n : ℕ}
    (φ_re φ_im : 𝓓((⊤ : Opens (ℝE n)), ℝ)) (i : Fin (n + 1)) (x : ℝE n) :
    ‖partialCoordComplex (complexTestFun φ_re φ_im) i x‖ ^ 2 =
      (partialCoord φ_re i x) ^ 2 + (partialCoord φ_im i x) ^ 2 := by
  rw [partialCoordComplex_complexTestFun, ← Complex.normSq_eq_norm_sq, mul_comm Complex.I,
    Complex.normSq_add_mul_I, sq, sq]

private lemma norm_sq_complexTestFunLp {n : ℕ} (φ_re φ_im : 𝓓((⊤ : Opens (ℝE n)), ℝ)) :
    ‖complexTestFunLp φ_re φ_im‖ ^ 2 =
      ‖TauCeti.W1p.value (w1pTopOf φ_re)‖ ^ 2 + ‖TauCeti.W1p.value (w1pTopOf φ_im)‖ ^ 2 := by
  rw [l2_norm_sq_eq_integral_general, ← TauCeti.W1p.integral_value_sq_eq_norm_value_sq_top,
    ← TauCeti.W1p.integral_value_sq_eq_norm_value_sq_top,
    ← integral_add (TauCeti.W1p.memLp_value _).integrable_sq
      (TauCeti.W1p.memLp_value _).integrable_sq]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_complexTestFunLp φ_re φ_im,
    TauCeti.W1p.value_ofTestFunctionₗ_top_ae (mu := volume) (p := 2) φ_re,
    TauCeti.W1p.value_ofTestFunctionₗ_top_ae (mu := volume) (p := 2) φ_im] with x hct hr hi
  rw [hct, norm_sq_complexTestFun, hr, hi]

private lemma norm_sq_complexTestFunLp_le {n : ℕ} (φ_re φ_im : 𝓓((⊤ : Opens (ℝE n)), ℝ)) :
    ‖complexTestFunLp φ_re φ_im‖ ^ 2 ≤ ‖w1pTopOf φ_re‖ ^ 2 + ‖w1pTopOf φ_im‖ ^ 2 := by
  rw [norm_sq_complexTestFunLp]
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (TauCeti.W1p.norm_value_le _) 2)
    (pow_le_pow_left₀ (norm_nonneg _) (TauCeti.W1p.norm_value_le _) 2)

private lemma partialCoord_testFunction_ae_eq_gradient {n : ℕ}
    (φ : 𝓓((⊤ : Opens (ℝE n)), ℝ)) (i : Fin (n + 1)) :
    (fun x ↦ partialCoord φ i x) =ᵐ[volume] fun x ↦ TauCeti.W1p.gradient (w1pTopOf φ) x i := by
  filter_upwards [TauCeti.W1p.gradient_ofTestFunctionₗ_top_ae (mu := volume) (p := 2) φ]
    with x hx
  rw [hx]
  have hi := EuclideanSpace.inner_single_left i (1 : ℝ) (_root_.gradient (φ : ℝE n → ℝ) x)
  simp only [map_one, one_mul] at hi
  rw [← hi, _root_.gradient, real_inner_comm, InnerProductSpace.toDual_symm_apply, partialCoord_def]

private lemma psi_ae_eq_complex_value {n : ℕ} {ψ : Lp ℂ 2 (volume : Measure (ℝE n))}
    {ψ_re ψ_im : TauCeti.W1p volume (⊤ : Opens (ℝE n)) 2}
    (hψ_re : (lpRe (volume : Measure (ℝE n)) ψ : ℝE n → ℝ) =ᵐ[volume] TauCeti.W1p.value ψ_re)
    (hψ_im : (lpIm (volume : Measure (ℝE n)) ψ : ℝE n → ℝ) =ᵐ[volume] TauCeti.W1p.value ψ_im) :
    (ψ : ℝE n → ℂ) =ᵐ[volume] fun x ↦
      (TauCeti.W1p.value ψ_re x : ℂ) + Complex.I * (TauCeti.W1p.value ψ_im x : ℂ) := by
  filter_upwards [coeFn_lpRe volume ψ, coeFn_lpIm volume ψ, hψ_re, hψ_im] with x hre him h1 h2
  rw [← h1, ← h2, hre, him, mul_comm Complex.I, Complex.re_add_im]

private lemma value_sub_testFunction_ae {n : ℕ} (φ : 𝓓((⊤ : Opens (ℝE n)), ℝ))
    (u : TauCeti.W1p volume (⊤ : Opens (ℝE n)) 2) :
    (TauCeti.W1p.value (w1pTopOf φ - u) : ℝE n → ℝ) =ᵐ[volume]
      fun x ↦ φ x - TauCeti.W1p.value u x := by
  have hs := TauCeti.W1p.value_sub_ae (w1pTopOf φ) u
  simp only [Opens.coe_top, Measure.restrict_univ] at hs
  filter_upwards [hs, TauCeti.W1p.value_ofTestFunctionₗ_top_ae (mu := volume) (p := 2) φ]
    with x hx hv
  rw [hx, Pi.sub_apply, hv]

private lemma norm_sq_complex_sub (a b c d : ℝ) :
    ‖((a : ℂ) + Complex.I * (b : ℂ)) - ((c : ℂ) + Complex.I * (d : ℂ))‖ ^ 2 =
      (a - c) ^ 2 + (b - d) ^ 2 := by
  have h : ((a : ℂ) + Complex.I * (b : ℂ)) - ((c : ℂ) + Complex.I * (d : ℂ)) =
      ((a - c : ℝ) : ℂ) + ((b - d : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [h, ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I, sq, sq]

private lemma ae_norm_sq_complexTestFunLp_sub_psi {n : ℕ} {ψ : Lp ℂ 2 (volume : Measure (ℝE n))}
    {ψ_re ψ_im : TauCeti.W1p volume (⊤ : Opens (ℝE n)) 2}
    (hψ_re : (lpRe (volume : Measure (ℝE n)) ψ : ℝE n → ℝ) =ᵐ[volume] TauCeti.W1p.value ψ_re)
    (hψ_im : (lpIm (volume : Measure (ℝE n)) ψ : ℝE n → ℝ) =ᵐ[volume] TauCeti.W1p.value ψ_im)
    (φ_re φ_im : 𝓓((⊤ : Opens (ℝE n)), ℝ)) :
    (fun x ↦ ‖((complexTestFunLp φ_re φ_im - ψ : Lp ℂ 2 volume) : ℝE n → ℂ) x‖ ^ 2) =ᵐ[
        volume]
      fun x ↦ (TauCeti.W1p.value (w1pTopOf φ_re - ψ_re) x) ^ 2 +
        (TauCeti.W1p.value (w1pTopOf φ_im - ψ_im) x) ^ 2 := by
  filter_upwards [Lp.coeFn_sub (complexTestFunLp φ_re φ_im) ψ,
    coeFn_complexTestFunLp φ_re φ_im, psi_ae_eq_complex_value hψ_re hψ_im,
    value_sub_testFunction_ae φ_re ψ_re, value_sub_testFunction_ae φ_im ψ_im]
    with x hsub hct hpsi hr hi
  rw [hsub, Pi.sub_apply, hct, hpsi, complexTestFun, norm_sq_complex_sub]
  exact congrArg₂ (· + ·) (congrArg (· ^ 2) hr.symm) (congrArg (· ^ 2) hi.symm)

private lemma norm_sq_complexTestFunLp_sub_psi {n : ℕ} {ψ : Lp ℂ 2 (volume : Measure (ℝE n))}
    {ψ_re ψ_im : TauCeti.W1p volume (⊤ : Opens (ℝE n)) 2}
    (hψ_re : (lpRe (volume : Measure (ℝE n)) ψ : ℝE n → ℝ) =ᵐ[volume] TauCeti.W1p.value ψ_re)
    (hψ_im : (lpIm (volume : Measure (ℝE n)) ψ : ℝE n → ℝ) =ᵐ[volume] TauCeti.W1p.value ψ_im)
    (φ_re φ_im : 𝓓((⊤ : Opens (ℝE n)), ℝ)) :
    ‖complexTestFunLp φ_re φ_im - ψ‖ ^ 2 =
      ‖TauCeti.W1p.value (w1pTopOf φ_re - ψ_re)‖ ^ 2 +
        ‖TauCeti.W1p.value (w1pTopOf φ_im - ψ_im)‖ ^ 2 := by
  have hre_int : Integrable (fun x ↦ (TauCeti.W1p.value (w1pTopOf φ_re - ψ_re) x) ^ 2) volume := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using
      (TauCeti.W1p.memLp_value (w1pTopOf φ_re - ψ_re)).integrable_sq
  have him_int : Integrable (fun x ↦ (TauCeti.W1p.value (w1pTopOf φ_im - ψ_im) x) ^ 2) volume := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using
      (TauCeti.W1p.memLp_value (w1pTopOf φ_im - ψ_im)).integrable_sq
  calc ‖complexTestFunLp φ_re φ_im - ψ‖ ^ 2
      = ∫ x, ‖((complexTestFunLp φ_re φ_im - ψ : Lp ℂ 2 volume) : ℝE n → ℂ) x‖ ^ 2 :=
          l2_norm_sq_eq_integral_norm _
    _ = ∫ x, (TauCeti.W1p.value (w1pTopOf φ_re - ψ_re) x) ^ 2 +
          (TauCeti.W1p.value (w1pTopOf φ_im - ψ_im) x) ^ 2 :=
          integral_congr_ae (ae_norm_sq_complexTestFunLp_sub_psi hψ_re hψ_im φ_re φ_im)
    _ = (∫ x, (TauCeti.W1p.value (w1pTopOf φ_re - ψ_re) x) ^ 2) +
          (∫ x, (TauCeti.W1p.value (w1pTopOf φ_im - ψ_im) x) ^ 2) :=
          integral_add hre_int him_int
    _ = ‖TauCeti.W1p.value (w1pTopOf φ_re - ψ_re)‖ ^ 2 +
          ‖TauCeti.W1p.value (w1pTopOf φ_im - ψ_im)‖ ^ 2 := by
          rw [TauCeti.W1p.integral_value_sq_eq_norm_value_sq_top,
            TauCeti.W1p.integral_value_sq_eq_norm_value_sq_top]

private lemma tendsto_complexTestFunLp {n : ℕ} {ψ : Lp ℂ 2 (volume : Measure (ℝE n))}
    {ψ_re ψ_im : TauCeti.W1p volume (⊤ : Opens (ℝE n)) 2}
    (hψ_re : (lpRe (volume : Measure (ℝE n)) ψ : ℝE n → ℝ) =ᵐ[volume] TauCeti.W1p.value ψ_re)
    (hψ_im : (lpIm (volume : Measure (ℝE n)) ψ : ℝE n → ℝ) =ᵐ[volume] TauCeti.W1p.value ψ_im)
    {φ_re_seq φ_im_seq : ℕ → 𝓓((⊤ : Opens (ℝE n)), ℝ)}
    (hre_lim : Tendsto (fun m ↦ w1pTopOf (φ_re_seq m)) atTop (𝓝 ψ_re))
    (him_lim : Tendsto (fun m ↦ w1pTopOf (φ_im_seq m)) atTop (𝓝 ψ_im)) :
    Tendsto (fun m ↦ complexTestFunLp (φ_re_seq m) (φ_im_seq m)) atTop (𝓝 ψ) := by
  have hval_re : Tendsto (fun m ↦ TauCeti.W1p.value (w1pTopOf (φ_re_seq m) - ψ_re)) atTop
      (𝓝 0) := by
    have h1 := (TauCeti.W1p.valueL.continuous.tendsto ψ_re).comp hre_lim
    rw [tendsto_iff_norm_sub_tendsto_zero] at h1 ⊢
    simpa only [Function.comp_apply, TauCeti.W1p.valueL_apply, ← TauCeti.W1p.value_sub,
      sub_zero] using h1
  have hval_im : Tendsto (fun m ↦ TauCeti.W1p.value (w1pTopOf (φ_im_seq m) - ψ_im)) atTop
      (𝓝 0) := by
    have h1 := (TauCeti.W1p.valueL.continuous.tendsto ψ_im).comp him_lim
    rw [tendsto_iff_norm_sub_tendsto_zero] at h1 ⊢
    simpa only [Function.comp_apply, TauCeti.W1p.valueL_apply, ← TauCeti.W1p.value_sub,
      sub_zero] using h1
  have hsq_lim : Tendsto (fun m ↦ ‖complexTestFunLp (φ_re_seq m) (φ_im_seq m) - ψ‖ ^ 2) atTop
      (𝓝 0) := by
    simp_rw [norm_sq_complexTestFunLp_sub_psi hψ_re hψ_im]
    simpa using ((continuous_norm.pow 2).continuousAt.tendsto.comp hval_re).add
      ((continuous_norm.pow 2).continuousAt.tendsto.comp hval_im)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using
    Real.continuous_sqrt.continuousAt.tendsto.comp hsq_lim

private lemma exists_seq_ofTestFunction_tendsto {n : ℕ}
    (u : TauCeti.W1p volume (⊤ : Opens (ℝE n)) 2) :
    ∃ φ_seq : ℕ → 𝓓((⊤ : Opens (ℝE n)), ℝ),
      Tendsto (fun m ↦ w1pTopOf (φ_seq m)) atTop (𝓝 u) := by
  have hdense := TauCeti.W1p.denseRange_ofTestFunctionₗ_top (mu := volume) (E := ℝE n) (p := 2)
    (by norm_num)
  obtain ⟨u_seq, hu_mem, hu_lim⟩ := mem_closure_iff_seq_limit.mp (hdense u)
  choose φ_seq hφ_seq using hu_mem
  exact ⟨φ_seq, hu_lim.congr fun m ↦ (hφ_seq m).symm⟩

private lemma cauchySeq_of_w1p_bound {n : ℕ} {α : Type*} [NormedAddCommGroup α]
    {u_re u_im : ℕ → TauCeti.W1p volume (⊤ : Opens (ℝE n)) 2}
    {ψ_re ψ_im : TauCeti.W1p volume (⊤ : Opens (ℝE n)) 2}
    (hu_re : Tendsto u_re atTop (𝓝 ψ_re)) (hu_im : Tendsto u_im atTop (𝓝 ψ_im))
    (F : ℕ → α) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ m k, ‖F m - F k‖ ^ 2 ≤ C * (‖u_re m - u_re k‖ ^ 2 + ‖u_im m - u_im k‖ ^ 2)) :
    CauchySeq F := by
  rw [Metric.cauchySeq_iff]; intro ε hε
  have hre_c := Metric.cauchySeq_iff.mp hu_re.cauchySeq
  have him_c := Metric.cauchySeq_iff.mp hu_im.cauchySeq
  have hden : 0 < 2 * C + 2 := by linarith
  let δ : ℝ := ε / Real.sqrt (2 * C + 2)
  have hδ : 0 < δ := div_pos hε (Real.sqrt_pos.mpr hden)
  obtain ⟨N₁, hN₁⟩ := hre_c δ hδ
  obtain ⟨N₂, hN₂⟩ := him_c δ hδ
  refine ⟨max N₁ N₂, fun m hm k hk ↦ ?_⟩
  have h1 : ‖u_re m - u_re k‖ < δ := by
    simpa [dist_eq_norm] using
      hN₁ m ((le_max_left N₁ N₂).trans hm) k ((le_max_left N₁ N₂).trans hk)
  have h2 : ‖u_im m - u_im k‖ < δ := by
    simpa [dist_eq_norm] using
      hN₂ m ((le_max_right N₁ N₂).trans hm) k ((le_max_right N₁ N₂).trans hk)
  have hδsq : C * (δ ^ 2 + δ ^ 2) < ε ^ 2 := by
    dsimp only [δ]; rw [div_pow, Real.sq_sqrt hden.le]
    calc C * (ε ^ 2 / (2 * C + 2) + ε ^ 2 / (2 * C + 2))
        = (C * 2) / (2 * C + 2) * ε ^ 2 := by ring
      _ < 1 * ε ^ 2 :=
          mul_lt_mul_of_pos_right ((div_lt_one hden).mpr (by linarith)) (sq_pos_of_pos hε)
      _ = ε ^ 2 := one_mul _
  have hFsq : ‖F m - F k‖ ^ 2 < ε ^ 2 :=
    (hbound m k).trans_lt ((mul_le_mul_of_nonneg_left (add_le_add
      (pow_le_pow_left₀ (norm_nonneg _) h1.le 2)
      (pow_le_pow_left₀ (norm_nonneg _) h2.le 2)) hC).trans_lt hδsq)
  rw [dist_eq_norm]; exact lt_of_pow_lt_pow_left₀ 2 hε.le hFsq

private lemma memLp_phaseSpace_weight_coord {n : ℕ} (g : CoherentWindow (n + 1))
    {wgt_sqrt : ℝE n → ℝ} (hwgt_cont : Continuous wgt_sqrt) (i : Fin (n + 1))
    (φ_re φ_im : 𝓓((⊤ : Opens (ℝE n)), ℝ)) :
    MemLp (fun p : ℝE n × ℝE n ↦
      ((wgt_sqrt p.2 : ℂ) * (p.1 i : ℂ)) * ⟪coherentState g p.1 p.2, complexTestFunLp φ_re φ_im⟫_ℂ)
      2 (liouvilleMeasure (n + 1)) := by
  have h1 : Continuous fun p : ℝE n × ℝE n ↦ (wgt_sqrt p.2 : ℂ) * (p.1 i : ℂ) :=
    (Complex.continuous_ofReal.comp (hwgt_cont.comp continuous_snd)).mul
      (Complex.continuous_ofReal.comp ((EuclideanSpace.proj i).continuous.comp continuous_fst))
  have h2 : Continuous fun p : ℝE n × ℝE n ↦
      ⟪coherentState g p.1 p.2, complexTestFunLp φ_re φ_im⟫_ℂ :=
    (continuous_coherentState g).inner continuous_const
  refine (memLp_two_iff_integrable_sq_norm (h1.mul h2).aestronglyMeasurable).mpr ?_
  have hint := integrable_liouville_weight_coord_sq g (contDiff_complexTestFun φ_re φ_im)
    (hasCompactSupport_complexTestFun φ_re φ_im) (complexTestFunLp φ_re φ_im)
    (coeFn_complexTestFunLp φ_re φ_im) (fun y ↦ (wgt_sqrt y) ^ 2) (hwgt_cont.pow 2)
    (fun _ ↦ sq_nonneg _) i
  refine hint.congr (.of_forall fun p ↦ ?_)
  simp only [Pi.mul_apply, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]

private def phaseSpaceWeightCoordLp {n : ℕ} (g : CoherentWindow (n + 1))
    {wgt_sqrt : ℝE n → ℝ} (hwgt_cont : Continuous wgt_sqrt) (i : Fin (n + 1))
    (φ_re φ_im : 𝓓((⊤ : Opens (ℝE n)), ℝ)) : Lp ℂ 2 (liouvilleMeasure (n + 1)) :=
  (memLp_phaseSpace_weight_coord g hwgt_cont i φ_re φ_im).toLp _

private lemma coeFn_phaseSpaceWeightCoordLp {n : ℕ} (g : CoherentWindow (n + 1))
    {wgt_sqrt : ℝE n → ℝ} (hwgt_cont : Continuous wgt_sqrt) (i : Fin (n + 1))
    (φ_re φ_im : 𝓓((⊤ : Opens (ℝE n)), ℝ)) :
    (phaseSpaceWeightCoordLp g hwgt_cont i φ_re φ_im : ℝE n × ℝE n → ℂ) =ᵐ[liouvilleMeasure (n + 1)]
      fun p ↦ ((wgt_sqrt p.2 : ℂ) * (p.1 i : ℂ)) *
        ⟪coherentState g p.1 p.2, complexTestFunLp φ_re φ_im⟫_ℂ :=
  (memLp_phaseSpace_weight_coord g hwgt_cont i φ_re φ_im).coeFn_toLp

private lemma phaseSpaceWeightCoordLp_sub {n : ℕ} (g : CoherentWindow (n + 1))
    {wgt_sqrt : ℝE n → ℝ} (hwgt_cont : Continuous wgt_sqrt) (i : Fin (n + 1))
    (φ₁_re φ₁_im φ₂_re φ₂_im : 𝓓((⊤ : Opens (ℝE n)), ℝ)) :
    phaseSpaceWeightCoordLp g hwgt_cont i φ₁_re φ₁_im -
        phaseSpaceWeightCoordLp g hwgt_cont i φ₂_re φ₂_im =
      phaseSpaceWeightCoordLp g hwgt_cont i (φ₁_re - φ₂_re) (φ₁_im - φ₂_im) := by
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_sub (phaseSpaceWeightCoordLp g hwgt_cont i φ₁_re φ₁_im)
      (phaseSpaceWeightCoordLp g hwgt_cont i φ₂_re φ₂_im),
    coeFn_phaseSpaceWeightCoordLp g hwgt_cont i φ₁_re φ₁_im,
    coeFn_phaseSpaceWeightCoordLp g hwgt_cont i φ₂_re φ₂_im,
    coeFn_phaseSpaceWeightCoordLp g hwgt_cont i (φ₁_re - φ₂_re) (φ₁_im - φ₂_im)]
    with p hsub h1 h2 h12
  rw [hsub, Pi.sub_apply, h1, h2, h12, complexTestFunLp_sub, inner_sub_right, mul_sub]

private lemma integrable_and_integral_of_phaseSpace_limit {n : ℕ} (g : CoherentWindow (n + 1))
    {wgt_sqrt : ℝE n → ℝ} (hwgt_cont : Continuous wgt_sqrt) (i : Fin (n + 1))
    {ψ : Lp ℂ 2 (volume : Measure (ℝE n))}
    {φ_re_seq φ_im_seq : ℕ → 𝓓((⊤ : Opens (ℝE n)), ℝ)}
    (hφ_lim : Tendsto (fun m ↦ complexTestFunLp (φ_re_seq m) (φ_im_seq m)) atTop (𝓝 ψ))
    (hcauchy : CauchySeq fun m ↦ phaseSpaceWeightCoordLp g hwgt_cont i (φ_re_seq m) (φ_im_seq m))
    {L : ℝ}
    (hL : Tendsto (fun m ↦ ‖phaseSpaceWeightCoordLp g hwgt_cont i (φ_re_seq m) (φ_im_seq m)‖ ^ 2)
      atTop (𝓝 L)) :
    Integrable (fun p : ℝE n × ℝE n ↦
      (wgt_sqrt p.2) ^ 2 * (p.1 i) ^ 2 * ‖⟪coherentState g p.1 p.2, ψ⟫_ℂ‖ ^ 2)
      (liouvilleMeasure (n + 1)) ∧
    ∫ p : ℝE n × ℝE n,
      (wgt_sqrt p.2) ^ 2 * (p.1 i) ^ 2 * ‖⟪coherentState g p.1 p.2, ψ⟫_ℂ‖ ^ 2
      ∂liouvilleMeasure (n + 1) = L := by
  let F (m : ℕ) : Lp ℂ 2 (liouvilleMeasure (n + 1)) :=
    phaseSpaceWeightCoordLp g hwgt_cont i (φ_re_seq m) (φ_im_seq m)
  obtain ⟨G_lim, hG_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  obtain ⟨ns, hns_mono, hns_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hG_lim).exists_seq_tendsto_ae
  let G_target : ℝE n × ℝE n → ℂ := fun p ↦
    ((wgt_sqrt p.2 : ℂ) * (p.1 i : ℂ)) * ⟪coherentState g p.1 p.2, ψ⟫_ℂ
  have hpt (p : ℝE n × ℝE n) : Tendsto (fun m ↦
      ((wgt_sqrt p.2 : ℂ) * (p.1 i : ℂ)) * ⟪coherentState g p.1 p.2,
        complexTestFunLp (φ_re_seq m) (φ_im_seq m)⟫_ℂ) atTop (𝓝 (G_target p)) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.inner hφ_lim)
  have hcoe_ns : ∀ᵐ p ∂liouvilleMeasure (n + 1), ∀ k : ℕ,
      (F (ns k) : ℝE n × ℝE n → ℂ) p = ((wgt_sqrt p.2 : ℂ) * (p.1 i : ℂ)) *
        ⟪coherentState g p.1 p.2, complexTestFunLp (φ_re_seq (ns k)) (φ_im_seq (ns k))⟫_ℂ :=
    ae_all_iff.mpr fun k ↦ coeFn_phaseSpaceWeightCoordLp g hwgt_cont i _ _
  have hae_eq : (G_lim : ℝE n × ℝE n → ℂ) =ᵐ[liouvilleMeasure (n + 1)] G_target := by
    filter_upwards [hns_ae, hcoe_ns] with p hp_lim hp_coe
    exact tendsto_nhds_unique (hp_lim.congr fun k ↦ hp_coe k)
      ((hpt p).comp hns_mono.tendsto_atTop)
  have hsq_eq (p : ℝE n × ℝE n) :
      ‖G_target p‖ ^ 2 =
        (wgt_sqrt p.2) ^ 2 * (p.1 i) ^ 2 * ‖⟪coherentState g p.1 p.2, ψ⟫_ℂ‖ ^ 2 := by
    dsimp only [G_target]
    simp only [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hint : Integrable (fun p : ℝE n × ℝE n ↦
      (wgt_sqrt p.2) ^ 2 * (p.1 i) ^ 2 * ‖⟪coherentState g p.1 p.2, ψ⟫_ℂ‖ ^ 2)
      (liouvilleMeasure (n + 1)) :=
    (((Lp.memLp G_lim).ae_eq hae_eq).integrable_norm_pow two_ne_zero).congr (.of_forall hsq_eq)
  have hG_norm_eq : ‖G_lim‖ ^ 2 = L :=
    tendsto_nhds_unique ((continuous_norm.pow 2).continuousAt.tendsto.comp hG_lim) hL
  refine ⟨hint, ?_⟩
  rw [← hG_norm_eq, l2_norm_sq_eq_integral_general G_lim]
  exact integral_congr_ae (hae_eq.symm.mono fun p hp ↦ by dsimp only; rw [← hsq_eq p, hp])

private lemma norm_sq_phaseSpaceWeightCoordLp_one {n : ℕ} (g : CoherentWindow (n + 1))
    (φ_re φ_im : 𝓓((⊤ : Opens (ℝE n)), ℝ)) :
    ‖phaseSpaceWeightCoordLp g (continuous_const : Continuous fun _ : ℝE n ↦ (1 : ℝ)) 0
        φ_re φ_im‖ ^ 2 =
      (‖gradCoordLp 0 (w1pTopOf φ_re)‖ ^ 2 + ‖gradCoordLp 0 (w1pTopOf φ_im)‖ ^ 2) +
        windowMomentC1 g * ‖complexTestFunLp φ_re φ_im‖ ^ 2 := by
  let w1 : ℝE n → ℝ := fun _ ↦ 1
  have h1 : (∫ p : ℝE n × ℝE n,
      ‖(phaseSpaceWeightCoordLp g (continuous_const : Continuous w1) 0 φ_re φ_im :
        ℝE n × ℝE n → ℂ) p‖ ^ 2 ∂liouvilleMeasure (n + 1)) =
      ∫ p : ℝE n × ℝE n, (p.1 0) ^ 2 *
        ‖⟪coherentState g p.1 p.2, complexTestFunLp φ_re φ_im⟫_ℂ‖ ^ 2
        ∂liouvilleMeasure (n + 1) := by
    refine integral_congr_ae ((coeFn_phaseSpaceWeightCoordLp g
      (continuous_const : Continuous w1) 0 φ_re φ_im).mono fun p hp ↦ ?_)
    dsimp only; rw [hp]; simp only [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
      sq_abs, one_pow, one_mul]
  rw [l2_norm_sq_eq_integral_general, h1]
  have hcontDiff :
      ∫ p : ℝE n × ℝE n, (p.1 0) ^ 2 *
          ‖⟪coherentState g p.1 p.2, complexTestFunLp φ_re φ_im⟫_ℂ‖ ^ 2
          ∂liouvilleMeasure (n + 1) =
        (∫ x, ‖partialCoordComplex (complexTestFun φ_re φ_im) 0 x‖ ^ 2) +
          windowMomentC1 g * (∫ x, ‖complexTestFun φ_re φ_im x‖ ^ 2) := by
    dsimp only [complexTestFunLp]
    exact integral_xi0_sq_norm_coherentTransform_contDiff g (contDiff_complexTestFun φ_re φ_im)
      (hasCompactSupport_complexTestFun φ_re φ_im)
  rw [hcontDiff, norm_sq_gradCoordLp, norm_sq_gradCoordLp,
    ← integral_add (integrable_gradCoord_sq 0 _) (integrable_gradCoord_sq 0 _),
    l2_norm_sq_eq_integral_general (complexTestFunLp φ_re φ_im)]
  congr 1
  · refine integral_congr_ae ?_
    filter_upwards [partialCoord_testFunction_ae_eq_gradient φ_re 0,
      partialCoord_testFunction_ae_eq_gradient φ_im 0] with x hgr hgi
    rw [norm_sq_partialCoordComplex_complexTestFun, hgr, hgi]
  · congr 1
    exact (integral_congr_ae ((coeFn_complexTestFunLp φ_re φ_im).mono fun x hx ↦ by
      rw [hx])).symm

private lemma norm_sq_phaseSpaceWeightCoordLp_one_sub_le {n : ℕ} (g : CoherentWindow (n + 1))
    (φ₁_re φ₁_im φ₂_re φ₂_im : 𝓓((⊤ : Opens (ℝE n)), ℝ)) :
    ‖phaseSpaceWeightCoordLp g (continuous_const : Continuous fun _ : ℝE n ↦ (1 : ℝ)) 0
        φ₁_re φ₁_im -
      phaseSpaceWeightCoordLp g (continuous_const : Continuous fun _ : ℝE n ↦ (1 : ℝ)) 0
        φ₂_re φ₂_im‖ ^ 2 ≤
      (1 + windowMomentC1 g) *
        (‖w1pTopOf φ₁_re - w1pTopOf φ₂_re‖ ^ 2 + ‖w1pTopOf φ₁_im - w1pTopOf φ₂_im‖ ^ 2) := by
  have h1 : ‖gradCoordLp 0 (w1pTopOf (φ₁_re - φ₂_re))‖ ^ 2 ≤
      ‖w1pTopOf φ₁_re - w1pTopOf φ₂_re‖ ^ 2 := by
    rw [w1pTopOf_sub φ₁_re φ₂_re]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_gradCoordLp_le 0 _) 2
  have h2 : ‖gradCoordLp 0 (w1pTopOf (φ₁_im - φ₂_im))‖ ^ 2 ≤
      ‖w1pTopOf φ₁_im - w1pTopOf φ₂_im‖ ^ 2 := by
    rw [w1pTopOf_sub φ₁_im φ₂_im]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_gradCoordLp_le 0 _) 2
  have h3 : ‖complexTestFunLp (φ₁_re - φ₂_re) (φ₁_im - φ₂_im)‖ ^ 2 ≤
      ‖w1pTopOf φ₁_re - w1pTopOf φ₂_re‖ ^ 2 + ‖w1pTopOf φ₁_im - w1pTopOf φ₂_im‖ ^ 2 := by
    refine (norm_sq_complexTestFunLp_le (φ₁_re - φ₂_re) (φ₁_im - φ₂_im)).trans_eq ?_
    rw [w1pTopOf_sub φ₁_re φ₂_re, w1pTopOf_sub φ₁_im φ₂_im]
  calc
    ‖phaseSpaceWeightCoordLp g (continuous_const : Continuous fun _ : ℝE n ↦ (1 : ℝ)) 0
        φ₁_re φ₁_im -
      phaseSpaceWeightCoordLp g (continuous_const : Continuous fun _ : ℝE n ↦ (1 : ℝ)) 0
        φ₂_re φ₂_im‖ ^ 2
        = (‖gradCoordLp 0 (w1pTopOf (φ₁_re - φ₂_re))‖ ^ 2 +
            ‖gradCoordLp 0 (w1pTopOf (φ₁_im - φ₂_im))‖ ^ 2) +
            windowMomentC1 g * ‖complexTestFunLp (φ₁_re - φ₂_re) (φ₁_im - φ₂_im)‖ ^ 2 := by
          rw [phaseSpaceWeightCoordLp_sub, norm_sq_phaseSpaceWeightCoordLp_one]
    _ ≤ (‖w1pTopOf φ₁_re - w1pTopOf φ₂_re‖ ^ 2 + ‖w1pTopOf φ₁_im - w1pTopOf φ₂_im‖ ^ 2) +
          windowMomentC1 g *
            (‖w1pTopOf φ₁_re - w1pTopOf φ₂_re‖ ^ 2 + ‖w1pTopOf φ₁_im - w1pTopOf φ₂_im‖ ^ 2) :=
        add_le_add (add_le_add h1 h2) (mul_le_mul_of_nonneg_left h3 (windowMomentC1_nonneg g))
    _ = _ := by ring

private lemma integrable_and_integral_xi0_aux {n : ℕ} (g : CoherentWindow (n + 1))
    {ψ : Lp ℂ 2 (volume : Measure (ℝE n))}
    {ψ_re ψ_im : TauCeti.W1p volume (⊤ : Opens (ℝE n)) 2}
    (hψ_re : (lpRe (volume : Measure (ℝE n)) ψ : ℝE n → ℝ) =ᵐ[volume] TauCeti.W1p.value ψ_re)
    (hψ_im : (lpIm (volume : Measure (ℝE n)) ψ : ℝE n → ℝ) =ᵐ[volume] TauCeti.W1p.value ψ_im) :
    Integrable (fun p : ℝE n × ℝE n ↦ (p.1 0) ^ 2 * ‖⟪coherentState g p.1 p.2, ψ⟫_ℂ‖ ^ 2)
      (liouvilleMeasure (n + 1)) ∧
    ∫ p : ℝE n × ℝE n, (p.1 0) ^ 2 * ‖⟪coherentState g p.1 p.2, ψ⟫_ℂ‖ ^ 2
      ∂liouvilleMeasure (n + 1) =
      (∫ x, ((TauCeti.W1p.gradient ψ_re x 0) ^ 2 + (TauCeti.W1p.gradient ψ_im x 0) ^ 2)) +
        windowMomentC1 g * ‖ψ‖ ^ 2 := by
  obtain ⟨φ_re_seq, hre_lim⟩ := exists_seq_ofTestFunction_tendsto ψ_re
  obtain ⟨φ_im_seq, him_lim⟩ := exists_seq_ofTestFunction_tendsto ψ_im
  let hw1 : Continuous fun _ : ℝE n ↦ (1 : ℝ) := continuous_const
  let F (m : ℕ) := phaseSpaceWeightCoordLp g hw1 0 (φ_re_seq m) (φ_im_seq m)
  have hcauchy : CauchySeq F :=
    cauchySeq_of_w1p_bound hre_lim him_lim F
      (add_nonneg zero_le_one (windowMomentC1_nonneg g)) fun m k ↦
      norm_sq_phaseSpaceWeightCoordLp_one_sub_le g (φ_re_seq m) (φ_im_seq m)
        (φ_re_seq k) (φ_im_seq k)
  have hφ_lim := tendsto_complexTestFunLp hψ_re hψ_im hre_lim him_lim
  have hL : Tendsto (fun m ↦ ‖F m‖ ^ 2) atTop
      (𝓝 ((∫ x, ((TauCeti.W1p.gradient ψ_re x 0) ^ 2 + (TauCeti.W1p.gradient ψ_im x 0) ^ 2)) +
        windowMomentC1 g * ‖ψ‖ ^ 2)) := by
    rw [integral_add (integrable_gradCoord_sq 0 ψ_re) (integrable_gradCoord_sq 0 ψ_im),
      ← norm_sq_gradCoordLp 0 ψ_re, ← norm_sq_gradCoordLp 0 ψ_im]
    simp_rw [F, norm_sq_phaseSpaceWeightCoordLp_one]
    exact (((continuous_norm.pow 2).continuousAt.tendsto.comp (tendsto_gradCoordLp 0 hre_lim)).add
      ((continuous_norm.pow 2).continuousAt.tendsto.comp (tendsto_gradCoordLp 0 him_lim))).add
      (tendsto_const_nhds.mul ((continuous_norm.pow 2).continuousAt.tendsto.comp hφ_lim))
  simpa only [one_pow, one_mul] using
    integrable_and_integral_of_phaseSpace_limit g hw1 0 hφ_lim hcauchy hL

/-- Integrability of `ξ₀² |⟪e_{ξ,y}, ψ⟫|²` with respect to Liouville measure for all
`ψ ∈ H¹(ℝⁿ⁺¹)`. -/
theorem integrable_xi0_sq_norm_coherentTransform {n : ℕ} (g : CoherentWindow (n + 1))
    {ψ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin (n + 1))))}
    {ψ_re ψ_im : TauCeti.W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) 2}
    (hψ_re : (lpRe (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) ψ :
      EuclideanSpace ℝ (Fin (n + 1)) → ℝ) =ᵐ[volume] TauCeti.W1p.value ψ_re)
    (hψ_im : (lpIm (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) ψ :
      EuclideanSpace ℝ (Fin (n + 1)) → ℝ) =ᵐ[volume] TauCeti.W1p.value ψ_im) :
    Integrable (fun p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) ↦
      (p.1 0) ^ 2 * ‖⟪coherentState g p.1 p.2, ψ⟫_ℂ‖ ^ 2)
      (liouvilleMeasure (n + 1)) :=
  (integrable_and_integral_xi0_aux g hψ_re hψ_im).1

/-- Frequency-`ξ₀` quadratic-form identity for the coherent state transform on `H¹(ℝⁿ⁺¹)`
(`Lemma 3.3`). -/
theorem integral_xi0_sq_norm_coherentTransform {n : ℕ} (g : CoherentWindow (n + 1))
    {ψ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin (n + 1))))}
    {ψ_re ψ_im : TauCeti.W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) 2}
    (hψ_re : (lpRe (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) ψ :
      EuclideanSpace ℝ (Fin (n + 1)) → ℝ) =ᵐ[volume] TauCeti.W1p.value ψ_re)
    (hψ_im : (lpIm (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) ψ :
      EuclideanSpace ℝ (Fin (n + 1)) → ℝ) =ᵐ[volume] TauCeti.W1p.value ψ_im) :
    ∫ p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)),
      (p.1 0) ^ 2 * ‖⟪coherentState g p.1 p.2, ψ⟫_ℂ‖ ^ 2 ∂liouvilleMeasure (n + 1) =
      (∫ x, ((TauCeti.W1p.gradient ψ_re x 0) ^ 2 + (TauCeti.W1p.gradient ψ_im x 0) ^ 2)) +
        windowMomentC1 g * ‖ψ‖ ^ 2 :=
  (integrable_and_integral_xi0_aux g hψ_re hψ_im).2

private lemma memLp_expWeight_of_ae_support {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (B : ℝ) (u : Lp F 2 (volume : Measure (ℝE n)))
    (hu_supp : ∀ᵐ x ∂volume, x ∉ Metric.closedBall (0 : ℝE n) B → (u : ℝE n → F) x = 0) :
    MemLp (fun x : ℝE n ↦ Real.exp (x 0) • (u : ℝE n → F) x) 2 (volume : Measure (ℝE n)) := by
  refine MemLp.of_le ((Lp.memLp u).const_smul (Real.exp B))
    ((by fun_prop : Continuous fun x : ℝE n ↦ Real.exp (x 0)).aestronglyMeasurable.smul
      (Lp.aestronglyMeasurable u)) ?_
  filter_upwards [hu_supp] with x hx
  rw [norm_smul, Pi.smul_apply, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _),
    Real.norm_of_nonneg (Real.exp_nonneg _)]
  by_cases hxB : x ∈ Metric.closedBall (0 : ℝE n) B
  · have hx0 : x 0 ≤ B := (le_abs_self _).trans
      ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le x 0).trans
        (by simpa [Metric.mem_closedBall, dist_zero_right] using hxB))
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hx0) (norm_nonneg _)
  · rw [hx hxB, norm_zero, mul_zero, mul_zero]

private def expWeightLp {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : ℝ) (u : Lp F 2 (volume : Measure (ℝE n)))
    (hu_supp : ∀ᵐ x ∂volume, x ∉ Metric.closedBall (0 : ℝE n) B → (u : ℝE n → F) x = 0) :
    Lp F 2 (volume : Measure (ℝE n)) :=
  (memLp_expWeight_of_ae_support B u hu_supp).toLp _

private lemma coeFn_expWeightLp {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : ℝ) (u : Lp F 2 (volume : Measure (ℝE n)))
    (hu_supp : ∀ᵐ x ∂volume, x ∉ Metric.closedBall (0 : ℝE n) B → (u : ℝE n → F) x = 0) :
    (expWeightLp B u hu_supp : ℝE n → F) =ᵐ[volume]
      fun x : ℝE n ↦ Real.exp (x 0) • (u : ℝE n → F) x :=
  (memLp_expWeight_of_ae_support B u hu_supp).coeFn_toLp

private lemma norm_sq_expWeightLp {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : ℝ) (u : Lp F 2 (volume : Measure (ℝE n)))
    (hu_supp : ∀ᵐ x ∂volume, x ∉ Metric.closedBall (0 : ℝE n) B → (u : ℝE n → F) x = 0) :
    ‖expWeightLp B u hu_supp‖ ^ 2 = ∫ x : ℝE n, Real.exp (2 * x 0) * ‖(u : ℝE n → F) x‖ ^ 2 := by
  rw [l2_norm_sq_eq_integral_norm]
  refine integral_congr_ae ((coeFn_expWeightLp B u hu_supp).mono fun x hx ↦ ?_)
  dsimp only; rw [hx, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _), mul_pow,
    ← Real.exp_nat_mul]
  congr 2

private lemma integrable_exp_norm_sq_of_ae_support {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (B : ℝ) (u : Lp F 2 (volume : Measure (ℝE n)))
    (hu_supp : ∀ᵐ x ∂volume, x ∉ Metric.closedBall (0 : ℝE n) B → (u : ℝE n → F) x = 0) :
    Integrable (fun x : ℝE n ↦ Real.exp (2 * x 0) * ‖(u : ℝE n → F) x‖ ^ 2) volume := by
  refine ((memLp_expWeight_of_ae_support B u hu_supp).integrable_norm_pow two_ne_zero).congr
    (.of_forall fun x ↦ ?_)
  dsimp only; rw [norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _), mul_pow, ← Real.exp_nat_mul]
  congr 2

private lemma integral_exp_norm_sq_le_of_ae_support {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (B : ℝ) (u : Lp F 2 (volume : Measure (ℝE n)))
    (hu_supp : ∀ᵐ x ∂volume, x ∉ Metric.closedBall (0 : ℝE n) B → (u : ℝE n → F) x = 0) :
    ∫ x : ℝE n, Real.exp (2 * x 0) * ‖(u : ℝE n → F) x‖ ^ 2 ≤ Real.exp (2 * B) * ‖u‖ ^ 2 := by
  rw [l2_norm_sq_eq_integral_norm u, ← integral_const_mul]
  refine integral_mono_ae (integrable_exp_norm_sq_of_ae_support B u hu_supp)
    (((Lp.memLp u).integrable_norm_pow two_ne_zero).const_mul _) ?_
  filter_upwards [hu_supp] with x hx
  by_cases hxB : x ∈ Metric.closedBall (0 : ℝE n) B
  · have hx0 : x 0 ≤ B := (le_abs_self _).trans
      ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le x 0).trans
        (by simpa [Metric.mem_closedBall, dist_zero_right] using hxB))
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (sq_nonneg _)
  · simp [hx hxB]

private lemma tendsto_expWeightLp {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : ℝ) {u_seq : ℕ → Lp F 2 (volume : Measure (ℝE n))}
    {u : Lp F 2 (volume : Measure (ℝE n))}
    (hu_supp_seq : ∀ m, ∀ᵐ x ∂volume,
      x ∉ Metric.closedBall (0 : ℝE n) B → (u_seq m : ℝE n → F) x = 0)
    (hu_supp : ∀ᵐ x ∂volume, x ∉ Metric.closedBall (0 : ℝE n) B → (u : ℝE n → F) x = 0)
    (hu_lim : Tendsto u_seq atTop (𝓝 u)) :
    Tendsto (fun m ↦ ‖expWeightLp B (u_seq m) (hu_supp_seq m)‖ ^ 2) atTop
      (𝓝 (‖expWeightLp B u hu_supp‖ ^ 2)) := by
  have hdiff_supp (m : ℕ) : ∀ᵐ x ∂volume,
      x ∉ Metric.closedBall (0 : ℝE n) B → ((u_seq m - u : Lp F 2 volume) : ℝE n → F) x = 0 := by
    filter_upwards [Lp.coeFn_sub (u_seq m) u, hu_supp_seq m, hu_supp] with x hsub h1 h2 hx
    rw [hsub, Pi.sub_apply, h1 hx, h2 hx, sub_zero]
  have hdiff_eq (m : ℕ) :
      expWeightLp B (u_seq m) (hu_supp_seq m) - expWeightLp B u hu_supp =
        expWeightLp B (u_seq m - u) (hdiff_supp m) := by
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_sub (expWeightLp B (u_seq m) (hu_supp_seq m))
        (expWeightLp B u hu_supp),
      coeFn_expWeightLp B (u_seq m) (hu_supp_seq m), coeFn_expWeightLp B u hu_supp,
      coeFn_expWeightLp B (u_seq m - u) (hdiff_supp m), Lp.coeFn_sub (u_seq m) u]
      with x hs h1 h2 h12 hsub
    rw [hs, Pi.sub_apply, h1, h2, h12, hsub, Pi.sub_apply, smul_sub]
  have hlim_ew : Tendsto (fun m ↦ expWeightLp B (u_seq m) (hu_supp_seq m)) atTop
      (𝓝 (expWeightLp B u hu_supp)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    rw [tendsto_iff_norm_sub_tendsto_zero] at hu_lim
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
      (by simpa using (tendsto_const_nhds (x := Real.exp B)).mul hu_lim)
    have hsq : ‖expWeightLp B (u_seq m) (hu_supp_seq m) - expWeightLp B u hu_supp‖ ^ 2 ≤
        (Real.exp B * ‖u_seq m - u‖) ^ 2 := by
      rw [hdiff_eq m, norm_sq_expWeightLp, mul_pow, ← Real.exp_nat_mul]
      simpa only [show ((2 : ℕ) : ℝ) * B = 2 * B by norm_num] using
        integral_exp_norm_sq_le_of_ae_support B _ (hdiff_supp m)
    exact le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)) hsq
  exact (continuous_norm.pow 2).continuousAt.tendsto.comp hlim_ew

private lemma contDiffSMul_fix_of_ae_zero {n : ℕ} {K : Set (ℝE n)} {R : ℝ}
    (hKR : K ⊆ Metric.closedBall (0 : ℝE n) R) (χ : ContDiffBump (0 : ℝE n))
    (hRin : R ≤ χ.rIn) (hχ : ContDiff ℝ ∞ (χ : ℝE n → ℝ)) {M : ℝ} (hM : 0 ≤ M)
    (hχM : ∀ x, |(χ : ℝE n → ℝ) x| ≤ M) (hgradM : ∀ x, ‖∇ (χ : ℝE n → ℝ) x‖ ≤ M)
    (u : TauCeti.W1p volume (⊤ : Opens (ℝE n)) 2)
    (hu : ∀ᵐ x ∂volume, x ∉ K → TauCeti.W1p.value u x = 0) :
    TauCeti.W1p.contDiffSMulL (mu := volume) (Omega := (⊤ : Opens (ℝE n))) (p := 2)
      (χ : ℝE n → ℝ) hχ hM (fun x _ ↦ hχM x) (fun x _ ↦ hgradM x) u = u := by
  refine TauCeti.W1p.ext_value (Lp.ext ?_)
  have hval := TauCeti.W1p.value_contDiffSMul_ae (mu := volume) (Omega := (⊤ : Opens (ℝE n)))
    (p := 2) hχ hM (fun x _ ↦ hχM x) (fun x _ ↦ hgradM x) u
  simp only [Opens.coe_top, Measure.restrict_univ] at hval ⊢
  filter_upwards [hval, hu] with x hv hs
  rw [TauCeti.W1p.contDiffSMulL_apply, hv, smul_eq_mul]
  by_cases hxK : x ∈ K
  · rw [χ.one_of_mem_closedBall (Metric.closedBall_subset_closedBall hRin (hKR hxK)), one_mul]
  · rw [hs hxK, mul_zero]

private lemma norm_sq_phaseSpaceWeightCoordLp_exp {n : ℕ} (g : CoherentWindow (n + 1))
    (B : ℝ) (j : Fin n) (φ_re φ_im : 𝓓((⊤ : Opens (ℝE n)), ℝ))
    (h_ct_s : ∀ᵐ x ∂volume, x ∉ Metric.closedBall (0 : ℝE n) B →
      (complexTestFunLp φ_re φ_im : ℝE n → ℂ) x = 0)
    (h_gr_s : ∀ᵐ x ∂volume, x ∉ Metric.closedBall (0 : ℝE n) B →
      (gradCoordLp j.succ (w1pTopOf φ_re) : ℝE n → ℝ) x = 0)
    (h_gi_s : ∀ᵐ x ∂volume, x ∉ Metric.closedBall (0 : ℝE n) B →
      (gradCoordLp j.succ (w1pTopOf φ_im) : ℝE n → ℝ) x = 0) :
    ‖phaseSpaceWeightCoordLp g (by fun_prop : Continuous fun y : ℝE n ↦ Real.exp (y 0))
        j.succ φ_re φ_im‖ ^ 2 =
      (∫ z, Real.exp (2 * z 0) * (partialCoord g j.succ z) ^ 2) *
        ‖expWeightLp B (complexTestFunLp φ_re φ_im) h_ct_s‖ ^ 2 +
        windowMomentC3 g *
          (‖expWeightLp B (gradCoordLp j.succ (w1pTopOf φ_re)) h_gr_s‖ ^ 2 +
            ‖expWeightLp B (gradCoordLp j.succ (w1pTopOf φ_im)) h_gi_s‖ ^ 2) := by
  let wexp : ℝE n → ℝ := fun y ↦ Real.exp (y 0)
  have hwexp_cont : Continuous wexp := by dsimp [wexp]; fun_prop
  have h1 : (∫ p : ℝE n × ℝE n,
      ‖(phaseSpaceWeightCoordLp g hwexp_cont j.succ φ_re φ_im : ℝE n × ℝE n → ℂ) p‖ ^ 2
      ∂liouvilleMeasure (n + 1)) =
      ∫ p : ℝE n × ℝE n, Real.exp (2 * p.2 0) * (p.1 j.succ) ^ 2 *
        ‖⟪coherentState g p.1 p.2, complexTestFunLp φ_re φ_im⟫_ℂ‖ ^ 2
        ∂liouvilleMeasure (n + 1) := by
    refine integral_congr_ae ((coeFn_phaseSpaceWeightCoordLp g hwexp_cont j.succ φ_re φ_im).mono
      fun p hp ↦ ?_)
    dsimp only; rw [hp]; simp only [wexp, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
      sq_abs, ← Real.exp_nat_mul]; congr 3
  have hcontDiff := integral_liouville_exp_coord_sq_contDiff g (contDiff_complexTestFun φ_re φ_im)
    (hasCompactSupport_complexTestFun φ_re φ_im) j
  change ∫ p : ℝE n × ℝE n, Real.exp (2 * p.2 0) * (p.1 j.succ) ^ 2 *
      ‖⟪coherentState g p.1 p.2, complexTestFunLp φ_re φ_im⟫_ℂ‖ ^ 2
      ∂liouvilleMeasure (n + 1) = _ at hcontDiff
  rw [l2_norm_sq_eq_integral_general, h1, hcontDiff,
    norm_sq_expWeightLp B _ h_ct_s, norm_sq_expWeightLp B _ h_gr_s,
    norm_sq_expWeightLp B _ h_gi_s,
    ← integral_add (integrable_exp_norm_sq_of_ae_support B _ h_gr_s)
      (integrable_exp_norm_sq_of_ae_support B _ h_gi_s)]
  congr 1
  · congr 1
    exact (integral_congr_ae ((coeFn_complexTestFunLp φ_re φ_im).mono fun x hx ↦ by
      rw [hx])).symm
  · congr 1; refine integral_congr_ae ?_
    filter_upwards [coeFn_gradCoordLp j.succ (w1pTopOf φ_re),
      coeFn_gradCoordLp j.succ (w1pTopOf φ_im),
      partialCoord_testFunction_ae_eq_gradient φ_re j.succ,
      partialCoord_testFunction_ae_eq_gradient φ_im j.succ] with x cr ci gr gi
    rw [norm_sq_partialCoordComplex_complexTestFun, gr, gi, ← cr, ← ci,
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, mul_add]

private lemma norm_sq_expWeightLp_le {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (B : ℝ) (u : Lp F 2 (volume : Measure (ℝE n)))
    (hu_supp : ∀ᵐ x ∂volume, x ∉ Metric.closedBall (0 : ℝE n) B → (u : ℝE n → F) x = 0) :
    ‖expWeightLp B u hu_supp‖ ^ 2 ≤ Real.exp (2 * B) * ‖u‖ ^ 2 :=
  (norm_sq_expWeightLp B u hu_supp).le.trans (integral_exp_norm_sq_le_of_ae_support B u hu_supp)

private lemma exists_cutoff_seq_ofTestFunction_tendsto {n : ℕ} {K : Set (ℝE n)} {R : ℝ}
    (hR : 0 ≤ R) (hKR : K ⊆ Metric.closedBall (0 : ℝE n) R)
    {u : TauCeti.W1p volume (⊤ : Opens (ℝE n)) 2}
    (hu_supp : ∀ᵐ x ∂volume, x ∉ K → TauCeti.W1p.value u x = 0) :
    ∃ Φ_seq : ℕ → 𝓓((⊤ : Opens (ℝE n)), ℝ),
      Tendsto (fun m ↦ w1pTopOf (Φ_seq m)) atTop (𝓝 u) ∧
      ∀ m : ℕ, ∀ {x : ℝE n}, x ∉ Metric.closedBall (0 : ℝE n) (R + 2) →
        (Φ_seq m : ℝE n → ℝ) =ᶠ[𝓝 x] 0 := by
  obtain ⟨φ_seq, hu_lim⟩ := exists_seq_ofTestFunction_tendsto u
  let χ : ContDiffBump (0 : ℝE n) := ⟨R + 1, R + 2, by linarith, by linarith⟩
  have hχ_smooth : ContDiff ℝ ∞ (χ : ℝE n → ℝ) := χ.contDiff (n := (⊤ : ℕ∞))
  obtain ⟨M, hM, hχM, hgradM⟩ :=
    (hχ_smooth.of_le (by simp)).exists_abs_le_and_norm_gradient_le χ.hasCompactSupport
  let T_χ := TauCeti.W1p.contDiffSMulL (mu := volume) (Omega := (⊤ : Opens (ℝE n))) (p := 2)
    (χ : ℝE n → ℝ) hχ_smooth hM (fun x _ ↦ hχM x) (fun x _ ↦ hgradM x)
  choose Φ_seq hΦ_seq using fun m ↦
    TestFunction.exists_coe_eq_smul_of_contDiffOn hχ_smooth.contDiffOn (φ_seq m)
  refine ⟨Φ_seq, ?_, fun m {x} hxB ↦ ?_⟩
  · have heq (m : ℕ) : w1pTopOf (Φ_seq m) = T_χ (w1pTopOf (φ_seq m)) := by
      dsimp only [T_χ]; rw [TauCeti.W1p.contDiffSMulL_apply]
      exact (TauCeti.W1p.contDiffSMul_ofTestFunctionₗ hχ_smooth hM (fun x _ ↦ hχM x)
        (fun x _ ↦ hgradM x) (φ_seq m) (Φ_seq m) (hΦ_seq m)).symm
    simp_rw [heq]
    rw [← contDiffSMul_fix_of_ae_zero hKR χ (by dsimp [χ]; linarith) hχ_smooth hM hχM hgradM
      u hu_supp]
    exact (T_χ.continuous.tendsto u).comp hu_lim
  · filter_upwards [notMem_tsupport_iff_eventuallyEq.mp (by rwa [χ.tsupport_eq])] with y hy
    change (Φ_seq m : ℝE n → ℝ) y = 0; rw [hΦ_seq m]; simp [hy]

private lemma norm_sq_phaseSpaceWeightCoordLp_exp_sub_le {n : ℕ} (g : CoherentWindow (n + 1))
    (B_rad : ℝ) (j : Fin n) (Φ₁_re Φ₁_im Φ₂_re Φ₂_im : 𝓓((⊤ : Opens (ℝE n)), ℝ))
    (h1_ct : ∀ᵐ x ∂volume, x ∉ Metric.closedBall (0 : ℝE n) B_rad →
      (complexTestFunLp Φ₁_re Φ₁_im : ℝE n → ℂ) x = 0)
    (h2_ct : ∀ᵐ x ∂volume, x ∉ Metric.closedBall (0 : ℝE n) B_rad →
      (complexTestFunLp Φ₂_re Φ₂_im : ℝE n → ℂ) x = 0)
    (h1_gr : ∀ᵐ x ∂volume, x ∉ Metric.closedBall (0 : ℝE n) B_rad →
      (gradCoordLp j.succ (w1pTopOf Φ₁_re) : ℝE n → ℝ) x = 0)
    (h2_gr : ∀ᵐ x ∂volume, x ∉ Metric.closedBall (0 : ℝE n) B_rad →
      (gradCoordLp j.succ (w1pTopOf Φ₂_re) : ℝE n → ℝ) x = 0)
    (h1_gi : ∀ᵐ x ∂volume, x ∉ Metric.closedBall (0 : ℝE n) B_rad →
      (gradCoordLp j.succ (w1pTopOf Φ₁_im) : ℝE n → ℝ) x = 0)
    (h2_gi : ∀ᵐ x ∂volume, x ∉ Metric.closedBall (0 : ℝE n) B_rad →
      (gradCoordLp j.succ (w1pTopOf Φ₂_im) : ℝE n → ℝ) x = 0) :
    ‖phaseSpaceWeightCoordLp g (by fun_prop : Continuous fun y : ℝE n ↦ Real.exp (y 0))
        j.succ Φ₁_re Φ₁_im -
      phaseSpaceWeightCoordLp g (by fun_prop : Continuous fun y : ℝE n ↦ Real.exp (y 0))
        j.succ Φ₂_re Φ₂_im‖ ^ 2 ≤
      ((∫ z, Real.exp (2 * z 0) * (partialCoord g j.succ z) ^ 2) + windowMomentC3 g) *
        Real.exp (2 * B_rad) *
        (‖w1pTopOf Φ₁_re - w1pTopOf Φ₂_re‖ ^ 2 + ‖w1pTopOf Φ₁_im - w1pTopOf Φ₂_im‖ ^ 2) := by
  have hdiff_ct_s : ∀ᵐ x ∂volume, x ∉ Metric.closedBall (0 : ℝE n) B_rad →
      (complexTestFunLp (Φ₁_re - Φ₂_re) (Φ₁_im - Φ₂_im) : ℝE n → ℂ) x = 0 := by
    rw [complexTestFunLp_sub]
    filter_upwards [Lp.coeFn_sub (complexTestFunLp Φ₁_re Φ₁_im) (complexTestFunLp Φ₂_re Φ₂_im),
      h1_ct, h2_ct] with x hs h1 h2 hxB
    rw [hs, Pi.sub_apply, h1 hxB, h2 hxB, sub_zero]
  have hdiff_gr_s : ∀ᵐ x ∂volume, x ∉ Metric.closedBall (0 : ℝE n) B_rad →
      (gradCoordLp j.succ (w1pTopOf (Φ₁_re - Φ₂_re)) : ℝE n → ℝ) x = 0 := by
    rw [w1pTopOf_sub, gradCoordLp_sub]
    filter_upwards [Lp.coeFn_sub (gradCoordLp j.succ (w1pTopOf Φ₁_re))
      (gradCoordLp j.succ (w1pTopOf Φ₂_re)), h1_gr, h2_gr] with x hs h1 h2 hxB
    rw [hs, Pi.sub_apply, h1 hxB, h2 hxB, sub_zero]
  have hdiff_gi_s : ∀ᵐ x ∂volume, x ∉ Metric.closedBall (0 : ℝE n) B_rad →
      (gradCoordLp j.succ (w1pTopOf (Φ₁_im - Φ₂_im)) : ℝE n → ℝ) x = 0 := by
    rw [w1pTopOf_sub, gradCoordLp_sub]
    filter_upwards [Lp.coeFn_sub (gradCoordLp j.succ (w1pTopOf Φ₁_im))
      (gradCoordLp j.succ (w1pTopOf Φ₂_im)), h1_gi, h2_gi] with x hs h1 h2 hxB
    rw [hs, Pi.sub_apply, h1 hxB, h2 hxB, sub_zero]
  rw [phaseSpaceWeightCoordLp_sub, norm_sq_phaseSpaceWeightCoordLp_exp g B_rad j
    (Φ₁_re - Φ₂_re) (Φ₁_im - Φ₂_im) hdiff_ct_s hdiff_gr_s hdiff_gi_s]
  have hle_ct : ‖expWeightLp B_rad (complexTestFunLp (Φ₁_re - Φ₂_re) (Φ₁_im - Φ₂_im))
      hdiff_ct_s‖ ^ 2 ≤ Real.exp (2 * B_rad) *
      (‖w1pTopOf Φ₁_re - w1pTopOf Φ₂_re‖ ^ 2 + ‖w1pTopOf Φ₁_im - w1pTopOf Φ₂_im‖ ^ 2) := by
    refine (norm_sq_expWeightLp_le B_rad _ hdiff_ct_s).trans
      (mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _))
    have h := norm_sq_complexTestFunLp_le (Φ₁_re - Φ₂_re) (Φ₁_im - Φ₂_im)
    rwa [w1pTopOf_sub, w1pTopOf_sub] at h
  have hle_gr : ‖expWeightLp B_rad (gradCoordLp j.succ (w1pTopOf (Φ₁_re - Φ₂_re)))
      hdiff_gr_s‖ ^ 2 ≤ Real.exp (2 * B_rad) * ‖w1pTopOf Φ₁_re - w1pTopOf Φ₂_re‖ ^ 2 := by
    refine (norm_sq_expWeightLp_le B_rad _ hdiff_gr_s).trans
      (mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _))
    rw [w1pTopOf_sub]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_gradCoordLp_le j.succ _) 2
  have hle_gi : ‖expWeightLp B_rad (gradCoordLp j.succ (w1pTopOf (Φ₁_im - Φ₂_im)))
      hdiff_gi_s‖ ^ 2 ≤ Real.exp (2 * B_rad) * ‖w1pTopOf Φ₁_im - w1pTopOf Φ₂_im‖ ^ 2 := by
    refine (norm_sq_expWeightLp_le B_rad _ hdiff_gi_s).trans
      (mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _))
    rw [w1pTopOf_sub]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_gradCoordLp_le j.succ _) 2
  have hCj_nn : 0 ≤ ∫ z, Real.exp (2 * z 0) * (partialCoord g j.succ z) ^ 2 :=
    integral_nonneg fun _ ↦ mul_nonneg (Real.exp_nonneg _) (sq_nonneg _)
  have hc3_nn : 0 ≤ windowMomentC3 g := (windowMomentC3_pos g).le
  calc _ ≤ (∫ z, Real.exp (2 * z 0) * (partialCoord g j.succ z) ^ 2) *
          (Real.exp (2 * B_rad) *
            (‖w1pTopOf Φ₁_re - w1pTopOf Φ₂_re‖ ^ 2 + ‖w1pTopOf Φ₁_im - w1pTopOf Φ₂_im‖ ^ 2)) +
          windowMomentC3 g *
            (Real.exp (2 * B_rad) * ‖w1pTopOf Φ₁_re - w1pTopOf Φ₂_re‖ ^ 2 +
              Real.exp (2 * B_rad) * ‖w1pTopOf Φ₁_im - w1pTopOf Φ₂_im‖ ^ 2) :=
        add_le_add (mul_le_mul_of_nonneg_left hle_ct hCj_nn)
          (mul_le_mul_of_nonneg_left (add_le_add hle_gr hle_gi) hc3_nn)
    _ = _ := by ring

private lemma integrable_and_integral_exp_coord_aux {n : ℕ} (g : CoherentWindow (n + 1))
    (B_rad : ℝ) (j : Fin n) {ψ : Lp ℂ 2 (volume : Measure (ℝE n))}
    {ψ_re ψ_im : TauCeti.W1p volume (⊤ : Opens (ℝE n)) 2}
    {Φ_re_seq Φ_im_seq : ℕ → 𝓓((⊤ : Opens (ℝE n)), ℝ)}
    (hΦ_re_lim : Tendsto (fun m ↦ w1pTopOf (Φ_re_seq m)) atTop (𝓝 ψ_re))
    (hΦ_im_lim : Tendsto (fun m ↦ w1pTopOf (Φ_im_seq m)) atTop (𝓝 ψ_im))
    (hΦ_re_ev0 : ∀ m : ℕ, ∀ {x : ℝE n}, x ∉ Metric.closedBall (0 : ℝE n) B_rad →
      (Φ_re_seq m : ℝE n → ℝ) =ᶠ[𝓝 x] 0)
    (hΦ_im_ev0 : ∀ m : ℕ, ∀ {x : ℝE n}, x ∉ Metric.closedBall (0 : ℝE n) B_rad →
      (Φ_im_seq m : ℝE n → ℝ) =ᶠ[𝓝 x] 0)
    (hψ_supp_B : ∀ᵐ x ∂volume, x ∉ Metric.closedBall (0 : ℝE n) B_rad → (ψ : ℝE n → ℂ) x = 0)
    (hgrad_re_supp : ∀ᵐ x ∂volume,
      x ∉ Metric.closedBall (0 : ℝE n) B_rad → TauCeti.W1p.gradient ψ_re x = 0)
    (hgrad_im_supp : ∀ᵐ x ∂volume,
      x ∉ Metric.closedBall (0 : ℝE n) B_rad → TauCeti.W1p.gradient ψ_im x = 0)
    (hct_supp : ∀ m : ℕ, ∀ᵐ x ∂volume,
      x ∉ Metric.closedBall (0 : ℝE n) B_rad →
      (complexTestFunLp (Φ_re_seq m) (Φ_im_seq m) : ℝE n → ℂ) x = 0)
    (hct_lim : Tendsto (fun m ↦ complexTestFunLp (Φ_re_seq m) (Φ_im_seq m)) atTop (𝓝 ψ))
    (hexp_ct_lim : Tendsto (fun m ↦
      ‖expWeightLp B_rad (complexTestFunLp (Φ_re_seq m) (Φ_im_seq m)) (hct_supp m)‖ ^ 2)
      atTop (𝓝 (‖expWeightLp B_rad ψ hψ_supp_B‖ ^ 2))) :
    Integrable (fun p : ℝE n × ℝE n ↦
      Real.exp (2 * p.2 0) * (p.1 j.succ) ^ 2 * ‖⟪coherentState g p.1 p.2, ψ⟫_ℂ‖ ^ 2)
      (liouvilleMeasure (n + 1)) ∧
    ∫ p : ℝE n × ℝE n,
      Real.exp (2 * p.2 0) * (p.1 j.succ) ^ 2 * ‖⟪coherentState g p.1 p.2, ψ⟫_ℂ‖ ^ 2
      ∂liouvilleMeasure (n + 1) =
      (∫ z, Real.exp (2 * z 0) * (partialCoord g j.succ z) ^ 2) *
        (∫ x, Real.exp (2 * x 0) * ‖(ψ : ℝE n → ℂ) x‖ ^ 2) +
        windowMomentC3 g * ∫ x, Real.exp (2 * x 0) *
          ((TauCeti.W1p.gradient ψ_re x j.succ) ^ 2 +
            (TauCeti.W1p.gradient ψ_im x j.succ) ^ 2) := by
  let wexp : ℝE n → ℝ := fun y ↦ Real.exp (y 0)
  have hwexp_cont : Continuous wexp := by dsimp [wexp]; fun_prop
  let F (m : ℕ) := phaseSpaceWeightCoordLp g hwexp_cont j.succ (Φ_re_seq m) (Φ_im_seq m)
  have hg_re_seq_supp (m : ℕ) : ∀ᵐ x ∂volume, x ∉ Metric.closedBall (0 : ℝE n) B_rad →
      (gradCoordLp j.succ (w1pTopOf (Φ_re_seq m)) : ℝE n → ℝ) x = 0 := by
    filter_upwards [coeFn_gradCoordLp j.succ (w1pTopOf (Φ_re_seq m)),
      partialCoord_testFunction_ae_eq_gradient (Φ_re_seq m) j.succ] with x hc hp hxB
    rw [hc, ← hp]; simp [partialCoord_def, (hΦ_re_ev0 m hxB).fderiv_eq]
  have hg_im_seq_supp (m : ℕ) : ∀ᵐ x ∂volume, x ∉ Metric.closedBall (0 : ℝE n) B_rad →
      (gradCoordLp j.succ (w1pTopOf (Φ_im_seq m)) : ℝE n → ℝ) x = 0 := by
    filter_upwards [coeFn_gradCoordLp j.succ (w1pTopOf (Φ_im_seq m)),
      partialCoord_testFunction_ae_eq_gradient (Φ_im_seq m) j.succ] with x hc hp hxB
    rw [hc, ← hp]; simp [partialCoord_def, (hΦ_im_ev0 m hxB).fderiv_eq]
  have hg_re_ψ_supp : ∀ᵐ x ∂volume,
      x ∉ Metric.closedBall (0 : ℝE n) B_rad → (gradCoordLp j.succ ψ_re : ℝE n → ℝ) x = 0 := by
    filter_upwards [coeFn_gradCoordLp j.succ ψ_re, hgrad_re_supp] with x hc hs hxB
    rw [hc, hs hxB, PiLp.zero_apply]
  have hg_im_ψ_supp : ∀ᵐ x ∂volume,
      x ∉ Metric.closedBall (0 : ℝE n) B_rad → (gradCoordLp j.succ ψ_im : ℝE n → ℝ) x = 0 := by
    filter_upwards [coeFn_gradCoordLp j.succ ψ_im, hgrad_im_supp] with x hc hs hxB
    rw [hc, hs hxB, PiLp.zero_apply]
  have hCj_nn : 0 ≤ ∫ z, Real.exp (2 * z 0) * (partialCoord g j.succ z) ^ 2 :=
    integral_nonneg fun _ ↦ mul_nonneg (Real.exp_nonneg _) (sq_nonneg _)
  have hcauchy : CauchySeq F := by
    refine cauchySeq_of_w1p_bound hΦ_re_lim hΦ_im_lim F
      (mul_nonneg (add_nonneg hCj_nn (windowMomentC3_pos g).le) (Real.exp_nonneg (2 * B_rad)))
      fun m k ↦ norm_sq_phaseSpaceWeightCoordLp_exp_sub_le g B_rad j (Φ_re_seq m) (Φ_im_seq m)
        (Φ_re_seq k) (Φ_im_seq k) (hct_supp m) (hct_supp k) (hg_re_seq_supp m)
        (hg_re_seq_supp k) (hg_im_seq_supp m) (hg_im_seq_supp k)
  have hexp_gr_lim := tendsto_expWeightLp B_rad hg_re_seq_supp hg_re_ψ_supp
    (tendsto_gradCoordLp j.succ hΦ_re_lim)
  have hexp_gi_lim := tendsto_expWeightLp B_rad hg_im_seq_supp hg_im_ψ_supp
    (tendsto_gradCoordLp j.succ hΦ_im_lim)
  have heq_rhs :
      (∫ z, Real.exp (2 * z 0) * (partialCoord g j.succ z) ^ 2) *
        (∫ x, Real.exp (2 * x 0) * ‖(ψ : ℝE n → ℂ) x‖ ^ 2) +
        windowMomentC3 g * ∫ x, Real.exp (2 * x 0) *
          ((TauCeti.W1p.gradient ψ_re x j.succ) ^ 2 +
            (TauCeti.W1p.gradient ψ_im x j.succ) ^ 2) =
        (∫ z, Real.exp (2 * z 0) * (partialCoord g j.succ z) ^ 2) *
          ‖expWeightLp B_rad ψ hψ_supp_B‖ ^ 2 +
          windowMomentC3 g *
            (‖expWeightLp B_rad (gradCoordLp j.succ ψ_re) hg_re_ψ_supp‖ ^ 2 +
              ‖expWeightLp B_rad (gradCoordLp j.succ ψ_im) hg_im_ψ_supp‖ ^ 2) := by
    rw [norm_sq_expWeightLp B_rad ψ hψ_supp_B,
      norm_sq_expWeightLp B_rad (gradCoordLp j.succ ψ_re) hg_re_ψ_supp,
      norm_sq_expWeightLp B_rad (gradCoordLp j.succ ψ_im) hg_im_ψ_supp,
      ← integral_add (integrable_exp_norm_sq_of_ae_support B_rad _ hg_re_ψ_supp)
        (integrable_exp_norm_sq_of_ae_support B_rad _ hg_im_ψ_supp)]
    congr 2; refine integral_congr_ae ?_
    filter_upwards [coeFn_gradCoordLp j.succ ψ_re, coeFn_gradCoordLp j.succ ψ_im] with x hr hi
    rw [hr, hi, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, mul_add]
  have hL : Tendsto (fun m ↦ ‖F m‖ ^ 2) atTop
      (𝓝 ((∫ z, Real.exp (2 * z 0) * (partialCoord g j.succ z) ^ 2) *
        (∫ x, Real.exp (2 * x 0) * ‖(ψ : ℝE n → ℂ) x‖ ^ 2) +
        windowMomentC3 g * ∫ x, Real.exp (2 * x 0) *
          ((TauCeti.W1p.gradient ψ_re x j.succ) ^ 2 +
            (TauCeti.W1p.gradient ψ_im x j.succ) ^ 2))) := by
    rw [heq_rhs]
    simp_rw [F, norm_sq_phaseSpaceWeightCoordLp_exp g B_rad j _ _ (hct_supp _)
      (hg_re_seq_supp _) (hg_im_seq_supp _)]
    exact (tendsto_const_nhds.mul hexp_ct_lim).add
      (tendsto_const_nhds.mul (hexp_gr_lim.add hexp_gi_lim))
  have hmain := integrable_and_integral_of_phaseSpace_limit g hwexp_cont j.succ hct_lim hcauchy hL
  have hw_sq (p : ℝE n × ℝE n) : (wexp p.2) ^ 2 = Real.exp (2 * p.2 0) := by
    dsimp only [wexp]; rw [← Real.exp_nat_mul]; push_cast; ring_nf
  simpa only [hw_sq] using hmain

private lemma integrable_and_integral_exp_xiTilde_aux {n : ℕ} (g : CoherentWindow (n + 1))
    {ψ : Lp ℂ 2 (volume : Measure (ℝE n))}
    {ψ_re ψ_im : TauCeti.W1p volume (⊤ : Opens (ℝE n)) 2}
    (hψ_re : (lpRe (volume : Measure (ℝE n)) ψ : ℝE n → ℝ) =ᵐ[volume] TauCeti.W1p.value ψ_re)
    (hψ_im : (lpIm (volume : Measure (ℝE n)) ψ : ℝE n → ℝ) =ᵐ[volume] TauCeti.W1p.value ψ_im)
    {K : Set (ℝE n)} (hK : IsCompact K)
    (hψ_supp : ∀ᵐ x ∂volume, x ∉ K → (ψ : ℝE n → ℂ) x = 0) :
    Integrable (fun p : ℝE n × ℝE n ↦
      Real.exp (2 * p.2 0) * (∑ j : Fin n, (p.1 j.succ) ^ 2) *
        ‖⟪coherentState g p.1 p.2, ψ⟫_ℂ‖ ^ 2) (liouvilleMeasure (n + 1)) ∧
    ∫ p : ℝE n × ℝE n, Real.exp (2 * p.2 0) * (∑ j : Fin n, (p.1 j.succ) ^ 2) *
        ‖⟪coherentState g p.1 p.2, ψ⟫_ℂ‖ ^ 2 ∂liouvilleMeasure (n + 1) =
      windowMomentC2 g * (∫ x, Real.exp (2 * x 0) * ‖(ψ : ℝE n → ℂ) x‖ ^ 2) +
        windowMomentC3 g * (∑ j : Fin n, ∫ x, Real.exp (2 * x 0) *
          ((TauCeti.W1p.gradient ψ_re x j.succ) ^ 2 +
            (TauCeti.W1p.gradient ψ_im x j.succ) ^ 2)) := by
  obtain ⟨R_K, hR_K⟩ := hK.isBounded.subset_closedBall (0 : ℝE n)
  let R : ℝ := max R_K 0
  have hKR : K ⊆ Metric.closedBall (0 : ℝE n) R :=
    hR_K.trans (Metric.closedBall_subset_closedBall (le_max_left R_K 0))
  let B_rad : ℝ := R + 2
  have hKB : K ⊆ Metric.closedBall (0 : ℝE n) B_rad :=
    hKR.trans (Metric.closedBall_subset_closedBall (by dsimp [B_rad]; linarith))
  have hψ_re_supp : ∀ᵐ x ∂volume, x ∉ K → TauCeti.W1p.value ψ_re x = 0 := by
    filter_upwards [hψ_supp, coeFn_lpRe volume ψ, hψ_re] with x hxs hre hv hx
    rw [← hv, hre, hxs hx, Complex.zero_re]
  have hψ_im_supp : ∀ᵐ x ∂volume, x ∉ K → TauCeti.W1p.value ψ_im x = 0 := by
    filter_upwards [hψ_supp, coeFn_lpIm volume ψ, hψ_im] with x hxs him hv hx
    rw [← hv, him, hxs hx, Complex.zero_im]
  obtain ⟨Φ_re_seq, hΦ_re_lim, hΦ_re_ev0⟩ :=
    exists_cutoff_seq_ofTestFunction_tendsto (le_max_right R_K 0) hKR hψ_re_supp
  obtain ⟨Φ_im_seq, hΦ_im_lim, hΦ_im_ev0⟩ :=
    exists_cutoff_seq_ofTestFunction_tendsto (le_max_right R_K 0) hKR hψ_im_supp
  have hct_supp (m : ℕ) : ∀ᵐ x ∂volume,
      x ∉ Metric.closedBall (0 : ℝE n) B_rad →
      (complexTestFunLp (Φ_re_seq m) (Φ_im_seq m) : ℝE n → ℂ) x = 0 := by
    filter_upwards [coeFn_complexTestFunLp (Φ_re_seq m) (Φ_im_seq m)] with x hct hxB
    rw [hct, complexTestFun, (hΦ_re_ev0 m hxB).eq_of_nhds, (hΦ_im_ev0 m hxB).eq_of_nhds]
    simp
  have hψ_supp_B : ∀ᵐ x ∂volume,
      x ∉ Metric.closedBall (0 : ℝE n) B_rad → (ψ : ℝE n → ℂ) x = 0 :=
    hψ_supp.mono fun x hx hxB ↦ hx fun hxK ↦ hxB (hKB hxK)
  have hgrad_re_supp : ∀ᵐ x ∂volume,
      x ∉ Metric.closedBall (0 : ℝE n) B_rad → TauCeti.W1p.gradient ψ_re x = 0 := by
    have hg := TauCeti.W1p.gradient_ae_eq_zero_of_value_ae_eq_zero_of_isClosed (u := ψ_re)
      hK.isClosed (by simpa only [Opens.coe_top, Measure.restrict_univ] using hψ_re_supp)
    simp only [Opens.coe_top, Measure.restrict_univ] at hg
    exact hg.mono fun x hx hxB ↦ hx fun hxK ↦ hxB (hKB hxK)
  have hgrad_im_supp : ∀ᵐ x ∂volume,
      x ∉ Metric.closedBall (0 : ℝE n) B_rad → TauCeti.W1p.gradient ψ_im x = 0 := by
    have hg := TauCeti.W1p.gradient_ae_eq_zero_of_value_ae_eq_zero_of_isClosed (u := ψ_im)
      hK.isClosed (by simpa only [Opens.coe_top, Measure.restrict_univ] using hψ_im_supp)
    simp only [Opens.coe_top, Measure.restrict_univ] at hg
    exact hg.mono fun x hx hxB ↦ hx fun hxK ↦ hxB (hKB hxK)
  have hct_lim := tendsto_complexTestFunLp hψ_re hψ_im hΦ_re_lim hΦ_im_lim
  have hexp_ct_lim := tendsto_expWeightLp B_rad hct_supp hψ_supp_B hct_lim
  have hj_res (j : Fin n) := integrable_and_integral_exp_coord_aux g B_rad j hΦ_re_lim hΦ_im_lim
    hΦ_re_ev0 hΦ_im_ev0 hψ_supp_B hgrad_re_supp hgrad_im_supp hct_supp hct_lim hexp_ct_lim
  have hsum_eq : (fun p : ℝE n × ℝE n ↦ Real.exp (2 * p.2 0) * (∑ j : Fin n, (p.1 j.succ) ^ 2) *
      ‖⟪coherentState g p.1 p.2, ψ⟫_ℂ‖ ^ 2) =
      fun p ↦ ∑ j : Fin n,
        Real.exp (2 * p.2 0) * (p.1 j.succ) ^ 2 * ‖⟪coherentState g p.1 p.2, ψ⟫_ℂ‖ ^ 2 := by
    ext p; rw [Finset.mul_sum, Finset.sum_mul]
  refine ⟨hsum_eq ▸ integrable_finsetSum _ fun j _ ↦ (hj_res j).1, ?_⟩
  rw [hsum_eq, integral_finsetSum _ fun j _ ↦ (hj_res j).1]
  simp_rw [fun j ↦ (hj_res j).2]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, ← windowMomentC2_def]

/-- Integrability of `e^{2y₀} |\tilde{ξ}|² |⟪e_{ξ,y}, ψ⟫|²` with respect to Liouville measure for
compactly supported `ψ ∈ H¹(ℝⁿ⁺¹)`. -/
theorem integrable_exp_xiTilde_sq_norm_coherentTransform {n : ℕ}
    (g : CoherentWindow (n + 1))
    {ψ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin (n + 1))))}
    {ψ_re ψ_im : TauCeti.W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) 2}
    (hψ_re : (lpRe (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) ψ :
      EuclideanSpace ℝ (Fin (n + 1)) → ℝ) =ᵐ[volume] TauCeti.W1p.value ψ_re)
    (hψ_im : (lpIm (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) ψ :
      EuclideanSpace ℝ (Fin (n + 1)) → ℝ) =ᵐ[volume] TauCeti.W1p.value ψ_im)
    {K : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hK : IsCompact K)
    (hψ_supp : ∀ᵐ x ∂volume, x ∉ K → (ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℂ) x = 0) :
    Integrable (fun p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) ↦
      Real.exp (2 * p.2 0) * (∑ j : Fin n, (p.1 j.succ) ^ 2) *
        ‖⟪coherentState g p.1 p.2, ψ⟫_ℂ‖ ^ 2)
      (liouvilleMeasure (n + 1)) :=
  (integrable_and_integral_exp_xiTilde_aux g hψ_re hψ_im hK hψ_supp).1

/-- Weighted transversal frequency quadratic-form identity for the coherent state transform on
compactly supported `H¹(ℝⁿ⁺¹)` functions (`Lemma 3.4`). -/
theorem integral_exp_xiTilde_sq_norm_coherentTransform {n : ℕ}
    (g : CoherentWindow (n + 1))
    {ψ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin (n + 1))))}
    {ψ_re ψ_im : TauCeti.W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) 2}
    (hψ_re : (lpRe (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) ψ :
      EuclideanSpace ℝ (Fin (n + 1)) → ℝ) =ᵐ[volume] TauCeti.W1p.value ψ_re)
    (hψ_im : (lpIm (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) ψ :
      EuclideanSpace ℝ (Fin (n + 1)) → ℝ) =ᵐ[volume] TauCeti.W1p.value ψ_im)
    {K : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hK : IsCompact K)
    (hψ_supp : ∀ᵐ x ∂volume, x ∉ K → (ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℂ) x = 0) :
    ∫ p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)),
      Real.exp (2 * p.2 0) * (∑ j : Fin n, (p.1 j.succ) ^ 2) *
        ‖⟪coherentState g p.1 p.2, ψ⟫_ℂ‖ ^ 2 ∂liouvilleMeasure (n + 1) =
      windowMomentC2 g *
        (∫ x, Real.exp (2 * x 0) * ‖(ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℂ) x‖ ^ 2) +
        windowMomentC3 g * (∑ j : Fin n, ∫ x, Real.exp (2 * x 0) *
          ((TauCeti.W1p.gradient ψ_re x j.succ) ^ 2 +
            (TauCeti.W1p.gradient ψ_im x j.succ) ^ 2)) :=
  (integrable_and_integral_exp_xiTilde_aux g hψ_re hψ_im hK hψ_supp).2

/-- Unconditional non-degenerate joint-hypothesis witness for the coherent-state quadratic-form
identities (`Lemma 3.3` and `Lemma 3.4`): for every `n : ℕ`, with `K = closedBall 0 1 ⊆ ℝⁿ⁺¹`,
there exist a normalized coherent window `g`, a nonzero compactly supported `ψ ∈ L²(ℝⁿ⁺¹)` with
`H¹` real and imaginary parts `ψ_re, ψ_im` supported in `K`, satisfying both `Lemma 3.3` and
`Lemma 3.4` with `0 < windowMomentC3 g` and `0 < ∫ x, exp (2 * x 0) * ‖ψ x‖ ^ 2`. -/
theorem coherentTransform_quadraticForm_nonvacuity_witness (n : ℕ) :
    let K : Set (EuclideanSpace ℝ (Fin (n + 1))) := Metric.closedBall 0 1
    IsCompact K ∧
    ∃ (g : CoherentWindow (n + 1))
      (ψ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))))
      (ψ_re ψ_im : TauCeti.W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) 2),
      ψ ≠ 0 ∧
      0 < windowMomentC3 g ∧
      0 < ∫ x : EuclideanSpace ℝ (Fin (n + 1)),
        Real.exp (2 * x 0) * ‖(ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℂ) x‖ ^ 2 ∧
      (lpRe (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) ψ :
        EuclideanSpace ℝ (Fin (n + 1)) → ℝ) =ᵐ[volume] TauCeti.W1p.value ψ_re ∧
      (lpIm (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) ψ :
        EuclideanSpace ℝ (Fin (n + 1)) → ℝ) =ᵐ[volume] TauCeti.W1p.value ψ_im ∧
      (∀ᵐ x ∂volume, x ∉ K → (ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℂ) x = 0) ∧
      (∫ p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)),
        (p.1 0) ^ 2 * ‖⟪coherentState g p.1 p.2, ψ⟫_ℂ‖ ^ 2 ∂liouvilleMeasure (n + 1) =
        (∫ x, ((TauCeti.W1p.gradient ψ_re x 0) ^ 2 + (TauCeti.W1p.gradient ψ_im x 0) ^ 2)) +
          windowMomentC1 g * ‖ψ‖ ^ 2) ∧
      (∫ p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)),
        Real.exp (2 * p.2 0) * (∑ j : Fin n, (p.1 j.succ) ^ 2) *
          ‖⟪coherentState g p.1 p.2, ψ⟫_ℂ‖ ^ 2 ∂liouvilleMeasure (n + 1) =
        windowMomentC2 g *
          (∫ x, Real.exp (2 * x 0) * ‖(ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℂ) x‖ ^ 2) +
          windowMomentC3 g * (∑ j : Fin n, ∫ x, Real.exp (2 * x 0) *
            ((TauCeti.W1p.gradient ψ_re x j.succ) ^ 2 +
              (TauCeti.W1p.gradient ψ_im x j.succ) ^ 2))) := by
  intro K
  have hK : IsCompact K := isCompact_closedBall 0 1
  obtain ⟨g, _⟩ := exists_unitBallCoherentWindow (n + 1)
  let χ : ContDiffBump (0 : ℝE n) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let φ : 𝓓((⊤ : Opens (ℝE n)), ℝ) :=
    ⟨χ, χ.contDiff, χ.hasCompactSupport, fun _ _ ↦ trivial⟩
  let ψ : Lp ℂ 2 (volume : Measure (ℝE n)) := complexTestFunLp φ 0
  let ψ_re : TauCeti.W1p volume (⊤ : Opens (ℝE n)) 2 := w1pTopOf φ
  let ψ_im : TauCeti.W1p volume (⊤ : Opens (ℝE n)) 2 := 0
  have hψ_ae : (ψ : ℝE n → ℂ) =ᵐ[volume] fun x ↦ (χ x : ℂ) := by
    filter_upwards [coeFn_complexTestFunLp φ 0] with x hx
    rw [hx, complexTestFun]
    change (χ x : ℂ) + Complex.I * ((0 : 𝓓((⊤ : Opens (ℝE n)), ℝ)) x : ℂ) = (χ x : ℂ)
    simp
  have hψ_supp : ∀ᵐ x ∂volume, x ∉ K → (ψ : ℝE n → ℂ) x = 0 := by
    filter_upwards [hψ_ae] with x hx hxK
    have hx_not : x ∉ tsupport (χ : ℝE n → ℝ) := by rwa [χ.tsupport_eq]
    rw [hx, image_eq_zero_of_notMem_tsupport hx_not, Complex.ofReal_zero]
  have hψ_re : (lpRe (volume : Measure (ℝE n)) ψ : ℝE n → ℝ) =ᵐ[volume] TauCeti.W1p.value ψ_re := by
    filter_upwards [coeFn_lpRe volume ψ, hψ_ae,
      TauCeti.W1p.value_ofTestFunctionₗ_top_ae (mu := volume) (p := 2) φ] with x hre hpsi hv
    rw [hre, hpsi, Complex.ofReal_re, hv]; rfl
  have hψ_im : (lpIm (volume : Measure (ℝE n)) ψ : ℝE n → ℝ) =ᵐ[volume] TauCeti.W1p.value ψ_im := by
    have hzero : (TauCeti.W1p.value ψ_im : ℝE n → ℝ) =ᵐ[volume] 0 := by
      have h0 : TauCeti.W1p.value ψ_im = 0 := by
        dsimp only [ψ_im]
        rw [← TauCeti.W1p.valueL_apply (mu := volume) (Omega := (⊤ : Opens (ℝE n))) (p := 2),
          map_zero]
      rw [h0]
      simpa only [Opens.coe_top, Measure.restrict_univ] using
        Lp.coeFn_zero ℝ 2 (volume.restrict ((⊤ : Opens (ℝE n)) : Set (ℝE n)))
    filter_upwards [coeFn_lpIm volume ψ, hψ_ae, hzero] with x him hpsi hz
    rw [him, hpsi, Complex.ofReal_im, hz, Pi.zero_apply]
  have hcont : Continuous (fun x : ℝE n ↦ Real.exp (2 * x 0) * (χ x) ^ 2) := by
    have hχc : Continuous (χ : ℝE n → ℝ) := χ.continuous
    fun_prop
  have hsupp_exp : HasCompactSupport (fun x : ℝE n ↦ Real.exp (2 * x 0) * (χ x) ^ 2) :=
    (χ.hasCompactSupport.comp_left (g := fun t : ℝ ↦ t ^ 2) (by norm_num)).mul_left
  have hint_pos_χ : 0 < ∫ x : ℝE n, Real.exp (2 * x 0) * (χ x) ^ 2 := by
    rw [integral_pos_iff_support_of_nonneg
      (fun x ↦ mul_nonneg (Real.exp_nonneg _) (sq_nonneg _))
      (hcont.integrable_of_hasCompactSupport hsupp_exp)]
    refine (isOpen_ne_fun hcont continuous_const).measure_pos volume ⟨0, ?_⟩
    have hχ0 : χ 0 = 1 := χ.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num))
    simp [hχ0]
  have hexp_eq : (fun x : ℝE n ↦ Real.exp (2 * x 0) * ‖(ψ : ℝE n → ℂ) x‖ ^ 2) =ᵐ[volume]
      fun x : ℝE n ↦ Real.exp (2 * x 0) * (χ x) ^ 2 := by
    filter_upwards [hψ_ae] with x hx
    rw [hx, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hψ_exp_pos : 0 < ∫ x : ℝE n, Real.exp (2 * x 0) * ‖(ψ : ℝE n → ℂ) x‖ ^ 2 := by
    rwa [integral_congr_ae hexp_eq]
  have hψ_ne : ψ ≠ 0 := by
    intro h0
    have hae0 : (ψ : ℝE n → ℂ) =ᵐ[volume] 0 := by
      rw [h0]; exact Lp.coeFn_zero ℂ 2 volume
    have hint0 : ∫ x : ℝE n, Real.exp (2 * x 0) * ‖(ψ : ℝE n → ℂ) x‖ ^ 2 = 0 := by
      have hae_z : (fun x : ℝE n ↦ Real.exp (2 * x 0) * ‖(ψ : ℝE n → ℂ) x‖ ^ 2) =ᵐ[volume] 0 :=
        hae0.mono fun x hx ↦ by dsimp only; rw [hx, Pi.zero_apply, norm_zero]; norm_num
      rw [integral_congr_ae hae_z]
      exact integral_zero _ _
    linarith
  exact ⟨hK, g, ψ, ψ_re, ψ_im, hψ_ne, windowMomentC3_pos g, hψ_exp_pos, hψ_re, hψ_im, hψ_supp,
    integral_xi0_sq_norm_coherentTransform g hψ_re hψ_im,
    integral_exp_xiTilde_sq_norm_coherentTransform g hψ_re hψ_im hK hψ_supp⟩

end HyperbolicTransformAndUpperBound

end Papers.arxiv_2406_16657
