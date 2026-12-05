module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Florentin Münch, Melchior Wirth, Haonan Zhang, "Intertwining Curvature Bounds for Graphs and
Quantum Markov Semigroups", arXiv:2401.05179 (v1), https://arxiv.org/abs/2401.05179v1.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/


public import Papers.arxiv_2401_05179.QMS.IntertwiningCriterion

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.InnerProductSpace.Positive.Basic
import TauCeti.Analysis.InnerProductSpace.Symmetric.FunctionalCalculus

/-!
# Intertwining Curvature Bounds and Operator-Mean Gradient Estimates for QMS

Formalizes Section 3 (lines 1046–1132) of Münch, Wirth, and Zhang (`arXiv:2401.05179v1`):

1. **Gradient estimate $\mathrm{GE}_\Lambda(K, \infty)$** (`SatisfiesGradEst` for self-adjoint
   observables and `SatisfiesGradEstAll` for arbitrary matrices) and its independence from the
   choice of first-order differential calculus (`satisfiesGradEst_iff_of_fodc`,
   `satisfiesGradEstAll_iff_of_fodc`).
2. **Intertwining curvature lower bound** (`HasIntertwiningCurvature`), its consequence for
   Bakry–Émery curvature on all matrices (`HasIntertwiningCurvature.bakryEmery`), and its
   infinitesimal $\Gamma_2$-type characterization
   (`hasIntertwiningCurvature_iff_exists_vecGenerator`, `prop:Gamma_2_intertwining_QMS`).
3. **Gradient estimate from intertwining curvature**
   (`HasIntertwiningCurvature.satisfiesGradEstAll` and `HasIntertwiningCurvature.satisfiesGradEst`,
   `thm:grad_est_from_intertwining_QMS` and `rmk:Bakry-Emery_from_intertwining_QMS`), proved via
   Donoghue's interpolation theorem (`Matrix.IsOperatorMean.donoghue_interpolation_hilbert`).

## Formalization notes

* In `Draft_2024_01_09_f.tex` lines 1070–1073 (`HasIntertwiningCurvature` conditions (a)–(d)),
  the conditions are written for $t \in \mathbb{R}$, while the semigroup parameter domain is
  $t \ge 0$ (`hasIntertwiningCurvature_neg_time_counterexample` shows condition (d) fails at
  $t = -1 < 0$ for every $K < 1$ when $K = 1/2$ holds for $t \ge 0$).
* In `Draft_2024_01_09_f.tex` line 1080, the
  intertwining relation is printed as $\vec{\mathcal{L}}\partial = \partial\vec{\mathcal{L}}$ (a
  typographical error for $\vec{\mathcal{L}}\partial = \partial\mathcal{L}$) and the commutation
  relation $\vec{\mathcal{L}} V_s = V_s \vec{\mathcal{L}}$ is omitted from the statement although
  used in the proof of `\label{thm:intertwining_QMS_very_commuting}` (line 1290).
-/

@[expose] public section

open scoped ComplexOrder MatrixOrder Matrix InnerProductSpace

namespace Papers.arxiv_2401_05179

namespace QuantumMarkovSemigroup

section IntertwiningQMS

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {σ : Matrix ι ι ℂ} {hσ : σ.PosDef} {L : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ}

attribute [local instance] FirstOrderDiffCalc.addCommGroup FirstOrderDiffCalc.moduleC
  FirstOrderDiffCalc.finiteDim FirstOrderDiffCalc.bimodule

section WithCalculus

variable (C : FirstOrderDiffCalc hσ L)

section DonoghueGradientEstimate

private lemma gnsBimoduleInner_twistedV_negI_eq_J {τm : Matrix ι ι ℂ} (hτm : τm.PosDef) (η : C.F) :
    gnsBimoduleInner τm η (twistedV C τm (-Complex.I) η) =
      gnsBimoduleInner τm (C.J (analyticExtension C (-Complex.I / 2) η))
        (C.J (analyticExtension C (-Complex.I / 2) η)) := by
  have hIh : Complex.I * (-Complex.I / 2) = 1 / 2 := by
    rw [mul_div_assoc', mul_neg, Complex.I_mul_I, neg_neg]
  have hIh' : -Complex.I * (-Complex.I / 2) = -1 / 2 := by
    rw [mul_div_assoc', neg_mul, mul_neg, neg_neg, Complex.I_mul_I, neg_div]
  let L' := matrixCpow τm (1 / 2 : ℂ) * matrixCpow σ (-1 / 2 : ℂ)
  let R' := matrixCpow σ (1 / 2 : ℂ) * matrixCpow τm (-1 / 2 : ℂ)
  let ζ := analyticExtension C (-Complex.I / 2) η
  have hcpow_conj : ∀ {A B : Matrix ι ι ℂ} (hA : A.PosDef) (hB : B.PosDef),
      (matrixCpow A (1 / 2 : ℂ) * matrixCpow B (-1 / 2 : ℂ)) * B *
        (matrixCpow A (1 / 2 : ℂ) * matrixCpow B (-1 / 2 : ℂ))ᴴ = A := fun {A B} hA hB ↦ by
    rw [Matrix.conjTranspose_mul, (matrixCpow_half_posDef hA).isHermitian.eq,
      (matrixCpow_neg_half_posDef hB).isHermitian.eq]
    have hBmid : matrixCpow B (-1 / 2 : ℂ) * B * matrixCpow B (-1 / 2 : ℂ) = 1 := by
      conv_lhs => lhs; rhs; rw [← matrixCpow_one hB]
      rw [← matrixCpow_add hB, ← matrixCpow_add hB]
      norm_num; exact matrixCpow_zero hB
    calc (matrixCpow A (1 / 2) * matrixCpow B (-1 / 2)) * B *
          (matrixCpow B (-1 / 2) * matrixCpow A (1 / 2))
        = matrixCpow A (1 / 2) * (matrixCpow B (-1 / 2) * B * matrixCpow B (-1 / 2)) *
            matrixCpow A (1 / 2) := by simp only [Matrix.mul_assoc]
      _ = matrixCpow A (1 / 2) * matrixCpow A (1 / 2) := by rw [hBmid, Matrix.mul_one]
      _ = A := matrixCpow_half_sq hA
  have hR' : R' * τm * R'ᴴ = σ := hcpow_conj hσ hτm
  have hL' : L' * σ * L'ᴴ = τm := hcpow_conj hτm hσ
  have hstep1 : gnsBimoduleInner τm (twistedV C τm (-Complex.I / 2) η)
        (twistedV C τm (-Complex.I / 2) η) =
      gnsBimoduleInner σ (HilbertCStarBimodule.leftAct L' ζ)
        (HilbertCStarBimodule.leftAct L' ζ) := by
    have htw : twistedV C τm (-Complex.I / 2) η =
        HilbertCStarBimodule.rightAct (HilbertCStarBimodule.leftAct L' ζ) R' := by
      simp [twistedV_def, hIh, hIh', L', R', ζ]
    rw [htw, gnsBimoduleInner_def, modInner_rightAct_right, modInner_rightAct_left]
    have hcy : normTrace ((R'ᴴ * HilbertCStarBimodule.modInner
          (HilbertCStarBimodule.leftAct L' ζ) (HilbertCStarBimodule.leftAct L' ζ) * R') * τm) =
        normTrace (HilbertCStarBimodule.modInner
          (HilbertCStarBimodule.leftAct L' ζ) (HilbertCStarBimodule.leftAct L' ζ) *
          (R' * τm * R'ᴴ)) := by
      rw [Matrix.mul_assoc R'ᴴ _ R', Matrix.mul_assoc R'ᴴ _ τm, normTrace_mul_comm R'ᴴ _]
      simp only [Matrix.mul_assoc]
    rw [hcy, hR']; rfl
  have hJ_bim : C.J (HilbertCStarBimodule.leftAct L' ζ) =
      HilbertCStarBimodule.rightAct (C.J ζ) L' := by
    have hb := C.J_bimod L' ζ 1
    rw [HilbertCStarBimodule.rightAct_one] at hb
    have hmodL : modularPower σ (1 / 2) L'ᴴ = L' := by
      rw [modularPower_def, Matrix.conjTranspose_mul,
        (matrixCpow_half_posDef hτm).isHermitian.eq,
        (matrixCpow_neg_half_posDef hσ).isHermitian.eq]
      have hhalf_eq : matrixCpow σ (-(1 / 2 : ℂ)) = matrixCpow σ (-1 / 2 : ℂ) := by
        congr 1; ring
      rw [hhalf_eq]
      calc matrixCpow σ (1 / 2 : ℂ) * (matrixCpow σ (-1 / 2 : ℂ) * matrixCpow τm (1 / 2 : ℂ)) *
            matrixCpow σ (-1 / 2 : ℂ)
          = (matrixCpow σ (1 / 2 : ℂ) * matrixCpow σ (-1 / 2 : ℂ)) *
              (matrixCpow τm (1 / 2 : ℂ) * matrixCpow σ (-1 / 2 : ℂ)) := by
            simp only [Matrix.mul_assoc]
        _ = L' := by
            rw [← matrixCpow_add hσ]
            have h0 : (1 / 2 : ℂ) + -1 / 2 = 0 := by ring
            rw [h0, matrixCpow_zero hσ, Matrix.one_mul]
    have hmod1 : modularPower σ (1 / 2) (1 : Matrix ι ι ℂ)ᴴ = 1 := by
      rw [Matrix.conjTranspose_one, modularPower_def, Matrix.mul_one, ← matrixCpow_add hσ,
        add_neg_cancel, matrixCpow_zero hσ]
    rw [hb, hmodL, hmod1, HilbertCStarBimodule.leftAct_one]
  have hstep2 : gnsBimoduleInner σ (HilbertCStarBimodule.rightAct (C.J ζ) L')
        (HilbertCStarBimodule.rightAct (C.J ζ) L') =
      gnsBimoduleInner τm (C.J ζ) (C.J ζ) := by
    rw [gnsBimoduleInner_def, modInner_rightAct_right, modInner_rightAct_left]
    have hcy : normTrace ((L'ᴴ * HilbertCStarBimodule.modInner (C.J ζ) (C.J ζ) * L') * σ) =
        normTrace (HilbertCStarBimodule.modInner (C.J ζ) (C.J ζ) * (L' * σ * L'ᴴ)) := by
      rw [Matrix.mul_assoc L'ᴴ _ L', Matrix.mul_assoc L'ᴴ _ σ, normTrace_mul_comm L'ᴴ _]
      simp only [Matrix.mul_assoc]
    rw [hcy, hL']; rfl
  rw [gnsBimoduleInner_twistedV_negI C hτm η, hstep1,
    ← C.J_inner (HilbertCStarBimodule.leftAct L' ζ) (HilbertCStarBimodule.leftAct L' ζ),
    hJ_bim, hstep2]

private lemma linearMap_comm_analyticExtension {T : C.F →ₗ[ℂ] C.F}
    (hcomm : ∀ (s : ℝ) (ξ : C.F), T (C.V s ξ) = C.V s (T ξ)) (z : ℂ) (ξ : C.F) :
    T (analyticExtension C z ξ) = analyticExtension C z (T ξ) := by
  have : CompleteSpace (GNSBimodule C.F hσ) := FiniteDimensional.completeSpace ℂ _
  let Tclm : GNSBimodule C.F hσ →L[ℂ] GNSBimodule C.F hσ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun x ↦ toGNSBimodule C.F hσ (T x.toVal)
        map_add' := fun x y ↦ by apply GNSBimodule.ext; simp [map_add]
        map_smul' := fun c x ↦ by apply GNSBimodule.ext; simp [map_smul] }
  let _ : NormedAlgebra ℝ (GNSBimodule C.F hσ →L[ℂ] GNSBimodule C.F hσ) :=
    NormedAlgebra.restrictScalars ℝ ℂ _
  have hreal : ∀ (s : ℝ) (x : GNSBimodule C.F hσ),
      Tclm (NormedSpace.exp ((s : ℂ) • fodcGenerator C) x) =
        NormedSpace.exp ((s : ℂ) • fodcGenerator C) (Tclm x) := fun s x ↦ by
    apply GNSBimodule.ext
    have hv1 := exp_fodcGenerator_real C s x.toVal
    have hv2 := exp_fodcGenerator_real C s (T x.toVal)
    change T (NormedSpace.exp ((s : ℂ) • fodcGenerator C) (toGNSBimodule C.F hσ x.toVal)).toVal =
      (NormedSpace.exp ((s : ℂ) • fodcGenerator C) (toGNSBimodule C.F hσ (T x.toVal))).toVal
    rw [hv1, hv2]; exact hcomm s x.toVal
  have hasDeriv0 : ∀ x : GNSBimodule C.F hσ,
      HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((s : ℂ) • fodcGenerator C) x)
        (fodcGenerator C x) 0 := fun x ↦ by
    have hof : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((s : ℂ) • fodcGenerator C))
        (fodcGenerator C) 0 := by
      simpa [Complex.coe_smul] using hasDerivAt_exp_smul_const' (𝕂 := ℝ) (fodcGenerator C) 0
    have hclm := ((ContinuousLinearMap.apply ℂ (GNSBimodule C.F hσ) x).restrictScalars
      ℝ).hasFDerivAt (x := NormedSpace.exp ((0 : ℂ) • fodcGenerator C)) |>.comp_hasDerivAt 0 hof
    simpa [Function.comp_def] using hclm
  have hG : ∀ x : GNSBimodule C.F hσ,
      Tclm (fodcGenerator C x) = fodcGenerator C (Tclm x) := fun x ↦ by
    have hd1 : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((s : ℂ) • fodcGenerator C) (Tclm x))
        (Tclm (fodcGenerator C x)) 0 := by
      have hclm := ((Tclm.restrictScalars ℝ).hasFDerivAt
        (x := NormedSpace.exp ((0 : ℂ) • fodcGenerator C) x)).comp_hasDerivAt 0 (hasDeriv0 x)
      exact hclm.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ (hreal s x).symm)
    exact hd1.unique (hasDeriv0 (Tclm x))
  have hpow : ∀ (n : ℕ) (x : GNSBimodule C.F hσ),
      Tclm (((z • fodcGenerator C) ^ n) x) = ((z • fodcGenerator C) ^ n) (Tclm x) := by
    intro n; induction n with
    | zero => intro x; simp
    | succ n ih =>
      intro x
      rw [pow_succ']
      change Tclm ((z • fodcGenerator C) (((z • fodcGenerator C) ^ n) x)) =
        (z • fodcGenerator C) (((z • fodcGenerator C) ^ n) (Tclm x))
      rw [smul_apply, Tclm.map_smul, hG, ih, smul_apply]
  let _ : NormedAlgebra ℚ (GNSBimodule C.F hσ →L[ℂ] GNSBimodule C.F hσ) :=
    NormedAlgebra.restrictScalars ℚ ℂ _
  have h1' : HasSum (fun n : ℕ ↦
      (ContinuousLinearMap.apply ℂ (GNSBimodule C.F hσ) (Tclm (toGNSBimodule C.F hσ ξ)))
        ((n.factorial : ℂ)⁻¹ • (z • fodcGenerator C) ^ n))
      (Tclm (NormedSpace.exp (z • fodcGenerator C) (toGNSBimodule C.F hσ ξ))) := by
    rw [show (fun n : ℕ ↦
        (ContinuousLinearMap.apply ℂ (GNSBimodule C.F hσ) (Tclm (toGNSBimodule C.F hσ ξ)))
          ((n.factorial : ℂ)⁻¹ • (z • fodcGenerator C) ^ n)) =
        fun n : ℕ ↦ Tclm ((ContinuousLinearMap.apply ℂ (GNSBimodule C.F hσ)
          (toGNSBimodule C.F hσ ξ)) ((n.factorial : ℂ)⁻¹ • (z • fodcGenerator C) ^ n)) from
      funext fun n ↦ by
        simp only [ContinuousLinearMap.apply_apply, smul_apply, Tclm.map_smul, hpow n]]
    exact ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (z • fodcGenerator C)).mapL
      (ContinuousLinearMap.apply ℂ (GNSBimodule C.F hσ) (toGNSBimodule C.F hσ ξ))).mapL Tclm
  exact congrArg GNSBimodule.toVal <| h1'.unique
    ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (z • fodcGenerator C)).mapL
      (ContinuousLinearMap.apply ℂ (GNSBimodule C.F hσ) (Tclm (toGNSBimodule C.F hσ ξ))))

private lemma adjoint_comp_comp_le_of_re_inner_le {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [FiniteDimensional ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [FiniteDimensional ℂ H₂]
    (T : H₁ →ₗ[ℂ] H₂) {B₁ : H₁ →ₗ[ℂ] H₁} {B₂ : H₂ →ₗ[ℂ] H₂}
    (hB₁ : B₁.IsSymmetric) (hB₂ : B₂.IsSymmetric) {c : ℝ}
    (h : ∀ x : H₁, RCLike.re ⟪T x, B₂ (T x)⟫_ℂ ≤ c * RCLike.re ⟪x, B₁ x⟫_ℂ) :
    T.adjoint ∘ₗ B₂ ∘ₗ T ≤ (c : ℂ) • B₁ := by
  rw [LinearMap.le_def]
  have hsym : ((c : ℂ) • B₁ - T.adjoint ∘ₗ B₂ ∘ₗ T).IsSymmetric := by
    intro x y
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal, LinearMap.adjoint_inner_left, LinearMap.adjoint_inner_right]
    rw [hB₁ x y, hB₂ (T x) (T y)]
  refine ⟨hsym, fun x ↦ ?_⟩
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    inner_sub_left, LinearMap.adjoint_inner_left, map_sub, sub_nonneg]
  conv_rhs =>
    rw [inner_smul_left, Complex.conj_ofReal, RCLike.re_to_complex, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [hB₁ x x, hB₂ (T x) (T x)]
  exact h x

private lemma donoghue_grad_est_step {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [FiniteDimensional ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [FiniteDimensional ℂ H₂]
    {Λ : ℝ → ℝ → ℝ} (hΛ : Matrix.IsOperatorMean Λ)
    (T : H₁ →ₗ[ℂ] H₂) {B₁ : H₁ →ₗ[ℂ] H₁} {B₂ : H₂ →ₗ[ℂ] H₂}
    (hB₁ : B₁.IsPositive) (hB₂ : B₂.IsPositive) {c : ℝ} (hc : 0 ≤ c)
    (hAT : T.adjoint ∘ₗ (1 : H₂ →ₗ[ℂ] H₂) ∘ₗ T ≤ (c : ℂ) • (1 : H₁ →ₗ[ℂ] H₁))
    (hBT : T.adjoint ∘ₗ B₂ ∘ₗ T ≤ (c : ℂ) • B₁) (x : H₁) :
    (⟪T x, (hB₂.isSymmetric.cfc (fun t ↦ Λ 1 t)) (T x)⟫_ℂ).re ≤
      c * (⟪x, (hB₁.isSymmetric.cfc (fun t ↦ Λ 1 t)) x⟫_ℂ).re := by
  have hid1 : (1 : H₁ →ₗ[ℂ] H₁).IsPositive := ⟨fun _ _ ↦ rfl, fun _ ↦ inner_self_nonneg⟩
  have hid2 : (1 : H₂ →ₗ[ℂ] H₂).IsPositive := ⟨fun _ _ ↦ rfl, fun _ ↦ inner_self_nonneg⟩
  have hpos1 : ∀ v : H₁, v ≠ 0 → 0 < RCLike.re ⟪v, v⟫_ℂ := fun v hv ↦ by
    rw [inner_self_eq_norm_sq (𝕜 := ℂ)]
    exact_mod_cast sq_pos_of_pos (norm_pos_iff.mpr hv)
  have hpos2 : ∀ w : H₂, w ≠ 0 → 0 < RCLike.re ⟪w, w⟫_ℂ := fun w hw ↦ by
    rw [inner_self_eq_norm_sq (𝕜 := ℂ)]
    exact_mod_cast sq_pos_of_pos (norm_pos_iff.mpr hw)
  have hinterp := hΛ.donoghue_interpolation_hilbert hid1 hpos1 hB₁ hid2 hpos2 hB₂ hc hAT hBT
  rw [LinearMap.operatorMean_one_left Λ hB₂,
    LinearMap.operatorMean_one_left Λ hB₁, LinearMap.le_def] at hinterp
  have hquad := hinterp.2 x
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    inner_sub_left, inner_smul_left, Complex.conj_ofReal, LinearMap.adjoint_inner_left,
    map_sub, sub_nonneg] at hquad
  conv_rhs at hquad =>
    rw [RCLike.re_to_complex, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
  rw [(hB₂.isSymmetric.isSymmetric_cfc (fun t ↦ Λ 1 t)) (T x) (T x),
    (hB₁.isSymmetric.isSymmetric_cfc (fun t ↦ Λ 1 t)) x x] at hquad
  exact hquad

private lemma gns_donoghue_grad_est {Λ : ℝ → ℝ → ℝ} (hΛ : Matrix.IsOperatorMean Λ)
    {ρ₁ ρ₂ : Matrix ι ι ℂ} (hρ₁ : ρ₁.PosDef) (hρ₂ : ρ₂.PosDef)
    (f : C.F →ₗ[ℂ] C.F) {c : ℝ} (hc : 0 ≤ c)
    (hf₁ : ∀ η : C.F,
      (gnsBimoduleInner ρ₂ (f η) (f η)).re ≤ c * (gnsBimoduleInner ρ₁ η η).re)
    (hf₂ : ∀ η : C.F,
      (gnsBimoduleInner ρ₂ (C.J (analyticExtension C (-Complex.I / 2) (f η)))
          (C.J (analyticExtension C (-Complex.I / 2) (f η)))).re ≤
        c * (gnsBimoduleInner ρ₁ (C.J (analyticExtension C (-Complex.I / 2) η))
          (C.J (analyticExtension C (-Complex.I / 2) η))).re)
    (ξ : C.F) :
    weightedNormSq C Λ hρ₂ (f ξ) ≤ c * weightedNormSq C Λ hρ₁ ξ := by
  obtain ⟨e₁⟩ : Nonempty (GNSBimodule C.F hρ₁ ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (Fin (Module.finrank ℂ (GNSBimodule C.F hρ₁)))) :=
    ⟨(stdOrthonormalBasis ℂ (GNSBimodule C.F hρ₁)).repr⟩
  obtain ⟨e₂⟩ : Nonempty (GNSBimodule C.F hρ₂ ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (Fin (Module.finrank ℂ (GNSBimodule C.F hρ₂)))) :=
    ⟨(stdOrthonormalBasis ℂ (GNSBimodule C.F hρ₂)).repr⟩
  let H₁ := EuclideanSpace ℂ (Fin (Module.finrank ℂ (GNSBimodule C.F hρ₁)))
  let H₂ := EuclideanSpace ℂ (Fin (Module.finrank ℂ (GNSBimodule C.F hρ₂)))
  let T₀ : GNSBimodule C.F hρ₁ →ₗ[ℂ] GNSBimodule C.F hρ₂ :=
    { toFun := fun x ↦ toGNSBimodule C.F hρ₂ (f x.toVal)
      map_add' := fun x y ↦ GNSBimodule.ext (map_add f x.toVal y.toVal)
      map_smul' := fun r x ↦ GNSBimodule.ext (map_smul f r x.toVal) }
  let T : H₁ →ₗ[ℂ] H₂ :=
    e₂.toLinearEquiv.toLinearMap ∘ₗ T₀ ∘ₗ e₁.symm.toLinearEquiv.toLinearMap
  let B₁ : H₁ →ₗ[ℂ] H₁ :=
    e₁.toLinearEquiv.toLinearMap ∘ₗ twistedVNegI C hρ₁ ∘ₗ e₁.symm.toLinearEquiv.toLinearMap
  let B₂ : H₂ →ₗ[ℂ] H₂ :=
    e₂.toLinearEquiv.toLinearMap ∘ₗ twistedVNegI C hρ₂ ∘ₗ e₂.symm.toLinearEquiv.toLinearMap
  have hB_pos : ∀ {ρ' : Matrix ι ι ℂ} (hρ' : ρ'.PosDef)
      (e' : GNSBimodule C.F hρ' ≃ₗᵢ[ℂ]
        EuclideanSpace ℂ (Fin (Module.finrank ℂ (GNSBimodule C.F hρ')))),
      (e'.toLinearEquiv.toLinearMap ∘ₗ twistedVNegI C hρ' ∘ₗ
        e'.symm.toLinearEquiv.toLinearMap).IsPositive :=
    fun hρ' e' ↦ ⟨fun u v ↦ by
      change ⟪e' (twistedVNegI C hρ' (e'.symm u)), v⟫_ℂ = ⟪u, e' (twistedVNegI C hρ' (e'.symm v))⟫_ℂ
      rw [← e'.apply_symm_apply v, e'.inner_map_map]
      conv_rhs => rw [← e'.apply_symm_apply u, e'.inner_map_map, e'.symm_apply_apply]
      exact (twistedVNegI_isPositive C hρ').isSymmetric _ _, fun u ↦ by
      change 0 ≤ RCLike.re ⟪e' (twistedVNegI C hρ' (e'.symm u)), u⟫_ℂ
      rw [← e'.apply_symm_apply u, e'.inner_map_map, e'.symm_apply_apply]
      exact (twistedVNegI_isPositive C hρ').2 (e'.symm u)⟩
  have hB₁_pos := hB_pos hρ₁ e₁
  have hB₂_pos := hB_pos hρ₂ e₂
  have hAT : T.adjoint ∘ₗ (1 : H₂ →ₗ[ℂ] H₂) ∘ₗ T ≤ (c : ℂ) • (1 : H₁ →ₗ[ℂ] H₁) :=
    adjoint_comp_comp_le_of_re_inner_le T (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) fun u ↦ by
      change RCLike.re ⟪e₂ (toGNSBimodule C.F hρ₂ (f (e₁.symm u).toVal)),
          e₂ (toGNSBimodule C.F hρ₂ (f (e₁.symm u).toVal))⟫_ℂ ≤ c * RCLike.re ⟪u, u⟫_ℂ
      rw [e₂.inner_map_map]
      conv_rhs => rw [← e₁.apply_symm_apply u, e₁.inner_map_map]
      exact hf₁ (e₁.symm u).toVal
  have hBT : T.adjoint ∘ₗ B₂ ∘ₗ T ≤ (c : ℂ) • B₁ :=
    adjoint_comp_comp_le_of_re_inner_le T hB₁_pos.isSymmetric hB₂_pos.isSymmetric fun u ↦ by
      change RCLike.re ⟪e₂ (toGNSBimodule C.F hρ₂ (f (e₁.symm u).toVal)),
          e₂ (twistedVNegI C hρ₂ (e₂.symm (e₂ (toGNSBimodule C.F hρ₂ (f (e₁.symm u).toVal)))))⟫_ℂ ≤
        c * RCLike.re ⟪u, e₁ (twistedVNegI C hρ₁ (e₁.symm u))⟫_ℂ
      rw [e₂.inner_map_map, e₂.symm_apply_apply]
      conv_rhs => rw [← e₁.apply_symm_apply u, e₁.inner_map_map, e₁.symm_apply_apply]
      change (gnsBimoduleInner ρ₂ (f (e₁.symm u).toVal)
          (twistedV C ρ₂ (-Complex.I) (f (e₁.symm u).toVal))).re ≤
        c * (gnsBimoduleInner ρ₁ (e₁.symm u).toVal
          (twistedV C ρ₁ (-Complex.I) (e₁.symm u).toVal)).re
      rw [gnsBimoduleInner_twistedV_negI_eq_J C hρ₂ (f (e₁.symm u).toVal),
        gnsBimoduleInner_twistedV_negI_eq_J C hρ₁ (e₁.symm u).toVal]
      exact hf₂ (e₁.symm u).toVal
  have hstep := donoghue_grad_est_step hΛ T hB₁_pos hB₂_pos hc hAT hBT
    (e₁ (toGNSBimodule C.F hρ₁ ξ))
  have hcfc : ∀ {ρ' : Matrix ι ι ℂ} (hρ' : ρ'.PosDef)
      (e' : GNSBimodule C.F hρ' ≃ₗᵢ[ℂ]
        EuclideanSpace ℂ (Fin (Module.finrank ℂ (GNSBimodule C.F hρ'))))
      (hB' : (e'.toLinearEquiv.toLinearMap ∘ₗ twistedVNegI C hρ' ∘ₗ
        e'.symm.toLinearEquiv.toLinearMap).IsPositive) (η : C.F),
      (hB'.isSymmetric.cfc (fun t ↦ Λ 1 t)) (e' (toGNSBimodule C.F hρ' η)) =
        e' (((twistedVNegI_isPositive C hρ').isSymmetric.cfc (fun t ↦ Λ 1 t))
          (toGNSBimodule C.F hρ' η)) := fun hρ' e' hB' η ↦
    (LinearMap.congr_fun ((twistedVNegI_isPositive C hρ').isSymmetric.comp_cfc_eq_cfc_comp
      hB'.isSymmetric (by ext z; simp) (fun t ↦ Λ 1 t)) (toGNSBimodule C.F hρ' η)).symm
  have hTval : T (e₁ (toGNSBimodule C.F hρ₁ ξ)) = e₂ (toGNSBimodule C.F hρ₂ (f ξ)) := by
    change e₂ (toGNSBimodule C.F hρ₂ (f (e₁.symm (e₁ (toGNSBimodule C.F hρ₁ ξ))).toVal)) = _
    rw [e₁.symm_apply_apply]; rfl
  rw [hTval, hcfc hρ₂ e₂ hB₂_pos (f ξ), hcfc hρ₁ e₁ hB₁_pos ξ,
    e₂.inner_map_map, e₁.inner_map_map] at hstep
  exact hstep

/-- An intertwining curvature lower bound $K$ implies the gradient estimate
$\mathrm{GE}_\Lambda(K, \infty)$ for every operator mean function $\Lambda$ and every
$A \in M_n(\mathbb{C})$ (`thm:grad_est_from_intertwining_QMS` and
`rmk:Bakry-Emery_from_intertwining_QMS`). -/
theorem HasIntertwiningCurvature.satisfiesGradEstAll {hL : IsQMSGenerator L}
    {hsym : IsGNSSymmetric σ L} {K : ℝ} (hK : HasIntertwiningCurvature C K)
    {Λ : ℝ → ℝ → ℝ} (hΛ : Matrix.IsOperatorMean Λ) :
    SatisfiesGradEstAll hL hsym C Λ K := by
  obtain ⟨Pvec, -, -, -, hinter, hJ, hV, hcurv⟩ := hK
  intro A ρ hρ t ht
  let ρt := traceAdjoint (semigroupExp L t) ρ
  have hρt : ρt.PosDef := semigroupExp_traceAdjoint_posDef hσ hL hsym hρ ht
  have hcontr : ∀ η : C.F,
      (gnsBimoduleInner ρ (Pvec t η) (Pvec t η)).re ≤
        Real.exp (-2 * K * t) * (gnsBimoduleInner ρt η η).re := fun η ↦ by
    have hdiff := normTrace_posSemidef_mul_posSemidef_nonneg (hcurv t η ht) hρ.posSemidef
    rw [sub_mul, normTrace_sub, sub_nonneg, smul_mul_assoc, normTrace_smul] at hdiff
    have hre := (Complex.le_def.mp hdiff).1
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      ← normTrace_mul_traceAdjoint] at hre
    exact hre
  have hquad := gns_donoghue_grad_est C hΛ hρt hρ (Pvec t) (Real.exp_nonneg _) hcontr
    (fun η ↦ by
      rw [← linearMap_comm_analyticExtension C (fun s ξ ↦ hV s t ξ ht) (-Complex.I / 2) η,
        hJ t _ ht]
      exact hcontr _)
    (C.partialMap A)
  rwa [hinter t A ht] at hquad

/-- An intertwining curvature lower bound $K$ implies the gradient estimate
$\mathrm{GE}_\Lambda(K, \infty)$ for self-adjoint matrices
(`thm:grad_est_from_intertwining_QMS`). -/
theorem HasIntertwiningCurvature.satisfiesGradEst {hL : IsQMSGenerator L}
    {hsym : IsGNSSymmetric σ L} {K : ℝ} (hK : HasIntertwiningCurvature C K)
    {Λ : ℝ → ℝ → ℝ} (hΛ : Matrix.IsOperatorMean Λ) :
    SatisfiesGradEst hL hsym C Λ K :=
  (hK.satisfiesGradEstAll C hΛ).toSatisfiesGradEst

end DonoghueGradientEstimate

end WithCalculus

end IntertwiningQMS

section ConcreteWitnessesAndCounterexamples

attribute [local instance] FirstOrderDiffCalc.addCommGroup FirstOrderDiffCalc.moduleC
  FirstOrderDiffCalc.finiteDim FirstOrderDiffCalc.bimodule

private noncomputable def stateExpectation (σ : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun A := normTrace (A * σ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
  map_add' A B := by rw [add_mul, normTrace_add, add_smul]
  map_smul' c A := by rw [Matrix.smul_mul, normTrace_smul, mul_smul]; rfl

private lemma concrete_A_witness :
    let σ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(2 / 3 : ℂ), 4 / 3]
    let L : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
      LinearMap.id - stateExpectation σ
    let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![(0 : ℂ), 1], ![1, 0]]
    ∃ (hσ : σ.PosDef) (_hL : IsQMSGenerator L) (_hsym : IsGNSSymmetric σ L)
      (C : FirstOrderDiffCalc.{0, 0} hσ L),
      normTrace σ = 1 ∧ HasIntertwiningCurvature C (1 / 2) ∧
      (∀ (t : ℝ) (X : Matrix (Fin 2) (Fin 2) ℂ), semigroupExp L t X =
        ((Real.exp (-t) : ℝ) : ℂ) • X + ((1 - Real.exp (-t) : ℝ) : ℂ) • stateExpectation σ X) ∧
      stateExpectation σ A = 0 ∧ L A = A ∧ carreDuChamp L A A = 1 := by
  intro σ L A
  let E := stateExpectation σ
  have hσ : σ.PosDef := Matrix.PosDef.diagonal fun i ↦ by
    fin_cases i <;> rw [Complex.pos_iff] <;> simp
  have hσ_tr : normTrace σ = 1 := by
    simp only [σ, normTrace_def, Fintype.card_fin, Matrix.trace, Matrix.diag,
      Matrix.diagonal_apply_eq, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one]; norm_num
  have hE1 : E 1 = 1 := by simp [E, stateExpectation, hσ_tr]
  have hEE : ∀ X, E (E X) = E X := fun X ↦ by simp [E, stateExpectation, hσ_tr]
  have hE_cp : IsCompletelyPositive E := fun m X Y ↦ by
    have hE_eq : ∀ Z : Matrix (Fin 2) (Fin 2) ℂ, E Z =
        ∑ p : Fin 2, ∑ q : Fin 2,
          (((if p = 0 then (1 / 3 : ℝ) else 2 / 3) : ℝ) : ℂ) •
            sandwichLinearMap (Matrix.single p q 1) Z := fun Z ↦ by
      ext u v; fin_cases u <;> fin_cases v <;>
        simp [E, stateExpectation, σ, normTrace_def, Matrix.trace, Matrix.diag, Matrix.mul_apply,
          Fin.sum_univ_two] <;> ring
    have hsum : (∑ j : Fin m, ∑ k : Fin m, (Y j)ᴴ * E ((X j)ᴴ * X k) * Y k) =
        ∑ p : Fin 2, ∑ q : Fin 2,
          (((if p = 0 then (1 / 3 : ℝ) else 2 / 3) : ℝ) : ℂ) •
            (∑ j : Fin m, ∑ k : Fin m,
              (Y j)ᴴ * sandwichLinearMap (Matrix.single p q 1) ((X j)ᴴ * X k) * Y k) := by
      simp_rw [hE_eq, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
      calc (∑ j : Fin m, ∑ k : Fin m, ∑ p : Fin 2, ∑ q : Fin 2,
              (((if p = 0 then (1 / 3 : ℝ) else 2 / 3) : ℝ) : ℂ) •
                ((Y j)ᴴ * sandwichLinearMap (Matrix.single p q 1) ((X j)ᴴ * X k) * Y k))
          = ∑ j : Fin m, ∑ p : Fin 2, ∑ q : Fin 2, ∑ k : Fin m,
              (((if p = 0 then (1 / 3 : ℝ) else 2 / 3) : ℝ) : ℂ) •
                ((Y j)ᴴ * sandwichLinearMap (Matrix.single p q 1) ((X j)ᴴ * X k) * Y k) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_comm
        _ = ∑ p : Fin 2, ∑ q : Fin 2, ∑ j : Fin m, ∑ k : Fin m,
              (((if p = 0 then (1 / 3 : ℝ) else 2 / 3) : ℝ) : ℂ) •
                ((Y j)ᴴ * sandwichLinearMap (Matrix.single p q 1) ((X j)ᴴ * X k) * Y k) := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_comm
        _ = _ := by
            refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
            simp_rw [← Finset.smul_sum]
    rw [hsum]; refine Matrix.posSemidef_sum Finset.univ fun p _ ↦
      Matrix.posSemidef_sum Finset.univ fun q _ ↦ ?_
    rw [Complex.coe_smul]
    exact (isCompletelyPositive_sandwich (Matrix.single p q (1 : ℂ)) m X Y).smul
      (by split_ifs <;> norm_num)
  have hsym : IsGNSSymmetric σ L := by
    rw [isGNSSymmetric_iff_gnsAdjoint_eq hσ, eq_comm, eq_gnsAdjoint_iff hσ]; intro X Y
    simp only [L, stateExpectation, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.coe_mk,
      AddHom.coe_mk, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, normTrace_sub, normTrace_smul]
    rw [mul_comm (normTrace (X * σ)) (normTrace (Y * σ))]
  have hEL : ∀ Y, E (L Y) = 0 := fun Y ↦ by
    rw [show L Y = Y - E Y from rfl, map_sub, hEE, sub_self]
  have hEsem : ∀ (s : ℝ) (Y : Matrix (Fin 2) (Fin 2) ℂ), E (semigroupExp L s Y) = E Y := by
    intro s Y
    let φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] ℂ :=
      { toFun := fun M ↦ normTrace (M * σ)
        map_add' := fun A B ↦ by rw [add_mul, normTrace_add]
        map_smul' := fun c A ↦ by rw [Matrix.smul_mul, normTrace_smul]; rfl }
    have hφL : ∀ Z, φ (L Z) = 0 := fun Z ↦ by
      have h1 : E (L Z) = φ (L Z) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := rfl
      rw [hEL Z] at h1
      have h0 := congrFun (congrFun h1.symm 0) 0
      simpa using h0
    have hdφ : ∀ r : ℝ, HasDerivAt (fun r ↦ φ (semigroupExp L r Y)) 0 r := fun r ↦ by
      have h1 := hasDerivAt_linearMap_semigroupExp φ L Y r
      rwa [hφL, neg_zero] at h1
    have hφc := is_const_of_deriv_eq_zero (fun r ↦ (hdφ r).differentiableAt)
      (fun r ↦ (hdφ r).deriv) s 0
    simp only [semigroupExp_zero, LinearMap.id_apply] at hφc
    change φ (semigroupExp L s Y) • (1 : Matrix _ _ ℂ) = φ Y • (1 : Matrix _ _ ℂ)
    rw [hφc]
  have hsem : ∀ (t : ℝ) (X : Matrix (Fin 2) (Fin 2) ℂ), semigroupExp L t X =
      ((Real.exp (-t) : ℝ) : ℂ) • X + ((1 - Real.exp (-t) : ℝ) : ℂ) • E X := fun t X ↦ by
    open scoped Matrix.Norms.L2Operator in
    have hd : ∀ u : ℝ, HasDerivAt
        (fun u : ℝ ↦ (Real.exp u : ℂ) • (semigroupExp L u X - E X)) 0 u := fun u ↦ by
      have hLu : L (semigroupExp L u X) = semigroupExp L u X - E X := by
        rw [show L (semigroupExp L u X) = semigroupExp L u X - E (semigroupExp L u X) from rfl,
          hEsem]
      have hd1 : HasDerivAt (fun r : ℝ ↦ (Real.exp r : ℂ)) (Real.exp u : ℂ) u :=
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt u (Real.hasDerivAt_exp u)
      have hd2 : HasDerivAt (fun r : ℝ ↦ semigroupExp L r X - E X)
          (-L (semigroupExp L u X)) u :=
        (hasDerivAt_semigroupExp L X u).sub_const (E X)
      convert hd1.smul hd2 using 1
      rw [hLu, smul_neg, neg_add_cancel]
    open scoped Matrix.Norms.L2Operator in
    have hc := congrArg (fun Z ↦ (Real.exp (-t) : ℂ) • Z) <| is_const_of_deriv_eq_zero
      (fun u ↦ (hd u).differentiableAt) (fun u ↦ (hd u).deriv) t 0
    simp only [Real.exp_zero, Complex.ofReal_one, one_smul, semigroupExp_zero, LinearMap.id_apply,
      smul_smul, ← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel, smul_sub] at hc
    rw [sub_eq_iff_eq_add.mp hc]
    push_cast
    rw [sub_smul, one_smul]
    abel
  have hL : IsQMSGenerator L := fun t ht ↦ by
    rw [show semigroupExp L t = ((Real.exp (-t) : ℝ) : ℂ) • LinearMap.id +
        ((1 - Real.exp (-t) : ℝ) : ℂ) • E from LinearMap.ext (hsem t)]
    refine ⟨?_, (isCompletelyPositive_id.smul (Real.exp_nonneg _)).add
      (hE_cp.smul (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht))))⟩
    simp [hE1, ← add_smul]
  let C : FirstOrderDiffCalc.{0, 0} hσ L := canonicalFODC hσ hL hsym
  have hcurv : HasIntertwiningCurvature C (1 / 2) :=
    (hasIntertwiningCurvature_iff_exists_vecGenerator C hL hsym (1 / 2)).mpr
      ⟨LinearMap.id, fun X ↦ by
          have h11 : C.partialMap 1 = C.partialMap 1 + C.partialMap 1 := by
            simpa [HilbertCStarBimodule.leftAct_one, HilbertCStarBimodule.rightAct_one] using
              C.partialMap_mul 1 1
          have h0 : C.partialMap 1 = 0 := by
            have := congrArg (fun x ↦ x - C.partialMap 1) h11; simpa using this.symm
          simp [L, map_sub, stateExpectation, h0],
        fun _ ↦ rfl, fun ξ ↦ by
          change ((1 / 2 : ℂ) • (HilbertCStarBimodule.modInner ξ ξ +
              HilbertCStarBimodule.modInner ξ ξ - L (HilbertCStarBimodule.modInner ξ ξ)) -
              ((1 / 2 : ℝ) : ℂ) • HilbertCStarBimodule.modInner ξ ξ).PosSemidef
          rw [show (1 / 2 : ℂ) • (HilbertCStarBimodule.modInner ξ ξ +
              HilbertCStarBimodule.modInner ξ ξ - L (HilbertCStarBimodule.modInner ξ ξ)) -
              ((1 / 2 : ℝ) : ℂ) • HilbertCStarBimodule.modInner ξ ξ =
              (1 / 2 : ℝ) • E (HilbertCStarBimodule.modInner ξ ξ) by
            rw [← Complex.coe_smul]
            simp [L, sub_eq_add_neg, smul_add]; norm_num; abel]
          exact (hE_cp.posSemidef (HilbertCStarBimodule.modInner_self_posSemidef ξ)).smul
            (by norm_num)⟩
  have hAA : Aᴴ * A = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_two]
  have hEA : E A = 0 := by
    simp [A, σ, E, stateExpectation, normTrace_def, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      Fin.sum_univ_two]
  exact ⟨hσ, hL, hsym, C, hσ_tr, hcurv, hsem, hEA, by simp [L, E, hEA], by
    rw [carreDuChamp_def, hAA, hL.map_one_eq_zero, sub_zero, show L A = A by simp [L, E, hEA],
      hAA, ← two_smul ℂ, smul_smul]; norm_num⟩

/-- Concrete $M_2(\mathbb{C})$ witness showing condition (d) of `HasIntertwiningCurvature`
(`Draft_2024_01_09_f.tex` line 1073) fails at $t = -1 < 0$ for every $K < 1$ (e.g. $K = 1/2$). -/
theorem hasIntertwiningCurvature_neg_time_counterexample :
    ∃ (σ : Matrix (Fin 2) (Fin 2) ℂ) (hσ : σ.PosDef)
      (L : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ)
      (C : FirstOrderDiffCalc.{0, 0} hσ L) (a : Matrix (Fin 2) (Fin 2) ℂ),
      IsQMSGenerator L ∧ IsGNSSymmetric σ L ∧
      a.IsHermitian ∧ (∀ c : ℂ, a ≠ c • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ∧
      HasIntertwiningCurvature C (1 / 2) ∧ ∀ K : ℝ, K < 1 →
        ¬ (carreDuChamp L (semigroupExp L (-1) a) (semigroupExp L (-1) a) ≤
          ((Real.exp (-2 * K * (-1)) : ℝ) : ℂ) • semigroupExp L (-1) (carreDuChamp L a a)) ∧
        ¬ ∃ Pvec : ℝ → (C.F →ₗ[ℂ] C.F),
          (∀ t : ℝ, Pvec t (C.partialMap a) = C.partialMap (semigroupExp L t a)) ∧
          (∀ (t : ℝ) (ξ : C.F), (((Real.exp (-2 * K * t) : ℝ) : ℂ) •
            semigroupExp L t (HilbertCStarBimodule.modInner ξ ξ) -
            HilbertCStarBimodule.modInner (Pvec t ξ) (Pvec t ξ)).PosSemidef) := by
  let a : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![(0 : ℂ), 1], ![1, 0]]
  obtain ⟨hσ, hL, hsym, C, hσ_tr, hcurv, hsem, hEa, _, hGa⟩ := concrete_A_witness
  refine ⟨_, hσ, _, C, a, hL, hsym, by ext i j; fin_cases i <;> fin_cases j <;> simp [a],
    fun c hc ↦ by have h := congrFun (congrFun hc 0) 1; simp [a] at h, hcurv, fun K hK1 ↦ ?_⟩
  have hnot : ¬ (((Real.exp (-2 * K * (-1)) : ℝ) : ℂ) • semigroupExp _ (-1) (carreDuChamp _ a a) -
      carreDuChamp _ (semigroupExp _ (-1) a) (semigroupExp _ (-1) a)).PosSemidef := fun hpsd ↦ by
    rw [hGa, show semigroupExp _ (-1) 1 = 1 by
        rw [hsem (-1) 1, show stateExpectation _ 1 = 1 by simp [stateExpectation, hσ_tr]]
        ext i j; simp [Matrix.smul_apply, Matrix.add_apply]; ring,
      show semigroupExp _ (-1) a = ((Real.exp 1 : ℝ) : ℂ) • a by
        rw [hsem (-1) a, hEa, smul_zero, add_zero, neg_neg],
      carreDuChamp_smul_left, carreDuChamp_smul_right, hGa, Complex.star_def,
      Complex.conj_ofReal, smul_smul, ← Complex.ofReal_mul, ← Real.exp_add] at hpsd
    have hre := (RCLike.nonneg_iff.mp
      ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 ![(1 : ℂ), 0])).1
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Fin.isValue, Pi.star_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq, not_false_eq_true, one_ne_zero,
      smul_eq_mul, mul_one, mul_zero, sub_zero, add_zero, star_one, one_mul,
      RCLike.re_to_complex, Complex.sub_re, Complex.ofReal_re,
      show -2 * K * (-1) = 2 * K by ring, show (1 : ℝ) + 1 = 2 by norm_num] at hre
    linarith [Real.exp_lt_exp.mpr (by linarith : 2 * K < 2)]
  exact ⟨fun hle ↦ hnot (Matrix.le_iff.mp hle), fun ⟨Pvec, hinter, hcurv_all⟩ ↦ hnot <| by
    have h := hcurv_all (-1) (C.partialMap a); rwa [hinter (-1), C.modInner_partialMap,
      C.modInner_partialMap] at h⟩

/-- Unconditional joint-hypothesis non-vacuity witness on $M_2(\mathbb{C})$ (`n = 2`) with
non-scalar states $\sigma \ne \rho$, $\mathcal{L} \ne 0$, nontrivial `FirstOrderDiffCalc`,
`HasIntertwiningCurvature C (1 / 2)`, and `SatisfiesGradEst` for all means. -/
theorem fodc_and_intertwiningCurvature_nonvacuous :
    ∃ (σ ρ : Matrix (Fin 2) (Fin 2) ℂ) (hσ : σ.PosDef) (_hρ : ρ.PosDef)
      (L : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ)
      (C : FirstOrderDiffCalc.{0, 0} hσ L) (A : Matrix (Fin 2) (Fin 2) ℂ) (K : ℝ),
      IsDensityState σ ∧ IsDensityState ρ ∧ ρ ≠ σ ∧
      (∀ c : ℂ, σ ≠ c • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ∧
      (∀ c : ℂ, ρ ≠ c • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ∧
      L ≠ 0 ∧ IsQMSGenerator L ∧ IsGNSSymmetric σ L ∧
      C.partialMap ≠ 0 ∧ (∃ ξ η : C.F, ξ ≠ η) ∧
      A.IsHermitian ∧ (∀ c : ℂ, A ≠ c • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ∧
      C.partialMap A ≠ 0 ∧ 0 < K ∧ HasIntertwiningCurvature C K ∧
      ∃ (hL : IsQMSGenerator L) (hsym : IsGNSSymmetric σ L),
        ∀ (Λ : ℝ → ℝ → ℝ), Matrix.IsOperatorMean Λ →
          SatisfiesGradEstAll hL hsym C Λ K ∧ SatisfiesGradEst hL hsym C Λ K := by
  let ρ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(4 / 3 : ℂ), 2 / 3]
  let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![(0 : ℂ), 1], ![1, 0]]
  obtain ⟨hσ, hL, hsym, C, hσ_tr, hcurv, _, _, hLA, hGa⟩ := concrete_A_witness
  have hAns : ∀ c : ℂ, A ≠ c • 1 := fun c hc ↦ by
    have h := congrFun (congrFun hc 0) 1; simp [A] at h
  have hAp : C.partialMap A ≠ 0 := fun h0 ↦
    (one_ne_zero : (1 : Matrix (Fin 2) (Fin 2) ℂ) ≠ 0)
      (by simpa [A, h0, hGa] using (C.modInner_partialMap A A).symm)
  have hρ : ρ.PosDef := Matrix.PosDef.diagonal fun i ↦ by
    fin_cases i <;> rw [Complex.pos_iff] <;> simp
  refine ⟨_, ρ, hσ, hρ,
    _, C, A, 1 / 2, ⟨hσ, hσ_tr⟩,
    ⟨hρ, by simp [ρ, normTrace_def, Matrix.trace, Matrix.diag, Fin.sum_univ_two]; norm_num⟩,
    fun h ↦ by have h0 := congrFun (congrFun h 0) 0; simp [ρ] at h0,
    fun c hc ↦ by
      have h0 : (2 / 3 : ℂ) = c := by simpa using congrFun (congrFun hc 0) 0
      have h1 : (4 / 3 : ℂ) = c := by simpa using congrFun (congrFun hc 1) 1
      rw [← h0] at h1; norm_num at h1,
    fun c hc ↦ by
      have h0 : (4 / 3 : ℂ) = c := by simpa [ρ] using congrFun (congrFun hc 0) 0
      have h1 : (2 / 3 : ℂ) = c := by simpa [ρ] using congrFun (congrFun hc 1) 1
      rw [← h0] at h1; norm_num at h1,
    fun h0 ↦ hAns 0 (by simpa [A, hLA] using LinearMap.congr_fun h0 A), hL, hsym,
    fun h0 ↦ hAp (by rw [h0, LinearMap.zero_apply]), ⟨C.partialMap A, 0, hAp⟩,
    by ext i j; fin_cases i <;> fin_cases j <;> simp [A], hAns, hAp, by norm_num, hcurv,
    hL, hsym, fun Λ hΛ ↦ ⟨hcurv.satisfiesGradEstAll C hΛ, hcurv.satisfiesGradEst C hΛ⟩⟩

end ConcreteWitnessesAndCounterexamples

end QuantumMarkovSemigroup

end Papers.arxiv_2401_05179
