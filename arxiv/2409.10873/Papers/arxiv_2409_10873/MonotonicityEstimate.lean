module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingxuan Zhang, "Spectral localization
   estimates for abstract linear Schr\"odinger equations", arXiv:2409.10873,
   https://arxiv.org/abs/2409.10873. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_10873.Defs

import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Monotonicity Bootstrap, Spectral Localization Propagation, and Second Quantization

This module formalizes the recursive monotonicity bootstrap, global-in-time adiabatic spectral
localization observable (ASTLO) monotonicity estimates, spectral projection propagation estimates,
and abstract positive-preserving second quantization inequalities for Jingxuan Zhang,
*"Spectral localization estimates for abstract linear Schrödinger equations"*,
`arXiv:2409.10873v1`, in Lean with standard axioms.

## Main declarations

* **Time-reversal propagator symmetries & cutoff scaling:**
  `freePropagator_neg_op`, `interactionPotential_neg_time`, `interactionPropagator_neg_time`,
  `interactionTimeDepPropagator_neg_time`, `heisenbergEvol_neg_time`, `astlo_neg_time`,
  `isAstloCutoff_zero`, `IsAstloCutoff.const_mul`.
* **Differential-to-integrated recursive monotonicity predicates & bridges:**
  `IsDifferentialRMEFree`, `IsDifferentialRME`, `IsMonotonicityEstimate`,
  `IsDifferentialRMEFree.toIsDifferentialRME`, `IsDifferentialRME.integrated_bound`.
* **Monotonicity bootstrap & ASTLO monotonicity estimates:**
  `bootstrap_integral_astlo_deriv_perturbed`, `bootstrap_integral_astlo_deriv_free`,
  `thmME_nonneg`, `thmME_prime_nonneg`, `thmME_prime_one_nonneg`, `thmME`, `thmME_prime`,
  `thmME_prime_one`, `thmME_interaction`, `thmME_prime_free`, `meState`.
* **Spectral localization propagation & abstract second quantization:**
  `spectralUpperProj_evol_le_of_monoEst`, `thmAP_general_height`, `thmAP`, `manyBodyMonoEst`.

## Source correspondence

* Perturbed ASTLO monotonicity estimate and state-expectation envelope:
  Section 2.3.3, Theorem 2.3 (`THMME`), Eqs. `(MonoEst)`, `(MEstate)`, `(RME1)`–`(RME3)`
  (`MVENonLoc7.tex`, lines 758–811).
* Free-evolution ASTLO monotonicity bootstrap:
  Section 3.2, Theorem 3.3 (`THMME'`), Eqs. `(3.37)`, `(3.19)`–`(3.43)`
  (`MVENonLoc7.tex`, lines 1229–1339).
* Spectral projection propagation bound from ASTLO monotonicity and geometric comparison:
  Section 2.3.4, Theorem 2.4 (`THMAP`), Eq. `(eLCgen)`, and Section 3.3 (`MVENonLoc7.tex`,
  lines 815–827, 1462–1492, 1644–1652).
* Abstract positive-preserving second quantization estimate:
  Section 2.4, Eq. `(MEMB)` (`MVENonLoc7.tex`, lines 862–878).
-/

public section

noncomputable section

namespace Papers.arxiv_2409_10873

open Complex Filter Function MeasureTheory Set Topology TauCeti
open scoped InnerProductSpace LinearPMap ContDiff Interval

/-! ### 1. Time-Reversal Propagator Identities and Cutoff Closure Helpers -/

section TimeReversalAndHelpers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Reversing the sign of the self-adjoint generator reverses the time parameter of the free Stone
unitary group: `exp(-i τ (-H₀)) = exp(-i (-τ) H₀)`. -/
theorem freePropagator_neg_op (H₀ : H →ₗ.[ℂ] H) (hH₀ : IsSelfAdjoint H₀) (τ : ℝ) :
    LinearPMap.freePropagator (-H₀) (isSelfAdjoint_neg hH₀) τ =
      LinearPMap.freePropagator H₀ hH₀ (-τ) := by
  rw [LinearPMap.freePropagator_eq_integral, LinearPMap.freePropagator_eq_integral,
    ← LinearPMap.spectralPVM_eq_realSpectralPVM, ← LinearPMap.spectralPVM_eq_realSpectralPVM,
    spectralPVM_neg H₀ hH₀, ProjValMeasure.integral_map]
  congr 1; ext r; simp

omit [CompleteSpace H] in
/-- Strong continuity is preserved under the time-reversal transformation `r ↦ -V (-r)`. -/
theorem stronglyContinuous_timeRev {V : ℝ → H →L[ℂ] H}
    (hVs : ∀ z : H, Continuous (fun τ : ℝ ↦ V τ z)) :
    ∀ z : H, Continuous (fun r : ℝ ↦ (-V (-r)) z) :=
  fun z ↦ ((hVs z).comp continuous_neg).neg

omit [CompleteSpace H] in
/-- Local operator-norm boundedness on compact intervals is preserved under `r ↦ -V (-r)`. -/
theorem locallyNormBounded_timeRev {V : ℝ → H →L[ℂ] H}
    (hVb : ∀ a b : ℝ, ∃ M : ℝ, ∀ τ ∈ uIcc a b, ‖V τ‖ ≤ M) :
    ∀ a b : ℝ, ∃ M : ℝ, ∀ r ∈ uIcc a b, ‖-V (-r)‖ ≤ M := fun a b ↦ by
  obtain ⟨M, hM⟩ := hVb (-a) (-b)
  refine ⟨M, fun r hr ↦ ?_⟩
  rw [norm_neg]; refine hM (-r) ?_
  rcases Set.mem_uIcc.mp hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Set.mem_uIcc.mpr (Or.inr ⟨neg_le_neg h2, neg_le_neg h1⟩)
  · exact Set.mem_uIcc.mpr (Or.inl ⟨neg_le_neg h2, neg_le_neg h1⟩)

/-- Pointwise self-adjointness is preserved under `r ↦ -V (-r)`. -/
theorem isSelfAdjoint_timeRev {V : ℝ → H →L[ℂ] H}
    (hV_sa : ∀ τ : ℝ, _root_.IsSelfAdjoint (V τ)) (r : ℝ) :
    _root_.IsSelfAdjoint (-V (-r)) :=
  (hV_sa (-r)).neg

/-- Time-reversal identity for the interaction-picture potential:
`V_I(-H₀, -V(-·), τ) = -V_I(H₀, V, -τ)`. -/
theorem interactionPotential_neg_time (H₀ : H →ₗ.[ℂ] H) (hH₀ : IsSelfAdjoint H₀)
    (V : ℝ → H →L[ℂ] H) (τ : ℝ) :
    LinearPMap.interactionPotential (-H₀) (isSelfAdjoint_neg hH₀) (fun r ↦ -V (-r)) τ =
      -LinearPMap.interactionPotential H₀ hH₀ V (-τ) := by
  ext x; simp only [LinearPMap.interactionPotential_apply, neg_apply, map_neg]
  rw [freePropagator_neg_op, freePropagator_neg_op, neg_neg]

/-- Time-reversal identity for the Dyson interaction propagator:
`U_I(-H₀, -V(-·), τ, s) = U_I(H₀, V, -τ, -s)`. -/
theorem interactionPropagator_neg_time (H₀ : H →ₗ.[ℂ] H) (hH₀ : IsSelfAdjoint H₀)
    (V : ℝ → H →L[ℂ] H) (hVs : ∀ z : H, Continuous (fun τ : ℝ ↦ V τ z))
    (hVb : ∀ a b : ℝ, ∃ M : ℝ, ∀ τ ∈ uIcc a b, ‖V τ‖ ≤ M) (τ s : ℝ) :
    LinearPMap.interactionPropagator (-H₀) (isSelfAdjoint_neg hH₀) (fun r ↦ -V (-r))
        (stronglyContinuous_timeRev hVs) (locallyNormBounded_timeRev hVb) τ s =
      LinearPMap.interactionPropagator H₀ hH₀ V hVs hVb (-τ) (-s) := by
  ext x
  let ψ : ℝ → H := fun r ↦ LinearPMap.interactionPropagator H₀ hH₀ V hVs hVb (-r) (-s) x
  have hψ (r : ℝ) : HasDerivAt ψ ((-Complex.I) • LinearPMap.interactionPotential (-H₀)
      (isSelfAdjoint_neg hH₀) (fun u ↦ -V (-u)) r (ψ r)) r := by
    refine ((LinearPMap.hasDerivAt_interactionPropagator_left_apply H₀ hH₀ hVs hVb
      (-r) (-s) x).scomp (𝕜 := ℝ) r (hasDerivAt_neg r)).congr_deriv ?_
    rw [interactionPotential_neg_time, neg_apply, smul_neg, neg_one_smul]
  have heq := LinearPMap.eq_interactionPropagator_apply (-H₀) (isSelfAdjoint_neg hH₀)
    (stronglyContinuous_timeRev hVs) (locallyNormBounded_timeRev hVb) hψ τ s
  have hinit : ψ s = x := by
    dsimp only [ψ]; rw [LinearPMap.interactionPropagator_self, one_apply_eq_self]
  rw [hinit] at heq; exact heq.symm

/-- Time-reversal identity for the full interaction-picture propagator:
`U(-H₀, -V(-·), τ, s) = U(H₀, V, -τ, -s)`. -/
theorem interactionTimeDepPropagator_neg_time (H₀ : H →ₗ.[ℂ] H) (hH₀ : IsSelfAdjoint H₀)
    (V : ℝ → H →L[ℂ] H) (hVs : ∀ z : H, Continuous (fun τ : ℝ ↦ V τ z))
    (hVb : ∀ a b : ℝ, ∃ M : ℝ, ∀ τ ∈ uIcc a b, ‖V τ‖ ≤ M) (τ s : ℝ) :
    LinearPMap.interactionTimeDepPropagator (-H₀) (isSelfAdjoint_neg hH₀) (fun r ↦ -V (-r))
        (stronglyContinuous_timeRev hVs) (locallyNormBounded_timeRev hVb) τ s =
      LinearPMap.interactionTimeDepPropagator H₀ hH₀ V hVs hVb (-τ) (-s) := by
  rw [LinearPMap.interactionTimeDepPropagator_def, LinearPMap.interactionTimeDepPropagator_def,
    freePropagator_neg_op, freePropagator_neg_op, interactionPropagator_neg_time]

/-- Time-reversal identity for the Heisenberg observable evolution from initial time `0`. -/
theorem heisenbergEvol_neg_time (H₀ : H →ₗ.[ℂ] H) (hH₀ : IsSelfAdjoint H₀)
    (V : ℝ → H →L[ℂ] H) (hVs : ∀ z : H, Continuous (fun τ : ℝ ↦ V τ z))
    (hVb : ∀ a b : ℝ, ∃ M : ℝ, ∀ τ ∈ uIcc a b, ‖V τ‖ ≤ M) (t : ℝ) (A : H →L[ℂ] H) :
    LinearPMap.heisenbergEvol (LinearPMap.interactionTimeDepPropagator H₀ hH₀ V hVs hVb) t 0 A =
      LinearPMap.heisenbergEvol
        (LinearPMap.interactionTimeDepPropagator (-H₀) (isSelfAdjoint_neg hH₀) (fun r ↦ -V (-r))
          (stronglyContinuous_timeRev hVs) (locallyNormBounded_timeRev hVb)) (-t) 0 A := by
  rw [LinearPMap.heisenbergEvol_def, LinearPMap.heisenbergEvol_def,
    interactionTimeDepPropagator_neg_time, neg_neg, neg_zero]

/-- Evenness `A_s(-t, η) = A_s(t, η)` of the ASTLO in the time variable. -/
theorem astlo_neg_time (φ : H →ₗ.[ℂ] H) (hφ : IsSelfAdjoint φ) (c s t : ℝ) (η : ℝ → ℝ)
    (hη_meas : Measurable η) (hη_bdd : ∃ M, ∀ x, |η x| ≤ M) :
    astlo φ hφ c s (-t) η hη_meas hη_bdd = astlo φ hφ c s t η hη_meas hη_bdd := by
  rw [astlo_eq_scaledOp, astlo_eq_scaledOp, abs_neg]

/-- The zero function belongs to `IsAstloCutoff δ` for every `δ : ℝ`. -/
theorem isAstloCutoff_zero (δ : ℝ) : IsAstloCutoff δ (0 : ℝ → ℝ) := by
  rw [isAstloCutoff_def]
  have hd : deriv (0 : ℝ → ℝ) = 0 := funext fun _ ↦ deriv_const _ (0 : ℝ)
  have hsq : (fun x : ℝ ↦ Real.sqrt (deriv (0 : ℝ → ℝ) x)) = 0 := by ext x; simp [hd]
  refine ⟨contDiff_const, fun _ ↦ le_rfl, by simp, fun x ↦ by simp [hd], ?_, ?_, ?_⟩
  · rw [hsq]; exact contDiff_const
  · rw [hsq]; exact HasCompactSupport.zero
  · rw [hd]; simp

/-- Nonnegative scalar multiplication preserves `IsAstloCutoff δ`. -/
theorem IsAstloCutoff.const_mul {δ : ℝ} {χ : ℝ → ℝ} (hχ : IsAstloCutoff δ χ)
    {a : ℝ} (ha : 0 ≤ a) : IsAstloCutoff δ (fun x ↦ a * χ x) := by
  rw [isAstloCutoff_def]
  have hdiff : Differentiable ℝ χ := hχ.contDiff.differentiable (by simp)
  have hd : deriv (fun x ↦ a * χ x) = fun x ↦ a * deriv χ x :=
    funext fun x ↦ ((hdiff x).hasDerivAt.const_mul a).deriv
  have hsq : (fun x ↦ Real.sqrt (deriv (fun y ↦ a * χ y) x)) =
      fun x ↦ Real.sqrt a * Real.sqrt (deriv χ x) :=
    funext fun x ↦ by rw [hd, Real.sqrt_mul ha]
  refine ⟨contDiff_const.mul hχ.contDiff, fun x ↦ mul_nonneg ha (hχ.nonneg x),
    tsupport_mul_subset_right.trans hχ.tsupport_subset,
    fun x ↦ by rw [hd]; exact mul_nonneg ha (hχ.deriv_nonneg x), ?_, ?_, ?_⟩
  · rw [hsq]; exact contDiff_const.mul hχ.contDiff_sqrt_deriv
  · rw [hsq]; exact hχ.hasCompactSupport_sqrt_deriv.mul_left
  · rw [hd]; exact tsupport_mul_subset_right.trans hχ.tsupport_deriv_subset

private lemma isSelfAdjoint_heisenbergEvol (U : ℝ → ℝ → H →L[ℂ] H) (t s : ℝ)
    {A : H →L[ℂ] H} (hA : _root_.IsSelfAdjoint A) :
    _root_.IsSelfAdjoint (LinearPMap.heisenbergEvol U t s A) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff'] at hA ⊢
  rw [LinearPMap.heisenbergEvol_def, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint, hA,
    ContinuousLinearMap.comp_assoc]

private lemma isSelfAdjoint_real_smul {A : H →L[ℂ] H} (hA : _root_.IsSelfAdjoint A) (r : ℝ) :
    _root_.IsSelfAdjoint ((r : ℂ) • A) := by
  change star ((r : ℂ) • A) = (r : ℂ) • A
  rw [star_smul, RCLike.star_def, Complex.conj_ofReal, hA.star_eq]

private lemma le_of_isSelfAdjoint_re_inner_le {A B : H →L[ℂ] H}
    (hA : _root_.IsSelfAdjoint A) (hB : _root_.IsSelfAdjoint B)
    (hle : ∀ x : H, (⟪x, A x⟫_ℂ).re ≤ (⟪x, B x⟫_ℂ).re) : A ≤ B := by
  rw [ContinuousLinearMap.le_def]
  have hsa : _root_.IsSelfAdjoint (B - A) := hB.sub hA
  refine ⟨hsa.isSymmetric, fun x ↦ ?_⟩
  have hsym : ⟪(B - A) x, x⟫_ℂ = ⟪x, (B - A) x⟫_ℂ := hsa.isSymmetric x x
  rw [ContinuousLinearMap.reApplyInnerSelf_apply, hsym, sub_apply,
    inner_sub_right, RCLike.re_to_complex, Complex.sub_re]
  exact sub_nonneg.mpr (hle x)

omit [CompleteSpace H] in
private lemma re_inner_le_of_le {A B : H →L[ℂ] H} (hAB : A ≤ B) (x : H) :
    (⟪x, A x⟫_ℂ).re ≤ (⟪x, B x⟫_ℂ).re := by
  have hpos := (ContinuousLinearMap.le_def.mp hAB).re_inner_nonneg_right x
  rw [sub_apply, inner_sub_right, RCLike.re_to_complex, Complex.sub_re] at hpos
  linarith

omit [CompleteSpace H] in
private lemma re_inner_real_smul (r : ℝ) (A : H →L[ℂ] H) (x : H) :
    (⟪x, ((r : ℂ) • A) x⟫_ℂ).re = r * (⟪x, A x⟫_ℂ).re := by
  rw [smul_apply, inner_smul_right, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]

omit [CompleteSpace H] in
private lemma re_inner_one (x : H) : (⟪x, (1 : H →L[ℂ] H) x⟫_ℂ).re = ‖x‖ ^ 2 := by
  rw [one_apply_eq_self, ← RCLike.re_to_complex, inner_self_eq_norm_sq]

private lemma re_scaledOp_nonneg (φ : H →ₗ.[ℂ] H) (hφ : IsSelfAdjoint φ) (s α : ℝ)
    {δ : ℝ} {η : ℝ → ℝ} (hη : IsAstloCutoff δ η) (x : H) :
    0 ≤ (⟪x, scaledOp φ hφ s α η hη.measurable hη.exists_abs_le x⟫_ℂ).re :=
  (ContinuousLinearMap.nonneg_iff_isPositive.mp
    (scaledOp_nonneg φ hφ s α _ _ hη.nonneg)).re_inner_nonneg_right x

private lemma continuous_re_heisenbergEvol (U : ℝ → ℝ → H →L[ℂ] H)
    (hU_cont : ∀ z : H, Continuous (fun r : ℝ ↦ U r 0 z))
    {F : ℝ → H →L[ℂ] H} (hF : Continuous F) (x : H) :
    Continuous (fun r : ℝ ↦ (⟪x, LinearPMap.heisenbergEvol U r 0 (F r) x⟫_ℂ).re) := by
  refine Complex.continuous_re.comp ?_
  have heq : (fun r : ℝ ↦ ⟪x, LinearPMap.heisenbergEvol U r 0 (F r) x⟫_ℂ) =
      fun r ↦ ⟪U r 0 x, F r (U r 0 x)⟫_ℂ := funext fun r ↦ by
    rw [LinearPMap.heisenbergEvol_apply, ContinuousLinearMap.adjoint_inner_right]
  rw [heq]; exact (hU_cont x).inner (hF.clm_apply (hU_cont x))

private lemma continuous_astlo_deriv_cutoff (φ : H →ₗ.[ℂ] H) (hφ : IsSelfAdjoint φ) (c s : ℝ)
    {δ : ℝ} {η : ℝ → ℝ} (hη : IsAstloCutoff δ η) :
    Continuous (fun r : ℝ ↦ astlo φ hφ c s r (deriv η)
      (hη.contDiff.continuous_deriv (by simp)).measurable hη.exists_abs_deriv_le) := by
  have hd_c1 : ContDiff ℝ 1 (deriv η) := (contDiff_succ_iff_deriv.mp
    (hη.contDiff.of_le (show (2 : WithTop ℕ∞) ≤ ∞ by simp))).2.2
  have hd'_bdd : ∃ L, ∀ x, |deriv (deriv η) x| ≤ L := by
    obtain ⟨L, hL⟩ := hη.exists_abs_iteratedDeriv_le (k := 2) (by norm_num)
    exact ⟨L, fun x ↦ by simpa [iteratedDeriv_succ] using hL x⟩
  exact continuous_astlo φ hφ c s hd_c1 hη.exists_abs_deriv_le hd'_bdd

end TimeReversalAndHelpers

/-! ### 2. Differential and Integrated Recursive Monotonicity Predicates -/

section RecursiveMonotonicityPredicates

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Forward-time free differential recursive monotonicity inequality for `χ ∈ IsAstloCutoff (c - κ)`
with order `n` remainder `(s⁻¹)^(n + 1)`. -/
@[expose] def IsDifferentialRMEFree (U : ℝ → ℝ → H →L[ℂ] H) (φ : H →ₗ.[ℂ] H)
    (hφ : IsSelfAdjoint φ) (n : ℕ) (κ c : ℝ) : Prop :=
  ∀ (χ : ℝ → ℝ) (hχ : IsAstloCutoff (c - κ) χ),
    ∃ C > 0, ∃ (ξ : ℕ → ℝ → ℝ) (hξ : ∀ k, IsAstloCutoff (c - κ) (ξ k)),
      ∀ s > 0, ∀ r > 0, ∀ x : H, ∃ d : ℝ,
        HasDerivAt (fun τ : ℝ ↦ (⟪x, LinearPMap.heisenbergEvol U τ 0
          (astlo φ hφ c s τ χ hχ.measurable hχ.exists_abs_le) x⟫_ℂ).re) d r ∧
        d ≤ -(c - κ) * s⁻¹ * (⟪x, LinearPMap.heisenbergEvol U r 0 (astlo φ hφ c s r (deriv χ)
              (hχ.contDiff.continuous_deriv (by simp)).measurable hχ.exists_abs_deriv_le) x⟫_ℂ).re +
            (∑ k ∈ Finset.Icc 2 n, (s⁻¹) ^ k * (⟪x, LinearPMap.heisenbergEvol U r 0
              (astlo φ hφ c s r (deriv (ξ k))
                ((hξ k).contDiff.continuous_deriv (by simp)).measurable
                (hξ k).exists_abs_deriv_le) x⟫_ℂ).re) + C * (s⁻¹) ^ (n + 1) * ‖x‖ ^ 2

theorem isDifferentialRMEFree_def (U : ℝ → ℝ → H →L[ℂ] H) (φ : H →ₗ.[ℂ] H)
    (hφ : IsSelfAdjoint φ) (n : ℕ) (κ c : ℝ) :
    IsDifferentialRMEFree U φ hφ n κ c ↔
      ∀ (χ : ℝ → ℝ) (hχ : IsAstloCutoff (c - κ) χ),
        ∃ C > 0, ∃ (ξ : ℕ → ℝ → ℝ) (hξ : ∀ k, IsAstloCutoff (c - κ) (ξ k)),
          ∀ s > 0, ∀ r > 0, ∀ x : H, ∃ d : ℝ,
            HasDerivAt (fun τ : ℝ ↦ (⟪x, LinearPMap.heisenbergEvol U τ 0
              (astlo φ hφ c s τ χ hχ.measurable hχ.exists_abs_le) x⟫_ℂ).re) d r ∧
            d ≤ -(c - κ) * s⁻¹ * (⟪x, LinearPMap.heisenbergEvol U r 0 (astlo φ hφ c s r (deriv χ)
                  (hχ.contDiff.continuous_deriv (by simp)).measurable
                  hχ.exists_abs_deriv_le) x⟫_ℂ).re +
                (∑ k ∈ Finset.Icc 2 n, (s⁻¹) ^ k * (⟪x, LinearPMap.heisenbergEvol U r 0
                  (astlo φ hφ c s r (deriv (ξ k))
                    ((hξ k).contDiff.continuous_deriv (by simp)).measurable
                    (hξ k).exists_abs_deriv_le) x⟫_ℂ).re) + C * (s⁻¹) ^ (n + 1) * ‖x‖ ^ 2 := Iff.rfl

/-- Forward-time perturbed differential recursive monotonicity inequality with non-autonomous
perturbation rate `G : ℝ → ℝ`. -/
@[expose] def IsDifferentialRME (U : ℝ → ℝ → H →L[ℂ] H) (φ : H →ₗ.[ℂ] H)
    (hφ : IsSelfAdjoint φ) (n : ℕ) (κ c : ℝ) (G : ℝ → ℝ) : Prop :=
  ∀ (χ : ℝ → ℝ) (hχ : IsAstloCutoff (c - κ) χ),
    ∃ C > 0, ∃ (ξ : ℝ → ℝ) (hξ : IsAstloCutoff (c - κ) ξ),
      ∀ s > 0, ∀ r > 0, ∀ x : H, ∃ d : ℝ,
        HasDerivAt (fun τ : ℝ ↦ (⟪x, LinearPMap.heisenbergEvol U τ 0
          (astlo φ hφ c s τ χ hχ.measurable hχ.exists_abs_le) x⟫_ℂ).re) d r ∧
        d ≤ -(c - κ) * s⁻¹ * (⟪x, LinearPMap.heisenbergEvol U r 0 (astlo φ hφ c s r (deriv χ)
              (hχ.contDiff.continuous_deriv (by simp)).measurable hχ.exists_abs_deriv_le) x⟫_ℂ).re +
            C * (s⁻¹) ^ 2 * (⟪x, LinearPMap.heisenbergEvol U r 0 (astlo φ hφ c s r (deriv ξ)
              (hξ.contDiff.continuous_deriv (by simp)).measurable hξ.exists_abs_deriv_le) x⟫_ℂ).re +
            C * s⁻¹ * ((s⁻¹) ^ n + G r) * ‖x‖ ^ 2

theorem isDifferentialRME_def (U : ℝ → ℝ → H →L[ℂ] H) (φ : H →ₗ.[ℂ] H)
    (hφ : IsSelfAdjoint φ) (n : ℕ) (κ c : ℝ) (G : ℝ → ℝ) :
    IsDifferentialRME U φ hφ n κ c G ↔
      ∀ (χ : ℝ → ℝ) (hχ : IsAstloCutoff (c - κ) χ),
        ∃ C > 0, ∃ (ξ : ℝ → ℝ) (hξ : IsAstloCutoff (c - κ) ξ),
          ∀ s > 0, ∀ r > 0, ∀ x : H, ∃ d : ℝ,
            HasDerivAt (fun τ : ℝ ↦ (⟪x, LinearPMap.heisenbergEvol U τ 0
              (astlo φ hφ c s τ χ hχ.measurable hχ.exists_abs_le) x⟫_ℂ).re) d r ∧
            d ≤ -(c - κ) * s⁻¹ * (⟪x, LinearPMap.heisenbergEvol U r 0 (astlo φ hφ c s r (deriv χ)
                  (hχ.contDiff.continuous_deriv (by simp)).measurable
                  hχ.exists_abs_deriv_le) x⟫_ℂ).re +
                C * (s⁻¹) ^ 2 * (⟪x, LinearPMap.heisenbergEvol U r 0 (astlo φ hφ c s r (deriv ξ)
                  (hξ.contDiff.continuous_deriv (by simp)).measurable
                  hξ.exists_abs_deriv_le) x⟫_ℂ).re +
                C * s⁻¹ * ((s⁻¹) ^ n + G r) * ‖x‖ ^ 2 := Iff.rfl

/-- Global-in-time ASTLO monotonicity estimate across all slopes `c > κ`, `s > 0`, and `t ∈ ℝ`. -/
@[expose] def IsMonotonicityEstimate (U : ℝ → ℝ → H →L[ℂ] H) (φ : H →ₗ.[ℂ] H)
    (hφ : IsSelfAdjoint φ) (n : ℕ) (κ C_V : ℝ) : Prop :=
  ∀ c > κ, ∀ (χ : ℝ → ℝ) (hχ : IsAstloCutoff (c - κ) χ),
    ∃ C > 0, ∃ (ξ : ℝ → ℝ) (hξ : IsAstloCutoff (c - κ) ξ), ∀ s > 0, ∀ t : ℝ,
      LinearPMap.heisenbergEvol U t 0 (astlo φ hφ c s t χ hχ.measurable hχ.exists_abs_le) ≤
        scaledOp φ hφ s 0 χ hχ.measurable hχ.exists_abs_le +
          ((C * s⁻¹ : ℝ) : ℂ) • scaledOp φ hφ s 0 ξ hξ.measurable hξ.exists_abs_le +
          ((C * s⁻¹ * ((s⁻¹) ^ n * |t| + C_V) : ℝ) : ℂ) • (1 : H →L[ℂ] H)

theorem isMonotonicityEstimate_def (U : ℝ → ℝ → H →L[ℂ] H) (φ : H →ₗ.[ℂ] H)
    (hφ : IsSelfAdjoint φ) (n : ℕ) (κ C_V : ℝ) :
    IsMonotonicityEstimate U φ hφ n κ C_V ↔
      ∀ c > κ, ∀ (χ : ℝ → ℝ) (hχ : IsAstloCutoff (c - κ) χ),
        ∃ C > 0, ∃ (ξ : ℝ → ℝ) (hξ : IsAstloCutoff (c - κ) ξ), ∀ s > 0, ∀ t : ℝ,
          LinearPMap.heisenbergEvol U t 0 (astlo φ hφ c s t χ hχ.measurable hχ.exists_abs_le) ≤
            scaledOp φ hφ s 0 χ hχ.measurable hχ.exists_abs_le +
              ((C * s⁻¹ : ℝ) : ℂ) • scaledOp φ hφ s 0 ξ hξ.measurable hξ.exists_abs_le +
              ((C * s⁻¹ * ((s⁻¹) ^ n * |t| + C_V) : ℝ) : ℂ) • (1 : H →L[ℂ] H) := Iff.rfl

private lemma exists_isAstloCutoff_scaledOp_deriv_ge_sum {δ : ℝ} (φ : H →ₗ.[ℂ] H)
    (hφ : IsSelfAdjoint φ) (S : Finset ℕ) (ξ : ℕ → ℝ → ℝ) (hξ : ∀ k, IsAstloCutoff δ (ξ k)) :
    ∃ (η : ℝ → ℝ) (hη : IsAstloCutoff δ η), ∀ s α : ℝ,
      ∑ k ∈ S, scaledOp φ hφ s α (deriv (ξ k))
        ((hξ k).contDiff.continuous_deriv (by simp)).measurable (hξ k).exists_abs_deriv_le ≤
        scaledOp φ hφ s α (deriv η)
          (hη.contDiff.continuous_deriv (by simp)).measurable hη.exists_abs_deriv_le := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨0, isAstloCutoff_zero δ, fun s α ↦ by
      rw [Finset.sum_empty]; exact scaledOp_nonneg φ hφ s α _ _ (isAstloCutoff_zero δ).deriv_nonneg⟩
  | @insert a S ha ih =>
    obtain ⟨η₀, hη₀, hle₀⟩ := ih
    obtain ⟨η, hη, -, hdle⟩ := exists_isAstloCutoff_ge_linear_comb (hξ a) hη₀ 1
    refine ⟨η, hη, fun s α ↦ ?_⟩
    obtain ⟨M₁, hM₁⟩ := (hξ a).exists_abs_deriv_le
    obtain ⟨M₂, hM₂⟩ := hη₀.exists_abs_deriv_le
    have h12b : ∃ M, ∀ y, |(deriv (ξ a) + deriv η₀) y| ≤ M :=
      ⟨M₁ + M₂, fun y ↦ (abs_add_le _ _).trans (add_le_add (hM₁ y) (hM₂ y))⟩
    rw [Finset.sum_insert ha]
    refine (add_le_add le_rfl (hle₀ s α)).trans ?_
    rw [← scaledOp_add φ hφ s α ((hξ a).contDiff.continuous_deriv (by simp)).measurable
      (hξ a).exists_abs_deriv_le (hη₀.contDiff.continuous_deriv (by simp)).measurable
      hη₀.exists_abs_deriv_le h12b]
    exact scaledOp_mono φ hφ s α _ h12b _ _ fun y ↦ by simpa [Pi.add_apply] using hdle y

private lemma re_sum_heisenbergEvol_le (U : ℝ → ℝ → H →L[ℂ] H) (r : ℝ) (S : Finset ℕ)
    (F : ℕ → H →L[ℂ] H) {B : H →L[ℂ] H} (hle : ∑ k ∈ S, F k ≤ B) (x : H) :
    ∑ k ∈ S, (⟪x, LinearPMap.heisenbergEvol U r 0 (F k) x⟫_ℂ).re ≤
      (⟪x, LinearPMap.heisenbergEvol U r 0 B x⟫_ℂ).re := by
  have hmap : ∑ k ∈ S, (⟪x, LinearPMap.heisenbergEvol U r 0 (F k) x⟫_ℂ).re =
      (⟪x, LinearPMap.heisenbergEvol U r 0 (∑ k ∈ S, F k) x⟫_ℂ).re := by
    clear hle; classical
    induction S using Finset.induction_on with
    | empty => simp [LinearPMap.heisenbergEvol_apply]
    | @insert a S ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ih]
      have hlin : LinearPMap.heisenbergEvol U r 0 (F a + ∑ k ∈ S, F k) =
          LinearPMap.heisenbergEvol U r 0 (F a) +
            LinearPMap.heisenbergEvol U r 0 (∑ k ∈ S, F k) := by
        ext z; simp [LinearPMap.heisenbergEvol_apply]
      rw [hlin, add_apply, inner_add_right, Complex.add_re]
  rw [hmap]
  exact re_inner_le_of_le (LinearPMap.heisenbergEvol_mono U r 0 hle) x

private lemma re_heisenbergEvol_astlo_deriv_bounds (U : ℝ → ℝ → H →L[ℂ] H)
    (hU_norm : ∀ r, ‖U r 0‖ ≤ 1) (φ : H →ₗ.[ℂ] H) (hφ : IsSelfAdjoint φ) (c s r : ℝ)
    {δ : ℝ} {η : ℝ → ℝ} (hη : IsAstloCutoff δ η) {M : ℝ} (hM : ∀ y, |deriv η y| ≤ M) (x : H) :
    0 ≤ (⟪x, LinearPMap.heisenbergEvol U r 0
        (astlo φ hφ c s r (deriv η)
          (hη.contDiff.continuous_deriv (by simp)).measurable hη.exists_abs_deriv_le) x⟫_ℂ).re ∧
      (⟪x, LinearPMap.heisenbergEvol U r 0
        (astlo φ hφ c s r (deriv η)
          (hη.contDiff.continuous_deriv (by simp)).measurable hη.exists_abs_deriv_le) x⟫_ℂ).re ≤
        max M 0 * ‖x‖ ^ 2 := by
  refine ⟨(ContinuousLinearMap.nonneg_iff_isPositive.mp
      (LinearPMap.heisenbergEvol_nonneg U r 0
        (astlo_nonneg φ hφ c s r _ _ hη.deriv_nonneg))).re_inner_nonneg_right x, ?_⟩
  have hle_one := LinearPMap.heisenbergEvol_le_smul_one (hU_norm r) (le_max_right M 0)
    (astlo_le_smul_one φ hφ c s r (hη.contDiff.continuous_deriv (by simp)).measurable
      hη.exists_abs_deriv_le fun y ↦ ((le_abs_self _).trans (hM y)).trans (le_max_left M 0))
  have hre := re_inner_le_of_le hle_one x
  rwa [re_inner_real_smul, re_inner_one] at hre

/-- Every free differential recursive monotonicity estimate `IsDifferentialRMEFree` implies the
single-cutoff `IsDifferentialRME` with `G = 0` across all `s > 0`, absorbing intermediate
`2 ≤ k ≤ n` cutoffs into a single `ξ ∈ IsAstloCutoff (c - κ)` for `s ≥ 1` and into `(s⁻¹)^(n + 1)`
for `0 < s < 1`. -/
theorem IsDifferentialRMEFree.toIsDifferentialRME {U : ℝ → ℝ → H →L[ℂ] H}
    (hU_norm : ∀ r, ‖U r 0‖ ≤ 1) {φ : H →ₗ.[ℂ] H} {hφ : IsSelfAdjoint φ}
    {n : ℕ} {κ c : ℝ} (hfree : IsDifferentialRMEFree U φ hφ n κ c) :
    IsDifferentialRME U φ hφ n κ c 0 := by
  intro χ hχ
  obtain ⟨C₀, hC₀, ξ, hξ, hderiv⟩ := hfree χ hχ
  obtain ⟨ξ_tot, hξ_tot, hsum_op⟩ :=
    exists_isAstloCutoff_scaledOp_deriv_ge_sum φ hφ (Finset.Icc 2 n) ξ hξ
  choose M hM using fun k ↦ (hξ k).exists_abs_deriv_le
  set M_sum : ℝ := ∑ k ∈ Finset.Icc 2 n, max (M k) 0
  have hM_sum_nn : 0 ≤ M_sum := Finset.sum_nonneg fun k _ ↦ le_max_right _ _
  refine ⟨C₀ + M_sum + 1, by positivity, ξ_tot, hξ_tot, fun s hs r hr x ↦ ?_⟩
  obtain ⟨d, hd, hd_le⟩ := hderiv s hs r hr x
  refine ⟨d, hd, hd_le.trans ?_⟩
  have htot_nn := (re_heisenbergEvol_astlo_deriv_bounds U hU_norm φ hφ c s r hξ_tot
    (Classical.choose_spec hξ_tot.exists_abs_deriv_le) x).1
  have hsum_le : (∑ k ∈ Finset.Icc 2 n, (s⁻¹) ^ k *
      (⟪x, LinearPMap.heisenbergEvol U r 0
        (astlo φ hφ c s r (deriv (ξ k)) ((hξ k).contDiff.continuous_deriv (by simp)).measurable
          (hξ k).exists_abs_deriv_le) x⟫_ℂ).re) ≤
      (s⁻¹) ^ 2 * (⟪x, LinearPMap.heisenbergEvol U r 0
        (astlo φ hφ c s r (deriv ξ_tot) (hξ_tot.contDiff.continuous_deriv (by simp)).measurable
          hξ_tot.exists_abs_deriv_le) x⟫_ℂ).re +
        M_sum * (s⁻¹) ^ (n + 1) * ‖x‖ ^ 2 := by
    rcases le_or_gt 1 s with hs1 | hs1
    · have hsinv_le : s⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hs1
      have hsinv_nn : 0 ≤ s⁻¹ := inv_nonneg.mpr hs.le
      have hk_le : (∑ k ∈ Finset.Icc 2 n, (s⁻¹) ^ k *
          (⟪x, LinearPMap.heisenbergEvol U r 0
            (astlo φ hφ c s r (deriv (ξ k)) ((hξ k).contDiff.continuous_deriv (by simp)).measurable
              (hξ k).exists_abs_deriv_le) x⟫_ℂ).re) ≤
          (s⁻¹) ^ 2 * ∑ k ∈ Finset.Icc 2 n,
            (⟪x, LinearPMap.heisenbergEvol U r 0
              (astlo φ hφ c s r (deriv (ξ k))
                ((hξ k).contDiff.continuous_deriv (by simp)).measurable
                (hξ k).exists_abs_deriv_le) x⟫_ℂ).re := by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k hk ↦ ?_
        have hnn := (re_heisenbergEvol_astlo_deriv_bounds U hU_norm φ hφ c s r (hξ k) (hM k) x).1
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_of_le_one hsinv_nn hsinv_le (Finset.mem_Icc.mp hk).1) hnn
      have hdom := re_sum_heisenbergEvol_le U r (Finset.Icc 2 n)
        (fun k ↦ astlo φ hφ c s r (deriv (ξ k))
          ((hξ k).contDiff.continuous_deriv (by simp)).measurable (hξ k).exists_abs_deriv_le)
        (B := astlo φ hφ c s r (deriv ξ_tot)
          (hξ_tot.contDiff.continuous_deriv (by simp)).measurable hξ_tot.exists_abs_deriv_le)
        (by simpa only [astlo_eq_scaledOp] using hsum_op s (c * |r|)) x
      have hmul := hk_le.trans (mul_le_mul_of_nonneg_left hdom (sq_nonneg _))
      linarith [show 0 ≤ M_sum * (s⁻¹) ^ (n + 1) * ‖x‖ ^ 2 by positivity]
    · have h1_le_sinv : 1 ≤ s⁻¹ := (one_le_inv₀ hs).mpr hs1.le
      have hk_le : (∑ k ∈ Finset.Icc 2 n, (s⁻¹) ^ k *
          (⟪x, LinearPMap.heisenbergEvol U r 0
            (astlo φ hφ c s r (deriv (ξ k)) ((hξ k).contDiff.continuous_deriv (by simp)).measurable
              (hξ k).exists_abs_deriv_le) x⟫_ℂ).re) ≤
          M_sum * (s⁻¹) ^ (n + 1) * ‖x‖ ^ 2 := by
        dsimp only [M_sum]; rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hkn : k ≤ n + 1 := (Finset.mem_Icc.mp hk).2.trans (Nat.le_succ n)
        have hbnd := (re_heisenbergEvol_astlo_deriv_bounds U hU_norm φ hφ c s r (hξ k) (hM k) x).2
        calc (s⁻¹) ^ k * (⟪x, LinearPMap.heisenbergEvol U r 0 _ x⟫_ℂ).re
            ≤ (s⁻¹) ^ k * (max (M k) 0 * ‖x‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hbnd (by positivity)
          _ ≤ (s⁻¹) ^ (n + 1) * (max (M k) 0 * ‖x‖ ^ 2) :=
              mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h1_le_sinv hkn) (by positivity)
          _ = max (M k) 0 * (s⁻¹) ^ (n + 1) * ‖x‖ ^ 2 := by ring
      linarith [mul_nonneg (sq_nonneg s⁻¹) htot_nn]
  have hpow : (C₀ + M_sum + 1) * s⁻¹ * ((s⁻¹) ^ n + (0 : ℝ)) =
      (C₀ + M_sum + 1) * (s⁻¹) ^ (n + 1) := by rw [add_zero, mul_assoc, pow_succ']
  rw [Pi.zero_apply, hpow]
  have hterm2 : (s⁻¹) ^ 2 * (⟪x, LinearPMap.heisenbergEvol U r 0
        (astlo φ hφ c s r (deriv ξ_tot) (hξ_tot.contDiff.continuous_deriv (by simp)).measurable
          hξ_tot.exists_abs_deriv_le) x⟫_ℂ).re ≤
      (C₀ + M_sum + 1) * (s⁻¹) ^ 2 * (⟪x, LinearPMap.heisenbergEvol U r 0
        (astlo φ hφ c s r (deriv ξ_tot) (hξ_tot.contDiff.continuous_deriv (by simp)).measurable
          hξ_tot.exists_abs_deriv_le) x⟫_ℂ).re := by
    have hextra := mul_nonneg (add_nonneg hC₀.le hM_sum_nn) (mul_nonneg (sq_nonneg s⁻¹) htot_nn)
    linarith
  have hterm3 : (C₀ + M_sum) * (s⁻¹) ^ (n + 1) * ‖x‖ ^ 2 ≤
      (C₀ + M_sum + 1) * (s⁻¹) ^ (n + 1) * ‖x‖ ^ 2 :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (sq_nonneg _)
  linarith

/-- Integrating `IsDifferentialRME` on `[0, t]` (`0 ≤ t`) via the fundamental theorem of calculus
yields the integrated recursive monotonicity inequality, requiring only `Integrable G volume` and
strong continuity of `r ↦ U r 0 z`. -/
theorem IsDifferentialRME.integrated_bound {U : ℝ → ℝ → H →L[ℂ] H}
    (hU₀ : U 0 0 = 1) (hU_cont : ∀ z : H, Continuous (fun r : ℝ ↦ U r 0 z))
    {φ : H →ₗ.[ℂ] H} {hφ : IsSelfAdjoint φ} {n : ℕ} {κ c C_V : ℝ} {G : ℝ → ℝ}
    (hG_nn : ∀ r, 0 ≤ G r) (hG_int : Integrable G volume) (hG_le : ∫ r : ℝ, G r ≤ C_V)
    (hrme : IsDifferentialRME U φ hφ n κ c G) {χ : ℝ → ℝ} (hχ : IsAstloCutoff (c - κ) χ) :
    ∃ C > 0, ∃ (ξ : ℝ → ℝ) (hξ : IsAstloCutoff (c - κ) ξ), ∀ s > 0, ∀ t ≥ 0, ∀ x : H,
      (⟪x, LinearPMap.heisenbergEvol U t 0
          (astlo φ hφ c s t χ hχ.measurable hχ.exists_abs_le) x⟫_ℂ).re +
        (c - κ) * s⁻¹ * (∫ r in (0 : ℝ)..t,
          (⟪x, LinearPMap.heisenbergEvol U r 0
            (astlo φ hφ c s r (deriv χ) (hχ.contDiff.continuous_deriv (by simp)).measurable
              hχ.exists_abs_deriv_le) x⟫_ℂ).re) ≤
        (⟪x, scaledOp φ hφ s 0 χ hχ.measurable hχ.exists_abs_le x⟫_ℂ).re +
          C * (s⁻¹) ^ 2 * (∫ r in (0 : ℝ)..t,
            (⟪x, LinearPMap.heisenbergEvol U r 0
              (astlo φ hφ c s r (deriv ξ) (hξ.contDiff.continuous_deriv (by simp)).measurable
                hξ.exists_abs_deriv_le) x⟫_ℂ).re) +
          C * s⁻¹ * ((s⁻¹) ^ n * t + C_V) * ‖x‖ ^ 2 := by
  obtain ⟨C, hC, ξ, hξ, hd⟩ := hrme χ hχ
  refine ⟨C, hC, ξ, hξ, fun s hs t ht x ↦ ?_⟩
  let g : ℝ → ℝ := fun τ ↦ (⟪x, LinearPMap.heisenbergEvol U τ 0
    (astlo φ hφ c s τ χ hχ.measurable hχ.exists_abs_le) x⟫_ℂ).re
  let Eχ' : ℝ → ℝ := fun r ↦ (⟪x, LinearPMap.heisenbergEvol U r 0 (astlo φ hφ c s r (deriv χ)
    (hχ.contDiff.continuous_deriv (by simp)).measurable hχ.exists_abs_deriv_le) x⟫_ℂ).re
  let Eξ' : ℝ → ℝ := fun r ↦ (⟪x, LinearPMap.heisenbergEvol U r 0 (astlo φ hφ c s r (deriv ξ)
    (hξ.contDiff.continuous_deriv (by simp)).measurable hξ.exists_abs_deriv_le) x⟫_ℂ).re
  let rhs : ℝ → ℝ := fun r ↦
    -(c - κ) * s⁻¹ * Eχ' r + C * (s⁻¹) ^ 2 * Eξ' r + C * s⁻¹ * ((s⁻¹) ^ n + G r) * ‖x‖ ^ 2
  have hg_cont : Continuous g := continuous_re_heisenbergEvol U hU_cont (continuous_astlo φ hφ c s
    (hχ.contDiff.of_le (by simp)) hχ.exists_abs_le hχ.exists_abs_deriv_le) x
  have hEχ'_cont : Continuous Eχ' :=
    continuous_re_heisenbergEvol U hU_cont (continuous_astlo_deriv_cutoff φ hφ c s hχ) x
  have hEξ'_cont : Continuous Eξ' :=
    continuous_re_heisenbergEvol U hU_cont (continuous_astlo_deriv_cutoff φ hφ c s hξ) x
  have hEχ'_int : IntervalIntegrable Eχ' volume 0 t := hEχ'_cont.intervalIntegrable 0 t
  have hEξ'_int : IntervalIntegrable Eξ' volume 0 t := hEξ'_cont.intervalIntegrable 0 t
  have hrhs_int : IntegrableOn rhs (Icc 0 t) := by
    have h1 : IntegrableOn (fun r ↦ -(c - κ) * s⁻¹ * Eχ' r + C * (s⁻¹) ^ 2 * Eξ' r) (Icc 0 t) :=
      ((continuous_const.mul hEχ'_cont).add (continuous_const.mul hEξ'_cont)).integrableOn_Icc
    have h2 : IntegrableOn (fun r ↦ C * s⁻¹ * ((s⁻¹) ^ n + G r) * ‖x‖ ^ 2) (Icc 0 t) := by
      rw [show (fun r ↦ C * s⁻¹ * ((s⁻¹) ^ n + G r) * ‖x‖ ^ 2) = fun r ↦
        (C * s⁻¹ * (s⁻¹) ^ n * ‖x‖ ^ 2) + (C * s⁻¹ * ‖x‖ ^ 2) * G r from funext fun _ ↦ by ring]
      exact (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)).add
        (hG_int.integrableOn.const_mul _)
    exact h1.add h2
  choose d_wit hd_wit hd_le using fun (r : ℝ) (hr : r ∈ Ioo 0 t) ↦ hd s hs r hr.1 x
  let g' : ℝ → ℝ := fun r ↦ if hr : r ∈ Ioo 0 t then d_wit r hr else 0
  have hftc := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le (g' := g') ht
    hg_cont.continuousOn
    (fun r hr ↦ by dsimp only [g']; split_ifs; exact (hd_wit r hr).hasDerivWithinAt) hrhs_int
    (fun r hr ↦ by dsimp only [g']; split_ifs; exact hd_le r hr)
  have hg0 : g 0 = (⟪x, scaledOp φ hφ s 0 χ hχ.measurable hχ.exists_abs_le x⟫_ℂ).re := by
    dsimp only [g]; rw [LinearPMap.heisenbergEvol_self hU₀, astlo_zero_time]
  have hint_G : ∫ r in (0 : ℝ)..t, G r ≤ C_V := by
    rw [intervalIntegral.integral_of_le ht]
    exact (setIntegral_le_integral hG_int (Eventually.of_forall hG_nn)).trans hG_le
  have hint_split : ∫ r in (0 : ℝ)..t, rhs r =
      -(c - κ) * s⁻¹ * (∫ r in (0 : ℝ)..t, Eχ' r) + C * (s⁻¹) ^ 2 * (∫ r in (0 : ℝ)..t, Eξ' r) +
        C * s⁻¹ * ((s⁻¹) ^ n * t + ∫ r in (0 : ℝ)..t, G r) * ‖x‖ ^ 2 := by
    have hG_iv : IntervalIntegrable G volume 0 t := hG_int.intervalIntegrable
    have hrhs_eq : rhs = fun r ↦ ((-(c - κ) * s⁻¹) * Eχ' r + (C * (s⁻¹) ^ 2) * Eξ' r) +
        ((C * s⁻¹ * (s⁻¹) ^ n * ‖x‖ ^ 2) + (C * s⁻¹ * ‖x‖ ^ 2) * G r) :=
      funext fun r ↦ by dsimp only [rhs]; ring
    rw [hrhs_eq, intervalIntegral.integral_add ((hEχ'_int.const_mul _).add (hEξ'_int.const_mul _))
        ((continuous_const.intervalIntegrable (μ := volume) 0 t).add (hG_iv.const_mul _)),
      intervalIntegral.integral_add (hEχ'_int.const_mul _) (hEξ'_int.const_mul _),
      intervalIntegral.integral_add (continuous_const.intervalIntegrable (μ := volume) 0 t)
        (hG_iv.const_mul _),
      intervalIntegral.integral_const, smul_eq_mul, sub_zero, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    ring
  rw [hg0, hint_split] at hftc
  have hrem_le : C * s⁻¹ * ((s⁻¹) ^ n * t + ∫ r in (0 : ℝ)..t, G r) * ‖x‖ ^ 2 ≤
      C * s⁻¹ * ((s⁻¹) ^ n * t + C_V) * ‖x‖ ^ 2 :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) (sq_nonneg _)
  linarith

end RecursiveMonotonicityPredicates

/-! ### 3. Monotonicity Bootstrap and ASTLO Monotonicity Estimates -/

section MonotonicityBootstrap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma integral_astlo_deriv_trivial_le {U : ℝ → ℝ → H →L[ℂ] H}
    (hU_norm : ∀ r, ‖U r 0‖ ≤ 1) (hU_cont : ∀ z : H, Continuous (fun r : ℝ ↦ U r 0 z))
    (φ : H →ₗ.[ℂ] H) (hφ : IsSelfAdjoint φ) (c s : ℝ) {t : ℝ} (ht : 0 ≤ t)
    {δ : ℝ} {η : ℝ → ℝ} (hη : IsAstloCutoff δ η) {M : ℝ} (hM : ∀ y, |deriv η y| ≤ M) (x : H) :
    ∫ r in (0 : ℝ)..t, (⟪x, LinearPMap.heisenbergEvol U r 0 (astlo φ hφ c s r (deriv η)
      (hη.contDiff.continuous_deriv (by simp)).measurable hη.exists_abs_deriv_le) x⟫_ℂ).re ≤
      max M 0 * t * ‖x‖ ^ 2 := by
  have hcont := continuous_re_heisenbergEvol U hU_cont (continuous_astlo_deriv_cutoff φ hφ c s hη) x
  have hmono := intervalIntegral.integral_mono_on ht (hcont.intervalIntegrable 0 t)
    (continuous_const.intervalIntegrable (μ := volume) 0 t) fun r _ ↦
      (re_heisenbergEvol_astlo_deriv_bounds U hU_norm φ hφ c s r hη hM x).2
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hmono
  exact hmono.trans_eq (by ring)

private lemma integral_astlo_deriv_step_le {U : ℝ → ℝ → H →L[ℂ] H}
    {φ : H →ₗ.[ℂ] H} {hφ : IsSelfAdjoint φ} {n : ℕ} {κ c C_V C₀ s t : ℝ} (hc : κ < c) (hs : 0 < s)
    {η η₁ : ℝ → ℝ} (hη : IsAstloCutoff (c - κ) η) (hη₁ : IsAstloCutoff (c - κ) η₁) (x : H)
    (hint : (⟪x, LinearPMap.heisenbergEvol U t 0
          (astlo φ hφ c s t η hη.measurable hη.exists_abs_le) x⟫_ℂ).re +
        (c - κ) * s⁻¹ * (∫ r in (0 : ℝ)..t, (⟪x, LinearPMap.heisenbergEvol U r 0
          (astlo φ hφ c s r (deriv η) (hη.contDiff.continuous_deriv (by simp)).measurable
            hη.exists_abs_deriv_le) x⟫_ℂ).re) ≤
        (⟪x, scaledOp φ hφ s 0 η hη.measurable hη.exists_abs_le x⟫_ℂ).re +
          C₀ * (s⁻¹) ^ 2 * (∫ r in (0 : ℝ)..t, (⟪x, LinearPMap.heisenbergEvol U r 0
            (astlo φ hφ c s r (deriv η₁) (hη₁.contDiff.continuous_deriv (by simp)).measurable
              hη₁.exists_abs_deriv_le) x⟫_ℂ).re) +
          C₀ * s⁻¹ * ((s⁻¹) ^ n * t + C_V) * ‖x‖ ^ 2) :
    ∫ r in (0 : ℝ)..t, (⟪x, LinearPMap.heisenbergEvol U r 0 (astlo φ hφ c s r (deriv η)
      (hη.contDiff.continuous_deriv (by simp)).measurable hη.exists_abs_deriv_le) x⟫_ℂ).re ≤
      (c - κ)⁻¹ * (s * (⟪x, scaledOp φ hφ s 0 η hη.measurable hη.exists_abs_le x⟫_ℂ).re +
        C₀ * s⁻¹ * (∫ r in (0 : ℝ)..t, (⟪x, LinearPMap.heisenbergEvol U r 0
          (astlo φ hφ c s r (deriv η₁) (hη₁.contDiff.continuous_deriv (by simp)).measurable
            hη₁.exists_abs_deriv_le) x⟫_ℂ).re) + C₀ * ((s⁻¹) ^ n * t + C_V) * ‖x‖ ^ 2) := by
  have hδ : 0 < c - κ := sub_pos.mpr hc
  have hEt_nn : 0 ≤ (⟪x, LinearPMap.heisenbergEvol U t 0
      (astlo φ hφ c s t η hη.measurable hη.exists_abs_le) x⟫_ℂ).re :=
    (ContinuousLinearMap.nonneg_iff_isPositive.mp
      (LinearPMap.heisenbergEvol_nonneg U t 0
        (astlo_nonneg φ hφ c s t _ _ hη.nonneg))).re_inner_nonneg_right x
  set Iη : ℝ := ∫ r in (0 : ℝ)..t, (⟪x, LinearPMap.heisenbergEvol U r 0 (astlo φ hφ c s r (deriv η)
    (hη.contDiff.continuous_deriv (by simp)).measurable hη.exists_abs_deriv_le) x⟫_ℂ).re
  set Iη₁ : ℝ := ∫ r in (0 : ℝ)..t, (⟪x, LinearPMap.heisenbergEvol U r 0
    (astlo φ hφ c s r (deriv η₁) (hη₁.contDiff.continuous_deriv (by simp)).measurable
      hη₁.exists_abs_deriv_le) x⟫_ℂ).re
  set Eη0 : ℝ := (⟪x, scaledOp φ hφ s 0 η hη.measurable hη.exists_abs_le x⟫_ℂ).re
  have hle0 : (c - κ) * s⁻¹ * Iη ≤
      Eη0 + C₀ * (s⁻¹) ^ 2 * Iη₁ + C₀ * s⁻¹ * ((s⁻¹) ^ n * t + C_V) * ‖x‖ ^ 2 := by linarith
  have hmul := mul_le_mul_of_nonneg_left hle0 (mul_nonneg (inv_nonneg.mpr hδ.le) hs.le)
  have hlhs : (c - κ)⁻¹ * s * ((c - κ) * s⁻¹ * Iη) = Iη := by field_simp [hδ.ne', hs.ne']
  have hrhs : (c - κ)⁻¹ * s *
      (Eη0 + C₀ * (s⁻¹) ^ 2 * Iη₁ + C₀ * s⁻¹ * ((s⁻¹) ^ n * t + C_V) * ‖x‖ ^ 2) =
      (c - κ)⁻¹ * (s * Eη0 + C₀ * s⁻¹ * Iη₁ + C₀ * ((s⁻¹) ^ n * t + C_V) * ‖x‖ ^ 2) := by
    field_simp [hs.ne']
  rwa [hlhs, hrhs] at hmul

private lemma iterated_integral_bound_ge_one {U : ℝ → ℝ → H →L[ℂ] H}
    (hU₀ : U 0 0 = 1) (hU_norm : ∀ r, ‖U r 0‖ ≤ 1)
    (hU_cont : ∀ z : H, Continuous (fun r : ℝ ↦ U r 0 z))
    {φ : H →ₗ.[ℂ] H} {hφ : IsSelfAdjoint φ} {n : ℕ} {κ c C_V : ℝ} {G : ℝ → ℝ}
    (hc : κ < c) (hCV : 0 ≤ C_V)
    (hG_nn : ∀ r, 0 ≤ G r) (hG_int : Integrable G volume) (hG_le : ∫ r : ℝ, G r ≤ C_V)
    (hrme : IsDifferentialRME U φ hφ n κ c G) :
    ∀ (m : ℕ) {η : ℝ → ℝ} (hη : IsAstloCutoff (c - κ) η),
      ∃ K > 0, ∃ (ζ : ℝ → ℝ) (hζ : IsAstloCutoff (c - κ) ζ),
        (m = 0 → ζ = 0) ∧ ∀ s ≥ 1, ∀ t ≥ 0, ∀ x : H,
          ∫ r in (0 : ℝ)..t, (⟪x, LinearPMap.heisenbergEvol U r 0 (astlo φ hφ c s r (deriv η)
            (hη.contDiff.continuous_deriv (by simp)).measurable hη.exists_abs_deriv_le) x⟫_ℂ).re ≤
          K * (s * (⟪x, scaledOp φ hφ s 0 ζ hζ.measurable hζ.exists_abs_le x⟫_ℂ).re +
            (s⁻¹) ^ m * t * ‖x‖ ^ 2 + ((s⁻¹) ^ n * t + C_V) * ‖x‖ ^ 2) := by
  have hδ : 0 < c - κ := sub_pos.mpr hc
  intro m; induction m with
  | zero =>
    intro η hη
    obtain ⟨M, hM⟩ := hη.exists_abs_deriv_le
    refine ⟨max M 0 + 1, by positivity, 0, isAstloCutoff_zero (c - κ), fun _ ↦ rfl,
      fun s hs t ht x ↦ ?_⟩
    have htriv := integral_astlo_deriv_trivial_le hU_norm hU_cont φ hφ c s ht hη hM x
    rw [scaledOp_zero, zero_apply, inner_zero_right, Complex.zero_re, mul_zero,
      zero_add, pow_zero, one_mul]
    have hrem_nn : 0 ≤ ((s⁻¹) ^ n * t + C_V) * ‖x‖ ^ 2 :=
      mul_nonneg (add_nonneg (mul_nonneg (pow_nonneg (inv_nonneg.mpr (by linarith)) _) ht) hCV)
        (sq_nonneg _)
    have h1 := mul_le_mul_of_nonneg_right (show max M 0 ≤ max M 0 + 1 by linarith)
      (mul_nonneg ht (sq_nonneg ‖x‖))
    have h2 : 0 ≤ (max M 0 + 1) * (((s⁻¹) ^ n * t + C_V) * ‖x‖ ^ 2) :=
      mul_nonneg (by positivity) hrem_nn
    linarith
  | succ m ih =>
    intro η hη
    obtain ⟨C₀, hC₀, η₁, hη₁, hint₀⟩ :=
      hrme.integrated_bound hU₀ hU_cont hG_nn hG_int hG_le hη
    obtain ⟨K₁, hK₁, ζ₁, hζ₁, -, hih⟩ := ih hη₁
    obtain ⟨ζ, hζ, hζ_le, -⟩ := exists_isAstloCutoff_ge_linear_comb hη hζ₁ (C₀ * K₁)
    set K : ℝ := (c - κ)⁻¹ * (1 + C₀ * K₁ + C₀)
    refine ⟨K, by positivity, ζ, hζ, fun h ↦ absurd h (Nat.succ_ne_zero m), fun s hs t ht x ↦ ?_⟩
    have hs_pos : 0 < s := zero_lt_one.trans_le hs
    have hsinv_le : s⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hs
    have hstep1 := integral_astlo_deriv_step_le hc hs_pos hη hη₁ x (hint₀ s hs_pos t ht x)
    set Eη0 : ℝ := (⟪x, scaledOp φ hφ s 0 η hη.measurable hη.exists_abs_le x⟫_ℂ).re
    set Eζ₁0 : ℝ := (⟪x, scaledOp φ hφ s 0 ζ₁ hζ₁.measurable hζ₁.exists_abs_le x⟫_ℂ).re
    set Eζ0 : ℝ := (⟪x, scaledOp φ hφ s 0 ζ hζ.measurable hζ.exists_abs_le x⟫_ℂ).re
    set Iη₁ : ℝ := ∫ r in (0 : ℝ)..t,
      (⟪x, LinearPMap.heisenbergEvol U r 0
        (astlo φ hφ c s r (deriv η₁)
          (hη₁.contDiff.continuous_deriv (by simp)).measurable hη₁.exists_abs_deriv_le) x⟫_ℂ).re
    have hEζ₁_nn : 0 ≤ Eζ₁0 := re_scaledOp_nonneg φ hφ s 0 hζ₁ x
    have hEζ_nn : 0 ≤ Eζ0 := re_scaledOp_nonneg φ hφ s 0 hζ x
    have hcomb_op : Eη0 + C₀ * K₁ * Eζ₁0 ≤ Eζ0 := by
      obtain ⟨Mη, hMη⟩ := hη.exists_abs_le
      obtain ⟨Mζ₁, hMζ₁⟩ := hζ₁.exists_abs_le
      have hsc_m : Measurable (fun z ↦ C₀ * K₁ * ζ₁ z) := measurable_const.mul hζ₁.measurable
      have hsc_b : ∃ M, ∀ y, |C₀ * K₁ * ζ₁ y| ≤ M :=
        ⟨|C₀ * K₁| * Mζ₁, fun y ↦ by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hMζ₁ y) (abs_nonneg _)⟩
      have hadd_b : ∃ M, ∀ y, |(η + fun z ↦ C₀ * K₁ * ζ₁ z) y| ≤ M :=
        ⟨Mη + |C₀ * K₁| * Mζ₁, fun y ↦ (abs_add_le _ _).trans
          (add_le_add (hMη y) (by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hMζ₁ y) (abs_nonneg _)))⟩
      have hop_le : scaledOp φ hφ s 0 η hη.measurable hη.exists_abs_le +
          ((C₀ * K₁ : ℝ) : ℂ) • scaledOp φ hφ s 0 ζ₁ hζ₁.measurable hζ₁.exists_abs_le ≤
          scaledOp φ hφ s 0 ζ hζ.measurable hζ.exists_abs_le := by
        rw [← scaledOp_const_mul φ hφ s 0 (C₀ * K₁) hζ₁.measurable hζ₁.exists_abs_le hsc_b,
          ← scaledOp_add φ hφ s 0 hη.measurable hη.exists_abs_le hsc_m hsc_b hadd_b]
        exact scaledOp_mono φ hφ s 0 _ hadd_b _ _ hζ_le
      have hre := re_inner_le_of_le hop_le x
      rwa [add_apply, inner_add_right, Complex.add_re, re_inner_real_smul] at hre
    have hstep2 : Iη₁ ≤ K₁ * (s * Eζ₁0 + (s⁻¹) ^ m * t * ‖x‖ ^ 2 +
        ((s⁻¹) ^ n * t + C_V) * ‖x‖ ^ 2) := hih s hs t ht x
    have hrem_nn : 0 ≤ ((s⁻¹) ^ n * t + C_V) * ‖x‖ ^ 2 := by positivity
    have hs_inv_s : s⁻¹ * (s * Eζ₁0) ≤ s * Eζ₁0 := by
      rw [← mul_assoc, inv_mul_cancel₀ hs_pos.ne', one_mul]
      exact le_mul_of_one_le_left hEζ₁_nn hs
    have hs_pow : s⁻¹ * ((s⁻¹) ^ m * t * ‖x‖ ^ 2) = (s⁻¹) ^ (m + 1) * t * ‖x‖ ^ 2 := by
      rw [pow_succ']; ring
    have hs_rem : s⁻¹ * (((s⁻¹) ^ n * t + C_V) * ‖x‖ ^ 2) ≤ ((s⁻¹) ^ n * t + C_V) * ‖x‖ ^ 2 :=
      mul_le_of_le_one_left hrem_nn hsinv_le
    have hmid : C₀ * s⁻¹ * Iη₁ ≤
        C₀ * K₁ * (s * Eζ₁0 + (s⁻¹) ^ (m + 1) * t * ‖x‖ ^ 2 +
          ((s⁻¹) ^ n * t + C_V) * ‖x‖ ^ 2) := by
      have hm := mul_le_mul_of_nonneg_left hstep2 (mul_nonneg hC₀.le (inv_nonneg.mpr hs_pos.le))
      have heq : C₀ * s⁻¹ * (K₁ * (s * Eζ₁0 + (s⁻¹) ^ m * t * ‖x‖ ^ 2 +
            ((s⁻¹) ^ n * t + C_V) * ‖x‖ ^ 2)) =
          C₀ * K₁ * (s⁻¹ * (s * Eζ₁0) + s⁻¹ * ((s⁻¹) ^ m * t * ‖x‖ ^ 2) +
            s⁻¹ * (((s⁻¹) ^ n * t + C_V) * ‖x‖ ^ 2)) := by ring
      rw [heq, hs_pow] at hm
      exact hm.trans (mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hC₀.le hK₁.le))
    have hsum_init : s * Eη0 + C₀ * K₁ * (s * Eζ₁0) ≤ (1 + C₀ * K₁ + C₀) * (s * Eζ0) := by
      have h1 : s * Eη0 + C₀ * K₁ * (s * Eζ₁0) ≤ s * Eζ0 := by
        have hm := mul_le_mul_of_nonneg_left hcomb_op hs_pos.le
        linarith
      exact h1.trans (le_mul_of_one_le_left (mul_nonneg hs_pos.le hEζ_nn)
        (by linarith [mul_nonneg hC₀.le hK₁.le]))
    have hgoal : K * (s * Eζ0 + (s⁻¹) ^ (m + 1) * t * ‖x‖ ^ 2 +
          ((s⁻¹) ^ n * t + C_V) * ‖x‖ ^ 2) =
        (c - κ)⁻¹ * ((1 + C₀ * K₁ + C₀) * (s * Eζ0 + (s⁻¹) ^ (m + 1) * t * ‖x‖ ^ 2 +
          ((s⁻¹) ^ n * t + C_V) * ‖x‖ ^ 2)) := by
      dsimp only [K]; ring
    rw [hgoal]
    refine hstep1.trans (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hδ.le))
    have hpow_le : C₀ * K₁ * ((s⁻¹) ^ (m + 1) * t * ‖x‖ ^ 2) ≤
        (1 + C₀ * K₁ + C₀) * ((s⁻¹) ^ (m + 1) * t * ‖x‖ ^ 2) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have hrem_le : (C₀ * K₁ + C₀) * (((s⁻¹) ^ n * t + C_V) * ‖x‖ ^ 2) ≤
        (1 + C₀ * K₁ + C₀) * (((s⁻¹) ^ n * t + C_V) * ‖x‖ ^ 2) :=
      mul_le_mul_of_nonneg_right (by linarith) hrem_nn
    linarith

/-- Uniform all-`s > 0` bound on `s⁻¹ * ∫_0^t Re ⟪x, α_r(A_s(r, η₁')) x⟫ dr`, combining the
`(n - 1)`-fold bootstrap for `s ≥ 1` with the bounded-functional-calculus norm estimate for
`0 < s < 1`. -/
private lemma inv_s_mul_integral_astlo_deriv_le {U : ℝ → ℝ → H →L[ℂ] H}
    (hU₀ : U 0 0 = 1) (hU_norm : ∀ r, ‖U r 0‖ ≤ 1)
    (hU_cont : ∀ z : H, Continuous (fun r : ℝ ↦ U r 0 z))
    {φ : H →ₗ.[ℂ] H} {hφ : IsSelfAdjoint φ} {n : ℕ} (hn : 1 ≤ n)
    {κ c C_V : ℝ} {G : ℝ → ℝ} (hc : κ < c) (hCV : 0 ≤ C_V)
    (hG_nn : ∀ r, 0 ≤ G r) (hG_int : Integrable G volume) (hG_le : ∫ r : ℝ, G r ≤ C_V)
    (hrme : IsDifferentialRME U φ hφ n κ c G)
    {η₁ : ℝ → ℝ} (hη₁ : IsAstloCutoff (c - κ) η₁) :
    ∃ K₂ > 0, ∃ (ζ : ℝ → ℝ) (hζ : IsAstloCutoff (c - κ) ζ),
      (n = 1 → ζ = 0) ∧ ∀ s > 0, ∀ t ≥ 0, ∀ x : H,
        s⁻¹ * (∫ r in (0 : ℝ)..t,
          (⟪x, LinearPMap.heisenbergEvol U r 0
            (astlo φ hφ c s r (deriv η₁) (hη₁.contDiff.continuous_deriv (by simp)).measurable
              hη₁.exists_abs_deriv_le) x⟫_ℂ).re) ≤
        K₂ * ((⟪x, scaledOp φ hφ s 0 ζ hζ.measurable hζ.exists_abs_le x⟫_ℂ).re +
          ((s⁻¹) ^ n * t + C_V) * ‖x‖ ^ 2) := by
  obtain ⟨K₁, hK₁, ζ, hζ, hζ_zero, hiter⟩ :=
    iterated_integral_bound_ge_one hU₀ hU_norm hU_cont hc hCV hG_nn hG_int hG_le hrme (n - 1) hη₁
  obtain ⟨M₁, hM₁⟩ := hη₁.exists_abs_deriv_le
  set K₂ : ℝ := 2 * K₁ + max M₁ 0 + 1
  refine ⟨K₂, by positivity, ζ, hζ, fun hn1 ↦ hζ_zero (by omega), fun s hs t ht x ↦ ?_⟩
  set Eζ0 : ℝ := (⟪x, scaledOp φ hφ s 0 ζ hζ.measurable hζ.exists_abs_le x⟫_ℂ).re
  set Iη₁ : ℝ := ∫ r in (0 : ℝ)..t,
    (⟪x, LinearPMap.heisenbergEvol U r 0
      (astlo φ hφ c s r (deriv η₁)
        (hη₁.contDiff.continuous_deriv (by simp)).measurable hη₁.exists_abs_deriv_le) x⟫_ℂ).re
  have hEζ_nn : 0 ≤ Eζ0 := re_scaledOp_nonneg φ hφ s 0 hζ x
  have hrem_nn : 0 ≤ ((s⁻¹) ^ n * t + C_V) * ‖x‖ ^ 2 := by positivity
  have htot_nn : 0 ≤ Eζ0 + ((s⁻¹) ^ n * t + C_V) * ‖x‖ ^ 2 := add_nonneg hEζ_nn hrem_nn
  rcases le_or_gt 1 s with hs1 | hs1
  · have hsinv_le : s⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hs1
    have hit : Iη₁ ≤ K₁ * (s * Eζ0 + (s⁻¹) ^ (n - 1) * t * ‖x‖ ^ 2 +
        ((s⁻¹) ^ n * t + C_V) * ‖x‖ ^ 2) := hiter s hs1 t ht x
    have hm := mul_le_mul_of_nonneg_left hit (inv_nonneg.mpr hs.le)
    have hss : s⁻¹ * (s * Eζ0) = Eζ0 := by rw [← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul]
    have hpow_n : s⁻¹ * ((s⁻¹) ^ (n - 1) * t * ‖x‖ ^ 2) = (s⁻¹) ^ n * t * ‖x‖ ^ 2 := by
      rw [← mul_assoc, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel hn]
    have hs_rem : s⁻¹ * (((s⁻¹) ^ n * t + C_V) * ‖x‖ ^ 2) ≤ ((s⁻¹) ^ n * t + C_V) * ‖x‖ ^ 2 :=
      mul_le_of_le_one_left hrem_nn hsinv_le
    have heq : s⁻¹ * (K₁ * (s * Eζ0 + (s⁻¹) ^ (n - 1) * t * ‖x‖ ^ 2 +
          ((s⁻¹) ^ n * t + C_V) * ‖x‖ ^ 2)) =
        K₁ * (s⁻¹ * (s * Eζ0) + s⁻¹ * ((s⁻¹) ^ (n - 1) * t * ‖x‖ ^ 2) +
          s⁻¹ * (((s⁻¹) ^ n * t + C_V) * ‖x‖ ^ 2)) := by ring
    rw [heq, hss, hpow_n] at hm
    have hm2 : s⁻¹ * Iη₁ ≤ 2 * K₁ * (Eζ0 + ((s⁻¹) ^ n * t + C_V) * ‖x‖ ^ 2) :=
      hm.trans ((mul_le_mul_of_nonneg_left
        (show Eζ0 + (s⁻¹) ^ n * t * ‖x‖ ^ 2 + s⁻¹ * (((s⁻¹) ^ n * t + C_V) * ‖x‖ ^ 2) ≤
          2 * (Eζ0 + ((s⁻¹) ^ n * t + C_V) * ‖x‖ ^ 2) by
            linarith [mul_nonneg hCV (sq_nonneg ‖x‖)])
        hK₁.le).trans_eq (by ring))
    exact hm2.trans (mul_le_mul_of_nonneg_right
      (by dsimp only [K₂]; linarith [le_max_right M₁ 0]) htot_nn)
  · have h1_le_sinv : 1 ≤ s⁻¹ := (one_le_inv₀ hs).mpr hs1.le
    have htriv : Iη₁ ≤ max M₁ 0 * t * ‖x‖ ^ 2 :=
      integral_astlo_deriv_trivial_le hU_norm hU_cont φ hφ c s ht hη₁ hM₁ x
    have hsinv_pow : s⁻¹ ≤ (s⁻¹) ^ n := by simpa using pow_le_pow_right₀ h1_le_sinv hn
    have hm1 : s⁻¹ * Iη₁ ≤ max M₁ 0 * (s⁻¹ * (t * ‖x‖ ^ 2)) :=
      (mul_le_mul_of_nonneg_left htriv (inv_nonneg.mpr hs.le)).trans_eq (by ring)
    have hm2 : max M₁ 0 * (s⁻¹ * (t * ‖x‖ ^ 2)) ≤ max M₁ 0 * ((s⁻¹) ^ n * t * ‖x‖ ^ 2) :=
      (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hsinv_pow (by positivity))
        (le_max_right M₁ 0)).trans_eq (by ring)
    have hm3 : max M₁ 0 * ((s⁻¹) ^ n * t * ‖x‖ ^ 2) ≤
        max M₁ 0 * (Eζ0 + ((s⁻¹) ^ n * t + C_V) * ‖x‖ ^ 2) :=
      mul_le_mul_of_nonneg_left
        (by linarith [mul_nonneg hCV (sq_nonneg ‖x‖)]) (le_max_right M₁ 0)
    exact (hm1.trans (hm2.trans hm3)).trans (mul_le_mul_of_nonneg_right
      (by dsimp only [K₂]; linarith) htot_nn)

/-- Perturbed integrated derivative bootstrap: under `IsDifferentialRME` for `n ≥ 1`,
`∫_0^t Re ⟪x, α_r(A_s(r, χ')) x⟫ dr` is bounded for all `s > 0` and `t ≥ 0` in terms of
`s A_s(0, χ)`, initial ASTLOs `(s⁻¹)^(k - 2) A_s(0, ξ_k)` (`2 ≤ k ≤ n`), and `(s⁻¹)^n t + C_V`. -/
theorem bootstrap_integral_astlo_deriv_perturbed {U : ℝ → ℝ → H →L[ℂ] H}
    (hU₀ : U 0 0 = 1) (hU_norm : ∀ r, ‖U r 0‖ ≤ 1)
    (hU_cont : ∀ z : H, Continuous (fun r : ℝ ↦ U r 0 z))
    {φ : H →ₗ.[ℂ] H} {hφ : IsSelfAdjoint φ} {n : ℕ} (hn : 1 ≤ n)
    {κ c C_V : ℝ} {G : ℝ → ℝ} (hc : κ < c) (hCV : 0 ≤ C_V)
    (hG_nn : ∀ r, 0 ≤ G r) (hG_int : Integrable G volume) (hG_le : ∫ r : ℝ, G r ≤ C_V)
    (hrme : IsDifferentialRME U φ hφ n κ c G) {χ : ℝ → ℝ} (hχ : IsAstloCutoff (c - κ) χ) :
    ∃ C > 0, ∃ (ξ : ℕ → ℝ → ℝ) (hξ : ∀ k, IsAstloCutoff (c - κ) (ξ k)),
      ∀ s > 0, ∀ t ≥ 0, ∀ x : H,
        ∫ r in (0 : ℝ)..t,
          (⟪x, LinearPMap.heisenbergEvol U r 0
            (astlo φ hφ c s r (deriv χ) (hχ.contDiff.continuous_deriv (by simp)).measurable
              hχ.exists_abs_deriv_le) x⟫_ℂ).re ≤
        C * (s * (⟪x, scaledOp φ hφ s 0 χ hχ.measurable hχ.exists_abs_le x⟫_ℂ).re +
          (∑ k ∈ Finset.Icc 2 n, (s⁻¹) ^ (k - 2) *
            (⟪x, scaledOp φ hφ s 0 (ξ k) (hξ k).measurable (hξ k).exists_abs_le x⟫_ℂ).re) +
          ((s⁻¹) ^ n * t + C_V) * ‖x‖ ^ 2) := by
  have hδ : 0 < c - κ := sub_pos.mpr hc
  obtain ⟨C₀, hC₀, ξ₁, hξ₁, hint₀⟩ :=
    hrme.integrated_bound hU₀ hU_cont hG_nn hG_int hG_le hχ
  obtain ⟨K₂, hK₂, ζ, hζ, hζ_zero, hall_s⟩ :=
    inv_s_mul_integral_astlo_deriv_le hU₀ hU_norm hU_cont hn hc hCV hG_nn hG_int hG_le hrme hξ₁
  let ξ_seq : ℕ → ℝ → ℝ := fun k ↦ if k = 2 then ζ else 0
  have hξ_seq : ∀ k, IsAstloCutoff (c - κ) (ξ_seq k) := fun k ↦ by
    dsimp only [ξ_seq]; split_ifs; exacts [hζ, isAstloCutoff_zero (c - κ)]
  set C : ℝ := (c - κ)⁻¹ * (1 + C₀ * K₂ + C₀)
  refine ⟨C, by positivity, ξ_seq, hξ_seq, fun s hs t ht x ↦ ?_⟩
  have hstep1 := integral_astlo_deriv_step_le hc hs hχ hξ₁ x (hint₀ s hs t ht x)
  have hmid0 := hall_s s hs t ht x
  set Iξ₁ : ℝ := ∫ r in (0 : ℝ)..t, (⟪x, LinearPMap.heisenbergEvol U r 0
    (astlo φ hφ c s r (deriv ξ₁) (hξ₁.contDiff.continuous_deriv (by simp)).measurable
      hξ₁.exists_abs_deriv_le) x⟫_ℂ).re
  set Eχ0 : ℝ := (⟪x, scaledOp φ hφ s 0 χ hχ.measurable hχ.exists_abs_le x⟫_ℂ).re
  set Eζ0 : ℝ := (⟪x, scaledOp φ hφ s 0 ζ hζ.measurable hζ.exists_abs_le x⟫_ℂ).re
  have hsum_eq : ∑ k ∈ Finset.Icc 2 n, (s⁻¹) ^ (k - 2) *
      (⟪x, scaledOp φ hφ s 0 (ξ_seq k) (hξ_seq k).measurable (hξ_seq k).exists_abs_le x⟫_ℂ).re =
      Eζ0 := by
    rcases eq_or_lt_of_le hn with rfl | hn2
    · rw [show Finset.Icc 2 1 = ∅ by decide, Finset.sum_empty]
      have hz : ζ = 0 := hζ_zero rfl
      subst hz; dsimp only [Eζ0]
      rw [scaledOp_zero, zero_apply, inner_zero_right, Complex.zero_re]
    · have h2mem : 2 ∈ Finset.Icc 2 n := Finset.mem_Icc.mpr ⟨le_rfl, hn2⟩
      rw [Finset.sum_eq_single 2]
      · simp [ξ_seq, Eζ0]
      · intro k _ hk2
        have hnn := re_scaledOp_nonneg φ hφ s 0 (hξ_seq k) x
        have hle0 : scaledOp φ hφ s 0 (ξ_seq k) (hξ_seq k).measurable
            (hξ_seq k).exists_abs_le ≤ 0 := by
          refine (scaledOp_mono φ hφ s 0 (hξ_seq k).measurable (hξ_seq k).exists_abs_le
            (isAstloCutoff_zero (c - κ)).measurable (isAstloCutoff_zero (c - κ)).exists_abs_le
            fun y ↦ by simp [ξ_seq, hk2]).trans_eq (scaledOp_zero φ hφ s 0 _ _)
        have hre0 := re_inner_le_of_le hle0 x
        rw [zero_apply, inner_zero_right, Complex.zero_re] at hre0
        have heq0 : (⟪x, scaledOp φ hφ s 0 (ξ_seq k) (hξ_seq k).measurable
            (hξ_seq k).exists_abs_le x⟫_ℂ).re = 0 := le_antisymm hre0 hnn
        rw [heq0, mul_zero]
      · intro h2not; exact False.elim (h2not h2mem)
  rw [hsum_eq]
  have hgoal : C * (s * Eχ0 + Eζ0 + ((s⁻¹) ^ n * t + C_V) * ‖x‖ ^ 2) =
      (c - κ)⁻¹ * ((1 + C₀ * K₂ + C₀) * (s * Eχ0 + Eζ0 + ((s⁻¹) ^ n * t + C_V) * ‖x‖ ^ 2)) := by
    dsimp only [C]; ring
  rw [hgoal]
  refine hstep1.trans (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hδ.le))
  have hmid : C₀ * s⁻¹ * Iξ₁ ≤ C₀ * K₂ * Eζ0 + C₀ * K₂ * (((s⁻¹) ^ n * t + C_V) * ‖x‖ ^ 2) :=
    calc C₀ * s⁻¹ * Iξ₁ = C₀ * (s⁻¹ * Iξ₁) := by ring
      _ ≤ C₀ * (K₂ * (Eζ0 + ((s⁻¹) ^ n * t + C_V) * ‖x‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hmid0 hC₀.le
      _ = C₀ * K₂ * Eζ0 + C₀ * K₂ * (((s⁻¹) ^ n * t + C_V) * ‖x‖ ^ 2) := by ring
  have hEχ_nn := re_scaledOp_nonneg φ hφ s 0 hχ x
  have hEζ_nn := re_scaledOp_nonneg φ hφ s 0 hζ x
  have h1 : s * Eχ0 ≤ (1 + C₀ * K₂ + C₀) * (s * Eχ0) :=
    le_mul_of_one_le_left (mul_nonneg hs.le hEχ_nn) (by linarith [mul_nonneg hC₀.le hK₂.le])
  have h2 : C₀ * K₂ * Eζ0 ≤ (1 + C₀ * K₂ + C₀) * Eζ0 :=
    mul_le_mul_of_nonneg_right (by linarith) hEζ_nn
  have h3 : (C₀ * K₂ + C₀) * (((s⁻¹) ^ n * t + C_V) * ‖x‖ ^ 2) ≤
      (1 + C₀ * K₂ + C₀) * (((s⁻¹) ^ n * t + C_V) * ‖x‖ ^ 2) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  linarith

/-- Free integrated derivative bootstrap: specialization of
`bootstrap_integral_astlo_deriv_perturbed` to `IsDifferentialRMEFree` (`G = 0`, `C_V = 0`). -/
theorem bootstrap_integral_astlo_deriv_free {U : ℝ → ℝ → H →L[ℂ] H}
    (hU₀ : U 0 0 = 1) (hU_norm : ∀ r, ‖U r 0‖ ≤ 1)
    (hU_cont : ∀ z : H, Continuous (fun r : ℝ ↦ U r 0 z))
    {φ : H →ₗ.[ℂ] H} {hφ : IsSelfAdjoint φ} {n : ℕ} (hn : 1 ≤ n)
    {κ c : ℝ} (hc : κ < c) (hfree : IsDifferentialRMEFree U φ hφ n κ c)
    {χ : ℝ → ℝ} (hχ : IsAstloCutoff (c - κ) χ) :
    ∃ C > 0, ∃ (ξ : ℕ → ℝ → ℝ) (hξ : ∀ k, IsAstloCutoff (c - κ) (ξ k)),
      ∀ s > 0, ∀ t ≥ 0, ∀ x : H,
        ∫ r in (0 : ℝ)..t,
          (⟪x, LinearPMap.heisenbergEvol U r 0
            (astlo φ hφ c s r (deriv χ) (hχ.contDiff.continuous_deriv (by simp)).measurable
              hχ.exists_abs_deriv_le) x⟫_ℂ).re ≤
        C * (s * (⟪x, scaledOp φ hφ s 0 χ hχ.measurable hχ.exists_abs_le x⟫_ℂ).re +
          (∑ k ∈ Finset.Icc 2 n, (s⁻¹) ^ (k - 2) *
            (⟪x, scaledOp φ hφ s 0 (ξ k) (hξ k).measurable (hξ k).exists_abs_le x⟫_ℂ).re) +
          t * (s⁻¹) ^ n * ‖x‖ ^ 2) := by
  obtain ⟨C, hC, ξ, hξ, hbnd⟩ := bootstrap_integral_astlo_deriv_perturbed hU₀ hU_norm hU_cont hn
    hc le_rfl (fun _ ↦ le_rfl) (integrable_zero _ _ _) (by simp)
    (hfree.toIsDifferentialRME hU_norm) hχ
  exact ⟨C, hC, ξ, hξ, fun s hs t ht x ↦ (hbnd s hs t ht x).trans_eq (by ring)⟩

/-- Forward-time (`t ≥ 0`) perturbed ASTLO monotonicity estimate, tracking `n = 1 → ξ = 0` so the
intermediate cutoff term vanishes automatically at `n = 1`. -/
theorem thmME_nonneg {U : ℝ → ℝ → H →L[ℂ] H}
    (hU₀ : U 0 0 = 1) (hU_norm : ∀ r, ‖U r 0‖ ≤ 1)
    (hU_cont : ∀ z : H, Continuous (fun r : ℝ ↦ U r 0 z))
    {φ : H →ₗ.[ℂ] H} {hφ : IsSelfAdjoint φ} {n : ℕ} (hn : 1 ≤ n)
    {κ c C_V : ℝ} {G : ℝ → ℝ} (hc : κ < c) (hCV : 0 ≤ C_V)
    (hG_nn : ∀ r, 0 ≤ G r) (hG_int : Integrable G volume) (hG_le : ∫ r : ℝ, G r ≤ C_V)
    (hrme : IsDifferentialRME U φ hφ n κ c G) {χ : ℝ → ℝ} (hχ : IsAstloCutoff (c - κ) χ) :
    ∃ C > 0, ∃ (ξ : ℝ → ℝ) (hξ : IsAstloCutoff (c - κ) ξ),
      (n = 1 → ξ = 0) ∧ ∀ s > 0, ∀ t ≥ 0,
        LinearPMap.heisenbergEvol U t 0 (astlo φ hφ c s t χ hχ.measurable hχ.exists_abs_le) ≤
          scaledOp φ hφ s 0 χ hχ.measurable hχ.exists_abs_le +
            ((C * s⁻¹ : ℝ) : ℂ) • scaledOp φ hφ s 0 ξ hξ.measurable hξ.exists_abs_le +
            ((C * s⁻¹ * ((s⁻¹) ^ n * |t| + C_V) : ℝ) : ℂ) • (1 : H →L[ℂ] H) := by
  have hδ : 0 < c - κ := sub_pos.mpr hc
  obtain ⟨C₀, hC₀, ξ₁, hξ₁, hint₀⟩ :=
    hrme.integrated_bound hU₀ hU_cont hG_nn hG_int hG_le hχ
  obtain ⟨K₂, hK₂, ζ, hζ, hζ_zero, hall_s⟩ :=
    inv_s_mul_integral_astlo_deriv_le hU₀ hU_norm hU_cont hn hc hCV hG_nn hG_int hG_le hrme hξ₁
  set C : ℝ := C₀ * (K₂ + 1)
  refine ⟨C, by positivity, ζ, hζ, hζ_zero, fun s hs t ht ↦ ?_⟩
  refine le_of_isSelfAdjoint_re_inner_le
    (isSelfAdjoint_heisenbergEvol U t 0 (isSelfAdjoint_astlo φ hφ c s t χ _ _))
    (((isSelfAdjoint_scaledOp φ hφ s 0 χ _ _).add
      (isSelfAdjoint_real_smul (isSelfAdjoint_scaledOp φ hφ s 0 ζ _ _) _)).add
      (isSelfAdjoint_real_smul (_root_.IsSelfAdjoint.one _) _))
    fun x ↦ ?_
  rw [add_apply, add_apply, inner_add_right, inner_add_right, Complex.add_re, Complex.add_re,
    re_inner_real_smul, re_inner_real_smul, re_inner_one, abs_of_nonneg ht]
  have hχ'_int_nn : 0 ≤ (c - κ) * s⁻¹ * (∫ r in (0 : ℝ)..t,
      (⟪x, LinearPMap.heisenbergEvol U r 0
        (astlo φ hφ c s r (deriv χ)
          (hχ.contDiff.continuous_deriv (by simp)).measurable hχ.exists_abs_deriv_le) x⟫_ℂ).re) :=
    mul_nonneg (mul_nonneg hδ.le (inv_nonneg.mpr hs.le))
      (intervalIntegral.integral_nonneg ht fun r _ ↦
        (re_heisenbergEvol_astlo_deriv_bounds U hU_norm φ hφ c s r hχ
          (Classical.choose_spec hχ.exists_abs_deriv_le) x).1)
  have h0 := hint₀ s hs t ht x
  have hm0 := hall_s s hs t ht x
  set Iξ₁ : ℝ := ∫ r in (0 : ℝ)..t,
    (⟪x, LinearPMap.heisenbergEvol U r 0
      (astlo φ hφ c s r (deriv ξ₁)
        (hξ₁.contDiff.continuous_deriv (by simp)).measurable hξ₁.exists_abs_deriv_le) x⟫_ℂ).re
  set Eζ0 : ℝ := (⟪x, scaledOp φ hφ s 0 ζ hζ.measurable hζ.exists_abs_le x⟫_ℂ).re
  have hbase : (⟪x, LinearPMap.heisenbergEvol U t 0
        (astlo φ hφ c s t χ hχ.measurable hχ.exists_abs_le) x⟫_ℂ).re ≤
      (⟪x, scaledOp φ hφ s 0 χ hχ.measurable hχ.exists_abs_le x⟫_ℂ).re +
        C₀ * s⁻¹ * (s⁻¹ * Iξ₁) + C₀ * s⁻¹ * ((s⁻¹) ^ n * t + C_V) * ‖x‖ ^ 2 := by
    have hsq : C₀ * (s⁻¹) ^ 2 * Iξ₁ = C₀ * s⁻¹ * (s⁻¹ * Iξ₁) := by ring
    linarith
  have hmid : C₀ * s⁻¹ * (s⁻¹ * Iξ₁) ≤
      C₀ * s⁻¹ * K₂ * Eζ0 + C₀ * s⁻¹ * K₂ * (((s⁻¹) ^ n * t + C_V) * ‖x‖ ^ 2) :=
    (mul_le_mul_of_nonneg_left hm0 (mul_nonneg hC₀.le (inv_nonneg.mpr hs.le))).trans_eq (by ring)
  have hEζ_nn : 0 ≤ Eζ0 := re_scaledOp_nonneg φ hφ s 0 hζ x
  have h1 : C₀ * s⁻¹ * K₂ * Eζ0 ≤ C * s⁻¹ * Eζ0 :=
    mul_le_mul_of_nonneg_right
      (by dsimp only [C]; linarith [mul_nonneg hC₀.le (inv_nonneg.mpr hs.le)]) hEζ_nn
  have h2 : C₀ * s⁻¹ * K₂ * (((s⁻¹) ^ n * t + C_V) * ‖x‖ ^ 2) +
        C₀ * s⁻¹ * ((s⁻¹) ^ n * t + C_V) * ‖x‖ ^ 2 =
      C * s⁻¹ * ((s⁻¹) ^ n * t + C_V) * ‖x‖ ^ 2 := by dsimp only [C]; ring
  linarith

/-- Forward-time (`t ≥ 0`) free ASTLO monotonicity estimate, with unit prefactor `s⁻¹` on
`A_s(0, ξ)` and `n = 1 → ξ = 0`. -/
theorem thmME_prime_nonneg {U : ℝ → ℝ → H →L[ℂ] H}
    (hU₀ : U 0 0 = 1) (hU_norm : ∀ r, ‖U r 0‖ ≤ 1)
    (hU_cont : ∀ z : H, Continuous (fun r : ℝ ↦ U r 0 z))
    {φ : H →ₗ.[ℂ] H} {hφ : IsSelfAdjoint φ} {n : ℕ} (hn : 1 ≤ n)
    {κ c : ℝ} (hc : κ < c) (hfree : IsDifferentialRMEFree U φ hφ n κ c)
    {χ : ℝ → ℝ} (hχ : IsAstloCutoff (c - κ) χ) :
    ∃ C > 0, ∃ (ξ : ℝ → ℝ) (hξ : IsAstloCutoff (c - κ) ξ),
      (n = 1 → ξ = 0) ∧ ∀ s > 0, ∀ t ≥ 0,
        LinearPMap.heisenbergEvol U t 0 (astlo φ hφ c s t χ hχ.measurable hχ.exists_abs_le) ≤
          scaledOp φ hφ s 0 χ hχ.measurable hχ.exists_abs_le +
            ((s⁻¹ : ℝ) : ℂ) • scaledOp φ hφ s 0 ξ hξ.measurable hξ.exists_abs_le +
            ((C * |t| * (s⁻¹) ^ (n + 1) : ℝ) : ℂ) • (1 : H →L[ℂ] H) := by
  obtain ⟨C, hC, ξ₀, hξ₀, h1_zero, hme⟩ := thmME_nonneg hU₀ hU_norm hU_cont hn hc le_rfl
    (fun _ ↦ le_rfl) (integrable_zero _ _ _) (by simp) (hfree.toIsDifferentialRME hU_norm) hχ
  let ξ : ℝ → ℝ := fun x ↦ C * ξ₀ x
  have hξ : IsAstloCutoff (c - κ) ξ := hξ₀.const_mul hC.le
  refine ⟨C, hC, ξ, hξ, fun hn1 ↦ by ext x; simp [ξ, h1_zero hn1], fun s hs t ht ↦ ?_⟩
  refine (hme s hs t ht).trans_eq ?_
  have hsc : ((s⁻¹ : ℝ) : ℂ) • scaledOp φ hφ s 0 ξ hξ.measurable hξ.exists_abs_le =
      ((C * s⁻¹ : ℝ) : ℂ) • scaledOp φ hφ s 0 ξ₀ hξ₀.measurable hξ₀.exists_abs_le := by
    rw [scaledOp_const_mul φ hφ s 0 C hξ₀.measurable hξ₀.exists_abs_le hξ.exists_abs_le,
      smul_smul, ← Complex.ofReal_mul, mul_comm]
  have hrem : C * s⁻¹ * ((s⁻¹) ^ n * |t| + 0) = C * |t| * (s⁻¹) ^ (n + 1) := by
    rw [add_zero, pow_succ']; ring
  rw [hsc, hrem]

/-- At `n = 1`, the `A_s(0, ξ)` term in `thmME_prime_nonneg` drops out completely. -/
theorem thmME_prime_one_nonneg {U : ℝ → ℝ → H →L[ℂ] H}
    (hU₀ : U 0 0 = 1) (hU_norm : ∀ r, ‖U r 0‖ ≤ 1)
    (hU_cont : ∀ z : H, Continuous (fun r : ℝ ↦ U r 0 z))
    {φ : H →ₗ.[ℂ] H} {hφ : IsSelfAdjoint φ} {κ c : ℝ} (hc : κ < c)
    (hfree : IsDifferentialRMEFree U φ hφ 1 κ c) {χ : ℝ → ℝ} (hχ : IsAstloCutoff (c - κ) χ) :
    ∃ C > 0, ∀ s > 0, ∀ t ≥ 0,
      LinearPMap.heisenbergEvol U t 0 (astlo φ hφ c s t χ hχ.measurable hχ.exists_abs_le) ≤
        scaledOp φ hφ s 0 χ hχ.measurable hχ.exists_abs_le +
          ((C * |t| * (s⁻¹) ^ 2 : ℝ) : ℂ) • (1 : H →L[ℂ] H) := by
  obtain ⟨C, hC, ξ, hξ, hξ0, hme⟩ := thmME_prime_nonneg hU₀ hU_norm hU_cont le_rfl hc hfree hχ
  refine ⟨C, hC, fun s hs t ht ↦ (hme s hs t ht).trans_eq ?_⟩
  have hz : ξ = 0 := hξ0 rfl
  subst hz; rw [scaledOp_zero, smul_zero, add_zero]

omit [CompleteSpace H] in
private lemma real_smul_le_real_smul_of_nonneg {P : H →L[ℂ] H} (hP : 0 ≤ P)
    {a b : ℝ} (hab : a ≤ b) : (a : ℂ) • P ≤ (b : ℂ) • P := by
  have h := smul_le_smul_of_nonneg_left hP (sub_nonneg.mpr hab)
  rw [smul_zero, Complex.ofReal_sub, sub_smul, sub_nonneg] at h; exact h

/-- Two-sided (`t ∈ ℝ`) perturbed ASTLO monotonicity estimate combining forward and time-reversed
evolutions. -/
theorem thmME {U U_rev : ℝ → ℝ → H →L[ℂ] H}
    (hU₀ : U 0 0 = 1) (hU_norm : ∀ r, ‖U r 0‖ ≤ 1)
    (hU_cont : ∀ z : H, Continuous (fun r : ℝ ↦ U r 0 z))
    (hUr₀ : U_rev 0 0 = 1) (hUr_norm : ∀ r, ‖U_rev r 0‖ ≤ 1)
    (hUr_cont : ∀ z : H, Continuous (fun r : ℝ ↦ U_rev r 0 z))
    (hrev : ∀ t : ℝ, ∀ A : H →L[ℂ] H,
      LinearPMap.heisenbergEvol U t 0 A = LinearPMap.heisenbergEvol U_rev (-t) 0 A)
    {φ : H →ₗ.[ℂ] H} {hφ : IsSelfAdjoint φ} {n : ℕ} (hn : 1 ≤ n)
    {κ c C_V : ℝ} {G : ℝ → ℝ} (hc : κ < c) (hCV : 0 ≤ C_V)
    (hG_nn : ∀ r, 0 ≤ G r) (hG_int : Integrable G volume) (hG_le : ∫ r : ℝ, G r ≤ C_V)
    (hrme_pos : IsDifferentialRME U φ hφ n κ c G)
    (hrme_neg : IsDifferentialRME U_rev φ hφ n κ c (fun r ↦ G (-r)))
    {χ : ℝ → ℝ} (hχ : IsAstloCutoff (c - κ) χ) :
    ∃ C > 0, ∃ (ξ : ℝ → ℝ) (hξ : IsAstloCutoff (c - κ) ξ),
      (n = 1 → ξ = 0) ∧ ∀ s > 0, ∀ t : ℝ,
        LinearPMap.heisenbergEvol U t 0 (astlo φ hφ c s t χ hχ.measurable hχ.exists_abs_le) ≤
          scaledOp φ hφ s 0 χ hχ.measurable hχ.exists_abs_le +
            ((C * s⁻¹ : ℝ) : ℂ) • scaledOp φ hφ s 0 ξ hξ.measurable hξ.exists_abs_le +
            ((C * s⁻¹ * ((s⁻¹) ^ n * |t| + C_V) : ℝ) : ℂ) • (1 : H →L[ℂ] H) := by
  have hGr_int : Integrable (fun r ↦ G (-r)) volume := hG_int.comp_neg
  have hGr_le : ∫ r : ℝ, G (-r) ≤ C_V := by rwa [integral_neg_eq_self]
  obtain ⟨C_p, hC_p, ξ_p, hξ_p, h1_p, hpos⟩ :=
    thmME_nonneg hU₀ hU_norm hU_cont hn hc hCV hG_nn hG_int hG_le hrme_pos hχ
  obtain ⟨C_m, hC_m, ξ_m, hξ_m, h1_m, hneg⟩ :=
    thmME_nonneg hUr₀ hUr_norm hUr_cont hn hc hCV (fun r ↦ hG_nn (-r)) hGr_int hGr_le hrme_neg hχ
  set C : ℝ := max C_p C_m
  have hC : 0 < C := lt_of_lt_of_le hC_p (le_max_left _ _)
  have hone_nn : (0 : H →L[ℂ] H) ≤ 1 :=
    ContinuousLinearMap.nonneg_iff_isPositive.mpr ContinuousLinearMap.isPositive_one
  obtain ⟨ξ_comb, hξ_comb, hcomb_le, -⟩ := exists_isAstloCutoff_ge_linear_comb hξ_p hξ_m 1
  let ξ : ℝ → ℝ := if n = 1 then 0 else ξ_comb
  have hξ : IsAstloCutoff (c - κ) ξ := by
    dsimp only [ξ]; split_ifs; exacts [isAstloCutoff_zero (c - κ), hξ_comb]
  have hξ_p_le : ∀ x, ξ_p x ≤ ξ x := fun x ↦ by
    dsimp only [ξ]; split_ifs with hn1
    · rw [h1_p hn1]
    · linarith [hcomb_le x, hξ_m.nonneg x]
  have hξ_m_le : ∀ x, ξ_m x ≤ ξ x := fun x ↦ by
    dsimp only [ξ]; split_ifs with hn1
    · rw [h1_m hn1]
    · linarith [hcomb_le x, hξ_p.nonneg x]
  have hmono_rhs {C₀ : ℝ} {ξ₀ : ℝ → ℝ} (hC₀_nn : 0 ≤ C₀) (hC₀ : C₀ ≤ C)
      (hξ₀ : IsAstloCutoff (c - κ) ξ₀) (hξ₀_le : ∀ x, ξ₀ x ≤ ξ x)
      {s : ℝ} (hs : 0 < s) (t : ℝ) :
      scaledOp φ hφ s 0 χ hχ.measurable hχ.exists_abs_le +
          ((C₀ * s⁻¹ : ℝ) : ℂ) • scaledOp φ hφ s 0 ξ₀ hξ₀.measurable hξ₀.exists_abs_le +
          ((C₀ * s⁻¹ * ((s⁻¹) ^ n * |t| + C_V) : ℝ) : ℂ) • (1 : H →L[ℂ] H) ≤
        scaledOp φ hφ s 0 χ hχ.measurable hχ.exists_abs_le +
          ((C * s⁻¹ : ℝ) : ℂ) • scaledOp φ hφ s 0 ξ hξ.measurable hξ.exists_abs_le +
          ((C * s⁻¹ * ((s⁻¹) ^ n * |t| + C_V) : ℝ) : ℂ) • (1 : H →L[ℂ] H) := by
    have hξ_nn : 0 ≤ scaledOp φ hφ s 0 ξ hξ.measurable hξ.exists_abs_le :=
      scaledOp_nonneg φ hφ s 0 _ _ hξ.nonneg
    have h1 := (smul_le_smul_of_nonneg_left
      (scaledOp_mono φ hφ s 0 hξ₀.measurable hξ₀.exists_abs_le hξ.measurable hξ.exists_abs_le
        hξ₀_le) (by positivity)).trans
      (real_smul_le_real_smul_of_nonneg hξ_nn
        (mul_le_mul_of_nonneg_right hC₀ (inv_nonneg.mpr hs.le)))
    exact add_le_add (add_le_add le_rfl h1)
      (real_smul_le_real_smul_of_nonneg hone_nn (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hC₀ (inv_nonneg.mpr hs.le)) (by positivity)))
  refine ⟨C, hC, ξ, hξ, fun hn1 ↦ by dsimp only [ξ]; split_ifs; rfl, fun s hs t ↦ ?_⟩
  rcases le_total 0 t with ht | ht
  · exact (hpos s hs t ht).trans (hmono_rhs hC_p.le (le_max_left _ _) hξ_p hξ_p_le hs t)
  · rw [hrev t, ← astlo_neg_time φ hφ c s t χ hχ.measurable hχ.exists_abs_le]
    refine (hneg s hs (-t) (neg_nonneg.mpr ht)).trans ?_
    rw [abs_neg]
    exact hmono_rhs hC_m.le (le_max_right _ _) hξ_m hξ_m_le hs t

/-- Two-sided (`t ∈ ℝ`) free ASTLO monotonicity estimate, with unit prefactor `s⁻¹` on `A_s(0, ξ)`
and `n = 1 → ξ = 0`. -/
theorem thmME_prime {U U_rev : ℝ → ℝ → H →L[ℂ] H}
    (hU₀ : U 0 0 = 1) (hU_norm : ∀ r, ‖U r 0‖ ≤ 1)
    (hU_cont : ∀ z : H, Continuous (fun r : ℝ ↦ U r 0 z))
    (hUr₀ : U_rev 0 0 = 1) (hUr_norm : ∀ r, ‖U_rev r 0‖ ≤ 1)
    (hUr_cont : ∀ z : H, Continuous (fun r : ℝ ↦ U_rev r 0 z))
    (hrev : ∀ t : ℝ, ∀ A : H →L[ℂ] H,
      LinearPMap.heisenbergEvol U t 0 A = LinearPMap.heisenbergEvol U_rev (-t) 0 A)
    {φ : H →ₗ.[ℂ] H} {hφ : IsSelfAdjoint φ} {n : ℕ} (hn : 1 ≤ n) {κ c : ℝ} (hc : κ < c)
    (hfree_pos : IsDifferentialRMEFree U φ hφ n κ c)
    (hfree_neg : IsDifferentialRMEFree U_rev φ hφ n κ c)
    {χ : ℝ → ℝ} (hχ : IsAstloCutoff (c - κ) χ) :
    ∃ C > 0, ∃ (ξ : ℝ → ℝ) (hξ : IsAstloCutoff (c - κ) ξ),
      (n = 1 → ξ = 0) ∧ ∀ s > 0, ∀ t : ℝ,
        LinearPMap.heisenbergEvol U t 0 (astlo φ hφ c s t χ hχ.measurable hχ.exists_abs_le) ≤
          scaledOp φ hφ s 0 χ hχ.measurable hχ.exists_abs_le +
            ((s⁻¹ : ℝ) : ℂ) • scaledOp φ hφ s 0 ξ hξ.measurable hξ.exists_abs_le +
            ((C * |t| * (s⁻¹) ^ (n + 1) : ℝ) : ℂ) • (1 : H →L[ℂ] H) := by
  obtain ⟨C, hC, ξ₀, hξ₀, h1_zero, hme⟩ := thmME hU₀ hU_norm hU_cont hUr₀ hUr_norm hUr_cont hrev
    hn hc le_rfl (fun _ ↦ le_rfl) (integrable_zero _ _ _) (by simp)
    (hfree_pos.toIsDifferentialRME hU_norm) (hfree_neg.toIsDifferentialRME hUr_norm) hχ
  let ξ : ℝ → ℝ := fun x ↦ C * ξ₀ x
  have hξ : IsAstloCutoff (c - κ) ξ := hξ₀.const_mul hC.le
  refine ⟨C, hC, ξ, hξ, fun hn1 ↦ by ext x; simp [ξ, h1_zero hn1], fun s hs t ↦ ?_⟩
  refine (hme s hs t).trans_eq ?_
  have hsc : ((s⁻¹ : ℝ) : ℂ) • scaledOp φ hφ s 0 ξ hξ.measurable hξ.exists_abs_le =
      ((C * s⁻¹ : ℝ) : ℂ) • scaledOp φ hφ s 0 ξ₀ hξ₀.measurable hξ₀.exists_abs_le := by
    rw [scaledOp_const_mul φ hφ s 0 C hξ₀.measurable hξ₀.exists_abs_le hξ.exists_abs_le,
      smul_smul, ← Complex.ofReal_mul, mul_comm]
  have hrem : C * s⁻¹ * ((s⁻¹) ^ n * |t| + 0) = C * |t| * (s⁻¹) ^ (n + 1) := by
    rw [add_zero, pow_succ']; ring
  rw [hsc, hrem]

/-- At `n = 1`, the `A_s(0, ξ)` term in `thmME_prime` drops out for all `t ∈ ℝ`. -/
theorem thmME_prime_one {U U_rev : ℝ → ℝ → H →L[ℂ] H}
    (hU₀ : U 0 0 = 1) (hU_norm : ∀ r, ‖U r 0‖ ≤ 1)
    (hU_cont : ∀ z : H, Continuous (fun r : ℝ ↦ U r 0 z))
    (hUr₀ : U_rev 0 0 = 1) (hUr_norm : ∀ r, ‖U_rev r 0‖ ≤ 1)
    (hUr_cont : ∀ z : H, Continuous (fun r : ℝ ↦ U_rev r 0 z))
    (hrev : ∀ t : ℝ, ∀ A : H →L[ℂ] H,
      LinearPMap.heisenbergEvol U t 0 A = LinearPMap.heisenbergEvol U_rev (-t) 0 A)
    {φ : H →ₗ.[ℂ] H} {hφ : IsSelfAdjoint φ} {κ c : ℝ} (hc : κ < c)
    (hfree_pos : IsDifferentialRMEFree U φ hφ 1 κ c)
    (hfree_neg : IsDifferentialRMEFree U_rev φ hφ 1 κ c)
    {χ : ℝ → ℝ} (hχ : IsAstloCutoff (c - κ) χ) :
    ∃ C > 0, ∀ s > 0, ∀ t : ℝ,
      LinearPMap.heisenbergEvol U t 0 (astlo φ hφ c s t χ hχ.measurable hχ.exists_abs_le) ≤
        scaledOp φ hφ s 0 χ hχ.measurable hχ.exists_abs_le +
          ((C * |t| * (s⁻¹) ^ 2 : ℝ) : ℂ) • (1 : H →L[ℂ] H) := by
  obtain ⟨C, hC, ξ, hξ, hξ0, hme⟩ := thmME_prime hU₀ hU_norm hU_cont hUr₀ hUr_norm hUr_cont hrev
    le_rfl hc hfree_pos hfree_neg hχ
  refine ⟨C, hC, fun s hs t ↦ (hme s hs t).trans_eq ?_⟩
  have hz : ξ = 0 := hξ0 rfl
  subst hz; rw [scaledOp_zero, smul_zero, add_zero]

/-- Direct specialization of `thmME` to `interactionTimeDepPropagator H₀ hH₀ V hVs hVb`,
discharging propagator unitarity, strong continuity, and time reversal automatically via
`heisenbergEvol_neg_time`. -/
theorem thmME_interaction (H₀ : H →ₗ.[ℂ] H) (hH₀ : IsSelfAdjoint H₀)
    {V : ℝ → H →L[ℂ] H} (hVs : ∀ z : H, Continuous (fun τ : ℝ ↦ V τ z))
    (hVb : ∀ a b : ℝ, ∃ M : ℝ, ∀ τ ∈ uIcc a b, ‖V τ‖ ≤ M)
    (hV_sa : ∀ τ, _root_.IsSelfAdjoint (V τ))
    {φ : H →ₗ.[ℂ] H} {hφ : IsSelfAdjoint φ} {n : ℕ} (hn : 1 ≤ n)
    {κ C_V : ℝ} {G : ℝ → ℝ} (hCV : 0 ≤ C_V)
    (hG_nn : ∀ r, 0 ≤ G r) (hG_int : Integrable G volume) (hG_le : ∫ r : ℝ, G r ≤ C_V)
    (hrme_pos : ∀ c > κ, IsDifferentialRME
      (LinearPMap.interactionTimeDepPropagator H₀ hH₀ V hVs hVb) φ hφ n κ c G)
    (hrme_neg : ∀ c > κ, IsDifferentialRME
      (LinearPMap.interactionTimeDepPropagator (-H₀) (isSelfAdjoint_neg hH₀) (fun r ↦ -V (-r))
        (stronglyContinuous_timeRev hVs) (locallyNormBounded_timeRev hVb))
      φ hφ n κ c (fun r ↦ G (-r))) :
    IsMonotonicityEstimate (LinearPMap.interactionTimeDepPropagator H₀ hH₀ V hVs hVb)
      φ hφ n κ C_V := by
  intro c hc χ hχ
  obtain ⟨C, hC, ξ, hξ, -, hme⟩ := thmME
    (LinearPMap.interactionTimeDepPropagator_self H₀ hH₀ V hVs hVb 0)
    (fun r ↦ LinearPMap.norm_interactionTimeDepPropagator_le_one H₀ hH₀ hVs hVb hV_sa r 0)
    (fun z ↦ (LinearPMap.continuous_interactionTimeDepPropagator_apply H₀ hH₀ hVs hVb z).comp
      (continuous_id.prodMk continuous_const))
    (LinearPMap.interactionTimeDepPropagator_self (-H₀) (isSelfAdjoint_neg hH₀) (fun r ↦ -V (-r))
      (stronglyContinuous_timeRev hVs) (locallyNormBounded_timeRev hVb) 0)
    (fun r ↦ LinearPMap.norm_interactionTimeDepPropagator_le_one (-H₀) (isSelfAdjoint_neg hH₀)
      (stronglyContinuous_timeRev hVs) (locallyNormBounded_timeRev hVb)
      (isSelfAdjoint_timeRev hV_sa) r 0)
    (fun z ↦ (LinearPMap.continuous_interactionTimeDepPropagator_apply (-H₀)
      (isSelfAdjoint_neg hH₀) (stronglyContinuous_timeRev hVs)
      (locallyNormBounded_timeRev hVb) z).comp (continuous_id.prodMk continuous_const))
    (heisenbergEvol_neg_time H₀ hH₀ V hVs hVb)
    hn hc hCV hG_nn hG_int hG_le (hrme_pos c hc) (hrme_neg c hc) hχ
  exact ⟨C, hC, ξ, hξ, hme⟩

/-- Direct specialization of `thmME_prime` to the free propagator
`fun t s ↦ freePropagator H₀ hH₀ (t - s)`. -/
theorem thmME_prime_free (H₀ : H →ₗ.[ℂ] H) (hH₀ : IsSelfAdjoint H₀)
    {φ : H →ₗ.[ℂ] H} {hφ : IsSelfAdjoint φ} {n : ℕ} (hn : 1 ≤ n) {κ c : ℝ} (hc : κ < c)
    (hfree_pos : IsDifferentialRMEFree
      (fun t s ↦ LinearPMap.freePropagator H₀ hH₀ (t - s)) φ hφ n κ c)
    (hfree_neg : IsDifferentialRMEFree
      (fun t s ↦ LinearPMap.freePropagator (-H₀) (isSelfAdjoint_neg hH₀) (t - s)) φ hφ n κ c)
    {χ : ℝ → ℝ} (hχ : IsAstloCutoff (c - κ) χ) :
    ∃ C > 0, ∃ (ξ : ℝ → ℝ) (hξ : IsAstloCutoff (c - κ) ξ),
      (n = 1 → ξ = 0) ∧ ∀ s > 0, ∀ t : ℝ,
        LinearPMap.heisenbergEvol (fun τ σ ↦ LinearPMap.freePropagator H₀ hH₀ (τ - σ)) t 0
            (astlo φ hφ c s t χ hχ.measurable hχ.exists_abs_le) ≤
          scaledOp φ hφ s 0 χ hχ.measurable hχ.exists_abs_le +
            ((s⁻¹ : ℝ) : ℂ) • scaledOp φ hφ s 0 ξ hξ.measurable hξ.exists_abs_le +
            ((C * |t| * (s⁻¹) ^ (n + 1) : ℝ) : ℂ) • (1 : H →L[ℂ] H) := by
  refine thmME_prime
    (U := fun τ σ ↦ LinearPMap.freePropagator H₀ hH₀ (τ - σ))
    (U_rev := fun τ σ ↦ LinearPMap.freePropagator (-H₀) (isSelfAdjoint_neg hH₀) (τ - σ))
    (by simp) (fun r ↦ LinearPMap.norm_freePropagator_le_one H₀ hH₀ _)
    (fun z ↦ (LinearPMap.continuous_freePropagator_apply H₀ hH₀ z).comp
      (continuous_id.sub continuous_const))
    (by simp) (fun r ↦ LinearPMap.norm_freePropagator_le_one (-H₀) (isSelfAdjoint_neg hH₀) _)
    (fun z ↦ (LinearPMap.continuous_freePropagator_apply (-H₀) (isSelfAdjoint_neg hH₀) z).comp
      (continuous_id.sub continuous_const))
    (fun t A ↦ by
      rw [LinearPMap.heisenbergEvol_def, LinearPMap.heisenbergEvol_def, sub_zero, sub_zero,
        freePropagator_neg_op, neg_neg])
    hn hc hfree_pos hfree_neg hχ

/-- Schrödinger-picture state-expectation envelope for `C_V = 0` and `0 < |t| ≤ s`. -/
theorem meState {U : ℝ → ℝ → H →L[ℂ] H} {φ : H →ₗ.[ℂ] H} {hφ : IsSelfAdjoint φ}
    {n : ℕ} {κ c : ℝ} (hme : IsMonotonicityEstimate U φ hφ n κ 0) (hc : κ < c)
    {χ : ℝ → ℝ} (hχ : IsAstloCutoff (c - κ) χ) :
    ∃ C > 0, ∃ (ξ : ℝ → ℝ) (hξ : IsAstloCutoff (c - κ) ξ),
      ∀ {s t : ℝ}, t ≠ 0 → |t| ≤ s → ∀ ψ₀ : H,
        (⟪U t 0 ψ₀, astlo φ hφ c s t χ hχ.measurable hχ.exists_abs_le (U t 0 ψ₀)⟫_ℂ).re ≤
          (⟪ψ₀, scaledOp φ hφ s 0 χ hχ.measurable hχ.exists_abs_le ψ₀⟫_ℂ).re +
            C * |t|⁻¹ * (⟪ψ₀, scaledOp φ hφ s 0 ξ hξ.measurable hξ.exists_abs_le ψ₀⟫_ℂ).re +
            C * (|t|⁻¹) ^ n * ‖ψ₀‖ ^ 2 := by
  obtain ⟨C, hC, ξ, hξ, h_est⟩ := hme c hc χ hχ
  refine ⟨C, hC, ξ, hξ, fun {s t} ht hts ψ₀ ↦ ?_⟩
  have ht_pos : 0 < |t| := abs_pos.mpr ht
  have hs_pos : 0 < s := ht_pos.trans_le hts
  have hsinv_le : s⁻¹ ≤ |t|⁻¹ := inv_anti₀ ht_pos hts
  have hdual : (⟪U t 0 ψ₀, astlo φ hφ c s t χ hχ.measurable hχ.exists_abs_le (U t 0 ψ₀)⟫_ℂ).re =
      (⟪ψ₀, LinearPMap.heisenbergEvol U t 0
        (astlo φ hφ c s t χ hχ.measurable hχ.exists_abs_le) ψ₀⟫_ℂ).re := by
    rw [LinearPMap.heisenbergEvol_apply, ContinuousLinearMap.adjoint_inner_right]
  have hre := re_inner_le_of_le (h_est s hs_pos t) ψ₀
  rw [add_apply, add_apply, inner_add_right, inner_add_right, Complex.add_re, Complex.add_re,
    re_inner_real_smul, re_inner_real_smul, re_inner_one, add_zero] at hre
  have hEξ_nn := re_scaledOp_nonneg φ hφ s 0 hξ ψ₀
  have h1 : C * s⁻¹ * (⟪ψ₀, scaledOp φ hφ s 0 ξ hξ.measurable hξ.exists_abs_le ψ₀⟫_ℂ).re ≤
      C * |t|⁻¹ * (⟪ψ₀, scaledOp φ hφ s 0 ξ hξ.measurable hξ.exists_abs_le ψ₀⟫_ℂ).re :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsinv_le hC.le) hEξ_nn
  have hpow : s⁻¹ * ((s⁻¹) ^ n * |t|) ≤ (|t|⁻¹) ^ n := by
    calc s⁻¹ * ((s⁻¹) ^ n * |t|)
        = |t| * (s⁻¹) ^ (n + 1) := by rw [pow_succ']; ring
      _ ≤ |t| * (|t|⁻¹) ^ (n + 1) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_nonneg.mpr hs_pos.le) hsinv_le _)
            ht_pos.le
      _ = (|t| * |t|⁻¹) * (|t|⁻¹) ^ n := by rw [pow_succ']; ring
      _ = (|t|⁻¹) ^ n := by rw [mul_inv_cancel₀ ht_pos.ne', one_mul]
  have h2 : C * (s⁻¹ * ((s⁻¹) ^ n * |t|)) * ‖ψ₀‖ ^ 2 ≤ C * (|t|⁻¹) ^ n * ‖ψ₀‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hC.le) (sq_nonneg _)
  rw [hdual]; linarith

end MonotonicityBootstrap

/-! ### 4. Spectral Localization Propagation Estimates -/

section SpectralLocalizationPropagation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Master height-function spectral projection propagation bound deduced from
`IsMonotonicityEstimate` and geometric spectral comparison at slope `c' > κ`. -/
theorem spectralUpperProj_evol_le_of_monoEst {U : ℝ → ℝ → H →L[ℂ] H}
    {φ : H →ₗ.[ℂ] H} {hφ : IsSelfAdjoint φ} {n : ℕ} {κ C_V c' : ℝ}
    (hCV : 0 ≤ C_V) (hme : IsMonotonicityEstimate U φ hφ n κ C_V) (hc' : κ < c') :
    ∃ C > 0, ∀ (f : ℝ → ℝ) (t : ℝ), c' * |t| < f t →
      LinearPMap.heisenbergEvol U t 0 (spectralUpperProj φ hφ (f t)) ≤
        spectralUpperProj φ hφ 0 +
          ((C * (f t - c' * |t|)⁻¹ : ℝ) : ℂ) •
            (spectralUpperProj φ hφ 0 + (C_V : ℂ) • (1 : H →L[ℂ] H)) +
          ((C * |t| * ((f t - c' * |t|)⁻¹) ^ (n + 1) : ℝ) : ℂ) • (1 : H →L[ℂ] H) := by
  set δ : ℝ := c' - κ
  have hδ : 0 < δ := sub_pos.mpr hc'
  let χ : ℝ → ℝ := stdAstloCutoff δ
  have hχ : IsAstloCutoff δ χ := isAstloCutoff_stdAstloCutoff hδ
  have hχ_ne : ∃ x, χ x ≠ 0 := stdAstloCutoff_ne_zero hδ
  obtain ⟨C₁, hC₁, ξ, hξ, h_est⟩ := hme c' hc' χ hχ
  set Mχ : ℝ := sSup (Set.range χ)
  have hMχ_pos : 0 < Mχ := (stdAstloCutoff_pos_at_delta hδ).trans_le
    (le_csSup ⟨max (χ δ) 0, by rintro _ ⟨x, rfl⟩; exact hχ.le_at_delta x⟩ ⟨δ, rfl⟩)
  set Mξ : ℝ := max (ξ δ) 0
  have hMξ_nn : 0 ≤ Mξ := le_max_right _ _
  set C : ℝ := max (Mχ⁻¹ * C₁ * (Mξ + 1) * δ) (Mχ⁻¹ * C₁ * δ ^ (n + 1))
  refine ⟨C, lt_of_lt_of_le (by positivity) (le_max_left _ _), fun f t hft ↦ ?_⟩
  set Δ : ℝ := f t - c' * |t|
  have hΔ : 0 < Δ := sub_pos.mpr hft
  set s : ℝ := δ⁻¹ * Δ
  have hs : 0 < s := mul_pos (inv_pos.mpr hδ) hΔ
  have hs_inv : s⁻¹ = δ * Δ⁻¹ := by dsimp only [s]; rw [mul_inv, inv_inv]
  obtain ⟨hgeo0, hgeot⟩ := hχ.propGeo hχ_ne φ hφ hδ hft
  have hξ_proj : scaledOp φ hφ s 0 ξ hξ.measurable hξ.exists_abs_le ≤
      (Mξ : ℂ) • spectralUpperProj φ hφ 0 :=
    scaledOp_zero_le_smul_spectralUpperProj φ hφ hs hξ.measurable hξ.exists_abs_le
      ((subset_tsupport ξ).trans hξ.tsupport_subset) hMξ_nn hξ.le_at_delta
  have hevol_le : LinearPMap.heisenbergEvol U t 0 (spectralUpperProj φ hφ (f t)) ≤
      ((Mχ⁻¹ : ℝ) : ℂ) • LinearPMap.heisenbergEvol U t 0
        (astlo φ hφ c' s t χ hχ.measurable hχ.exists_abs_le) := by
    refine (LinearPMap.heisenbergEvol_mono U t 0 hgeot).trans_eq ?_
    ext z; simp [LinearPMap.heisenbergEvol_apply, Mχ, s, Δ]
  have hscaled_me := smul_le_smul_of_nonneg_left (h_est s hs t) (inv_nonneg.mpr hMχ_pos.le)
  rw [smul_add, smul_add, smul_smul, smul_smul, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    at hscaled_me
  have hterm1 : ((Mχ⁻¹ * (C₁ * s⁻¹) : ℝ) : ℂ) •
      scaledOp φ hφ s 0 ξ hξ.measurable hξ.exists_abs_le ≤
      ((C * Δ⁻¹ : ℝ) : ℂ) • spectralUpperProj φ hφ 0 := by
    have h1 := smul_le_smul_of_nonneg_left hξ_proj (show 0 ≤ Mχ⁻¹ * (C₁ * s⁻¹) by positivity)
    rw [smul_smul, ← Complex.ofReal_mul] at h1
    refine h1.trans (real_smul_le_real_smul_of_nonneg (spectralUpperProj_nonneg φ hφ 0) ?_)
    have hleC : Mχ⁻¹ * C₁ * Mξ * δ ≤ C :=
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hδ.le).trans (le_max_left _ _)
    rw [hs_inv]
    calc Mχ⁻¹ * (C₁ * (δ * Δ⁻¹)) * Mξ = (Mχ⁻¹ * C₁ * Mξ * δ) * Δ⁻¹ := by ring
      _ ≤ C * Δ⁻¹ := mul_le_mul_of_nonneg_right hleC (inv_nonneg.mpr hΔ.le)
  have hterm2 : ((Mχ⁻¹ * (C₁ * s⁻¹ * ((s⁻¹) ^ n * |t| + C_V)) : ℝ) : ℂ) • (1 : H →L[ℂ] H) ≤
      ((C * Δ⁻¹ * C_V + C * |t| * (Δ⁻¹) ^ (n + 1) : ℝ) : ℂ) • (1 : H →L[ℂ] H) := by
    refine real_smul_le_real_smul_of_nonneg
      (ContinuousLinearMap.nonneg_iff_isPositive.mpr ContinuousLinearMap.isPositive_one) ?_
    have hleC1 : Mχ⁻¹ * C₁ * δ ≤ C :=
      (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right (by positivity) (by linarith)) hδ.le).trans (le_max_left _ _)
    have hleC2 : Mχ⁻¹ * C₁ * δ ^ (n + 1) ≤ C := le_max_right _ _
    rw [hs_inv]
    have hsplit : Mχ⁻¹ * (C₁ * (δ * Δ⁻¹) * ((δ * Δ⁻¹) ^ n * |t| + C_V)) =
        (Mχ⁻¹ * C₁ * δ) * Δ⁻¹ * C_V + (Mχ⁻¹ * C₁ * δ ^ (n + 1)) * |t| * (Δ⁻¹) ^ (n + 1) := by
      rw [mul_pow, pow_succ', pow_succ']; ring
    rw [hsplit]
    exact add_le_add
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hleC1 (inv_nonneg.mpr hΔ.le)) hCV)
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hleC2 (abs_nonneg t)) (by positivity))
  refine hevol_le.trans (hscaled_me.trans ?_)
  refine (add_le_add (add_le_add hgeo0 hterm1) hterm2).trans_eq ?_
  rw [smul_add, smul_smul, ← Complex.ofReal_mul, Complex.ofReal_add, add_smul]; abel

private lemma spectralUpperProj_add_smul_one_nonneg (φ : H →ₗ.[ℂ] H) (hφ : IsSelfAdjoint φ)
    {C_V : ℝ} (hCV : 0 ≤ C_V) : 0 ≤ spectralUpperProj φ hφ 0 + (C_V : ℂ) • (1 : H →L[ℂ] H) :=
  add_nonneg (spectralUpperProj_nonneg φ hφ 0)
    (smul_le_smul_of_nonneg_left
      (ContinuousLinearMap.nonneg_iff_isPositive.mpr ContinuousLinearMap.isPositive_one) hCV
      |>.trans_eq' (smul_zero _))

/-- General height-function spectral projection localization bound: for every `c > κ`, there exists
`C > 0` such that any height profile `f` with `c * |t| < f t` obeys the `(f t - c * |t|)⁻¹` and
`|t| * (f t - c * |t|)⁻⁽ⁿ⁺¹⁾` decay estimate. -/
theorem thmAP_general_height {U : ℝ → ℝ → H →L[ℂ] H}
    {φ : H →ₗ.[ℂ] H} {hφ : IsSelfAdjoint φ} {n : ℕ} {κ C_V : ℝ}
    (hCV : 0 ≤ C_V) (hme : IsMonotonicityEstimate U φ hφ n κ C_V) {c : ℝ} (hc : κ < c) :
    ∃ C > 0, ∀ (f : ℝ → ℝ) (t : ℝ), c * |t| < f t →
      LinearPMap.heisenbergEvol U t 0 (spectralUpperProj φ hφ (f t)) ≤
        spectralUpperProj φ hφ 0 +
          ((C * (f t - c * |t|)⁻¹ : ℝ) : ℂ) •
            (spectralUpperProj φ hφ 0 + (C_V : ℂ) • (1 : H →L[ℂ] H)) +
          ((C * |t| * ((f t - c * |t|)⁻¹) ^ (n + 1) : ℝ) : ℂ) • (1 : H →L[ℂ] H) := by
  set c' : ℝ := (κ + c) / 2
  have hc' : κ < c' := by dsimp only [c']; linarith
  have hc'_le : c' ≤ c := by dsimp only [c']; linarith
  obtain ⟨C, hC, hmaster⟩ := spectralUpperProj_evol_le_of_monoEst hCV hme hc'
  refine ⟨C, hC, fun f t hft ↦ ?_⟩
  have hft' : c' * |t| < f t := (mul_le_mul_of_nonneg_right hc'_le (abs_nonneg t)).trans_lt hft
  have hinv_le : (f t - c' * |t|)⁻¹ ≤ (f t - c * |t|)⁻¹ :=
    inv_anti₀ (sub_pos.mpr hft)
      (sub_le_sub_left (mul_le_mul_of_nonneg_right hc'_le (abs_nonneg t)) (f t))
  have hone_nn : (0 : H →L[ℂ] H) ≤ 1 :=
    ContinuousLinearMap.nonneg_iff_isPositive.mpr ContinuousLinearMap.isPositive_one
  refine (hmaster f t hft').trans (add_le_add (add_le_add le_rfl ?_) ?_)
  · exact real_smul_le_real_smul_of_nonneg (spectralUpperProj_add_smul_one_nonneg φ hφ hCV)
      (mul_le_mul_of_nonneg_left hinv_le hC.le)
  · exact real_smul_le_real_smul_of_nonneg hone_nn (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hinv_le _) (mul_nonneg hC.le (abs_nonneg t)))

/-- Spectral localization propagation estimate: if `IsMonotonicityEstimate` holds for `n : ℕ`,
then for every light-cone slope `c > κ` there exists `C > 0` such that for all `t ≠ 0`,
`α_t(P_{c |t|}) ≤ P_0 + C |t|⁻¹ (P_0 + C_V) + C |t|⁻ⁿ`. -/
theorem thmAP {U : ℝ → ℝ → H →L[ℂ] H}
    {φ : H →ₗ.[ℂ] H} {hφ : IsSelfAdjoint φ} {n : ℕ} {κ C_V : ℝ}
    (hCV : 0 ≤ C_V) (hme : IsMonotonicityEstimate U φ hφ n κ C_V) {c : ℝ} (hc : κ < c) :
    ∃ C > 0, ∀ t : ℝ, t ≠ 0 →
      LinearPMap.heisenbergEvol U t 0 (spectralUpperProj φ hφ (c * |t|)) ≤
        spectralUpperProj φ hφ 0 +
          ((C * |t|⁻¹ : ℝ) : ℂ) •
            (spectralUpperProj φ hφ 0 + (C_V : ℂ) • (1 : H →L[ℂ] H)) +
          ((C * (|t|⁻¹) ^ n : ℝ) : ℂ) • (1 : H →L[ℂ] H) := by
  set δ : ℝ := (c - κ) / 3
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  set c' : ℝ := κ + δ
  have hc' : κ < c' := by dsimp only [c']; linarith
  have hgap_pos : 0 < c - c' := by dsimp only [c', δ]; linarith
  obtain ⟨C₀, hC₀, hmaster⟩ := spectralUpperProj_evol_le_of_monoEst hCV hme hc'
  set C : ℝ := max (C₀ * (c - c')⁻¹) (C₀ * ((c - c')⁻¹) ^ (n + 1))
  refine ⟨C, lt_of_lt_of_le (by positivity) (le_max_left _ _), fun t ht ↦ ?_⟩
  have ht_pos : 0 < |t| := abs_pos.mpr ht
  have hft : c' * |t| < c * |t| := mul_lt_mul_of_pos_right (by linarith) ht_pos
  have hsub : c * |t| - c' * |t| = (c - c') * |t| := by ring
  have hone_nn : (0 : H →L[ℂ] H) ≤ 1 :=
    ContinuousLinearMap.nonneg_iff_isPositive.mpr ContinuousLinearMap.isPositive_one
  refine (hmaster (fun τ ↦ c * |τ|) t hft).trans ?_
  rw [hsub]
  refine add_le_add (add_le_add le_rfl ?_) ?_
  · refine real_smul_le_real_smul_of_nonneg (spectralUpperProj_add_smul_one_nonneg φ hφ hCV) ?_
    rw [mul_inv, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (inv_nonneg.mpr ht_pos.le)
  · refine real_smul_le_real_smul_of_nonneg hone_nn ?_
    have hpow : C₀ * |t| * (((c - c') * |t|)⁻¹) ^ (n + 1) =
        (C₀ * ((c - c')⁻¹) ^ (n + 1)) * (|t|⁻¹) ^ n := by
      rw [mul_inv, mul_pow, pow_succ (|t|⁻¹) n]
      calc C₀ * |t| * (((c - c')⁻¹) ^ (n + 1) * ((|t|⁻¹) ^ n * |t|⁻¹))
          = (C₀ * ((c - c')⁻¹) ^ (n + 1)) * (|t| * |t|⁻¹) * (|t|⁻¹) ^ n := by ring
        _ = (C₀ * ((c - c')⁻¹) ^ (n + 1)) * (|t|⁻¹) ^ n := by
            rw [mul_inv_cancel₀ ht_pos.ne', mul_one]
    rw [hpow]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

end SpectralLocalizationPropagation

/-! ### 5. Abstract Positive-Preserving Second Quantization -/

section SecondQuantization

variable {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- Abstract many-body second-quantization monotonicity estimate: given an `ℝ`-linear,
Loewner-monotone map `dΓ : (H →L[ℂ] H) →ₗ[ℝ] (F →L[ℂ] F)` intertwining the one-body Heisenberg
evolution `heisenbergEvol U t 0` with a many-body evolution `αHat`, applying `dΓ` to
`IsMonotonicityEstimate` yields the many-body ASTLO bound in terms of the number operator
`N = dΓ 1`. -/
theorem manyBodyMonoEst {U : ℝ → ℝ → H →L[ℂ] H}
    {φ : H →ₗ.[ℂ] H} {hφ : IsSelfAdjoint φ} {n : ℕ} {κ C_V : ℝ}
    (hme : IsMonotonicityEstimate U φ hφ n κ C_V)
    (dΓ : (H →L[ℂ] H) →ₗ[ℝ] (F →L[ℂ] F))
    (hdΓ_mono : ∀ {A B : H →L[ℂ] H}, A ≤ B → dΓ A ≤ dΓ B)
    (αHat : ℝ → (F →L[ℂ] F) → (F →L[ℂ] F))
    (hdΓ_evol : ∀ (t : ℝ) (A : H →L[ℂ] H),
      dΓ (LinearPMap.heisenbergEvol U t 0 A) = αHat t (dΓ A))
    {c : ℝ} (hc : κ < c) {χ : ℝ → ℝ} (hχ : IsAstloCutoff (c - κ) χ) :
    ∃ C > 0, ∃ (ξ : ℝ → ℝ) (hξ : IsAstloCutoff (c - κ) ξ), ∀ s > 0, ∀ t : ℝ,
      αHat t (dΓ (astlo φ hφ c s t χ hχ.measurable hχ.exists_abs_le)) ≤
        dΓ (scaledOp φ hφ s 0 χ hχ.measurable hχ.exists_abs_le) +
          ((C * s⁻¹ : ℝ) : ℂ) •
            (dΓ (scaledOp φ hφ s 0 ξ hξ.measurable hξ.exists_abs_le) +
              ((|t| * (s⁻¹) ^ n + C_V : ℝ) : ℂ) • dΓ (1 : H →L[ℂ] H)) := by
  obtain ⟨C, hC, ξ, hξ, h_est⟩ := hme c hc χ hχ
  have hsmul (r : ℝ) (A : H →L[ℂ] H) : dΓ ((r : ℂ) • A) = (r : ℂ) • dΓ A := by
    have h1 : (r : ℂ) • A = r • A := by ext z; simp
    have h2 : (r : ℂ) • dΓ A = r • dΓ A := by ext z; simp
    rw [h1, h2, dΓ.map_smul]
  refine ⟨C, hC, ξ, hξ, fun s hs t ↦ ?_⟩
  rw [← hdΓ_evol t]
  refine (hdΓ_mono (h_est s hs t)).trans_eq ?_
  rw [dΓ.map_add, dΓ.map_add, hsmul, hsmul, smul_add, smul_smul, ← Complex.ofReal_mul, add_assoc]
  congr 3
  rw [mul_comm |t| ((s⁻¹) ^ n)]

end SecondQuantization

end Papers.arxiv_2409_10873

end
