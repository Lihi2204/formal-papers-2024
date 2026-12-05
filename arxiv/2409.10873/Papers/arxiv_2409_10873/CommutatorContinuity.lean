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

public import PaperLib.Analysis.UnboundedOperator.HelfferSjostrand.Commutator
public import Papers.arxiv_2409_10873.Defs

import TauCeti.MeasureTheory.Measure.Lebesgue.Complex

/-!
# ASTLO–Helffer–Sjöstrand Bridges, Potential Commutators, and Time Continuity

This module connects `scaledOp` and `astlo` to `LinearPMap.scaledSpectralOp`, proves Lemma 5.5
(`lem5.5`, Eq. `(AVcommEst)`), proves operator-norm continuity in time of the Helffer–Sjöstrand
commutator expansion `hsExpansionRightOp`, and specializes the unbounded quadratic-form commutator
identity to `scaledOp` and `astlo` for Jingxuan Zhang, *"Spectral localization estimates for
abstract linear Schrödinger equations"*, `arXiv:2409.10873v1`, in Lean with standard axioms.

## Main declarations

* **ASTLO–Helffer–Sjöstrand bridges:**
  `scaledOp_eq_scaledSpectralOp`, `scaledOp_iteratedDeriv_eq_scaledSpectralOp`,
  `astlo_eq_scaledSpectralOp`.
* **Potential commutator bound (`lem5.5`):**
  `norm_commutator_scaledOp_le`, `norm_commutator_astlo_le`, `hasBoundedCommutatorCLM_timeRev`.
* **Time continuity & quadratic-form expansion of `[H₀, A_s]`:**
  `continuous_hsCommutatorRemRight_affineRescale`, `continuous_hsExpansionRightOp_affineRescale`,
  `inner_commutator_scaledOp_eq_hsExpansionRightOp`,
  `inner_commutator_astlo_eq_hsExpansionRightOp`,
  `isSelfAdjoint_I_smul_hsExpansionRightOp_of_dense`.

## Source correspondence

* Potential commutator estimate `[V(t), A_s(t, χ)]`: Section 5.2, Lemma 5.5 (`lem5.5`, Eq. `(533)`
  / `(AVcommEst)`, `MVENonLoc7.tex`, lines 1971–1994).
* Quadratic-form `[H₀, A_s]` expansion and time continuity: Section 3.1 (`MVENonLoc7.tex`,
  lines 1071–1081, 1208–1211) and Section 5.2, Lemma 5.4 (`lemA.2`, lines 1895–1968).
-/

public section

noncomputable section

namespace Papers.arxiv_2409_10873

open Complex Filter Function MeasureTheory Set Topology TauCeti
open scoped InnerProductSpace LinearPMap ContDiff BigOperators Interval

/-! ### 1. ASTLO–Helffer–Sjöstrand Bridges and Potential Commutator Bounds -/

section AstloBridgesAndPotential

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma compStarAlgHom_eq_boundedRealSymbol {s α : ℝ} {f : ℝ → ℝ}
    (hf_meas : Measurable f) {M : ℝ} (hM : 0 ≤ M) (hfM : ∀ r, |f r| ≤ M) :
    TauCeti.BoundedBorelFunction.compStarAlgHom' (fun r : ℝ ↦ s⁻¹ * (r - α))
        (measurable_const.mul (measurable_id.sub measurable_const))
        (TauCeti.BoundedBorelFunction.ofFunction (fun r ↦ (f r : ℂ))
          (Complex.continuous_ofReal.measurable.comp hf_meas)
          ⟨M, hM, fun r ↦ by simpa [Complex.norm_real] using hfM r⟩) =
      boundedRealSymbol (fun r ↦ f ((r - α) / s))
        (hf_meas.comp ((measurable_id.sub measurable_const).div_const s))
        ⟨M, fun r ↦ hfM ((r - α) / s)⟩ := by
  ext r; simp [div_eq_inv_mul]

/-- Identification of `scaledOp φ hφ s α f` with `LinearPMap.scaledSpectralOp` for a bounded
weighted Helffer–Sjöstrand symbol `f`. -/
theorem scaledOp_eq_scaledSpectralOp (φ : H →ₗ.[ℂ] H) (hφ : IsSelfAdjoint φ) (s α : ℝ)
    {ν : ℕ} {f : ℝ → ℝ} (hf : LinearPMap.IsWeightedHelfferSjostrandSymbol ν 1 f)
    {M : ℝ} (hM : 0 ≤ M) (hfM : ∀ r : ℝ, |f r| ≤ M) :
    scaledOp φ hφ s α f hf.contDiff.continuous.measurable ⟨M, hfM⟩ =
      LinearPMap.scaledSpectralOp φ hφ s α
        (TauCeti.BoundedBorelFunction.ofFunction (fun r ↦ (f r : ℂ))
          (Complex.continuous_ofReal.measurable.comp hf.contDiff.continuous.measurable)
          ⟨M, hM, fun r ↦ by simpa [Complex.norm_real] using hfM r⟩) := by
  rw [scaledOp_def, LinearPMap.scaledSpectralOp_def,
    compStarAlgHom_eq_boundedRealSymbol hf.contDiff.continuous.measurable hM hfM]

/-- Identification of `scaledOp φ hφ s α (iteratedDeriv k f)` with
`LinearPMap.scaledSpectralOp φ hφ s α (boundedBorelIteratedDeriv ...)` for `1 ≤ k ≤ ν`. -/
theorem scaledOp_iteratedDeriv_eq_scaledSpectralOp (φ : H →ₗ.[ℂ] H) (hφ : IsSelfAdjoint φ)
    (s α : ℝ) {ν k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ ν) {f : ℝ → ℝ}
    (hf : LinearPMap.IsWeightedHelfferSjostrandSymbol ν 1 f)
    (hk_meas : Measurable (iteratedDeriv k f)) (hk_bdd : ∃ M, ∀ r : ℝ, |iteratedDeriv k f r| ≤ M) :
    scaledOp φ hφ s α (iteratedDeriv k f) hk_meas hk_bdd =
      LinearPMap.scaledSpectralOp φ hφ s α
        (LinearPMap.boundedBorelIteratedDeriv (hf.mono_order hk1) hkn) := by
  rw [scaledOp_def, LinearPMap.scaledSpectralOp_def]
  congr 1; ext r; simp [div_eq_inv_mul]

/-- Specialization of `scaledOp_eq_scaledSpectralOp` to `astlo`. -/
theorem astlo_eq_scaledSpectralOp (φ : H →ₗ.[ℂ] H) (hφ : IsSelfAdjoint φ) (c s t : ℝ)
    {ν : ℕ} {f : ℝ → ℝ} (hf : LinearPMap.IsWeightedHelfferSjostrandSymbol ν 1 f)
    {M : ℝ} (hM : 0 ≤ M) (hfM : ∀ r : ℝ, |f r| ≤ M) :
    astlo φ hφ c s t f hf.contDiff.continuous.measurable ⟨M, hfM⟩ =
      LinearPMap.scaledSpectralOp φ hφ s (c * |t|)
        (TauCeti.BoundedBorelFunction.ofFunction (fun r ↦ (f r : ℂ))
          (Complex.continuous_ofReal.measurable.comp hf.contDiff.continuous.measurable)
          ⟨M, hM, fun r ↦ by simpa [Complex.norm_real] using hfM r⟩) :=
  scaledOp_eq_scaledSpectralOp φ hφ s (c * |t|) hf hM hfM

/-- **Lemma 5.5 (time-independent form):** for any admissible cutoff `χ ∈ IsAstloCutoff δ`, there
exists `C > 0` depending only on `χ` such that `[V, scaledOp φ hφ s α χ]` obeys the `O(s⁻¹ ‖BV‖)`
operator-norm bound uniformly over all Hilbert spaces, self-adjoint `φ`, `s > 0`, `α : ℝ`, and
bounded `V` with `[V, φ] = BV`. -/
theorem norm_commutator_scaledOp_le {δ : ℝ} {χ : ℝ → ℝ} (hχ : IsAstloCutoff δ χ) :
    ∃ C > 0, ∀ {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
      {φ : H' →ₗ.[ℂ] H'} (hφ : IsSelfAdjoint φ) {V BV : H' →L[ℂ] H'},
      LinearPMap.HasBoundedCommutatorCLM φ V BV → ∀ {s : ℝ}, 0 < s → ∀ α : ℝ,
        ‖V ∘L scaledOp φ hφ s α χ hχ.measurable hχ.exists_abs_le -
          scaledOp φ hφ s α χ hχ.measurable hχ.exists_abs_le ∘L V‖ ≤ C * s⁻¹ * ‖BV‖ := by
  obtain ⟨C₀, _, hbd⟩ := LinearPMap.exists_norm_commutator_scaledSpectralOp_le (ν := 1) le_rfl
    LinearPMap.isHelfferSjostrandCutoff_stdHelfferSjostrandCutoff
  have hχ_hs := hχ.isWeightedHelfferSjostrandSymbol 1
  obtain ⟨M₀, hM₀⟩ := hχ.exists_abs_le
  set M : ℝ := max M₀ 0
  have hM : 0 ≤ M := le_max_right _ _
  have hχM (r : ℝ) : |χ r| ≤ M := (hM₀ r).trans (le_max_left _ _)
  set C : ℝ := C₀ * LinearPMap.hsWeightedNorm 1 1 χ + 1
  refine ⟨C, by positivity [LinearPMap.hsWeightedNorm_nonneg 1 1 χ], ?_⟩
  intro H' _ _ _ φ hφ V BV hBV s hs α
  have h1 := hbd hφ hBV hs α hχ_hs hM hχM
  dsimp only at h1
  rw [← scaledOp_eq_scaledSpectralOp φ hφ s α hχ_hs hM hχM] at h1
  have heq : scaledOp φ hφ s α χ hχ_hs.contDiff.continuous.measurable ⟨M, hχM⟩ =
      scaledOp φ hφ s α χ hχ.measurable hχ.exists_abs_le := rfl
  rw [heq] at h1
  refine h1.trans ?_
  calc C₀ * s⁻¹ * ‖BV‖ * LinearPMap.hsWeightedNorm 1 1 χ
      = (C₀ * LinearPMap.hsWeightedNorm 1 1 χ) * (s⁻¹ * ‖BV‖) := by ring
    _ ≤ C * (s⁻¹ * ‖BV‖) :=
        mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith)
          (mul_nonneg (inv_nonneg.mpr hs.le) (norm_nonneg BV))
    _ = C * s⁻¹ * ‖BV‖ := by ring

/-- **Lemma 5.5 (`lem5.5`, Eq. `(AVcommEst)`):** `‖[V(t), A_s(t, χ)]‖ ≤ C s⁻¹ ‖BV‖` with
constant `C > 0` depending only on `χ`. -/
theorem norm_commutator_astlo_le {δ : ℝ} {χ : ℝ → ℝ} (hχ : IsAstloCutoff δ χ) :
    ∃ C > 0, ∀ {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
      {φ : H' →ₗ.[ℂ] H'} (hφ : IsSelfAdjoint φ) {V BV : H' →L[ℂ] H'},
      LinearPMap.HasBoundedCommutatorCLM φ V BV → ∀ c : ℝ, ∀ {s : ℝ}, 0 < s → ∀ t : ℝ,
        ‖V ∘L astlo φ hφ c s t χ hχ.measurable hχ.exists_abs_le -
          astlo φ hφ c s t χ hχ.measurable hχ.exists_abs_le ∘L V‖ ≤ C * s⁻¹ * ‖BV‖ := by
  obtain ⟨C, hC, hbd⟩ := norm_commutator_scaledOp_le hχ
  exact ⟨C, hC, fun hφ V BV hBV c s hs t ↦ hbd hφ hBV hs (c * |t|)⟩

omit [CompleteSpace H] in
/-- Bounded form commutator preservation under time-reversal negation `V ↦ -V(-r)`. -/
theorem hasBoundedCommutatorCLM_timeRev {φ : H →ₗ.[ℂ] H} {V BV : ℝ → H →L[ℂ] H}
    (hBV : ∀ τ : ℝ, LinearPMap.HasBoundedCommutatorCLM φ (V τ) (BV τ)) (r : ℝ) :
    LinearPMap.HasBoundedCommutatorCLM φ (-V (-r)) (-BV (-r)) := by
  intro u v
  simp only [neg_apply, inner_neg_right]
  have h := hBV (-r) u v
  linear_combination -h

end AstloBridgesAndPotential

/-! ### 2. Time Continuity and Quadratic-Form Expansion of `[H₀, A_s]` -/

section CommutatorContinuity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma ae_im_ne_zero_rm : ∀ᵐ z : ℂ ∂volume, z.im ≠ 0 :=
  ae_iff.mpr (by simpa [not_not] using Complex.volume_setOf_im_eq 0)

private lemma aestronglyMeasurable_im_ne_zero_rm {E : Type*} [NormedAddCommGroup E]
    {g : ℂ → E} (hg : ContinuousOn g {z : ℂ | z.im ≠ 0}) : AEStronglyMeasurable g volume := by
  rw [← Measure.restrict_eq_self_of_ae_mem (s := {z : ℂ | z.im ≠ 0}) (μ := volume)
    ae_im_ne_zero_rm]
  exact hg.aestronglyMeasurable (isOpen_ne.preimage Complex.continuous_im).measurableSet

/-- Operator-norm continuity in `τ` of the Helffer–Sjöstrand commutator remainder
`hsCommutatorRemRight (affineRescale φ hφ s (α τ)) B₀ f χ_hs (ν + 1) n` for continuous `α` and
`s > 0`, proved via resolvent continuity and Lebesgue dominated convergence. -/
theorem continuous_hsCommutatorRemRight_affineRescale (φ : H →ₗ.[ℂ] H) (hφ : IsSelfAdjoint φ)
    (B₀ : H →L[ℂ] H) {s : ℝ} (hs : 0 < s) {α : ℝ → ℝ} (hα : Continuous α)
    {ν n : ℕ} (hn : n + 1 ≤ ν) {f χ_hs : ℝ → ℝ}
    (hf : LinearPMap.IsWeightedHelfferSjostrandSymbol ν 1 f)
    (hχ_hs : LinearPMap.IsHelfferSjostrandCutoff χ_hs) :
    Continuous (fun τ : ℝ ↦
      LinearPMap.hsCommutatorRemRight (LinearPMap.affineRescale φ hφ s (α τ))
        B₀ f χ_hs (ν + 1) n) := by
  simp_rw [LinearPMap.hsCommutatorRemRight_def]
  refine (continuous_of_dominated
    (F := fun τ (z : ℂ) ↦
      LinearPMap.dbarAlmostAnalyticExt f χ_hs (ν + 1) z.re z.im •
        (((LinearPMap.affineRescale φ hφ s (α τ)).resolvent z ^ (n + 1)) ∘L B₀ ∘L
          (LinearPMap.affineRescale φ hφ s (α τ)).resolvent z))
    (bound := fun z : ℂ ↦
      ‖B₀‖ * (‖LinearPMap.dbarAlmostAnalyticExt f χ_hs (ν + 1) z.re z.im‖ *
        |z.im|⁻¹ ^ (n + 1 + 1)))
    ?_ ?_ ?_ ?_).const_smul (-(Real.pi⁻¹ : ℂ))
  · intro τ
    have hψ : IsSelfAdjoint (LinearPMap.affineRescale φ hφ s (α τ)) :=
      LinearPMap.isSelfAdjoint_affineRescale φ hφ s (α τ)
    have hdbar : ContinuousOn
        (fun z : ℂ ↦ LinearPMap.dbarAlmostAnalyticExt f χ_hs (ν + 1) z.re z.im)
        {z : ℂ | z.im ≠ 0} :=
      ((LinearPMap.continuous_dbarAlmostAnalyticExt
        (hf.mono_order (Nat.succ_pos n)).contDiff hχ_hs).comp
        (Complex.continuous_re.prodMk Complex.continuous_im)).continuousOn
    have hres := PaperLib.LinearPMap.continuousOn_resolvent_im_ne_zero hψ
    exact aestronglyMeasurable_im_ne_zero_rm
      (hdbar.smul ((hres.pow (n + 1)).mul (continuousOn_const.mul hres)))
  · intro τ
    filter_upwards [ae_im_ne_zero_rm] with z hz
    have hψ : IsSelfAdjoint (LinearPMap.affineRescale φ hφ s (α τ)) :=
      LinearPMap.isSelfAdjoint_affineRescale φ hφ s (α τ)
    have hr : ‖(LinearPMap.affineRescale φ hφ s (α τ)).resolvent z‖ ≤ |z.im|⁻¹ :=
      hψ.norm_resolvent_le hz
    have hpow : ‖(LinearPMap.affineRescale φ hφ s (α τ)).resolvent z ^ (n + 1)‖ ≤
        |z.im|⁻¹ ^ (n + 1) :=
      (norm_pow_le' _ (Nat.succ_pos n)).trans (pow_le_pow_left₀ (norm_nonneg _) hr (n + 1))
    have hcomp : ‖((LinearPMap.affineRescale φ hφ s (α τ)).resolvent z ^ (n + 1)) ∘L B₀ ∘L
        (LinearPMap.affineRescale φ hφ s (α τ)).resolvent z‖ ≤
        ‖B₀‖ * |z.im|⁻¹ ^ (n + 1 + 1) := by
      refine ((ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _)
          (norm_nonneg _))).trans ?_
      exact (mul_le_mul hpow (mul_le_mul_of_nonneg_left hr (norm_nonneg B₀))
        (by positivity) (by positivity)).trans_eq (by rw [pow_succ]; ring)
    rw [norm_smul]
    exact (mul_le_mul_of_nonneg_left hcomp (norm_nonneg _)).trans_eq (by ring)
  · exact (LinearPMap.integrable_norm_dbarAlmostAnalyticExt_weighted hn
      (hf.mono_order (Nat.succ_pos n)) hχ_hs).const_mul ‖B₀‖
  · filter_upwards [ae_im_ne_zero_rm] with z hz
    change z.im ≠ 0 at hz
    have hres_cont : Continuous (fun τ : ℝ ↦
        (LinearPMap.affineRescale φ hφ s (α τ)).resolvent z) := by
      have heq : (fun τ : ℝ ↦ (LinearPMap.affineRescale φ hφ s (α τ)).resolvent z) =
          fun τ ↦ (s : ℂ) • φ.resolvent ((α τ : ℂ) + (s : ℂ) * z) :=
        funext fun τ ↦ LinearPMap.resolvent_affineRescale hφ hs (α τ) hz
      rw [heq]
      refine ((PaperLib.LinearPMap.continuousOn_resolvent_im_ne_zero hφ).comp_continuous
        (f := fun τ : ℝ ↦ (α τ : ℂ) + (s : ℂ) * z)
        ((Complex.continuous_ofReal.comp hα).add continuous_const) fun τ ↦ ?_).const_smul
        (s : ℂ)
      change ((α τ : ℂ) + (s : ℂ) * z).im ≠ 0
      simpa [Complex.add_im, Complex.mul_im] using mul_ne_zero hs.ne' hz
    exact ((hres_cont.pow (n + 1)).mul
      ((ContinuousLinearMap.compL ℂ H H H B₀).continuous.comp hres_cont)).const_smul
      (LinearPMap.dbarAlmostAnalyticExt f χ_hs (ν + 1) z.re z.im)

/-- Operator-norm continuity in `τ` of the `n`-th order right-ordered Helffer–Sjöstrand
commutator expansion `hsExpansionRightOp φ hφ B s (α τ) n hn χ_hs hf` for continuous `α` and
`s > 0`. -/
theorem continuous_hsExpansionRightOp_affineRescale (φ : H →ₗ.[ℂ] H) (hφ : IsSelfAdjoint φ)
    (B : ℕ → H →L[ℂ] H) {s : ℝ} (hs : 0 < s) {α : ℝ → ℝ} (hα : Continuous α)
    {ν n : ℕ} (hn : n + 1 ≤ ν) {f χ_hs : ℝ → ℝ}
    (hf : LinearPMap.IsWeightedHelfferSjostrandSymbol ν 1 f)
    (hχ_hs : LinearPMap.IsHelfferSjostrandCutoff χ_hs) :
    Continuous (fun τ : ℝ ↦
      LinearPMap.hsExpansionRightOp φ hφ B s (α τ) n hn χ_hs hf) := by
  simp_rw [LinearPMap.hsExpansionRightOp_def]
  refine Continuous.add (continuous_finsetSum _ fun k _ ↦ ?_)
    ((continuous_hsCommutatorRemRight_affineRescale φ hφ (B (n + 1)) hs hα hn hf hχ_hs).const_smul
      (((s⁻¹ : ℝ) ^ (n + 1) : ℝ) : ℂ))
  have hk1 : 1 ≤ k.1 := (Finset.mem_Icc.mp k.2).1
  have hkn : k.1 ≤ n := (Finset.mem_Icc.mp k.2).2
  have hk_ν : k.1 ≤ ν := by omega
  have hkp1_ν1 : k.1 + 1 ≤ ν + 1 := by omega
  have hfk_cd : ContDiff ℝ 1 (iteratedDeriv k.1 f) := by
    rw [iteratedDeriv_eq_iterate]
    have hm : ((1 + k.1 : ℕ) : WithTop ℕ∞) ≤ ((ν + 2 : ℕ) : WithTop ℕ∞) := by
      exact_mod_cast (by omega : 1 + k.1 ≤ ν + 2)
    exact (hf.contDiff.of_le hm).iterate_deriv' 1 k.1
  obtain ⟨Mk, -, hMk⟩ := (hf.mono_order hk1).exists_bound_iteratedDeriv (by omega : k.1 ≤ ν + 1)
  obtain ⟨Mk1, -, hMk1⟩ := (hf.mono_order (by omega : 1 ≤ k.1 + 1)).exists_bound_iteratedDeriv
    hkp1_ν1
  have hcont_k := continuous_scaledOp φ hφ s hα hfk_cd ⟨Mk, hMk⟩
    ⟨Mk1, fun x ↦ by simpa [iteratedDeriv_succ] using hMk1 x⟩
  have hrew (τ : ℝ) :
      LinearPMap.scaledSpectralOp φ hφ s (α τ)
        (LinearPMap.boundedBorelIteratedDeriv (hf.mono_order hk1) hk_ν) =
      scaledOp φ hφ s (α τ) (iteratedDeriv k.1 f)
        hfk_cd.continuous.measurable ⟨Mk, hMk⟩ :=
    (scaledOp_iteratedDeriv_eq_scaledSpectralOp φ hφ s (α τ) hk1 hk_ν hf
      hfk_cd.continuous.measurable ⟨Mk, hMk⟩).symm
  have hcomp : Continuous (fun τ ↦
      LinearPMap.scaledSpectralOp φ hφ s (α τ)
        (LinearPMap.boundedBorelIteratedDeriv (hf.mono_order hk1) hk_ν) ∘L B k.1) := by
    simp_rw [hrew]
    exact ContinuousLinearMap.compL ℂ H H H |>.flip (B k.1) |>.continuous.comp hcont_k
  exact hcomp.const_smul ((((s⁻¹ : ℝ) ^ k.1 / (Nat.factorial k.1 : ℝ) : ℝ) : ℂ))

/-- Quadratic-form commutator identity for `scaledOp φ hφ s α f` with unbounded symmetric `H₀`
having resolvent-invariant domain under `φ`. -/
theorem inner_commutator_scaledOp_eq_hsExpansionRightOp {H₀ φ : H →ₗ.[ℂ] H}
    (hH₀_sym : H₀.IsFormalAdjoint H₀) (hφ : IsSelfAdjoint φ)
    (hinv : ∀ z : ℂ, z.im ≠ 0 → ∀ x ∈ H₀.domain, φ.resolvent z x ∈ H₀.domain)
    {B : ℕ → H →L[ℂ] H} {ν n : ℕ}
    (hHB : LinearPMap.HasBoundedFormCommutator φ H₀ (B 1))
    (hB : LinearPMap.IsIteratedCommutatorSeq φ B n)
    (hn : n + 1 ≤ ν) {s : ℝ} (hs : 0 < s) (α : ℝ)
    {f χ_hs : ℝ → ℝ} (hf : LinearPMap.IsWeightedHelfferSjostrandSymbol ν 1 f)
    {M : ℝ} (hM : 0 ≤ M) (hfM : ∀ r : ℝ, |f r| ≤ M)
    (hχ_hs : LinearPMap.IsHelfferSjostrandCutoff χ_hs) (u v : H₀.domain) :
    ⟪H₀ u, scaledOp φ hφ s α f hf.contDiff.continuous.measurable ⟨M, hfM⟩ (v : H)⟫_ℂ -
        ⟪(scaledOp φ hφ s α f hf.contDiff.continuous.measurable ⟨M, hfM⟩).adjoint (u : H),
          H₀ v⟫_ℂ =
      ⟪(u : H), LinearPMap.hsExpansionRightOp φ hφ B s α n hn χ_hs hf (v : H)⟫_ℂ := by
  rw [ContinuousLinearMap.adjoint_inner_left, scaledOp_eq_scaledSpectralOp φ hφ s α hf hM hfM]
  exact LinearPMap.inner_commutator_scaledSpectralOp_expansion_right hφ hH₀_sym hinv hHB hB
    hn hs α hf hM hfM hχ_hs u v

/-- Specialization of `inner_commutator_scaledOp_eq_hsExpansionRightOp` to `astlo`. -/
theorem inner_commutator_astlo_eq_hsExpansionRightOp {H₀ φ : H →ₗ.[ℂ] H}
    (hH₀_sym : H₀.IsFormalAdjoint H₀) (hφ : IsSelfAdjoint φ)
    (hinv : ∀ z : ℂ, z.im ≠ 0 → ∀ x ∈ H₀.domain, φ.resolvent z x ∈ H₀.domain)
    {B : ℕ → H →L[ℂ] H} {ν n : ℕ}
    (hHB : LinearPMap.HasBoundedFormCommutator φ H₀ (B 1))
    (hB : LinearPMap.IsIteratedCommutatorSeq φ B n)
    (hn : n + 1 ≤ ν) (c : ℝ) {s : ℝ} (hs : 0 < s) (t : ℝ)
    {f χ_hs : ℝ → ℝ} (hf : LinearPMap.IsWeightedHelfferSjostrandSymbol ν 1 f)
    {M : ℝ} (hM : 0 ≤ M) (hfM : ∀ r : ℝ, |f r| ≤ M)
    (hχ_hs : LinearPMap.IsHelfferSjostrandCutoff χ_hs) (u v : H₀.domain) :
    ⟪H₀ u, astlo φ hφ c s t f hf.contDiff.continuous.measurable ⟨M, hfM⟩ (v : H)⟫_ℂ -
        ⟪(astlo φ hφ c s t f hf.contDiff.continuous.measurable ⟨M, hfM⟩).adjoint (u : H),
          H₀ v⟫_ℂ =
      ⟪(u : H), LinearPMap.hsExpansionRightOp φ hφ B s (c * |t|) n hn χ_hs hf (v : H)⟫_ℂ :=
  inner_commutator_scaledOp_eq_hsExpansionRightOp hH₀_sym hφ hinv hHB hB hn hs (c * |t|) hf
    hM hfM hχ_hs u v

/-- Self-adjointness of `(I : ℂ) • hsExpansionRightOp φ hφ B s α n ...` when `H₀` is self-adjoint
(hence densely defined) and symmetric. -/
theorem isSelfAdjoint_I_smul_hsExpansionRightOp_of_dense {H₀ φ : H →ₗ.[ℂ] H}
    (hH₀ : IsSelfAdjoint H₀) (hφ : IsSelfAdjoint φ)
    (hinv : ∀ z : ℂ, z.im ≠ 0 → ∀ x ∈ H₀.domain, φ.resolvent z x ∈ H₀.domain)
    {B : ℕ → H →L[ℂ] H} {ν n : ℕ}
    (hHB : LinearPMap.HasBoundedFormCommutator φ H₀ (B 1))
    (hB : LinearPMap.IsIteratedCommutatorSeq φ B n)
    (hn : n + 1 ≤ ν) {s : ℝ} (hs : 0 < s) (α : ℝ)
    {f χ_hs : ℝ → ℝ} (hf : LinearPMap.IsWeightedHelfferSjostrandSymbol ν 1 f)
    {M : ℝ} (hM : 0 ≤ M) (hfM : ∀ r : ℝ, |f r| ≤ M)
    (hχ_hs : LinearPMap.IsHelfferSjostrandCutoff χ_hs) :
    _root_.IsSelfAdjoint
      ((I : ℂ) • LinearPMap.hsExpansionRightOp φ hφ B s α n hn χ_hs hf) := by
  set T : H →L[ℂ] H := (I : ℂ) • LinearPMap.hsExpansionRightOp φ hφ B s α n hn χ_hs hf
  set F : H →L[ℂ] H := scaledOp φ hφ s α f hf.contDiff.continuous.measurable ⟨M, hfM⟩
  have hF_sa : _root_.IsSelfAdjoint F := isSelfAdjoint_scaledOp φ hφ s α f _ _
  have hF_sym : ∀ x y : H, ⟪F x, y⟫_ℂ = ⟪x, F y⟫_ℂ := hF_sa.isSymmetric
  have hdom : ∀ u v : H₀.domain, ⟪T (u : H), (v : H)⟫_ℂ = ⟪(u : H), T (v : H)⟫_ℂ := by
    intro u v
    have hcomm_uv := inner_commutator_scaledOp_eq_hsExpansionRightOp hH₀.isFormalAdjoint hφ hinv
      hHB hB hn hs α hf hM hfM hχ_hs u v
    have hcomm_vu := inner_commutator_scaledOp_eq_hsExpansionRightOp hH₀.isFormalAdjoint hφ hinv
      hHB hB hn hs α hf hM hfM hχ_hs v u
    rw [scaledOp_adjoint] at hcomm_uv hcomm_vu
    have hid_uv : ⟪(u : H), T (v : H)⟫_ℂ =
        (I : ℂ) * (⟪H₀ u, F (v : H)⟫_ℂ - ⟪(u : H), F (H₀ v)⟫_ℂ) := by
      dsimp only [T, F]; rw [_root_.smul_apply, inner_smul_right, ← hcomm_uv]
      rw [← hF_sym (u : H) (H₀ v)]
    have hid_vu : ⟪(v : H), T (u : H)⟫_ℂ =
        (I : ℂ) * (⟪H₀ v, F (u : H)⟫_ℂ - ⟪(v : H), F (H₀ u)⟫_ℂ) := by
      dsimp only [T, F]; rw [_root_.smul_apply, inner_smul_right, ← hcomm_vu]
      rw [← hF_sym (v : H) (H₀ u)]
    have hvu_conj : ⟪T (u : H), (v : H)⟫_ℂ = (starRingEnd ℂ) ⟪(v : H), T (u : H)⟫_ℂ :=
      (inner_conj_symm (T (u : H)) (v : H)).symm
    rw [hvu_conj, hid_vu, map_mul, Complex.conj_I, map_sub, inner_conj_symm, inner_conj_symm,
      hF_sym (H₀ u) (v : H), hF_sym (u : H) (H₀ v), hid_uv]
    ring
  rw [ContinuousLinearMap.isSelfAdjoint_iff']
  ext x
  refine ext_inner_right ℂ fun y ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left]
  have hcl_y : ∀ w : H, ⟪T w, y⟫_ℂ = ⟪w, T y⟫_ℂ := by
    have hcl_w : ∀ u : H₀.domain, ⟪T (u : H), y⟫_ℂ = ⟪(u : H), T y⟫_ℂ := fun u ↦ by
      have hcl : _root_.IsClosed {z : H | ⟪T (u : H), z⟫_ℂ = ⟪(u : H), T z⟫_ℂ} :=
        isClosed_eq (continuous_const.inner continuous_id)
          (continuous_const.inner T.continuous)
      exact hcl.closure_subset_iff.mpr (fun v hv ↦ hdom u ⟨v, hv⟩) (hH₀.dense_domain y)
    intro w
    have hcl : _root_.IsClosed {z : H | ⟪T z, y⟫_ℂ = ⟪z, T y⟫_ℂ} :=
      isClosed_eq (T.continuous.inner continuous_const) (continuous_id.inner continuous_const)
    exact hcl.closure_subset_iff.mpr (fun u hu ↦ hcl_w ⟨u, hu⟩) (hH₀.dense_domain w)
  exact (hcl_y x).symm

end CommutatorContinuity

end Papers.arxiv_2409_10873

end
