module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: István Z. Kiss, Christian Bick, Péter L.
   Simon, "Decoding how higher-order network interactions shape complex contagion dynamics",
   arXiv:2410.15330 (v1), https://arxiv.org/abs/2410.15330, DOI:
   https://doi.org/10.1007/s00285-025-02247-4. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.PlanarEquilibrium
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin

import PaperLib.Analysis.ODE.LyapunovComparison
import PaperLib.Analysis.ODE.PiecewiseSmooth
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Scalar and Planar ODE Linearized Stability and Instability Helpers

Formalization in Lean under standard Lean axioms of reusable linearized stability, Lyapunov
instability, symmetric `2 × 2` Jacobian eigenvalue criteria, coordinatewise `HasFDerivAt` and
`ContDiff` builders on `Fin 2 → ℝ`, and positive-invariance lemmas for autonomous scalar (`ℝ`)
and planar (`Fin 2 → ℝ`) ordinary differential equations.

## Main declarations

* **Scalar (`ℝ`) linearization criteria**: `isHurwitzStable_smul_id_iff`,
  `scalar_isLocallyAsymptoticallyStable_of_hasDerivAt_neg`,
  `scalar_isLyapunovStable_of_hasDerivAt_neg`,
  `scalar_not_isLyapunovStable_of_hasDerivAt_pos`,
  `scalar_not_isLocallyAsymptoticallyStable_of_hasDerivAt_pos`.
* **Planar (`Fin 2 → ℝ`) trace–determinant criteria**:
  `planar_isLocallyAsymptoticallyStable_of_trace_neg_det_pos`,
  `planar_not_isLyapunovStable_of_trace_pos_or_det_neg`,
  `planar_not_isLocallyAsymptoticallyStable_of_trace_pos_or_det_neg`.
* **Symmetric `2 × 2` Jacobian criteria**: `symmMatrix_finTwo_trace`, `symmMatrix_finTwo_det`,
  `planar_symm_isLocallyAsymptoticallyStable`, `planar_symm_not_isLyapunovStable`,
  `planar_symm_not_isLocallyAsymptoticallyStable`.
* **Planar coordinate calculus & invariance helpers**: `hasFDerivAt_finTwo_of_coords`,
  `hasFDerivAt_finTwo_symm_of_coords`, `hasFDerivAt_finTwo_matrix`, `contDiff_finTwo_of_coords`,
  `contDiffAt_finTwo_of_coords`, `contDiff_finTwo_coord_zero`, `contDiff_finTwo_coord_one`,
  `hasFDerivAt_finTwo_coord_zero`, `hasFDerivAt_finTwo_coord_one`,
  `isPositivelyInvariant_Icc_of_locallyLipschitzOn`, `isPositivelyInvariant_finTwo_diag`.

## Source correspondence

Supports the scalar and planar linearized equilibrium stability and positive-invariance arguments
across Sections 3 and 4 of Kiss, Bick, and Simon (`arXiv:2410.15330v1`), including Equations
`\eqref{eq:DynDelta}`, `\eqref{eq:ParEV}`, and `\eqref{eq:TransEV}`.

## Formalization Notes

None.
-/

public section

open Filter Matrix Metric Polynomial Set Topology
open scoped NNReal

/-- A continuous linear endomorphism on a finite-dimensional real normed space is **Hurwitz
stable** if every complex root of its characteristic polynomial has strictly negative real part. -/
def _root_.ContinuousLinearMap.IsHurwitzStable {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (A : E →L[ℝ] E) : Prop :=
  ∀ z : ℂ, Polynomial.aeval z (A : E →ₗ[ℝ] E).charpoly = 0 → z.re < 0

namespace Papers.arxiv_2410_15330

/-! ### 1. Scalar (`ℝ`) Hurwitz Characterization and Linearized Stability -/

section ScalarODE

private lemma charpoly_smul_id_real (r : ℝ) :
    ((r • ContinuousLinearMap.id ℝ ℝ : ℝ →L[ℝ] ℝ) : ℝ →ₗ[ℝ] ℝ).charpoly =
      Polynomial.X - Polynomial.C r := by
  have hlin : ((r • ContinuousLinearMap.id ℝ ℝ : ℝ →L[ℝ] ℝ) : ℝ →ₗ[ℝ] ℝ) =
      (0 : Module.End ℝ ℝ) - (-r) • (1 : Module.End ℝ ℝ) := by
    ext
    simp
  rw [hlin, LinearMap.charpoly_sub_smul, LinearMap.charpoly_zero, Module.finrank_self]
  simp [sub_eq_add_neg]

/-- A real scalar multiplication operator `r • id` on `ℝ` is Hurwitz stable if and only if
`r < 0`. -/
theorem isHurwitzStable_smul_id_iff (r : ℝ) :
    (r • ContinuousLinearMap.id ℝ ℝ).IsHurwitzStable ↔ r < 0 := by
  change (∀ z : ℂ, Polynomial.aeval z
    ((r • ContinuousLinearMap.id ℝ ℝ : ℝ →L[ℝ] ℝ) : ℝ →ₗ[ℝ] ℝ).charpoly = 0 → z.re < 0) ↔ r < 0
  rw [charpoly_smul_id_real]
  simp only [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, sub_eq_zero]
  exact ⟨fun h ↦ by simpa using h (r : ℂ) rfl, fun hr z hz ↦ by subst hz; simpa using hr⟩

private def liftScalarField (f : ℝ → ℝ) : ℝ × ℝ → ℝ × ℝ := fun p ↦ (f p.1, -p.2)

private def liftScalarMatrix (r : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then r else 0) else (if j = 0 then 0 else -1)

private lemma hasFDerivAt_liftScalarField {f : ℝ → ℝ} {y₀ r : ℝ} (hf' : HasDerivAt f r y₀) :
    HasFDerivAt (liftScalarField f) (ODE.prodMatrixCLM (liftScalarMatrix r)) (y₀, 0) := by
  have h1 := hf'.hasFDerivAt.comp (y₀, (0 : ℝ)) (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
  have h2 : HasFDerivAt (fun p : ℝ × ℝ ↦ -p.2) (-ContinuousLinearMap.snd ℝ ℝ ℝ) (y₀, 0) :=
    (-ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  have hprod : HasFDerivAt (liftScalarField f) _ (y₀, 0) := h1.prodMk h2
  have hclm : (ContinuousLinearMap.toSpanSingleton ℝ r ∘L ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (-ContinuousLinearMap.snd ℝ ℝ ℝ) = ODE.prodMatrixCLM (liftScalarMatrix r) := by
    refine ContinuousLinearMap.ext fun p ↦ ?_
    ext <;> simp [ODE.prodMatrixCLM_apply, liftScalarMatrix, mul_comm]
  rwa [hclm] at hprod

/-- If a scalar autonomous vector field `f : ℝ → ℝ` satisfies `f y₀ = 0` and has derivative
`r < 0` at `y₀`, then `y₀` is locally asymptotically stable for `y' = f y`. -/
theorem scalar_isLocallyAsymptoticallyStable_of_hasDerivAt_neg
    {f : ℝ → ℝ} {y₀ r : ℝ} (hf0 : f y₀ = 0) (hf' : HasDerivAt f r y₀) (hr : r < 0) :
    ODE.IsLocallyAsymptoticallyStable f y₀ := by
  have htr : (liftScalarMatrix r).trace < 0 := by
    rw [Matrix.trace_fin_two]
    simp only [liftScalarMatrix, Matrix.of_apply, Fin.isValue, ↓reduceIte, one_ne_zero]
    linarith
  have hdet : 0 < (liftScalarMatrix r).det := by
    rw [Matrix.det_fin_two]
    simp only [liftScalarMatrix, Matrix.of_apply, Fin.isValue, ↓reduceIte, one_ne_zero]
    linarith
  have hF : ODE.IsLocallyAsymptoticallyStable (liftScalarField f) (y₀, 0) :=
    ODE.isLocallyAsymptoticallyStable_of_hasFDerivAt_hurwitz
      (by simp [liftScalarField, hf0]) (hasFDerivAt_liftScalarField hf') htr hdet
  refine ⟨⟨hf0, fun ε hε ↦ ?_⟩, ?_⟩
  · obtain ⟨δ, hδ, hstab⟩ := hF.1.2 ε hε
    refine ⟨δ, hδ, fun T hT x hx hx0 t ht ↦ ?_⟩
    let p : ℝ → ℝ × ℝ := fun s ↦ (x s, 0)
    have hp : ODE.IsLocalForwardODESol (liftScalarField f) univ (p 0) T p := by
      refine ⟨hx.1, rfl, fun _ _ ↦ mem_univ _, fun s hs ↦ ?_⟩
      have h0 : HasDerivWithinAt (fun _ : ℝ ↦ (0 : ℝ)) (-(0 : ℝ)) (Icc 0 T) s := by
        simpa using hasDerivWithinAt_const s (Icc 0 T) (0 : ℝ)
      exact (hx.2.2.2 s hs).prodMk h0
    have hp0 : ‖p 0 - (y₀, (0 : ℝ))‖ < δ := by
      simpa [p, Prod.norm_def] using hx0
    have hpt := hstab T hT p hp hp0 t ht
    simpa [p, Prod.norm_def] using hpt
  · obtain ⟨δ, hδ, hattr⟩ := hF.2
    refine ⟨δ, hδ, fun x hx hx0 ↦ ?_⟩
    let p : ℝ → ℝ × ℝ := fun s ↦ (x s, 0)
    have hp : ODE.IsGlobalForwardODESol (liftScalarField f) univ (p 0) p := by
      refine ⟨rfl, fun _ _ ↦ mem_univ _, fun s hs ↦ ?_⟩
      have h0 : HasDerivWithinAt (fun _ : ℝ ↦ (0 : ℝ)) (-(0 : ℝ)) (Ici 0) s := by
        simpa using hasDerivWithinAt_const s (Ici 0) (0 : ℝ)
      exact (hx.hasDerivWithinAt hs).prodMk h0
    have hp0 : ‖p 0 - (y₀, (0 : ℝ))‖ < δ := by
      simpa [p, Prod.norm_def] using hx0
    exact (continuous_fst.continuousAt.tendsto.comp (hattr p hp hp0))

/-- If a scalar autonomous vector field `f : ℝ → ℝ` satisfies `f y₀ = 0` and has derivative
`r < 0` at `y₀`, then `y₀` is Lyapunov stable for `y' = f y`. -/
theorem scalar_isLyapunovStable_of_hasDerivAt_neg
    {f : ℝ → ℝ} {y₀ r : ℝ} (hf0 : f y₀ = 0) (hf' : HasDerivAt f r y₀) (hr : r < 0) :
    ODE.IsLyapunovStable f y₀ :=
  (scalar_isLocallyAsymptoticallyStable_of_hasDerivAt_neg hf0 hf' hr).isLyapunovStable

/-- If a `C¹` scalar autonomous vector field `f : ℝ → ℝ` satisfies `f y₀ = 0` and has derivative
`r > 0` at `y₀`, then `y₀` is not Lyapunov stable for `y' = f y`. -/
theorem scalar_not_isLyapunovStable_of_hasDerivAt_pos
    {f : ℝ → ℝ} {y₀ r : ℝ} (hf0 : f y₀ = 0) (hfc : ContDiffAt ℝ 1 f y₀)
    (hf' : HasDerivAt f r y₀) (hr : 0 < r) :
    ¬ ODE.IsLyapunovStable f y₀ := by
  have hdet : (liftScalarMatrix r).det < 0 := by
    rw [Matrix.det_fin_two]
    simp only [liftScalarMatrix, Matrix.of_apply, Fin.isValue, ↓reduceIte, one_ne_zero]
    linarith
  have hFc : ContDiffAt ℝ 1 (liftScalarField f) (y₀, 0) :=
    (hfc.comp (y₀, (0 : ℝ)) contDiffAt_fst).prodMk contDiffAt_snd.neg
  have hF_unstab : ¬ ODE.IsLyapunovStable (liftScalarField f) (y₀, 0) :=
    ODE.not_isLyapunovStable_of_contDiffAt_det_neg
      (by simp [liftScalarField, hf0]) hFc (hasFDerivAt_liftScalarField hf') hdet
  intro hstab
  apply hF_unstab
  refine ⟨by simp [liftScalarField, hf0], fun ε hε ↦ ?_⟩
  obtain ⟨δ₁, hδ₁, hstab₁⟩ := hstab.2 ε hε
  refine ⟨min δ₁ ε, lt_min hδ₁ hε, fun T hT p hp hp0 t ht ↦ ?_⟩
  have hp1 : ODE.IsLocalForwardODESol f univ (p 0).1 T (fun s ↦ (p s).1) :=
    ⟨hp.1, rfl, fun _ _ ↦ mem_univ _, fun s hs ↦
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s (hp.2.2.2 s hs)⟩
  have h1_init : ‖(p 0).1 - y₀‖ < δ₁ :=
    ((le_max_left ‖(p 0).1 - y₀‖ ‖(p 0).2 - 0‖).trans_lt hp0).trans_le (min_le_left _ _)
  have h1_lt : ‖(p t).1 - y₀‖ < ε := hstab₁ T hT (fun s ↦ (p s).1) hp1 h1_init t ht
  have hp2_cont : ContinuousOn (fun s ↦ (p s).2 ^ 2) (Icc 0 T) :=
    (continuous_snd.comp_continuousOn hp.continuousOn).pow 2
  have hp2_deriv : ∀ s ∈ Ico 0 T,
      HasDerivWithinAt (fun u ↦ (p u).2 ^ 2) (-2 * (p s).2 ^ 2) (Ici s) s := fun s hs ↦ by
    have hmem : Icc 0 T ∈ 𝓝[Ici s] s :=
      mem_of_superset (inter_mem_nhdsWithin (Ici s) (Iio_mem_nhds hs.2))
        fun u hu ↦ ⟨hs.1.trans hu.1, hu.2.le⟩
    have hd : HasDerivWithinAt (fun u ↦ (p u).2) (-(p s).2) (Ici s) s :=
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s
        (hp.2.2.2 s ⟨hs.1, hs.2.le⟩)).mono_of_mem_nhdsWithin hmem
    simpa only [sq] using (hd.fun_mul hd).congr_deriv (by ring)
  have hsq_le : (p t).2 ^ 2 ≤ (p 0).2 ^ 2 := by
    have hle := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (lam := 0) hp2_cont hp2_deriv
      (fun s _ ↦ by nlinarith [sq_nonneg (p s).2]) ht
    simpa using hle
  have h2_le : ‖(p t).2 - 0‖ ≤ ‖(p 0).2 - 0‖ := by
    simp only [sub_zero, Real.norm_eq_abs]
    nlinarith [sq_abs (p t).2, sq_abs (p 0).2, abs_nonneg (p t).2, abs_nonneg (p 0).2]
  have h2_lt : ‖(p t).2 - 0‖ < ε :=
    (h2_le.trans (le_max_right ‖(p 0).1 - y₀‖ ‖(p 0).2 - 0‖)).trans_lt
      (hp0.trans_le (min_le_right _ _))
  exact max_lt h1_lt h2_lt

/-- If a `C¹` scalar autonomous vector field `f : ℝ → ℝ` satisfies `f y₀ = 0` and has derivative
`r > 0` at `y₀`, then `y₀` is not locally asymptotically stable for `y' = f y`. -/
theorem scalar_not_isLocallyAsymptoticallyStable_of_hasDerivAt_pos
    {f : ℝ → ℝ} {y₀ r : ℝ} (hf0 : f y₀ = 0) (hfc : ContDiffAt ℝ 1 f y₀)
    (hf' : HasDerivAt f r y₀) (hr : 0 < r) :
    ¬ ODE.IsLocallyAsymptoticallyStable f y₀ := fun h ↦
  scalar_not_isLyapunovStable_of_hasDerivAt_pos hf0 hfc hf' hr h.isLyapunovStable

end ScalarODE

/-! ### 2. Planar (`Fin 2 → ℝ`) Trace–Determinant and Symmetric Jacobian Criteria -/

section PlanarODE

private lemma finTwo_norm_sq_le_sum_sq (v : Fin 2 → ℝ) : ‖v‖ ^ 2 ≤ v 0 ^ 2 + v 1 ^ 2 := by
  have hv : ‖v‖ = max |v 0| |v 1| := by
    rw [Pi.norm_def]
    simp [Fin.univ_succ, Real.norm_eq_abs]
  rw [hv]
  rcases max_cases |v 0| |v 1| with ⟨hm, _⟩ | ⟨hm, _⟩ <;> rw [hm, sq_abs] <;>
    nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]

private lemma sum_sq_le_two_mul_finTwo_norm_sq (v : Fin 2 → ℝ) :
    v 0 ^ 2 + v 1 ^ 2 ≤ 2 * ‖v‖ ^ 2 := by
  have h0 : |v 0| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm v 0
  have h1 : |v 1| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm v 1
  nlinarith [sq_abs (v 0), sq_abs (v 1), abs_nonneg (v 0), abs_nonneg (v 1), norm_nonneg v]

private lemma abs_dotProduct_mulVec_finTwo_le (Q : Matrix (Fin 2) (Fin 2) ℝ) (u v : Fin 2 → ℝ) :
    |u ⬝ᵥ (Q *ᵥ v)| ≤ (|Q 0 0| + |Q 0 1| + |Q 1 0| + |Q 1 1| + 1) * ‖u‖ * ‖v‖ := by
  have ht : ∀ a b c : ℝ, |a| ≤ ‖u‖ → |c| ≤ ‖v‖ → |a * (b * c)| ≤ |b| * ‖u‖ * ‖v‖ := by
    intro a b c ha hc
    rw [abs_mul, abs_mul]
    nlinarith [mul_le_mul ha hc (abs_nonneg c) (norm_nonneg u), abs_nonneg b]
  have hu0 : |u 0| ≤ ‖u‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm u 0
  have hu1 : |u 1| ≤ ‖u‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm u 1
  have hv0 : |v 0| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm v 0
  have hv1 : |v 1| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm v 1
  rw [show u ⬝ᵥ (Q *ᵥ v) =
      u 0 * (Q 0 0 * v 0) + u 0 * (Q 0 1 * v 1) + u 1 * (Q 1 0 * v 0) + u 1 * (Q 1 1 * v 1) by
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring]
  have ha1 := abs_add_le
    (u 0 * (Q 0 0 * v 0) + u 0 * (Q 0 1 * v 1) + u 1 * (Q 1 0 * v 0)) (u 1 * (Q 1 1 * v 1))
  have ha2 := abs_add_le (u 0 * (Q 0 0 * v 0) + u 0 * (Q 0 1 * v 1)) (u 1 * (Q 1 0 * v 0))
  have ha3 := abs_add_le (u 0 * (Q 0 0 * v 0)) (u 0 * (Q 0 1 * v 1))
  nlinarith [ht (u 0) (Q 0 0) (v 0) hu0 hv0, ht (u 0) (Q 0 1) (v 1) hu0 hv1,
    ht (u 1) (Q 1 0) (v 0) hu1 hv0, ht (u 1) (Q 1 1) (v 1) hu1 hv1, norm_nonneg u, norm_nonneg v]

private lemma not_isLyapunovStable_finTwo_of_trace_pos_det_pos
    {f : (Fin 2 → ℝ) → (Fin 2 → ℝ)} {y₀ : Fin 2 → ℝ} {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hf0 : f y₀ = 0) (hfc : ContDiffAt ℝ 1 f y₀)
    (hf' : HasFDerivAt f M.mulVecLin.toContinuousLinearMap y₀)
    (htr : 0 < M.trace) (hdet : 0 < M.det) : ¬ ODE.IsLyapunovStable f y₀ := by
  intro hstab
  let Q : Matrix (Fin 2) (Fin 2) ℝ := ODE.planarHurwitzLyapunov M
  let C : ℝ := M.det + (Mᵀ * M).trace
  have hC : 0 < C := by
    have : 0 ≤ (Mᵀ * M).trace := by rw [ODE.trace_transpose_mul_self_finTwo]; positivity
    linarith
  let γ : ℝ := M.trace * M.det
  have hγ : 0 < γ := mul_pos htr hdet
  let B : ℝ := |Q 0 0| + |Q 0 1| + |Q 1 0| + |Q 1 1| + 1
  have hB : 0 < B := by positivity
  let η : ℝ := γ / (2 * B)
  let μ : ℝ := γ / C
  have hμ : 0 < μ := div_pos hγ hC
  obtain ⟨ρ, hρ, hρ_ball⟩ := Metric.eventually_nhds_iff.mp
    ((Asymptotics.isLittleO_iff.mp hf'.isLittleO) (div_pos hγ (by positivity) : 0 < η))
  obtain ⟨K, U, hU, hK⟩ := hfc.exists_lipschitzOnWith
  obtain ⟨R, hR, hR_sub⟩ := Metric.mem_nhds_iff.mp hU
  let ε : ℝ := min (ρ / 2) (R / 2)
  have hε : 0 < ε := lt_min (half_pos hρ) (half_pos hR)
  have hε_ρ : ε < ρ := (min_le_left _ _).trans_lt (half_lt_self hρ)
  obtain ⟨δ, hδ, hδ_stab⟩ := hstab.2 ε hε
  let s : ℝ := min (δ / 2) (ε / 2)
  have hs : 0 < s := lt_min (half_pos hδ) (half_pos hε)
  let z₀ : Fin 2 → ℝ := y₀ + fun _ ↦ s
  have hz₀_norm : ‖z₀ - y₀‖ = s := by
    rw [add_sub_cancel_left, Pi.norm_def]
    simp [Fin.univ_succ, Real.norm_eq_abs, abs_of_pos hs]
  obtain ⟨y, hy_sol, hy_ball⟩ := ODE.exists_globalForwardODESol_of_compact_trap
    (Ω := ball y₀ R) (K := closedBall y₀ ε) isOpen_ball
    (fun z hz ↦ ⟨K, ball y₀ R, mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hz),
      hK.mono hR_sub⟩)
    (isCompact_closedBall y₀ ε)
    (closedBall_subset_ball ((min_le_right _ _).trans_lt (half_lt_self hR)))
    (by rw [mem_closedBall, dist_eq_norm, hz₀_norm]
        exact (min_le_right _ _).trans (half_le_self hε.le))
    (fun T hT y hy t ht ↦ by
      have hlt := hδ_stab T hT y (by rw [hy.apply_zero]; exact hy.mono_domain (subset_univ _))
        (by rw [hy.apply_zero, hz₀_norm]
            exact (min_le_left _ _).trans_lt (half_lt_self hδ)) t ht
      rw [mem_closedBall, dist_eq_norm]; exact hlt.le)
  let w : ℝ → Fin 2 → ℝ := fun t ↦ y t - y₀
  let V : ℝ → ℝ := fun t ↦ w t ⬝ᵥ (Q *ᵥ w t)
  have hV_cont : ContinuousOn (fun t ↦ -V t) (Ici 0) := by
    have hcont : Continuous fun v : Fin 2 → ℝ ↦ v ⬝ᵥ (Q *ᵥ v) := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
      fun_prop
    exact (hcont.comp_continuousOn (hy_sol.continuousOn.sub continuousOn_const)).neg
  have hV_deriv : ∀ t ∈ Ici 0, HasDerivWithinAt (fun r ↦ -V r)
      (-(2 * M.trace * M.det * (w t 0 ^ 2 + w t 1 ^ 2) +
        2 * ((f (y t) - M *ᵥ w t) ⬝ᵥ (Q *ᵥ w t)))) (Ici t) t := fun t ht ↦ by
    have hw : HasDerivWithinAt w (f (y t)) (Ici t) t :=
      (hy_sol.hasDerivWithinAt_Ici ht).sub_const y₀
    refine ((ODE.hasDerivWithinAt_dotProduct_mulVec_finTwo Q hw).congr_deriv ?_).neg
    set e : Fin 2 → ℝ := f (y t) - M *ᵥ w t
    have hsplit : f (y t) = M *ᵥ w t + e := by simp [e]
    have hlin : (M *ᵥ w t) ⬝ᵥ (Q *ᵥ w t) + w t ⬝ᵥ (Q *ᵥ (M *ᵥ w t)) =
        2 * M.trace * M.det * (w t 0 ^ 2 + w t 1 ^ 2) := by
      rw [show (M *ᵥ w t) ⬝ᵥ (Q *ᵥ w t) + w t ⬝ᵥ (Q *ᵥ (M *ᵥ w t)) =
          w t ⬝ᵥ ((Q * M + Mᵀ * Q) *ᵥ w t) by
        simp [dotProduct, Matrix.mulVec, Matrix.mul_apply, Fin.sum_univ_two]; ring,
        ODE.planarHurwitzLyapunov_mul_add_transpose_mul]
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
    have hsym : w t ⬝ᵥ (Q *ᵥ e) = e ⬝ᵥ (Q *ᵥ w t) := by
      have h01 : Q 0 1 = Q 1 0 := by
        simpa using congrFun (congrFun (ODE.planarHurwitzLyapunov_transpose M) 1) 0
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, h01]; ring
    rw [hsplit, add_dotProduct, Matrix.mulVec_add, dotProduct_add, hsym]; linarith
  have hV_ineq : ∀ t ∈ Ici 0,
      -(2 * M.trace * M.det * (w t 0 ^ 2 + w t 1 ^ 2) +
        2 * ((f (y t) - M *ᵥ w t) ⬝ᵥ (Q *ᵥ w t))) ≤ -(-μ) * (-V t) := fun t ht ↦ by
    have hrem : ‖f (y t) - M *ᵥ w t‖ ≤ η * ‖w t‖ := by
      simpa only [hf0, sub_zero, LinearMap.coe_toContinuousLinearMap',
        Matrix.mulVecLin_apply, w] using
        hρ_ball (y := y t) (by
          simpa [dist_eq_norm] using (mem_closedBall.mp (hy_ball t ht)).trans_lt hε_ρ)
    have herr : |(f (y t) - M *ᵥ w t) ⬝ᵥ (Q *ᵥ w t)| ≤ (γ / 2) * (w t 0 ^ 2 + w t 1 ^ 2) := by
      have h1 := abs_dotProduct_mulVec_finTwo_le Q (f (y t) - M *ᵥ w t) (w t)
      have h2 : B * ‖f (y t) - M *ᵥ w t‖ * ‖w t‖ ≤ (γ / 2) * ‖w t‖ ^ 2 := by
        have hBη : B * η = γ / 2 := by dsimp [η]; field_simp [hB.ne']
        nlinarith [mul_le_mul_of_nonneg_left hrem hB.le, norm_nonneg (w t)]
      exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left
        (finTwo_norm_sq_le_sum_sq (w t)) (by positivity)))
    have hlow_err := (abs_le.mp herr).1
    have hV_up : μ * V t ≤ γ * (w t 0 ^ 2 + w t 1 ^ 2) := by
      dsimp [μ, V]
      rw [div_mul_eq_mul_div, div_le_iff₀ hC]
      have hu := ODE.planarHurwitzLyapunov_quadForm_upper M (w t)
      nlinarith [mul_le_mul_of_nonneg_left hu hγ.le]
    dsimp [γ] at hlow_err hV_up ⊢
    linarith
  have hV0 : 2 * M.det * s ^ 2 ≤ V 0 := by
    have hw0 : w 0 = fun _ ↦ s := by simp [w, hy_sol.apply_zero, z₀]
    have hlo := ODE.planarHurwitzLyapunov_quadForm_lower M (w 0)
    rw [hw0] at hlo
    dsimp [V]; rw [hw0]; linarith
  have hV0_pos : 0 < V 0 := lt_of_lt_of_le (by positivity) hV0
  let T : ℝ := (2 * C * ε ^ 2 / V 0) / μ
  have hT : 0 ≤ T := by positivity
  have hgron := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul hV_cont hV_deriv hV_ineq hT
  have hVT : V T ≤ 2 * C * ε ^ 2 := by
    have hnorm : ‖w T‖ ≤ ε := by simpa [w, dist_eq_norm] using mem_closedBall.mp (hy_ball T hT)
    have hsq : w T 0 ^ 2 + w T 1 ^ 2 ≤ 2 * ε ^ 2 :=
      (sum_sq_le_two_mul_finTwo_norm_sq (w T)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnorm 2) (by norm_num))
    have hup : V T ≤ C * (w T 0 ^ 2 + w T 1 ^ 2) := ODE.planarHurwitzLyapunov_quadForm_upper M (w T)
    nlinarith
  have hlow : V 0 + 2 * C * ε ^ 2 ≤ V 0 * Real.exp (μ * T) := by
    rw [show V 0 + 2 * C * ε ^ 2 = V 0 * (1 + μ * T) by
      dsimp [T]; field_simp [hμ.ne', hV0_pos.ne']]
    exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (μ * T)]) hV0_pos.le
  rw [sub_zero, neg_neg] at hgron
  linarith

private lemma prod_norm_sq_le_sum_sq' (p : ℝ × ℝ) : ‖p‖ ^ 2 ≤ p.1 ^ 2 + p.2 ^ 2 := by
  change (max |p.1| |p.2|) ^ 2 ≤ p.1 ^ 2 + p.2 ^ 2
  rcases max_cases |p.1| |p.2| with ⟨hm, _⟩ | ⟨hm, _⟩ <;> rw [hm, sq_abs] <;>
    nlinarith [sq_nonneg p.1, sq_nonneg p.2]

private noncomputable def mkFinTwoCLE (p₁ p₂ q₁ q₂ : ℝ) (hdet : p₁ * q₂ - p₂ * q₁ ≠ 0) :
    (ℝ × ℝ) ≃L[ℝ] (Fin 2 → ℝ) :=
  let Δ := p₁ * q₂ - p₂ * q₁
  have hΔ : Δ ≠ 0 := hdet
  ContinuousLinearEquiv.equivOfInverse
    (ContinuousLinearMap.pi fun i : Fin 2 ↦
      if i = 0 then p₁ • ContinuousLinearMap.fst ℝ ℝ ℝ + p₂ • ContinuousLinearMap.snd ℝ ℝ ℝ
      else q₁ • ContinuousLinearMap.fst ℝ ℝ ℝ + q₂ • ContinuousLinearMap.snd ℝ ℝ ℝ)
    (((q₂ / Δ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 -
        (p₂ / Δ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).prod
      ((-q₁ / Δ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 +
        (p₁ / Δ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1))
    (fun ⟨u, v⟩ ↦ by ext <;> simp <;> field_simp [hΔ] <;> dsimp [Δ] <;> ring)
    (fun y ↦ by ext i; fin_cases i <;> simp <;> field_simp [hΔ] <;> dsimp [Δ] <;> ring)

private lemma exists_diag_cle_of_trace_pos_det_zero {M : Matrix (Fin 2) (Fin 2) ℝ}
    (htr : 0 < M.trace) (hdet : M.det = 0) :
    ∃ e : (ℝ × ℝ) ≃L[ℝ] (Fin 2 → ℝ),
      ∀ p : ℝ × ℝ, e.symm (M *ᵥ e p) = (M.trace * p.1, 0) := by
  let a := M 0 0; let b := M 0 1; let c := M 1 0; let d := M 1 1
  have htr_eq : M.trace = a + d := Matrix.trace_fin_two M
  have hdet_eq : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 0 := by rw [← Matrix.det_fin_two]; exact hdet
  by_cases hc : c ≠ 0
  · have hΔ : a * (-c) - d * c ≠ 0 := by
      have : a * (-c) - d * c = -c * (a + d) := by ring
      rw [this]; exact mul_ne_zero (neg_ne_zero.mpr hc) (by linarith)
    refine ⟨mkFinTwoCLE a d c (-c) hΔ, fun p ↦ ?_⟩
    apply (mkFinTwoCLE a d c (-c) hΔ).injective
    rw [ContinuousLinearEquiv.apply_symm_apply]
    ext i
    fin_cases i
    · simp [mkFinTwoCLE, Matrix.mulVec, dotProduct, Fin.sum_univ_two, htr_eq, a, c, d]
      linear_combination (p.2 - p.1) * hdet_eq
    · simp [mkFinTwoCLE, Matrix.mulVec, dotProduct, Fin.sum_univ_two, htr_eq, a, c, d]
      ring
  · push Not at hc
    have hc' : M 1 0 = 0 := hc
    by_cases ha : a ≠ 0
    · have ha' : M 0 0 ≠ 0 := ha
      have hd' : M 1 1 = 0 := (mul_eq_zero.mp (by rw [hc'] at hdet_eq; linarith)).resolve_left ha'
      have hΔ : (1 : ℝ) * a - (-b) * 0 ≠ 0 := by simpa using ha
      refine ⟨mkFinTwoCLE 1 (-b) 0 a hΔ, fun p ↦ ?_⟩
      apply (mkFinTwoCLE 1 (-b) 0 a hΔ).injective
      rw [ContinuousLinearEquiv.apply_symm_apply]
      ext i
      fin_cases i <;> simp [mkFinTwoCLE, Matrix.mulVec, dotProduct, Fin.sum_univ_two, htr_eq,
        a, b, d, hc', hd']; ring
    · push Not at ha
      have ha' : M 0 0 = 0 := ha
      have hd_pos : 0 < d := by linarith
      have hΔ : b * 0 - 1 * d ≠ 0 := by linarith
      refine ⟨mkFinTwoCLE b 1 d 0 hΔ, fun p ↦ ?_⟩
      apply (mkFinTwoCLE b 1 d 0 hΔ).injective
      rw [ContinuousLinearEquiv.apply_symm_apply]
      ext i
      fin_cases i <;> simp [mkFinTwoCLE, Matrix.mulVec, dotProduct, Fin.sum_univ_two, htr_eq,
        a, b, d, hc', ha']

private lemma not_isLyapunovStable_diag_pos_zero {g : ℝ × ℝ → ℝ × ℝ} {lam : ℝ}
    (hg0 : g 0 = 0)
    (hg' : HasFDerivAt g
      ((lam • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (0 : (ℝ × ℝ) →L[ℝ] ℝ)) 0)
    (hlip : ∃ U ∈ 𝓝 (0 : ℝ × ℝ), ∃ K : ℝ≥0, LipschitzOnWith K g U)
    (hlam : 0 < lam) : ¬ ODE.IsLyapunovStable g 0 := by
  intro hstab
  obtain ⟨ρ, hρ, hρ_ball⟩ := Metric.eventually_nhds_iff.mp
    ((Asymptotics.isLittleO_iff.mp hg'.isLittleO) (by positivity : 0 < lam / 8))
  obtain ⟨U, hU, K, hK⟩ := hlip
  obtain ⟨R, hR, hR_sub⟩ := Metric.mem_nhds_iff.mp hU
  let ε : ℝ := min (ρ / 2) (R / 2)
  have hε : 0 < ε := lt_min (half_pos hρ) (half_pos hR)
  have hε_ρ : ε < ρ := (min_le_left _ _).trans_lt (half_lt_self hρ)
  obtain ⟨δ, hδ, hδ_stab⟩ := hstab.2 ε hε
  let s : ℝ := min (δ / 2) (ε / 2)
  have hs : 0 < s := lt_min (half_pos hδ) (half_pos hε)
  have hy₀_norm : ‖((s, 0) : ℝ × ℝ)‖ = s := by
    change max |s| |(0 : ℝ)| = s; rw [abs_of_pos hs, abs_zero, max_eq_left hs.le]
  obtain ⟨y, hy_sol, hy_ball⟩ := ODE.exists_globalForwardODESol_of_compact_trap
    isOpen_ball (fun z hz ↦ ⟨K, ball 0 R, mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hz),
      hK.mono hR_sub⟩) (isCompact_closedBall 0 ε)
    (closedBall_subset_ball ((min_le_right _ _).trans_lt (half_lt_self hR)))
    (by rw [mem_closedBall_zero_iff, hy₀_norm]; exact (min_le_right _ _).trans (half_le_self hε.le))
    (fun T hT y hy t ht ↦ by
      have hlt := hδ_stab T hT y (by rw [hy.apply_zero]; exact hy.mono_domain (subset_univ _))
        (by rw [hy.apply_zero, sub_zero, hy₀_norm]
            exact (min_le_left _ _).trans_lt (half_lt_self hδ)) t ht
      rw [mem_closedBall_zero_iff]; rw [sub_zero] at hlt; exact hlt.le)
  let W : ℝ → ℝ := fun t ↦ (y t).1 ^ 2 - (y t).2 ^ 2
  have hW_cont : ContinuousOn (fun t ↦ -W t) (Ici 0) :=
    (((continuous_fst.comp_continuousOn hy_sol.continuousOn).pow 2).sub
      ((continuous_snd.comp_continuousOn hy_sol.continuousOn).pow 2)).neg
  have hW_deriv : ∀ t ∈ Ici 0, HasDerivWithinAt (fun r ↦ -W r)
      (-(2 * (y t).1 * (g (y t)).1 - 2 * (y t).2 * (g (y t)).2)) (Ici t) t := fun t ht ↦ by
    have h1 : HasDerivWithinAt (fun r ↦ (y r).1) (g (y t)).1 (Ici t) t :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t
        (hy_sol.hasDerivWithinAt_Ici ht)
    have h2 : HasDerivWithinAt (fun r ↦ (y r).2) (g (y t)).2 (Ici t) t :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t
        (hy_sol.hasDerivWithinAt_Ici ht)
    exact ((by simpa only [sq] using (h1.fun_mul h1).congr_deriv (by ring) :
        HasDerivWithinAt (fun r ↦ (y r).1 ^ 2) _ _ _).sub
      (by simpa only [sq] using (h2.fun_mul h2).congr_deriv (by ring) :
        HasDerivWithinAt (fun r ↦ (y r).2 ^ 2) _ _ _)).neg
  have hW_ineq : ∀ t ∈ Ici 0,
      -(2 * (y t).1 * (g (y t)).1 - 2 * (y t).2 * (g (y t)).2) ≤ -(-lam) * (-W t) := fun t ht ↦ by
    let r : ℝ × ℝ := g (y t) - (lam * (y t).1, 0)
    have hr_le : ‖r‖ ≤ (lam / 8) * ‖y t‖ := by
      simpa only [hg0, sub_zero, ContinuousLinearMap.prod_apply, smul_apply,
        ContinuousLinearMap.coe_fst', zero_apply, smul_eq_mul, r] using
        hρ_ball (y := y t) (by
          simpa [dist_eq_norm] using (mem_closedBall_zero_iff.mp (hy_ball t ht)).trans_lt hε_ρ)
    have hcr : ∀ u v : ℝ, |u| ≤ ‖y t‖ → |v| ≤ (lam / 8) * ‖y t‖ → |u * v| ≤ (lam / 8) * ‖y t‖ ^ 2 :=
      fun u v hu hv ↦ by rw [abs_mul]; nlinarith [abs_nonneg u, abs_nonneg v, norm_nonneg (y t)]
    have h1 := (abs_le.mp (hcr _ _ (le_max_left _ _) ((le_max_left _ _).trans hr_le))).1
    have h2 := (abs_le.mp (hcr _ _ (le_max_right _ _) ((le_max_right _ _).trans hr_le))).2
    rw [show (g (y t)).1 = lam * (y t).1 + r.1 by dsimp [r]; ring,
      show (g (y t)).2 = r.2 by dsimp [r]; ring]
    dsimp [W]
    nlinarith [prod_norm_sq_le_sum_sq' (y t), sq_nonneg (y t).1, sq_nonneg (y t).2]
  let T : ℝ := (ε ^ 2 / s ^ 2) / lam
  have hT : 0 ≤ T := by positivity
  have hgron := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul hW_cont hW_deriv hW_ineq hT
  have hW0 : W 0 = s ^ 2 := by dsimp [W]; rw [hy_sol.apply_zero]; ring
  have hWT : W T ≤ ε ^ 2 := by
    have h1 : |(y T).1| ≤ ε := (le_max_left _ _).trans (mem_closedBall_zero_iff.mp (hy_ball T hT))
    dsimp [W]; nlinarith [sq_abs (y T).1, abs_nonneg (y T).1, sq_nonneg (y T).2]
  have hlow : s ^ 2 + ε ^ 2 ≤ s ^ 2 * Real.exp (lam * T) := by
    rw [show s ^ 2 + ε ^ 2 = s ^ 2 * (1 + lam * T) by
      dsimp [T]; field_simp [hlam.ne', (sq_pos_of_pos hs).ne']]
    exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (lam * T)]) (sq_nonneg s)
  rw [hW0, sub_zero, neg_neg] at hgron
  nlinarith [sq_pos_of_pos hs]

private lemma not_isLyapunovStable_finTwo_of_trace_pos_det_zero
    {f : (Fin 2 → ℝ) → (Fin 2 → ℝ)} {y₀ : Fin 2 → ℝ} {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hf0 : f y₀ = 0) (hfc : ContDiffAt ℝ 1 f y₀)
    (hf' : HasFDerivAt f M.mulVecLin.toContinuousLinearMap y₀)
    (htr : 0 < M.trace) (hdet : M.det = 0) : ¬ ODE.IsLyapunovStable f y₀ := by
  obtain ⟨e, he⟩ := exists_diag_cle_of_trace_pos_det_zero htr hdet
  let f₀ : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun p ↦ f (p + y₀)
  let g : ℝ × ℝ → ℝ × ℝ := fun p ↦ e.symm (f₀ (e p))
  have hg' : HasFDerivAt g
      ((M.trace • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (0 : (ℝ × ℝ) →L[ℝ] ℝ)) 0 := by
    rw [show (M.trace • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (0 : (ℝ × ℝ) →L[ℝ] ℝ) =
        (e.symm : (Fin 2 → ℝ) →L[ℝ] (ℝ × ℝ)).comp
          (M.mulVecLin.toContinuousLinearMap.comp (e : (ℝ × ℝ) →L[ℝ] (Fin 2 → ℝ))) from
        ContinuousLinearMap.ext fun p ↦ (he p).symm]
    exact e.symm.hasFDerivAt.comp (0 : ℝ × ℝ)
      ((show HasFDerivAt f M.mulVecLin.toContinuousLinearMap (e 0 + y₀) by simpa using hf').comp
        (0 : ℝ × ℝ) ((e.hasFDerivAt (x := 0)).add_const y₀))
  have hglip : ∃ V ∈ 𝓝 (0 : ℝ × ℝ), ∃ K : ℝ≥0, LipschitzOnWith K g V := by
    obtain ⟨K, U, hU, hK⟩ := hfc.exists_lipschitzOnWith
    refine ⟨(fun p : ℝ × ℝ ↦ e p + y₀) ⁻¹' U,
      (e.continuous.add continuous_const).continuousAt.preimage_mem_nhds (by simpa using hU),
      ‖(e.symm : (Fin 2 → ℝ) →L[ℝ] (ℝ × ℝ))‖₊ * (K * ‖(e : (ℝ × ℝ) →L[ℝ] (Fin 2 → ℝ))‖₊),
      e.symm.lipschitzWith.comp_lipschitzOnWith (hK.comp
        (((isometry_add_right y₀).lipschitzWith.comp e.lipschitzWith).weaken
          (by simp)).lipschitzOnWith (Set.mapsTo_preimage _ _))⟩
  intro hstab
  have hf₀_stab : ODE.IsLyapunovStable f₀ 0 := by
    refine ⟨by simp [f₀, hf0], fun ε hε ↦ ?_⟩
    obtain ⟨δ, hδ, hδ_stab⟩ := hstab.2 ε hε
    refine ⟨δ, hδ, fun T hT x hx hx0 t ht ↦ ?_⟩
    have hx' : ODE.IsLocalForwardODESol f univ (x 0 + y₀) T (fun s ↦ x s + y₀) :=
      ⟨hx.1, rfl, fun _ _ ↦ mem_univ _, fun s hs ↦ (hx.2.2.2 s hs).add_const y₀⟩
    have hx'0 : ‖(x 0 + y₀) - y₀‖ < δ := by simpa using hx0
    simpa using hδ_stab T hT (fun s ↦ x s + y₀) hx' hx'0 t ht
  exact not_isLyapunovStable_diag_pos_zero (by simp [g, f₀, hf0]) hg' hglip htr <| by
    simpa only [g, map_zero, ContinuousLinearEquiv.symm_symm] using
      (ODE.isLyapunovStable_conj_iff e.symm f₀ 0).mpr hf₀_stab

/-- If `f : (Fin 2 → ℝ) → (Fin 2 → ℝ)` vanishes at `y₀` with Jacobian matrix `M` satisfying
`M.trace < 0` and `0 < M.det`, then `y₀` is locally asymptotically stable. -/
theorem planar_isLocallyAsymptoticallyStable_of_trace_neg_det_pos
    {f : (Fin 2 → ℝ) → (Fin 2 → ℝ)} {y₀ : Fin 2 → ℝ} {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hf0 : f y₀ = 0) (hf' : HasFDerivAt f M.mulVecLin.toContinuousLinearMap y₀)
    (htr : M.trace < 0) (hdet : 0 < M.det) :
    ODE.IsLocallyAsymptoticallyStable f y₀ :=
  ODE.isLocallyAsymptoticallyStable_finTwo_of_hasFDerivAt_hurwitz hf0 hf' htr hdet

/-- If `f : (Fin 2 → ℝ) → (Fin 2 → ℝ)` is `C¹` at `y₀`, vanishes at `y₀`, and has Jacobian matrix
`M` with `0 < M.trace ∨ M.det < 0`, then `y₀` is not Lyapunov stable. -/
theorem planar_not_isLyapunovStable_of_trace_pos_or_det_neg
    {f : (Fin 2 → ℝ) → (Fin 2 → ℝ)} {y₀ : Fin 2 → ℝ} {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hf0 : f y₀ = 0) (hfc : ContDiffAt ℝ 1 f y₀)
    (hf' : HasFDerivAt f M.mulVecLin.toContinuousLinearMap y₀)
    (hviol : 0 < M.trace ∨ M.det < 0) :
    ¬ ODE.IsLyapunovStable f y₀ := by
  rcases lt_trichotomy M.det 0 with hdet_neg | hdet_zero | hdet_pos
  · exact ODE.not_isLyapunovStable_finTwo_of_contDiffAt_det_neg hf0 hfc hf' hdet_neg
  · have htr : 0 < M.trace := hviol.resolve_right (by linarith)
    exact not_isLyapunovStable_finTwo_of_trace_pos_det_zero hf0 hfc hf' htr hdet_zero
  · have htr : 0 < M.trace := hviol.resolve_right (by linarith)
    exact not_isLyapunovStable_finTwo_of_trace_pos_det_pos hf0 hfc hf' htr hdet_pos

/-- If `f : (Fin 2 → ℝ) → (Fin 2 → ℝ)` is `C¹` at `y₀`, vanishes at `y₀`, and has Jacobian matrix
`M` with `0 < M.trace ∨ M.det < 0`, then `y₀` is not locally asymptotically stable. -/
theorem planar_not_isLocallyAsymptoticallyStable_of_trace_pos_or_det_neg
    {f : (Fin 2 → ℝ) → (Fin 2 → ℝ)} {y₀ : Fin 2 → ℝ} {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hf0 : f y₀ = 0) (hfc : ContDiffAt ℝ 1 f y₀)
    (hf' : HasFDerivAt f M.mulVecLin.toContinuousLinearMap y₀)
    (hviol : 0 < M.trace ∨ M.det < 0) :
    ¬ ODE.IsLocallyAsymptoticallyStable f y₀ := fun h ↦
  planar_not_isLyapunovStable_of_trace_pos_or_det_neg hf0 hfc hf' hviol h.isLyapunovStable

/-- Trace of a symmetric `2 × 2` real matrix `[[a, b], [b, a]]` expressed as the sum of its
parallel and transverse eigenvalues `(a + b) + (a - b)`. -/
theorem symmMatrix_finTwo_trace (a b : ℝ) :
    (Matrix.of fun i j : Fin 2 ↦ if i = j then a else b).trace = (a + b) + (a - b) := by
  rw [Matrix.trace_fin_two]
  simp only [Matrix.of_apply, Fin.isValue, ↓reduceIte]
  ring

/-- Determinant of a symmetric `2 × 2` real matrix `[[a, b], [b, a]]` expressed as the product of
its parallel and transverse eigenvalues `(a + b) * (a - b)`. -/
theorem symmMatrix_finTwo_det (a b : ℝ) :
    (Matrix.of fun i j : Fin 2 ↦ if i = j then a else b).det = (a + b) * (a - b) := by
  rw [Matrix.det_fin_two]
  simp only [Matrix.of_apply, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero]
  ring

/-- Linearized asymptotic stability at an equilibrium `y₀` with symmetric `2 × 2` Jacobian
`[[a, b], [b, a]]` when both eigenvalues `λPar = a + b` and `λPerp = a - b` are strictly
negative. -/
theorem planar_symm_isLocallyAsymptoticallyStable
    {f : (Fin 2 → ℝ) → (Fin 2 → ℝ)} {y₀ : Fin 2 → ℝ} {a b : ℝ}
    (hf0 : f y₀ = 0)
    (hf' : HasFDerivAt f
      (Matrix.of fun i j : Fin 2 ↦ if i = j then a else b).mulVecLin.toContinuousLinearMap y₀)
    (hPar : a + b < 0) (hPerp : a - b < 0) :
    ODE.IsLocallyAsymptoticallyStable f y₀ := by
  refine planar_isLocallyAsymptoticallyStable_of_trace_neg_det_pos hf0 hf' ?_ ?_
  · rw [symmMatrix_finTwo_trace]
    linarith
  · rw [symmMatrix_finTwo_det]
    exact mul_pos_of_neg_of_neg hPar hPerp

/-- Linearized Lyapunov instability at a `C¹` equilibrium `y₀` with symmetric `2 × 2` Jacobian
`[[a, b], [b, a]]` when either eigenvalue `λPar = a + b` or `λPerp = a - b` is strictly
positive. -/
theorem planar_symm_not_isLyapunovStable
    {f : (Fin 2 → ℝ) → (Fin 2 → ℝ)} {y₀ : Fin 2 → ℝ} {a b : ℝ}
    (hf0 : f y₀ = 0) (hfc : ContDiffAt ℝ 1 f y₀)
    (hf' : HasFDerivAt f
      (Matrix.of fun i j : Fin 2 ↦ if i = j then a else b).mulVecLin.toContinuousLinearMap y₀)
    (hviol : 0 < a + b ∨ 0 < a - b) :
    ¬ ODE.IsLyapunovStable f y₀ := by
  refine planar_not_isLyapunovStable_of_trace_pos_or_det_neg hf0 hfc hf' ?_
  rw [symmMatrix_finTwo_trace, symmMatrix_finTwo_det]
  rcases hviol with hPar | hPerp
  · rcases le_or_gt 0 (a - b) with hPerp_nn | hPerp_neg
    · exact Or.inl (by linarith)
    · exact Or.inr (mul_neg_of_pos_of_neg hPar hPerp_neg)
  · rcases le_or_gt 0 (a + b) with hPar_nn | hPar_neg
    · exact Or.inl (by linarith)
    · exact Or.inr (mul_neg_of_neg_of_pos hPar_neg hPerp)

/-- Linearized local asymptotic instability at a `C¹` equilibrium `y₀` with symmetric `2 × 2`
Jacobian `[[a, b], [b, a]]` when either `λPar = a + b > 0` or `λPerp = a - b > 0`. -/
theorem planar_symm_not_isLocallyAsymptoticallyStable
    {f : (Fin 2 → ℝ) → (Fin 2 → ℝ)} {y₀ : Fin 2 → ℝ} {a b : ℝ}
    (hf0 : f y₀ = 0) (hfc : ContDiffAt ℝ 1 f y₀)
    (hf' : HasFDerivAt f
      (Matrix.of fun i j : Fin 2 ↦ if i = j then a else b).mulVecLin.toContinuousLinearMap y₀)
    (hviol : 0 < a + b ∨ 0 < a - b) :
    ¬ ODE.IsLocallyAsymptoticallyStable f y₀ := fun h ↦
  planar_symm_not_isLyapunovStable hf0 hfc hf' hviol h.isLyapunovStable

end PlanarODE

/-! ### 3. Coordinatewise Derivative, Smoothness, and Invariance Helpers -/

section PlanarCalculusAndInvariance

/-- Construct `HasFDerivAt` for `f : (Fin 2 → ℝ) → (Fin 2 → ℝ)` with an arbitrary `2 × 2` matrix
`M` from the coordinatewise Fréchet derivatives of `f · 0` and `f · 1`. -/
theorem hasFDerivAt_finTwo_matrix
    {f : (Fin 2 → ℝ) → (Fin 2 → ℝ)} {y₀ : Fin 2 → ℝ} (M : Matrix (Fin 2) (Fin 2) ℝ)
    (hf0 : HasFDerivAt (fun y : Fin 2 → ℝ ↦ f y 0)
      (M 0 0 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 +
       M 0 1 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1) y₀)
    (hf1 : HasFDerivAt (fun y : Fin 2 → ℝ ↦ f y 1)
      (M 1 0 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 +
       M 1 1 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1) y₀) :
    HasFDerivAt f M.mulVecLin.toContinuousLinearMap y₀ := by
  have hpi : HasFDerivAt f
      (ContinuousLinearMap.pi fun i : Fin 2 ↦
        if i = 0 then
          M 0 0 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 +
            M 0 1 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1
        else
          M 1 0 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 +
            M 1 1 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1) y₀ :=
    hasFDerivAt_pi.mpr fun i ↦ by
      fin_cases i
      · exact hf0
      · exact hf1
  have heq :
      (ContinuousLinearMap.pi fun i : Fin 2 ↦
        if i = 0 then
          M 0 0 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 +
            M 0 1 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1
        else
          M 1 0 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 +
            M 1 1 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1) =
      M.mulVecLin.toContinuousLinearMap := by
    refine ContinuousLinearMap.ext fun v ↦ ?_
    ext i
    fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rwa [heq] at hpi

/-- Construct `HasFDerivAt` for `f : (Fin 2 → ℝ) → (Fin 2 → ℝ)` with Jacobian matrix built from the
four partial derivatives `a₀₀, a₀₁, a₁₀, a₁₁` at `y₀`. -/
theorem hasFDerivAt_finTwo_of_coords
    {f : (Fin 2 → ℝ) → (Fin 2 → ℝ)} {y₀ : Fin 2 → ℝ} {a₀₀ a₀₁ a₁₀ a₁₁ : ℝ}
    (hf0 : HasFDerivAt (fun y : Fin 2 → ℝ ↦ f y 0)
      (a₀₀ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 +
       a₀₁ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1) y₀)
    (hf1 : HasFDerivAt (fun y : Fin 2 → ℝ ↦ f y 1)
      (a₁₀ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 +
       a₁₁ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1) y₀) :
    HasFDerivAt f
      (Matrix.of fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then a₀₀ else a₀₁)
        else (if j = 0 then a₁₀ else a₁₁)).mulVecLin.toContinuousLinearMap y₀ :=
  hasFDerivAt_finTwo_matrix _
    (by simpa using hf0) (by simpa using hf1)

/-- Construct `HasFDerivAt` for `f : (Fin 2 → ℝ) → (Fin 2 → ℝ)` with symmetric `2 × 2` Jacobian
`Matrix.of fun i j : Fin 2 ↦ if i = j then a else b` from coordinatewise derivatives. -/
theorem hasFDerivAt_finTwo_symm_of_coords
    {f : (Fin 2 → ℝ) → (Fin 2 → ℝ)} {y₀ : Fin 2 → ℝ} {a b : ℝ}
    (hf0 : HasFDerivAt (fun y : Fin 2 → ℝ ↦ f y 0)
      (a • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 +
       b • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1) y₀)
    (hf1 : HasFDerivAt (fun y : Fin 2 → ℝ ↦ f y 1)
      (b • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 +
       a • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1) y₀) :
    HasFDerivAt f
      (Matrix.of fun i j : Fin 2 ↦ if i = j then a else b).mulVecLin.toContinuousLinearMap y₀ :=
  hasFDerivAt_finTwo_matrix _
    (by simpa using hf0) (by simpa using hf1)

/-- `C^n` smoothness of `f : (Fin 2 → ℝ) → (Fin 2 → ℝ)` from `C^n` smoothness of its two
coordinate functions `f · 0` and `f · 1`. -/
theorem contDiff_finTwo_of_coords {n : WithTop ℕ∞} {f : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (hf0 : ContDiff ℝ n fun y : Fin 2 → ℝ ↦ f y 0)
    (hf1 : ContDiff ℝ n fun y : Fin 2 → ℝ ↦ f y 1) :
    ContDiff ℝ n f :=
  contDiff_pi.mpr fun i ↦ by fin_cases i <;> [exact hf0; exact hf1]

/-- Local `C^n` smoothness of `f : (Fin 2 → ℝ) → (Fin 2 → ℝ)` at `y₀` from local `C^n`
smoothness of its two coordinate functions `f · 0` and `f · 1` at `y₀`. -/
theorem contDiffAt_finTwo_of_coords {n : WithTop ℕ∞} {f : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    {y₀ : Fin 2 → ℝ}
    (hf0 : ContDiffAt ℝ n (fun y : Fin 2 → ℝ ↦ f y 0) y₀)
    (hf1 : ContDiffAt ℝ n (fun y : Fin 2 → ℝ ↦ f y 1) y₀) :
    ContDiffAt ℝ n f y₀ :=
  contDiffAt_pi.mpr fun i ↦ by fin_cases i <;> [exact hf0; exact hf1]

/-- Smoothness of the first coordinate projection `y ↦ y 0` on `Fin 2 → ℝ`. -/
theorem contDiff_finTwo_coord_zero {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun y : Fin 2 → ℝ ↦ y 0) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).contDiff

/-- Smoothness of the second coordinate projection `y ↦ y 1` on `Fin 2 → ℝ`. -/
theorem contDiff_finTwo_coord_one {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun y : Fin 2 → ℝ ↦ y 1) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).contDiff

/-- Fréchet derivative of the first coordinate projection `y ↦ y 0` on `Fin 2 → ℝ`. -/
theorem hasFDerivAt_finTwo_coord_zero (y₀ : Fin 2 → ℝ) :
    HasFDerivAt (fun y : Fin 2 → ℝ ↦ y 0)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0) y₀ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt

/-- Fréchet derivative of the second coordinate projection `y ↦ y 1` on `Fin 2 → ℝ`. -/
theorem hasFDerivAt_finTwo_coord_one (y₀ : Fin 2 → ℝ) :
    HasFDerivAt (fun y : Fin 2 → ℝ ↦ y 1)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1) y₀ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt

private lemma lower_barrier_Ici_of_locallyLipschitzOn {v : ℝ → ℝ}
    (hv : LocallyLipschitzOn univ v) {a : ℝ} (ha : 0 ≤ v a)
    {x : ℝ → ℝ} (hx : ODE.IsGlobalForwardODESol v univ (x 0) x) (hx0 : a ≤ x 0) :
    ∀ t ≥ 0, a ≤ x t := by
  intro t ht
  by_contra hlt
  push Not at hlt
  let S : Set ℝ := {s ∈ Icc 0 t | a ≤ x s}
  have hx_cont : ContinuousOn x (Icc 0 t) := hx.continuousOn.mono Icc_subset_Ici_self
  have hS_closed : IsClosed {s ∈ Icc 0 t | x s ∈ Ici a} :=
    hx_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hs_mem : sSup S ∈ S := hS_closed.csSup_mem ⟨0, ⟨le_rfl, ht⟩, hx0⟩
    ⟨t, fun _ hs ↦ hs.1.2⟩
  set s : ℝ := sSup S
  have hs_lt : s < t := lt_of_le_of_ne hs_mem.1.2 fun hst ↦ by
    have hxa := hs_mem.2
    rw [hst] at hxa
    linarith
  have hx_lt_Ioo : ∀ τ ∈ Ioo s t, x τ < a := fun τ hτ ↦ by
    by_contra hge
    push Not at hge
    exact not_le_of_gt hτ.1 (le_csSup ⟨t, fun _ hr ↦ hr.1.2⟩
      ⟨⟨hs_mem.1.1.trans hτ.1.le, hτ.2.le⟩, hge⟩)
  have hxs_le : x s ≤ a := by
    have hlim : Tendsto x (𝓝[>] s) (𝓝 (x s)) :=
      (hx.continuousOn s hs_mem.1.1).mono_left
        (nhdsWithin_mono s fun _ (h : _ ∈ Ioi s) ↦ hs_mem.1.1.trans h.le)
    refine le_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT hs_lt] with τ hτ
    exact (hx_lt_Ioo τ hτ).le
  have hxs_eq : x s = a := le_antisymm hxs_le hs_mem.2
  rcases eq_or_lt_of_le ha with hva0 | hva_pos
  · have hy : ODE.IsGlobalForwardODESol v univ a (fun τ ↦ x (τ + s)) := by
      simpa [hxs_eq] using hx.shift hs_mem.1.1
    have hz : ODE.IsGlobalForwardODESol v univ a (fun _ ↦ a) :=
      ⟨rfl, fun _ _ ↦ mem_univ _, fun τ _ ↦ by
        rw [← hva0]
        exact hasDerivWithinAt_const τ (Ici 0) a⟩
    have heq := ODE.eqOn_Ici_of_locallyLipschitzOn hv hy hz (sub_nonneg.mpr hs_lt.le)
    simp only [sub_add_cancel] at heq
    linarith
  · have hslope : Tendsto (slope x s) (𝓝[>] s) (𝓝 (v a)) := by
      have hd := (hx.hasDerivWithinAt_Ici hs_mem.1.1).mono Ioi_subset_Ici_self
      rw [hxs_eq, hasDerivWithinAt_iff_tendsto_slope, show Ioi s \ {s} = Ioi s by ext; simp] at hd
      exact hd
    have hev : ∀ᶠ τ in 𝓝[>] s, 0 < slope x s τ :=
      hslope.eventually (Ioi_mem_nhds hva_pos)
    obtain ⟨τ, hτ_pos, hτ_Ioo⟩ := (hev.and (Ioo_mem_nhdsGT hs_lt)).exists
    rw [slope_def_module, smul_eq_mul, hxs_eq] at hτ_pos
    have hsub_pos : 0 < τ - s := sub_pos.mpr hτ_Ioo.1
    have hxa_pos : 0 < x τ - a := (mul_pos_iff_of_pos_left (inv_pos.mpr hsub_pos)).mp hτ_pos
    linarith [hx_lt_Ioo τ hτ_Ioo]

/-- A closed interval `[a, b]` is positively invariant for a locally Lipschitz scalar ODE `x' = v x`
whenever `0 ≤ v a` and `v b ≤ 0`. -/
theorem isPositivelyInvariant_Icc_of_locallyLipschitzOn {v : ℝ → ℝ}
    (hv : LocallyLipschitzOn univ v) {a b : ℝ} (ha : 0 ≤ v a) (hb : v b ≤ 0) :
    ODE.IsPositivelyInvariant v (Icc a b) := by
  intro x hx hx0 t ht
  refine ⟨lower_barrier_Ici_of_locallyLipschitzOn hv ha hx hx0.1 t ht, ?_⟩
  let w : ℝ → ℝ := fun u ↦ -v (-u)
  have hw : LocallyLipschitzOn univ w := fun u _ ↦ by
    obtain ⟨K, U, hU, hK⟩ := hv (mem_univ (-u))
    rw [nhdsWithin_univ] at hU
    refine ⟨K, Neg.neg ⁻¹' U,
      by rw [nhdsWithin_univ]; exact continuous_neg.continuousAt.preimage_mem_nhds hU,
      LipschitzOnWith.of_dist_le_mul fun p hp q hq ↦ ?_⟩
    change dist (-v (-p)) (-v (-q)) ≤ K * dist p q
    rw [dist_neg_neg, ← dist_neg_neg p q]
    exact hK.dist_le_mul (-p) hp (-q) hq
  let y : ℝ → ℝ := fun s ↦ -x s
  have hy : ODE.IsGlobalForwardODESol w univ (-x 0) y := by
    refine ⟨rfl, fun _ _ ↦ mem_univ _, fun s hs ↦ ?_⟩
    have hneg : HasDerivWithinAt (fun s ↦ -x s) (-v (x s)) (Ici 0) s :=
      (hx.hasDerivWithinAt hs).neg
    simpa only [y, w, neg_neg] using hneg
  have hlow := lower_barrier_Ici_of_locallyLipschitzOn hw (a := -b)
    (by simp [w, hb]) hy (neg_le_neg hx0.2) t ht
  linarith

/-- The symmetric diagonal `{y : Fin 2 → ℝ | y 0 = y 1}` is positively invariant for any locally
Lipschitz planar vector field `f : (Fin 2 → ℝ) → (Fin 2 → ℝ)` that commutes with coordinate swap. -/
theorem isPositivelyInvariant_finTwo_diag {f : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (hf : LocallyLipschitzOn univ f)
    (hsymm : ∀ y : Fin 2 → ℝ,
      f (fun i ↦ if i = 0 then y 1 else y 0) = fun i ↦ if i = 0 then f y 1 else f y 0) :
    ODE.IsPositivelyInvariant f {y : Fin 2 → ℝ | y 0 = y 1} := by
  intro x hx hx0 t ht
  have hx0' : x 0 0 = x 0 1 := hx0
  let swapL : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
    ContinuousLinearMap.pi fun i : Fin 2 ↦
      if i = 0 then ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1
      else ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0
  let y : ℝ → Fin 2 → ℝ := fun s ↦ swapL (x s)
  have hy0 : y 0 = x 0 := by
    ext i
    fin_cases i <;> simp [y, swapL, hx0']
  have hy : ODE.IsGlobalForwardODESol f univ (x 0) y := by
    refine ⟨hy0, fun _ _ ↦ mem_univ _, fun s hs ↦ ?_⟩
    have hd := swapL.hasFDerivAt.comp_hasDerivWithinAt s (hx.hasDerivWithinAt hs)
    have hys : y s = fun i ↦ if i = 0 then x s 1 else x s 0 := by
      ext i
      fin_cases i <;> rfl
    have hfy : swapL (f (x s)) = f (y s) := by
      rw [hys, hsymm (x s)]
      ext i
      fin_cases i <;> simp [swapL]
    rwa [hfy] at hd
  have heq := ODE.eqOn_Ici_of_locallyLipschitzOn hf hy hx ht
  have h1 : y t 0 = x t 0 := congrFun heq 0
  simpa [y, swapL, eq_comm] using h1

end PlanarCalculusAndInvariance

end Papers.arxiv_2410_15330

end
