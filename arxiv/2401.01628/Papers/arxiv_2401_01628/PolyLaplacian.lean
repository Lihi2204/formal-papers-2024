module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sajal Chakroborty, Ram Iyer, A. Alexandre
   Trindade, "On the use of the M-quantiles for outlier detection in multivariate data",
   arXiv:2401.01628, https://arxiv.org/abs/2401.01628. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_01628.Defs
public import Papers.arxiv_2401_01628.SingularKernels
public import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Basic

import PaperLib.Analysis.PDE.NewtonianPotentialPoisson
import PaperLib.Analysis.PDE.NewtonianPotentialW2p
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.DistributionalLaplacian
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Hessian
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Potential
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Poly-Laplacian Identities, Counterexamples, and Sharp Repairs

Formalization of Theorem 3.6, eq. `\ref{eq: final polyharmonic}`, and
Corollary 1 of Sajal Chakroborty, Ram Iyer, and A. Alexandre Trindade,
*On the use of the M-quantiles for outlier detection in multivariate data* (`arXiv:2401.01628`),
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2401_01628.singularKernelIntegral_pos`: positivity of `G_k(ρ, s)` for
  `0 ≤ k ≤ d - 1`.
- `Papers.arxiv_2401_01628.polyLaplacian_kFunction`,
  `Papers.arxiv_2401_01628.polyLaplacian_kFunction_literal_of_le_two`,
  `Papers.arxiv_2401_01628.polyLaplacian_kFunction_top`: sharp poly-Laplacian formula
  `Δ^j f_μ(s) = truePolyLaplacianCoeff d j * G_{2j-1}(ρ, s)` for `1 ≤ j ≤ (d - 1) / 2`, agreement
  with `polyLaplacianCoeff` for `j ≤ 2`, and the top-order identity (`eq: final polyharmonic`).
- `Papers.arxiv_2401_01628.polyLaplacian_kFunction_ne_paper_of_ge_three`,
  `Papers.arxiv_2401_01628.theorem_three_six_counterexample_dim_seven`: refutation of the
  literal paper constant `polyLaplacianCoeff d j` for all `j ≥ 3` (`d ≥ 7`), with an explicit
  smooth compactly supported PDF in dimension `7`.
- `Papers.arxiv_2401_01628.polyLaplacian_top_eq_newtonianKernel_integral`: Newtonian potential
  representation `Δ^N f_μ = -trueAlphaCoeff d * (G_d ⋆ ρ)`.
- `Papers.arxiv_2401_01628.integral_polyLaplacian_mul_laplacian`: global weak/distributional
  identity `∫ Δ^N f_μ(s) Δφ(s) ds = trueAlphaCoeff d * ∫ ρ(x) φ(x) dx` for all `IsBoundedPdf`.
- `Papers.arxiv_2401_01628.polyLaplacian_succ_top_of_contDiffAt`,
  `Papers.arxiv_2401_01628.polyLaplacian_succ_top_of_contDiff`: pointwise identities
  `Δ^{(d+1)/2} f_μ(s) = trueAlphaCoeff d * ρ(s)` at points of `C²` regularity of `ρ`.
- `Papers.arxiv_2401_01628.ae_differentiableAt_fderiv_and_polyLaplacian_succ_top`,
  `Papers.arxiv_2401_01628.ae_polyLaplacian_succ_top`: unconditional almost-everywhere
  identity `Δ^{(d+1)/2} f_μ(s) = trueAlphaCoeff d * ρ(s)` for all `IsBoundedPdf` (without any
  smoothness assumption, via Calderón–Zygmund `W^{2,p}_loc` and Calderón differentiability).
- `Papers.arxiv_2401_01628.polyLaplacian_succ_top_ne_paper_of_contDiffAt_pos`,
  `Papers.arxiv_2401_01628.not_ae_polyLaplacian_succ_top_paper`,
  `Papers.arxiv_2401_01628.corollary_three_seven_counterexample_dim_three`,
  `Papers.arxiv_2401_01628.corollary_three_seven_counterexample_of_odd`: refutation of
  `paperAlphaCoeff d` in all odd dimensions `d ≥ 3` for arbitrary bounded PDFs and explicit
  normalized smooth bump densities.

## Source correspondence

- `Main.tex` (`arXiv:2401.01628`), Section 3 (Theorem 3.6 /
  `\label{Theorem}`, Corollary 1 / `\label{corollary}`, `\ref{eq: final polyharmonic}`),
  Section 5 (proof of Theorem 3.6), and Section 6 (proof of Corollary 1).

## Formalization notes

- In `Main.tex:684` (Theorem 3.6), the scalar factor omits `(2j - 3)!!` for `j ≥ 3` (`d ≥ 7`).
- In `Main.tex:695–698` (Corollary 1), `paperAlphaCoeff d` has the opposite
  sign `(-1)^(N-1)` instead of `(-1)^N` and omits `(d - 4)!!` for `d ≥ 7`; with
  `trueAlphaCoeff d`, the identity holds both globally in weak form and almost everywhere
  unconditionally for every `IsBoundedPdf d ρ` (via
  `PaperLib.PDE.ae_laplacian_newtonianKernel_integral`), and pointwise everywhere where `ρ` is
  locally `C²`.
-/

public section

namespace Papers.arxiv_2401_01628

open MeasureTheory Metric Set Filter InnerProductSpace
open scoped Topology InnerProductSpace BigOperators Laplacian ContDiff Convolution

/-! ### Auxiliary Calculus and Newtonian Kernel Helpers -/

private theorem ae_ne_point_poly {d : ℕ} (hd : 1 ≤ d) (s : EuclideanSpace ℝ (Fin d)) :
    ∀ᵐ x : EuclideanSpace ℝ (Fin d), s ≠ x := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton s)] with x hx hsx
  exact hx (Set.mem_singleton_iff.mpr hsx.symm)

private theorem laplacian_const_mul_of_nhds {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {g : E → ℝ} {s : E} (c : ℝ)
    (hg_diff : ∀ᶠ y in 𝓝 s, DifferentiableAt ℝ g y)
    (hg'_diff : DifferentiableAt ℝ (fderiv ℝ g) s) :
    Δ (fun y ↦ c * g y) s = c * Δ g s := by
  have hf : fderiv ℝ (fun y ↦ c * g y) =ᶠ[𝓝 s] fun y ↦ c • fderiv ℝ g y :=
    hg_diff.mono fun y hy ↦ (hy.hasFDerivAt.const_mul c).fderiv
  have hf' : fderiv ℝ (fun y ↦ c • fderiv ℝ g y) s = c • fderiv ℝ (fderiv ℝ g) s :=
    (hg'_diff.hasFDerivAt.const_smul c).fderiv
  rw [TauCeti.laplacian_eq_traceL, hf.fderiv_eq, hf',
    TauCeti.traceL.map_smul, smul_eq_mul, ← TauCeti.laplacian_eq_traceL]

private theorem laplacian_add_of_nhds {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {u₁ u₂ : E → ℝ} {s : E}
    (hu₁ : ∀ᶠ y in 𝓝 s, DifferentiableAt ℝ u₁ y) (hu₂ : ∀ᶠ y in 𝓝 s, DifferentiableAt ℝ u₂ y)
    (hu₁' : DifferentiableAt ℝ (fderiv ℝ u₁) s) (hu₂' : DifferentiableAt ℝ (fderiv ℝ u₂) s) :
    Δ (fun y ↦ u₁ y + u₂ y) s = Δ u₁ s + Δ u₂ s := by
  have hf : fderiv ℝ (fun y ↦ u₁ y + u₂ y) =ᶠ[𝓝 s] fun y ↦ fderiv ℝ u₁ y + fderiv ℝ u₂ y := by
    filter_upwards [hu₁, hu₂] with y hy₁ hy₂
    exact (hy₁.hasFDerivAt.add hy₂.hasFDerivAt).fderiv
  have hf' : fderiv ℝ (fun y ↦ fderiv ℝ u₁ y + fderiv ℝ u₂ y) s =
      fderiv ℝ (fderiv ℝ u₁) s + fderiv ℝ (fderiv ℝ u₂) s :=
    (hu₁'.hasFDerivAt.add hu₂'.hasFDerivAt).fderiv
  rw [TauCeti.laplacian_eq_traceL, hf.fderiv_eq, hf',
    map_add, ← TauCeti.laplacian_eq_traceL, ← TauCeti.laplacian_eq_traceL]

private theorem volume_real_unitBall_eq (d : ℕ) (hd : 1 ≤ d) :
    volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) =
      Real.pi ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2 + 1) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  rw [Measure.real_def, EuclideanSpace.volume_ball (Fin d) 0 1, ENNReal.ofReal_one, one_pow,
    one_mul, Fintype.card_fin, ENNReal.toReal_ofReal (by positivity), Real.sqrt_eq_rpow,
    ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le]
  congr 2; ring

private noncomputable def ballKernelConst (d : ℕ) : ℝ :=
  (d : ℝ) * ((d : ℝ) - 2) * Real.pi ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2 + 1)

private theorem ballKernelConst_pos {d : ℕ} (hd : 3 ≤ d) : 0 < ballKernelConst d := by
  have hd_real : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hsub : 0 < (d : ℝ) - 2 := by linarith
  have hgam : 0 < Real.Gamma ((d : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hpi : 0 < Real.pi ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos Real.pi_pos _
  dsimp [ballKernelConst]; positivity

private theorem newtonianKernel_eq_rpow {d : ℕ} (hd : 3 ≤ d) (z : EuclideanSpace ℝ (Fin d)) :
    TauCeti.newtonianKernel d z = (ballKernelConst d)⁻¹ * ‖z‖ ^ (2 - (d : ℝ)) := by
  rw [TauCeti.newtonianKernel_def, volume_real_unitBall_eq d (by omega)]
  dsimp [ballKernelConst]; ring

private theorem newtonianKernel_eq_inv_pow {d : ℕ} (hd : 3 ≤ d) (z : EuclideanSpace ℝ (Fin d)) :
    TauCeti.newtonianKernel d z = (ballKernelConst d)⁻¹ * (‖z‖ ^ (d - 2))⁻¹ := by
  rw [newtonianKernel_eq_rpow hd,
    show 2 - (d : ℝ) = -((d - 2 : ℕ) : ℝ) by rw [Nat.cast_sub (by omega)]; ring,
    Real.rpow_neg (norm_nonneg z), Real.rpow_natCast]

private theorem measurable_newtonianKernel (d : ℕ) : Measurable (TauCeti.newtonianKernel d) := by
  rw [show TauCeti.newtonianKernel d = fun z : EuclideanSpace ℝ (Fin d) ↦
    ((d : ℝ) * ((d : ℝ) - 2) *
      volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1))⁻¹ * ‖z‖ ^ (2 - (d : ℝ))
    from funext (TauCeti.newtonianKernel_def d)]
  fun_prop

private theorem newtonianKernel_nonneg {d : ℕ} (hd : 3 ≤ d) (z : EuclideanSpace ℝ (Fin d)) :
    0 ≤ TauCeti.newtonianKernel d z := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  · exact (TauCeti.newtonianKernel_pos d hd hz).le

private theorem integrable_newtonianKernel_mul_pdf {d : ℕ} (hd : 3 ≤ d)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ : IsBoundedPdf d ρ) (s : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun x ↦ TauCeti.newtonianKernel d (s - x) * ρ x) volume := by
  have hint := integrable_singularKernel (by omega) hρ (k := d - 2) (by omega) s
  simpa [newtonianKernel_eq_inv_pow hd, mul_assoc] using hint.const_mul (ballKernelConst d)⁻¹

private theorem contDiffBump_normed_isBoundedPdf (d : ℕ) :
    let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) := ⟨1, 2, zero_lt_one, one_lt_two⟩
    let ρ : EuclideanSpace ℝ (Fin d) → ℝ := b.normed volume
    ContDiff ℝ ∞ ρ ∧ HasCompactSupport ρ ∧ IsBoundedPdf d ρ := by
  intro b ρ
  exact ⟨(b.contDiff_normed (n := ⊤)).of_le (by simp), b.hasCompactSupport_normed,
    ⟨b.continuous_normed.aestronglyMeasurable, ae_of_all _ b.nonneg_normed,
      ⟨1 / volume.real (closedBall (0 : EuclideanSpace ℝ (Fin d)) b.rIn), by positivity,
        ae_of_all _ (b.normed_le_div_measure_closedBall_rIn volume)⟩,
      b.integral_normed⟩⟩

/-! ### Positivity of Singular Kernel Integrals and Theorem 3.6 -/

/-- For every bounded probability density `ρ` on `ℝ^d` (`d ≥ 1`) and `0 ≤ k ≤ d - 1`, the
singular kernel integral `G_k(ρ, s)` is strictly positive at every `s ∈ ℝ^d`. -/
theorem singularKernelIntegral_pos {d : ℕ} (hd : 1 ≤ d)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ : IsBoundedPdf d ρ)
    {k : ℕ} (hk : k ≤ d - 1) (s : EuclideanSpace ℝ (Fin d)) :
    0 < singularKernelIntegral ρ k s := by
  have hnonneg : ∀ᵐ x, 0 ≤ (‖s - x‖ ^ k)⁻¹ * ρ x :=
    hρ.nonneg.mono fun _ hx0 ↦ mul_nonneg (inv_nonneg.mpr (pow_nonneg (norm_nonneg _) _)) hx0
  have hint := integrable_singularKernel hd hρ hk s
  by_contra hnot
  rw [singularKernelIntegral_def] at hnot
  have hae_zero : (fun x ↦ (‖s - x‖ ^ k)⁻¹ * ρ x) =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hnonneg hint).mp
      (le_antisymm (le_of_not_gt hnot) (integral_nonneg_of_ae hnonneg))
  have hρ_zero : ρ =ᵐ[volume] 0 := by
    filter_upwards [hae_zero, ae_ne_point_poly hd s] with x hx hsx
    exact (mul_eq_zero.mp hx).resolve_left
      (inv_ne_zero (pow_ne_zero _ (norm_pos_iff.mpr (sub_ne_zero.mpr hsx)).ne'))
  linarith [hρ.integral_eq_one, show ∫ x, ρ x = 0 by simp [integral_congr_ae hρ_zero]]

private theorem polyLaplacian_kFunction_aux {d : ℕ} (hd : 3 ≤ d)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ : IsBoundedPdf d ρ) :
    ∀ j : ℕ, 1 ≤ j → j ≤ (d - 1) / 2 → ∀ s : EuclideanSpace ℝ (Fin d),
      polyLaplacian j (kFunction (pdfMeasure d ρ)) s =
        truePolyLaplacianCoeff d j * singularKernelIntegral ρ (2 * j - 1) s := by
  intro j; induction j with
  | zero => intro hj1; omega
  | succ j ih =>
    intro _ hjd s
    rcases eq_or_lt_of_le (by omega : 1 ≤ j + 1) with hj_eq | hj_gt
    · have hj0 : j = 0 := by omega
      subst hj0
      simpa [polyLaplacian_succ, polyLaplacian_zero, truePolyLaplacianCoeff_one] using
        laplacian_kFunction hd hρ s
    · have hj1 : 1 ≤ j := by omega
      have hk_le3 : 2 * j - 1 ≤ d - 3 := by omega
      have hfun : polyLaplacian j (kFunction (pdfMeasure d ρ)) =
          fun y ↦ truePolyLaplacianCoeff d j * singularKernelIntegral ρ (2 * j - 1) y :=
        funext (ih hj1 (by omega))
      rw [polyLaplacian_succ, hfun,
        laplacian_const_mul_of_nhds _ (Eventually.of_forall fun y ↦
          (hasFDerivAt_singularKernelIntegral hd hρ (by omega) y).differentiableAt)
          (hasFDerivAt_fderiv_singularKernelIntegral hd hρ hk_le3 s).differentiableAt,
        laplacian_singularKernelIntegral hd hρ hk_le3 s,
        show 2 * j - 1 + 2 = 2 * (j + 1) - 1 by omega,
        show ((2 * j - 1 : ℕ) : ℝ) = 2 * (j : ℝ) - 1 by
          rw [Nat.cast_sub (by omega)]; push_cast; ring,
        ← mul_assoc, truePolyLaplacianCoeff_succ d hj1]
      ring

/-- **Theorem 3.6 (`\label{Theorem}`, sharp repair)**: For every `d ≥ 3`, every bounded PDF `ρ`
on `ℝ^d`, every `1 ≤ j ≤ (d - 1) / 2`, and every `s ∈ ℝ^d`,
`Δ^j f_μ(s) = truePolyLaplacianCoeff d j * G_{2j-1}(ρ, s)`. -/
theorem polyLaplacian_kFunction {d : ℕ} (hd : 3 ≤ d)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ : IsBoundedPdf d ρ)
    {j : ℕ} (hj1 : 1 ≤ j) (hjd : j ≤ (d - 1) / 2) (s : EuclideanSpace ℝ (Fin d)) :
    polyLaplacian j (kFunction (pdfMeasure d ρ)) s =
      truePolyLaplacianCoeff d j * singularKernelIntegral ρ (2 * j - 1) s :=
  polyLaplacian_kFunction_aux hd hρ j hj1 hjd s

/-- For `1 ≤ j ≤ 2` and `j ≤ (d - 1) / 2` (covering all valid `j` when `d ∈ {3, 5}`), the
literal paper coefficient `polyLaplacianCoeff d j` agrees with the true coefficient. -/
theorem polyLaplacian_kFunction_literal_of_le_two {d j : ℕ}
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ : IsBoundedPdf d ρ)
    (hj1 : 1 ≤ j) (hj2 : j ≤ 2) (hjd : j ≤ (d - 1) / 2) (s : EuclideanSpace ℝ (Fin d)) :
    polyLaplacian j (kFunction (pdfMeasure d ρ)) s =
      polyLaplacianCoeff d j * singularKernelIntegral ρ (2 * j - 1) s := by
  rw [polyLaplacian_kFunction_aux (by omega) hρ j hj1 hjd s,
    truePolyLaplacianCoeff_eq_polyLaplacianCoeff_of_le_two d hj2]

/-- **Equation `\ref{eq: final polyharmonic}` (`Main.tex:716`, sharp repair)**: At top order
`N = (d - 1) / 2` for odd `d ≥ 3`, `Δ^N f_μ(s) = truePolyLaplacianCoeff d N * G_{d-2}(ρ, s)`. -/
theorem polyLaplacian_kFunction_top {d : ℕ} (hd_odd : Odd d) (hd : 3 ≤ d)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ : IsBoundedPdf d ρ) (s : EuclideanSpace ℝ (Fin d)) :
    polyLaplacian ((d - 1) / 2) (kFunction (pdfMeasure d ρ)) s =
      truePolyLaplacianCoeff d ((d - 1) / 2) * singularKernelIntegral ρ (d - 2) s := by
  obtain ⟨N, rfl⟩ := hd_odd
  have heq : 2 * (((2 * N + 1) - 1) / 2) - 1 = (2 * N + 1) - 2 := by omega
  simpa [heq] using polyLaplacian_kFunction hd hρ (by omega) le_rfl s

/-- **Refutation of literal Theorem 3.6 for `j ≥ 3` (`d ≥ 7`)**: For every odd `d ≥ 3`, every
bounded PDF `ρ`, every `3 ≤ j ≤ (d - 1) / 2` (so `d ≥ 7`), and EVERY `s ∈ ℝ^d`, the literal
paper formula with `polyLaplacianCoeff d j` fails. -/
theorem polyLaplacian_kFunction_ne_paper_of_ge_three {d j : ℕ} (hd_odd : Odd d) (hd : 3 ≤ d)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ : IsBoundedPdf d ρ)
    (hj3 : 3 ≤ j) (hjd : j ≤ (d - 1) / 2) (s : EuclideanSpace ℝ (Fin d)) :
    polyLaplacian j (kFunction (pdfMeasure d ρ)) s ≠
      polyLaplacianCoeff d j * singularKernelIntegral ρ (2 * j - 1) s := by
  rw [polyLaplacian_kFunction hd hρ (by omega) hjd s]
  intro heq
  have hpos := singularKernelIntegral_pos (by omega) hρ (k := 2 * j - 1) (by omega) s
  have hcoeff := mul_right_cancel₀ hpos.ne' heq
  rw [truePolyLaplacianCoeff_eq_mul_polyLaplacianCoeff] at hcoeff
  have hprod_one : ∏ m ∈ Finset.Icc 1 (j - 1), (2 * (m : ℝ) - 1) = 1 :=
    mul_right_cancel₀ (polyLaplacianCoeff_ne_zero hd_odd hjd) (hcoeff.trans (one_mul _).symm)
  have h2mem : (2 : ℕ) ∈ Finset.Icc 1 (j - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hprod_erase : 1 ≤ ∏ m ∈ (Finset.Icc 1 (j - 1)).erase 2, (2 * (m : ℝ) - 1) := by
    refine Finset.prod_induction (fun m : ℕ ↦ 2 * (m : ℝ) - 1) (fun x ↦ (1 : ℝ) ≤ x)
      (fun _ _ ha hb ↦ one_le_mul_of_one_le_of_one_le ha hb) le_rfl fun m hm ↦ ?_
    have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_of_mem_erase hm)).1
    linarith
  rw [← Finset.mul_prod_erase (Finset.Icc 1 (j - 1)) (fun m ↦ 2 * (m : ℝ) - 1) h2mem] at hprod_one
  norm_num at hprod_one; linarith

/-- Explicit smooth compactly supported bounded PDF on `ℝ^7` refuting literal Theorem 3.6 at
`j = 3` (`144 G_5(ρ, s) ≠ 48 G_5(ρ, s)` for all `s ∈ ℝ^7`). -/
theorem theorem_three_six_counterexample_dim_seven :
    ∃ ρ : EuclideanSpace ℝ (Fin 7) → ℝ,
      ContDiff ℝ ∞ ρ ∧ HasCompactSupport ρ ∧ IsBoundedPdf 7 ρ ∧
        ∀ s, polyLaplacian 3 (kFunction (pdfMeasure 7 ρ)) s ≠
          polyLaplacianCoeff 7 3 * singularKernelIntegral ρ 5 s := by
  obtain ⟨hcd, hcpt, hpdf⟩ := contDiffBump_normed_isBoundedPdf 7
  exact ⟨_, hcd, hcpt, hpdf, fun s ↦
    polyLaplacian_kFunction_ne_paper_of_ge_three ⟨3, rfl⟩ (by omega) hpdf (by omega) (by omega) s⟩

/-! ### Newtonian Potential Representation and Global Weak Identity -/

/-- For odd `d ≥ 3` and any bounded PDF `ρ` on `ℝ^d`, the top-order poly-Laplacian
`Δ^N f_μ` (`N = (d - 1) / 2`) equals `-trueAlphaCoeff d` times the Newtonian potential of `ρ`. -/
theorem polyLaplacian_top_eq_newtonianKernel_integral {d : ℕ} (hd_odd : Odd d) (hd : 3 ≤ d)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ : IsBoundedPdf d ρ) (s : EuclideanSpace ℝ (Fin d)) :
    polyLaplacian ((d - 1) / 2) (kFunction (pdfMeasure d ρ)) s =
      -(trueAlphaCoeff d) * ∫ x, TauCeti.newtonianKernel d (s - x) * ρ x := by
  have heq : ∫ x, TauCeti.newtonianKernel d (s - x) * ρ x =
      (ballKernelConst d)⁻¹ * singularKernelIntegral ρ (d - 2) s := by
    rw [singularKernelIntegral_def, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by
      dsimp only; rw [newtonianKernel_eq_inv_pow hd, mul_assoc])
  rw [polyLaplacian_kFunction_top hd_odd hd hρ s, heq,
    trueAlphaCoeff_eq_neg_truePolyLaplacianCoeff_mul d,
    show ((d : ℝ) * ((d : ℝ) - 2) * Real.pi ^ ((d : ℝ) / 2) /
      Real.Gamma ((d : ℝ) / 2 + 1)) = ballKernelConst d from rfl]
  field_simp [(ballKernelConst_pos hd).ne']

/-- **Weak / distributional repair of Corollary 1**: For every odd `d ≥ 3`, every bounded PDF
`ρ` on `ℝ^d` (with no smoothness assumption on `ρ`), and every `C²` compactly supported test
function `φ : ℝ^d → ℝ`,
`∫ Δ^N f_μ(s) Δφ(s) ds = trueAlphaCoeff d * ∫ ρ(x) φ(x) dx`. -/
theorem integral_polyLaplacian_mul_laplacian {d : ℕ} (hd_odd : Odd d) (hd : 3 ≤ d)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ : IsBoundedPdf d ρ)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ) :
    ∫ s, polyLaplacian ((d - 1) / 2) (kFunction (pdfMeasure d ρ)) s * Δ φ s =
      trueAlphaCoeff d * ∫ x, ρ x * φ x := by
  have hd_real : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hφΔ_cont : Continuous (Δ φ) := hφ.continuous_laplacian
  have hφΔ_cpt : HasCompactSupport (Δ φ) := hφc.laplacian
  obtain ⟨R₀, hR₀⟩ := hφΔ_cpt.isCompact.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  let R : ℝ := max R₀ 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hsupp_R : tsupport (Δ φ) ⊆ closedBall (0 : EuclideanSpace ℝ (Fin d)) R :=
    hR₀.trans (closedBall_subset_closedBall (le_max_left _ _))
  obtain ⟨Mφ, hMφ⟩ := hφΔ_cont.norm.bddAbove_range_of_hasCompactSupport hφΔ_cpt.norm
  let M : ℝ := max Mφ 0
  have hφ_bd : ∀ s, |Δ φ s| ≤ M := fun s ↦
    ((Real.norm_eq_abs _).symm.trans_le (hMφ ⟨s, rfl⟩)).trans (le_max_left _ _)
  let F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun s x ↦ Δ φ s * TauCeti.newtonianKernel d (s - x) * ρ x
  have hmeas_K : ∀ x : EuclideanSpace ℝ (Fin d),
      AEStronglyMeasurable (fun s ↦ TauCeti.newtonianKernel d (s - x)) volume := fun x ↦
    ((measurable_newtonianKernel d).comp
      (continuous_id.sub continuous_const).measurable).aestronglyMeasurable
  have hF_meas : AEStronglyMeasurable (Function.uncurry F) (volume.prod volume) :=
    ((hφΔ_cont.comp continuous_fst).aestronglyMeasurable.mul ((measurable_newtonianKernel d).comp
      (continuous_fst.sub continuous_snd).measurable).aestronglyMeasurable).mul
      hρ.aestronglyMeasurable.comp_snd
  have hdim : -(Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) < 2 - (d : ℝ) := by
    rw [finrank_euclideanSpace_fin]; linarith
  have hker_bd : ∀ s x : EuclideanSpace ℝ (Fin d),
      |Δ φ s| * TauCeti.newtonianKernel d (s - x) ≤
        M * (ballKernelConst d)⁻¹ * ‖x - s‖ ^ (2 - (d : ℝ)) := fun s x ↦ by
    rw [newtonianKernel_eq_rpow hd, norm_sub_rev s x, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hφ_bd s) (inv_pos.mpr (ballKernelConst_pos hd)).le)
      (Real.rpow_nonneg (norm_nonneg _) _)
  have h_inner_int : ∀ x : EuclideanSpace ℝ (Fin d),
      Integrable (fun s ↦ |Δ φ s| * TauCeti.newtonianKernel d (s - x)) volume := fun x ↦ by
    have hsub : closedBall (0 : EuclideanSpace ℝ (Fin d)) R ⊆ ball x (‖x‖ + R + 1) := fun s hs ↦ by
      rw [mem_ball, dist_eq_norm]; rw [mem_closedBall, dist_zero_right] at hs
      linarith [norm_sub_le s x]
    have hdom := ((TauCeti.integrableOn_norm_sub_rpow_ball (mu := volume) hdim x
      (R := ‖x‖ + R + 1)).mono_set hsub).const_mul (M * (ballKernelConst d)⁻¹)
    refine (integrableOn_iff_integrable_of_support_subset fun s hs ↦
      hsupp_R (subset_tsupport _ fun h ↦ hs (by simp [h]))).mp
      (hdom.mono' (hφΔ_cont.abs.aestronglyMeasurable.mul (hmeas_K x)).restrict
        (ae_restrict_of_ae (ae_of_all _ fun s ↦ ?_)))
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (newtonianKernel_nonneg hd _))]
    exact hker_bd s x
  have hF_slice_int : ∀ x, Integrable (fun s ↦ F s x) volume := fun x ↦ by
    refine ((h_inner_int x).mono' (hφΔ_cont.aestronglyMeasurable.mul (hmeas_K x))
      (ae_of_all _ fun s ↦ ?_)).mul_const (ρ x)
    simp only [Pi.mul_apply, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (newtonianKernel_nonneg hd _), le_refl]
  let K : ℝ := max (M * (ballKernelConst d)⁻¹ * ((d : ℝ) *
      volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) * ((4 * R) ^ 2 / 2)))
    (M * (ballKernelConst d)⁻¹ * R ^ (2 - (d : ℝ)) *
      volume.real (closedBall (0 : EuclideanSpace ℝ (Fin d)) R))
  have hunif : ∀ x, ∫ s, |Δ φ s| * TauCeti.newtonianKernel d (s - x) ≤ K := fun x ↦ by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
      (s := closedBall (0 : EuclideanSpace ℝ (Fin d)) R) fun s hs ↦ by
        simp [image_eq_zero_of_notMem_tsupport fun h ↦ hs (hsupp_R h)]]
    rcases le_or_gt ‖x‖ (2 * R) with hx_le | hx_gt
    · have hsub : closedBall (0 : EuclideanSpace ℝ (Fin d)) R ⊆ ball x (4 * R) := fun s hs ↦ by
        rw [mem_ball, dist_eq_norm]; rw [mem_closedBall, dist_zero_right] at hs
        linarith [norm_sub_le s x]
      calc ∫ s in closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
              |Δ φ s| * TauCeti.newtonianKernel d (s - x)
          ≤ ∫ s in ball x (4 * R), |Δ φ s| * TauCeti.newtonianKernel d (s - x) :=
            setIntegral_mono_set (h_inner_int x).integrableOn
              (ae_of_all _ fun _ ↦ mul_nonneg (abs_nonneg _) (newtonianKernel_nonneg hd _))
              hsub.eventuallySubset
        _ ≤ ∫ s in ball x (4 * R), M * (ballKernelConst d)⁻¹ * ‖x - s‖ ^ (2 - (d : ℝ)) :=
            setIntegral_mono_ae (h_inner_int x).integrableOn
              ((TauCeti.integrableOn_norm_sub_rpow_ball (mu := volume) hdim x
                (R := 4 * R)).const_mul _) (ae_of_all _ fun s ↦ hker_bd s x)
        _ = M * (ballKernelConst d)⁻¹ * ((d : ℝ) *
              volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) * ((4 * R) ^ 2 / 2)) := by
            rw [integral_const_mul, TauCeti.integral_norm_sub_rpow_ball (mu := volume) hdim
              (by positivity) x, finrank_euclideanSpace_fin,
              show (d : ℝ) + (2 - (d : ℝ)) = 2 by ring, Real.rpow_two]
        _ ≤ K := le_max_left _ _
    · calc ∫ s in closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
              |Δ φ s| * TauCeti.newtonianKernel d (s - x)
          ≤ ∫ _ in closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
              M * (ballKernelConst d)⁻¹ * R ^ (2 - (d : ℝ)) := by
            refine setIntegral_mono_on (h_inner_int x).integrableOn
              (integrableOn_const (hs := measure_closedBall_lt_top.ne))
              measurableSet_closedBall fun s hs ↦ ?_
            rw [mem_closedBall, dist_zero_right] at hs
            have hdist_sx : R ≤ ‖s - x‖ := by
              have htri := norm_sub_norm_le x s; rw [norm_sub_rev x s] at htri; linarith
            rw [newtonianKernel_eq_rpow hd, ← mul_assoc]
            exact mul_le_mul (mul_le_mul_of_nonneg_right (hφ_bd s)
              (inv_pos.mpr (ballKernelConst_pos hd)).le)
              (Real.rpow_le_rpow_of_nonpos hR_pos hdist_sx (by linarith))
              (Real.rpow_nonneg (norm_nonneg _) _)
              (mul_nonneg (le_max_right _ _) (inv_pos.mpr (ballKernelConst_pos hd)).le)
        _ = M * (ballKernelConst d)⁻¹ * R ^ (2 - (d : ℝ)) *
              volume.real (closedBall (0 : EuclideanSpace ℝ (Fin d)) R) := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ K := le_max_right _ _
  have hF_prod_int : Integrable (Function.uncurry F) (volume.prod volume) := by
    rw [integrable_prod_iff' hF_meas]
    refine ⟨Eventually.of_forall hF_slice_int,
      (hρ.integrable.norm.const_mul K).mono' (hF_meas.norm.prod_swap.integral_prod_right')
        (ae_of_all _ fun x ↦ ?_)⟩
    have hnorm_eq : (fun s ↦ ‖F s x‖) =
        fun s ↦ (|Δ φ s| * TauCeti.newtonianKernel d (s - x)) * ‖ρ x‖ := by
      funext s
      simp only [F, Real.norm_eq_abs, abs_mul, abs_of_nonneg (newtonianKernel_nonneg hd _)]
    dsimp only [Function.uncurry]
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _), hnorm_eq,
      integral_mul_const]
    exact mul_le_mul_of_nonneg_right (hunif x) (norm_nonneg _)
  have hLHS : ∫ s, polyLaplacian ((d - 1) / 2) (kFunction (pdfMeasure d ρ)) s * Δ φ s =
      -(trueAlphaCoeff d) * ∫ s, ∫ x, F s x := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
    dsimp only; rw [polyLaplacian_top_eq_newtonianKernel_integral hd_odd hd hρ s, mul_assoc]
    congr 1; rw [← integral_mul_const]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only [F]; ring)
  rw [hLHS, integral_integral_swap hF_prod_int]
  have hRHS : (∫ x, ∫ s, F s x) = -∫ x, ρ x * φ x := by
    rw [← integral_neg]; refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [show (fun s ↦ F s x) = fun s ↦ (Δ φ s * TauCeti.newtonianKernel d (s - x)) * ρ x from rfl,
      integral_mul_const,
      TauCeti.integral_laplacian_mul_newtonianKernel_sub (by omega) (by omega) hφ hφc x]
    ring
  rw [hRHS]; ring

/-! ### Local `C²` Regularity and Pointwise / A.E. Repairs of Corollary 1 -/

private theorem norm_fderiv_fderiv_le_norm_iteratedFDeriv_two {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (g : E → ℝ) (z : E) :
    ‖fderiv ℝ (fderiv ℝ g) z‖ ≤ ‖iteratedFDeriv ℝ 2 g z‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦
    ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg v)) fun w ↦ ?_
  rw [show fderiv ℝ (fderiv ℝ g) z v w = iteratedFDeriv ℝ 2 g z ![v, w] by
    simpa using (iteratedFDeriv_two_apply g z ![v, w]).symm]
  simpa [Fin.prod_univ_two, mul_assoc] using (iteratedFDeriv ℝ 2 g z).le_opNorm ![v, w]

private theorem norm_smul_hessian_newtonianKernel_le {d : ℕ} {r2 C₂ : ℝ} (hr2 : 0 < r2)
    (hC₂ : C₂ = ((d : ℝ) + 1) *
      ((d : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1))⁻¹ * r2 ^ (-(d : ℝ)))
    {z x : EuclideanSpace ℝ (Fin d)} (hzx : r2 ≤ ‖z - x‖) (c : ℝ) :
    ‖c • fderiv ℝ (fderiv ℝ (TauCeti.newtonianKernel d)) (z - x)‖ ≤ C₂ * ‖c‖ := by
  have hrpow : ‖z - x‖ ^ (-(d : ℝ)) ≤ r2 ^ (-(d : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hr2 hzx (neg_nonpos.mpr (Nat.cast_nonneg d))
  have h3 : ‖fderiv ℝ (fderiv ℝ (TauCeti.newtonianKernel d)) (z - x)‖ ≤ C₂ := by
    refine (norm_fderiv_fderiv_le_norm_iteratedFDeriv_two (TauCeti.newtonianKernel d) _).trans
      ((TauCeti.norm_iteratedFDeriv_two_newtonianKernel_le (z - x)).trans ?_)
    rw [hC₂]; gcongr
  rw [norm_smul, Real.norm_eq_abs, mul_comm |c| _]
  exact mul_le_mul_of_nonneg_right h3 (abs_nonneg _)

private theorem potential_laplacian_eq_zero_of_vanish_on_closedBall {d : ℕ} (hd : 3 ≤ d)
    {ρ₂ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ₂_int : Integrable ρ₂ volume)
    {s : EuclideanSpace ℝ (Fin d)} {r : ℝ} (hr : 0 < r)
    (hvan : ∀ x ∈ closedBall s r, ρ₂ x = 0) :
    let u₂ : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ ∫ x, TauCeti.newtonianKernel d (y - x) * ρ₂ x
    (∀ᶠ y in 𝓝 s, DifferentiableAt ℝ u₂ y) ∧
      DifferentiableAt ℝ (fderiv ℝ u₂) s ∧ Δ u₂ s = 0 := by
  intro u₂
  let r2 : ℝ := r / 2; have hr2 : 0 < r2 := by positivity
  let C₀ : ℝ := (ballKernelConst d)⁻¹ * r2 ^ (2 - (d : ℝ))
  let C₁ : ℝ := ((d : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1))⁻¹ *
    r2 ^ (1 - (d : ℝ))
  let C₂ : ℝ := ((d : ℝ) + 1) *
    ((d : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1))⁻¹ * r2 ^ (-(d : ℝ))
  have hdist : ∀ {y x : EuclideanSpace ℝ (Fin d)}, y ∈ ball s r2 → ρ₂ x ≠ 0 → r2 ≤ ‖y - x‖ := by
    intro y x hy hx
    have hx_not : x ∉ closedBall s r := fun hmem ↦ hx (hvan x hmem)
    rw [mem_closedBall, dist_eq_norm, not_le] at hx_not; rw [mem_ball, dist_eq_norm] at hy
    have htri : ‖x - s‖ ≤ ‖x - y‖ + ‖y - s‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (x - y) (y - s)
    rw [norm_sub_rev x y] at htri; dsimp [r2] at hy ⊢; linarith
  have hmeas_F : ∀ y, AEStronglyMeasurable
      (fun x ↦ TauCeti.newtonianKernel d (y - x) * ρ₂ x) volume := fun y ↦
    ((measurable_newtonianKernel d).comp
      (continuous_const.sub continuous_id).measurable).aestronglyMeasurable.mul
      hρ₂_int.aestronglyMeasurable
  have hmeas_F' : ∀ y, AEStronglyMeasurable
      (fun x ↦ ρ₂ x • fderiv ℝ (TauCeti.newtonianKernel d) (y - x)) volume := fun y ↦
    hρ₂_int.aestronglyMeasurable.smul ((measurable_fderiv ℝ (TauCeti.newtonianKernel d)).comp
      (continuous_const.sub continuous_id).measurable).aestronglyMeasurable
  have hmeas_F'' : AEStronglyMeasurable
      (fun x ↦ ρ₂ x • fderiv ℝ (fderiv ℝ (TauCeti.newtonianKernel d)) (s - x)) volume :=
    hρ₂_int.aestronglyMeasurable.smul
      ((measurable_fderiv ℝ (fderiv ℝ (TauCeti.newtonianKernel d))).comp
        (continuous_const.sub continuous_id).measurable).aestronglyMeasurable
  have hF'_bd : ∀ y ∈ ball s r2, ∀ x,
      ‖ρ₂ x • fderiv ℝ (TauCeti.newtonianKernel d) (y - x)‖ ≤ C₁ * ‖ρ₂ x‖ := fun y hy x ↦ by
    by_cases hx : ρ₂ x = 0; · simp [hx]
    · rw [norm_smul, Real.norm_eq_abs, mul_comm |ρ₂ x| _]
      exact mul_le_mul_of_nonneg_right
        (TauCeti.norm_fderiv_newtonianKernel_le d (by omega) hr2 (hdist hy hx)) (abs_nonneg _)
  have hF''_bd : ∀ y ∈ ball s r2, ∀ x,
      ‖ρ₂ x • fderiv ℝ (fderiv ℝ (TauCeti.newtonianKernel d)) (y - x)‖ ≤ C₂ * ‖ρ₂ x‖ :=
    fun y hy x ↦ by
      by_cases hx : ρ₂ x = 0; · simp [hx]
      · exact norm_smul_hessian_newtonianKernel_le hr2 rfl (hdist hy hx) (ρ₂ x)
  have hdiff1 : ∀ y ∈ ball s r2,
      HasFDerivAt u₂ (∫ x, ρ₂ x • fderiv ℝ (TauCeti.newtonianKernel d) (y - x)) y := fun y hy ↦ by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F := fun z x ↦ TauCeti.newtonianKernel d (z - x) * ρ₂ x)
      (F' := fun z x ↦ ρ₂ x • fderiv ℝ (TauCeti.newtonianKernel d) (z - x))
      (bound := fun x ↦ C₁ * ‖ρ₂ x‖) (isOpen_ball.mem_nhds hy)
      (Eventually.of_forall hmeas_F) ?_ (hmeas_F' y)
      (ae_of_all _ fun x z hz ↦ hF'_bd z hz x) (hρ₂_int.norm.const_mul C₁) ?_
    · refine (hρ₂_int.norm.const_mul C₀).mono' (hmeas_F y) (ae_of_all _ fun x ↦ ?_)
      by_cases hx : ρ₂ x = 0; · simp [hx]
      · have hbc : 0 ≤ (ballKernelConst d)⁻¹ := (inv_pos.mpr (ballKernelConst_pos hd)).le
        have hd_real : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        have hrpow := Real.rpow_le_rpow_of_nonpos hr2 (hdist hy hx) (by linarith : 2 - (d : ℝ) ≤ 0)
        rw [Real.norm_eq_abs, abs_mul, newtonianKernel_eq_rpow hd,
          abs_of_nonneg (mul_nonneg hbc (Real.rpow_nonneg (norm_nonneg _) _))]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrpow hbc) (abs_nonneg _)
    · refine ae_of_all _ fun x z hz ↦ ?_
      by_cases hx : ρ₂ x = 0; · simpa [hx] using hasFDerivAt_const (0 : ℝ) z
      · have hfd := TauCeti.hasFDerivAt_newtonianKernel_sub d (by omega)
          (sub_ne_zero.mp (norm_pos_iff.mp (lt_of_lt_of_le hr2 (hdist hz hx))))
        rw [← TauCeti.fderiv_newtonianKernel_sub d (by omega) z x] at hfd
        convert hfd.mul_const (ρ₂ x) using 1; ext v; rw [fderiv_comp_sub]
  have hev_diff : ∀ᶠ y in 𝓝 s, DifferentiableAt ℝ u₂ y :=
    Filter.Eventually.mono (ball_mem_nhds s hr2) fun y hy ↦ (hdiff1 y hy).differentiableAt
  have hev_fderiv : fderiv ℝ u₂ =ᶠ[𝓝 s]
      fun y ↦ ∫ x, ρ₂ x • fderiv ℝ (TauCeti.newtonianKernel d) (y - x) :=
    Filter.Eventually.mono (ball_mem_nhds s hr2) fun y hy ↦ (hdiff1 y hy).fderiv
  have hF'_int : Integrable (fun x ↦ ρ₂ x • fderiv ℝ (TauCeti.newtonianKernel d) (s - x)) volume :=
    (hρ₂_int.norm.const_mul C₁).mono' (hmeas_F' s) (ae_of_all _ (hF'_bd s (mem_ball_self hr2)))
  have hdiff2 : HasFDerivAt (fderiv ℝ u₂)
      (∫ x, ρ₂ x • fderiv ℝ (fderiv ℝ (TauCeti.newtonianKernel d)) (s - x)) s := by
    refine (hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F := fun y x ↦ ρ₂ x • fderiv ℝ (TauCeti.newtonianKernel d) (y - x))
      (F' := fun y x ↦ ρ₂ x • fderiv ℝ (fderiv ℝ (TauCeti.newtonianKernel d)) (y - x))
      (bound := fun x ↦ C₂ * ‖ρ₂ x‖) (ball_mem_nhds s hr2) (Eventually.of_forall hmeas_F')
      hF'_int hmeas_F'' (ae_of_all _ fun x z hz ↦ hF''_bd z hz x)
      (hρ₂_int.norm.const_mul C₂) ?_).congr_of_eventuallyEq hev_fderiv
    refine ae_of_all _ fun x z hz ↦ ?_
    by_cases hx : ρ₂ x = 0
    · simpa [hx] using hasFDerivAt_const (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) z
    · have hzx : z - x ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hr2 (hdist hz hx))
      have hfd := (((TauCeti.contDiffAt_newtonianKernel d hzx).fderiv_right (m := 1)
        (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
      exact (hfd.comp z ((hasFDerivAt_id z).sub_const x)).const_smul (ρ₂ x)
  have hint_F'' : Integrable
      (fun x ↦ ρ₂ x • fderiv ℝ (fderiv ℝ (TauCeti.newtonianKernel d)) (s - x)) volume :=
    (hρ₂_int.norm.const_mul C₂).mono' hmeas_F'' (ae_of_all _ (hF''_bd s (mem_ball_self hr2)))
  refine ⟨hev_diff, hdiff2.differentiableAt, ?_⟩
  rw [TauCeti.laplacian_eq_traceL, hdiff2.fderiv, ← TauCeti.traceL.integral_comp_comm hint_F'']
  have hzero_int : (fun x ↦ TauCeti.traceL
      (ρ₂ x • fderiv ℝ (fderiv ℝ (TauCeti.newtonianKernel d)) (s - x))) = fun _ ↦ (0 : ℝ) := by
    funext x; by_cases hx : ρ₂ x = 0; · simp [hx]
    · rw [TauCeti.traceL.map_smul, smul_eq_mul, ← TauCeti.laplacian_eq_traceL,
        TauCeti.laplacian_newtonianKernel d
          (norm_pos_iff.mp (lt_of_lt_of_le hr2 (hdist (mem_ball_self hr2) hx))), mul_zero]
  rw [hzero_int, integral_zero]

/-- **Pointwise repair of Corollary 1 at points of `C²` regularity**: For odd `d ≥ 3`, any
bounded PDF `ρ` on `ℝ^d`, and any point `s` where `ρ` is `C²` (`ContDiffAt ℝ 2 ρ s`),
`Δ^{(d+1)/2} f_μ(s) = trueAlphaCoeff d * ρ(s)`. -/
theorem polyLaplacian_succ_top_of_contDiffAt {d : ℕ} (hd_odd : Odd d) (hd : 3 ≤ d)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ : IsBoundedPdf d ρ)
    {s : EuclideanSpace ℝ (Fin d)} (hρs : ContDiffAt ℝ 2 ρ s) :
    polyLaplacian ((d - 1) / 2 + 1) (kFunction (pdfMeasure d ρ)) s = trueAlphaCoeff d * ρ s := by
  obtain ⟨U, hU_nhds, hU_cd⟩ := hρs.contDiffOn le_rfl (by simp)
  obtain ⟨r, hr, hr_sub⟩ := Metric.mem_nhds_iff.mp hU_nhds
  obtain ⟨χ, hχ_cd, hχ_range, hχ_one, hχ_cpt, hχ_tsupp⟩ :=
    (isCompact_closedBall s (r / 2)).exists_contDiff_cutoff isOpen_ball
      (closedBall_subset_ball (by linarith : r / 2 < r))
  let ρ₁ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ χ x * ρ x
  let ρ₂ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ (1 - χ x) * ρ x
  have hρ₁_cd : ContDiff ℝ 2 ρ₁ := (hU_cd.mono hr_sub).contDiff_smul_of_tsupport_subset
    isOpen_ball (hχ_cd.of_le (by simp)).contDiffOn hχ_tsupp
  have hρ₁_cpt : HasCompactSupport ρ₁ := hχ_cpt.mul_right
  have hρ₂_int : Integrable ρ₂ volume := by
    rw [show ρ₂ = fun x ↦ ρ x - ρ₁ x by funext x; dsimp [ρ₁, ρ₂]; ring]
    exact hρ.integrable.sub (hρ₁_cd.continuous.integrable_of_hasCompactSupport hρ₁_cpt)
  let u : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ ∫ x, TauCeti.newtonianKernel d (y - x) * ρ x
  let u₁ : EuclideanSpace ℝ (Fin d) → ℝ := TauCeti.newtonianKernel d ⋆ ρ₁
  let u₂ : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ ∫ x, TauCeti.newtonianKernel d (y - x) * ρ₂ x
  have hu₁_cd : ContDiff ℝ 2 u₁ :=
    TauCeti.contDiff_newtonianKernel_convolution (k := (2 : ℕ∞)) hρ₁_cd hρ₁_cpt
  have hu₁_diff : ∀ᶠ y in 𝓝 s, DifferentiableAt ℝ u₁ y :=
    Eventually.of_forall (hu₁_cd.differentiable (by norm_num))
  have hu₁'_diff : DifferentiableAt ℝ (fderiv ℝ u₁) s :=
    ((hu₁_cd.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) s
  obtain ⟨hu₂_diff, hu₂'_diff, hΔu₂⟩ := potential_laplacian_eq_zero_of_vanish_on_closedBall hd
    hρ₂_int (by positivity : 0 < r / 2) fun x hx ↦ by
      simp [ρ₂, show χ x = 1 by simpa using interior_subset (hχ_one hx)]
  have hu₁_eq : ∀ y, u₁ y = ∫ x, TauCeti.newtonianKernel d (y - x) * ρ₁ x := fun y ↦ by
    dsimp only [u₁]; rw [convolution_def]
    simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    rw [← integral_sub_left_eq_self (fun t ↦ TauCeti.newtonianKernel d (y - t) * ρ₁ t) volume y]
    congr 1 with t; rw [sub_sub_cancel]
  have hu₁_int : ∀ y, Integrable (fun x ↦ TauCeti.newtonianKernel d (y - x) * ρ₁ x) volume :=
    fun y ↦ by
      refine (integrable_newtonianKernel_mul_pdf hd hρ y).norm.mono'
        (((measurable_newtonianKernel d).comp
          (continuous_const.sub continuous_id).measurable).aestronglyMeasurable.mul
          hρ₁_cd.continuous.aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
      have hχ_mem := hχ_range (mem_range_self x)
      dsimp only [ρ₁]
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg hχ_mem.1]
      simpa [mul_assoc] using mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_left (abs_nonneg _) hχ_mem.2)
        (abs_nonneg (TauCeti.newtonianKernel d (y - x)))
  have hu₂_int : ∀ y, Integrable (fun x ↦ TauCeti.newtonianKernel d (y - x) * ρ₂ x) volume :=
    fun y ↦ by
      rw [show (fun x ↦ TauCeti.newtonianKernel d (y - x) * ρ₂ x) =
        fun x ↦ TauCeti.newtonianKernel d (y - x) * ρ x -
          TauCeti.newtonianKernel d (y - x) * ρ₁ x by funext x; dsimp [ρ₁, ρ₂]; ring]
      exact (integrable_newtonianKernel_mul_pdf hd hρ y).sub (hu₁_int y)
  have hu_eq : u = fun y ↦ u₁ y + u₂ y := funext fun y ↦ by
    dsimp [u, u₂]; rw [hu₁_eq y, ← integral_add (hu₁_int y) (hu₂_int y)]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by dsimp [ρ₁, ρ₂]; ring)
  have hu_diff : ∀ᶠ y in 𝓝 s, DifferentiableAt ℝ u y := by
    rw [hu_eq]; filter_upwards [hu₁_diff, hu₂_diff] with y hy₁ hy₂ using hy₁.add hy₂
  have hu'_diff : DifferentiableAt ℝ (fderiv ℝ u) s := by
    refine (hu₁'_diff.add hu₂'_diff).congr_of_eventuallyEq ?_
    rw [hu_eq]; filter_upwards [hu₁_diff, hu₂_diff] with y hy₁ hy₂ using
      (hy₁.hasFDerivAt.add hy₂.hasFDerivAt).fderiv
  have hΔu₁ : Δ u₁ s = -ρ s := by
    have hχs : χ s = 1 := by
      simpa using interior_subset (hχ_one (mem_closedBall_self (by positivity)))
    rw [show u₁ = TauCeti.newtonianKernel d ⋆ ρ₁ from rfl,
      TauCeti.laplacian_newtonianKernel_convolution (by omega) (by omega) hρ₁_cd hρ₁_cpt,
      Pi.neg_apply]
    simp [ρ₁, hχs]
  have hΔu : Δ u s = -ρ s := by
    rw [hu_eq, laplacian_add_of_nhds hu₁_diff hu₂_diff hu₁'_diff hu₂'_diff, hΔu₁, hΔu₂, add_zero]
  rw [polyLaplacian_succ, show polyLaplacian ((d - 1) / 2) (kFunction (pdfMeasure d ρ)) =
      fun y ↦ -(trueAlphaCoeff d) * u y from
    funext (polyLaplacian_top_eq_newtonianKernel_integral hd_odd hd hρ),
    laplacian_const_mul_of_nhds _ hu_diff hu'_diff, hΔu]
  ring

/-- **Global `C²` repair of Corollary 1**: For odd `d ≥ 3` and every `C²` bounded PDF `ρ` on
`ℝ^d`, `Δ^{(d+1)/2} f_μ(s) = trueAlphaCoeff d * ρ(s)` at every `s ∈ ℝ^d`. -/
theorem polyLaplacian_succ_top_of_contDiff {d : ℕ} (hd_odd : Odd d) (hd : 3 ≤ d)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ : IsBoundedPdf d ρ)
    (hρc : ContDiff ℝ 2 ρ) (s : EuclideanSpace ℝ (Fin d)) :
    polyLaplacian ((d - 1) / 2 + 1) (kFunction (pdfMeasure d ρ)) s = trueAlphaCoeff d * ρ s :=
  polyLaplacian_succ_top_of_contDiffAt hd_odd hd hρ hρc.contDiffAt

/-- **Unconditional almost-everywhere repair of Corollary 1**: For every
odd `d ≥ 3` and every bounded PDF `ρ` on `ℝ^d` (with no smoothness hypothesis beyond
`IsBoundedPdf d ρ`), the gradient `D (Δ^N f_μ)` is Fréchet differentiable almost everywhere on
`ℝ^d` and `Δ^{(d+1)/2} f_μ(s) = trueAlphaCoeff d * ρ(s)` almost everywhere. -/
theorem ae_differentiableAt_fderiv_and_polyLaplacian_succ_top {d : ℕ} (hd_odd : Odd d)
    (hd : 3 ≤ d) {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ : IsBoundedPdf d ρ) :
    ∀ᵐ s,
      DifferentiableAt ℝ
          (fderiv ℝ (polyLaplacian ((d - 1) / 2) (kFunction (pdfMeasure d ρ)))) s ∧
        polyLaplacian ((d - 1) / 2 + 1) (kFunction (pdfMeasure d ρ)) s =
          trueAlphaCoeff d * ρ s := by
  obtain ⟨M, _, hM⟩ := hρ.bdd
  have hρ_abs : ∃ M : ℝ, ∀ᵐ x, |ρ x| ≤ M :=
    ⟨M, by
      filter_upwards [hρ.nonneg, hM] with x hx0 hxM
      exact abs_le.mpr ⟨by linarith, hxM⟩⟩
  let u : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun y ↦ ∫ x, TauCeti.newtonianKernel d (y - x) * ρ x
  have hu_diff : ∀ y, DifferentiableAt ℝ u y := fun y ↦
    (PaperLib.PDE.hasFDerivAt_newtonianKernel_integral hd hρ.aestronglyMeasurable hρ.integrable
      hρ_abs y).differentiableAt
  have hpoly_eq : polyLaplacian ((d - 1) / 2) (kFunction (pdfMeasure d ρ)) =
      fun y ↦ -(trueAlphaCoeff d) * u y :=
    funext (polyLaplacian_top_eq_newtonianKernel_integral hd_odd hd hρ)
  have hfderiv_eq :
      fderiv ℝ (polyLaplacian ((d - 1) / 2) (kFunction (pdfMeasure d ρ))) =
        fun y ↦ -(trueAlphaCoeff d) • fderiv ℝ u y := by
    rw [hpoly_eq]
    funext y
    exact ((hu_diff y).hasFDerivAt.const_mul (-(trueAlphaCoeff d))).fderiv
  filter_upwards [PaperLib.PDE.ae_differentiableAt_fderiv_and_laplacian_newtonianKernel_integral
    hd hρ.aestronglyMeasurable hρ.integrable hρ_abs] with s ⟨hu'_diff, hΔu⟩
  refine ⟨?_, ?_⟩
  · rw [hfderiv_eq]
    exact hu'_diff.const_smul (-(trueAlphaCoeff d))
  · rw [polyLaplacian_succ, hpoly_eq,
      laplacian_const_mul_of_nhds _ (Eventually.of_forall hu_diff) hu'_diff, hΔu]
    ring

/-- **Unconditional almost-everywhere identity for Corollary 1**: For every
odd `d ≥ 3` and every bounded PDF `ρ` on `ℝ^d` (with no smoothness assumption beyond
`IsBoundedPdf d ρ`), `Δ^{(d+1)/2} f_μ(s) = trueAlphaCoeff d * ρ(s)` almost everywhere. -/
theorem ae_polyLaplacian_succ_top {d : ℕ} (hd_odd : Odd d) (hd : 3 ≤ d)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ : IsBoundedPdf d ρ) :
    ∀ᵐ s, polyLaplacian ((d - 1) / 2 + 1) (kFunction (pdfMeasure d ρ)) s =
      trueAlphaCoeff d * ρ s :=
  (ae_differentiableAt_fderiv_and_polyLaplacian_succ_top hd_odd hd hρ).mono fun _ h ↦ h.2

/-! ### Refutation of Literal Corollary 1 (`paperAlphaCoeff`) -/

/-- At every point `s` where a bounded PDF `ρ` on `ℝ^d` (odd `d ≥ 3`) is `C²` and strictly
positive, the literal paper identity `Δ^{(d+1)/2} f_μ(s) = paperAlphaCoeff d * ρ(s)` fails. -/
theorem polyLaplacian_succ_top_ne_paper_of_contDiffAt_pos {d : ℕ} (hd_odd : Odd d) (hd : 3 ≤ d)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ : IsBoundedPdf d ρ)
    {s : EuclideanSpace ℝ (Fin d)} (hρs : ContDiffAt ℝ 2 ρ s) (hpos : 0 < ρ s) :
    polyLaplacian ((d - 1) / 2 + 1) (kFunction (pdfMeasure d ρ)) s ≠ paperAlphaCoeff d * ρ s := by
  rw [polyLaplacian_succ_top_of_contDiffAt hd_odd hd hρ hρs]
  exact fun heq ↦ trueAlphaCoeff_ne_paperAlphaCoeff hd_odd hd (mul_right_cancel₀ hpos.ne' heq)

/-- For every odd `d ≥ 3` and every bounded PDF `ρ` on `ℝ^d`, the literal paper formula of
Corollary 1 (`\label{corollary}`, with `paperAlphaCoeff d`) fails almost everywhere. -/
theorem not_ae_polyLaplacian_succ_top_paper {d : ℕ} (hd_odd : Odd d) (hd : 3 ≤ d)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ : IsBoundedPdf d ρ) :
    ¬ (∀ᵐ s, polyLaplacian ((d - 1) / 2 + 1) (kFunction (pdfMeasure d ρ)) s =
      paperAlphaCoeff d * ρ s) := by
  intro hae
  have hzero : ρ =ᵐ[volume] 0 := by
    filter_upwards [ae_polyLaplacian_succ_top hd_odd hd hρ, hae] with s hs_true hs_paper
    have hcoeff : trueAlphaCoeff d * ρ s = paperAlphaCoeff d * ρ s := hs_true.symm.trans hs_paper
    by_contra hne
    exact trueAlphaCoeff_ne_paperAlphaCoeff hd_odd hd (mul_right_cancel₀ hne hcoeff)
  linarith [hρ.integral_eq_one, show ∫ x, ρ x = 0 by simp [integral_congr_ae hzero]]

/-- For every odd `d ≥ 3`, there exists a smooth compactly supported bounded PDF `ρ` on `ℝ^d`
refuting the literal paper formula of Corollary 1 (`paperAlphaCoeff d`) on a ball of positive
measure, hence failing almost everywhere. -/
theorem corollary_three_seven_counterexample_of_odd {d : ℕ} (hd_odd : Odd d) (hd : 3 ≤ d) :
    ∃ ρ : EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ ∞ ρ ∧ HasCompactSupport ρ ∧ IsBoundedPdf d ρ ∧
        ¬ (∀ᵐ s, polyLaplacian ((d - 1) / 2 + 1) (kFunction (pdfMeasure d ρ)) s =
          paperAlphaCoeff d * ρ s) := by
  let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let ρ : EuclideanSpace ℝ (Fin d) → ℝ := b.normed volume
  obtain ⟨hcd, hcpt, hpdf⟩ := contDiffBump_normed_isBoundedPdf d
  refine ⟨ρ, hcd, hcpt, hpdf, fun hae ↦ ?_⟩
  have hsub : ball (0 : EuclideanSpace ℝ (Fin d)) b.rIn ⊆
      {s | ¬ (polyLaplacian ((d - 1) / 2 + 1) (kFunction (pdfMeasure d ρ)) s =
        paperAlphaCoeff d * ρ s)} := fun s hs ↦ by
    have hρs : ContDiffAt ℝ 2 ρ s := (hcd.of_le (by simp)).contDiffAt
    have hpos : 0 < ρ s := by
      dsimp [ρ]; rw [b.normed_def, b.one_of_mem_closedBall (ball_subset_closedBall hs)]
      exact div_pos zero_lt_one b.integral_pos
    exact polyLaplacian_succ_top_ne_paper_of_contDiffAt_pos hd_odd hd hpdf hρs hpos
  exact (measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin d)) b.rIn_pos).ne'
    (measure_mono_null hsub (ae_iff.mp hae))

/-- Explicit smooth compactly supported bounded PDF on `ℝ^3` refuting literal Corollary 1
(`-8π ρ` vs `8π ρ`). -/
theorem corollary_three_seven_counterexample_dim_three :
    ∃ ρ : EuclideanSpace ℝ (Fin 3) → ℝ,
      ContDiff ℝ ∞ ρ ∧ HasCompactSupport ρ ∧ IsBoundedPdf 3 ρ ∧
        ¬ (∀ᵐ s, polyLaplacian 2 (kFunction (pdfMeasure 3 ρ)) s = paperAlphaCoeff 3 * ρ s) :=
  corollary_three_seven_counterexample_of_odd ⟨1, rfl⟩ (by omega)

end Papers.arxiv_2401_01628
