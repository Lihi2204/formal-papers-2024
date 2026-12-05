module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Ponomarev, "A Method to Extrapolate
   the Data for the Inverse Magnetisation Problem with a Planar Sample", arXiv:2411.09331,
   https://arxiv.org/abs/2411.09331. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_09331.PoissonKernelAnalytic
public import Papers.arxiv_2411_09331.TruncatedOperators
public import TauCeti.Analysis.Sobolev.W1p.Basic

import PaperLib.Analysis.SeveralComplexVariables.HolomorphicIntegral
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Double-Spectral Extrapolation Algorithm and Intended-Domain Witness

This module formalizes the two-stage spectral extrapolation algorithm for recovering the
vertical magnetic field `B_3(·, h)` on the whole plane `ℝ²` from measurements on a bounded patch
`Q ⊆ ℝ²`, together with a non-degenerate intended-domain witness on the open unit disk.

## Main declarations

* `Papers.«arxiv-2411.09331».DoubleSpectralData`: bundled spectral truncation data `(φ_j, μ_j)`
  of `K_{12} ⋆_Q` and coupled block spectral data `(φ_{12}^n, φ_3^n, λ_n)` in `[L²(Q)]²`.
* `Papers.«arxiv-2411.09331».exists_nondegenerate_doubleSpectralData`: non-degenerate existence of
  `DoubleSpectralData` with `J ≥ 1` and `N ≥ 1` on the open unit disk.
* `Papers.«arxiv-2411.09331».modeCoeff`, `Papers.«arxiv-2411.09331».extendedMode`,
  `Papers.«arxiv-2411.09331».extendedMode_ae_eqOn_Q`: spectral expansion coefficients `b_n`,
  extended modes `\widetilde{φ}_{12}^n` on `ℝ²`, and almost-everywhere restriction consistency
  `\widetilde{φ}_{12}^n = φ_{12}^n` on `Q`.
* `Papers.«arxiv-2411.09331».extrapolatedField`,
  `Papers.«arxiv-2411.09331».analyticOnNhd_extrapolatedField`,
  `Papers.«arxiv-2411.09331».extrapolatedField_ae_eq_modalProj`: the extrapolated field
  `B_3^{\mathrm{ext}}` on `ℝ²`, its global real-analyticity on `ℝ²`, and its modal projection
  identity on `Q`.
* `Papers.«arxiv-2411.09331».unitDisk_witness`: joint non-vacuity and non-triviality witness on
  `Q = B(0, 1)` at height `h = 1`.

## Source correspondence

In `ponomarev_paper_preprint.tex` (`arXiv:2411.09331v1`):
* Section 2, Algorithm steps `(i)`–`(v)`, Eqs. `(2.3)`–`(2.6)` (lines 121–155):
  `DoubleSpectralData`, `modeCoeff`, `extendedMode`, `extrapolatedField`.

## Formalization notes

* In `ponomarev_paper_preprint.tex` (`arXiv:2411.09331v1`, Section 2, Algorithm step `(iv)`, Eq.
  `(2.3)`, line 139), the second coupled eigenvalue equation prints
  `K_{12} \star_Q \varphi_{12}^n + \mathcal{S}_J K_3 \star_Q \varphi_3^n = \lambda_n \varphi_3^n`
  with `K_{12} \star_Q` in the bottom-left entry instead of `K_3 \star_Q`, whereas the self-adjoint
  block operator `\mathcal{L}_J` defined at lines 190–193 has `(2, 1)` entry `K_3 \star_Q`.
  `DoubleSpectralData.eig_coupled_bot` uses `opK3` (`K_3 \star_Q`), and
  `not_isSelfAdjoint_printedBlockOpL` proves that the literal printed matrix fails self-adjointness
  on `Q = Metric.ball 0 (1 / 2)` at `h = 1`. See `README.md#formalization-notes`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal RealInnerProductSpace

namespace Papers.arxiv_2411_09331

/-! ### 1. Double-spectral truncation data -/

/-- Bundled double-spectral truncation data at measurement height `h > 0` on a bounded patch
`Q ⊆ ℝ²`, recording `J` orthonormal eigenmodes `(φ_j, μ_j)` of `K_{12} ⋆_Q` and `N`
orthonormal coupled eigenmodes `(φ_{12}^n, φ_3^n, λ_n)` of the self-adjoint block system in
`[L²(Q)]²`. -/
structure DoubleSpectralData {h : ℝ} (hh : 0 < h) (Q : Set Plane)
    (hQb : Bornology.IsBounded Q) where
  /-- Number `J` of retained eigenmodes of `K_{12} ⋆_Q`. -/
  J : ℕ
  /-- Number `N` of retained eigenmodes of the coupled block operator. -/
  N : ℕ
  /-- Orthonormal eigenfunctions `(φ_j)_{j < J}` of `K_{12} ⋆_Q` in `L²(Q)`. -/
  phi : Fin J → L2Q Q
  /-- Nonzero eigenvalues `(μ_j)_{j < J}` of `K_{12} ⋆_Q`. -/
  mu : Fin J → ℝ
  /-- Orthonormality `⟪φ_i, φ_j⟫ = δ_{ij}` in `L²(Q)`. -/
  orthonormal_phi : Orthonormal ℝ phi
  /-- Non-vanishing of each retained eigenvalue `μ_j ≠ 0`. -/
  mu_ne_zero : ∀ j : Fin J, mu j ≠ 0
  /-- Eigenvalue equation `(K_{12} ⋆_Q) φ_j = μ_j φ_j` in `L²(Q)`. -/
  eig_opK12 : ∀ j : Fin J, opK12 hh Q hQb (phi j) = mu j • phi j
  /-- First components `(φ_{12}^n)_{n < N}` of the coupled block eigenvectors in `L²(Q)`. -/
  psi12 : Fin N → L2Q Q
  /-- Second components `(φ_3^n)_{n < N}` of the coupled block eigenvectors in `L²(Q)`. -/
  psi3 : Fin N → L2Q Q
  /-- Nonzero eigenvalues `(λ_n)_{n < N}` of the coupled block operator. -/
  lam : Fin N → ℝ
  /-- Unit normalization `‖φ_{12}^n‖² + ‖φ_3^n‖² = 1` in `[L²(Q)]²`. -/
  norm_sq_psi : ∀ n : Fin N, ‖psi12 n‖ ^ 2 + ‖psi3 n‖ ^ 2 = 1
  /-- Mutual orthogonality `⟪φ_{12}^m, φ_{12}^n⟫ + ⟪φ_3^m, φ_3^n⟫ = 0` for `m ≠ n`. -/
  orthogonal_psi : ∀ m n : Fin N, m ≠ n → ⟪psi12 m, psi12 n⟫ + ⟪psi3 m, psi3 n⟫ = 0
  /-- Non-vanishing of each coupled eigenvalue `λ_n ≠ 0`. -/
  lam_ne_zero : ∀ n : Fin N, lam n ≠ 0
  /-- First coupled equation `(K_{12} ⋆_Q) φ_{12}^n + (K_3 ⋆_Q) φ_3^n = λ_n φ_{12}^n`. -/
  eig_coupled_top : ∀ n : Fin N,
    opK12 hh Q hQb (psi12 n) + opK3 hh Q hQb (psi3 n) = lam n • psi12 n
  /-- Second coupled equation `(K_3 ⋆_Q) φ_{12}^n + S_J (K_3 ⋆_Q) φ_3^n = λ_n φ_3^n`. -/
  eig_coupled_bot : ∀ n : Fin N,
    opK3 hh Q hQb (psi12 n) +
      auxOpS hh Q hQb (fun j ↦ Lp.memLp (phi j)) mu (opK3 hh Q hQb (psi3 n)) =
    lam n • psi3 n

private abbrev L2QProd (Q : Set Plane) := WithLp 2 (L2Q Q × L2Q Q)

private def blockOpCLM {Q : Set Plane} (A B C : L2Q Q →L[ℝ] L2Q Q) :
    L2QProd Q →L[ℝ] L2QProd Q :=
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ (L2Q Q) (L2Q Q)
  let fstL := (ContinuousLinearMap.fst ℝ (L2Q Q) (L2Q Q)).comp (e : L2QProd Q →L[ℝ] L2Q Q × L2Q Q)
  let sndL := (ContinuousLinearMap.snd ℝ (L2Q Q) (L2Q Q)).comp (e : L2QProd Q →L[ℝ] L2Q Q × L2Q Q)
  (e.symm : L2Q Q × L2Q Q →L[ℝ] L2QProd Q).comp
    ((A.comp fstL + B.comp sndL).prod (B.comp fstL + C.comp sndL))

private lemma blockOpCLM_apply {Q : Set Plane} (A B C : L2Q Q →L[ℝ] L2Q Q) (w : L2QProd Q) :
    blockOpCLM A B C w = WithLp.toLp 2 (A w.ofLp.1 + B w.ofLp.2, B w.ofLp.1 + C w.ofLp.2) :=
  rfl

private lemma isCompactOperator_blockOpCLM {Q : Set Plane} {A B C : L2Q Q →L[ℝ] L2Q Q}
    (hA : IsCompactOperator A) (hB : IsCompactOperator B) (hC : IsCompactOperator C) :
    IsCompactOperator (blockOpCLM A B C) := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ (L2Q Q) (L2Q Q)
  let eOut : L2Q Q × L2Q Q →L[ℝ] L2QProd Q := e.symm
  let fstL := (ContinuousLinearMap.fst ℝ (L2Q Q) (L2Q Q)).comp (e : L2QProd Q →L[ℝ] L2Q Q × L2Q Q)
  let sndL := (ContinuousLinearMap.snd ℝ (L2Q Q) (L2Q Q)).comp (e : L2QProd Q →L[ℝ] L2Q Q × L2Q Q)
  let inlL := eOut.comp (ContinuousLinearMap.inl ℝ (L2Q Q) (L2Q Q))
  let inrL := eOut.comp (ContinuousLinearMap.inr ℝ (L2Q Q) (L2Q Q))
  have heq : (blockOpCLM A B C : L2QProd Q → L2QProd Q) =
      (((inlL.comp (A.comp fstL) + inlL.comp (B.comp sndL)) +
        (inrL.comp (B.comp fstL) + inrL.comp (C.comp sndL)) : L2QProd Q →L[ℝ] L2QProd Q)) := by
    ext w
    apply WithLp.ofLp_injective
    ext <;> simp [blockOpCLM_apply, e, eOut, fstL, sndL, inlL, inrL]
  rw [heq]
  exact (((hA.comp_clm fstL).clm_comp inlL).add ((hB.comp_clm sndL).clm_comp inlL)).add
    (((hB.comp_clm fstL).clm_comp inrL).add ((hC.comp_clm sndL).clm_comp inrL))

private lemma isSymmetric_blockOpCLM {Q : Set Plane} {A B C : L2Q Q →L[ℝ] L2Q Q}
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) (hC : IsSelfAdjoint C) :
    (blockOpCLM A B C : L2QProd Q →ₗ[ℝ] L2QProd Q).IsSymmetric := by
  have hAs := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hA
  have hBs := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hB
  have hCs := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hC
  intro u v
  change ⟪blockOpCLM A B C u, v⟫ = ⟪u, blockOpCLM A B C v⟫
  simp only [blockOpCLM_apply, WithLp.prod_inner_apply, inner_add_left, inner_add_right]
  change ⟪(A : L2Q Q →ₗ[ℝ] L2Q Q) u.ofLp.1, v.ofLp.1⟫ +
      ⟪(B : L2Q Q →ₗ[ℝ] L2Q Q) u.ofLp.2, v.ofLp.1⟫ +
      (⟪(B : L2Q Q →ₗ[ℝ] L2Q Q) u.ofLp.1, v.ofLp.2⟫ +
        ⟪(C : L2Q Q →ₗ[ℝ] L2Q Q) u.ofLp.2, v.ofLp.2⟫) =
    ⟪u.ofLp.1, (A : L2Q Q →ₗ[ℝ] L2Q Q) v.ofLp.1⟫ +
      ⟪u.ofLp.1, (B : L2Q Q →ₗ[ℝ] L2Q Q) v.ofLp.2⟫ +
      (⟪u.ofLp.2, (B : L2Q Q →ₗ[ℝ] L2Q Q) v.ofLp.1⟫ +
        ⟪u.ofLp.2, (C : L2Q Q →ₗ[ℝ] L2Q Q) v.ofLp.2⟫)
  rw [hAs u.ofLp.1 v.ofLp.1, hBs u.ofLp.2 v.ofLp.1, hBs u.ofLp.1 v.ofLp.2, hCs u.ofLp.2 v.ofLp.2]
  ring

/-- Non-degenerate existence witness for `DoubleSpectralData` on the open unit disk `B(0, 1)` at
height `h = 1`, exhibiting `J ≥ 1` and `N ≥ 1` nontrivial spectral modes. -/
theorem exists_nondegenerate_doubleSpectralData :
    ∃ data : DoubleSpectralData (by norm_num : (0 : ℝ) < 1) (Metric.ball (0 : Plane) 1)
      Metric.isBounded_ball, 1 ≤ data.J ∧ 1 ≤ data.N := by
  let Q : Set Plane := Metric.ball (0 : Plane) 1
  have hh : (0 : ℝ) < 1 := by norm_num
  have hQb : Bornology.IsBounded Q := Metric.isBounded_ball
  have hfin : Fact ((volume : Measure Plane) Q < ⊤) :=
    ⟨(measure_mono subset_closure).trans_lt hQb.isCompact_closure.measure_lt_top⟩
  obtain ⟨s₁, b₁, μ₁, hμ₁_neg, heig₁⟩ := exists_orthonormal_eigenbasis_opK12 hh Q hQb
  have hs₁_ne : Nonempty s₁ := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    have hvol_pos : (0 : ℝ) < (volume Q).toReal :=
      ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 zero_lt_one).ne' hfin.out.ne
    let u₀ : L2Q Q := Lp.const 2 (volume.restrict Q) (1 : ℝ)
    have hu₀_zero : u₀ = 0 := (b₁.hasSum_repr u₀).unique hasSum_empty
    have hnorm : ‖u₀‖ ^ 2 = (volume Q).toReal := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      have hae : (fun x : Plane ↦ inner ℝ (u₀ x) (u₀ x)) =ᵐ[volume.restrict Q] fun _ ↦ (1 : ℝ) := by
        filter_upwards [Lp.coeFn_const 2 (volume.restrict Q) (1 : ℝ)] with x hx
        dsimp only [u₀]; rw [hx]; simp
      rw [integral_congr_ae hae]; simp [Measure.real_def]
    rw [hu₀_zero, norm_zero] at hnorm; linarith
  obtain ⟨j₀⟩ := hs₁_ne
  let phi : Fin 1 → L2Q Q := fun _ ↦ b₁ j₀
  let mu : Fin 1 → ℝ := fun _ ↦ μ₁ j₀
  have hphi_orth : Orthonormal ℝ phi :=
    ⟨fun _ ↦ b₁.orthonormal.1 j₀, fun i k hik ↦ absurd (Subsingleton.elim i k) hik⟩
  let L := blockOpCLM (opK12 hh Q hQb) (opK3 hh Q hQb)
    (auxOpS hh Q hQb (fun j ↦ Lp.memLp (phi j)) mu ∘L opK3 hh Q hQb)
  have hL_comp : IsCompactOperator L :=
    isCompactOperator_blockOpCLM (isCompactOperator_opK12 hh Q hQb)
      (isCompactOperator_opK3 hh Q hQb)
      ((isCompactOperator_auxOpS hh Q hQb _ mu).comp_clm (opK3 hh Q hQb))
  have hL_symm : (L : L2QProd Q →ₗ[ℝ] L2QProd Q).IsSymmetric :=
    isSymmetric_blockOpCLM (isSelfAdjoint_opK12 hh Q hQb) (isSelfAdjoint_opK3 hh Q hQb)
      (isSelfAdjoint_auxOpS_comp_opK3 hh Q hQb _ mu)
  obtain ⟨s₂, b₂, nu, hb₂_coe, heig₂⟩ :=
    ContinuousLinearMap.exists_hilbertBasis_forall_hasEigenvector hL_comp hL_symm
  have hb₂_apply : ∀ x : s₂, L (b₂ x) = nu x • b₂ x := fun x ↦ by
    rw [show b₂ x = (x : L2QProd Q) from congrFun hb₂_coe x]
    exact (heig₂ x).apply_eq_smul
  have hnu_ne : ∃ x₀ : s₂, nu x₀ ≠ 0 := by
    by_contra hall; push Not at hall
    let w₀ : L2QProd Q := WithLp.toLp 2 (phi 0, 0)
    have hLw₀ : L w₀ = 0 := by
      have hs := (b₂.hasSum_repr w₀).mapL L
      simp_rw [map_smul, hb₂_apply, hall, zero_smul, smul_zero] at hs
      exact hs.unique hasSum_zero
    have hcomp1 := congrArg (fun z : L2QProd Q ↦ z.ofLp.1) hLw₀
    simp only [L, blockOpCLM_apply, w₀, WithLp.ofLp_toLp, map_zero, add_zero,
      WithLp.ofLp_zero, Prod.fst_zero, phi, heig₁ j₀] at hcomp1
    have hphi_ne : b₁ j₀ ≠ 0 := fun hz ↦ by have := b₁.orthonormal.1 j₀; simp [hz] at this
    exact (smul_ne_zero (hμ₁_neg j₀).ne hphi_ne) hcomp1
  obtain ⟨x₀, hx₀_ne⟩ := hnu_ne
  refine ⟨{
    J := 1, N := 1, phi := phi, mu := mu, orthonormal_phi := hphi_orth
    mu_ne_zero := fun _ ↦ (hμ₁_neg j₀).ne, eig_opK12 := fun _ ↦ heig₁ j₀
    psi12 := fun _ ↦ (b₂ x₀).ofLp.1, psi3 := fun _ ↦ (b₂ x₀).ofLp.2, lam := fun _ ↦ nu x₀
    norm_sq_psi := fun _ ↦ by
      have h1 : ‖b₂ x₀‖ ^ 2 = 1 := by rw [b₂.orthonormal.1 x₀]; norm_num
      rwa [← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply, real_inner_self_eq_norm_sq,
        real_inner_self_eq_norm_sq] at h1
    orthogonal_psi := fun m n hmn ↦ absurd (Subsingleton.elim m n) hmn
    lam_ne_zero := fun _ ↦ hx₀_ne
    eig_coupled_top := fun _ ↦ by
      simpa [L, blockOpCLM_apply] using congrArg (fun z : L2QProd Q ↦ z.ofLp.1) (hb₂_apply x₀)
    eig_coupled_bot := fun _ ↦ by
      simpa [L, blockOpCLM_apply] using congrArg (fun z : L2QProd Q ↦ z.ofLp.2) (hb₂_apply x₀)
  }, le_rfl, le_rfl⟩

/-! ### 2. Mode coefficients and extended modes on `ℝ²` -/

/-- Spectral expansion coefficient `b_n := ⟪B_3^{\mathrm{meas}}, φ_{12}^n⟫ +
⟪S_J B_3^{\mathrm{meas}}, φ_3^n⟫` of measured field data `B_3^{\mathrm{meas}} ∈ L²(Q)`. -/
@[expose] def modeCoeff {h : ℝ} {hh : 0 < h} {Q : Set Plane} {hQb : Bornology.IsBounded Q}
    (data : DoubleSpectralData hh Q hQb) (b3Meas : L2Q Q) (n : Fin data.N) : ℝ :=
  ⟪b3Meas, data.psi12 n⟫ +
    ⟪auxOpS hh Q hQb (fun j ↦ Lp.memLp (data.phi j)) data.mu b3Meas, data.psi3 n⟫

theorem modeCoeff_def {h : ℝ} {hh : 0 < h} {Q : Set Plane} {hQb : Bornology.IsBounded Q}
    (data : DoubleSpectralData hh Q hQb) (b3Meas : L2Q Q) (n : Fin data.N) :
    modeCoeff data b3Meas n = ⟪b3Meas, data.psi12 n⟫ +
      ⟪auxOpS hh Q hQb (fun j ↦ Lp.memLp (data.phi j)) data.mu b3Meas, data.psi3 n⟫ := rfl

/-- Extended spatial basis mode `\widetilde{φ}_{12}^n(x)` defined across the entire plane `ℝ²`
via `(1 / λ_n) ∫_Q (K_{12}(x - t) φ_{12}^n(t) + K_3(x - t) φ_3^n(t)) d²t`. -/
@[expose] def extendedMode {h : ℝ} {hh : 0 < h} {Q : Set Plane} {hQb : Bornology.IsBounded Q}
    (data : DoubleSpectralData hh Q hQb) (n : Fin data.N) (x : Plane) : ℝ :=
  (1 / data.lam n) *
    ∫ t in Q, (kernelK12 h (x - t) * data.psi12 n t + kernelK3 h (x - t) * data.psi3 n t)

theorem extendedMode_def {h : ℝ} {hh : 0 < h} {Q : Set Plane} {hQb : Bornology.IsBounded Q}
    (data : DoubleSpectralData hh Q hQb) (n : Fin data.N) (x : Plane) :
    extendedMode data n x = (1 / data.lam n) *
      ∫ t in Q, (kernelK12 h (x - t) * data.psi12 n t + kernelK3 h (x - t) * data.psi3 n t) := rfl

private lemma integrable_cont_sub_mul_L2Q {Q : Set Plane} (hQb : Bornology.IsBounded Q)
    {K : Plane → ℝ} (hK : Continuous K) (u : L2Q Q) (x : Plane) :
    Integrable (fun t : Plane ↦ K (x - t) * u t) (volume.restrict Q) := by
  have : Fact ((volume : Measure Plane) Q < ⊤) :=
    ⟨(measure_mono subset_closure).trans_lt hQb.isCompact_closure.measure_lt_top⟩
  have hcont : Continuous (fun t : Plane ↦ K (x - t)) :=
    hK.comp (continuous_const.sub continuous_id)
  obtain ⟨C, hC⟩ := hQb.isCompact_closure.exists_bound_of_continuousOn hcont.continuousOn
  have hae : ∀ᵐ t ∂(volume.restrict Q), t ∈ closure Q :=
    ae_mono (Measure.restrict_mono subset_closure le_rfl)
      (ae_restrict_mem isClosed_closure.measurableSet)
  have hmem : MemLp (fun t : Plane ↦ K (x - t)) 2 (volume.restrict Q) :=
    MemLp.of_bound hcont.aestronglyMeasurable C (hae.mono fun t ht ↦ hC t ht)
  exact hmem.integrable_mul (Lp.memLp u)

/-- **Mode consistency on `Q`**: for every mode index `n < data.N`, the extended mode
`\widetilde{φ}_{12}^n` agrees almost everywhere on `Q` with `φ_{12}^n`. -/
theorem extendedMode_ae_eqOn_Q {h : ℝ} {hh : 0 < h} {Q : Set Plane}
    {hQb : Bornology.IsBounded Q} (data : DoubleSpectralData hh Q hQb) (n : Fin data.N) :
    (extendedMode data n : Plane → ℝ) =ᵐ[volume.restrict Q] (data.psi12 n : Plane → ℝ) := by
  have heig_ae :
      ((opK12 hh Q hQb (data.psi12 n) + opK3 hh Q hQb (data.psi3 n) : L2Q Q) : Plane → ℝ) =ᵐ[
        volume.restrict Q] ((data.lam n • data.psi12 n : L2Q Q) : Plane → ℝ) := by
    rw [data.eig_coupled_top n]
  filter_upwards [heig_ae,
    Lp.coeFn_add (opK12 hh Q hQb (data.psi12 n)) (opK3 hh Q hQb (data.psi3 n)),
    Lp.coeFn_smul (data.lam n) (data.psi12 n), coeFn_opK12 hh Q hQb (data.psi12 n),
    coeFn_opK3 hh Q hQb (data.psi3 n)] with x heig hadd hsmul hk12 hk3
  rw [hadd, Pi.add_apply, hk12, hk3, hsmul, Pi.smul_apply, smul_eq_mul] at heig
  rw [extendedMode_def,
    integral_add (integrable_cont_sub_mul_L2Q hQb (continuous_kernelK12 hh) (data.psi12 n) x)
      (integrable_cont_sub_mul_L2Q hQb (continuous_kernelK3 hh) (data.psi3 n) x),
    heig, one_div, inv_mul_cancel_left₀ (data.lam_ne_zero n)]

/-! ### 3. Extrapolated field `B_3^{\mathrm{ext}}`, real-analyticity, and modal projection -/

/-- The extrapolated vertical magnetic field `B_3^{\mathrm{ext}}(x) = ∑_n b_n
\widetilde{φ}_{12}^n(x)` evaluated at `x ∈ ℝ²`. -/
@[expose] def extrapolatedField {h : ℝ} {hh : 0 < h} {Q : Set Plane} {hQb : Bornology.IsBounded Q}
    (data : DoubleSpectralData hh Q hQb) (b3Meas : L2Q Q) (x : Plane) : ℝ :=
  ∑ n : Fin data.N, modeCoeff data b3Meas n * extendedMode data n x

theorem extrapolatedField_def {h : ℝ} {hh : 0 < h} {Q : Set Plane} {hQb : Bornology.IsBounded Q}
    (data : DoubleSpectralData hh Q hQb) (b3Meas : L2Q Q) (x : Plane) :
    extrapolatedField data b3Meas x =
      ∑ n : Fin data.N, modeCoeff data b3Meas n * extendedMode data n x := rfl

private def stripDom (h : ℝ) : Set (Fin 2 → ℂ) :=
  {z | |(z 0).im| < h / 2 ∧ |(z 1).im| < h / 2}

private def embedR2 (x : Plane) : Fin 2 → ℂ := fun i ↦ (x i : ℂ)

private def realPartR2 (z : Fin 2 → ℂ) : Plane := WithLp.toLp 2 fun i ↦ (z i).re

private def cQuad (h : ℝ) (t : Plane) (z : Fin 2 → ℂ) : ℂ :=
  (z 0 - (t 0 : ℂ)) ^ 2 + (z 1 - (t 1 : ℂ)) ^ 2 + (h : ℂ) ^ 2

private def cPoisson (h : ℝ) (t : Plane) (z : Fin 2 → ℂ) : ℂ :=
  (h : ℂ) / (((2 * Real.pi : ℝ) : ℂ) * (cQuad h t z) ^ ((3 : ℂ) / 2))

private lemma norm_sq_r2 (u : Plane) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
  simp [sq]

private lemma re_cQuad_ge {h : ℝ} (hh : 0 < h) (t : Plane) {z : Fin 2 → ℂ} (hz : z ∈ stripDom h) :
    (‖realPartR2 z - t‖ ^ 2 + h ^ 2) / 2 ≤ (cQuad h t z).re := by
  have hre : (cQuad h t z).re =
      ‖realPartR2 z - t‖ ^ 2 + h ^ 2 - ((z 0).im ^ 2 + (z 1).im ^ 2) := by
    have hn : ‖realPartR2 z - t‖ ^ 2 = ((z 0).re - t 0) ^ 2 + ((z 1).re - t 1) ^ 2 := by
      rw [norm_sq_r2]; simp [realPartR2]
    rw [hn]; simp [cQuad, sq]; ring
  have h0 : (z 0).im ^ 2 ≤ (h / 2) ^ 2 := by
    rw [← sq_abs]; exact sq_le_sq.mpr (by rw [abs_abs, abs_of_pos (half_pos hh)]; exact hz.1.le)
  have h1 : (z 1).im ^ 2 ≤ (h / 2) ^ 2 := by
    rw [← sq_abs]; exact sq_le_sq.mpr (by rw [abs_abs, abs_of_pos (half_pos hh)]; exact hz.2.le)
  rw [hre]; nlinarith [sq_nonneg ‖realPartR2 z - t‖]

private lemma cQuad_mem_slitPlane {h : ℝ} (hh : 0 < h) (t : Plane) {z : Fin 2 → ℂ}
    (hz : z ∈ stripDom h) : cQuad h t z ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]; left
  exact (by positivity : 0 < (‖realPartR2 z - t‖ ^ 2 + h ^ 2) / 2).trans_le (re_cQuad_ge hh t hz)

private lemma cPoisson_denom_ne_zero {h : ℝ} (hh : 0 < h) (t : Plane) {z : Fin 2 → ℂ}
    (hz : z ∈ stripDom h) :
    (((2 * Real.pi : ℝ) : ℂ) * (cQuad h t z) ^ ((3 : ℂ) / 2)) ≠ 0 := by
  refine mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity [Real.pi_pos])) ?_
  rw [Ne, Complex.cpow_eq_zero_iff]; rintro ⟨h0, _⟩
  have hre := re_cQuad_ge hh t hz; rw [h0, Complex.zero_re] at hre
  linarith [show 0 < (‖realPartR2 z - t‖ ^ 2 + h ^ 2) / 2 by positivity]

private lemma norm_cPoisson_le {h : ℝ} (hh : 0 < h) (z₀ z : Fin 2 → ℂ)
    (hzball : z ∈ closedBall z₀ 1) (hz : z ∈ stripDom h) (t : Plane) :
    ‖cPoisson h t z‖ ≤
      ((h / (2 * Real.pi)) * (2 ^ ((3 : ℝ) / 2)) * (2 + 4 / h ^ 2) ^ ((3 : ℝ) / 2)) *
        (‖realPartR2 z₀ - t‖ ^ 2 + h ^ 2) ^ (-(3 : ℝ) / 2) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpos_r : 0 < ‖realPartR2 z - t‖ ^ 2 + h ^ 2 := by positivity
  have hpos_r0 : 0 < ‖realPartR2 z₀ - t‖ ^ 2 + h ^ 2 := by positivity
  have hpow_ge : ((‖realPartR2 z - t‖ ^ 2 + h ^ 2) / 2) ^ ((3 : ℝ) / 2) ≤
      ‖(cQuad h t z) ^ ((3 : ℂ) / 2)‖ := by
    rw [show ((3 : ℂ) / 2) = (((3 : ℝ) / 2 : ℝ) : ℂ) by norm_num, Complex.norm_cpow_real]
    exact Real.rpow_le_rpow (by positivity)
      ((re_cQuad_ge hh t hz).trans (Complex.re_le_norm _)) (by norm_num)
  have hshift : ‖realPartR2 z₀ - t‖ ^ 2 + h ^ 2 ≤
      (2 + 4 / h ^ 2) * (‖realPartR2 z - t‖ ^ 2 + h ^ 2) := by
    have hdiff : ‖realPartR2 z₀ - realPartR2 z‖ ^ 2 ≤ 2 := by
      have hc (i : Fin 2) : |(z₀ i).re - (z i).re| ≤ 1 := by
        calc |(z₀ i).re - (z i).re| = |((z - z₀) i).re| := by rw [abs_sub_comm]; simp
          _ ≤ ‖(z - z₀) i‖ := Complex.abs_re_le_norm _
          _ ≤ ‖z - z₀‖ := norm_le_pi_norm (z - z₀) i
          _ ≤ 1 := by simpa [dist_eq_norm] using mem_closedBall.mp hzball
      rw [norm_sq_r2]; simp only [PiLp.sub_apply, realPartR2]
      nlinarith [abs_le.mp (hc 0), abs_le.mp (hc 1)]
    have htri : ‖realPartR2 z₀ - t‖ ^ 2 ≤
        2 * ‖realPartR2 z - t‖ ^ 2 + 2 * ‖realPartR2 z₀ - realPartR2 z‖ ^ 2 := by
      have hle : ‖realPartR2 z₀ - t‖ ≤ ‖realPartR2 z - t‖ + ‖realPartR2 z₀ - realPartR2 z‖ := by
        rw [add_comm]; simpa [sub_add_sub_cancel] using
          norm_add_le (realPartR2 z₀ - realPartR2 z) (realPartR2 z - t)
      nlinarith [pow_le_pow_left₀ (norm_nonneg _) hle 2,
        sq_nonneg (‖realPartR2 z - t‖ - ‖realPartR2 z₀ - realPartR2 z‖)]
    have hmul : (2 + 4 / h ^ 2) * (‖realPartR2 z - t‖ ^ 2 + h ^ 2) =
        2 * ‖realPartR2 z - t‖ ^ 2 + 4 + (4 / h ^ 2) * ‖realPartR2 z - t‖ ^ 2 + 2 * h ^ 2 := by
      field_simp [hh.ne']; ring
    have hnn1 : 0 ≤ (4 / h ^ 2) * ‖realPartR2 z - t‖ ^ 2 := by positivity
    linarith [sq_nonneg h]
  have hcomp : (‖realPartR2 z - t‖ ^ 2 + h ^ 2) ^ (-(3 : ℝ) / 2) ≤
      (2 + 4 / h ^ 2) ^ ((3 : ℝ) / 2) * (‖realPartR2 z₀ - t‖ ^ 2 + h ^ 2) ^ (-(3 : ℝ) / 2) := by
    rw [neg_div, Real.rpow_neg hpos_r.le, Real.rpow_neg hpos_r0.le, ← div_eq_mul_inv,
      le_div_iff₀ (Real.rpow_pos_of_pos hpos_r0 _),
      inv_mul_le_iff₀ (Real.rpow_pos_of_pos hpos_r _), mul_comm]
    have hpow := Real.rpow_le_rpow hpos_r0.le hshift (by norm_num : (0 : ℝ) ≤ 3 / 2)
    rwa [Real.mul_rpow (by positivity) hpos_r.le] at hpow
  rw [cPoisson, norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hh.le,
    Real.norm_of_nonneg (by positivity)]
  calc h / (2 * Real.pi * ‖(cQuad h t z) ^ ((3 : ℂ) / 2)‖)
    _ ≤ h / (2 * Real.pi * ((‖realPartR2 z - t‖ ^ 2 + h ^ 2) / 2) ^ ((3 : ℝ) / 2)) := by gcongr
    _ = ((h / (2 * Real.pi)) * (2 ^ ((3 : ℝ) / 2))) *
          (‖realPartR2 z - t‖ ^ 2 + h ^ 2) ^ (-(3 : ℝ) / 2) := by
        rw [Real.div_rpow hpos_r.le (by norm_num), neg_div, Real.rpow_neg hpos_r.le]
        field_simp [(Real.rpow_pos_of_pos hpos_r _).ne',
          (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _).ne', hpi.ne']
    _ ≤ ((h / (2 * Real.pi)) * (2 ^ ((3 : ℝ) / 2)) * (2 + 4 / h ^ 2) ^ ((3 : ℝ) / 2)) *
          (‖realPartR2 z₀ - t‖ ^ 2 + h ^ 2) ^ (-(3 : ℝ) / 2) := by
        rw [mul_assoc ((h / (2 * Real.pi)) * (2 ^ ((3 : ℝ) / 2)))]
        exact mul_le_mul_of_nonneg_left hcomp (by positivity)

private lemma analyticOnNhd_integral_poissonKernel {h : ℝ} (hh : 0 < h)
    {M : Plane → ℝ} (hM : MemLp M 2 volume) :
    AnalyticOnNhd ℝ (fun x : Plane ↦ ∫ t, poissonKernel h (x - t) * M t) Set.univ := by
  let F : Plane → (Fin 2 → ℂ) → ℂ := fun t z ↦ cPoisson h t z * (M t : ℂ)
  set C : ℝ := (h / (2 * Real.pi)) * (2 ^ ((3 : ℝ) / 2)) * (2 + 4 / h ^ 2) ^ ((3 : ℝ) / 2)
  let dom (w : Fin 2 → ℂ) (t : Plane) : ℝ :=
    C * ((‖realPartR2 w - t‖ ^ 2 + h ^ 2) ^ (-(3 : ℝ) / 2) * ‖M t‖)
  have hdom_int : ∀ w : Fin 2 → ℂ, Integrable (dom w) volume := fun w ↦
    (integrable_bracket_inv_three_halves_mul hh (realPartR2 w) hM).const_mul C
  have hpt_bd : ∀ z₀ z : Fin 2 → ℂ, z ∈ closedBall z₀ 1 → z ∈ stripDom h → ∀ t : Plane,
      ‖F t z‖ ≤ dom z₀ t := fun z₀ z hzb hz t ↦ by
    dsimp only [F, dom]; rw [norm_mul, Complex.norm_real, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (norm_cPoisson_le hh z₀ z hzb hz t) (norm_nonneg _)
  have hopen : IsOpen (stripDom h) :=
    (isOpen_lt (continuous_abs.comp (Complex.continuous_im.comp (continuous_apply 0)))
      continuous_const).inter
      (isOpen_lt (continuous_abs.comp (Complex.continuous_im.comp (continuous_apply 1)))
        continuous_const)
  have hholo : AnalyticOnNhd ℂ (fun z ↦ ∫ t, F t z) (stripDom h) := by
    refine Complex.analyticOnNhd_integral_of_norm_le hopen (fun z hz ↦ ?_)
      (.of_forall fun t ↦ ?_) (fun z₀ _ ↦ ⟨1, zero_lt_one, ∫ t, dom z₀ t, fun z hz ↦
        integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _) (hdom_int z₀)
          (.of_forall (hpt_bd z₀ z hz.1 hz.2))⟩)
    · have hcont : Continuous fun t : Plane ↦ cPoisson h t z := by
        have hq : Continuous fun t : Plane ↦ cQuad h t z := by unfold cQuad; fun_prop
        exact continuous_const.div (continuous_const.mul (continuousOn_univ.mp
          (hq.continuousOn.cpow_const fun t _ ↦ cQuad_mem_slitPlane hh t hz)))
          (fun t ↦ cPoisson_denom_ne_zero hh t hz)
      exact (hdom_int z).mono' (hcont.aestronglyMeasurable.mul
        (Complex.continuous_ofReal.comp_aestronglyMeasurable hM.aestronglyMeasurable))
        (.of_forall (hpt_bd z z (mem_closedBall_self zero_le_one) hz))
    · refine DifferentiableOn.mul_const (fun z hz ↦ ?_) _
      have hq : DifferentiableWithinAt ℂ (cQuad h t) (stripDom h) z := by unfold cQuad; fun_prop
      have hden : DifferentiableWithinAt ℂ
          (fun w : Fin 2 → ℂ ↦ (((2 * Real.pi : ℝ) : ℂ) * (cQuad h t w) ^ ((3 : ℂ) / 2)))
          (stripDom h) z := (hq.cpow_const (cQuad_mem_slitPlane hh t hz)).const_mul _
      convert (differentiableWithinAt_const (h : ℂ)).mul
        (hden.inv (cPoisson_denom_ne_zero hh t hz)) using 1
      ext w; simp [cPoisson, div_eq_mul_inv]
  let L : Plane →L[ℝ] (Fin 2 → ℂ) :=
    { toFun := embedR2, map_add' := fun x y ↦ by ext i; simp [embedR2]
      map_smul' := fun c x ↦ by ext i; simp [embedR2]
      cont := continuous_pi fun i ↦ Complex.continuous_ofReal.comp
        (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) i : Plane →L[ℝ] ℝ).continuous }
  have heq : (fun x : Plane ↦ ∫ t, poissonKernel h (x - t) * M t) =
      fun x : Plane ↦ Complex.reCLM (∫ t, F t (embedR2 x)) := by
    ext x
    have hpt : (fun t : Plane ↦ F t (embedR2 x)) =
        fun t : Plane ↦ Complex.ofRealCLM (poissonKernel h (x - t) * M t) := by
      ext t
      have hpos : 0 < ‖x - t‖ ^ 2 + h ^ 2 := by positivity
      have hquad : cQuad h t (embedR2 x) = ((‖x - t‖ ^ 2 + h ^ 2 : ℝ) : ℂ) := by
        rw [norm_sq_r2]; simp [cQuad, embedR2, sq]
      simp only [F, cPoisson, hquad, show ((3 : ℂ) / 2) = (((3 : ℝ) / 2 : ℝ) : ℂ) by norm_num,
        ← Complex.ofReal_cpow hpos.le, poissonKernel_def, Complex.ofRealCLM_apply]
      push_cast; ring
    have hint : Integrable (fun t : Plane ↦ poissonKernel h (x - t) * M t) volume :=
      ((memLp_poissonKernel hh).comp_measurePreserving
        (volume.measurePreserving_sub_left x)).integrable_mul hM
    rw [hpt, Complex.ofRealCLM.integral_comp_comm hint]; simp [Complex.reCLM_apply]
  rw [heq]; intro x _
  exact (Complex.reCLM.analyticAt _).comp
    (((hholo (embedR2 x) (by simp [stripDom, embedR2, half_pos hh])).restrictScalars).comp
      (L.analyticOnNhd Set.univ x (Set.mem_univ x)))

private def extPatchL2 {Q : Set Plane} (u : L2Q Q) : Plane → ℝ :=
  (toMeasurable volume Q).indicator u

private lemma memLp_extPatchL2 {Q : Set Plane} (u : L2Q Q) : MemLp (extPatchL2 u) 2 volume := by
  rw [extPatchL2, memLp_indicator_iff_restrict
    (measurableSet_toMeasurable volume Q).nullMeasurableSet,
    Measure.restrict_toMeasurable_of_sfinite Q]; exact Lp.memLp u

private lemma setIntegral_mul_L2Q_eq {Q : Set Plane} (K : Plane → ℝ) (u : L2Q Q) (x : Plane) :
    ∫ t in Q, K (x - t) * u t = ∫ t, K (x - t) * extPatchL2 u t := by
  have h_ind : (fun t : Plane ↦ K (x - t) * extPatchL2 u t) =
      (toMeasurable volume Q).indicator (fun t : Plane ↦ K (x - t) * u t) := by
    ext t; by_cases ht : t ∈ toMeasurable volume Q <;> simp [extPatchL2, ht]
  rw [h_ind, integral_indicator (measurableSet_toMeasurable volume Q),
    Measure.restrict_toMeasurable_of_sfinite Q]

/-- **Real-analyticity of the extrapolated field on `ℝ²`**: for any `b3Meas ∈ L²(Q)`,
`x ↦ B_3^{\mathrm{ext}}(x)` is real-analytic everywhere on `ℝ²`. -/
theorem analyticOnNhd_extrapolatedField {h : ℝ} {hh : 0 < h} {Q : Set Plane}
    {hQb : Bornology.IsBounded Q} (data : DoubleSpectralData hh Q hQb) (b3Meas : L2Q Q) :
    AnalyticOnNhd ℝ (extrapolatedField data b3Meas) Set.univ := by
  have hmode : ∀ n : Fin data.N, AnalyticOnNhd ℝ (extendedMode data n) Set.univ := by
    intro n
    have hfun : extendedMode data n = fun x : Plane ↦ (1 / data.lam n) *
        ((-(1 / 2 : ℝ)) * (∫ t, poissonKernel h (x - t) * extPatchL2 (data.psi12 n) t) +
          forwardB3Univ h 0 0 (extPatchL2 (data.psi3 n)) x) := by
      ext x
      rw [extendedMode_def,
        integral_add (integrable_cont_sub_mul_L2Q hQb (continuous_kernelK12 hh) (data.psi12 n) x)
          (integrable_cont_sub_mul_L2Q hQb (continuous_kernelK3 hh) (data.psi3 n) x),
        setIntegral_mul_L2Q_eq (kernelK12 h), setIntegral_mul_L2Q_eq (kernelK3 h),
        forwardB3Univ_eq]
      simp_rw [kernelK12_def, kernelK3_def, mul_assoc, integral_const_mul]
      simp
    rw [hfun]
    intro x hx
    exact (analyticAt_const (v := 1 / data.lam n)).mul
      (((analyticAt_const (v := -(1 / 2 : ℝ))).mul
        (analyticOnNhd_integral_poissonKernel hh (memLp_extPatchL2 (data.psi12 n)) x hx)).add
        (analyticOnNhd_forwardB3Univ hh MemLp.zero MemLp.zero
          (memLp_extPatchL2 (data.psi3 n)) x hx))
  intro x hx
  have hsum : ∀ s : Finset (Fin data.N), AnalyticAt ℝ
      (fun y : Plane ↦ ∑ n ∈ s, modeCoeff data b3Meas n * extendedMode data n y) x := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using analyticAt_const (v := (0 : ℝ))
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact ((analyticAt_const (v := modeCoeff data b3Meas a)).mul (hmode a x hx)).add ih
  exact hsum Finset.univ

/-- **Modal projection consistency on `Q`**: on the measurement patch `Q`, `B_3^{\mathrm{ext}}`
agrees almost everywhere with the truncated modal sum `∑_n b_n φ_{12}^n`. -/
theorem extrapolatedField_ae_eq_modalProj {h : ℝ} {hh : 0 < h} {Q : Set Plane}
    {hQb : Bornology.IsBounded Q} (data : DoubleSpectralData hh Q hQb) (b3Meas : L2Q Q) :
    (extrapolatedField data b3Meas : Plane → ℝ) =ᵐ[volume.restrict Q]
      fun x ↦ ∑ n : Fin data.N, modeCoeff data b3Meas n * data.psi12 n x := by
  have hall : ∀ᵐ x ∂(volume.restrict Q),
      ∀ n : Fin data.N, extendedMode data n x = data.psi12 n x :=
    ae_all_iff.mpr fun n ↦ extendedMode_ae_eqOn_Q data n
  filter_upwards [hall] with x hx
  rw [extrapolatedField_def]
  exact Finset.sum_congr rfl fun n _ ↦ by rw [hx n]

/-! ### 4. Non-degenerate intended-domain witness on the open unit disk -/

/-- Non-degenerate intended-domain witness on the open unit disk `Q = B(0, 1)` at height `h = 1`:
for `M₁ = 0`, `M₂ = 0` (representing `0 ∈ TauCeti.W1p (volume : Measure Plane) ⊤ 2`) and a smooth
compactly supported radial bump magnetization `M₃ ≥ 0` supported in `B(0, 1 / 2) ⊆ Q` with
`M₃ 0 = 1`, the forward field satisfies `B_3(0, 1) > 0` (`B_3(0, 1) ≠ 0`) and
`forwardB3 1 Q M₁ M₂ M₃ = forwardB3Univ 1 M₁ M₂ M₃` everywhere on `ℝ²`. -/
theorem unitDisk_witness :
    let Q : Set Plane := Metric.ball (0 : Plane) 1
    ∃ (u₁ u₂ : TauCeti.W1p (volume : Measure Plane) ⊤ 2) (M₁ M₂ M₃ : Plane → ℝ),
      IsOpen Q ∧ Bornology.IsBounded Q ∧ Q.Nonempty ∧
      TauCeti.W1p.value u₁ =ᵐ[volume] M₁ ∧ TauCeti.W1p.value u₂ =ᵐ[volume] M₂ ∧
      MemLp M₃ 2 volume ∧
      Function.support M₁ ⊆ Q ∧ Function.support M₂ ⊆ Q ∧ Function.support M₃ ⊆ Q ∧
      (∀ x : Plane, 0 ≤ M₃ x) ∧ M₃ 0 = 1 ∧
      0 < forwardB3 1 Q M₁ M₂ M₃ 0 ∧ forwardB3 1 Q M₁ M₂ M₃ 0 ≠ 0 ∧
      ∀ x : Plane, forwardB3 1 Q M₁ M₂ M₃ x = forwardB3Univ 1 M₁ M₂ M₃ x := by
  intro Q
  let bump : ContDiffBump (0 : Plane) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  let M₃ : Plane → ℝ := bump
  have hM₃_supp_eq : Function.support M₃ = Metric.ball (0 : Plane) (1 / 2) := bump.support_eq
  have hM₃_supp : Function.support M₃ ⊆ Q := by
    rw [hM₃_supp_eq]; exact Metric.ball_subset_ball (by norm_num)
  have hM₃_memLp : MemLp M₃ 2 volume :=
    bump.continuous.memLp_of_hasCompactSupport bump.hasCompactSupport
  have hM₃_zero : M₃ 0 = 1 :=
    bump.one_of_mem_closedBall (Metric.mem_closedBall_self bump.rIn_pos.le)
  have hB3_pos : 0 < forwardB3 1 Q 0 0 M₃ 0 := by
    rw [forwardB3_def]; simp only [Pi.zero_apply, mul_zero, integral_zero, sub_zero]
    let g : Plane → ℝ := fun t ↦ -(poissonKernelDh 1 (0 - t) * M₃ t)
    have hg_nonneg : 0 ≤ g := fun t ↦ by
      change 0 ≤ g t; dsimp only [g]
      by_cases ht : t ∈ Metric.ball (0 : Plane) (1 / 2)
      · rw [Metric.mem_ball, dist_zero_right] at ht
        have hdh : poissonKernelDh 1 (0 - t) ≤ 0 := by
          rw [poissonKernelDh_def]
          refine div_nonpos_of_nonpos_of_nonneg ?_ (by positivity [Real.pi_pos])
          simp only [zero_sub, norm_neg]; nlinarith [norm_nonneg t]
        linarith [mul_nonpos_of_nonpos_of_nonneg hdh (bump.nonneg' t)]
      · simp [Function.notMem_support.mp (by rwa [hM₃_supp_eq])]
    have hg_ne : g 0 ≠ 0 := by
      have hdh0 : poissonKernelDh 1 (0 - 0) = -1 / Real.pi := by
        rw [poissonKernelDh_def]; simp; ring
      dsimp only [g]; rw [hdh0, hM₃_zero]; norm_num
    have hpos : 0 < ∫ t, g t := MeasureTheory.integral_pos_of_integrable_nonneg_ne_zero
      (((contDiff_poissonKernelDh zero_lt_one).continuous.comp
        (continuous_const.sub continuous_id)).mul bump.continuous).neg
      (integrable_poissonKernelDh_mul_of_memLp zero_lt_one hM₃_memLp 0).neg hg_nonneg hg_ne
    have hset : ∫ t in Q, g t = ∫ t, g t := setIntegral_eq_integral_of_forall_compl_eq_zero
      fun t ht ↦ by simp [g, Function.notMem_support.mp fun hm ↦ ht (hM₃_supp hm)]
    have hneg_eq : ∫ t in Q, poissonKernelDh 1 (0 - t) * M₃ t = -(∫ t in Q, g t) := by
      simp [g, integral_neg]
    linarith
  have hval0 : TauCeti.W1p.value (0 : TauCeti.W1p (volume : Measure Plane) ⊤ 2) =ᵐ[volume] 0 := by
    rw [← TauCeti.W1p.valueL_apply, map_zero]
    simpa using Lp.coeFn_zero ℝ 2 (volume.restrict ((⊤ : TopologicalSpace.Opens Plane) : Set Plane))
  exact ⟨0, 0, 0, 0, M₃, Metric.isOpen_ball, Metric.isBounded_ball,
    ⟨0, Metric.mem_ball_self zero_lt_one⟩, hval0, hval0, hM₃_memLp, by simp, by simp, hM₃_supp,
    fun _ ↦ bump.nonneg, hM₃_zero, hB3_pos, hB3_pos.ne',
    fun x ↦ forwardB3_eq_forwardB3Univ (by simp) (by simp) hM₃_supp x⟩

/-! ### 4. Source erratum counterexample for the bottom-left entry in Algorithm step `(iv)` -/

/-- The asymmetric `2 × 2` block operator literally printed in Algorithm step `(iv)` of
`arXiv:2411.09331v1` (`ponomarev_paper_preprint.tex`, line 139), which repeats `K_{12} ⋆_Q` in the
bottom-left entry instead of `K_3 ⋆_Q`. -/
def printedBlockOpL {h : ℝ} (hh : 0 < h) (Q : Set Plane) (hQb : Bornology.IsBounded Q)
    {J : ℕ} {φ : Fin J → Plane → ℝ} (hφ : ∀ j : Fin J, MemLp (φ j) 2 (volume.restrict Q))
    (μ : Fin J → ℝ) : WithLp 2 (L2Q Q × L2Q Q) →L[ℝ] WithLp 2 (L2Q Q × L2Q Q) :=
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ (L2Q Q) (L2Q Q)
  let fstL := (ContinuousLinearMap.fst ℝ (L2Q Q) (L2Q Q)).comp
    (e : L2QProd Q →L[ℝ] L2Q Q × L2Q Q)
  let sndL := (ContinuousLinearMap.snd ℝ (L2Q Q) (L2Q Q)).comp
    (e : L2QProd Q →L[ℝ] L2Q Q × L2Q Q)
  (e.symm : L2Q Q × L2Q Q →L[ℝ] L2QProd Q).comp
    ((opK12 hh Q hQb ∘L fstL + opK3 hh Q hQb ∘L sndL).prod
      (opK12 hh Q hQb ∘L fstL + (auxOpS hh Q hQb hφ μ ∘L opK3 hh Q hQb) ∘L sndL))

private lemma printedBlockOpL_apply {h : ℝ} (hh : 0 < h) (Q : Set Plane)
    (hQb : Bornology.IsBounded Q) {J : ℕ} {φ : Fin J → Plane → ℝ}
    (hφ : ∀ j : Fin J, MemLp (φ j) 2 (volume.restrict Q)) (μ : Fin J → ℝ) (w : L2QProd Q) :
    printedBlockOpL hh Q hQb hφ μ w =
      WithLp.toLp 2 (opK12 hh Q hQb w.ofLp.1 + opK3 hh Q hQb w.ofLp.2,
        opK12 hh Q hQb w.ofLp.1 + auxOpS hh Q hQb hφ μ (opK3 hh Q hQb w.ofLp.2)) :=
  rfl

/-- Counterexample showing that the literal block operator `printedBlockOpL` printed in Algorithm
step `(iv)` of `arXiv:2411.09331v1` (`ponomarev_paper_preprint.tex`, line 139) fails
`IsSelfAdjoint` on `[L²(Q)]²` for the intended-domain disk `Q = B(0, 1 / 2)` at height `h = 1`,
regardless of the truncation rank `J` and eigenmodes `(φ, μ)`. -/
theorem not_isSelfAdjoint_printedBlockOpL {J : ℕ} {φ : Fin J → Plane → ℝ}
    (hφ : ∀ j : Fin J, MemLp (φ j) 2 (volume.restrict (Metric.ball (0 : Plane) (1 / 2))))
    (μ : Fin J → ℝ) :
    ¬ IsSelfAdjoint
      (printedBlockOpL zero_lt_one (Metric.ball (0 : Plane) (1 / 2))
        Metric.isBounded_ball hφ μ) := by
  let Q : Set Plane := Metric.ball (0 : Plane) (1 / 2)
  have hQb : Bornology.IsBounded Q := Metric.isBounded_ball
  have hQfin : Fact ((volume : Measure Plane) Q < ⊤) :=
    ⟨(measure_mono subset_closure).trans_lt hQb.isCompact_closure.measure_lt_top⟩
  let oneQ : L2Q Q := (memLp_const (1 : ℝ)).toLp (fun _ : Plane ↦ (1 : ℝ))
  have honeQ_ae : (oneQ : Plane → ℝ) =ᵐ[volume.restrict Q] fun _ ↦ (1 : ℝ) := MemLp.coeFn_toLp _
  let u : L2QProd Q := WithLp.toLp 2 (0, oneQ)
  let v : L2QProd Q := WithLp.toLp 2 (oneQ, 0)
  let B : Set Plane := Metric.ball (0 : Plane) (1 / 4)
  have hBQ : B ⊆ Q := Metric.ball_subset_ball (by norm_num)
  have hBfin : (volume : Measure Plane) B < ⊤ := (measure_mono hBQ).trans_lt hQfin.out
  have hB_pos : 0 < (volume : Measure Plane).real B :=
    ENNReal.toReal_pos (Metric.isOpen_ball.measure_pos volume
      ⟨0, Metric.mem_ball_self (by norm_num)⟩).ne' hBfin.ne
  have hQ_pos : 0 < (volume : Measure Plane).real Q :=
    ENNReal.toReal_pos (Metric.isOpen_ball.measure_pos volume
      ⟨0, Metric.mem_ball_self (by norm_num)⟩).ne' hQfin.out.ne
  have hK3_nonneg : ∀ x ∈ Q, ∀ t ∈ Q, 0 ≤ kernelK3 1 (x - t) := by
    intro x hx t ht
    rw [Metric.mem_ball, dist_zero_right] at hx ht
    have hnorm : ‖x - t‖ ≤ 1 := by linarith [norm_sub_le x t]
    rw [kernelK3_def, poissonKernelDh_def]
    have hnum : ‖x - t‖ ^ 2 - 2 * 1 ^ 2 ≤ 0 := by nlinarith [norm_nonneg (x - t)]
    have hden : 0 < 2 * Real.pi * (‖x - t‖ ^ 2 + 1 ^ 2) ^ ((5 : ℝ) / 2) := by
      positivity [Real.pi_pos]
    have hquot : (‖x - t‖ ^ 2 - 2 * 1 ^ 2) /
        (2 * Real.pi * (‖x - t‖ ^ 2 + 1 ^ 2) ^ ((5 : ℝ) / 2)) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg hnum hden.le
    linarith
  let c : ℝ := (7 / 4) / (4 * Real.pi * (2 : ℝ) ^ ((5 : ℝ) / 2))
  have hc_pos : 0 < c := by dsimp only [c]; positivity [Real.pi_pos]
  have hK3_lower : ∀ x ∈ B, ∀ t ∈ B, c ≤ kernelK3 1 (x - t) := by
    intro x hx t ht
    rw [Metric.mem_ball, dist_zero_right] at hx ht
    have hnorm : ‖x - t‖ ≤ 1 / 2 := by linarith [norm_sub_le x t]
    rw [kernelK3_def, poissonKernelDh_def]
    have hnum : (7 : ℝ) / 4 ≤ -(‖x - t‖ ^ 2 - 2 * 1 ^ 2) := by nlinarith [norm_nonneg (x - t)]
    have hden_le : 4 * Real.pi * (‖x - t‖ ^ 2 + 1 ^ 2) ^ ((5 : ℝ) / 2) ≤
        4 * Real.pi * (2 : ℝ) ^ ((5 : ℝ) / 2) := by
      have hbase : ‖x - t‖ ^ 2 + 1 ^ 2 ≤ 2 := by nlinarith [norm_nonneg (x - t)]
      have hrpow := Real.rpow_le_rpow (by positivity) hbase (by positivity : (0 : ℝ) ≤ 5 / 2)
      have := Real.pi_pos
      gcongr
    have hrew : -(1 / 2) * ((‖x - t‖ ^ 2 - 2 * 1 ^ 2) /
        (2 * Real.pi * (‖x - t‖ ^ 2 + 1 ^ 2) ^ ((5 : ℝ) / 2))) =
        -(‖x - t‖ ^ 2 - 2 * 1 ^ 2) /
          (4 * Real.pi * (‖x - t‖ ^ 2 + 1 ^ 2) ^ ((5 : ℝ) / 2)) := by ring
    rw [hrew]
    exact div_le_div₀ (by positivity) hnum (by positivity [Real.pi_pos]) hden_le
  have hK3_int_on_Q : ∀ x : Plane, IntegrableOn (fun t : Plane ↦ kernelK3 1 (x - t)) Q := fun x ↦
    ((continuous_kernelK3 zero_lt_one).comp
      (continuous_const.sub continuous_id)).continuousOn.integrableOn_compact
      hQb.isCompact_closure |>.mono_set subset_closure
  have hK3_inner_pos : 0 < ⟪oneQ, opK3 zero_lt_one Q hQb oneQ⟫ := by
    rw [L2.inner_def]
    have hae : (fun x : Plane ↦ inner ℝ (oneQ x) ((opK3 zero_lt_one Q hQb oneQ) x))
        =ᵐ[volume.restrict Q] fun x : Plane ↦ ∫ t in Q, kernelK3 1 (x - t) := by
      filter_upwards [honeQ_ae, coeFn_opK3 zero_lt_one Q hQb oneQ] with x hx1 hxk
      rw [hx1, hxk, RCLike.inner_apply, conj_trivial, mul_one]
      refine integral_congr_ae ?_
      filter_upwards [honeQ_ae] with t ht
      rw [ht, mul_one]
    rw [integral_congr_ae hae]
    have hlow_x : ∀ x ∈ B, c * (volume : Measure Plane).real B ≤ ∫ t in Q, kernelK3 1 (x - t) := by
      intro x hx
      calc c * (volume : Measure Plane).real B
          = ∫ _ in B, c := by simp [smul_eq_mul, mul_comm]
        _ ≤ ∫ t in B, kernelK3 1 (x - t) :=
            setIntegral_mono_on (integrableOn_const (hs := hBfin.ne))
              ((hK3_int_on_Q x).mono_set hBQ) measurableSet_ball
              (fun t ht ↦ hK3_lower x hx t ht)
        _ ≤ ∫ t in Q, kernelK3 1 (x - t) :=
            setIntegral_mono_set (hK3_int_on_Q x)
              ((ae_restrict_mem measurableSet_ball).mono fun t ht ↦ hK3_nonneg x (hBQ hx) t ht)
              (Eventually.of_forall fun _ h ↦ hBQ h)
    have hg_int : IntegrableOn (fun x : Plane ↦ ∫ t in Q, kernelK3 1 (x - t)) Q := by
      have hmeas : AEStronglyMeasurable (fun x : Plane ↦ ∫ t in Q, kernelK3 1 (x - t))
          (volume.restrict Q) :=
        (((continuous_kernelK3 zero_lt_one).comp
          (continuous_fst.sub
            continuous_snd)).stronglyMeasurable.integral_prod_right').aestronglyMeasurable
      refine Integrable.mono' (integrableOn_const (hs := hQfin.out.ne)
          (C := 1 * (volume : Measure Plane).real Q)) hmeas (.of_forall fun x ↦ ?_)
      calc ‖∫ t in Q, kernelK3 1 (x - t)‖
          ≤ ∫ t in Q, ‖kernelK3 1 (x - t)‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ _ in Q, (1 : ℝ) := by
            refine setIntegral_mono_on (hK3_int_on_Q x).norm
              (integrableOn_const (hs := hQfin.out.ne)) measurableSet_ball fun t _ ↦ ?_
            rw [kernelK3_def, poissonKernelDh_def, Real.norm_eq_abs, abs_mul, abs_div]
            have h1 : |‖x - t‖ ^ 2 - 2 * 1 ^ 2| ≤ 2 * (‖x - t‖ ^ 2 + 1 ^ 2) := by
              rw [abs_le]; constructor <;> nlinarith [norm_nonneg (x - t)]
            have h2 : (‖x - t‖ ^ 2 + 1 ^ 2) ≤ (‖x - t‖ ^ 2 + 1 ^ 2) ^ ((5 : ℝ) / 2) := by
              have hb : (1 : ℝ) ≤ ‖x - t‖ ^ 2 + 1 ^ 2 := by nlinarith [norm_nonneg (x - t)]
              calc ‖x - t‖ ^ 2 + 1 ^ 2 = (‖x - t‖ ^ 2 + 1 ^ 2) ^ (1 : ℝ) := (Real.rpow_one _).symm
                _ ≤ (‖x - t‖ ^ 2 + 1 ^ 2) ^ ((5 : ℝ) / 2) :=
                    Real.rpow_le_rpow_of_exponent_le hb (by norm_num)
            have hden : 0 < 2 * Real.pi * (‖x - t‖ ^ 2 + 1 ^ 2) ^ ((5 : ℝ) / 2) := by
              positivity [Real.pi_pos]
            have hquot : |‖x - t‖ ^ 2 - 2 * 1 ^ 2| /
                (2 * Real.pi * (‖x - t‖ ^ 2 + 1 ^ 2) ^ ((5 : ℝ) / 2)) ≤ 1 / Real.pi := by
              rw [div_le_div_iff₀ hden Real.pi_pos]
              have := Real.pi_pos
              calc |‖x - t‖ ^ 2 - 2 * 1 ^ 2| * Real.pi
                  ≤ (2 * (‖x - t‖ ^ 2 + 1 ^ 2)) * Real.pi := by gcongr
                _ = 1 * (2 * Real.pi * (‖x - t‖ ^ 2 + 1 ^ 2)) := by ring
                _ ≤ 1 * (2 * Real.pi * (‖x - t‖ ^ 2 + 1 ^ 2) ^ ((5 : ℝ) / 2)) := by gcongr
            have habs : |-(1 / 2 : ℝ)| = 1 / 2 := by norm_num
            have hpi : (1 / 2 : ℝ) * (1 / Real.pi) ≤ 1 := by
              have hpi2 : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
              rw [one_div_mul_one_div, div_le_one (by positivity)]
              linarith
            rw [habs, abs_of_pos hden]
            nlinarith
        _ = 1 * (volume : Measure Plane).real Q := by simp [smul_eq_mul, mul_comm]
    have hnonneg_x : ∀ᵐ x ∂(volume.restrict Q), 0 ≤ ∫ t in Q, kernelK3 1 (x - t) :=
      (ae_restrict_mem measurableSet_ball).mono fun x hx ↦
        setIntegral_nonneg measurableSet_ball (fun t ht ↦ hK3_nonneg x hx t ht)
    calc 0 < (c * (volume : Measure Plane).real B) * (volume : Measure Plane).real B := by
          positivity
      _ = ∫ _ in B, c * (volume : Measure Plane).real B := by
          simp [smul_eq_mul, mul_comm]
      _ ≤ ∫ x in B, ∫ t in Q, kernelK3 1 (x - t) :=
          setIntegral_mono_on (integrableOn_const (hs := hBfin.ne))
            (hg_int.mono_set hBQ) measurableSet_ball hlow_x
      _ ≤ ∫ x in Q, ∫ t in Q, kernelK3 1 (x - t) :=
          setIntegral_mono_set hg_int hnonneg_x (Eventually.of_forall fun _ h ↦ hBQ h)
  have hK12_inner_neg : ⟪oneQ, opK12 zero_lt_one Q hQb oneQ⟫ < 0 := by
    refine lt_of_le_of_ne (inner_opK12_self_nonpos zero_lt_one Q hQb oneQ) fun heq ↦ ?_
    have honeQ0 : oneQ = 0 := eq_zero_of_inner_opK12_self_eq_zero zero_lt_one Q hQb heq
    have hnorm0 : ‖oneQ‖ ^ 2 = 0 := by simp [honeQ0]
    have hnorm_eq : ‖oneQ‖ ^ 2 = (volume : Measure Plane).real Q := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      have hae : (fun x : Plane ↦ inner ℝ (oneQ x) (oneQ x)) =ᵐ[volume.restrict Q]
          fun _ : Plane ↦ (1 : ℝ) := by
        filter_upwards [honeQ_ae] with x hx
        rw [hx, RCLike.inner_apply, conj_trivial, mul_one]
      rw [integral_congr_ae hae]
      simp [smul_eq_mul]
    linarith
  intro hsa
  have hsym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hsa u v
  have h3sym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
    (isSelfAdjoint_opK3 zero_lt_one Q hQb) oneQ oneQ
  have hleft : ⟪printedBlockOpL zero_lt_one Q hQb hφ μ u, v⟫ =
      ⟪oneQ, opK3 zero_lt_one Q hQb oneQ⟫ := by
    simp only [printedBlockOpL_apply, u, v, WithLp.prod_inner_apply, map_zero, zero_add,
      inner_zero_right, add_zero]
    exact h3sym
  have hright : ⟪u, printedBlockOpL zero_lt_one Q hQb hφ μ v⟫ =
      ⟪oneQ, opK12 zero_lt_one Q hQb oneQ⟫ := by
    simp only [printedBlockOpL_apply, u, v, WithLp.prod_inner_apply, map_zero, add_zero,
      inner_zero_left, zero_add]
  change ⟪printedBlockOpL zero_lt_one Q hQb hφ μ u, v⟫ =
    ⟪u, printedBlockOpL zero_lt_one Q hQb hφ μ v⟫ at hsym
  linarith

end Papers.arxiv_2411_09331
